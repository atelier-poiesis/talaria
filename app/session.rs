//! Activation sessions: hotkey -> worker collects -> overlay and hooks -> keys -> action, plus the persistent chain between them.
//! The grid is a session too, without a collection and never part of a chain.
//! Everything here runs on the UI thread except `worker`. Workers and hooks only post; decisions come from the core.
#![allow(clippy::upper_case_acronyms)] // Win32 type names
use crate::act::{self, Guard, Outcome};
use crate::collect::{self, Collected};
use crate::ffi::*;
use crate::overlay::{GlyphCache, GridView, Overlay};
use crate::store::{debug, error, info};
use crate::uia::{self, ElemRef};
use crate::win;
use crate::win_ui::{last_error, post, ForegroundHook, Handle, Hook};
use std::cell::{Cell, RefCell};
use std::sync::mpsc::{channel, Receiver, Sender};
use std::thread;
use std::time::{Duration, Instant};
use talaria_core::chain::{self, Chain, Detector, End, Foreground, Settle, Step};
use talaria_core::config::{Config, MOD_ALT, MOD_WIN};
use talaria_core::css::Css;
use talaria_core::geom::Rect;
use talaria_core::grid::{self, Grid};
use talaria_core::hints::Elem;
use talaria_core::input::{Event, Input, Mod, Mods};
use talaria_core::labels::{normalize, Labels};

/// Messages posted to the main window.
pub const WM_WORKER: u32 = 0x8001;
pub const WM_KEY: u32 = 0x8002;
pub const WM_FOREGROUND: u32 = 0x8003;
pub const WM_USER_INPUT: u32 = 0x8004;

const COLLECT_TIMEOUT: Duration = Duration::from_secs(5);
const IDLE_TIMEOUT: Duration = Duration::from_secs(10);

#[repr(C)]
struct KBDLLHOOKSTRUCT {
    vk: u32,
    scan: u32,
    flags: u32,
    time: u32,
    extra: usize,
}

#[repr(C)]
struct MSLLHOOKSTRUCT {
    at: POINT,
    data: u32,
    flags: u32,
    time: u32,
    extra: usize,
}

#[link(name = "user32", kind = "raw-dylib")]
unsafe extern "system" {
    safe fn CallNextHookEx(h: isize, code: i32, w: usize, l: isize) -> isize;
}

#[link(name = "kernel32", kind = "raw-dylib")]
unsafe extern "system" {
    safe fn OpenProcess(access: u32, inherit: BOOL, pid: u32) -> HANDLE;
    fn GetProcessTimes(h: HANDLE, created: *mut u64, exited: *mut u64, kernel: *mut u64, user: *mut u64) -> BOOL;
}

// ---- keyboard while hints or the grid are visible ----

/// Who decides about the keys.
enum Machine {
    Hints(Input),
    Grid(Grid),
}

struct Keys {
    machine: Machine,
    hwnd: HWND,
    gen: u32,
    last: Instant,
}

thread_local! {
    /// Set while hints or the grid are visible. Only the UI thread touches it: the hook runs inside that thread's message retrieval.
    static KEYS: RefCell<Option<Keys>> = const { RefCell::new(None) };
    /// The window to notify about the first physical input during the gap of a persistent chain; 0 = not watching.
    static WATCH: Cell<HWND> = const { Cell::new(0) };
}

// WM_KEY: wparam = generation << 32 | one of these, lparam = label index (0 for the grid)
const REDRAW: usize = 0;
const CLOSE: usize = 1;
const COMPLETE: usize = 2;
const COMPLETE_RIGHT: usize = 3;
const COMPLETE_DOUBLE: usize = 4;

fn complete(kind: Mod) -> usize {
    match kind {
        Mod::None => COMPLETE,
        Mod::Right => COMPLETE_RIGHT,
        Mod::Double => COMPLETE_DOUBLE,
    }
}

impl Machine {
    /// (swallow the key, message to post with its label index)
    fn on_key(&mut self, Key { vk, scan, extended }: Key, down: bool) -> (bool, Option<(usize, usize)>) {
        match self {
            Machine::Hints(input) => {
                let d = input.on_key(vk, down);
                let message = match d.event {
                    Event::None => None,
                    Event::Redraw => Some((REDRAW, 0)),
                    Event::Close => Some((CLOSE, 0)),
                    Event::Complete { index, kind } => Some((complete(kind), index)),
                };
                (d.swallow, message)
            }
            Machine::Grid(_) if grid::is_fake_shift(vk, scan) => (false, None),
            Machine::Grid(grid) => {
                let d = grid.on_key(vk, extended, down);
                let message = match d.event {
                    grid::Event::None => None,
                    grid::Event::Redraw => Some((REDRAW, 0)),
                    grid::Event::Close => Some((CLOSE, 0)),
                    grid::Event::Click(kind) => Some((complete(kind), 0)),
                };
                (d.swallow, message)
            }
        }
    }
}

#[derive(Clone, Copy)]
struct Key {
    vk: u32,
    scan: u32,
    extended: bool,
}

/// One physical key event; true = swallow it. The hook does nothing but this.
fn key_event(key: Key, down: bool) -> bool {
    let decide = |keys: &RefCell<Option<Keys>>| {
        let mut keys = keys.try_borrow_mut().ok()?;
        let k = keys.as_mut()?;
        if down {
            k.last = Instant::now();
        }
        let (swallow, message) = k.machine.on_key(key, down);
        if let Some((what, index)) = message {
            post(k.hwnd, WM_KEY, (k.gen as usize) << 32 | what, index as isize);
        }
        Some(swallow)
    };
    KEYS.try_with(decide).ok().flatten().unwrap_or(false)
}

fn is_key_down(w: usize) -> bool {
    const WM_KEYDOWN: usize = 0x100;
    const WM_SYSKEYDOWN: usize = 0x104;
    w == WM_KEYDOWN || w == WM_SYSKEYDOWN
}

/// Is this a physical (not injected) key event? If so, its key.
fn physical_key(code: i32, l: isize) -> Option<Key> {
    const LLKHF_EXTENDED: u32 = 1;
    const LLKHF_INJECTED: u32 = 0x10;
    if code < 0 {
        return None;
    }
    // SAFETY: for code >= 0 the system passes a KBDLLHOOKSTRUCT that lives as long as the hook call.
    let k = unsafe { &*(l as *const KBDLLHOOKSTRUCT) };
    (k.flags & LLKHF_INJECTED == 0).then_some(Key { vk: k.vk, scan: k.scan, extended: k.flags & LLKHF_EXTENDED != 0 })
}

/// Injected Shift/Ctrl events (key remappers) only update the modifier state; other injected keys are none of our business.
fn injected_modifier(code: i32, l: isize) -> Option<Key> {
    if code < 0 || physical_key(code, l).is_some() {
        return None;
    }
    // SAFETY: as in physical_key.
    let vk = unsafe { (*(l as *const KBDLLHOOKSTRUCT)).vk };
    matches!(vk, 0x10 | 0x11 | 0xA0..=0xA3).then_some(Key { vk, scan: 0, extended: false })
}

unsafe extern "system" fn session_key_hook(code: i32, w: usize, l: isize) -> isize {
    if let Some(key) = injected_modifier(code, l) {
        key_event(key, is_key_down(w));
        return CallNextHookEx(0, code, w, l);
    }
    if physical_key(code, l).is_some_and(|key| key_event(key, is_key_down(w))) {
        return 1;
    }
    CallNextHookEx(0, code, w, l)
}

unsafe extern "system" fn foreground_event(_: isize, _: u32, h: HWND, _: i32, _: i32, _: u32, _: u32) {
    let visible = KEYS.try_with(|k| k.try_borrow().ok().and_then(|k| k.as_ref().map(|k| k.hwnd)));
    let main = visible.ok().flatten().or_else(|| WATCH.try_with(Cell::get).ok()).unwrap_or(0);
    if main != 0 {
        post(main, WM_FOREGROUND, 0, h);
    }
}

/// The hooks of a visible session; dropping it gives the keyboard back.
struct Capture {
    _keys: Option<Hook>,
    _foreground: Option<ForegroundHook>,
}
impl Drop for Capture {
    fn drop(&mut self) {
        KEYS.with(|k| drop(k.try_borrow_mut().map(|mut k| k.take())));
    }
}

// ---- the gap between two sessions of a persistent chain ----

fn user_input() {
    let main = WATCH.replace(0);
    if main != 0 {
        post(main, WM_USER_INPUT, 0, 0);
    }
}

unsafe extern "system" fn gap_key_hook(code: i32, w: usize, l: isize) -> isize {
    if is_key_down(w) && physical_key(code, l).is_some() {
        user_input();
    }
    CallNextHookEx(0, code, w, l)
}

unsafe extern "system" fn gap_mouse_hook(code: i32, w: usize, l: isize) -> isize {
    const LEFT: usize = 0x201;
    const RIGHT: usize = 0x204;
    const MIDDLE: usize = 0x207;
    const X: usize = 0x20B;
    const LLMHF_INJECTED: u32 = 1;
    if code >= 0 && matches!(w, LEFT | RIGHT | MIDDLE | X) {
        // SAFETY: for code >= 0 the system passes an MSLLHOOKSTRUCT that lives as long as the hook call.
        let m = unsafe { &*(l as *const MSLLHOOKSTRUCT) };
        if m.flags & LLMHF_INJECTED == 0 {
            user_input();
        }
    }
    CallNextHookEx(0, code, w, l)
}

/// Smoke test: feeds a key event to the hook procedure that would get it now; true = swallowed.
pub fn scripted_key(vk: u32, down: bool, injected: bool) -> bool {
    let hook = if WATCH.get() != 0 { gap_key_hook } else { session_key_hook };
    let k = KBDLLHOOKSTRUCT { vk, scan: 0, flags: if injected { 0x10 } else { 0 }, time: 0, extra: 0 };
    // SAFETY: k is what a low-level keyboard hook gets and outlives the call.
    unsafe { hook(0, if down { 0x100 } else { 0x101 }, &raw const k as isize) != 0 }
}

/// Waits for the target to calm down and watches for the user taking over (nothing is swallowed).
struct Gap {
    started: Instant,
    next: Instant,
    settle: Option<(Detector, Probe)>,
    _hooks: [Option<Hook>; 2],
    _foreground: Option<ForegroundHook>,
}
impl Drop for Gap {
    fn drop(&mut self) {
        WATCH.set(0);
    }
}

/// Cheap "is the window still changing?" signature: handle, rect, title, and whether its process burns CPU.
#[derive(Default)]
struct Probe {
    process: Option<(u32, Handle)>,
    last: Option<(u64, u64)>,
}

impl Probe {
    fn sample(&mut self, h: HWND, now_ms: u64) -> (u64, bool) {
        let mut sig: u64 = 0xCBF2_9CE4_8422_2325;
        let mut mix = |v: u32| sig = (sig ^ u64::from(v)).wrapping_mul(0x100_0000_01B3);
        mix(h as u32);
        if h == 0 {
            return (sig, false);
        }
        let r = win::window_rect(h);
        [r.l, r.t, r.r, r.b].into_iter().for_each(|v| mix(v as u32));
        win::title(h).chars().for_each(|c| mix(c.into()));
        (sig, self.busy(win::pid(h), now_ms).unwrap_or(false))
    }

    fn busy(&mut self, pid: u32, now_ms: u64) -> Option<bool> {
        const PROCESS_QUERY_LIMITED_INFORMATION: u32 = 0x1000;
        if self.process.as_ref().is_none_or(|(p, _)| *p != pid) {
            self.last = None;
            let h = OpenProcess(PROCESS_QUERY_LIMITED_INFORMATION, 0, pid);
            self.process = (h != 0).then_some((pid, Handle(h)));
        }
        let (mut created, mut exited, mut kernel, mut user) = (0, 0, 0, 0);
        // SAFETY: the handle is open and the four FILETIMEs (64-bit values) are valid to write to.
        if unsafe { GetProcessTimes(self.process.as_ref()?.1 .0, &mut created, &mut exited, &mut kernel, &mut user) } == 0 {
            return None;
        }
        let cpu = kernel.wrapping_add(user);
        let (cpu0, ms0) = self.last.replace((cpu, now_ms))?;
        Some(chain::is_busy(cpu.wrapping_sub(cpu0), now_ms.saturating_sub(ms0)))
    }
}

// ---- worker ----

pub enum Reply {
    Warm { css: u32, glyphs: GlyphCache },
    Collected(u32, Found),
    Acted(u32, Refused),
}

/// What the UI thread needs from a collection. The live elements stay on the worker thread, which joined the MTA.
pub struct Found {
    hints: Vec<Elem>,
    visible: Rect,
    raw: usize,
    error: Option<String>,
    laps: String,
}

/// Why the system did not let a click through.
#[derive(Clone, Copy, Default)]
pub struct Refused {
    /// SendInput said so.
    blocked: bool,
    /// The window under the click runs at a higher integrity level; SendInput reports success all the same.
    elevated: bool,
}

/// What the click needs from the settings.
struct Rules {
    dry: bool,
    restore_cursor: bool,
    guard: Guard,
}

struct Act {
    index: usize,
    kind: Mod,
    label: String,
}

#[derive(Clone)]
struct Outbox(Sender<Reply>, HWND);
impl Outbox {
    fn send(&self, r: Reply) {
        if self.0.send(r).is_ok() {
            post(self.1, WM_WORKER, 0, 0);
        }
    }
}

/// One activation's worker: collects, keeps the live elements until the session acts or ends (channel closed), acts, exits.
fn worker(target: HWND, max: usize, gen: u32, rules: Rules, out: Outbox, orders: Receiver<Act>) {
    let Rules { dry, restore_cursor, guard } = rules;
    uia::enter_mta();
    let Collected { hints, refs, visible, raw_count, attempts, error, laps } = collect::collect(target, max);
    let total: f64 = laps.iter().map(|l| l.1).sum();
    let mut text: String = laps.iter().map(|(name, ms)| format!("{name}={ms:.1}ms ")).collect();
    text += &format!("total={total:.1}ms");
    if attempts > 1 {
        text += &format!(" attempts={attempts}");
    }
    out.send(Reply::Collected(gen, Found { hints: hints.clone(), visible, raw: raw_count, error, laps: text }));

    let Ok(Act { index, kind, label }) = orders.recv() else { return };
    let (Some(hint), Some(live)) = (hints.get(index), refs.get(index).map(Option::as_ref)) else {
        out.send(Reply::Acted(gen, Refused::default()));
        return;
    };
    let done = if dry { Outcome { sent: false, via: "dry run", blocked: false } } else { act::perform(hint, live, kind, &guard) };
    out.send(Reply::Acted(gen, Refused { blocked: done.blocked, elevated: false }));
    let cursor = if dry { "not used" } else { act::finish_cursor(restore_cursor, &guard) };
    // last, because reading the name waits for the target, which is often busy right after a click
    let name = if debug() { format!(" '{}'", live.map(ElemRef::name).unwrap_or_default()) } else { String::new() };
    info(&format!("act '{label}'{name} via {} sent={} cursor: {cursor}", done.via, done.sent));
}

// ---- session ----

enum Stage {
    Collecting,
    Visible {
        _capture: Capture,
        labels: Labels,
    },
    /// `dpi`: of each monitor, in the order of the grid's own list.
    Grid {
        _capture: Capture,
        dpi: Vec<u32>,
    },
}

struct Session {
    gen: u32,
    target: HWND,
    started: Instant,
    /// To the worker; None for the grid, which has none until it clicks.
    orders: Option<Sender<Act>>,
    stage: Stage,
}

pub struct Shell {
    hwnd: HWND,
    /// Smoke test: this window counts as the foreground, and there are no hooks, no input and no visible overlay.
    fake_foreground: Option<HWND>,
    cfg: Config,
    css: Css,
    css_version: u32,
    glyphs: GlyphCache,
    grid_glyphs: GlyphCache,
    pub overlay: Overlay,
    chain: Chain,
    gap: Option<Gap>,
    session: Option<Session>,
    gen: u32,
    acting: Option<u32>,
    repaint: bool,
    out: Outbox,
    replies: Receiver<Reply>,
    /// A click was refused by the system since this was last cleared.
    pub click_blocked: bool,
    /// The same for a click on a window of a program with higher rights.
    pub click_elevated: bool,
}

impl Shell {
    pub fn new(hwnd: HWND, cfg: Config, css: Css, fake_foreground: Option<HWND>) -> Option<Shell> {
        let (tx, replies) = channel();
        Some(Shell {
            hwnd,
            fake_foreground,
            chain: Chain::new(cfg.persistent),
            cfg,
            css,
            css_version: 0,
            glyphs: GlyphCache::default(),
            grid_glyphs: GlyphCache::default(),
            overlay: Overlay::new(fake_foreground.is_none())?,
            gap: None,
            session: None,
            gen: 0,
            acting: None,
            repaint: false,
            out: Outbox(tx, hwnd),
            replies,
            click_blocked: false,
            click_elevated: false,
        })
    }

    pub fn config(&self) -> &Config {
        &self.cfg
    }
    fn live(&self) -> bool {
        self.fake_foreground.is_none()
    }
    fn foreground(&self) -> HWND {
        self.fake_foreground.unwrap_or_else(win::foreground)
    }
    fn classify(&self, h: HWND) -> Foreground {
        if self.live() {
            win::classify(h)
        } else {
            Foreground::Hintable
        }
    }

    /// Is `h` a window of a program that must get no hook, overlay or input from Talaria (INI `exclude`)?
    fn excluded(&self, h: HWND) -> bool {
        !win::none_excluded(&self.cfg.exclude, &[h])
    }

    fn rules(&self) -> Rules {
        Rules { dry: !self.live(), restore_cursor: self.cfg.restore_cursor, guard: Guard::new(&self.cfg.exclude) }
    }

    /// Reports foreground changes, as far as the hints (always) or the `exclude` list need them.
    fn watch_foreground(&self, always: bool) -> Option<ForegroundHook> {
        let wanted = self.live() && (always || !self.cfg.exclude.is_empty());
        wanted.then(|| ForegroundHook::install(foreground_event)).flatten()
    }

    /// Start-up work that would otherwise slow the first activation; its thread ends by itself.
    pub fn prewarm(&self) {
        let (css, styles, typed) = (self.css_version, self.css.styles.clone(), self.css.typed);
        let (alphabet, dpi) = (normalize(&self.cfg.alphabet), win::dpi(self.hwnd));
        let (out, empty) = (self.out.clone(), self.hwnd);
        let work = move || {
            let mut glyphs = GlyphCache::default();
            for (st, ty) in styles.iter().zip(&typed) {
                glyphs.ensure(st, ty, &alphabet, dpi);
            }
            out.send(Reply::Warm { css, glyphs });
            uia::enter_mta();
            collect::prewarm(empty);
        };
        if let Err(e) = thread::Builder::new().name("warm-up".into()).spawn(work) {
            error(&format!("warm-up thread: {e}"));
        }
    }

    pub fn set_css(&mut self, css: Css) {
        self.css = css;
        self.css_version = self.css_version.wrapping_add(1);
        self.glyphs = GlyphCache::default();
        self.grid_glyphs = GlyphCache::default();
        self.overlay.restyle();
        self.repaint = true;
    }

    /// New settings: closes whatever is open; the next activation uses them.
    pub fn set_config(&mut self, cfg: Config) {
        self.pause();
        self.chain.set_enabled(cfg.persistent);
        if cfg.alphabet != self.cfg.alphabet {
            self.glyphs = GlyphCache::default();
            self.css_version = self.css_version.wrapping_add(1); // glyphs still on their way from the warm-up are for the old alphabet
        }
        self.cfg = cfg;
    }

    pub fn set_persistent(&mut self, on: bool) {
        self.cfg.persistent = on;
        self.chain.set_enabled(on);
        if !on {
            self.stop_chain();
        }
    }

    /// Takes effect with the next activation.
    pub fn set_restore_cursor(&mut self, on: bool) {
        self.cfg.restore_cursor = on;
    }

    // ---- events ----

    /// Keeps the release of the hotkey's Alt or Win from opening a menu.
    fn mask(&self, mods: u32) {
        if self.live() && mods & (MOD_ALT | MOD_WIN) != 0 {
            act::mask_alt();
        }
    }

    /// Is an excluded program in front? Then a hotkey does nothing, there is not even the Alt masking key. Whatever is still open is
    /// left over from the window that was in front before, and is closed.
    fn stays_out(&mut self) -> bool {
        let h = self.foreground();
        let excluded = self.excluded(h);
        if excluded {
            self.pause();
            if debug() {
                info(&format!("hotkey ignored, excluded program ({})", win::process_name(win::pid(h))));
            }
        }
        excluded
    }

    pub fn on_hotkey(&mut self) {
        if self.stays_out() {
            return;
        }
        self.mask(self.cfg.mods);
        if self.session.is_some() {
            self.end(End::Hotkey);
            return;
        }
        let h = self.foreground();
        self.stop_chain(); // the hotkey during the gap of a chain ends it and starts a fresh activation
        if self.classify(h) == Foreground::Hintable {
            self.chain.begin();
            self.start(h);
        }
    }

    /// Opens the grid, also in place of hints that are still being collected; closes it when it is open.
    pub fn on_grid_hotkey(&mut self) {
        if self.stays_out() {
            return;
        }
        self.mask(self.cfg.grid_mods);
        let open = self.session.as_ref().is_some_and(|s| matches!(s.stage, Stage::Grid { .. }));
        self.end(End::Hotkey);
        self.stop_chain();
        if !open {
            self.open_grid();
        }
    }

    /// A message posted by a hook or a worker.
    pub fn on_message(&mut self, msg: u32, w: usize, l: isize) {
        match msg {
            WM_WORKER => {
                while let Ok(r) = self.replies.try_recv() {
                    self.on_reply(r);
                }
            }
            WM_KEY if self.session.as_ref().is_some_and(|s| s.gen as usize == w >> 32) => match w & 0xFFFF_FFFF {
                REDRAW => self.repaint = true,
                COMPLETE => self.act(l as usize, Mod::None),
                COMPLETE_RIGHT => self.act(l as usize, Mod::Right),
                COMPLETE_DOUBLE => self.act(l as usize, Mod::Double),
                _ => self.end(End::Closed),
            },
            WM_FOREGROUND => self.on_foreground(l),
            WM_USER_INPUT if self.gap.is_some() => {
                let step = self.chain.on_user_input();
                self.apply(step);
            }
            _ => {}
        }
    }

    /// Hints belong to a window and end with it. The grid stays, unless an excluded program came to the front.
    fn on_foreground(&mut self, h: HWND) {
        if self.session.as_ref().is_some_and(|s| matches!(s.stage, Stage::Visible { .. }) && left(s.target, h)) {
            self.end(End::ForegroundChanged);
        }
        if !self.is_visible() && !self.in_gap() {
            return;
        }
        if let Some(h) = [h, self.foreground()].into_iter().find(|&h| self.excluded(h)) {
            if debug() {
                info(&format!("closed, excluded program in front ({})", win::process_name(win::pid(h))));
            }
            self.pause();
        }
    }

    fn on_reply(&mut self, r: Reply) {
        match r {
            Reply::Warm { css, glyphs } => {
                if css == self.css_version && self.glyphs.is_empty() {
                    self.glyphs = glyphs;
                }
            }
            Reply::Collected(gen, found) => {
                if self.session.as_ref().is_some_and(|s| s.gen == gen) {
                    self.on_collected(found);
                }
            }
            Reply::Acted(gen, refused) => {
                self.click_blocked |= refused.blocked;
                self.click_elevated |= refused.elevated;
                if self.acting == Some(gen) {
                    self.acting = None;
                    let step = self.chain.on_action_done();
                    self.apply(step);
                }
            }
        }
    }

    // ---- deadlines ----

    /// When `tick` has to run again even if nothing happens; None = never (idle).
    pub fn deadline(&self) -> Option<Instant> {
        let session = self.session.as_ref().map(|s| match s.stage {
            Stage::Collecting => s.started + COLLECT_TIMEOUT,
            Stage::Visible { .. } | Stage::Grid { .. } => last_key().unwrap_or(s.started) + IDLE_TIMEOUT,
        });
        [session, self.gap.as_ref().map(|g| g.next)].into_iter().flatten().min()
    }

    /// Repaints if needed and handles expired deadlines.
    pub fn tick(&mut self) {
        if std::mem::take(&mut self.repaint) && self.is_visible() && !self.paint() {
            self.end(End::Error);
        }
        if !self.deadline().is_some_and(|d| d <= Instant::now()) {
            return;
        }
        if self.gap.is_some() {
            self.on_gap();
        } else if self.is_visible() {
            self.end(End::Idle);
        } else {
            error("collect: timeout collecting UIA elements (5 s)");
            self.end(End::Error);
        }
    }

    fn on_gap(&mut self) {
        let h = self.foreground();
        if self.excluded(h) {
            self.stop_chain();
            return;
        }
        let Some(gap) = &mut self.gap else { return };
        if let Some((detector, probe)) = &mut gap.settle {
            let ms = gap.started.elapsed().as_millis() as u64;
            let (signature, busy) = probe.sample(h, ms);
            let state = detector.on_sample(ms, signature, busy);
            if state == Settle::Waiting {
                gap.next = Instant::now() + Duration::from_millis(chain::POLL_MS);
                return;
            }
            info(&format!("persistent re-arm after {ms} ms ({state:?})"));
        }
        self.gap = None;
        match self.chain.on_timer(self.classify(h)) {
            Step::StartSession => self.start(h),
            step => self.apply(step),
        }
    }

    // ---- session ----

    /// Hints or the grid are on the screen.
    pub fn is_visible(&self) -> bool {
        self.session.as_ref().is_some_and(|s| matches!(s.stage, Stage::Visible { .. } | Stage::Grid { .. }))
    }
    pub fn is_idle(&self) -> bool {
        self.session.is_none() && self.gap.is_none() && self.acting.is_none()
    }
    pub fn in_gap(&self) -> bool {
        self.gap.is_some()
    }
    pub fn label_letters(&self, index: usize) -> Vec<u8> {
        match self.session.as_ref().map(|s| &s.stage) {
            Some(Stage::Visible { labels, .. }) => letters(labels, index),
            _ => Vec::new(),
        }
    }

    fn start(&mut self, target: HWND) {
        self.gen = self.gen.wrapping_add(1);
        let (orders, inbox) = channel();
        let (max, gen, rules, out) = (self.cfg.max_hints, self.gen, self.rules(), self.out.clone());
        self.session = Some(Session { gen, target, started: Instant::now(), orders: Some(orders), stage: Stage::Collecting });
        if let Err(e) = thread::Builder::new().name("activation".into()).spawn(move || worker(target, max, gen, rules, out, inbox)) {
            error(&format!("activation thread: {e}"));
            self.end(End::Error);
        }
    }

    fn on_collected(&mut self, found: Found) {
        let Some((target, started, gen)) = self.session.as_ref().map(|s| (s.target, s.started, s.gen)) else { return };
        let window = || match debug() {
            true => format!("{} ({}) raw={}", win::class_name(target), win::process_name(win::pid(target)), found.raw),
            false => format!("raw={}", found.raw),
        };
        if let Some(e) = &found.error {
            error(&format!("collect: {e}"));
        }
        if found.hints.is_empty() {
            info(&format!("no hints for {} {}", window(), found.laps));
            self.end(End::NoHints);
            return;
        }
        if self.excluded(self.foreground()) {
            self.end(End::ForegroundChanged);
            return;
        }
        // Hooks first, then the foreground and key state: whatever changes from here on arrives as an event.
        let foreground = self.watch_foreground(true);
        let Some(capture) = self.capture(foreground) else {
            self.end(End::Error);
            return;
        };
        if left(target, self.foreground()) {
            info("the foreground window changed during the collection");
            self.end(End::ForegroundChanged);
            return;
        }
        let labels = Labels::new(found.hints.len(), &self.cfg.alphabet);
        let Mods { lshift, rshift, lctrl, rctrl } = self.held_mods();
        let machine = Machine::Hints(Input::new(labels.clone(), lshift, rshift, lctrl, rctrl));
        KEYS.set(Some(Keys { machine, hwnd: self.hwnd, gen, last: Instant::now() }));
        if let Some(s) = &mut self.session {
            s.stage = Stage::Visible { _capture: capture, labels };
        }
        self.overlay.open(found.visible, found.hints.iter().map(|h| h.rect).collect(), win::dpi(target));
        if !self.paint() {
            self.end(End::Error);
            return;
        }
        let total = started.elapsed().as_millis();
        info(&format!("activation {} hints={} {} overlay+hooks={total}ms(total)", window(), found.hints.len(), found.laps));
    }

    /// Takes the keyboard (not in the smoke test). None = that failed.
    fn capture(&self, _foreground: Option<ForegroundHook>) -> Option<Capture> {
        // without the notification an excluded program could come to the front unnoticed
        if self.live() && !self.cfg.exclude.is_empty() && _foreground.is_none() {
            error("SetWinEventHook failed");
            return None;
        }
        let _keys = if self.live() { Hook::install(Hook::KEYBOARD, session_key_hook) } else { None };
        if self.live() && _keys.is_none() {
            error(&format!("SetWindowsHookEx failed: {}", last_error()));
            return None;
        }
        Some(Capture { _keys, _foreground })
    }

    fn held(&self, vk: u32) -> bool {
        self.live() && act::key_down(vk as i32)
    }
    fn held_mods(&self) -> Mods {
        Mods { lshift: self.held(0xA0), rshift: self.held(0xA1), lctrl: self.held(0xA2), rctrl: self.held(0xA3) }
    }

    fn open_grid(&mut self) {
        let started = Instant::now();
        let (monitors, dpi): (Vec<Rect>, Vec<u32>) = win::monitors().into_iter().unzip();
        let at = act::cursor();
        // The hooks first, then the foreground and key state: whatever changes from here on arrives as an event. No keyboard hook if an
        // excluded program has come to the front since the hotkey.
        let foreground = self.watch_foreground(false);
        if self.excluded(self.foreground()) {
            return;
        }
        let Some(_capture) = self.capture(foreground) else { return };
        let opener = if self.held(self.cfg.grid_vk) { self.cfg.grid_vk } else { 0 };
        let count = monitors.len();
        let Some(grid) = Grid::new(monitors, at.x, at.y, opener, self.held_mods()) else {
            error("grid: no usable monitor");
            return;
        };
        self.gen = self.gen.wrapping_add(1);
        let (gen, n, area) = (self.gen, grid.monitor(), grid.area());
        let monitor_dpi = dpi.get(n).copied().unwrap_or(96);
        KEYS.set(Some(Keys { machine: Machine::Grid(grid), hwnd: self.hwnd, gen, last: Instant::now() }));
        self.session = Some(Session { gen, target: 0, started, orders: None, stage: Stage::Grid { _capture, dpi } });
        self.overlay.open(area, Vec::new(), monitor_dpi);
        if !self.paint() {
            self.end(End::Error);
            return;
        }
        let (w, h, ms) = (area.r - area.l, area.b - area.t, started.elapsed().as_millis());
        info(&format!("grid on monitor {}/{count} {w}x{h} at {},{} dpi={monitor_dpi} total={ms}ms", n + 1, area.l, area.t));
    }

    fn paint(&mut self) -> bool {
        let dpi = match self.session.as_ref().map(|s| &s.stage) {
            Some(Stage::Grid { dpi, .. }) => dpi.as_slice(),
            _ => &[],
        };
        KEYS.with(|k| match k.try_borrow().as_deref() {
            Ok(Some(Keys { machine: Machine::Hints(input), .. })) => self.overlay.redraw(input, &self.css, &mut self.glyphs),
            Ok(Some(Keys { machine: Machine::Grid(grid), .. })) => {
                let dpi = dpi.get(grid.monitor()).copied().unwrap_or(96);
                let view = GridView { monitor: grid.screen_rect(), dpi, area: grid.area(), kind: grid.modifier() };
                self.overlay.redraw_grid(&view, &self.css, &mut self.grid_glyphs)
            }
            _ => false,
        })
    }

    /// Enter or Space in the grid: give keyboard and screen back, then click at the centre of the area on a thread of its own.
    fn click(&mut self, kind: Mod) {
        let target = KEYS.with(|k| match k.try_borrow().as_deref() {
            Ok(Some(Keys { machine: Machine::Grid(grid), .. })) => Some((grid.target(), grid.area())),
            _ => None,
        });
        let (gen, key_at, overlay) = (self.gen, last_key(), self.overlay.hwnd());
        self.end(End::Action);
        let Some(((x, y), area)) = target else { return };
        let (Rules { dry, restore_cursor, guard }, out) = (self.rules(), self.out.clone());
        let work = move || {
            let p = POINT { x, y };
            let dry_run = || (Outcome { sent: false, via: "dry run", blocked: false }, false);
            let (done, elevated) = if dry { dry_run() } else { act::click_at(p, kind, &guard, overlay, key_at) };
            out.send(Reply::Acted(gen, Refused { blocked: done.blocked, elevated }));
            let cursor = if dry { "not used" } else { act::finish_cursor(restore_cursor, &guard) };
            let (name, w, h) = (act::kind_name(kind), area.r - area.l, area.b - area.t);
            info(&format!("grid act {name} at {x},{y} area={w}x{h} via {} sent={} cursor: {cursor}", done.via, done.sent));
        };
        match thread::Builder::new().name("grid-click".into()).spawn(work) {
            Ok(_) => self.acting = Some(gen),
            Err(e) => error(&format!("grid click thread: {e}")),
        }
    }

    /// A label was completed: give keyboard and screen back, then let the worker click.
    fn act(&mut self, index: usize, kind: Mod) {
        if self.session.as_ref().is_some_and(|s| matches!(s.stage, Stage::Grid { .. })) {
            self.click(kind);
            return;
        }
        let label = String::from_utf8_lossy(&self.label_letters(index)).into_owned();
        let Some(Session { gen, orders, stage, .. }) = self.session.take() else { return };
        drop(stage);
        self.overlay.close();
        let step = self.chain.on_session_ended(End::Action);
        self.apply(step);
        if orders.is_some_and(|o| o.send(Act { index, kind, label }).is_ok()) {
            self.acting = Some(gen);
        } else {
            error("act: the worker is gone");
            self.stop_chain();
        }
    }

    fn end(&mut self, why: End) {
        // dropping the session removes its hooks and lets the worker go
        if self.session.take().is_some() {
            self.overlay.close();
            let step = self.chain.on_session_ended(why);
            self.apply(step);
        }
    }

    pub fn pause(&mut self) {
        self.stop_chain();
        self.end(End::Paused);
    }

    fn stop_chain(&mut self) {
        let step = self.chain.cancel();
        self.apply(step);
    }

    /// Carries out what the chain decided. (StartSession only ever answers `on_timer`, see `on_gap`.)
    fn apply(&mut self, step: Step) {
        match step {
            Step::Arm if self.excluded(self.foreground()) => self.stop_chain(),
            Step::Arm => {
                self.gap = None;
                let mut hooks = [None, None];
                WATCH.set(self.hwnd);
                if self.live() {
                    hooks = [Hook::install(Hook::KEYBOARD, gap_key_hook), Hook::install(Hook::MOUSE, gap_mouse_hook)];
                }
                let _foreground = self.watch_foreground(false);
                // After "0 hints" the window evidently was not ready: wait the full fixed time.
                let fixed = self.chain.retry_gap() || std::env::var_os("TALARIA_SETTLE").is_some_and(|v| v == "fixed");
                let settle = (!fixed).then(|| {
                    let min = if win::is_chromium(self.foreground()) { chain::CHROMIUM_MIN_MS } else { chain::MIN_MS };
                    (Detector::start(0, min), Probe::default())
                });
                let started = Instant::now();
                let next = started + Duration::from_millis(if fixed { chain::DELAY_MS } else { chain::POLL_MS });
                self.gap = Some(Gap { started, next, settle, _hooks: hooks, _foreground });
            }
            Step::Stop => self.gap = None,
            Step::Wait | Step::StartSession => {}
        }
    }
}

/// Is the foreground window `h` another one than the session's target? (0 = nothing in front for a moment, no change yet.)
fn left(target: HWND, h: HWND) -> bool {
    let root = win::root(h);
    h != 0 && h != target && root != target
}

fn last_key() -> Option<Instant> {
    KEYS.with(|k| k.try_borrow().ok()?.as_ref().map(|k| k.last))
}

fn letters(labels: &Labels, index: usize) -> Vec<u8> {
    (0..labels.len()).filter_map(|pos| labels.alphabet().get(labels.digit(index, pos)).copied()).collect()
}
