//! Performing the chosen action: mouse input, or the element's own action.
use crate::ffi::*;
use crate::store;
use crate::uia::ElemRef;
use crate::win;
use crate::win_ui::{last_error, metric, post};
use core::ffi::c_void;
use std::sync::Mutex;
use std::thread::sleep;
use std::time::{Duration, Instant};
use talaria_core::hints::{is_item, Elem};
use talaria_core::input::Mod;

/// INPUT with the keyboard variant; padded to the size of the mouse variant.
#[repr(C)]
#[derive(Clone, Copy)]
struct KeyInput {
    kind: u64,
    vk: u16,
    scan: u16,
    flags: u32,
    time: u32,
    extra: usize,
    pad: u64,
}

/// INPUT with the mouse variant (the union is 8-aligned, so `kind` is followed by 4 bytes of padding).
#[repr(C)]
#[derive(Clone, Copy)]
struct MouseInput {
    kind: u64,
    dx: i32,
    dy: i32,
    data: u32,
    flags: u32,
    time: u32,
    extra: usize,
}

const INPUT_SIZE: usize = 40;
const _: () = assert!(size_of::<KeyInput>() == INPUT_SIZE && size_of::<MouseInput>() == INPUT_SIZE);

#[link(name = "user32", kind = "raw-dylib")]
unsafe extern "system" {
    fn SendInput(n: u32, inputs: *const c_void, size: i32) -> u32;
    fn GetCursorPos(p: *mut POINT) -> BOOL;
    safe fn SetCursorPos(x: i32, y: i32) -> BOOL;
    safe fn GetAsyncKeyState(vk: i32) -> i16;
    safe fn WindowFromPoint(p: POINT) -> HWND;
}

pub struct Outcome {
    pub sent: bool,
    pub via: &'static str,
    pub blocked: bool,
}

/// The INI's `exclude`, asked again right before any input goes out: windows can move and change until then.
#[derive(Clone, Default)]
pub struct Guard(Vec<u8>);

impl Guard {
    pub fn new(exclude: &[u8]) -> Guard {
        Guard(exclude.to_vec())
    }

    /// Neither the window in front nor these belong to an excluded program.
    fn allows(&self, windows: &[HWND]) -> bool {
        self.0.is_empty() || win::none_excluded(&self.0, &[&[win::foreground()], windows].concat())
    }

    /// The same for the window under the point: a child window may belong to another program than the top-level window around it.
    fn allows_at(&self, p: POINT) -> bool {
        let h = WindowFromPoint(p);
        self.allows(&[h, win::root(h)])
    }
}

/// What the log says about a click that a `Guard` stopped.
const REFUSED: &str = "nothing (excluded program)";

pub fn key_down(vk: i32) -> bool {
    GetAsyncKeyState(vk) < 0
}

fn send_keys(keys: &[KeyInput]) -> u32 {
    // SAFETY: KeyInput has the layout and size of INPUT (asserted above) and the count matches the slice.
    unsafe { SendInput(keys.len() as u32, keys.as_ptr().cast(), INPUT_SIZE as i32) }
}

fn key(vk: u16, up: bool) -> KeyInput {
    KeyInput { kind: 1, vk, scan: 0, flags: if up { 2 } else { 0 }, time: 0, extra: 0, pad: 0 }
}

fn send_mouse(flags: u32, dx: i32, dy: i32) -> u32 {
    let m = MouseInput { kind: 0, dx, dy, data: 0, flags, time: 0, extra: 0 };
    // SAFETY: MouseInput has the layout and size of INPUT (asserted above) and exactly one is passed.
    unsafe { SendInput(1, (&raw const m).cast(), INPUT_SIZE as i32) }
}

/// Tap of an unassigned key so releasing Alt does not open the app's menu.
pub fn mask_alt() {
    const UNASSIGNED: u16 = 0xE8;
    send_keys(&[key(UNASSIGNED, false), key(UNASSIGNED, true)]);
}

/// Modifiers the user still holds would change the meaning of the click.
fn release_modifiers() {
    let held: Vec<KeyInput> =
        [0xA0u16, 0xA1, 0xA2, 0xA3, 0xA4, 0xA5, 0x5B, 0x5C].into_iter().filter(|&vk| key_down(vk.into())).map(|vk| key(vk, true)).collect();
    if !held.is_empty() {
        send_keys(&held);
    }
}

pub fn cursor() -> POINT {
    let mut p = POINT::default();
    // SAFETY: p is a valid POINT to write to.
    unsafe { GetCursorPos(&mut p) };
    p
}

/// Normalised 0..65535 coordinate that the system maps back to exactly pixel x (rounded up).
fn absolute(x: i32, origin: i32, size: i32) -> i32 {
    let size = i64::from(size.max(1));
    ((i64::from(x) - i64::from(origin)) * 65536 + size - 1).div_euclid(size) as i32
}

/// The click whose cursor move has not been undone yet.
struct Moved {
    from: POINT,
    to: POINT,
    id: u32,
}
static MOVED: Mutex<Option<Moved>> = Mutex::new(None);

fn near(a: POINT, b: POINT) -> bool {
    (a.x - b.x).abs() <= 2 && (a.y - b.y).abs() <= 2
}

/// Remembers where the user's cursor was; if the previous click's restore is still pending, that is the place before that click.
fn remember_cursor(to: POINT) {
    let now = cursor();
    if let Ok(mut m) = MOVED.lock() {
        let (from, id) = match m.take() {
            Some(p) if near(now, p.to) => (p.from, p.id.wrapping_add(1)),
            Some(p) => (now, p.id.wrapping_add(1)),
            None => (now, 0),
        };
        *m = Some(Moved { from, to, id });
    }
}

/// Call after `perform` on the same thread: puts the cursor back after 350 ms unless the user has moved it. Moving it right after
/// the button-up made busy apps see press - move - release, i.e. a drag. With `restore` off the cursor stays at the click.
/// Returns what became of the cursor, for the log.
pub fn finish_cursor(restore: bool, guard: &Guard) -> &'static str {
    let pending = MOVED.lock().ok().and_then(|m| m.as_ref().map(|p| p.id));
    let Some(mine) = pending else { return "not used" };
    if restore {
        sleep(Duration::from_millis(350));
    }
    let Ok(mut m) = MOVED.lock() else { return "unknown" };
    // a newer click took the pending move over
    let Some(p) = m.take_if(|p| p.id == mine) else { return "left to the next click" };
    if !restore {
        "stays at the click"
    } else if !near(cursor(), p.to) {
        "moved by the user"
    } else if !guard.allows_at(p.from) {
        "not put back (excluded program)"
    } else if SetCursorPos(p.from.x, p.from.y) == 0 {
        "could not be put back"
    } else {
        "back"
    }
}

/// Posts Enter to the window under the point (no SendInput, so security software does not block it).
fn post_enter(p: POINT, guard: &Guard) -> bool {
    const WM_KEYDOWN: u32 = 0x100;
    const WM_KEYUP: u32 = 0x101;
    const VK_RETURN: usize = 0x0D;
    let w = WindowFromPoint(p);
    w != 0
        && guard.allows(&[w, win::root(w)])
        && post(w, WM_KEYDOWN, VK_RETURN, 1)
        && post(w, WM_KEYUP, VK_RETURN, 0xC000_0001_u32 as i32 as isize)
}

/// What became of a mouse click.
#[derive(Clone, Copy, Default)]
struct Clicked {
    sent: bool,
    /// The system refused the button events.
    blocked: bool,
    /// The guard did, before the button went down.
    refused: bool,
}

/// `at_press` runs right before the button goes down. The guard is asked before the first event and again before each press.
fn click(p: POINT, kind: Mod, guard: &Guard, at_press: impl FnOnce()) -> Clicked {
    const MOVE: u32 = 1;
    const ABSOLUTE: u32 = 0x8000;
    const VIRTUAL_DESK: u32 = 0x4000;
    const SM_X: i32 = 76;
    const SM_Y: i32 = 77;
    const SM_CX: i32 = 78;
    const SM_CY: i32 = 79;
    let (down, up) = if kind == Mod::Right { (8, 0x10) } else { (2, 4) };
    let pause = |ms| sleep(Duration::from_millis(ms));
    let refused = Clicked { refused: true, ..Clicked::default() };
    if !guard.allows_at(p) {
        return refused;
    }
    remember_cursor(p);
    release_modifiers();
    let (x, y) = (absolute(p.x, metric(SM_X), metric(SM_CX)), absolute(p.y, metric(SM_Y), metric(SM_CY)));
    if send_mouse(MOVE | ABSOLUTE | VIRTUAL_DESK, x, y) == 0 {
        store::info(&format!("click: SendInput(move) failed, error {}", last_error()));
        return Clicked::default();
    }
    pause(25);
    at_press();
    if !guard.allows_at(p) {
        return refused;
    }
    // Down and up as separate events with a gap: some controls (Explorer's tree, Electron title bars) only take it as a
    // click when they see the press before the release.
    let n_down = send_mouse(down, 0, 0);
    let err_down = if n_down == 0 { last_error() } else { 0 };
    pause(15);
    let n_up = send_mouse(up, 0, 0);
    let err_up = if n_up == 0 { last_error() } else { 0 };
    let blocked = n_down == 0 || n_up == 0;
    if blocked {
        store::info(&format!("click: SendInput down={n_down} (err {err_down}) up={n_up} (err {err_up}) - blocked (security software?)"));
    }
    if kind == Mod::Double {
        pause(40);
        // the first click may have brought an excluded program to the front
        if guard.allows_at(p) {
            send_mouse(down, 0, 0);
            pause(15);
            send_mouse(up, 0, 0);
        }
    }
    Clicked { sent: n_down + n_up > 0, blocked, refused: false }
}

/// What the system looked like when the button went down.
struct Probe {
    at: Instant,
    under: HWND,
    foreground: HWND,
    overlay_visible: bool,
    /// The keys of `KEYS` that are down; looked at only for `debug`.
    keys: Vec<&'static str>,
}

fn probe(p: POINT, overlay: HWND) -> Probe {
    const KEYS: [(i32, &str); 5] = [(0x0D, "Enter"), (0x20, "Space"), (0x10, "Shift"), (0x11, "Ctrl"), (0x12, "Alt")];
    let at = Instant::now();
    let keys = if store::debug() { KEYS.into_iter().filter(|k| key_down(k.0)).map(|k| k.1).collect() } else { Vec::new() };
    Probe { at, under: WindowFromPoint(p), foreground: win::foreground(), overlay_visible: win::is_visible(overlay), keys }
}

/// Windows drops simulated clicks on a window with a higher integrity level (UIPI), and SendInput does not report it.
fn outranks(target: Option<u32>, own: Option<u32>) -> bool {
    matches!((target, own), (Some(t), Some(o)) if t > o)
}

/// The log line about a grid click. Which programs were involved and which keys were down is only for `debug`.
fn describe(p: POINT, s: &Probe, target: Option<u32>, own: Option<u32>, key_at: Option<Instant>, debug: bool) -> String {
    let level = |l: Option<u32>| l.map_or("unknown".into(), |l| format!("{l:#x}"));
    let delay = key_at.map_or("unknown".into(), |k| format!("{}ms", s.at.saturating_duration_since(k).as_millis()));
    let mut line = format!(
        "grid click at {},{} integrity={} own={} overlay_visible={} key_to_press={delay}",
        p.x,
        p.y,
        level(target),
        level(own),
        s.overlay_visible,
    );
    if debug {
        let window = |h: HWND| format!("{} (pid {} {})", win::class_name(h), win::pid(h), win::process_name(win::pid(h)));
        let keys = if s.keys.is_empty() { "none".into() } else { s.keys.join("+") };
        line += &format!(" window={} foreground={} keys_down={keys}", window(s.under), window(s.foreground));
    }
    line
}

/// A mouse click at a screen point, whatever is there unless the guard stops it, with a log line about the circumstances. Blocks for
/// the click timing; `finish_cursor` then deals with the cursor. The flag: the window there has higher rights, so Windows dropped the
/// click. `key_at` = when the key was pressed.
pub fn click_at(p: POINT, kind: Mod, guard: &Guard, overlay: HWND, key_at: Option<Instant>) -> (Outcome, bool) {
    let mut seen = None;
    let Clicked { sent, blocked, refused } = click(p, kind, guard, || seen = Some(probe(p, overlay)));
    if refused {
        return (Outcome { sent, via: REFUSED, blocked }, false);
    }
    let Some(s) = seen else { return (Outcome { sent, via: "nothing", blocked }, false) };
    let (target, own) = (win::integrity(win::pid(s.under)), win::integrity(std::process::id()));
    let elevated = outranks(target, own);
    store::info(&describe(p, &s, target, own, key_at, store::debug()));
    let via = if elevated {
        "nothing (Windows drops clicks on programs with higher rights)"
    } else if sent {
        "mouse"
    } else {
        "nothing"
    };
    (Outcome { sent: sent && !elevated, via, blocked }, elevated)
}

pub fn kind_name(kind: Mod) -> &'static str {
    match kind {
        Mod::None => "Left",
        Mod::Right => "Right",
        Mod::Double => "Double",
    }
}

/// Blocks for the click timing; call on a worker thread (MTA). `finish_cursor` then deals with the cursor.
/// Without a live element it is always a mouse click at the centre.
pub fn perform(hint: &Elem, live: Option<&ElemRef>, kind: Mod, guard: &Guard) -> Outcome {
    let t0 = Instant::now();
    let r = hint.rect;
    let mut p = POINT { x: r.l + (r.r - r.l) / 2, y: r.t + (r.b - r.t) / 2 };
    if let Some((x, y)) = live.and_then(ElemRef::clickable_point) {
        if x >= r.l && x < r.r && y >= r.t && y < r.b {
            p = POINT { x, y };
        }
    }
    let item = is_item(hint.kind);
    // The element's default action, or for items without one (Explorer's navigation tree) Select + Enter.
    let own_action = || {
        let live = live?;
        if live.invoke() {
            Some("invoke")
        } else if item && live.select() && post_enter(p, guard) {
            Some("select+enter")
        } else {
            None
        }
    };
    let mut refused = !guard.allows_at(p);
    // A plain click only selects list and tree items, so a hint opens them like a link. No simulated mouse input needed.
    let mut via = if kind == Mod::None && item && !refused { own_action() } else { None };
    let mut blocked = false;
    if via.is_none() && !refused && r.r > r.l && r.b > r.t {
        let done = click(p, kind, guard, || ());
        (blocked, refused) = (done.blocked, done.refused);
        via = done.sent.then_some("mouse");
    }
    if via.is_none() && !refused && kind == Mod::None {
        via = own_action().or_else(|| live.is_some_and(ElemRef::any_pattern).then_some("pattern"));
    }
    let nothing = if refused { REFUSED } else { "nothing" };
    store::info(&format!(
        "act {} type={} rect={},{},{}x{} at {},{} via {} sent={} {}ms",
        kind_name(kind),
        hint.kind,
        r.l,
        r.t,
        r.r - r.l,
        r.b - r.t,
        p.x,
        p.y,
        via.unwrap_or(nothing),
        via.is_some(),
        t0.elapsed().as_millis()
    ));
    Outcome { sent: via.is_some(), via: via.unwrap_or(nothing), blocked }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn grid_click_line_names_programs_only_with_debug() {
        let at = Instant::now();
        let s = Probe { at, under: 0, foreground: 0, overlay_visible: false, keys: vec!["Enter", "Shift"] };
        let line = |debug| describe(POINT { x: 5, y: -7 }, &s, Some(0x3000), None, Some(at), debug);
        let plain = "grid click at 5,-7 integrity=0x3000 own=unknown overlay_visible=false key_to_press=0ms";
        assert_eq!(line(false), plain);
        assert_eq!(line(true), format!("{plain} window= (pid 0 ) foreground= (pid 0 ) keys_down=Enter+Shift"));
    }

    /// Whatever is in front of the test or has no name at all; no input is sent.
    #[test]
    fn guard() {
        const GONE: HWND = 0x7fff_fff0;
        assert!(Guard::default().allows(&[GONE]));
        assert!(!Guard::new(b"a.exe").allows(&[GONE]), "a program without a name");
        assert!(!Guard::new(b"a.exe").allows(&[0, GONE]));
    }

    #[test]
    fn only_a_higher_level_drops_clicks() {
        let [medium, high] = [Some(0x2000), Some(0x3000)];
        assert!(outranks(high, medium));
        assert!(!outranks(medium, medium) && !outranks(medium, high) && !outranks(None, medium) && !outranks(high, None));
    }

    /// The system computes pixel = value * size / 65536 (rounded down); every pixel must survive the round trip.
    #[test]
    fn absolute_coordinates_hit_the_exact_pixel() {
        for (origin, size) in [(0, 1), (0, 1366), (0, 1920), (-1920, 5760), (-1080, 3640)] {
            for x in origin..origin + size {
                assert_eq!(i64::from(absolute(x, origin, size)) * i64::from(size) / 65536 + i64::from(origin), i64::from(x));
            }
        }
    }
}
