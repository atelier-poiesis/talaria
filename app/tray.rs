//! The tray app: one thread, one message loop, asleep unless something happens.
#![allow(clippy::upper_case_acronyms)] // Win32 type names
use crate::ffi::*;
use crate::menu_ui;
use crate::session::{scripted_key, Shell, WM_FOREGROUND, WM_KEY, WM_USER_INPUT, WM_WORKER};
use crate::splash::Splash;
use crate::store::{self, error, info};
use crate::win;
use crate::win_ui::{last_error, post, Handle, Icon, Window};
use core::ffi::c_void;
use core::ptr::{null, null_mut};
use std::cell::RefCell;
use std::collections::VecDeque;
use std::io::Write;
use std::process::Command;
use std::sync::atomic::{AtomicU32, Ordering};
use std::time::{Duration, Instant, SystemTime};
use talaria_core::config::{self, Config, Theme};
use talaria_core::css::{self, Css};

const WM_CLOSE: u32 = 0x10;
/// Broadcast to all top-level windows, the hidden main window among them.
const WM_SETTINGCHANGE: u32 = 0x1A;
const WM_HOTKEY: u32 = 0x312;
const WM_TRAY: u32 = 0x8010;
const INFINITE: u32 = u32::MAX;

#[repr(C)]
struct MSG {
    hwnd: HWND,
    message: u32,
    w: usize,
    l: isize,
    time: u32,
    at: POINT,
    private: u32,
}

#[repr(C)]
struct NOTIFYICONDATAW {
    size: u32,
    hwnd: HWND,
    id: u32,
    flags: u32,
    callback: u32,
    icon: HANDLE,
    tip: [u16; 128],
    state: u32,
    state_mask: u32,
    info: [u16; 256],
    version: u32,
    info_title: [u16; 64],
    info_flags: u32,
    guid: GUID,
    balloon_icon: HANDLE,
}

#[repr(C)]
struct SHELLEXECUTEINFOW {
    size: u32,
    mask: u32,
    hwnd: HWND,
    verb: *const u16,
    file: *const u16,
    parameters: *const u16,
    directory: *const u16,
    show: i32,
    instance: HANDLE,
    id_list: *const c_void,
    class: *const u16,
    class_key: HANDLE,
    hot_key: u32,
    icon: HANDLE,
    process: HANDLE,
}
const _: () = assert!(size_of::<NOTIFYICONDATAW>() == 976 && size_of::<SHELLEXECUTEINFOW>() == 112);

#[link(name = "user32", kind = "raw-dylib")]
unsafe extern "system" {
    fn DefWindowProcW(h: HWND, msg: u32, w: usize, l: isize) -> isize;
    fn PeekMessageW(m: *mut MSG, h: HWND, min: u32, max: u32, remove: u32) -> BOOL;
    fn DispatchMessageW(m: *const MSG) -> isize;
    fn MsgWaitForMultipleObjectsEx(n: u32, handles: *const HANDLE, ms: u32, wake: u32, flags: u32) -> u32;
    fn RegisterWindowMessageW(name: *const u16) -> u32;
    fn ChangeWindowMessageFilterEx(h: HWND, msg: u32, action: u32, info: *mut c_void) -> BOOL;
    safe fn RegisterHotKey(h: HWND, id: i32, mods: u32, vk: u32) -> BOOL;
    safe fn UnregisterHotKey(h: HWND, id: i32) -> BOOL;
    safe fn SetForegroundWindow(h: HWND) -> BOOL;
    safe fn GetGuiResources(process: HANDLE, kind: u32) -> u32;
}

#[link(name = "shell32", kind = "raw-dylib")]
unsafe extern "system" {
    fn Shell_NotifyIconW(message: u32, data: *const NOTIFYICONDATAW) -> BOOL;
    fn ShellExecuteExW(info: *mut SHELLEXECUTEINFOW) -> BOOL;
}

#[link(name = "ole32", kind = "raw-dylib")]
unsafe extern "system" {
    fn CoInitializeEx(reserved: *const c_void, model: u32) -> HRESULT;
    safe fn CoUninitialize();
}

#[link(name = "kernel32", kind = "raw-dylib")]
unsafe extern "system" {
    fn CreateMutexW(security: *const c_void, owner: BOOL, name: *const u16) -> HANDLE;
    fn FindFirstChangeNotificationW(path: *const u16, subtree: BOOL, filter: u32) -> HANDLE;
    safe fn FindNextChangeNotification(h: HANDLE) -> BOOL;
    safe fn FindCloseChangeNotification(h: HANDLE) -> BOOL;
    safe fn GetCurrentProcess() -> HANDLE;
    fn GetProcessHandleCount(process: HANDLE, n: *mut u32) -> BOOL;
}

// ---- main window and message loop ----

/// Broadcast by Explorer when it (re)creates the taskbar.
static TASKBAR_CREATED: AtomicU32 = AtomicU32::new(0);

thread_local! {
    /// Messages for the app, in order. The window procedure only stores them, so the app never runs inside a callback.
    static INBOX: RefCell<VecDeque<(u32, usize, isize)>> = const { RefCell::new(VecDeque::new()) };
}

/// Is the text of a WM_SETTINGCHANGE "ImmersiveColorSet", which Windows sends when the theme changes?
///
/// # Safety
/// `l` is 0 or points to a NUL-terminated UTF-16 string.
unsafe fn is_color_change(l: isize) -> bool {
    let text = core::ptr::with_exposed_provenance::<u16>(l as usize);
    // SAFETY: reading stops at the first difference, so never beyond the terminating NUL.
    !text.is_null() && "ImmersiveColorSet\0".encode_utf16().enumerate().all(|(i, c)| unsafe { *text.add(i) } == c)
}

unsafe extern "system" fn main_proc(h: HWND, msg: u32, w: usize, l: isize) -> isize {
    // the text is only valid during this call, so it is checked here
    // SAFETY: the system passes a string or null with WM_SETTINGCHANGE, also across processes.
    if msg == WM_SETTINGCHANGE && unsafe { is_color_change(l) } {
        INBOX.with(|q| drop(q.try_borrow_mut().map(|mut q| q.push_back((msg, 0, 0)))));
        return 0;
    }
    let taskbar = TASKBAR_CREATED.load(Ordering::Relaxed);
    let ours = matches!(msg, WM_HOTKEY | WM_CLOSE | WM_TRAY | WM_WORKER | WM_KEY | WM_FOREGROUND | WM_USER_INPUT);
    if ours || (msg == taskbar && taskbar != 0) {
        INBOX.with(|q| drop(q.try_borrow_mut().map(|mut q| q.push_back((msg, w, l)))));
        return 0;
    }
    // SAFETY: plain forwarding of the arguments the system passed.
    unsafe { DefWindowProcW(h, msg, w, l) }
}

fn inbox_is_empty() -> bool {
    INBOX.with(|q| q.try_borrow().is_ok_and(|q| q.is_empty()))
}

fn next_message() -> Option<(u32, usize, isize)> {
    INBOX.with(|q| q.try_borrow_mut().ok()?.pop_front())
}

/// Dispatches everything in the thread's message queue; hooks run in here.
fn pump() {
    const PM_REMOVE: u32 = 1;
    let mut m = MSG { hwnd: 0, message: 0, w: 0, l: 0, time: 0, at: POINT::default(), private: 0 };
    // SAFETY: m is a valid MSG for both calls; a zero PeekMessage result leaves the loop.
    while unsafe { PeekMessageW(&mut m, 0, 0, 0, PM_REMOVE) } != 0 {
        // SAFETY: m was filled in by PeekMessageW.
        unsafe { DispatchMessageW(&m) };
    }
}

/// Sleeps until a message, the deadline or the change notification; true = look at the latter.
fn wait(watch: Option<&Watch>, deadline: Option<Instant>) -> bool {
    const WAIT_FAILED: u32 = u32::MAX;
    const QS_ALLINPUT: u32 = 0x4FF;
    const MWMO_INPUTAVAILABLE: u32 = 4;
    let ms = deadline.map_or(INFINITE, |d| {
        let left = d.saturating_duration_since(Instant::now());
        (left.as_micros().div_ceil(1000) as u32).min(INFINITE - 1)
    });
    let handles = [watch.map_or(0, |w| w.0)];
    // SAFETY: the pointer covers one handle, and n is 0 when there is none.
    let r = unsafe { MsgWaitForMultipleObjectsEx(watch.is_some().into(), handles.as_ptr(), ms, QS_ALLINPUT, MWMO_INPUTAVAILABLE) };
    if r == WAIT_FAILED {
        std::thread::sleep(Duration::from_millis(100)); // never spin
    }
    watch.is_some() && (r == 0 || r == WAIT_FAILED)
}

fn main_window() -> Option<Window> {
    const WS_EX_TOOLWINDOW: u32 = 0x80;
    Window::create("Talaria", main_proc, WS_EX_TOOLWINDOW)
}

// ---- tray icon, hotkey, folder watch ----

#[derive(Clone, Copy)]
enum Balloon {
    Info = 1,
    Warning = 2,
}

struct TrayIcon {
    hwnd: HWND,
    icon: Icon,
    tip: String,
}

fn copy_text(dst: &mut [u16], text: &str) {
    let room = dst.len().saturating_sub(1);
    for (d, c) in dst.iter_mut().zip(text.encode_utf16().take(room)) {
        *d = c;
    }
}

impl TrayIcon {
    const ADD: u32 = 0;
    const MODIFY: u32 = 1;
    const DELETE: u32 = 2;
    const SET_VERSION: u32 = 4;

    fn notify(&self, message: u32, balloon: Option<(Balloon, &str, &str)>) -> bool {
        const NIF_MESSAGE: u32 = 1;
        const NIF_ICON: u32 = 2;
        const NIF_TIP: u32 = 4;
        const NIF_INFO: u32 = 0x10;
        const NIF_SHOWTIP: u32 = 0x80;
        const NOTIFYICON_VERSION_4: u32 = 4;
        let mut d = NOTIFYICONDATAW {
            size: size_of::<NOTIFYICONDATAW>() as u32,
            hwnd: self.hwnd,
            id: 1,
            flags: NIF_MESSAGE | NIF_ICON | NIF_TIP | NIF_SHOWTIP,
            callback: WM_TRAY,
            icon: self.icon.h,
            tip: [0; 128],
            state: 0,
            state_mask: 0,
            info: [0; 256],
            version: NOTIFYICON_VERSION_4,
            info_title: [0; 64],
            info_flags: 0,
            guid: GUID(0, 0, 0, [0; 8]),
            balloon_icon: 0,
        };
        copy_text(&mut d.tip, &self.tip);
        if let Some((kind, title, text)) = balloon {
            d.flags |= NIF_INFO;
            d.info_flags = kind as u32;
            copy_text(&mut d.info_title, title);
            copy_text(&mut d.info, text);
        }
        // SAFETY: d is a fully initialised NOTIFYICONDATAW with NUL-terminated strings.
        unsafe { Shell_NotifyIconW(message, &d) != 0 }
    }
    fn add(&self) -> bool {
        // a busy Explorer can report a failure although it took the icon: then it can be modified
        (self.notify(Self::ADD, None) || self.notify(Self::MODIFY, None)) && self.notify(Self::SET_VERSION, None)
    }
    fn set_tip(&mut self, tip: String) {
        self.tip = tip;
        self.notify(Self::MODIFY, None);
    }
    fn balloon(&self, kind: Balloon, title: &str, text: &str) {
        self.notify(Self::MODIFY, Some((kind, title, text)));
    }
}

impl Drop for TrayIcon {
    fn drop(&mut self) {
        self.notify(Self::DELETE, None);
    }
}

struct Hotkey(HWND, i32);
const HINTS_ID: i32 = 0x7777;
const GRID_ID: i32 = 0x7778;

impl Hotkey {
    fn register(h: HWND, id: i32, mods: u32, vk: u32) -> Option<Hotkey> {
        const MOD_NOREPEAT: u32 = 0x4000;
        (RegisterHotKey(h, id, mods | MOD_NOREPEAT, vk) != 0).then_some(Hotkey(h, id))
    }
}
impl Drop for Hotkey {
    fn drop(&mut self) {
        UnregisterHotKey(self.0, self.1);
    }
}

/// Change notification for the data folder.
struct Watch(HANDLE);

impl Watch {
    fn new() -> Option<Watch> {
        const FILE_NAME: u32 = 1;
        const SIZE: u32 = 8;
        const LAST_WRITE: u32 = 0x10;
        let dir = wide(&store::dir().to_string_lossy());
        // SAFETY: dir is NUL-terminated.
        let h = unsafe { FindFirstChangeNotificationW(dir.as_ptr(), 0, FILE_NAME | SIZE | LAST_WRITE) };
        if h == -1 || h == 0 {
            error(&format!("hints.css watch: error {}", last_error()));
            return None;
        }
        Some(Watch(h))
    }
}
impl Drop for Watch {
    fn drop(&mut self) {
        FindCloseChangeNotification(self.0);
    }
}

/// hints.css: notices real changes of the file and reads it. Writes to the log in the same folder wake it up too, but change nothing.
struct StyleFile {
    watch: Option<Watch>,
    /// Size and time seen last.
    seen: Option<(u64, SystemTime)>,
    /// When to read the file, and how often that failed because an editor held it.
    due: Option<Instant>,
    tries: u32,
}

impl StyleFile {
    /// Creates the file if it is missing; the first `poll` reads it.
    fn new() -> StyleFile {
        if let Err(e) = store::ensure_css() {
            error(&format!("creating hints.css: {e}"));
        }
        StyleFile { watch: Watch::new(), seen: store::css_stamp(), due: Some(Instant::now()), tries: 0 }
    }

    fn on_folder_change(&mut self) {
        // re-arm first, so a change during the check below is not missed
        if self.watch.as_ref().is_some_and(|w| FindNextChangeNotification(w.0) == 0) {
            error(&format!("hints.css watch: error {}", last_error()));
            self.watch = None;
        }
        let now = store::css_stamp();
        if now.is_some() && now != self.seen {
            self.seen = now;
            self.tries = 0;
            self.due = Some(Instant::now() + Duration::from_millis(200));
        }
    }

    /// The new style or an error message, once a pending change is due. While an editor holds the file, tries again every 50 ms.
    fn poll(&mut self) -> Option<Result<Css, String>> {
        self.due.take_if(|d| *d <= Instant::now())?;
        let text = match store::read_once(&store::css_path()) {
            Ok(t) => t,
            Err(_) if self.tries < 7 => {
                self.tries += 1;
                self.due = Some(Instant::now() + Duration::from_millis(50));
                return None;
            }
            Err(e) => {
                let e = format!("cannot read hints.css: {e}");
                error(&e);
                return Some(Err(e));
            }
        };
        let css = css::parse(&text);
        for w in &css.warnings {
            info(&format!("hints.css warning: {}", store::css_msg(w)));
        }
        if let Some(e) = &css.error {
            let e = store::css_msg(e);
            error(&format!("hints.css: {e} (keeping the previous style)"));
            return Some(Err(e));
        }
        info(&format!("hints.css reloaded ({} warnings)", css.warnings.len()));
        Some(Ok(css))
    }
}

fn open_in_notepad(path: &std::path::Path) {
    if let Err(e) = Command::new("notepad.exe").arg(path).spawn() {
        let file = path.file_name().unwrap_or_default().to_string_lossy();
        error(&format!("open {file}: {e}"));
    }
}

/// Opens hints.css with its associated program, else with Notepad. On its own thread: the shell wants an STA.
fn open_css() {
    const COINIT_APARTMENTTHREADED: u32 = 2;
    const SEE_MASK_NOASYNC: u32 = 0x100;
    const SEE_MASK_FLAG_NO_UI: u32 = 0x400;
    const SW_SHOWNORMAL: i32 = 1;
    let work = || {
        let path = store::css_path();
        if let Err(e) = store::ensure_css() {
            error(&format!("open hints css: {e}"));
        }
        let (verb, file) = (wide("open"), wide(&path.to_string_lossy()));
        let mut s = SHELLEXECUTEINFOW {
            size: size_of::<SHELLEXECUTEINFOW>() as u32,
            mask: SEE_MASK_NOASYNC | SEE_MASK_FLAG_NO_UI,
            hwnd: 0,
            verb: verb.as_ptr(),
            file: file.as_ptr(),
            parameters: null(),
            directory: null(),
            show: SW_SHOWNORMAL,
            instance: 0,
            id_list: null(),
            class: null(),
            class_key: 0,
            hot_key: 0,
            icon: 0,
            process: 0,
        };
        // SAFETY: the strings outlive the call; COM is joined and left on this thread only.
        let opened = unsafe {
            let joined = CoInitializeEx(null(), COINIT_APARTMENTTHREADED) >= 0;
            let opened = ShellExecuteExW(&mut s) != 0;
            if joined {
                CoUninitialize();
            }
            opened
        };
        if !opened {
            open_in_notepad(&path);
        }
    };
    if let Err(e) = std::thread::Builder::new().name("open-css".into()).spawn(work) {
        error(&format!("open hints css: {e}"));
    }
}

// ---- the app ----

/// Logs and returns what is wrong with the hotkeys in the INI.
fn invalid_hotkeys(cfg: &Config) -> Vec<String> {
    let mut all = Vec::new();
    for (key, bad, used) in [("hotkey", &cfg.bad_hotkey, &cfg.hotkey), ("grid_hotkey", &cfg.bad_grid_hotkey, &cfg.grid_hotkey)] {
        if let Some(bad) = bad {
            let text = format!("invalid {key} '{}', using {}", String::from_utf8_lossy(bad), String::from_utf8_lossy(used));
            error(&text);
            all.push(text);
        }
    }
    all
}

/// Fields are dropped top to bottom: hooks and overlay, hotkeys, tray icon, and the main window last.
struct App {
    shell: Shell,
    hotkey: Option<Hotkey>,
    grid_hotkey: Option<Hotkey>,
    tray: TrayIcon,
    /// What the tray icon shows.
    theme: Theme,
    style: StyleFile,
    /// Retry of the tray icon while Explorer is still starting: (when, attempts left).
    tray_retry: Option<(Instant, u32)>,
    splash: Option<Splash>,
    paused: bool,
    blocked_shown: bool,
    elevated_shown: bool,
    quit: bool,
    window: Window,
}

const TRAY_RETRY: Duration = Duration::from_secs(2);

impl App {
    fn new() -> Option<App> {
        let cfg = store::load_or_create_config();
        invalid_hotkeys(&cfg);
        // SAFETY: the name is NUL-terminated.
        TASKBAR_CREATED.store(unsafe { RegisterWindowMessageW(wide("TaskbarCreated").as_ptr()) }, Ordering::Relaxed);
        let window = main_window()?;
        let hwnd = window.hwnd();
        const MSGFLT_ALLOW: u32 = 1;
        // Explorer's broadcast must get through even when Talaria runs elevated.
        // SAFETY: the optional last argument may be null.
        unsafe { ChangeWindowMessageFilterEx(hwnd, TASKBAR_CREATED.load(Ordering::Relaxed), MSGFLT_ALLOW, null_mut()) };
        let theme = store::theme(cfg.theme);
        Some(App {
            theme,
            shell: Shell::new(hwnd, cfg, store::default_css(), None)?,
            hotkey: None,
            grid_hotkey: None,
            tray: TrayIcon { hwnd, icon: Icon::small(theme), tip: String::new() },
            style: StyleFile::new(),
            tray_retry: None,
            splash: None,
            paused: false,
            blocked_shown: false,
            elevated_shown: false,
            quit: false,
            window,
        })
    }

    fn hotkey_text(&self) -> String {
        String::from_utf8_lossy(&self.shell.config().hotkey).into_owned()
    }
    fn grid_hotkey_text(&self) -> String {
        String::from_utf8_lossy(&self.shell.config().grid_hotkey).into_owned()
    }
    fn active_tip(&self) -> String {
        format!("Talaria \u{2014} {} for hints, {} for the grid", self.hotkey_text(), self.grid_hotkey_text())
    }

    fn start(&mut self) {
        self.tray.tip = self.active_tip();
        self.add_tray_icon(10);
        self.register_hotkeys(true);
        self.poll_style();
        self.shell.prewarm();
        self.log_settings("started");
        self.splash = Splash::show(self.theme); // last: everything works by now
    }

    fn log_settings(&self, event: &str) {
        let alphabet = String::from_utf8_lossy(&self.shell.config().alphabet).into_owned();
        info(&format!("{event}, hotkey={} grid_hotkey={} alphabet={alphabet}", self.hotkey_text(), self.grid_hotkey_text()));
    }

    fn run(&mut self) {
        while !self.quit {
            pump();
            while let Some((msg, w, l)) = next_message() {
                self.on_message(msg, w, l);
            }
            self.shell.tick();
            self.tick();
            let deadline = [self.shell.deadline(), self.style.due, self.tray_retry.map(|r| r.0), self.splash.as_ref().map(|s| s.due)];
            let deadline = deadline.into_iter().flatten().min();
            if !self.quit && inbox_is_empty() && wait(self.style.watch.as_ref(), deadline) {
                self.style.on_folder_change();
            }
        }
    }

    fn on_message(&mut self, msg: u32, w: usize, l: isize) {
        const WM_CONTEXTMENU: isize = 0x7B;
        match msg {
            WM_HOTKEY if !self.paused && w == GRID_ID as usize => self.shell.on_grid_hotkey(),
            WM_HOTKEY if !self.paused => self.shell.on_hotkey(),
            WM_CLOSE => self.quit = true,
            WM_TRAY if l & 0xFFFF == WM_CONTEXTMENU => self.menu(w as u16 as i16, (w >> 16) as u16 as i16),
            WM_TRAY | WM_HOTKEY => {}
            WM_WORKER | WM_KEY | WM_FOREGROUND | WM_USER_INPUT => self.shell.on_message(msg, w, l),
            WM_SETTINGCHANGE => self.apply_theme(),
            _ => self.add_tray_icon(10), // TaskbarCreated
        }
    }

    fn tick(&mut self) {
        self.poll_style();
        if let Some((_, tries)) = self.tray_retry.filter(|r| r.0 <= Instant::now()) {
            self.add_tray_icon(tries);
        }
        self.splash.take_if(|s| !s.tick());
        self.warn_elevated();
        if std::mem::take(&mut self.shell.click_blocked) && !self.blocked_shown {
            self.blocked_shown = true;
            self.tray.balloon(
                Balloon::Warning,
                "Talaria: click was blocked",
                "Windows refused Talaria's simulated mouse click. Security software (e.g. 360 Total Security) usually does this: \
                 add Talaria.exe to its trusted list. Talaria used the element's own action instead where it could.",
            );
        }
    }

    /// Windows ignores clicks on windows of programs with higher rights; said once per run.
    fn warn_elevated(&mut self) {
        if std::mem::take(&mut self.shell.click_elevated) && !self.elevated_shown {
            self.elevated_shown = true;
            self.tray.balloon(
                Balloon::Warning,
                "Talaria: Windows ignored the click",
                "The window there belongs to a program running as administrator. Exit Talaria and start it as administrator to click it.",
            );
        }
    }

    /// At logon Explorer may not take the icon yet; try again every 2 s, `tries` more times.
    fn add_tray_icon(&mut self, tries: u32) {
        self.tray_retry = None;
        if !self.tray.add() {
            if tries > 0 {
                self.tray_retry = Some((Instant::now() + TRAY_RETRY, tries - 1));
            } else {
                error("the tray icon could not be added");
            }
        }
    }

    /// Takes the hotkeys that are not registered yet, each on its own; one balloon names those that another program owns.
    /// True = Talaria has both.
    fn register_hotkeys(&mut self, announce: bool) -> bool {
        let (h, cfg) = (self.window.hwnd(), self.shell.config());
        let mut taken = Vec::new();
        for (slot, id, mods, vk, text, key) in [
            (&mut self.hotkey, HINTS_ID, cfg.mods, cfg.vk, &cfg.hotkey, "hotkey"),
            (&mut self.grid_hotkey, GRID_ID, cfg.grid_mods, cfg.grid_vk, &cfg.grid_hotkey, "grid_hotkey"),
        ] {
            if slot.is_none() {
                *slot = Hotkey::register(h, id, mods, vk);
                let code = last_error();
                if slot.is_none() {
                    taken.push(format!("{key} {} (error {code})", String::from_utf8_lossy(text)));
                }
            }
        }
        if !taken.is_empty() {
            let text =
                format!("Already in use: {}. Talaria keeps running; choose another key in the config and reload it.", taken.join(" and "));
            error(&text);
            self.tray.balloon(Balloon::Warning, "Talaria: hotkey taken", &text);
        } else if announce {
            self.tray.balloon(Balloon::Info, "Talaria", &self.active_tip());
        }
        taken.is_empty()
    }

    /// False = the file has an error, which a balloon names.
    fn poll_style(&mut self) -> bool {
        match self.style.poll() {
            Some(Ok(css)) => self.shell.set_css(css),
            Some(Err(e)) => {
                self.tray.balloon(Balloon::Warning, "Talaria: hints.css", &format!("{e} \u{2014} keeping the previous look"));
                return false;
            }
            None => {}
        }
        true
    }

    /// Resolves the theme anew and changes the tray icon if the result is another one.
    fn apply_theme(&mut self) {
        let theme = store::theme(self.shell.config().theme);
        if theme != self.theme {
            self.theme = theme;
            let old = std::mem::replace(&mut self.tray.icon, Icon::small(theme));
            self.tray.notify(TrayIcon::MODIFY, None);
            drop(old); // only after the shell has the new one
        }
    }

    // ---- menu ----

    fn menu(&mut self, x: i16, y: i16) {
        // The menu runs a modal loop that does not serve sessions: a keyboard hook left installed would lock the keyboard.
        self.shell.pause();
        self.splash = None; // it could not fade meanwhile
        self.apply_theme();
        let (persistent, restore_cursor) = (self.shell.config().persistent, self.shell.config().restore_cursor);
        let items = menu_ui::items(self.paused, store::startup_enabled(), persistent, restore_cursor, &self.hotkey_text());
        let h = self.window.hwnd();
        // Without the foreground the menu would not close when the user clicks elsewhere; the extra message is part of the same recipe.
        SetForegroundWindow(h);
        let chosen = menu_ui::track(x.into(), y.into(), &items, self.theme).unwrap_or_else(|| menu_ui::track_native(h, x.into(), y.into(), &items));
        post(h, 0, 0, 0);
        match chosen.unwrap_or(0) {
            menu_ui::PAUSE => self.set_paused(!self.paused),
            menu_ui::STARTUP => {
                if let Err(e) = store::toggle_startup() {
                    error(&format!("startup toggle: error {e}"));
                }
            }
            menu_ui::PERSISTENT => self.set_persistent(!persistent),
            menu_ui::CURSOR => self.set_restore_cursor(!restore_cursor),
            menu_ui::CONFIG => open_in_notepad(&store::ini_path()),
            menu_ui::CSS => open_css(),
            menu_ui::RELOAD => self.reload(),
            menu_ui::EXIT => self.quit = true,
            _ => {}
        }
    }

    /// Reads talaria.ini and hints.css again. An unreadable INI changes nothing: the defaults would drop the `exclude` list.
    fn reload(&mut self) {
        self.shell.pause(); // no hook may be installed while a file is read
        let cfg = match store::reload_config() {
            Ok(cfg) => cfg,
            Err(e) => {
                let text = format!("cannot read talaria.ini: {e}");
                error(&text);
                self.tray.balloon(Balloon::Warning, "Talaria: settings not reloaded", &text);
                return;
            }
        };
        let invalid = invalid_hotkeys(&cfg);
        self.shell.set_config(cfg);
        self.apply_theme();
        self.log_settings("settings reloaded");
        // both are released before either is taken, so they can swap keys
        self.hotkey = None;
        self.grid_hotkey = None;
        self.style = StyleFile::new();
        let mut fine = self.poll_style();
        if !invalid.is_empty() {
            self.tray.balloon(Balloon::Warning, "Talaria: invalid setting", &invalid.join("; "));
            fine = false;
        }
        if !self.paused {
            self.tray.set_tip(self.active_tip());
            fine &= self.register_hotkeys(false);
        }
        if fine {
            self.tray.balloon(Balloon::Info, "Talaria: settings reloaded", &self.tray.tip);
        }
    }

    fn set_paused(&mut self, paused: bool) {
        self.paused = paused;
        if paused {
            self.shell.pause();
            self.hotkey = None;
            self.grid_hotkey = None;
            self.tray.set_tip("Talaria \u{2014} paused".into());
        } else {
            self.tray.set_tip(self.active_tip());
            self.register_hotkeys(false);
        }
    }

    fn set_persistent(&mut self, on: bool) {
        self.shell.set_persistent(on);
        if let Err(e) = store::save_flag("persistent", on) {
            error(&format!("saving persistent setting: {e}"));
        }
        info(&format!("persistent hints {}", if on { "on" } else { "off" }));
    }

    fn set_restore_cursor(&mut self, on: bool) {
        self.shell.set_restore_cursor(on);
        if let Err(e) = store::save_flag("restore_cursor", on) {
            error(&format!("saving restore_cursor setting: {e}"));
        }
        info(&format!("keep cursor position {}", if on { "on" } else { "off" }));
    }
}

pub fn run() -> i32 {
    const ERROR_ALREADY_EXISTS: u32 = 183;
    let name = wide("Local\\talaria-single-instance");
    // SAFETY: the name is NUL-terminated.
    let mutex = unsafe { CreateMutexW(null(), 1, name.as_ptr()) };
    if mutex == 0 || last_error() == ERROR_ALREADY_EXISTS {
        return 0;
    }
    let _single_instance = Handle(mutex);
    store::enable_log();
    store::log_panics();
    let Some(mut app) = App::new() else {
        error(&format!("start failed: error {}", last_error()));
        return 1;
    };
    app.start();
    app.run();
    0
}

// ---- smoke test ----

fn counts() -> Counts {
    let (me, mut handles) = (GetCurrentProcess(), 0);
    // SAFETY: handles is valid to write to.
    unsafe { GetProcessHandleCount(me, &mut handles) };
    (handles, GetGuiResources(me, 0), GetGuiResources(me, 1))
}

/// `--smoke <window>`: runs the real session code against a window without hotkey, tray icon, hooks, input or anything visible.
/// Needs TALARIA_HOME. Fails when a round misbehaves or handles, GDI or USER objects grow.
pub fn smoke(args: &[String]) -> i32 {
    let say = |text: &str| drop(writeln!(std::io::stdout(), "{text}"));
    let target = args.get(1).and_then(|s| win::find(s));
    let (Some(target), true) = (target, std::env::var_os("TALARIA_HOME").is_some()) else {
        say("--smoke <hwnd|process|title:text> needs an open window and TALARIA_HOME");
        return 2;
    };
    store::enable_log();
    let first = counts();
    match smoke_rounds(target) {
        Err(e) => {
            say(&format!("SMOKE FAILED {e}"));
            1
        }
        Ok((report, base, end)) => {
            let grew = end.0 > base.0 + 3 || end.1 > base.1 || end.2 > base.2;
            say(&report);
            say(&format!("handles/GDI/USER at start {first:?}, after {WARM_ROUNDS} warm-up rounds {base:?}, after {ROUNDS} more {end:?}"));
            say(if grew { "SMOKE FAILED objects grew" } else { "SMOKE OK" });
            grew.into()
        }
    }
}

const WARM_ROUNDS: u32 = 8;
const ROUNDS: u32 = 50;
const ESC: u32 = 0x1B;
type Counts = (u32, u32, u32);

fn smoke_rounds(target: HWND) -> Result<(String, Counts, Counts), String> {
    let mut cfg = store::load_or_create_config();
    cfg.persistent = true;
    let window = main_window().ok_or("no main window")?;
    let mut shell = Shell::new(window.hwnd(), cfg, store::default_css(), Some(target)).ok_or("no overlay window")?;
    let mut style = StyleFile::new();
    shell.set_css(style.poll().ok_or("hints.css was not read")??);
    shell.prewarm();
    smoke_exclude(window.hwnd(), target)?;
    smoke_config(&mut shell)?;
    let settled = || {
        std::thread::sleep(Duration::from_millis(300)); // finished worker threads release their last handles
        counts()
    };
    let (mut base, mut report) = (counts(), String::new());
    for round in 0..WARM_ROUNDS + ROUNDS {
        if round == WARM_ROUNDS {
            base = settled();
        }
        let done = match round % 4 {
            0 => smoke_typing(&mut shell).map(|text| report = text),
            1 => smoke_action(&mut shell, window.hwnd(), target),
            2 => smoke_grid(&mut shell),
            _ => smoke_style(&mut shell, &mut style),
        };
        done.map_err(|e| format!("round {round}: {e}"))?;
        turn(&mut shell, None, "end", |s, _| s.is_idle())?;
        if shell.overlay.bitmap().is_some() {
            return Err(format!("round {round}: the overlay bitmap was not released"));
        }
    }
    Ok((report, base, settled()))
}

/// A scripted key press and release; it has to be swallowed.
fn tap(vk: u32) -> Result<(), String> {
    let swallowed = scripted_key(vk, true, false) && scripted_key(vk, false, false);
    swallowed.then_some(()).ok_or(format!("key {vk:#x} was not swallowed"))
}

fn label_keys(shell: &Shell) -> Vec<u32> {
    shell.label_letters(0).iter().map(|c| c.to_ascii_uppercase().into()).collect()
}

/// (number, checksum) of the painted pixels; transparent ones are left out, so the size of the bitmap does not matter.
fn picture(shell: &mut Shell) -> (usize, u64) {
    let px = shell.overlay.bitmap().map(|b| b.2).unwrap_or_default();
    px.iter().filter(|&&p| p != 0).fold((0, 0), |(n, sum), &p| (n + 1, (sum ^ u64::from(p)).wrapping_mul(0x100_0000_01B3)))
}

/// Hints open; first letter, Backspace, Shift and back must give the first picture again; Esc.
fn smoke_typing(shell: &mut Shell) -> Result<String, String> {
    const BACKSPACE: u32 = 0x08;
    const SHIFT: u32 = 0xA0;
    shell.on_hotkey();
    turn(shell, None, "hints", |s, _| s.is_visible())?;
    let all = picture(shell);
    let (w, h, _) = shell.overlay.bitmap().ok_or("no overlay bitmap")?;
    let mut fewer = all;
    let keys = label_keys(shell);
    if let [first, _, ..] = keys[..] {
        tap(first)?;
        turn(shell, None, "redraw", |_, _| true)?;
        fewer = picture(shell);
        tap(BACKSPACE)?;
        turn(shell, None, "redraw", |_, _| true)?;
    }
    // a key remapper's (injected) Shift counts like a physical one
    let mut shifted = [(0, 0); 4];
    for ((down, injected), seen) in [(true, false), (false, false), (true, true), (false, true)].into_iter().zip(&mut shifted) {
        scripted_key(SHIFT, down, injected);
        turn(shell, None, "redraw", |_, _| true)?;
        *seen = picture(shell);
    }
    let report = format!("bitmap {w}x{h}, painted pixels {} (first letter typed: {})", all.0, fewer.0);
    if all.0 == 0 || fewer.0 == 0 || fewer.0 > all.0 || shifted[0] == all || shifted[1] != all || shifted[2..] != shifted[..2] {
        return Err(format!("wrong picture: {report}, Shift down/up, physical then injected {shifted:?}, first {all:?}"));
    }
    tap(ESC)?;
    Ok(report)
}

/// The hotkey cancels a running collection. A completed label acts (dry), then a key press by the user ends the persistent chain;
/// without one the hints open again, survive injected keys and foreground events of their own window, and end with another window's.
fn smoke_action(shell: &mut Shell, main: HWND, target: HWND) -> Result<(), String> {
    shell.on_hotkey();
    shell.on_hotkey();
    if !shell.is_idle() {
        return Err("the hotkey did not cancel the collection".into());
    }
    for take_over in [true, false] {
        shell.on_hotkey();
        turn(shell, None, "hints", |s, _| s.is_visible())?;
        label_keys(shell).into_iter().try_for_each(tap)?;
        turn(shell, None, "gap after the action", |s, _| s.in_gap())?;
        if scripted_key(ESC, true, true) || (take_over && scripted_key(ESC, true, false)) {
            return Err("a key was swallowed between two sessions".into());
        }
        turn(shell, None, "end of the gap", |s, _| if take_over { s.is_idle() } else { s.is_visible() })?;
    }
    let swallowed = scripted_key(ESC, true, true);
    post(main, WM_FOREGROUND, 0, target);
    turn(shell, None, "message", |_, _| true)?;
    if swallowed || !shell.is_visible() {
        return Err("an injected key or the target's own foreground event ended the session".into());
    }
    post(main, WM_FOREGROUND, 0, main);
    Ok(())
}

/// The grid replaces a running collection; zooming in and out, Shift, Tab through all monitors; Enter acts (dry), the hotkey closes.
fn smoke_grid(shell: &mut Shell) -> Result<(), String> {
    let [u, k, enter, tab, backspace, shift] = [0x55, 0x4B, 0x0D, 0x09, 0x08, 0xA0];
    shell.on_hotkey();
    shell.on_grid_hotkey();
    if !shell.is_visible() {
        return Err("the grid did not open".into());
    }
    let first = picture(shell);
    let press = |shell: &mut Shell, vk: u32| {
        tap(vk)?;
        turn(shell, None, "redraw", |_, _| true)?;
        Ok::<_, String>(picture(shell))
    };
    let zoomed = press(shell, u)?;
    let back = press(shell, backspace)?;
    // the keypad's 7 and 0, with NumLock and without
    for (seven, zero) in [(0x67, 0x60), (0x24, 0x2D)] {
        if press(shell, seven)? != zoomed || press(shell, zero)? != first {
            return Err(format!("keypad key {seven:#x} or {zero:#x} does not work like its letter key"));
        }
    }
    if first.0 == 0 || zoomed.0 == 0 || zoomed.0 >= first.0 || back != first {
        return Err(format!("wrong grid: {first:?}, zoomed {zoomed:?}, back {back:?}"));
    }
    scripted_key(shift, true, false);
    turn(shell, None, "redraw", |_, _| true)?;
    let shifted = picture(shell);
    scripted_key(shift, false, false);
    if shifted == first {
        return Err("Shift did not change the grid".into());
    }
    for _ in win::monitors() {
        press(shell, k)?;
        press(shell, tab)?;
    }
    if picture(shell) != first {
        return Err("Tab did not come back to the first monitor".into());
    }
    for _ in 0..12 {
        press(shell, k)?; // far beyond the smallest area
    }
    tap(enter)?;
    turn(shell, None, "end of the action", |s, _| s.is_idle())?;
    shell.on_grid_hotkey();
    shell.on_grid_hotkey();
    if !shell.is_idle() {
        return Err("the grid's hotkey did not close it".into());
    }
    Ok(())
}

/// With the target's program on the `exclude` list both hotkeys do nothing. With another one listed (this very program) the grid opens,
/// survives a foreground event of the target, and closes when the listed program comes to the front; so does the persistent chain.
fn smoke_exclude(main: HWND, target: HWND) -> Result<(), String> {
    let shell = |h: HWND| {
        let mut cfg = store::load_config();
        cfg.persistent = true;
        cfg.exclude = win::process_name(win::pid(h)).into_bytes();
        Shell::new(main, cfg, store::default_css(), Some(target)).ok_or("no overlay window")
    };
    let mut listed = shell(target)?;
    listed.on_hotkey();
    listed.on_grid_hotkey();
    if !listed.is_idle() {
        return Err("a hotkey worked in an excluded program".into());
    }
    drop(listed);

    let mut other = shell(main)?;
    other.on_grid_hotkey();
    post(main, WM_FOREGROUND, 0, target);
    turn(&mut other, None, "message", |_, _| true)?;
    if !other.is_visible() {
        return Err("the grid did not open, or closed for a program that is not excluded".into());
    }
    post(main, WM_FOREGROUND, 0, main);
    turn(&mut other, None, "end of the grid", |s, _| s.is_idle())?;
    other.on_hotkey();
    turn(&mut other, None, "hints", |s, _| s.is_visible())?;
    label_keys(&other).into_iter().try_for_each(tap)?;
    turn(&mut other, None, "gap after the action", |s, _| s.in_gap())?;
    post(main, WM_FOREGROUND, 0, main);
    turn(&mut other, None, "message", |_, _| true)?;
    if !other.is_idle() {
        return Err("an excluded program in front did not end the persistent chain".into());
    }
    Ok(())
}

/// New settings close the hints; the next ones have labels of the new alphabet, with glyphs of their own.
fn smoke_config(shell: &mut Shell) -> Result<(), String> {
    let mut seen = Vec::new();
    for extra in ["", "\nalphabet=0123456789\n", ""] {
        let ini = [std::fs::read(store::ini_path()).map_err(|e| e.to_string())?, extra.into()].concat();
        shell.set_config(config::parse(&ini));
        if !shell.is_idle() {
            return Err("new settings did not close the hints".into());
        }
        shell.on_hotkey();
        turn(shell, None, "hints", |s, _| s.is_visible())?;
        seen.push((shell.label_letters(0), picture(shell)));
    }
    let digits = seen[1].0.iter().all(u8::is_ascii_digit);
    if !digits || seen[0].1 == seen[1].1 || seen[0] != seen[2] {
        return Err(format!("wrong labels after a change of the alphabet: {seen:?}"));
    }
    let mut cfg = store::load_config();
    cfg.persistent = true; // as before
    shell.set_config(cfg);
    Ok(())
}

/// Saving hints.css while hints are open repaints them: with a broken file (nothing changes), a dimmed background and wide
/// shadows, and the default again.
fn smoke_style(shell: &mut Shell, style: &mut StyleFile) -> Result<(), String> {
    let path = store::css_path();
    let save = |text: &[u8]| std::fs::write(&path, text).map_err(|e| e.to_string());
    let default = std::fs::read(&path).map_err(|e| e.to_string())?;
    shell.on_hotkey();
    turn(shell, None, "hints", |s, _| s.is_visible())?;
    let before = picture(shell);
    let mut reload = |shell: &mut Shell, text: &[u8]| {
        save(text)?;
        let mut broken = false;
        turn(shell, Some(style), "reload", |_, loaded| {
            broken = loaded == Some(false);
            loaded.is_some()
        })?;
        turn(shell, None, "redraw", |_, _| true)?;
        Ok::<_, String>((broken, picture(shell)))
    };
    if reload(shell, b".h { color: ")? != (true, before) {
        return Err("a broken hints.css changed the look".into());
    }
    let extra: &[u8] = b"\n.overlay { background: rgba(0, 0, 0, 0.3); }\n.h { box-shadow: 3px 4px 9px 2px rgba(0, 0, 0, 0.5); }\n";
    let dimmed = reload(shell, &[&default, extra].concat())?;
    let size = shell.overlay.bitmap().map_or(0, |b| b.2.len());
    if dimmed.0 || dimmed.1 .0 != size {
        return Err(format!("dimmed overlay: {dimmed:?} of {size} pixels"));
    }
    let after = reload(shell, &default)?;
    if after != (false, before) {
        return Err(format!("default look again: {after:?} instead of {before:?}"));
    }
    tap(ESC)
}

/// Runs the message loop (at least once) until `done`, for at most 10 s. `done` also gets the outcome of a style reload.
fn turn(
    shell: &mut Shell,
    mut style: Option<&mut StyleFile>,
    what: &str,
    mut done: impl FnMut(&Shell, Option<bool>) -> bool,
) -> Result<(), String> {
    let limit = Instant::now() + Duration::from_secs(10);
    loop {
        pump();
        while let Some((msg, w, l)) = next_message() {
            shell.on_message(msg, w, l);
        }
        shell.tick();
        let loaded = style.as_mut().and_then(|s| s.poll()).map(|r| r.map(|css| shell.set_css(css)).is_ok());
        if done(shell, loaded) {
            return Ok(());
        }
        if Instant::now() > limit {
            return Err(format!("no {what} within 10 s"));
        }
        let deadline = [shell.deadline(), style.as_ref().and_then(|s| s.due), Some(limit)].into_iter().flatten().min();
        if wait(style.as_ref().and_then(|s| s.watch.as_ref()), deadline) {
            if let Some(s) = &mut style {
                s.on_folder_change();
            }
        }
    }
}
