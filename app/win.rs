//! Window queries shared by collect, act, tray and the command line.
use crate::ffi::*;
use std::ffi::c_void;
use std::os::windows::io::{AsRawHandle, FromRawHandle, IntoRawHandle, OwnedHandle};
use talaria_core::chain::Foreground;
use talaria_core::config::may_act;
use talaria_core::geom::{intersect, Rect};

const GA_ROOT: u32 = 2;
const MONITOR_DEFAULTTONEAREST: u32 = 2;
const DWMWA_CLOAKED: u32 = 14;
const PER_MONITOR_AWARE_V2: isize = -4;
const PROCESS_QUERY_LIMITED_INFORMATION: u32 = 0x1000;
const STD_OUTPUT_HANDLE: u32 = -11i32 as u32;
const STD_ERROR_HANDLE: u32 = -12i32 as u32;
const ATTACH_PARENT_PROCESS: u32 = u32::MAX;
const FILE_TYPE_UNKNOWN: u32 = 0;

#[repr(C)]
struct MonitorInfo {
    size: u32,
    monitor: RECT,
    work: RECT,
    flags: u32,
}

const WM_NULL: u32 = 0;
const SMTO_ABORTIFHUNG: u32 = 2;

type EnumProc = unsafe extern "system" fn(HWND, isize) -> BOOL;
type MonitorProc = unsafe extern "system" fn(HANDLE, HANDLE, *const RECT, isize) -> BOOL;

// `safe fn`: takes no pointers and copes with any argument value.
#[link(name = "user32", kind = "raw-dylib")]
unsafe extern "system" {
    fn EnumChildWindows(parent: HWND, f: EnumProc, l: isize) -> BOOL;
    fn EnumDisplayMonitors(dc: HANDLE, clip: *const RECT, f: MonitorProc, l: isize) -> BOOL;
    safe fn GetAncestor(h: HWND, flags: u32) -> HWND;
    fn GetClassNameW(h: HWND, buf: *mut u16, max: i32) -> i32;
    safe fn GetDpiForWindow(h: HWND) -> u32;
    safe fn GetForegroundWindow() -> HWND;
    fn GetMonitorInfoW(monitor: HANDLE, info: *mut MonitorInfo) -> BOOL;
    fn GetWindowRect(h: HWND, r: *mut RECT) -> BOOL;
    fn GetWindowTextW(h: HWND, buf: *mut u16, max: i32) -> i32;
    fn GetWindowThreadProcessId(h: HWND, pid: *mut u32) -> u32;
    safe fn IsIconic(h: HWND) -> BOOL;
    safe fn IsWindow(h: HWND) -> BOOL;
    safe fn IsWindowVisible(h: HWND) -> BOOL;
    safe fn MonitorFromPoint(at: POINT, flags: u32) -> HANDLE;
    safe fn MonitorFromWindow(h: HWND, flags: u32) -> HANDLE;
    fn SendMessageTimeoutW(h: HWND, msg: u32, w: usize, l: isize, flags: u32, timeout_ms: u32, result: *mut usize) -> isize;
    safe fn SetProcessDpiAwarenessContext(context: isize) -> BOOL;
}

#[link(name = "kernel32", kind = "raw-dylib")]
unsafe extern "system" {
    safe fn AttachConsole(pid: u32) -> BOOL;
    safe fn GetFileType(h: HANDLE) -> u32;
    safe fn GetStdHandle(id: u32) -> HANDLE;
    safe fn OpenProcess(access: u32, inherit: BOOL, pid: u32) -> HANDLE;
    fn QueryFullProcessImageNameW(process: *mut c_void, flags: u32, buf: *mut u16, len: *mut u32) -> BOOL;
    fn SetStdHandle(id: u32, h: *mut c_void) -> BOOL;
}

#[link(name = "advapi32", kind = "raw-dylib")]
unsafe extern "system" {
    fn OpenProcessToken(process: *mut c_void, access: u32, token: *mut HANDLE) -> BOOL;
    fn GetTokenInformation(token: *mut c_void, class: u32, info: *mut c_void, size: u32, needed: *mut u32) -> BOOL;
    fn GetSidSubAuthorityCount(sid: *const c_void) -> *const u8;
    fn GetSidSubAuthority(sid: *const c_void, i: u32) -> *const u32;
}

#[link(name = "dwmapi", kind = "raw-dylib")]
unsafe extern "system" {
    fn DwmGetWindowAttribute(h: HWND, attr: u32, value: *mut u32, size: u32) -> HRESULT;
}

#[link(name = "shcore", kind = "raw-dylib")]
unsafe extern "system" {
    fn GetDpiForMonitor(monitor: HANDLE, kind: u32, x: *mut u32, y: *mut u32) -> HRESULT;
}

/// Per-monitor-v2 DPI awareness, UTF-8-safe console attach for command-line modes. Called once, first.
pub fn init_process() {
    // failure means the awareness is already fixed (by a manifest), which is fine
    SetProcessDpiAwarenessContext(PER_MONITOR_AWARE_V2);
    if std::env::args_os().len() > 1 {
        ensure_stdout();
    }
}

/// A GUI-subsystem process has no console of its own: without a redirected stdout, write to the parent's console.
fn ensure_stdout() {
    if GetFileType(GetStdHandle(STD_OUTPUT_HANDLE)) != FILE_TYPE_UNKNOWN || AttachConsole(ATTACH_PARENT_PROCESS) == 0 {
        return;
    }
    for id in [STD_OUTPUT_HANDLE, STD_ERROR_HANDLE] {
        // std recognises a console handle and converts UTF-8 to UTF-16 for it
        if let Ok(console) = std::fs::OpenOptions::new().read(true).write(true).open("CONOUT$") {
            // SAFETY: a valid handle that stays open for the life of the process (the std slot owns it from here on).
            unsafe { SetStdHandle(id, console.into_raw_handle()) };
        }
    }
}

pub fn foreground() -> HWND {
    GetForegroundWindow()
}

/// The text a Win32 "fill this buffer, return the length" call produced.
fn text<const N: usize>(fill: impl FnOnce(*mut u16, i32) -> i32) -> String {
    let mut buf = [0u16; N];
    let len = fill(buf.as_mut_ptr(), N as i32);
    String::from_utf16_lossy(buf.get(..len.max(0) as usize).unwrap_or_default())
}

pub fn class_name(h: HWND) -> String {
    // SAFETY: the buffer holds `max` units; an invalid window returns 0.
    text::<256>(|buf, max| unsafe { GetClassNameW(h, buf, max) })
}

pub fn title(h: HWND) -> String {
    // SAFETY: the buffer holds `max` units; an invalid window returns 0.
    text::<512>(|buf, max| unsafe { GetWindowTextW(h, buf, max) })
}

pub fn pid(h: HWND) -> u32 {
    let mut pid = 0;
    // SAFETY: `pid` outlives the call; an invalid window leaves it 0.
    unsafe { GetWindowThreadProcessId(h, &mut pid) };
    pid
}

/// File name without .exe, "" if unknown.
pub fn process_name(pid: u32) -> String {
    let raw = OpenProcess(PROCESS_QUERY_LIMITED_INFORMATION, 0, pid);
    if raw == 0 {
        return String::new();
    }
    // SAFETY: a fresh, valid handle that nothing else owns.
    let process = unsafe { OwnedHandle::from_raw_handle(raw as *mut c_void) };
    let path = text::<1024>(|buf, max| {
        let mut len = max as u32;
        // SAFETY: the buffer holds `len` units; the handle is open with the access right this call needs.
        let ok = unsafe { QueryFullProcessImageNameW(process.as_raw_handle(), 0, buf, &mut len) };
        if ok != 0 {
            len as i32
        } else {
            0
        }
    });
    strip_exe(path.rsplit('\\').next().unwrap_or_default()).to_string()
}

/// A process's integrity level: 0x2000 for normal programs, 0x3000 for those running as administrator. None = not allowed to know.
pub fn integrity(pid: u32) -> Option<u32> {
    const TOKEN_QUERY: u32 = 8;
    const TOKEN_INTEGRITY_LEVEL: u32 = 25;
    let raw = OpenProcess(PROCESS_QUERY_LIMITED_INFORMATION, 0, pid);
    if raw == 0 {
        return None;
    }
    // SAFETY: a fresh, valid handle that nothing else owns.
    let process = unsafe { OwnedHandle::from_raw_handle(raw as *mut c_void) };
    let mut token = 0;
    // SAFETY: the process handle is open and `token` is valid to write to.
    if unsafe { OpenProcessToken(process.as_raw_handle(), TOKEN_QUERY, &mut token) } == 0 {
        return None;
    }
    // SAFETY: a fresh, valid handle that nothing else owns.
    let token = unsafe { OwnedHandle::from_raw_handle(token as *mut c_void) };
    // TOKEN_MANDATORY_LABEL (a pointer to the SID, then flags), followed by the SID itself
    let mut label = [0usize; 16];
    let mut needed = 0;
    let size = size_of_val(&label) as u32;
    // SAFETY: `label` is aligned for the structure and `size` bytes long; the token is open for queries.
    if unsafe { GetTokenInformation(token.as_raw_handle(), TOKEN_INTEGRITY_LEVEL, label.as_mut_ptr().cast(), size, &mut needed) } == 0 {
        return None;
    }
    let sid = label[0] as *const c_void;
    // SAFETY: the call above succeeded, so `sid` points to a valid SID inside `label`; the index is that of its last part.
    unsafe {
        let last = u32::from(*GetSidSubAuthorityCount(sid)).checked_sub(1)?;
        Some(*GetSidSubAuthority(sid, last))
    }
}

/// Does none of these windows (0 = no window) belong to a program on the INI's `exclude` list?
pub fn none_excluded(list: &[u8], windows: &[HWND]) -> bool {
    let program = |&h: &HWND| process_name(pid(h)).into_bytes();
    list.is_empty() || may_act(list, &windows.iter().filter(|&&h| h != 0).map(program).collect::<Vec<_>>())
}

fn strip_exe(name: &str) -> &str {
    match name.len().checked_sub(4).and_then(|i| name.split_at_checked(i)) {
        Some((stem, ext)) if ext.eq_ignore_ascii_case(".exe") => stem,
        _ => name,
    }
}

fn to_rect(r: RECT) -> Rect {
    Rect { l: r.left, t: r.top, r: r.right, b: r.bottom }
}

pub fn window_rect(h: HWND) -> Rect {
    let mut r = RECT::default();
    // SAFETY: `r` outlives the call; an invalid window leaves it empty.
    unsafe { GetWindowRect(h, &mut r) };
    to_rect(r)
}

fn monitor_info(monitor: HANDLE) -> Option<MonitorInfo> {
    let mut info = MonitorInfo { size: size_of::<MonitorInfo>() as u32, monitor: RECT::default(), work: RECT::default(), flags: 0 };
    // SAFETY: `info` outlives the call and carries its size; an invalid monitor makes the call fail.
    (unsafe { GetMonitorInfoW(monitor, &mut info) } != 0).then_some(info)
}

fn monitor_dpi(monitor: HANDLE) -> u32 {
    const MDT_EFFECTIVE_DPI: u32 = 0;
    let (mut x, mut y) = (0, 0);
    // SAFETY: both values are valid to write to; an invalid monitor makes the call fail.
    let known = unsafe { GetDpiForMonitor(monitor, MDT_EFFECTIVE_DPI, &mut x, &mut y) } >= 0 && x > 0;
    if known {
        x
    } else {
        96
    }
}

/// Work area and DPI of the monitor at (or nearest to) a point.
pub fn work_area(at: POINT) -> Option<(Rect, u32)> {
    let monitor = MonitorFromPoint(at, MONITOR_DEFAULTTONEAREST);
    Some((to_rect(monitor_info(monitor)?.work), monitor_dpi(monitor)))
}

/// Every monitor's whole area (taskbar included) and DPI, from left to right.
pub fn monitors() -> Vec<(Rect, u32)> {
    unsafe extern "system" fn add(monitor: HANDLE, _: HANDLE, _: *const RECT, l: isize) -> BOOL {
        // SAFETY: `l` is the `found` below, borrowed exclusively for the duration of the enumeration.
        unsafe { (*(l as *mut Vec<HANDLE>)).push(monitor) };
        1
    }
    let mut found: Vec<HANDLE> = Vec::new();
    // SAFETY: the callback only runs during this call, while `found` is alive; no clip rectangle is passed.
    unsafe { EnumDisplayMonitors(0, std::ptr::null(), add, &raw mut found as isize) };
    let describe = |monitor: HANDLE| Some((to_rect(monitor_info(monitor)?.monitor), monitor_dpi(monitor)));
    let mut all: Vec<(Rect, u32)> = found.into_iter().filter_map(describe).collect();
    all.sort_by_key(|(r, _)| (r.l, r.t));
    all
}

/// Window rect clipped to the work area of its monitor.
pub fn visible_rect(h: HWND) -> Rect {
    let window = window_rect(h);
    let Some(info) = monitor_info(MonitorFromWindow(h, MONITOR_DEFAULTTONEAREST)) else { return window };
    let r = intersect(&window, &to_rect(info.work));
    if r.r < r.l || r.b < r.t {
        to_rect(RECT::default())
    } else {
        r
    }
}

pub fn dpi(h: HWND) -> u32 {
    match GetDpiForWindow(h) {
        0 => 96,
        d => d,
    }
}

pub fn is_chromium(h: HWND) -> bool {
    class_name(h).starts_with("Chrome_WidgetWin")
}

pub fn is_visible(h: HWND) -> bool {
    IsWindowVisible(h) != 0
}

/// Does the window's thread answer messages at the moment?
pub fn responds(h: HWND) -> bool {
    let mut result = 0;
    // SAFETY: `result` outlives the call; a hung or vanished window just makes it fail.
    unsafe { SendMessageTimeoutW(h, WM_NULL, 0, 0, SMTO_ABORTIFHUNG, 300, &mut result) != 0 }
}

/// The top-level window that contains `h` (`h` itself if there is none).
pub fn root(h: HWND) -> HWND {
    match GetAncestor(h, GA_ROOT) {
        0 => h,
        r => r,
    }
}

fn is_shell(h: HWND) -> bool {
    matches!(class_name(h).as_str(), "Progman" | "WorkerW" | "Shell_TrayWnd" | "Shell_SecondaryTrayWnd" | "")
}

pub fn classify(h: HWND) -> Foreground {
    if h == 0 || IsIconic(h) != 0 {
        Foreground::None
    } else if is_shell(h) {
        Foreground::Shell
    } else if pid(h) == std::process::id() {
        Foreground::Own
    } else {
        Foreground::Hintable
    }
}

/// Calls `f` for every descendant window of `parent` (0 = every top-level window), in z-order.
pub fn each_window<F: FnMut(HWND)>(parent: HWND, mut f: F) {
    unsafe extern "system" fn thunk<F: FnMut(HWND)>(h: HWND, l: isize) -> BOOL {
        // SAFETY: `l` is the `f` below, borrowed exclusively for the duration of the enumeration.
        unsafe { (*(l as *mut F))(h) };
        1
    }
    // SAFETY: the callback only runs during this call, while `f` is alive.
    unsafe { EnumChildWindows(parent, thunk::<F>, &raw mut f as isize) };
}

/// Top-level windows a user can see: visible, not minimised, not cloaked, at least 50x50.
pub fn visible_windows() -> Vec<(HWND, Rect)> {
    let mut found = Vec::new();
    each_window(0, |h| {
        if !is_visible(h) || IsIconic(h) != 0 {
            return;
        }
        let mut cloaked = 0;
        // SAFETY: `cloaked` is the 4 bytes announced and outlives the call.
        if unsafe { DwmGetWindowAttribute(h, DWMWA_CLOAKED, &mut cloaked, 4) } >= 0 && cloaked != 0 {
            return;
        }
        let r = window_rect(h);
        if r.r - r.l >= 50 && r.b - r.t >= 50 {
            found.push((h, r));
        }
    });
    found
}

/// "0x1A2B", process name or "title:text" -> largest matching visible window.
pub fn find(spec: &str) -> Option<HWND> {
    let spec = spec.trim().to_lowercase();
    let wanted_title = spec.strip_prefix("title:");
    if wanted_title.is_none() {
        if let Ok(h) = u64::from_str_radix(spec.strip_prefix("0x").unwrap_or(&spec), 16) {
            let h = h as HWND;
            if h != 0 && IsWindow(h) != 0 {
                return Some(h);
            }
        }
    }
    let matches = |h: HWND| match wanted_title {
        Some(part) => title(h).to_lowercase().contains(part),
        None => !is_shell(h) && process_name(pid(h)).to_lowercase() == strip_exe(&spec),
    };
    let mut best = (None, 0);
    for (h, r) in visible_windows() {
        let area = i64::from(r.r - r.l) * i64::from(r.b - r.t);
        if area > best.1 && matches(h) {
            best = (Some(h), area);
        }
    }
    best.0
}

#[cfg(test)]
mod tests {
    use super::*;

    #[link(name = "user32", kind = "raw-dylib")]
    unsafe extern "system" {
        fn DefWindowProcW(h: HWND, msg: u32, w: usize, l: isize) -> isize;
    }

    unsafe extern "system" fn plain_proc(h: HWND, msg: u32, w: usize, l: isize) -> isize {
        // SAFETY: plain forwarding of the arguments the system passed.
        unsafe { DefWindowProcW(h, msg, w, l) }
    }

    #[test]
    fn exe_suffix() {
        for (name, stem) in [("a.exe", "a"), ("A.EXE", "A"), (".exe", ""), ("exe", "exe"), ("", ""), ("źó.exe", "źó"), ("ź€", "ź€")]
        {
            assert_eq!(strip_exe(name), stem);
        }
    }

    #[test]
    fn monitors_do_not_overlap() {
        let all = monitors();
        for (i, (a, dpi)) in all.iter().enumerate() {
            assert!(a.l < a.r && a.t < a.b && (24..=960).contains(dpi), "{a:?} {dpi}");
            assert!(all.iter().skip(i + 1).all(|(b, _)| !talaria_core::geom::overlaps(a, b)));
        }
    }

    #[test]
    fn exclude_list() {
        const GONE: HWND = 0x7fff_fff0;
        let window = crate::win_ui::Window::create("TalariaTest", plain_proc, 0).unwrap();
        let (own, h) = (process_name(std::process::id()), window.hwnd());
        for list in [own.clone(), format!("a.exe, {}.EXE", own.to_uppercase())] {
            assert!(!none_excluded(list.as_bytes(), &[h]) && !none_excluded(list.as_bytes(), &[0, h]), "{list}");
        }
        assert!(none_excluded(b"a.exe", &[h, 0]) && none_excluded(b"a.exe", &[]));
        assert!(!none_excluded(b"a.exe", &[h, GONE]), "a program without a name");
        assert!(none_excluded(b"", &[h, GONE]));
    }

    #[test]
    fn own_process() {
        assert!(!process_name(std::process::id()).is_empty());
        assert_eq!(process_name(0), "");
        assert_eq!(classify(0), Foreground::None);
        let level = integrity(std::process::id());
        assert!(level.is_some_and(|l| (0x1000..=0x4000).contains(&l)), "{level:x?}");
        assert_eq!(integrity(u32::MAX), None);
    }
}
