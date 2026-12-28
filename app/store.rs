//! %APPDATA%/Talaria: ini, hints.css, log; the registry: the Run value and the Windows theme.
#![allow(clippy::upper_case_acronyms)] // Win32 type names
use crate::ffi::*;
use core::ffi::c_void;
use std::fs;
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::Mutex;
use std::time::{Duration, SystemTime};
use talaria_core::config::{self, Config, Theme, ThemeSetting};
use talaria_core::css::{self, Css, Msg};

#[repr(C)]
#[derive(Default)]
struct SYSTEMTIME {
    year: u16,
    month: u16,
    day_of_week: u16,
    day: u16,
    hour: u16,
    minute: u16,
    second: u16,
    ms: u16,
}

#[link(name = "kernel32", kind = "raw-dylib")]
unsafe extern "system" {
    fn GetLocalTime(t: *mut SYSTEMTIME);
}

#[link(name = "advapi32", kind = "raw-dylib")]
unsafe extern "system" {
    fn RegCreateKeyExW(
        key: HANDLE,
        sub: *const u16,
        reserved: u32,
        class: *const u16,
        options: u32,
        access: u32,
        security: *const c_void,
        out: *mut HANDLE,
        disposition: *mut u32,
    ) -> i32;
    fn RegOpenKeyExW(key: HANDLE, sub: *const u16, options: u32, access: u32, out: *mut HANDLE) -> i32;
    fn RegQueryValueExW(key: HANDLE, name: *const u16, reserved: *const u32, kind: *mut u32, data: *mut u8, len: *mut u32) -> i32;
    fn RegSetValueExW(key: HANDLE, name: *const u16, reserved: u32, kind: u32, data: *const u8, len: u32) -> i32;
    fn RegDeleteValueW(key: HANDLE, name: *const u16) -> i32;
    safe fn RegCloseKey(key: HANDLE) -> i32;
}

// ---- files ----

/// The data folder. TALARIA_HOME replaces it, so tests never touch the user's files.
pub fn dir() -> PathBuf {
    if let Some(home) = std::env::var_os("TALARIA_HOME") {
        return PathBuf::from(home);
    }
    match std::env::var_os("APPDATA") {
        Some(p) => PathBuf::from(p).join("Talaria"),
        None => std::env::home_dir().unwrap_or_default().join("AppData\\Roaming\\Talaria"),
    }
}
pub fn ini_path() -> PathBuf {
    dir().join("talaria.ini")
}
pub fn css_path() -> PathBuf {
    dir().join("hints.css")
}

/// File content as UTF-8 without a byte order mark (editors may save UTF-16). Non-breaking spaces, common in text copied from web
/// pages, become plain ones: the parsers in core only know ASCII whitespace.
fn decode(b: Vec<u8>) -> Vec<u8> {
    let mut b = to_utf8(b);
    while let Some(i) = b.windows(2).position(|w| w == [0xC2, 0xA0]) {
        b.splice(i..i + 2, *b" ");
    }
    b
}

fn to_utf8(b: Vec<u8>) -> Vec<u8> {
    let utf16 = |unit: fn([u8; 2]) -> u16| {
        let units: Vec<u16> = b.as_chunks::<2>().0.iter().skip(1).map(|&c| unit(c)).collect();
        String::from_utf16_lossy(&units).into_bytes()
    };
    if b.starts_with(&[0xFF, 0xFE]) {
        utf16(u16::from_le_bytes)
    } else if b.starts_with(&[0xFE, 0xFF]) {
        utf16(u16::from_be_bytes)
    } else {
        b.strip_prefix(b"\xEF\xBB\xBF").map(<[u8]>::to_vec).unwrap_or(b)
    }
}

/// One attempt; fails while an editor holds the file.
pub fn read_once(path: &Path) -> io::Result<Vec<u8>> {
    fs::read(path).map(decode)
}

/// Retries for up to 400 ms while an editor still holds the file. Not for the UI thread once hooks may be installed.
pub fn read_text(path: &Path) -> io::Result<Vec<u8>> {
    let mut r = read_once(path);
    for _ in 0..7 {
        match &r {
            Err(e) if e.kind() != io::ErrorKind::NotFound => std::thread::sleep(Duration::from_millis(50)),
            _ => break,
        }
        r = read_once(path);
    }
    r
}

/// Read-only (command-line modes): the INI if there is one, else the defaults.
pub fn load_config() -> Config {
    config::parse(&read_text(&ini_path()).unwrap_or_default())
}

/// Reads the INI, creating it with the defaults if there is none. Err = it is there but cannot be read.
pub fn reload_config() -> io::Result<Config> {
    let path = ini_path();
    let ini = match read_text(&path) {
        Err(e) if e.kind() == io::ErrorKind::NotFound => {
            let b = config::default_ini();
            if let Err(e) = fs::create_dir_all(dir()).and_then(|()| fs::write(&path, &b)) {
                error(&format!("creating talaria.ini: {e}"));
            }
            b
        }
        r => r?,
    };
    let cfg = config::parse(&ini);
    DEBUG.store(cfg.debug, Ordering::Relaxed);
    Ok(cfg)
}

/// Tray start: the same, with the defaults for an unreadable file.
pub fn load_or_create_config() -> Config {
    reload_config().unwrap_or_else(|e| {
        error(&format!("reading talaria.ini: {e}, using the defaults"));
        config::parse(b"")
    })
}

/// Rewrites only the line of this on/off setting in the INI (creating the file if it is missing).
pub fn save_flag(key: &str, on: bool) -> io::Result<()> {
    let path = ini_path();
    let ini = match read_text(&path) {
        Err(e) if e.kind() == io::ErrorKind::NotFound => config::default_ini(),
        r => r?,
    };
    fs::create_dir_all(dir())?;
    replace(&path, &config::with_key(&ini, key.as_bytes(), if on { b"1" } else { b"0" }))
}

/// Writes next to the file and renames over it, so the user's settings survive a failed or interrupted write.
fn replace(path: &Path, text: &[u8]) -> io::Result<()> {
    let tmp = path.with_extension("ini.tmp");
    let done = fs::write(&tmp, text).and_then(|()| fs::rename(&tmp, path));
    if done.is_err() {
        let _ = fs::remove_file(&tmp);
    }
    done
}

static DEFAULT_CSS: &[u8] = include_bytes!("../themes/hints.css");

pub fn default_css() -> Css {
    css::parse(DEFAULT_CSS)
}

/// Tray start: copies the embedded default next to the INI if there is no hints.css yet.
pub fn ensure_css() -> io::Result<()> {
    let path = css_path();
    if path.exists() {
        return Ok(());
    }
    fs::create_dir_all(dir())?;
    let mut crlf = Vec::with_capacity(DEFAULT_CSS.len() + 64);
    for &c in DEFAULT_CSS.iter().filter(|&&c| c != b'\r') {
        if c == b'\n' {
            crlf.push(b'\r');
        }
        crlf.push(c);
    }
    fs::write(path, crlf)
}

/// Size and time of hints.css: tells a real change from a write to the log in the same folder.
pub fn css_stamp() -> Option<(u64, SystemTime)> {
    let m = fs::metadata(css_path()).ok()?;
    Some((m.len(), m.modified().ok()?))
}

/// "line 3: text"
pub fn css_msg(m: &Msg) -> String {
    let text = String::from_utf8_lossy(&m.text);
    if m.line > 0 {
        format!("line {}: {text}", m.line)
    } else {
        text.into_owned()
    }
}

// ---- log ----

const MAX_LOG: u64 = 256 * 1024;
/// Off until the tray app turns it on.
static ENABLED: AtomicBool = AtomicBool::new(false);
static GATE: Mutex<()> = Mutex::new(());
/// The INI's `debug`, see `debug()`.
static DEBUG: AtomicBool = AtomicBool::new(false);

/// May the log name programs, window classes and controls? Without it no log line may contain them, nor window titles or full paths.
pub fn debug() -> bool {
    DEBUG.load(Ordering::Relaxed)
}

pub fn enable_log() {
    ENABLED.store(true, Ordering::Relaxed);
}
pub fn info(msg: &str) {
    write_log("INFO ", msg);
}
pub fn error(msg: &str) {
    write_log("ERROR", msg);
}

fn write_log(level: &str, msg: &str) {
    if ENABLED.load(Ordering::Relaxed) {
        let _ = append(level, msg); // a log that cannot be written must never stop the app
    }
}

/// A panic aborts the app; leave a trace of it in the log.
pub fn log_panics() {
    std::panic::set_hook(Box::new(|p| {
        // try_lock: the panicking thread may hold the lock itself
        let _one_at_a_time = GATE.try_lock();
        let _ = append_unlocked("ERROR", &fatal(p.location(), &p.to_string(), debug()));
    }));
}

/// The message of a panic can quote the text that was being handled, so it is only for `debug`.
fn fatal(at: Option<&std::panic::Location>, message: &str, debug: bool) -> String {
    match at {
        Some(at) if !debug => format!("fatal: panic at {at}"),
        None if !debug => "fatal: panic".into(),
        _ => format!("fatal: {message}").replace('\n', " "),
    }
}

fn append(level: &str, msg: &str) -> io::Result<()> {
    let _one_at_a_time = GATE.lock();
    append_unlocked(level, msg)
}

fn append_unlocked(level: &str, msg: &str) -> io::Result<()> {
    let path = dir().join("talaria.log");
    fs::create_dir_all(dir())?;
    let mut len = fs::metadata(&path).map_or(0, |m| m.len());
    if len > MAX_LOG && fs::rename(&path, dir().join("talaria.log.1")).is_ok() {
        len = 0;
    }
    let mut t = SYSTEMTIME::default();
    // SAFETY: t is a valid SYSTEMTIME to write to.
    unsafe { GetLocalTime(&mut t) };
    let bom = if len == 0 { "\u{FEFF}" } else { "" };
    let line = format!(
        "{bom}{:04}-{:02}-{:02} {:02}:{:02}:{:02}.{:03} {level} {msg}\r\n",
        t.year, t.month, t.day, t.hour, t.minute, t.second, t.ms
    );
    fs::OpenOptions::new().append(true).create(true).open(&path)?.write_all(line.as_bytes())
}

// ---- registry: Windows theme, start with Windows ----

const HKCU: HANDLE = 0x8000_0001_u32 as i32 as HANDLE;
const RUN_KEY: &str = "Software\\Microsoft\\Windows\\CurrentVersion\\Run";

struct Key(HANDLE);
impl Drop for Key {
    fn drop(&mut self) {
        RegCloseKey(self.0);
    }
}

impl Key {
    fn has(&self, name: &[u16]) -> bool {
        // SAFETY: name is NUL-terminated; all output pointers may be null (existence check only).
        unsafe {
            RegQueryValueExW(self.0, name.as_ptr(), core::ptr::null(), core::ptr::null_mut(), core::ptr::null_mut(), core::ptr::null_mut())
                == 0
        }
    }
}

/// SystemUsesLightTheme, the theme of the taskbar; None if it is missing or unreadable. Only read, never written.
fn system_uses_light() -> Option<u32> {
    const KEY_QUERY_VALUE: u32 = 1;
    const REG_DWORD: u32 = 4;
    let sub = wide("Software\\Microsoft\\Windows\\CurrentVersion\\Themes\\Personalize");
    let mut h: HANDLE = 0;
    // SAFETY: the subkey is NUL-terminated and h receives the opened key.
    if unsafe { RegOpenKeyExW(HKCU, sub.as_ptr(), 0, KEY_QUERY_VALUE, &mut h) } != 0 {
        return None;
    }
    let (key, name) = (Key(h), wide("SystemUsesLightTheme"));
    let (mut kind, mut value, mut len) = (0, 0u32, size_of::<u32>() as u32);
    // SAFETY: name is NUL-terminated; value has room for the len bytes that the call may write.
    let rc = unsafe { RegQueryValueExW(key.0, name.as_ptr(), core::ptr::null(), &mut kind, (&raw mut value).cast(), &mut len) };
    (rc == 0 && kind == REG_DWORD && len == 4).then_some(value)
}

/// The theme to show now for the INI's setting.
pub fn theme(setting: ThemeSetting) -> Theme {
    config::resolve_theme(setting, system_uses_light())
}

pub fn startup_enabled() -> bool {
    const KEY_READ: u32 = 0x20019;
    let mut h: HANDLE = 0;
    // SAFETY: the subkey is NUL-terminated and h receives the opened key.
    let rc = unsafe { RegOpenKeyExW(HKCU, wide(RUN_KEY).as_ptr(), 0, KEY_READ, &mut h) };
    rc == 0 && Key(h).has(&wide("Talaria"))
}

/// Adds or removes the Run value; Err is the Win32 error code.
pub fn toggle_startup() -> Result<(), i32> {
    const KEY_READ_WRITE: u32 = 0x2001F;
    const REG_SZ: u32 = 1;
    let (sub, name) = (wide(RUN_KEY), wide("Talaria"));
    let mut h: HANDLE = 0;
    // SAFETY: the subkey is NUL-terminated, h receives the key and the optional pointers may be null.
    let rc = unsafe {
        RegCreateKeyExW(HKCU, sub.as_ptr(), 0, core::ptr::null(), 0, KEY_READ_WRITE, core::ptr::null(), &mut h, core::ptr::null_mut())
    };
    if rc != 0 {
        return Err(rc);
    }
    let key = Key(h);
    let rc = if key.has(&name) {
        // SAFETY: name is NUL-terminated.
        unsafe { RegDeleteValueW(key.0, name.as_ptr()) }
    } else {
        let exe = std::env::current_exe().map_err(|e| e.raw_os_error().unwrap_or(-1))?;
        let value = wide(&format!("\"{}\"", exe.display()));
        // SAFETY: value is NUL-terminated and its byte length includes the terminator, as REG_SZ wants.
        unsafe { RegSetValueExW(key.0, name.as_ptr(), 0, REG_SZ, value.as_ptr().cast(), (value.len() * 2) as u32) }
    };
    if rc == 0 {
        Ok(())
    } else {
        Err(rc)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn byte_order_marks() {
        assert_eq!(decode(b"\xEF\xBB\xBFa=1".to_vec()), b"a=1");
        assert_eq!(decode(b"\xFF\xFEa\0=\0".to_vec()), b"a=");
        assert_eq!(decode(b"\xFE\xFF\0a\0=".to_vec()), b"a=");
        assert_eq!(decode(b"a".to_vec()), b"a");
        assert_eq!(decode("a:\u{A0}1\u{A0}\u{A0}\u{E0}".into()), "a: 1  \u{E0}".as_bytes());
    }

    #[test]
    fn panic_message_only_with_debug() {
        let at = std::panic::Location::caller();
        assert_eq!(fatal(Some(at), "secret", false), format!("fatal: panic at {at}"));
        assert_eq!(fatal(None, "secret", false), "fatal: panic");
        assert_eq!(fatal(Some(at), "a\nb", true), "fatal: a b");
    }

    /// First run, settings and log rotation in a scratch folder. (The only test that may set TALARIA_HOME.)
    #[test]
    fn data_folder() {
        let home = std::env::temp_dir().join(format!("talaria-test-{}", std::process::id()));
        let _ = fs::remove_dir_all(&home);
        std::env::set_var("TALARIA_HOME", &home);

        let cfg = load_or_create_config();
        assert_eq!((cfg.hotkey.as_slice(), cfg.persistent), (&b"Alt+`"[..], false));
        assert!(!debug());
        fs::write(ini_path(), "debug=1").unwrap();
        assert!(load_or_create_config().debug && debug());
        fs::write(ini_path(), "debug=0").unwrap();
        assert!(!load_or_create_config().debug && !debug());
        fs::write(ini_path(), "; mine\nalphabet=abc\npersistent=0\nother=x").unwrap();
        save_flag("persistent", true).unwrap();
        assert_eq!(fs::read(ini_path()).unwrap(), b"; mine\nalphabet=abc\npersistent=1\nother=x");
        assert!(load_config().persistent && load_config().restore_cursor);
        save_flag("restore_cursor", false).unwrap();
        assert!(load_config().persistent && !load_config().restore_cursor);
        assert_eq!(fs::read_dir(&home).unwrap().count(), 1, "no temporary file left");

        ensure_css().unwrap();
        let css = fs::read(css_path()).unwrap();
        assert!(css.windows(2).all(|w| (w[1] == b'\n') == (w[0] == b'\r')), "CRLF only");
        assert!(css::parse(&css).error.is_none());
        fs::write(css_path(), "/* mine */").unwrap();
        ensure_css().unwrap();
        assert_eq!(css_stamp().unwrap().0, 10);

        info("not enabled yet");
        assert!(!home.join("talaria.log").exists());
        enable_log();
        fs::write(home.join("talaria.log"), vec![b'x'; MAX_LOG as usize + 1]).unwrap();
        error("rotated");
        info("second");
        let log = fs::read_to_string(home.join("talaria.log")).unwrap();
        let lines: Vec<&str> = log.split("\r\n").collect();
        assert!(lines.len() == 3 && lines[0].starts_with("\u{FEFF}20") && lines[0].ends_with(" ERROR rotated"), "{log}");
        assert!(lines[1].ends_with(" INFO  second") && lines[1].len() == "2026-01-01 00:00:00.000 INFO  second".len());
        assert_eq!(fs::metadata(home.join("talaria.log.1")).unwrap().len(), MAX_LOG + 1);
        fs::remove_dir_all(&home).unwrap();
    }
}
