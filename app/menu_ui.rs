//! The tray menu as a layered window of its own. `core::menu` decides, `core::menu_paint` draws; this file only connects them to
//! Windows: monitor and DPI, the window, and a modal loop like that of a native popup menu.
#![allow(clippy::upper_case_acronyms)] // Win32 type names
use crate::ffi::*;
use crate::overlay;
use crate::store;
use crate::win;
use crate::win_ui::{last_error, post, Canvas, Window};
use core::ffi::c_void;
use core::ptr::null;
use std::cell::RefCell;
use std::collections::VecDeque;
use talaria_core::config::Theme;
use talaria_core::geom::{Rect, Size};
use talaria_core::menu::{self, Act, Icon, Item, Kind, Layout};
use talaria_core::menu_paint::{self, Fonts, Palette};
use talaria_core::view::Glyphs;

pub const PAUSE: i32 = 1;
pub const STARTUP: i32 = 2;
pub const PERSISTENT: i32 = 3;
pub const CONFIG: i32 = 4;
pub const CSS: i32 = 5;
pub const EXIT: i32 = 6;
pub const CURSOR: i32 = 7;
pub const RELOAD: i32 = 8;

const WM_NULL: u32 = 0;
const WM_ACTIVATE: u32 = 0x6;
const WM_KILLFOCUS: u32 = 0x8;
const WM_CLOSE: u32 = 0x10;
const WM_ACTIVATEAPP: u32 = 0x1C;
const WM_CANCELMODE: u32 = 0x1F;
const WM_DISPLAYCHANGE: u32 = 0x7E;
const WM_KEYDOWN: u32 = 0x100;
const WM_CHAR: u32 = 0x102;
const WM_SYSKEYDOWN: u32 = 0x104;
const WM_TIMER: u32 = 0x113;
const WM_MOUSEMOVE: u32 = 0x200;
const WM_LBUTTONDOWN: u32 = 0x201;
const WM_LBUTTONUP: u32 = 0x202;
const WM_RBUTTONDOWN: u32 = 0x204;
const WM_RBUTTONUP: u32 = 0x205;
const WM_MBUTTONDOWN: u32 = 0x207;
const WM_CAPTURECHANGED: u32 = 0x215;
const WM_DPICHANGED: u32 = 0x2E0;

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

type TimerProc = Option<unsafe extern "system" fn(HWND, u32, usize, u32)>;

#[link(name = "user32", kind = "raw-dylib")]
unsafe extern "system" {
    fn DefWindowProcW(h: HWND, msg: u32, w: usize, l: isize) -> isize;
    fn GetMessageW(m: *mut MSG, h: HWND, min: u32, max: u32) -> BOOL;
    fn TranslateMessage(m: *const MSG) -> BOOL;
    fn DispatchMessageW(m: *const MSG) -> isize;
    safe fn PostQuitMessage(code: i32);
    safe fn ShowWindow(h: HWND, cmd: i32) -> BOOL;
    safe fn SetForegroundWindow(h: HWND) -> BOOL;
    safe fn GetForegroundWindow() -> HWND;
    safe fn SetFocus(h: HWND) -> HWND;
    safe fn SetCapture(h: HWND) -> HWND;
    safe fn ReleaseCapture() -> BOOL;
    fn SetTimer(h: HWND, id: usize, ms: u32, f: TimerProc) -> usize;
    fn GetCursorPos(at: *mut POINT) -> BOOL;
    fn LoadCursorW(instance: HANDLE, name: *const u16) -> HANDLE;
    safe fn SetCursor(cursor: HANDLE) -> HANDLE;
}

// ---- contents and picture ----

fn item(id: i32, icon: Icon, label: &str, accel: &str) -> Item {
    Item { id, kind: Kind::Item, icon, enabled: true, label: label.into(), accel: accel.into() }
}

fn separator() -> Item {
    Item { id: 0, kind: Kind::Separator, icon: Icon::None, enabled: false, label: Vec::new(), accel: Vec::new() }
}

/// The entries of the menu (also those of the native fallback). `Icon::Check` = a checked entry.
pub fn items(paused: bool, startup: bool, persistent: bool, restore_cursor: bool, hotkey: &str) -> Vec<Item> {
    let check = |on: bool| if on { Icon::Check } else { Icon::None };
    let (icon, pause) = if paused { (Icon::Play, "Resume") } else { (Icon::Pause, "Pause") };
    vec![
        item(PAUSE, icon, pause, hotkey),
        item(STARTUP, check(startup), "Start with Windows", ""),
        item(PERSISTENT, check(persistent), "Persistent hints", ""),
        item(CURSOR, check(restore_cursor), "Keep cursor position", ""),
        item(CONFIG, Icon::Config, "Open config", ""),
        item(CSS, Icon::Style, "Open hints CSS", ""),
        item(RELOAD, Icon::Reload, "Reload config", ""),
        separator(),
        item(EXIT, Icon::Exit, "Exit", ""),
    ]
}

/// `entries` below the title row.
fn with_header(entries: &[Item]) -> Vec<Item> {
    let mut all = vec![
        Item { kind: Kind::Header, enabled: true, label: "Talaria".into(), accel: env!("CARGO_PKG_VERSION").into(), ..separator() },
        separator(),
    ];
    all.extend(entries.iter().map(|e| Item { label: e.label.clone(), accel: e.accel.clone(), ..*e }));
    all
}

/// The menu at one DPI: its rows, glyphs and bitmap.
pub struct Picture {
    pub items: Vec<Item>,
    pub layout: Layout,
    fonts: [Glyphs; 3],
    pub canvas: Canvas,
    colours: Palette,
}

impl Picture {
    pub fn new(entries: &[Item], dpi: u32, theme: Theme) -> Option<Picture> {
        let font = |px, bold| overlay::text_glyphs(b"Segoe UI", menu::scaled(px, dpi), bold);
        let fonts = [font(menu_paint::FONT, false)?, font(menu_paint::SMALL_FONT, false)?, font(menu_paint::FONT, true)?];
        let items = with_header(entries);
        let [text, small, bold] = &fonts;
        let layout = menu::layout(&items, menu_paint::content_width(&items, &Fonts { text, small, bold }, dpi), dpi);
        let canvas = Canvas::new(layout.size.w, layout.size.h)?;
        Some(Picture { items, layout, fonts, canvas, colours: menu_paint::palette(theme) })
    }

    pub fn paint(&mut self, sel: Option<usize>, keyboard: bool) {
        let [text, small, bold] = &self.fonts;
        let fonts = Fonts { text, small, bold };
        menu_paint::paint(self.canvas.px(), &self.layout, &self.items, sel, keyboard, &fonts, &self.colours);
    }
}

// ---- the window ----

thread_local! {
    static EVENTS: RefCell<VecDeque<(u32, usize, isize)>> = const { RefCell::new(VecDeque::new()) };
}

/// Only stores what the menu reacts to. Sent messages (deactivation) do not end GetMessageW, hence the extra posted one.
unsafe extern "system" fn menu_proc(h: HWND, msg: u32, w: usize, l: isize) -> isize {
    match msg {
        WM_ACTIVATE | WM_ACTIVATEAPP | WM_KILLFOCUS | WM_CANCELMODE | WM_CAPTURECHANGED | WM_DISPLAYCHANGE | WM_CLOSE | WM_KEYDOWN
        | WM_SYSKEYDOWN | WM_CHAR | WM_TIMER | WM_MOUSEMOVE | WM_LBUTTONDOWN | WM_LBUTTONUP | WM_RBUTTONDOWN | WM_RBUTTONUP
        | WM_MBUTTONDOWN => {
            EVENTS.with(|q| drop(q.try_borrow_mut().map(|mut q| q.push_back((msg, w, l)))));
            post(h, WM_NULL, 0, 0);
            if matches!(msg, WM_CLOSE | WM_SYSKEYDOWN) {
                return 0; // the loop destroys the window; no system menu, no beep
            }
        }
        WM_DPICHANGED => return 0, // size and place are always given in device pixels
        _ => {}
    }
    // SAFETY: plain forwarding of the arguments the system passed.
    unsafe { DefWindowProcW(h, msg, w, l) }
}

fn next_event() -> Option<(u32, usize, isize)> {
    EVENTS.with(|q| q.try_borrow_mut().ok()?.pop_front())
}

/// Client coordinates of a mouse message.
fn point(l: isize) -> (i32, i32) {
    (i32::from(l as u16 as i16), i32::from((l >> 16) as u16 as i16))
}

struct Popup {
    win: Window,
    picture: Picture,
    /// The bitmap's place on the screen.
    at: Rect,
    /// False in tests: nothing is shown, focused or captured.
    show: bool,
    sel: Option<usize>,
    keyboard: bool,
    /// The last pointer position: Windows repeats mouse moves that did not move, which must not take over from the keyboard.
    pointer: (i32, i32),
    /// A button went down on the menu or the pointer moved, so a button release is meant for it.
    armed: bool,
}

/// How the menu ended: the chosen id, or None when dismissed.
type Outcome = Option<i32>;

impl Popup {
    fn new(entries: &[Item], x: i32, y: i32, show: bool, theme: Theme) -> Option<Popup> {
        const TOPMOST: u32 = 8;
        const TOOLWINDOW: u32 = 0x80;
        const LAYERED: u32 = 0x8_0000;
        let (work, dpi) = win::work_area(POINT { x, y })?;
        let picture = Picture::new(entries, dpi, theme)?;
        let l = &picture.layout;
        let panel = Size { w: l.panel.r - l.panel.l, h: l.panel.b - l.panel.t };
        let (px, py) = menu::place_menu(x, y, panel, work);
        let (left, top) = (px - l.panel.l, py - l.panel.t);
        let at = Rect { l: left, t: top, r: left + l.size.w, b: top + l.size.h };
        let win = Window::create("TalariaMenu", menu_proc, TOPMOST | TOOLWINDOW | LAYERED)?;
        let mut popup = Popup { win, picture, at, show, sel: None, keyboard: false, pointer: (x - left, y - top), armed: false };
        popup.redraw().then_some(popup)
    }

    fn redraw(&mut self) -> bool {
        self.picture.paint(self.sel, self.keyboard);
        overlay::update(&self.win, &self.picture.canvas, self.at, None)
    }

    fn select(&mut self, sel: Option<usize>, keyboard: bool) {
        if (self.sel, self.keyboard) != (sel, keyboard) {
            (self.sel, self.keyboard) = (sel, keyboard);
            if !self.redraw() {
                store::error(&format!("menu: redraw failed (error {})", last_error()));
            }
        }
    }

    fn chosen(&self, i: usize) -> Outcome {
        self.picture.items.get(i).map(|item| item.id)
    }

    fn apply(&mut self, act: Act) -> Option<Outcome> {
        match act {
            Act::Stay => {}
            Act::Select(i) => self.select(Some(i), true),
            Act::Choose(i) => return Some(self.chosen(i)),
            Act::Close => return Some(None),
        }
        None
    }

    /// One message of the window; Some ends the menu.
    fn on(&mut self, msg: u32, w: usize, l: isize) -> Option<Outcome> {
        let (items, layout) = (&self.picture.items, &self.picture.layout);
        let (x, y) = point(l);
        match msg {
            WM_KEYDOWN | WM_SYSKEYDOWN => {
                let act = menu::key(items, self.sel, w as u32);
                return self.apply(act);
            }
            // Space is a key of its own above
            WM_CHAR if (33..127).contains(&w) => {
                let act = menu::letter(items, self.sel, w as u8);
                return self.apply(act);
            }
            WM_MOUSEMOVE => {
                if self.show {
                    // SAFETY: a predefined cursor id, which is never dereferenced. The capture suppresses WM_SETCURSOR.
                    SetCursor(unsafe { LoadCursorW(0, core::ptr::without_provenance(32512)) });
                }
                if (x, y) != self.pointer {
                    let hit = menu::hit(items, layout, x, y);
                    (self.pointer, self.armed) = ((x, y), true);
                    self.select(hit, false);
                }
            }
            WM_LBUTTONDOWN | WM_RBUTTONDOWN | WM_MBUTTONDOWN => {
                if !menu::in_panel(layout, x, y) {
                    return Some(None);
                }
                self.armed = true;
            }
            WM_LBUTTONUP | WM_RBUTTONUP if self.armed => return menu::hit(items, layout, x, y).map(|i| self.chosen(i)),
            WM_ACTIVATE if w & 0xFFFF == 0 => return Some(None),
            WM_ACTIVATEAPP if w == 0 => return Some(None),
            WM_KILLFOCUS | WM_CANCELMODE | WM_CAPTURECHANGED | WM_DISPLAYCHANGE | WM_CLOSE => return Some(None),
            // a safety net should the window never have become active: a topmost menu must not stay behind
            WM_TIMER => {
                let front = GetForegroundWindow();
                if front != 0 && front != self.win.hwnd() {
                    return Some(None);
                }
            }
            _ => {}
        }
        None
    }

    /// Shows the menu and runs the message loop until it ends. Messages of other windows are dispatched as usual.
    fn run(&mut self) -> Outcome {
        const SW_SHOW: i32 = 5;
        let h = self.win.hwnd();
        EVENTS.with(|q| drop(q.try_borrow_mut().map(|mut q| q.clear())));
        ShowWindow(h, SW_SHOW);
        SetForegroundWindow(h);
        SetFocus(h);
        // clicks anywhere come here, so one outside closes the menu even when it activates nothing
        SetCapture(h);
        let mut cursor = POINT::default();
        // SAFETY: cursor is valid to write to; the timer has no callback and dies with the window.
        unsafe {
            if GetCursorPos(&mut cursor) != 0 {
                self.pointer = (cursor.x - self.at.l, cursor.y - self.at.t);
            }
            SetTimer(h, 1, 100, None);
        }
        let mut m = MSG { hwnd: 0, message: 0, w: 0, l: 0, time: 0, at: POINT::default(), private: 0 };
        loop {
            while let Some((msg, w, l)) = next_event() {
                if let Some(outcome) = self.on(msg, w, l) {
                    return outcome;
                }
            }
            // SAFETY: m is a valid MSG for all three calls and is used only after GetMessageW filled it.
            unsafe {
                match GetMessageW(&mut m, 0, 0, 0) {
                    0 => {
                        PostQuitMessage(m.w as i32); // for the outer loop
                        return None;
                    }
                    -1 => return None,
                    _ => {
                        TranslateMessage(&m);
                        DispatchMessageW(&m);
                    }
                }
            }
        }
    }
}

impl Drop for Popup {
    fn drop(&mut self) {
        if self.show {
            ReleaseCapture();
        }
    }
}

/// Opens the menu at a screen point and waits for the choice. None = the window could not be made (use a native menu).
pub fn track(x: i32, y: i32, entries: &[Item], theme: Theme) -> Option<Option<i32>> {
    let Some(mut popup) = Popup::new(entries, x, y, true, theme) else {
        store::error(&format!("menu: no window or bitmap (error {}), using the native one", last_error()));
        return None;
    };
    Some(popup.run())
}

// ---- native fallback ----

#[link(name = "user32", kind = "raw-dylib")]
unsafe extern "system" {
    safe fn CreatePopupMenu() -> HANDLE;
    safe fn DestroyMenu(m: HANDLE) -> BOOL;
    fn AppendMenuW(m: HANDLE, flags: u32, id: usize, text: *const u16) -> BOOL;
    fn TrackPopupMenuEx(m: HANDLE, flags: u32, x: i32, y: i32, h: HWND, exclude: *const c_void) -> i32;
}

struct Menu(HANDLE);
impl Drop for Menu {
    fn drop(&mut self) {
        DestroyMenu(self.0);
    }
}

/// The same entries as a plain Win32 menu; `owner` should be in the foreground.
pub fn track_native(owner: HWND, x: i32, y: i32, entries: &[Item]) -> Option<i32> {
    const CHECKED: u32 = 8;
    const SEPARATOR: u32 = 0x800;
    const RIGHTBUTTON: u32 = 2;
    const NONOTIFY: u32 = 0x80;
    const RETURNCMD: u32 = 0x100;
    let menu = Menu(CreatePopupMenu());
    for e in entries {
        let text = wide(&String::from_utf8_lossy(&e.label));
        let flags = match (e.kind, e.icon) {
            (Kind::Separator, _) => SEPARATOR,
            (_, Icon::Check) => CHECKED,
            _ => 0,
        };
        // SAFETY: text is NUL-terminated and copied by the call; a separator ignores it.
        unsafe { AppendMenuW(menu.0, flags, e.id as usize, if flags == SEPARATOR { null() } else { text.as_ptr() }) };
    }
    // SAFETY: menu and window are alive; no exclusion rectangle is passed.
    let chosen = unsafe { TrackPopupMenuEx(menu.0, RIGHTBUTTON | NONOTIFY | RETURNCMD, x, y, owner, null()) };
    (chosen != 0).then_some(chosen)
}

#[cfg(test)]
mod tests {
    use super::*;

    const DOWN: usize = 0x28;
    const UP: usize = 0x26;

    fn popup() -> Popup {
        Popup::new(&items(false, true, false, true, "Alt+`"), 100, 100, false, Theme::Dark).unwrap()
    }

    fn middle(p: &Popup, id: i32) -> isize {
        let i = p.picture.items.iter().position(|e| e.kind == Kind::Item && e.id == id).unwrap();
        let r = p.picture.layout.rows[i];
        (((r.t + r.b) / 2) as isize) << 16 | ((r.l + r.r) / 2) as isize
    }

    /// The window is never shown: its messages are fed in by hand.
    #[test]
    fn keys_choose_and_dismiss() {
        let key = |p: &mut Popup, vk: usize| p.on(WM_KEYDOWN, vk, 0);
        let mut p = popup();
        assert_eq!(key(&mut p, DOWN), None);
        assert_eq!(key(&mut p, 0x0D), Some(Some(PAUSE)));
        assert_eq!(key(&mut p, UP), None);
        assert_eq!(key(&mut p, 0x20), Some(Some(EXIT)), "Up from Pause wraps to Exit");
        assert_eq!(key(&mut p, 0x1B), Some(None));
        for (c, id) in [('k', CURSOR), ('r', RELOAD), ('e', EXIT)] {
            assert_eq!(popup().on(WM_CHAR, c as usize, 0), Some(Some(id)));
        }
        let mut p = popup();
        assert_eq!((key(&mut p, 0x23), key(&mut p, UP), key(&mut p, 0x0D)), (None, None, Some(Some(RELOAD))), "above Exit");
        // while paused "Resume" and "Reload config" share a letter
        let mut p = Popup::new(&items(true, true, false, true, "Alt+`"), 100, 100, false, Theme::Dark).unwrap();
        for id in [PAUSE, RELOAD, PAUSE] {
            assert_eq!(p.on(WM_CHAR, 'r' as usize, 0), None);
            assert_eq!(p.sel.map(|i| p.picture.items[i].id), Some(id));
        }
        let mut p = popup();
        // "Pause" and "Persistent hints" share a letter: taken in turn
        for id in [PAUSE, PERSISTENT, PAUSE] {
            assert_eq!(p.on(WM_CHAR, 'p' as usize, 0), None);
            assert_eq!(p.sel.map(|i| p.picture.items[i].id), Some(id));
        }
    }

    #[test]
    fn pointer_chooses_and_dismisses() {
        let mut p = popup();
        let (exit, config) = (middle(&p, EXIT), middle(&p, CONFIG));
        assert_eq!(p.on(WM_LBUTTONUP, 0, exit), None, "a release left over from the tray click");
        assert_eq!(p.on(WM_MOUSEMOVE, 0, config), None);
        assert_eq!((p.sel.map(|i| p.picture.items[i].id), p.keyboard), (Some(CONFIG), false));
        assert_eq!(p.on(WM_KEYDOWN, DOWN, 0), None);
        assert_eq!(p.on(WM_MOUSEMOVE, 0, config), None);
        assert!(p.keyboard, "an unmoved pointer must not take the selection back");
        assert_eq!(p.on(WM_LBUTTONDOWN, 0, exit), None);
        assert_eq!(p.on(WM_LBUTTONUP, 0, exit), Some(Some(EXIT)));
        assert_eq!(p.on(WM_RBUTTONDOWN, 0, 0), Some(None), "the shadow is outside the menu");
        assert_eq!(p.on(WM_LBUTTONDOWN, 0, -5 & 0xFFFF), Some(None));
        for (msg, w) in [(WM_ACTIVATE, 0), (WM_ACTIVATEAPP, 0), (WM_CAPTURECHANGED, 0), (WM_KILLFOCUS, 0), (WM_CLOSE, 0)] {
            assert_eq!(p.on(msg, w, 0), Some(None), "message {msg:#x}");
        }
        assert_eq!(p.on(WM_ACTIVATE, 1, 0), None);
    }

    /// Every pixel premultiplied, the panel opaque, the corner of the bitmap clear, and the highlights visible.
    #[test]
    fn picture_looks_right() {
        for (dpi, theme) in [96, 144, 192].into_iter().flat_map(|dpi| [(dpi, Theme::Dark), (dpi, Theme::Light)]) {
            let colours = menu_paint::palette(theme);
            let mut p = Picture::new(&items(false, true, false, true, "Alt+`"), dpi, theme).unwrap();
            let (w, panel) = (p.layout.size.w, p.layout.panel);
            assert_eq!(panel.r - panel.l, menu::scaled(menu::MIN_WIDTH - 2, dpi) + 2 * menu::scaled(1, dpi));
            let mut shot = |sel, keyboard| {
                p.paint(sel, keyboard);
                p.canvas.px().to_vec()
            };
            let (plain, hover, kbd) = (shot(None, false), shot(Some(2), false), shot(Some(2), true));
            assert!(plain.iter().all(|&c| [c >> 16 & 255, c >> 8 & 255, c & 255].iter().all(|&v| v <= c >> 24)));
            assert_eq!(plain[0], 0);
            assert_eq!(plain[((panel.t + menu::scaled(5, dpi)) * w + panel.l + 40) as usize], colours.panel);
            let accent = |px: &[u32]| px.iter().filter(|&&c| c == colours.accent).count();
            assert!(plain != hover && hover != kbd && accent(&kbd) > accent(&hover) + 500);
        }
    }

    /// The exact colours of the light menu; the dark ones are what they always were.
    #[test]
    fn light_colours() {
        for (theme, panel, accent) in [(Theme::Light, 0xFFF4_F5F2, 0xFFF9_3F2D), (Theme::Dark, 0xFF1C_2021, 0xFFF9_3F2D)] {
            let mut p = Picture::new(&items(false, true, false, true, "Alt+`"), 96, theme).unwrap();
            let (w, r) = (p.layout.size.w, p.layout.rows[2]);
            p.paint(Some(2), true);
            let px = p.canvas.px();
            // right of the panel's border, above the rows
            assert_eq!(px[((p.layout.panel.t + 4) * w + p.layout.panel.l + 40) as usize], panel);
            // the 2 px outline at the left edge of the selected row
            assert_eq!(px[((r.t + r.b) / 2 * w + r.l) as usize], accent);
        }
    }
}
