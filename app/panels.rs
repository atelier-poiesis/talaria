//! Click targets in the panels that WinRust's file manager draws itself and does not describe to UI Automation.
use crate::ffi::*;
use crate::win;
use crate::win_ui::Canvas;
use talaria_core::geom::Rect;
use talaria_core::hints::{kind, Elem};
use talaria_core::panes;

/// Finds the targets in a picture: pixels, width, height, DPI.
type Find = fn(&[u32], usize, usize, u32) -> Vec<Rect>;

/// Pixels of the largest picture taken.
const MAX_AREA: i64 = 4096 * 4096;

#[link(name = "user32", kind = "raw-dylib")]
unsafe extern "system" {
    safe fn PrintWindow(h: HWND, dc: HANDLE, flags: u32) -> BOOL;
}

/// Is this a window with such panels? For any other window this is one class name query.
pub fn present(h: HWND) -> bool {
    win::class_name(h) == "RustExplorer" && win::process_name(win::pid(h)).eq_ignore_ascii_case("rust-explorer")
}

/// The targets in screen coordinates; `src` counts up from `first`. Whatever fails only means fewer of them.
pub fn targets(h: HWND, first: usize) -> Vec<Elem> {
    let mut found = Vec::new();
    win::each_window(h, |panel| {
        // Neither kind is a list item, because these can only be clicked with the mouse.
        let (kind, find): (u32, Find) = match win::class_name(panel).as_str() {
            "RxNav" => (kind::HYPERLINK, panes::rows),
            "RxChrome" => (kind::BUTTON, panes::strips),
            _ => return,
        };
        let at = win::window_rect(panel);
        let Some(mut canvas) = picture(panel, at) else { return };
        let (w, h) = (canvas.w(), canvas.h());
        // UI Automation reports real controls inside the panel (the address bar's Edit) itself
        let mut controls = Vec::new();
        win::each_window(panel, |c| controls.extend(win::is_visible(c).then(|| win::window_rect(c))));
        for r in find(canvas.px(), w, h, win::dpi(panel)) {
            let rect = Rect { l: at.l + r.l, t: at.t + r.t, r: at.l + r.r, b: at.t + r.b };
            if !controls.iter().any(|c| centre_in(&rect, c)) {
                found.push(Elem { rect, kind, pats: 0, focusable: false, src: (first + found.len()) as u32 });
            }
        }
    });
    found
}

/// What the window shows, also where other windows cover it. The window draws it anew into our bitmap; the screen is not read.
fn picture(h: HWND, at: Rect) -> Option<Canvas> {
    let (w, height) = (at.r - at.l, at.b - at.t);
    if !win::is_visible(h) || i64::from(w) * i64::from(height) > MAX_AREA || !win::responds(h) {
        return None;
    }
    let canvas = Canvas::new(w, height)?;
    (PrintWindow(h, canvas.dc(), 0) != 0).then_some(canvas)
}

fn centre_in(r: &Rect, area: &Rect) -> bool {
    let (x, y) = (r.l + (r.r - r.l) / 2, r.t + (r.b - r.t) / 2);
    area.l <= x && x < area.r && area.t <= y && y < area.b
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn other_windows_have_no_panels() {
        assert!(!present(0) && targets(0x7fff_fff0, 0).is_empty());
        assert!(picture(0, Rect { l: 0, t: 0, r: 10, b: 10 }).is_none());
    }

    #[test]
    fn centre() {
        let edit = Rect { l: 100, t: 50, r: 300, b: 70 };
        assert!(centre_in(&Rect { l: 90, t: 40, r: 310, b: 80 }, &edit));
        assert!(centre_in(&Rect { l: 100, t: 50, r: 101, b: 51 }, &edit));
        assert!(!centre_in(&Rect { l: 300, t: 50, r: 302, b: 70 }, &edit));
        assert!(!centre_in(&Rect { l: 40, t: 50, r: 110, b: 70 }, &edit));
    }
}
