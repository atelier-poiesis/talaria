//! The logo that shows for a moment that the app has started. `core::splash` decides where and how long; the main loop drives it.
use crate::act;
use crate::ffi::*;
use crate::overlay;
use crate::store;
use crate::win;
use crate::win_ui::{last_error, Canvas, Icon, Window};
use std::time::{Duration, Instant};
use talaria_core::config::Theme;
use talaria_core::geom::Rect;
use talaria_core::splash::{alpha, place, HOLD_MS};

#[link(name = "user32", kind = "raw-dylib")]
unsafe extern "system" {
    safe fn ShowWindow(h: HWND, cmd: i32) -> BOOL;
}

/// Click-through, never activated; dropping it removes it from the screen.
pub struct Splash {
    win: Window,
    canvas: Canvas,
    at: Rect,
    start: Instant,
    /// When the next step of the fade is due.
    pub due: Instant,
}

/// The app icon as a premultiplied bitmap.
fn picture(side: i32, theme: Theme) -> Option<Canvas> {
    let mut canvas = Canvas::new(side, side)?;
    canvas.draw_icon(&Icon::logo(side, theme)?).then_some(canvas)
}

impl Splash {
    /// Shows the logo on the monitor with the mouse cursor. A failure is only logged.
    pub fn show(theme: Theme) -> Option<Splash> {
        let splash = Splash::open(theme);
        if splash.is_none() {
            store::error(&format!("splash: error {}", last_error()));
        }
        splash
    }

    fn open(theme: Theme) -> Option<Splash> {
        const TOPMOST: u32 = 8;
        const TRANSPARENT: u32 = 0x20;
        const TOOLWINDOW: u32 = 0x80;
        const LAYERED: u32 = 0x8_0000;
        const NOACTIVATE: u32 = 0x0800_0000;
        const SW_SHOWNOACTIVATE: i32 = 4;
        let (work, dpi) = win::work_area(act::cursor())?;
        let at = place(&work, dpi);
        let canvas = picture(at.r - at.l, theme)?;
        let win = Window::create("TalariaSplash", overlay::overlay_proc, TOPMOST | TRANSPARENT | TOOLWINDOW | LAYERED | NOACTIVATE)?;
        if !overlay::update_faded(&win, &canvas, at, None, 255) {
            return None;
        }
        ShowWindow(win.hwnd(), SW_SHOWNOACTIVATE);
        let start = Instant::now();
        Some(Splash { win, canvas, at, start, due: start + Duration::from_millis(HOLD_MS.into()) })
    }

    /// Takes the next step of the fade if it is due. False = it is over.
    pub fn tick(&mut self) -> bool {
        const STEP: Duration = Duration::from_millis(15);
        let now = Instant::now();
        if now < self.due {
            return true;
        }
        self.due = now + STEP;
        let alpha = alpha(now.duration_since(self.start).as_millis().min(u32::MAX.into()) as u32);
        if alpha == 0 {
            return false;
        }
        let ok = overlay::update_faded(&self.win, &self.canvas, self.at, None, alpha);
        if !ok {
            store::error(&format!("splash: error {}", last_error()));
        }
        ok
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn picture_is_the_logo_with_its_alpha() {
        for (side, theme) in [160, 240, 320].into_iter().flat_map(|s| [(s, Theme::Dark), (s, Theme::Light)]) {
            let mut c = picture(side, theme).unwrap();
            let (w, px) = (c.w(), c.px());
            assert_eq!(px[0], 0, "the corners are transparent");
            assert!(px[w * w / 2 + w / 2] >> 24 >= 254, "GDI may round down");
            assert!(px.iter().all(|p| [p & 255, p >> 8 & 255, p >> 16 & 255].iter().all(|c| *c <= p >> 24)), "premultiplied");
        }
    }
}
