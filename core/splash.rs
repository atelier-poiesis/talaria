//! The logo shown for a moment when the app starts: its place on the screen and how it fades.
#[cfg(verus_only)]
use crate::geom::{inside, rect_ok};
use crate::geom::{sane, Rect};
#[cfg(verus_only)]
use vstd::prelude::*;

/// The logo is fully visible for this long.
#[cfg_attr(verus_only, verus_verify)]
pub const HOLD_MS: u32 = 500;
/// Then it fades out over this time.
#[cfg_attr(verus_only, verus_verify)]
pub const FADE_MS: u32 = 900;
/// Edge of the logo at 96 DPI.
#[cfg_attr(verus_only, verus_verify)]
const SIDE: i32 = 160;

/// The logo's square in the middle of the work area; smaller than usual if the area is.
#[cfg_attr(verus_only, verus_spec(r => ensures
    r.l < r.r,
    r.r - r.l == r.b - r.t,
    rect_ok(*work) && work.l < work.r && work.t < work.b ==> inside(r, *work),
))]
pub fn place(work: &Rect, dpi: u32) -> Rect {
    let a = sane(*work);
    let (w, h) = ((a.r - a.l).max(1), (a.b - a.t).max(1));
    let side = (SIDE * dpi.clamp(24, 960) as i32 / 96).min(w).min(h);
    let (l, t) = (a.l + (w - side) / 2, a.t + (h - side) / 2);
    Rect { l, t, r: l + side, b: t + side }
}

/// Opacity `ms` milliseconds after the logo appeared; 0 = it is over.
#[cfg_attr(verus_only, verus_spec(r => ensures
    ms <= HOLD_MS ==> r == 255,
    ms >= HOLD_MS + FADE_MS ==> r == 0,
))]
pub fn alpha(ms: u32) -> u8 {
    let left = HOLD_MS + FADE_MS - ms.clamp(HOLD_MS, HOLD_MS + FADE_MS);
    (left * 255 / FADE_MS) as u8
}
