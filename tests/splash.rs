//! Public behaviour of core/splash.rs.
use talaria_core::geom::Rect;
use talaria_core::splash::{alpha, place, FADE_MS, HOLD_MS};

#[test]
fn centred_and_scaled() {
    let work = Rect { l: 0, t: 0, r: 1920, b: 1040 };
    assert_eq!(place(&work, 96), Rect { l: 880, t: 440, r: 1040, b: 600 });
    assert_eq!(place(&work, 144), Rect { l: 840, t: 400, r: 1080, b: 640 });
    let left = Rect { l: -1280, t: -100, r: 0, b: 900 };
    assert_eq!(place(&left, 96), Rect { l: -720, t: 320, r: -560, b: 480 });
    assert_eq!(place(&Rect { l: 10, t: 10, r: 60, b: 500 }, 96), Rect { l: 10, t: 230, r: 60, b: 280 });
}

#[test]
fn holds_then_fades_evenly() {
    assert_eq!([0, HOLD_MS, HOLD_MS + FADE_MS / 2, HOLD_MS + FADE_MS, u32::MAX].map(alpha), [255, 255, 127, 0, 0]);
    // no visible steps at 60 frames per second
    assert!((0..2000).all(|ms| (0..=5).contains(&(i32::from(alpha(ms)) - i32::from(alpha(ms + 16))))));
}
