//! Grid mode: cell geometry, keys, zoom, monitors.
use talaria_core::geom::Rect;
use talaria_core::grid::*;
use talaria_core::input::{Mod, Mods};
use talaria_core::style::{Shadow, Style};
use talaria_core::view::{grid_label_dpi, grid_line, paint_grid, Glyphs};

const MAIN: Rect = Rect { l: 0, t: 0, r: 1920, b: 1080 };
const LEFT: Rect = Rect { l: -2560, t: -300, r: 0, b: 1140 };
const NO_MODS: Mods = Mods { lshift: false, rshift: false, lctrl: false, rctrl: false };
const SWALLOWED: Decision = Decision { swallow: true, event: Event::None };
const PASSED: Decision = Decision { swallow: false, event: Event::None };
const REDRAW: Decision = Decision { swallow: true, event: Event::Redraw };
const ENTER: u32 = 0x0D;
const SPACE: u32 = 0x20;
const BACK: u32 = 0x08;
const TAB: u32 = 0x09;
const LSHIFT: u32 = 0xA0;
const RCTRL: u32 = 0xA3;

fn grid() -> Grid {
    Grid::new(vec![LEFT, MAIN], 5, 5, 0, NO_MODS).unwrap()
}

/// The key that types a cell's letter.
fn key(c: u8) -> u32 {
    match c {
        b',' => 0xBC,
        b'.' => 0xBE,
        c => c.to_ascii_uppercase().into(),
    }
}

fn tap(g: &mut Grid, vk: u32) -> Decision {
    tap_flagged(g, vk, false)
}

fn tap_flagged(g: &mut Grid, vk: u32, extended: bool) -> Decision {
    let d = g.on_key(vk, extended, true);
    assert_eq!(g.on_key(vk, extended, false), Decision { swallow: d.swallow, event: Event::None });
    d
}

struct Random(u64);
impl Random {
    fn next(&mut self, n: u64) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (self.0 >> 33) % n
    }
}

#[test]
fn cells_of_a_full_hd_monitor() {
    for (i, (l, t)) in
        [(0, 0), (640, 0), (1280, 0), (0, 360), (640, 360), (1280, 360), (0, 720), (640, 720), (1280, 720)].into_iter().enumerate()
    {
        assert_eq!(cell(&MAIN, i), Rect { l, t, r: l + 640, b: t + 360 });
    }
    // sides that 3 does not divide, left of and above the origin
    let a = Rect { l: -10, t: -7, r: 0, b: 4 };
    assert_eq!(cell(&a, 0), Rect { l: -10, t: -7, r: -7, b: -4 });
    assert_eq!(cell(&a, 4), Rect { l: -7, t: -4, r: -4, b: 0 });
    assert_eq!(cell(&a, 8), Rect { l: -4, t: 0, r: 0, b: 4 });
}

#[test]
fn cells_tile_the_area() {
    for (w, h) in (1..14).flat_map(|w| (1..14).map(move |h| (w, h))) {
        let a = Rect { l: -5, t: 3, r: -5 + w, b: 3 + h };
        let cells: Vec<Rect> = (0..9).map(|i| cell(&a, i)).collect();
        for (x, y) in (a.l - 2..a.r + 2).flat_map(|x| (a.t - 2..a.b + 2).map(move |y| (x, y))) {
            let has = |c: &&Rect| c.l <= x && x < c.r && c.t <= y && y < c.b;
            assert_eq!(cells.iter().filter(has).count(), usize::from(has(&&a)), "{w}x{h} at {x},{y}");
        }
    }
}

#[test]
fn odd_rects_are_harmless() {
    let all = Rect { l: i32::MIN, t: i32::MIN, r: i32::MAX, b: i32::MAX };
    assert_eq!((cell(&all, 0).l, cell(&all, 8).r), (i32::MIN, i32::MAX));
    assert!(can_split(&all));
    let inverted = Rect { l: 9, t: 9, r: -9, b: -9 };
    assert_eq!(cell(&inverted, 4), Rect { l: 9, t: 9, r: 9, b: 9 });
    assert!(!can_split(&inverted));
    assert_eq!(cell(&MAIN, 9), cell(&MAIN, 8));
    assert_eq!(cell(&MAIN, usize::MAX), cell(&MAIN, 8));
}

#[test]
fn letters_and_keys_agree() {
    for (i, &c) in LETTERS.iter().enumerate() {
        assert_eq!(key_cell(key(c)), Some(i), "{}", c as char);
    }
    assert_eq!((0..=0x1FF).filter(|&vk| key_cell(vk).is_some()).count(), 18, "letters and keypad digits");
}

/// The keypad's keys in the order of the cells: (with NumLock, without).
const KEYPAD: [(u32, u32); 9] =
    [(0x67, 0x24), (0x68, 0x26), (0x69, 0x21), (0x64, 0x25), (0x65, 0x0C), (0x66, 0x27), (0x61, 0x23), (0x62, 0x28), (0x63, 0x22)];

#[test]
fn the_keypad_zooms_like_the_letters() {
    for (i, (digit, nav)) in KEYPAD.into_iter().enumerate() {
        for vk in [digit, nav] {
            let mut g = grid();
            assert_eq!(tap(&mut g, vk), REDRAW, "{vk:#x}");
            assert_eq!(g.area(), cell(&MAIN, i), "{vk:#x}");
            assert_eq!(g.on_key(vk, false, true), REDRAW);
            assert_eq!(g.on_key(vk, false, true), SWALLOWED, "auto-repeat");
        }
        // the real navigation keys still close
        if nav != 0x0C {
            let mut g = grid();
            assert_eq!(tap_flagged(&mut g, nav, true), Decision { swallow: true, event: Event::Close }, "{nav:#x}");
            assert_eq!(g.area(), MAIN);
        }
    }
}

#[test]
fn keypad_zero_goes_back() {
    for zero in [0x60, 0x2D] {
        let mut g = grid();
        tap(&mut g, 0x67);
        assert_eq!((tap(&mut g, zero), g.area()), (REDRAW, MAIN));
        assert_eq!(tap(&mut g, zero), SWALLOWED);
        assert_eq!(tap_flagged(&mut g, 0x2D, true).event, Event::Close, "the real Insert key");
    }
    for decimal in [0x6E, 0x2E] {
        assert_eq!(tap(&mut grid(), decimal).event, Event::Close);
    }
}

#[test]
fn keypad_enter_and_plus_click() {
    for (vk, extended) in [(ENTER, true), (0x6B, false)] {
        for (held, kind) in [(None, Mod::None), (Some(LSHIFT), Mod::Right), (Some(RCTRL), Mod::Double)] {
            let mut g = grid();
            tap(&mut g, 0x65);
            if let Some(k) = held {
                g.on_key(k, k == RCTRL, true);
            }
            assert_eq!(tap_flagged(&mut g, vk, extended), Decision { swallow: true, event: Event::Click(kind) });
        }
    }
}

/// Letting go of Shift while a keypad key is down (or switching NumLock) changes the code between its press and its release.
#[test]
fn a_keypad_key_is_one_key_whatever_its_code() {
    let mut g = grid();
    assert_eq!(g.on_key(0x24, false, true), REDRAW);
    assert_eq!(g.on_key(0x67, false, true), SWALLOWED, "still the same press");
    assert_eq!(g.on_key(0x67, false, false), SWALLOWED);
    assert_eq!(g.on_key(0x67, false, true), REDRAW);
    // the real Home key is another key
    assert_eq!(g.on_key(0x24, true, false), PASSED);
}

#[test]
fn a_navigation_hotkey_does_not_zoom_while_held() {
    let mut g = Grid::new(vec![MAIN], 0, 0, 0x24, NO_MODS).unwrap();
    assert_eq!([g.on_key(0x24, false, true), g.on_key(0x24, false, false)], [SWALLOWED, PASSED]);
    assert_eq!(g.on_key(0x24, false, true), REDRAW);
}

#[test]
fn fake_shifts() {
    assert!(is_fake_shift(0xA0, 0x22A) && is_fake_shift(0xA1, 0x236));
    assert!(!is_fake_shift(0xA0, 0x2A) && !is_fake_shift(0xA1, 0x36) && !is_fake_shift(0xA2, 0x21D) && !is_fake_shift(0x24, 0x22A));
}

#[test]
fn opens_on_the_monitor_with_the_cursor() {
    let at = |x, y| Grid::new(vec![LEFT, MAIN], x, y, 0, NO_MODS).unwrap().monitor();
    assert_eq!([at(-1, 0), at(0, 0), at(1919, 1079), at(-2560, -300), at(5000, 5000)], [0, 1, 1, 0, 0]);
    assert!(Grid::new(vec![], 0, 0, 0, NO_MODS).is_none());
    assert!(Grid::new(vec![MAIN, Rect { l: 5, t: 5, r: 5, b: 9 }], 0, 0, 0, NO_MODS).is_none());
    assert_eq!((grid().area(), grid().screen_rect(), grid().target()), (MAIN, MAIN, (960, 540)));
}

#[test]
fn zoom_and_back() {
    let mut g = grid();
    assert_eq!(tap(&mut g, key(b'o')), REDRAW);
    assert_eq!(g.area(), Rect { l: 1280, t: 0, r: 1920, b: 360 });
    assert_eq!(tap(&mut g, key(b',')), REDRAW);
    assert_eq!(g.area(), Rect { l: 1493, t: 240, r: 1706, b: 360 });
    assert_eq!(g.target(), (1599, 300));
    assert_eq!(tap(&mut g, BACK), REDRAW);
    assert_eq!(g.area(), Rect { l: 1280, t: 0, r: 1920, b: 360 });
    assert_eq!(tap(&mut g, BACK), REDRAW);
    assert_eq!(g.area(), MAIN);
    assert_eq!(tap(&mut g, BACK), SWALLOWED);
    assert_eq!(g.area(), MAIN);
}

/// Every pixel of a monitor can be reached to within 4 px, in a handful of keys; then the cell keys do nothing.
#[test]
fn zoom_ends_close_to_any_pixel() {
    let ultrawide = Rect { l: -5120, t: 200, r: 0, b: 1640 };
    let portrait = Rect { l: 0, t: 0, r: 1080, b: 1920 };
    let mut rnd = Random(7);
    for m in [MAIN, LEFT, ultrawide, portrait] {
        for _ in 0..500 {
            let (x, y) = (m.l + rnd.next((m.r - m.l) as u64) as i32, m.t + rnd.next((m.b - m.t) as u64) as i32);
            let mut g = Grid::new(vec![m], x, y, 0, NO_MODS).unwrap();
            let mut keys = 0;
            loop {
                let a = g.area();
                let i = (0..9).find(|&i| (cell(&a, i).l..cell(&a, i).r).contains(&x) && (cell(&a, i).t..cell(&a, i).b).contains(&y));
                let d = tap(&mut g, key(LETTERS[i.unwrap()]));
                if d == SWALLOWED {
                    assert_eq!(g.area(), a);
                    break;
                }
                assert_eq!(d, REDRAW);
                keys += 1;
            }
            let (tx, ty) = g.target();
            assert!((tx - x).abs() <= 4 && (ty - y).abs() <= 4 && keys <= 6, "{x},{y} -> {tx},{ty} after {keys} keys");
        }
    }
}

#[test]
fn the_smallest_areas() {
    let a = |w, h| Rect { l: 0, t: 0, r: w, b: h };
    assert!(can_split(&a(9, 3)) && can_split(&a(3, 9)));
    assert!(!can_split(&a(8, 8)) && !can_split(&a(100, 2)) && !can_split(&a(2, 100)));
}

#[test]
fn click_kinds() {
    for vk in [ENTER, SPACE] {
        for (held, kind) in [(&[][..], Mod::None), (&[LSHIFT], Mod::Right), (&[RCTRL], Mod::Double), (&[RCTRL, LSHIFT], Mod::Right)] {
            let mut g = grid();
            tap(&mut g, key(b'k'));
            for &k in held {
                assert_eq!(g.on_key(k, false, true), Decision { swallow: false, event: Event::Redraw });
            }
            assert_eq!(g.modifier(), kind);
            assert_eq!(tap(&mut g, vk), Decision { swallow: true, event: Event::Click(kind) });
            assert_eq!(g.target(), (960, 540));
            // the click is decided: nothing changes any more
            for vk in [key(b'u'), BACK, TAB, ENTER, 0x1B] {
                assert_eq!(tap(&mut g, vk), SWALLOWED);
            }
            assert_eq!(g.target(), (960, 540));
        }
    }
}

#[test]
fn tab_cycles_through_the_monitors() {
    let mut g = grid();
    tap(&mut g, key(b'u'));
    assert_eq!(tap(&mut g, TAB), REDRAW);
    assert_eq!((g.monitor(), g.area()), (0, LEFT));
    tap(&mut g, TAB);
    assert_eq!((g.monitor(), g.area()), (1, MAIN), "whole monitor again");
    let third = Rect { l: 1920, t: 0, r: 2720, b: 600 };
    let mut g = Grid::new(vec![LEFT, MAIN, third], -1, 0, 0, Mods { rshift: true, ..NO_MODS }).unwrap();
    let mut seen = vec![g.monitor()];
    for _ in 0..3 {
        tap(&mut g, TAB);
        seen.push(g.monitor());
    }
    assert_eq!(seen, [0, 2, 1, 0]);
    // a single monitor: back to all of it
    let mut g = Grid::new(vec![MAIN], 0, 0, 0, NO_MODS).unwrap();
    tap(&mut g, key(b'u'));
    assert_eq!((tap(&mut g, TAB), g.area()), (REDRAW, MAIN));
}

#[test]
fn other_keys_close() {
    for vk in [0x1B, key(b'q'), 0x70, 0xC0, 0x90, 0, 256, u32::MAX] {
        let mut g = grid();
        assert_eq!(tap(&mut g, vk), Decision { swallow: true, event: Event::Close }, "{vk:#x}");
        assert_eq!(tap(&mut g, key(b'u')), SWALLOWED);
        assert_eq!(g.area(), MAIN);
    }
}

#[test]
fn auto_repeat_does_nothing() {
    let mut g = grid();
    assert_eq!(g.on_key(key(b'u'), false, true), REDRAW);
    let a = g.area();
    assert_eq!([g.on_key(key(b'u'), false, true), g.on_key(key(b'u'), false, true), g.on_key(key(b'u'), false, false)], [SWALLOWED; 3]);
    assert_eq!(g.area(), a);
    assert_eq!(g.on_key(key(b'u'), false, false), PASSED);
    assert_eq!(g.on_key(key(b'u'), false, true), REDRAW);
}

/// Holding the hotkey for a moment must not close the grid it opened, and the system has to see the key go up.
#[test]
fn the_hotkey_itself() {
    let shift = Mods { lshift: true, ..NO_MODS };
    let mut g = Grid::new(vec![MAIN], 0, 0, 0xC0, shift).unwrap();
    assert_eq!(g.modifier(), Mod::Right);
    assert_eq!([g.on_key(0xC0, false, true), g.on_key(0xC0, false, true), g.on_key(0xC0, false, false)], [SWALLOWED, SWALLOWED, PASSED]);
    assert_eq!(g.on_key(LSHIFT, false, false), Decision { swallow: false, event: Event::Redraw });
    assert_eq!(g.modifier(), Mod::None);
    assert_eq!(g.on_key(0xC0, false, true).event, Event::Close);
    // already released when the grid opened: its key-up is none of our business, a press closes
    let mut g = grid();
    assert_eq!(g.on_key(0xC0, false, false), PASSED);
    assert_eq!(g.on_key(0xC0, false, true).event, Event::Close);
}

#[test]
fn random_keys_keep_the_area_on_the_monitor() {
    let mut rnd = Random(99);
    for _ in 0..500 {
        let mut g = grid();
        for _ in 0..60 {
            let vk = match rnd.next(12) {
                0 => rnd.next(256) as u32,
                1 => BACK,
                2 => TAB,
                3 => LSHIFT,
                _ => key(LETTERS[rnd.next(9) as usize]),
            };
            g.on_key(vk, false, rnd.next(3) > 0);
            let (a, m, (x, y)) = (g.area(), g.screen_rect(), g.target());
            assert_eq!(m, [LEFT, MAIN][g.monitor()]);
            assert!(m.l <= a.l && m.t <= a.t && a.r <= m.r && a.b <= m.b);
            assert!(a.l <= x && x < a.r && a.t <= y && y < a.b);
        }
    }
}

// ---- painting ----

const W: usize = 90;
const H: usize = 60;

/// Letters that are solid 4x6 blocks.
fn blocks() -> Glyphs {
    let mask = [[0, 0, 255, 255, 255, 255, 0, 0]; 6].concat();
    Glyphs { cell_h: 6, adv: vec![4; 9], masks: vec![mask; 9] }
}

fn css(text: &str) -> (Style, Style) {
    let c = talaria_core::css::parse(text.as_bytes());
    assert!(c.error.is_none() && c.warnings.is_empty());
    let [plain, ..] = c.grid_labels;
    (c.grid, plain)
}

fn painted(area: Rect, text: &str, letters: bool) -> Vec<u32> {
    let (grid, st) = css(text);
    let (g, mut px) = (blocks(), vec![0; W * H]);
    paint_grid(&mut px, W, H, -100, 50, &area, &grid, 96, &st, letters.then_some((&g, 96)));
    px
}

#[test]
fn lines_fill_and_letters() {
    let area = Rect { l: -100, t: 50, r: -10, b: 110 }; // the whole canvas
    let px =
        painted(area, ".grid { background: #00f; border: 2px solid #f00 } .grid .h { color: #fff; background: none; padding: 0 }", true);
    for y in 0..H {
        for x in 0..W {
            // cells of 30x20; lines 2 px wide around their borders; letters 4x6 in their middle
            let line = [29, 30, 59, 60].contains(&x) || [19, 20, 39, 40].contains(&y);
            let letter = (13..17).contains(&(x % 30)) && (7..13).contains(&(y % 20));
            let want = if line {
                0xFFFF_0000
            } else if letter {
                0xFFFF_FFFF
            } else {
                0xFF00_00FF
            };
            assert_eq!(px[y * W + x], want, "{x},{y}");
        }
    }
}

#[test]
fn the_frame_lies_outside_the_area() {
    let area = Rect { l: -80, t: 60, r: -71, b: 66 }; // 20..29 x 10..16: cells of 3x2
    let px = painted(area, ".grid { background: none; border: 1px solid #f00 }", false);
    for y in 0..H {
        for x in 0..W {
            let inside = (20..29).contains(&x) && (10..16).contains(&y);
            let frame = (19..30).contains(&x) && (9..17).contains(&y) && !inside;
            // the cells are high enough for upright lines only
            let line = inside && (x == 23 || x == 26);
            assert_eq!(px[y * W + x], if frame || line { 0xFFFF_0000 } else { 0 }, "{x},{y}");
        }
    }
}

#[test]
fn translucent_lines_show_no_crossings() {
    let area = Rect { l: -100, t: 50, r: -10, b: 110 };
    let px = painted(area, ".grid { background: none; border: 3px solid rgba(255, 0, 0, 0.5) }", false);
    let colours: std::collections::BTreeSet<u32> = px.into_iter().collect();
    assert_eq!(colours.len(), 2, "nothing and one shade of the line: {colours:x?}");
}

#[test]
fn letters_shrink_with_the_cells() {
    let (_, st) = css("");
    let dpi = |w, h, dpi| grid_label_dpi(&st, &Rect { l: 0, t: 0, r: w, b: h }, dpi);
    assert_eq!((dpi(1920, 1080, 96), dpi(3840, 2160, 192)), (Some(96), Some(192)));
    let small = dpi(213, 120, 96).unwrap();
    assert!((24..96).contains(&small) || small == 96);
    let smaller = dpi(71, 60, 96).unwrap();
    assert!(smaller < small && smaller >= 24);
    assert_eq!((dpi(23, 13, 96), dpi(0, 0, 96), dpi(-5, 900, 96)), (None, None, None));
    let huge = Style { font_size: i32::MAX, pad_l: i32::MAX, min_width: i32::MIN, ..st };
    assert_eq!(grid_label_dpi(&huge, &MAIN, u32::MAX), None);
}

#[test]
fn line_width() {
    let width = |text: &str, dpi| grid_line(&css(text).0, dpi);
    assert_eq!([96, 144, 192].map(|dpi| width("", dpi)), [1, 2, 2]);
    assert_eq!(width(".grid { border: 0.2px solid red }", 96), 1);
    assert_eq!(width(".grid { border: none }", 96) + width(".grid { border: 3px solid transparent }", 96), 0);
}

#[test]
fn painting_takes_any_input() {
    let (grid, mut st) = css(".grid { background: linear-gradient(90deg, #f00, #00f8); border: 10000px solid #0f08 }");
    st.shadow = Some(Shadow { x: i32::MIN, y: i32::MAX, blur: 5000, spread: i32::MAX, color: 0x80FF_0000 });
    st.pad_l = i32::MIN;
    let edges = [i32::MIN, -100, 0, 1, 40, i32::MAX];
    let g = Glyphs { cell_h: i32::MAX, adv: vec![3, -1, i32::MAX], masks: vec![vec![255; 5]; 4] };
    for (l, r) in edges.into_iter().flat_map(|l| edges.map(|r| (l, r))) {
        let mut px = vec![0; 7 * 5];
        paint_grid(&mut px, 7, 9, l, r, &Rect { l, t: r, r, b: l }, &grid, u32::MAX, &st, Some((&g, 0)));
        paint_grid(&mut px, 7, 5, 0, 0, &Rect { l, t: l, r, b: r }, &grid, 0, &st, Some((&g, u32::MAX)));
        assert!(px.iter().all(|p| [16, 8, 0].iter().all(|s| p >> s & 255 <= p >> 24)), "premultiplied");
    }
}
