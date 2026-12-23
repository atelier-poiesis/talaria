//! Layout and painting of whole labels through the public API.
use talaria_core::geom::{overlaps, Rect};
use talaria_core::input::Input;
use talaria_core::labels::Labels;
use talaria_core::raster::{blit_mask, draw_box, BoxPaint};
use talaria_core::style::*;
use talaria_core::view::{font_px, glyph_char, layout, paint, typed_bold, Glyphs, PAD};

const W: usize = 640;
const H: usize = 480;
const CANVAS: Rect = Rect { l: 0, t: 0, r: W as i32, b: H as i32 };
const ALPHABET: &[u8] = b"sadfjklewcmpgh";

/// themes/hints.css
fn default_style() -> Style {
    Style {
        background: 0x80808080,
        gradient: None,
        color: 0xffff2d20,
        opacity: 1000,
        border_width: 0,
        border_color: 0xff000000,
        radius: 4000,
        pad_t: 2000,
        pad_r: 5000,
        pad_b: 2000,
        pad_l: 5000,
        families: vec![b"Consolas".to_vec()],
        font_size: 12_000,
        weight: 700,
        italic: false,
        line_height: LineHeight::Mul(1250),
        letter_spacing: 0,
        transform: Transform::Upper,
        text_rendering: TextRendering::Crisp,
        shadow: None,
        min_width: 0,
        align: Align::Center,
        shift_x: Shift { value: 6000, pct: false },
        shift_y: Shift { value: -7000, pct: false },
    }
}

const TYPED: TypedStyle = TypedStyle { color: None, opacity: 450, weight: None };

/// Stand-in glyphs with the metrics of Consolas 12 px: a 5x8 px block standing on row 11, one corner px half covered.
fn glyphs(cov: u8) -> Glyphs {
    let (adv, cell) = (7usize, 14usize);
    let mut mask = vec![0u8; (adv + 2 * PAD) * cell];
    for y in 3..11 {
        for x in 1..6 {
            mask[y * (adv + 2 * PAD) + PAD + x] = if (x, y) == (1, 3) { cov / 2 } else { cov };
        }
    }
    Glyphs { cell_h: cell as i32, adv: vec![adv as i32; ALPHABET.len()], masks: vec![mask; ALPHABET.len()] }
}

/// Three labels: two stacked elements (the second one has to move) and one far away.
fn rects() -> Vec<Rect> {
    [(100, 100, 180, 120), (100, 110, 180, 130), (400, 300, 500, 320)].map(|(l, t, r, b)| Rect { l, t, r, b }).to_vec()
}

/// n labels in the grid of --benchdraw.
fn grid(n: i32) -> Vec<Rect> {
    (0..n).map(|i| (20 + i % 6 * 300, 30 + i / 6 * 26)).map(|(l, t)| Rect { l, t, r: l + 250, b: t + 22 }).collect()
}

fn input(n: usize, typed: &str) -> Input {
    let mut s = Input::new(Labels::new(n, ALPHABET), false, false, false, false);
    for c in typed.bytes() {
        s.on_key(c.to_ascii_uppercase() as u32, true);
        s.on_key(c.to_ascii_uppercase() as u32, false);
    }
    s
}

struct Scene {
    px: Vec<u32>,
    boxes: Vec<Rect>,
}

fn scene(rects: &[Rect], st: &Style, ty: &TypedStyle, typed: &str, dpi: u32, overlay: u32) -> Scene {
    let g = glyphs(255);
    let input = input(rects.len().max(20), typed); // at least 20 hints = two letters
    let boxes = layout(rects, input.labels(), st, &g, dpi, CANVAS);
    // stale content must not shine through a visible background; without one the caller clears
    let mut px = vec![if overlay >> 24 != 0 { 0xdeadbeef } else { 0 }; W * H];
    paint(&mut px, W, H, 0, 0, &boxes, &input, st, ty, &g, &g, dpi, overlay);
    Scene { px, boxes }
}

impl Scene {
    fn get(&self, x: i32, y: i32) -> u32 {
        self.px[y as usize * W + x as usize]
    }
}

fn width(r: &Rect) -> i32 {
    r.r - r.l
}

fn height(r: &Rect) -> i32 {
    r.b - r.t
}

#[test]
fn default_look() {
    let s = scene(&rects(), &default_style(), &TYPED, "", 96, 0);
    let b = s.boxes[0];
    assert_eq!(s.boxes.len(), 3);
    assert!(!overlaps(&s.boxes[0], &s.boxes[1]) && !overlaps(&s.boxes[1], &s.boxes[2]));
    assert_eq!(b, Rect { l: 106, t: 93, r: 130, b: 112 }); // translate(6px, -7px); 2 letters of 7 px + 2 * 5 px, 15 px line + 2 * 2 px
    assert_eq!(s.get(b.l + 2, b.t + 9), 0x80404040);
    assert_eq!((s.get(5, 5), s.get(300, 200)), (0, 0));
    assert!(
        (b.l..b.r).all(|x| s.get(x, b.t - 1) == 0 && s.get(x, b.b) == 0)
            && (b.t..b.b).all(|y| s.get(b.l - 1, y) == 0 && s.get(b.r, y) == 0)
    );
    assert!(s.get(b.l, b.t) >> 24 < 100); // rounded corner
                                          // text: x = 5 px in, y = 93 + 2 + (15 - 14) / 2 = 95.5, rounded to the even 96
    for (x, y, ink) in [
        (6, 7, true),
        (6, 13, true),
        (6, 14, false),
        (6, 5, false),
        (10, 9, true),
        (11, 9, false),
        (12, 9, false),
        (13, 9, true),
        (17, 9, true),
        (18, 9, false),
    ] {
        assert_eq!(s.get(b.l + x, b.t + y) == 0xffff2d20, ink, "{x},{y}");
    }
}

#[test]
fn typed_prefix_filters_and_dims() {
    let typed = scene(&grid(20), &default_style(), &TYPED, "s", 96, 0);
    let first = typed.boxes[0];
    let (dim, bright) = (typed.get(first.l + 8, first.t + 9), typed.get(first.l + 15, first.t + 9));
    assert_eq!(bright, 0xffff2d20);
    // 45% of the text colour over the background
    let a = (255 * 450 + 500) / 1000;
    assert_eq!(dim >> 24, a + (128 * (255 - a) + 127) / 255);
    // label 14 starts with the second letter of the alphabet and is gone
    let other = typed.boxes[14];
    assert!(typed.px.iter().any(|&p| p != 0));
    assert!((other.l..other.r).all(|x| typed.get(x, other.t + 9) == 0));
    // typed colour, and glyphs of their own for the typed letters
    let (g, g_typed) = (glyphs(255), glyphs(0));
    let state = input(20, "s");
    let mut px = vec![0; W * H];
    let ty = TypedStyle { color: Some(0xff00ff00), opacity: 1000, weight: Some(400) };
    paint(&mut px, W, H, 0, 0, &typed.boxes, &state, &default_style(), &ty, &g, &g, 96, 0);
    assert_eq!(px[(first.t as usize + 9) * W + first.l as usize + 8], 0xff00ff00);
    px.fill(0);
    paint(&mut px, W, H, 0, 0, &typed.boxes, &state, &default_style(), &ty, &g, &g_typed, 96, 0);
    assert_eq!(px[(first.t as usize + 9) * W + first.l as usize + 8], 0x80404040);
}

#[test]
fn overlay_gradient_min_width_opacity() {
    let st = Style {
        background: 0xffff0000,
        gradient: Some(Gradient { end: 0xff0000ff, angle: 180_000 }),
        opacity: 500,
        min_width: 40_000,
        pad_t: 2000,
        pad_r: 2000,
        pad_b: 2000,
        pad_l: 2000,
        shift_x: Shift { value: 0, pct: false },
        shift_y: Shift { value: 0, pct: false },
        ..default_style()
    };
    let s = scene(&rects(), &st, &TYPED, "", 96, 0x80000000);
    let b = s.boxes[0];
    assert_eq!((width(&b), b.l, b.t), (44, 100, 100));
    assert_eq!(s.get(5, 5), 0x80000000);
    let (top, bottom) = (s.get(b.l + 2, b.t + 1), s.get(b.l + 2, b.b - 2));
    assert!(top >> 16 & 255 > top & 255 && bottom & 255 > bottom >> 16 & 255);
    assert_eq!(top >> 24, 128 + (128 * 127 + 127) / 255);
}

/// The whole picture against hand-computed raster calls: every style property must arrive, scaled, in the right place.
#[test]
fn every_property_reaches_the_canvas() {
    let st = Style {
        background: 0xffffee88,
        border_width: 2000,
        border_color: 0xff0040c0,
        radius: 6000,
        pad_t: 4000,
        pad_r: 8000,
        pad_b: 6000,
        pad_l: 10_000,
        line_height: LineHeight::Px(16_000),
        letter_spacing: 4000,
        shadow: Some(Shadow { x: 2000, y: -4000, blur: 6000, spread: 8000, color: 0x80102030 }),
        align: Align::Left,
        ..default_style()
    };
    let ty = TypedStyle { color: Some(0xff008000), opacity: 1000, weight: Some(400) };
    // glyphs for the typed letters that are wider than the others: they must not move the next letter
    let g = glyphs(255);
    let wide = Glyphs { cell_h: 14, adv: vec![11; ALPHABET.len()], masks: vec![vec![200; (11 + 2 * PAD) * 14]; ALPHABET.len()] };
    for dpi in [96, 144] {
        let px = |css: i32| css * dpi / 96;
        let state = input(20, "s");
        let boxes = layout(&[Rect { l: 200, t: 200, r: 300, b: 220 }], state.labels(), &st, &g, dpi as u32, CANVAS);
        let at = boxes[0];
        assert_eq!((width(&at), height(&at)), (2 * (7 + px(4)) + px(10 + 8 + 2 * 2), px(16 + 4 + 6 + 2 * 2)));
        let mut seen = vec![0; W * H];
        paint(&mut seen, W, H, 0, 0, &boxes, &state, &st, &ty, &g, &wide, dpi as u32, 0);

        let look = BoxPaint {
            background: 0xffffee88,
            gradient: None,
            border_width: px(2) * 256,
            border_color: 0xff0040c0,
            radius: px(6) * 256,
            shadow: Some((px(2) * 256, px(-4) * 256, px(6) * 256, px(8) * 256, 0x80102030)),
        };
        let mut want = vec![0; W * H];
        draw_box(&mut want, W, H, at, &look);
        let (x, y) = (at.l + px(2 + 10) - PAD as i32, at.t + px(2 + 4) + (px(16) - 14) / 2);
        blit_mask(&mut want, W, H, x, y, &wide.masks[0], 11 + 2 * PAD, 14, 0xff008000);
        blit_mask(&mut want, W, H, x + 7 + px(4), y, &g.masks[0], 7 + 2 * PAD, 14, st.color);
        assert_eq!(seen.iter().zip(&want).filter(|(a, b)| a != b).count(), 0, "{dpi} dpi");
    }
}

#[test]
fn sizes_scale_and_round_like_v1() {
    let g = glyphs(255);
    let labels = Labels::new(20, ALPHABET);
    let size = |st: &Style, dpi| {
        let b = layout(&grid(1), &labels, st, &g, dpi, CANVAS)[0];
        (width(&b), height(&b))
    };
    let st = default_style();
    assert_eq!(size(&st, 96), (24, 19));
    assert_eq!(size(&st, 144), (14 + 15, 22 + 6)); // line 12 * 1.5 * 1.25 = 22.5, to the even 22
    assert_eq!(size(&st, 120), (14 + 13, 19 + 5)); // 12.5 + 14 px and 18.75 + 5 px, rounded up at the end
    assert_eq!(size(&Style { border_width: 1000, ..st.clone() }, 96), (26, 21));
    assert_eq!(size(&Style { letter_spacing: 500, ..st.clone() }, 96), (25, 19));
    assert_eq!(size(&Style { line_height: LineHeight::Normal, ..st.clone() }, 96), (24, 18));
    assert_eq!(size(&Style { line_height: LineHeight::Px(20_400), ..st.clone() }, 96), (24, 24));
    assert_eq!(size(&Style { min_width: 14_100, ..st.clone() }, 96), (25, 19));
    // dpi is clamped, never trusted
    assert_eq!(size(&st, 0), size(&st, 24));
    assert_eq!(size(&st, u32::MAX), size(&st, 960));
    for (size, dpi, px) in [
        (12_000, 96, 12),
        (12_000, 108, 14),
        (10_000, 120, 12),
        (13_000, 144, 20),
        (1000, 96, 6),
        (-5, 96, 6),
        (12_000, 0, 6),
        (11_000, 120, 14),
    ] {
        assert_eq!(font_px(&Style { font_size: size, ..st.clone() }, dpi), px, "{size} at {dpi}");
    }
}

#[test]
fn alignment() {
    // 41 px of room for two letters of 7 px: 13.5 px left of them when centred. Each letter is rounded to the even px: 124.5, 131.5
    for (align, x, x2) in [(Align::Left, 111, 118), (Align::Center, 124, 132), (Align::Right, 138, 145)] {
        let s = scene(&rects(), &Style { align, min_width: 41_000, ..default_style() }, &TYPED, "", 96, 0);
        let b = s.boxes[0];
        assert_eq!((b.l, width(&b)), (106, 51));
        let ink: Vec<i32> = (b.l..b.r).filter(|&x| s.get(x, b.t + 9) == 0xffff2d20).collect();
        assert_eq!(ink, (x + 1..x + 6).chain(x2 + 1..x2 + 6).collect::<Vec<_>>(), "{align:?}");
    }
}

#[test]
fn text_transform_and_weight() {
    let st = default_style();
    let with = |transform| Style { transform, ..st.clone() };
    assert_eq!(b"aZ0".map(|c| glyph_char(c, &with(Transform::Upper))), *b"AZ0");
    assert_eq!(b"aZ0".map(|c| glyph_char(c, &with(Transform::Lower))), *b"az0");
    assert_eq!(b"aZ0".map(|c| glyph_char(c, &with(Transform::None))), *b"aZ0");
    assert!(typed_bold(&st, &TYPED));
    assert!(!typed_bold(&st, &TypedStyle { weight: Some(599), ..TYPED }));
    assert!(typed_bold(&Style { weight: 400, ..st.clone() }, &TypedStyle { weight: Some(600), ..TYPED }));
    assert!(!typed_bold(&Style { weight: 400, ..st }, &TYPED));
}

#[test]
fn first_label_is_on_top() {
    let g = glyphs(255);
    let boxes = [Rect { l: 10, t: 10, r: 40, b: 30 }, Rect { l: 20, t: 15, r: 50, b: 35 }];
    let paint_with = |boxes: &[Rect], n: usize| {
        let mut px = vec![0; W * H];
        let st = Style { background: 0xff102030, gradient: Some(Gradient { end: 0xff302010, angle: 0 }), ..default_style() };
        paint(&mut px, W, H, 0, 0, boxes, &input(n, ""), &st, &TYPED, &g, &g, 96, 0);
        px
    };
    let (both, one) = (paint_with(&boxes, 2), paint_with(&boxes[..1], 2)); // fewer boxes than labels is fine too
    for y in 14..26 {
        for x in 14..36 {
            assert_eq!(both[y * W + x], one[y * W + x]);
        }
    }
    // the canvas origin only moves the picture
    let mut px = vec![0; W * H];
    let moved = boxes.map(|b| Rect { l: b.l - 1900, t: b.t + 700, r: b.r - 1900, b: b.b + 700 });
    let st = default_style();
    paint(&mut px, W, H, -1900, 700, &moved, &input(2, ""), &st, &TYPED, &g, &g, 96, 0);
    let mut same = vec![0; W * H];
    paint(&mut same, W, H, 0, 0, &boxes, &input(2, ""), &st, &TYPED, &g, &g, 96, 0);
    assert!(px == same);
}

#[test]
fn hostile_input_is_harmless() {
    let ext = [i32::MIN, -10_000_001, -4000, -1, 0, 1, 700, 1000, 5000, 60_000, 10_000_000, i32::MAX];
    let mut seed = 42u64;
    let mut next = move || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        (seed >> 20) as usize
    };
    let mut px = vec![0u32; 90 * 70];
    for round in 0..3000 {
        let mut e = || ext[next() % ext.len()];
        let st = Style {
            background: e() as u32,
            gradient: (e() > 0).then_some(Gradient { end: e() as u32, angle: e() }),
            color: 0x90ffffff,
            opacity: e(),
            border_width: e(),
            border_color: e() as u32,
            radius: e(),
            pad_t: e(),
            pad_r: e(),
            pad_b: e(),
            pad_l: e(),
            font_size: e(),
            line_height: [LineHeight::Normal, LineHeight::Mul(e()), LineHeight::Px(e())][round % 3],
            letter_spacing: e(),
            shadow: (e() > 1000).then_some(Shadow { x: e(), y: e(), blur: e(), spread: e(), color: e() as u32 }),
            min_width: e(),
            align: [Align::Left, Align::Center, Align::Right][round % 3],
            shift_x: Shift { value: e(), pct: e() > 0 },
            ..default_style()
        };
        let ty = TypedStyle { color: None, opacity: e(), weight: None };
        let g = Glyphs {
            cell_h: [14, e(), 3][round % 3],
            adv: vec![7, e(), e()],
            masks: vec![vec![255; 40], vec![], vec![9; 154], vec![200; 154]],
        };
        let some: Vec<Rect> = (0..5).map(|_| Rect { l: e(), t: e(), r: e(), b: e() }).collect();
        let state = input(30, if round % 2 == 0 { "s" } else { "" });
        let dpi = e() as u32;
        font_px(&st, dpi);
        let boxes = layout(&some, state.labels(), &st, &g, dpi, Rect { l: e(), t: e(), r: e(), b: e() });
        assert_eq!(boxes.len(), 5);
        let (w, h) = [(90, 70), (0, 5), (7, usize::MAX), (90 * 70, 1), (100, 100)][round % 5];
        for b in [&boxes, &some] {
            paint(&mut px, w, h, e(), e(), b, &state, &st, &ty, &g, &g, dpi, e() as u32);
            assert!(px.iter().all(|&p| p >> 24 >= p >> 16 & 255 && p >> 24 >= p >> 8 & 255 && p >> 24 >= p & 255));
        }
    }
}

/// cargo test --release --test view -- --ignored --nocapture
#[test]
#[ignore = "timing"]
fn bench() {
    let (w, h) = (1920usize, 1080usize);
    let screen = Rect { l: 0, t: 0, r: w as i32, b: h as i32 };
    let (g, state, rects) = (glyphs(255), input(150, ""), grid(150));
    let mut px = vec![0u32; w * h];
    let shadow = Some(Shadow { x: 0, y: 1000, blur: 4000, spread: 0, color: 0x73000000 });
    let bordered = Style { background: 0xfff93f2d, border_width: 1000, border_color: 0x40000000, ..default_style() };
    for (name, st) in
        [("default", default_style()), ("opaque + border", bordered.clone()), ("opaque + border + shadow", Style { shadow, ..bordered })]
    {
        let mut best = [f64::MAX; 3];
        for _ in 0..300 {
            let t0 = std::time::Instant::now();
            let boxes = layout(&rects, state.labels(), &st, &g, 96, screen);
            let t1 = std::time::Instant::now();
            paint(&mut px, w, h, 0, 0, &[], &state, &st, &TYPED, &g, &g, 96, 0);
            let t2 = std::time::Instant::now();
            paint(&mut px, w, h, 0, 0, &boxes, &state, &st, &TYPED, &g, &g, 96, 0);
            let t = [t1 - t0, t2 - t1, t2.elapsed()].map(|d| d.as_secs_f64() * 1e6);
            best = [0, 1, 2].map(|i| best[i].min(t[i]));
        }
        println!("{name}: layout {:.0} us, clear {:.0} us, clear + 150 labels {:.0} us", best[0], best[1], best[2]);
    }
}
