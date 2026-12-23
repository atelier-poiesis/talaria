//! Public behaviour of core/raster.rs: geometry against exact area coverage, compositing formulas, clipping, hostile input.
use talaria_core::geom::Rect;
use talaria_core::raster::{blit_mask, clear, draw_box, BoxPaint};

const W: usize = 64;
const H: usize = 48;

fn rect(l: i32, t: i32, r: i32, b: i32) -> Rect {
    Rect { l, t, r, b }
}

fn plain(background: u32, radius: i32) -> BoxPaint {
    BoxPaint { background, gradient: None, border_width: 0, border_color: 0, radius, shadow: None }
}

fn draw(at: Rect, p: &BoxPaint) -> Vec<u32> {
    let mut px = vec![0; W * H];
    draw_box(&mut px, W, H, at, p);
    px
}

fn get(px: &[u32], x: i32, y: i32) -> u32 {
    px[y as usize * W + x as usize]
}

/// a, r, g, b
fn split(p: u32) -> [i32; 4] {
    [(p >> 24) as i32, (p >> 16 & 255) as i32, (p >> 8 & 255) as i32, (p & 255) as i32]
}

fn premultiplied(px: &[u32]) -> bool {
    px.iter().all(|&p| split(p)[1..].iter().all(|&c| c <= split(p)[0]))
}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u32 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 16) as u32
    }
    fn range(&mut self, lo: i32, hi: i32) -> i32 {
        lo + (self.next() % (hi - lo + 1) as u32) as i32
    }
}

/// The canvas over a light (left half) and a dark (right half) backdrop, enlarged, as a 24-bit BMP under target/.
fn save(name: &str, px: &[u32], w: usize, h: usize, zoom: usize) {
    let (ow, oh) = (w * zoom, h * zoom);
    let stride = (ow * 3).div_ceil(4) * 4;
    let mut out = Vec::with_capacity(54 + stride * oh);
    out.extend_from_slice(b"BM");
    for v in [(54 + stride * oh) as u32, 0, 54, 40, ow as u32, oh as u32, 1 | 24 << 16, 0, 0, 0, 0, 0, 0] {
        out.extend_from_slice(&v.to_le_bytes());
    }
    for y in (0..oh).rev() {
        for x in 0..ow {
            let [a, r, g, b] = split(px[y / zoom * w + x / zoom]);
            let back = if x < ow / 2 { [240, 240, 240] } else { [28, 24, 24] };
            for (c, d) in [b, g, r].into_iter().zip(back) {
                out.push((c + d * (255 - a) / 255) as u8);
            }
        }
        out.resize(54 + stride * (oh - y), 0);
    }
    std::fs::write(std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("target").join(name), out).unwrap();
}

/// Exact-ish coverage (32x32 samples) of px (x, y) by a rounded rect in px units.
fn sampled(x: i32, y: i32, b: [f64; 4], rad: f64) -> f64 {
    if b[2] <= b[0] || b[3] <= b[1] {
        return 0.0;
    }
    let mut n = 0;
    for i in 0..1024 {
        let (sx, sy) = (x as f64 + (i % 32) as f64 / 32.0 + 1.0 / 64.0, y as f64 + (i / 32) as f64 / 32.0 + 1.0 / 64.0);
        let dx = (b[0] + rad - sx).max(sx - (b[2] - rad)).max(0.0);
        let dy = (b[1] + rad - sy).max(sy - (b[3] - rad)).max(0.0);
        let inside = sx >= b[0] && sx <= b[2] && sy >= b[1] && sy <= b[3];
        n += (inside && dx * dx + dy * dy <= rad * rad) as i32;
    }
    n as f64 / 1024.0
}

#[test]
fn whole_px_box_is_crisp() {
    let px = draw(rect(5, 7, 30, 26), &plain(0xff336699, 0));
    for y in 0..H as i32 {
        for x in 0..W as i32 {
            let inside = (5..30).contains(&x) && (7..26).contains(&y);
            assert_eq!(get(&px, x, y), if inside { 0xff336699 } else { 0 }, "{x},{y}");
        }
    }
}

#[test]
fn corners_match_area_coverage() {
    for rad in [1.0, 1.5, 2.0, 3.0, 4.0, 5.0, 6.25, 8.0, 40.0f64] {
        let px = draw(rect(3, 4, 28, 23), &plain(0xff000000, (rad * 256.0) as i32));
        for y in 0..H as i32 {
            for x in 0..W as i32 {
                let (got, want) = (split(get(&px, x, y))[0], 255.0 * sampled(x, y, [3.0, 4.0, 28.0, 23.0], rad.min(9.5)));
                assert!((got as f64 - want).abs() <= if rad < 4.0 { 17.0 } else { 11.0 }, "radius {rad} at {x},{y}: {got}, area {want}");
                // the four corners are mirror images
                if (3..28).contains(&x) && (4..23).contains(&y) {
                    assert_eq!(get(&px, x, y), get(&px, 30 - x, y));
                    assert_eq!(get(&px, x, y), get(&px, x, 26 - y));
                }
            }
        }
    }
}

#[test]
fn border_is_a_ring_inside_the_box() {
    for (bw, rad) in [(1.0, 0.0), (1.0, 4.0), (1.5, 4.0), (2.0, 4.0), (3.0, 2.0), (0.5, 5.0f64)] {
        let p = BoxPaint { border_width: (bw * 256.0) as i32, border_color: 0xff000000, ..plain(0, (rad * 256.0) as i32) };
        let px = draw(rect(3, 4, 28, 23), &p);
        for y in 0..H as i32 {
            for x in 0..W as i32 {
                let outer = sampled(x, y, [3.0, 4.0, 28.0, 23.0], rad);
                let inner = sampled(x, y, [3.0 + bw, 4.0 + bw, 28.0 - bw, 23.0 - bw], (rad - bw).max(0.0));
                let (got, want) = (split(get(&px, x, y))[0] as f64, 255.0 * (outer - inner));
                assert!((got - want).abs() <= 28.0, "border {bw} radius {rad} at {x},{y}: {got}, area {want}");
            }
        }
    }
    // a border wider than half the box fills it
    let p = BoxPaint { border_width: 100 * 256, border_color: 0xff00ff00, ..plain(0xffff0000, 0) };
    assert!(draw(rect(0, 0, W as i32, H as i32), &p).iter().all(|&c| c == 0xff00ff00));
}

#[test]
fn compositing_is_source_over() {
    let mut rng = Rng(7);
    for _ in 0..2000 {
        let (under, color, cov) = (rng.next(), rng.next(), rng.next() as u8);
        let mut px = [0u32; 1];
        clear(&mut px, under);
        let [da, dr, dg, db] = split(px[0]);
        assert_eq!(da, split(under)[0]);
        for (d, c) in [dr, dg, db].into_iter().zip(&split(under)[1..]) {
            assert_eq!(d, (c * da + 127) / 255);
        }
        // a glyph: alpha = coverage * A / 255, colour premultiplied by that alpha
        let a = (cov as i32 * split(color)[0] + 127) / 255;
        blit_mask(&mut px, 1, 1, 0, 0, &[cov], 1, 1, color);
        assert_eq!(split(px[0])[0], a + (da * (255 - a) + 127) / 255);
        for (i, d) in [(1, dr), (2, dg), (3, db)] {
            assert_eq!(split(px[0])[i], (split(color)[i] * a + 127) / 255 + (d * (255 - a) + 127) / 255);
        }
        assert!(premultiplied(&px));
    }
}

#[test]
fn shadow_layers_reach_the_total() {
    let at = rect(20, 16, 44, 32);
    for blur in 0..=12 {
        for total in 0..=255u32 {
            let p = BoxPaint { shadow: Some((0, 0, blur * 256, 0, total << 24)), ..plain(0xff000000, 0) };
            let k = if blur == 0 { 1 } else { blur.clamp(2, 8) };
            let layer = (255.0 * (1.0 - (1.0 - total as f64 / 255.0).powf(1.0 / k as f64))).round() as u32;
            let px = draw(at, &p);
            assert_eq!(get(&px, 20 - blur - 1, 24), 0);
            if blur >= 8 {
                // layers are 2 px or more apart: the first px completely inside the widest one sees only that one
                let x = 20.0 - blur as f64 + blur as f64 / k as f64;
                assert_eq!(get(&px, x.ceil() as i32, 24) >> 24, layer, "blur {blur} total {total}");
            }
            // with a wide spread the middle of a side sees every layer
            let p = BoxPaint { shadow: Some((0, 0, blur * 256, (blur + 2) * 256, total << 24)), ..p };
            let got = split(get(&draw(at, &p), 19, 24))[0];
            let want = (0..k).fold(0.0, |a, _| a + layer as f64 * (255.0 - a) / 255.0);
            assert!((got as f64 - want).abs() <= 3.0, "blur {blur} total {total}: {got}, {want}");
        }
    }
}

#[test]
fn shadow_stays_out_from_under_a_translucent_label() {
    let at = rect(20, 16, 44, 32);
    let shadow = Some((0, 256, 4 * 256, 0, 0xc0000000));
    for p in [plain(0x80ffffff, 1024), BoxPaint { gradient: Some((0x80ffffff, 0)), ..plain(0xffffffff, 1024) }, plain(0, 1024)] {
        let (with, without) = (draw(at, &BoxPaint { shadow, ..p }), draw(at, &p));
        assert_eq!(get(&with, 32, 24), get(&without, 32, 24));
        assert_eq!(get(&with, 20, 24), get(&without, 20, 24));
        assert!(get(&with, 32, 33) != 0 && get(&without, 32, 33) == 0);
        assert!(premultiplied(&with));
    }
    // under an opaque label the shadow cannot be seen, so skipping it there changes nothing: every inner px is the background
    let px = draw(at, &BoxPaint { shadow, ..plain(0xffffffff, 1024) });
    assert!((16..32).all(|y| get(&px, 32, y) == 0xffffffff) && (20..44).all(|x| get(&px, x, 24) == 0xffffffff));
}

#[test]
fn gradient_follows_the_css_angle() {
    let at = rect(8, 8, 40, 24);
    let g = |angle: i32| draw(at, &BoxPaint { gradient: Some((0xff0000ff, angle)), ..plain(0xffff0000, 0) });
    for (angle, first, last) in [
        (180_000, (20, 8), (20, 23)),
        (0, (20, 23), (20, 8)),
        (90_000, (8, 12), (39, 12)),
        (270_000, (39, 12), (8, 12)),
        (-90_000, (39, 12), (8, 12)),
        (450_000, (8, 12), (39, 12)),
        (135_000, (8, 8), (39, 23)),
        (315_000, (39, 23), (8, 8)),
    ] {
        let px = g(angle);
        let (a, b) = (split(get(&px, first.0, first.1)), split(get(&px, last.0, last.1)));
        assert!(a[1] >= 246 && a[3] <= 9 && b[3] >= 246 && b[1] <= 9, "{angle}: {a:?} {b:?}");
        assert!(px.iter().all(|&p| p == 0 || p >> 24 == 255));
    }
    // the formula of the CSS specification, at an odd angle
    let px = g(33_333);
    let (s, c) = 33.333f64.to_radians().sin_cos();
    for y in 8..24 {
        for x in 8..40 {
            let along = ((x as f64 + 0.5 - 24.0) * s - (y as f64 + 0.5 - 16.0) * c) / (32.0 * s + 16.0 * c) + 0.5;
            assert!((split(get(&px, x, y))[3] as f64 - 255.0 * along).abs() <= 1.0);
        }
    }
    // to transparent: fades out without a tint from the invisible colour
    let px = draw(at, &BoxPaint { gradient: Some((0x0000ff00, 90_000)), ..plain(0xffff0000, 0) });
    assert!(px.iter().all(|&p| split(p)[2] == 0 && split(p)[1] == split(p)[0]));
}

#[test]
fn clipping_cuts_and_nothing_else() {
    let p = BoxPaint {
        gradient: Some((0x80ffee11, 120_000)),
        border_width: 300,
        border_color: 0x90102030,
        shadow: Some((300, 500, 1100, 200, 0xa0000000)),
        ..plain(0xf0336699, 1100)
    };
    // a big canvas and a window into it
    let (bw, bh) = (200usize, 160usize);
    let mask: Vec<u8> = (0..12 * 9).map(|i| (i * 37 % 256) as u8).collect();
    for (x, y) in [(60, 50), (50, 40), (96, 70), (100, 50), (70, 78), (20, 20), (150, 120)] {
        let mut big = vec![0; bw * bh];
        draw_box(&mut big, bw, bh, rect(x, y, x + 25, y + 19), &p);
        blit_mask(&mut big, bw, bh, x + 5, y + 4, &mask, 12, 9, 0xffffffff);
        let mut px = vec![0; W * H];
        draw_box(&mut px, W, H, rect(x - 60, y - 50, x - 35, y - 31), &p);
        blit_mask(&mut px, W, H, x - 55, y - 46, &mask, 12, 9, 0xffffffff);
        for cy in 0..H {
            for cx in 0..W {
                assert_eq!(px[cy * W + cx], big[(cy + 50) * bw + cx + 60], "box {x},{y} px {cx},{cy}");
            }
        }
    }
}

#[test]
fn short_masks_and_canvases() {
    let mut px = vec![0u32; 4 * 4];
    blit_mask(&mut px, 4, 4, 0, 0, &[255; 7], 3, 3, 0xffffffff); // two complete rows of three
    assert_eq!(px.iter().filter(|&&p| p != 0).count(), 6);
    let mut px = vec![0u32; 10]; // claims to be 4x4, has two rows and a half
    draw_box(&mut px, 4, 4, rect(0, 0, 4, 4), &plain(0xffffffff, 0));
    assert_eq!(px.iter().filter(|&&p| p != 0).count(), 8);
    clear(&mut px, 0x80ffffff);
    assert!(px.iter().all(|&p| p == 0x80808080));
}

#[test]
fn hostile_input_is_harmless() {
    let ext = [i32::MIN, -1_000_001, -257, -1, 0, 1, 100, 256, 5000, 1 << 24, i32::MAX];
    let mut rng = Rng(99);
    let mut px = vec![0u32; W * H];
    for _ in 0..20_000 {
        let mut e = || if rng.next() < u32::MAX / 3 { ext[rng.next() as usize % ext.len()] } else { rng.range(-40, 90) };
        let at = rect(e(), e(), e(), e());
        let lens = [e(), e(), e() / 1000, e() / 1000, e(), e(), e()];
        let c = [rng.next(), rng.next(), rng.next(), rng.next(), rng.next()];
        let p = BoxPaint {
            background: c[0],
            gradient: (c[0] & 1 == 0).then_some((c[1], lens[4])),
            border_width: lens[0],
            border_color: c[2],
            radius: lens[1],
            shadow: (c[0] & 14 == 0).then_some((lens[5], lens[6], lens[2] * 100, lens[3] * 100, c[3])),
        };
        let sizes = [0, 1, 7, W, W * H, W * H + 1, usize::MAX];
        let (w, h) = (sizes[c[1] as usize % 7], sizes[c[2] as usize % 7]);
        if w < 1000 {
            draw_box(&mut px, w, h, at, &p);
        }
        blit_mask(&mut px, w, h, at.l, at.t, &[200; 50], sizes[c[3] as usize % 7], sizes[c[4] as usize % 7], c[4]);
        assert!(premultiplied(&px));
    }
}

#[test]
fn contact_sheet() {
    let (w, h) = (96usize, 150usize);
    let mut px = vec![0u32; w * h];
    let ring = |bw: i32, c: u32, p: BoxPaint| BoxPaint { border_width: bw, border_color: c, ..p };
    let paints = [
        plain(0x80808080, 1024),
        ring(256, 0x40000000, BoxPaint { shadow: Some((0, 256, 1024, 0, 0x73000000)), ..plain(0xfff93f2d, 1024) }),
        ring(256, 0xff000000, BoxPaint { shadow: Some((512, 768, 1536, 256, 0x99000000)), ..plain(0x80ffffff, 1024) }),
        ring(512, 0xffffff00, BoxPaint { gradient: Some((0xff0000ff, 135_000)), ..plain(0xffff0000, 1024) }),
        BoxPaint { gradient: Some((0, 90_000)), ..plain(0xccff0000, 1024) },
        ring(384, 0xff2f6bff, plain(0xffffffff, 1 << 20)),
    ];
    for (i, p) in paints.iter().enumerate() {
        for x in [12, 60] {
            draw_box(&mut px, w, h, rect(x, 5 + 25 * i as i32, x + 24, 24 + 25 * i as i32), p);
        }
    }
    save("raster.bmp", &px, w, h, 8);
}

/// cargo test --release --test raster -- --ignored --nocapture
#[test]
#[ignore = "timing"]
fn bench() {
    let (w, h) = (1920usize, 1080usize);
    let mut px = vec![0u32; w * h];
    let mask: Vec<u8> = (0..11 * 14).map(|i| if i % 3 == 0 { 255 } else { (i * 91 % 256) as u8 * (i as u8 % 2) }).collect();
    let border = BoxPaint { border_width: 256, border_color: 0x40000000, ..plain(0xfff93f2d, 1024) };
    let paints = [
        ("default", plain(0x80808080, 1024)),
        ("opaque + border", border),
        ("gradient", BoxPaint { gradient: Some((0xff0000ff, 135_000)), ..plain(0xffff0000, 1024) }),
        ("shadow 4px", BoxPaint { shadow: Some((0, 256, 1024, 0, 0x73000000)), ..border }),
    ];
    for (name, p) in &paints {
        let mut best = [f64::MAX; 3];
        for _ in 0..200 {
            let t0 = std::time::Instant::now();
            clear(&mut px, 0);
            let t1 = std::time::Instant::now();
            for i in 0..150 {
                let (x, y) = (26 + i % 6 * 300, 23 + i / 6 * 26);
                draw_box(&mut px, w, h, rect(x, y, x + 25, y + 19), p);
            }
            let t2 = std::time::Instant::now();
            for i in 0..300 {
                blit_mask(&mut px, w, h, 29 + i / 2 % 6 * 300 + i % 2 * 7, 25 + i / 12 * 26, &mask, 11, 14, 0xffffffff);
            }
            let t = [t1 - t0, t2 - t1, t2.elapsed()].map(|d| d.as_secs_f64() * 1e6);
            for (b, t) in best.iter_mut().zip(t) {
                *b = b.min(t);
            }
        }
        println!("{name}: clear {:.0} us, 150 boxes {:.0} us, 300 glyphs {:.0} us", best[0], best[1], best[2]);
    }
}
