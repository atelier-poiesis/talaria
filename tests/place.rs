use talaria_core::geom::{contains, overlaps, Rect, Size, COORD};
use talaria_core::place::{self, place};
use talaria_core::style::Shift;

fn rect(l: i32, t: i32, r: i32, b: i32) -> Rect {
    Rect { l, t, r, b }
}

/// A box from position and size.
fn at(x: i32, y: i32, w: i32, h: i32) -> Rect {
    rect(x, y, x + w, y + h)
}

const fn px(milli: i32) -> Shift {
    Shift { value: milli, pct: false }
}

fn size(w: i32, h: i32) -> Size {
    Size { w, h }
}

const CANVAS: Rect = Rect { l: 0, t: 0, r: 1000, b: 600 };
const FULL_HD: Rect = Rect { l: 0, t: 0, r: 1920, b: 1080 };
/// The default hints.css: translate(6px, -7px).
const SX: Shift = px(6000);
const SY: Shift = px(-7000);

fn overlapping_pairs(boxes: &[Rect]) -> usize {
    (0..boxes.len()).map(|i| boxes[..i].iter().filter(|b| overlaps(b, &boxes[i])).count()).sum()
}

// ---------------------------------------------------------------- a naive model as the reference

struct Model {
    ox: i32,
    oy: i32,
    cols: i32,
    rows: i32,
    cells: Vec<Vec<Rect>>,
}

impl Model {
    fn new(c: &Rect) -> Model {
        let (cols, rows) = (((c.r - c.l) / 32 + 1).max(1), ((c.b - c.t) / 32 + 1).max(1));
        Model { ox: c.l, oy: c.t, cols, rows, cells: vec![Vec::new(); (cols * rows) as usize] }
    }

    fn cells_of(&self, r: &Rect) -> Vec<usize> {
        let col = |x: i32| ((x - self.ox) / 32).min(self.cols - 1).max(0);
        let row = |y: i32| ((y - self.oy) / 32).min(self.rows - 1).max(0);
        (row(r.t)..=row(r.b)).flat_map(|y| (col(r.l)..=col(r.r)).map(move |x| (x, y))).map(|(x, y)| (y * self.cols + x) as usize).collect()
    }

    fn add(&mut self, r: Rect) {
        for c in self.cells_of(&r) {
            self.cells[c].push(r);
        }
    }

    fn find(&self, b: &Rect) -> Option<Rect> {
        self.cells_of(b).into_iter().find_map(|c| self.cells[c].iter().find(|k| overlaps(k, b)).copied())
    }

    fn shift_right(&self, from: Rect, canvas: &Rect, limit: i32, gap: i32) -> Option<Rect> {
        let mut c = from;
        for _ in 0..64 {
            let Some(k) = self.find(&c) else { return Some(c) };
            let x = (k.r + gap).max(c.l + 1);
            if x > limit || x + (c.r - c.l) > canvas.r {
                return None;
            }
            c = at(x, c.t, c.r - c.l, c.b - c.t);
        }
        None
    }
}

fn model_clamp(b: Rect, c: &Rect) -> Rect {
    let (w, h) = (b.r - b.l, b.b - b.t);
    at(b.l.min(c.r - w).max(c.l), b.t.min(c.b - h).max(c.t), w, h)
}

/// The whole placement in floating point. `scale` = dpi / 96.
fn model_place(elems: &[Rect], sizes: &[Size], sx: Shift, sy: Shift, scale: f64, canvas: Rect) -> Vec<Rect> {
    let mut ring: Vec<(i32, i32)> = (-6..=6).flat_map(|y| (-10..=10).map(move |x| (x * 4, y * 4))).filter(|p| *p != (0, 0)).collect();
    ring.sort_by_key(|(x, y)| (x * x + y * y, -y, *x));
    let offset = |s: Shift, own: i32| {
        let v = s.value as f64 / 1000.0;
        (if s.pct { own as f64 * v / 100.0 } else { v * scale }).round() as i32
    };
    let gap = (scale.round_ties_even() as i32).max(1);
    let mut placed = Model::new(&canvas);
    let mut out = Vec::new();
    for (el, s) in elems.iter().zip(sizes) {
        let start = model_clamp(at(el.l + offset(sx, s.w), el.t + offset(sy, s.h), s.w, s.h), &canvas);
        let limit = el.r + (el.r - el.l) / 2;
        let mut pick = placed.shift_right(start, &canvas, limit, gap);
        for k in 1..=8 {
            let y = start.t + k * s.h;
            if pick.is_some() || y >= el.b || y + s.h > canvas.b {
                break;
            }
            pick = placed.shift_right(at(start.l, y, s.w, s.h), &canvas, limit, gap);
        }
        let pick = pick
            .or_else(|| placed.shift_right(model_clamp(at(el.l, el.b - s.h, s.w, s.h), &canvas), &canvas, limit, gap))
            .or_else(|| {
                ring.iter().map(|(x, y)| at(start.l + x, start.t + y, s.w, s.h)).find(|b| contains(&canvas, b) && placed.find(b).is_none())
            })
            .unwrap_or(start);
        out.push(pick);
        placed.add(pick);
    }
    out
}

struct Rng(u64);
impl Rng {
    fn below(&mut self, n: i32) -> i32 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        ((self.0 >> 33) % n as u64) as i32
    }
}

#[test]
fn same_as_v1_on_random_input() {
    let mut rng = Rng(11);
    let (mut moved, mut stuck) = (0, 0);
    for round in 0..1500 {
        let n = 1 + rng.below(150);
        let span = [100, 300, 900][round % 3];
        let canvas = at(rng.below(200) - 100, rng.below(200) - 100, 60 + rng.below(span), 40 + rng.below(span));
        let dpi = [96, 120, 144, 168, 192, 240, 288][rng.below(7) as usize];
        let elems: Vec<Rect> = (0..n)
            .map(|_| at(canvas.l + rng.below(span) - 20, canvas.t + rng.below(span) - 20, 1 + rng.below(120), 1 + rng.below(60)))
            .collect();
        let sizes: Vec<Size> = (0..n).map(|_| size(rng.below(50), rng.below(30))).collect();
        let shift = |rng: &mut Rng| Shift { value: rng.below(400) * 250 - 50_000, pct: rng.below(2) == 0 };
        let (sx, sy) = if round % 2 == 0 { (SX, SY) } else { (shift(&mut rng), shift(&mut rng)) };
        let got = place(&elems, &sizes, sx, sy, dpi, canvas);
        assert_eq!(got, model_place(&elems, &sizes, sx, sy, dpi as f64 / 96.0, canvas), "round {round}");
        stuck += overlapping_pairs(&got);
        moved += got.iter().zip(&elems).filter(|(b, e)| b.l > e.r).count();
    }
    assert!(moved > 100 && stuck > 100, "the random input reaches the fallbacks: {moved} moved, {stuck} overlaps");
}

/// Two boxes on the same element, everything else walled off: the second one lands on ring spot after ring spot.
#[test]
fn ring_order() {
    let mut want: Vec<(i32, i32)> = (-6..=6).flat_map(|y| (-10..=10).map(move |x| (x * 4, y * 4))).collect();
    want.sort_by_key(|(x, y)| (x * x + y * y, -y, *x));
    // 4 x 4 labels on a 1 px element tile the ring exactly; the element is lower than a label, so only the ring applies
    let n = want.len() + 1;
    let boxes = place(&vec![at(500, 300, 1, 1); n], &vec![size(4, 4); n], px(0), px(0), 96, CANVAS);
    // the bottom-left corner candidate (500, 297) overlaps the start until the end
    let spots: Vec<(i32, i32)> = boxes.iter().map(|b| (b.l - 500, b.t - 300)).collect();
    assert_eq!(spots[..n - 1], want[..]);
    assert_eq!(boxes[n - 1], boxes[0], "all taken: stays at the start");
}

// ---------------------------------------------------------------- single rules

fn one(el: Rect, s: Size, sx: Shift, sy: Shift, dpi: u32) -> Rect {
    place(&[el], &[s], sx, sy, dpi, CANVAS)[0]
}

#[test]
fn css_shift() {
    let (el, s) = (at(100, 100, 80, 20), size(30, 16));
    assert_eq!(one(el, s, SX, SY, 96), at(106, 93, 30, 16));
    assert_eq!(one(el, s, SX, SY, 144), at(109, 89, 30, 16), "-10.5 rounds away from zero");
    let pct = |v| Shift { value: v, pct: true };
    assert_eq!(one(el, s, pct(-50_000), pct(-100_000), 192), at(85, 84, 30, 16), "% of its own size, not DPI scaled");
    assert_eq!(one(el, s, px(500), px(-500), 96), at(101, 99, 30, 16));
    assert_eq!(one(el, s, px(499), px(-499), 96), at(100, 100, 30, 16));
}

#[test]
fn pushed_into_the_canvas() {
    assert_eq!(one(at(990, 2, 10, 20), size(30, 16), SX, SY, 96), at(970, 0, 30, 16));
    assert_eq!(one(at(-50, 700, 20, 20), size(30, 16), SX, SY, 96), at(0, 584, 30, 16));
    assert_eq!(one(at(50, 50, 20, 20), size(2000, 16), SX, SY, 96), at(0, 43, 2000, 16), "too wide: left edge wins");
}

#[test]
fn neighbour_moves_right() {
    let b = place(&[at(100, 100, 100, 20), at(100, 110, 100, 20)], &[size(30, 16); 2], SX, SY, 96, CANVAS);
    assert_eq!(b, [at(106, 93, 30, 16), at(137, 103, 30, 16)]);
}

#[test]
fn no_room_to_the_right_moves_down() {
    let b = place(&[at(100, 100, 10, 40); 2], &[size(30, 16); 2], SX, SY, 96, CANVAS);
    assert_eq!(b, [at(106, 93, 30, 16), at(106, 109, 30, 16)]);
}

#[test]
fn dense_grids_do_not_overlap() {
    for (cw, ch, cols, rows) in [(40, 18, 12, 30), (28, 22, 20, 22), (60, 24, 16, 24), (30, 20, 30, 12)] {
        let elems: Vec<Rect> = (0..cols * rows).map(|i| at(10 + i % cols * cw, 10 + i / cols * ch, cw, ch)).collect();
        let sizes: Vec<Size> = (0..cols * rows).map(|i| size(if i % cols % 3 == 0 { 36 } else { 24 }, 16)).collect();
        let boxes = place(&elems, &sizes, SX, SY, 96, FULL_HD);
        assert_eq!(overlapping_pairs(&boxes), 0, "{cw} x {ch}");
        assert!(boxes.iter().all(|b| contains(&FULL_HD, b)));
    }
}

#[test]
fn odd_input_is_harmless() {
    assert!(place(&[], &[size(1, 1)], SX, SY, 96, CANVAS).is_empty());
    assert_eq!(place(&[CANVAS; 3], &[size(30, 16); 2], SX, SY, 96, CANVAS).len(), 2);
    let (lo, hi) = (i32::MIN, i32::MAX);
    let elems = [rect(lo, lo, hi, hi), rect(hi, hi, lo, lo), rect(hi, lo, hi, lo), CANVAS];
    let sizes = [size(hi, hi), size(lo, lo), size(0, 0), size(20, 10)];
    let far = Shift { value: hi, pct: true };
    let near = Shift { value: lo, pct: false };
    for canvas in [rect(lo, lo, hi, hi), rect(hi, hi, lo, lo), rect(0, 0, 0, 0), CANVAS] {
        for dpi in [0, 96, u32::MAX] {
            for (sx, sy) in [(far, near), (near, far)] {
                assert_eq!(place(&elems, &sizes, sx, sy, dpi, canvas).len(), 4);
            }
        }
    }
    // thousands of giant labels: the grid gets coarser instead of eating memory
    let boxes = place(&[FULL_HD; 5000], &[size(4096, 4096); 5000], SX, SY, 96, rect(-COORD, -COORD, COORD, COORD));
    assert_eq!(boxes.len(), 5000);
}

#[test]
fn coordinate_range_is_the_one_of_geom() {
    assert_eq!(place::COORD, COORD);
}

/// cargo test --release --test place -- --ignored --nocapture
#[test]
#[ignore = "prints timings"]
fn timing() {
    type Layout = fn(i32) -> Rect;
    let cases: [(&str, Layout); 3] = [
        ("26 x 20 px grid", |i| at(10 + i % 30 * 26, 10 + i / 30 * 20, 26, 20)),
        ("spread out", |i| at(10 + i % 30 * 60, 10 + i / 30 * 50, 50, 30)),
        ("all on one spot", |_| at(600, 400, 60, 20)),
    ];
    for (name, f) in cases {
        let elems: Vec<Rect> = (0..600).map(f).collect();
        let mut best = u128::MAX;
        for _ in 0..200 {
            let t = std::time::Instant::now();
            std::hint::black_box(place(&elems, &[size(30, 16); 600], SX, SY, 96, FULL_HD));
            best = best.min(t.elapsed().as_nanos());
        }
        println!("place: 600 labels, {name}: {} us", best / 1000);
    }
}
