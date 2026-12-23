//! `panes`: click targets found in drawn (synthetic) pictures of a navigation pane and of tabs, toolbar and address bar.
use talaria_core::geom::Rect;
use talaria_core::panes::{rows, strips, MAX_TARGETS};

/// Colours of a theme: background, text, dim text, card, frame, address bar.
#[derive(Clone, Copy)]
struct Theme {
    back: u32,
    text: u32,
    dim: u32,
    card: u32,
    line: u32,
    field: u32,
}

const DARK: Theme = Theme { back: 0x1c2021, text: 0xf5f5f7, dim: 0x939597, card: 0x363a3b, line: 0x363a3b, field: 0x292c2d };
const LIGHT: Theme = Theme { back: 0xf3f3f3, text: 0x1a1a1a, dim: 0x5f5f5f, card: 0xe4e4e4, line: 0xd0d0d0, field: 0xffffff };
/// Fills only 18 away from the background (summed over R, G, B).
const FAINT_DARK: Theme = Theme { card: 0x222627, line: 0x222627, field: 0x222627, ..DARK };
const FAINT_LIGHT: Theme = Theme { card: 0xededed, line: 0xededed, field: 0xededed, ..LIGHT };
const THEMES: [Theme; 4] = [DARK, LIGHT, FAINT_DARK, FAINT_LIGHT];
const DPIS: [u32; 5] = [96, 120, 144, 192, 288];

/// A picture; all positions are given at 96 dpi.
struct Pic {
    px: Vec<u32>,
    w: usize,
    h: usize,
    dpi: u32,
    c: Theme,
}

type Box4 = (i32, i32, i32, i32);

impl Pic {
    fn new(w: i32, h: i32, dpi: u32, c: Theme) -> Pic {
        let (w, h) = ((w * dpi as i32 / 96) as usize, (h * dpi as i32 / 96) as usize);
        Pic { px: vec![c.back; w * h], w, h, dpi, c }
    }

    fn at(&self, v: i32) -> i32 {
        (v * self.dpi as i32 + 48).div_euclid(96)
    }

    /// Filled rectangle with round corners, cut off by the picture's edges.
    fn fill(&mut self, (l, t, r, b): Box4, round: i32, color: u32) {
        let (l, t, r, b, q) = (self.at(l), self.at(t), self.at(r), self.at(b), self.at(round));
        for y in t.max(0)..b.min(self.h as i32) {
            for x in l.max(0)..r.min(self.w as i32) {
                let dx = (l + q - x).max(x - (r - 1 - q)).max(0);
                let dy = (t + q - y).max(y - (b - 1 - q)).max(0);
                if dx == 0 || dy == 0 || dx * dx + dy * dy <= q * q {
                    self.px[y as usize * self.w + x as usize] = color;
                }
            }
        }
    }

    /// Letters: 4 px wide with 2 px between them, a gap of 5 px in the middle.
    fn text(&mut self, x: i32, y: i32, letters: i32, color: u32) -> Box4 {
        let mut at = x;
        for i in 0..letters {
            self.fill((at, y, at + 1, y + 10), 0, color);
            self.fill((at, y + 4, at + 4, y + 5), 0, color);
            self.fill((at + 3, y + 3, at + 4, y + 10), 0, color);
            at += if i + 1 == letters {
                4
            } else if i == letters / 2 {
                9
            } else {
                6
            };
        }
        (x, y, at, y + 10)
    }

    fn icon(&mut self, x: i32, y: i32) -> Box4 {
        let c = self.c.text;
        self.fill((x, y, x + 16, y + 2), 0, c);
        self.fill((x, y + 14, x + 16, y + 16), 0, c);
        self.fill((x, y, x + 2, y + 16), 0, c);
        self.fill((x + 14, y, x + 16, y + 16), 0, c);
        (x, y, x + 16, y + 16)
    }

    /// The separator of a path, 7 px wide.
    fn chevron(&mut self, x: i32, y: i32) {
        for i in 0..6 {
            self.fill((x + i, y + i, x + i + 2, y + i + 1), 0, self.c.dim);
            self.fill((x + i, y + 11 - i, x + i + 2, y + 12 - i), 0, self.c.dim);
        }
    }

    /// Icon and name, the icon 16 px high from y on.
    fn entry(&mut self, y: i32, letters: i32) -> Box4 {
        self.icon(24, y);
        let t = self.text(56, y + 3, letters, self.c.dim);
        (24, y, t.2, y + 16)
    }

    /// Icon, name, usage bar, free space: 38 px high.
    fn drive(&mut self, y: i32) -> Box4 {
        self.icon(25, y + 2);
        self.text(56, y, 9, self.c.dim);
        self.fill((56, y + 17, 210, y + 21), 2, 0x6a6e70);
        self.fill((56, y + 17, 90, y + 21), 2, 0xff4b33);
        self.text(56, y + 28, 14, self.c.dim);
        (25, y, 210, y + 38)
    }

    fn card(&mut self, y: i32, color: u32) -> Box4 {
        self.fill((8, y, 224, y + 34), 5, color);
        self.fill((8, y + 9, 11, y + 25), 1, 0xff4b33);
        self.entry(y + 9, 7);
        (8, y, 224, y + 34)
    }

    fn noise(&mut self, seed: u64, levels: u32) {
        let mut r = Rng(seed);
        for p in &mut self.px {
            for shift in [0, 8, 16] {
                let v = (*p >> shift & 0xff) as i32 + (r.next() % (2 * levels as u64 + 1)) as i32 - levels as i32;
                *p = *p & !(0xff << shift) | (v.clamp(0, 255) as u32) << shift;
            }
        }
    }

    /// Up to `levels` brighter towards the right.
    fn gradient(&mut self, levels: usize) {
        for (i, p) in self.px.iter_mut().enumerate() {
            let d = (i % self.w * (levels + 1) / self.w) as u32;
            *p = [0, 8, 16].iter().fold(0, |q, s| q | ((*p >> s & 0xff) + d).min(255) << s);
        }
    }

    fn rows(&self) -> Vec<Rect> {
        checked(rows(&self.px, self.w, self.h, self.dpi), self.w, self.h)
    }

    fn strips(&self) -> Vec<Rect> {
        checked(strips(&self.px, self.w, self.h, self.dpi), self.w, self.h)
    }

    /// Same number of rects, every edge within 2 px (at 96 dpi).
    fn expect(&self, got: &[Rect], want: &[Box4]) {
        let near = |a: i32, b: i32| (a - self.at(b)).abs() <= self.at(2);
        let same = got.len() == want.len()
            && got.iter().zip(want).all(|(g, w)| near(g.l, w.0) && near(g.t, w.1) && near(g.r, w.2) && near(g.b, w.3));
        let k = |v: i32| v * 96 / self.dpi as i32;
        let got: Vec<Box4> = got.iter().map(|g| (k(g.l), k(g.t), k(g.r), k(g.b))).collect();
        assert!(same, "at {} dpi on {:06x}/{:06x}\n got {got:?}\nwant {want:?}", self.dpi, self.c.back, self.c.card);
    }
}

fn checked(v: Vec<Rect>, w: usize, h: usize) -> Vec<Rect> {
    assert!(v.len() <= MAX_TARGETS);
    for r in &v {
        assert!(0 <= r.l && r.l < r.r && r.r <= w as i32 && 0 <= r.t && r.t < r.b && r.b <= h as i32, "{r:?} in {w}x{h}");
    }
    v
}

fn everywhere(test: impl Fn(u32, Theme)) {
    for c in THEMES {
        for dpi in DPIS {
            test(dpi, c);
        }
    }
}

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0 >> 11
    }

    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
}

/// A whole navigation pane like the real one; returns what must be found.
fn navigation(p: &mut Pic) -> Vec<Box4> {
    p.text(18, 22, 12, p.c.dim);
    let mut want = vec![p.entry(50, 4), p.entry(84, 7), p.card(116, p.c.card), p.entry(161, 9), p.card(192, p.c.card)];
    want.push(p.drive(234)); // 8 px below the card
    want.push(p.drive(286));
    p.text(18, 342, 9, p.c.dim);
    want.push(p.entry(370, 20));
    want.push(p.drive(400)); // cut off
    let last = want.len() - 1;
    want[last] = (25, 400, 111, 412);
    p.fill((231, 0, 232, 412), 0, p.c.line);
    want
}

#[test]
fn navigation_pane() {
    everywhere(|dpi, c| {
        let mut p = Pic::new(232, 412, dpi, c);
        let want = navigation(&mut p);
        p.expect(&p.rows(), &want);
    });
}

#[test]
fn borders_are_no_targets() {
    everywhere(|dpi, c| {
        let mut p = Pic::new(232, 412, dpi, c);
        let mut want = navigation(&mut p);
        p.fill((0, 0, 232, 1), 0, p.c.line);
        p.fill((0, 411, 232, 412), 0, p.c.line);
        p.fill((0, 0, 1, 412), 0, p.c.line);
        p.fill((16, 336, 216, 337), 0, p.c.line);
        want[8].3 = 411;
        p.expect(&p.rows(), &want);
    });
}

#[test]
fn noise_and_gradients_change_nothing() {
    for c in [DARK, LIGHT] {
        for dpi in [96, 144, 192] {
            let mut p = Pic::new(232, 412, dpi, c);
            let want = navigation(&mut p);
            let mut q = Pic::new(1200, 88, dpi, c);
            let want2 = window_top(&mut q);
            p.noise(7, 2);
            q.noise(8, 2);
            p.expect(&p.rows(), &want);
            q.expect(&q.strips(), &want2);
            let mut p = Pic::new(232, 412, dpi, c);
            navigation(&mut p);
            let mut q = Pic::new(1200, 88, dpi, c);
            window_top(&mut q);
            p.gradient(4);
            q.gradient(4);
            p.expect(&p.rows(), &want);
            q.expect(&q.strips(), &want2);
        }
    }
}

#[test]
fn entries_cut_off_at_the_top() {
    everywhere(|dpi, c| {
        // only the free space of a drive is left: no icon, but in line with the other names
        let mut p = Pic::new(232, 200, dpi, c);
        p.drive(-28);
        let mut want = vec![(56, 0, 142, 10), p.entry(30, 5), p.entry(64, 5)];
        p.expect(&p.rows(), &want);
        // a heading at the edge is still a heading, and a few px of an entry are not enough
        let mut p = Pic::new(232, 200, dpi, c);
        p.text(18, -1, 9, c.dim);
        want = vec![p.entry(30, 5), p.entry(64, 5)];
        p.entry(195, 5);
        p.expect(&p.rows(), &want);
        // half a card
        let mut p = Pic::new(232, 200, dpi, c);
        p.card(-17, c.card);
        want = vec![(8, 0, 224, 17), p.entry(30, 5)];
        p.expect(&p.rows(), &want);
    });
}

#[test]
fn touching_cards_are_two_entries() {
    everywhere(|dpi, c| {
        let mut p = Pic::new(232, 300, dpi, c);
        let want = [p.entry(20, 5), p.card(50, c.card), p.card(84, c.card), p.entry(130, 5)];
        p.expect(&p.rows(), &want);
    });
}

#[test]
fn narrow_and_wide_panes() {
    everywhere(|dpi, c| {
        for w in [140, 320, 640] {
            let mut p = Pic::new(w, 200, dpi, c);
            let entry = p.entry(10, 5);
            p.fill((8, 40, w - 8, 74), 5, c.card);
            p.entry(49, 5);
            // a usage bar that leaves out little more than the icon is still no card
            p.icon(25, 84);
            p.text(56, 82, 5, c.dim);
            p.fill((56, 99, w - 22, 103), 2, c.dim);
            p.text(56, 110, 8, c.dim);
            let drive = (25, 82, (w - 22).max(105), 120);
            p.expect(&p.rows(), &[entry, (8, 40, w - 8, 74), drive]);
        }
    });
}

#[test]
fn a_scroll_bar_does_not_join_the_entries() {
    everywhere(|dpi, c| {
        let mut p = Pic::new(232, 400, dpi, c);
        let want: Vec<Box4> = (0..11).map(|i| p.entry(10 + 34 * i, 6)).collect();
        p.fill((222, 30, 228, 260), 3, c.dim);
        p.expect(&p.rows(), &want);
    });
}

#[test]
fn headings_alone_are_nothing() {
    everywhere(|dpi, c| {
        let mut p = Pic::new(232, 120, dpi, c);
        p.text(18, 20, 12, c.dim);
        p.text(18, 60, 3, c.text);
        p.expect(&p.rows(), &[]);
    });
}

/// Tabs, toolbar and address bar like the real ones.
fn window_top(p: &mut Pic) -> Vec<Box4> {
    let c = p.c;
    // tab with a mark at its lower edge, plus button
    p.fill((12, 8, 232, 36), 6, c.card);
    p.text(26, 17, 7, c.text);
    p.fill((110, 33, 134, 36), 1, 0xff4b33);
    p.fill((243, 21, 255, 23), 0, c.dim);
    p.fill((248, 16, 250, 28), 0, c.dim);
    let mut want = vec![(12, 8, 232, 36), (243, 16, 255, 28)];
    for x in [22, 62, 102, 142] {
        want.push(p.icon(x, 54));
    }
    // one button of three parts
    p.icon(184, 54);
    p.text(205, 57, 4, c.text);
    p.fill((235, 60, 246, 64), 0, c.dim);
    want.push((184, 54, 246, 70));
    for x in [274, 314] {
        want.push(p.icon(x, 54));
    }
    // address bar with a frame
    p.fill((366, 44, 1000, 80), 7, c.line);
    p.fill((367, 45, 999, 79), 6, c.field);
    want.push(p.icon(383, 54));
    want.push(p.text(415, 57, 2, c.dim));
    p.chevron(440, 56);
    want.push(p.text(461, 57, 6, c.dim));
    p.chevron(512, 56);
    want.push(p.text(533, 57, 1, c.dim)); // a folder with a very short name
    p.chevron(551, 56);
    want.push(p.text(572, 57, 9, c.text));
    want.push((633, 50, 994, 74));
    for x in [1030, 1070] {
        want.push(p.icon(x, 54));
    }
    for x in [1110, 1117, 1124] {
        p.fill((x, 61, x + 2, 63), 0, c.text);
    }
    want.push((1110, 61, 1126, 63));
    p.fill((0, 87, 1200, 88), 0, c.line);
    want
}

#[test]
fn tabs_toolbar_and_address_bar() {
    everywhere(|dpi, c| {
        let mut p = Pic::new(1200, 88, dpi, c);
        let want = window_top(&mut p);
        p.expect(&p.strips(), &want);
    });
}

#[test]
fn several_tabs_with_close_buttons() {
    everywhere(|dpi, c| {
        let mut p = Pic::new(900, 88, dpi, c);
        let mut want = vec![p.text(26, 17, 6, c.dim)];
        p.fill((140, 8, 360, 36), 6, c.card);
        p.text(154, 17, 8, c.text);
        p.fill((338, 17, 348, 27), 0, c.dim);
        want.extend([(140, 8, 334, 36), (338, 17, 348, 27)]);
        p.fill((364, 8, 584, 36), 6, c.card);
        p.text(378, 17, 30, c.text); // reaches nearly to the close button
        p.fill((568, 17, 577, 27), 0, c.dim);
        want.extend([(364, 8, 564, 36), (568, 17, 577, 27)]);
        want.push(p.text(610, 17, 11, c.dim));
        p.fill((700, 10, 701, 34), 0, c.dim); // separator line
        want.push(p.text(716, 17, 5, c.dim));
        want.push(p.icon(22, 54));
        want.push(p.icon(62, 54));
        p.expect(&p.strips(), &want);
    });
}

#[test]
fn a_full_address_bar_has_no_rest_and_a_pressed_button_is_one_target() {
    everywhere(|dpi, c| {
        let mut p = Pic::new(600, 100, dpi, c);
        let mut want = vec![p.icon(20, 8)];
        p.fill((60, 46, 96, 82), 5, c.card);
        p.icon(70, 56);
        want.push((60, 46, 96, 82));
        p.fill((120, 46, 330, 82), 6, c.field);
        want.push(p.icon(137, 56));
        want.push(p.text(170, 59, 8, c.text));
        p.chevron(231, 58);
        want.push(p.text(252, 59, 8, c.text));
        want.push(p.icon(360, 56));
        p.expect(&p.strips(), &want);
    });
}

#[test]
fn an_empty_field_is_one_target_even_if_only_framed() {
    for dpi in DPIS {
        for c in [DARK, LIGHT] {
            let mut p = Pic::new(700, 48, dpi, c);
            let icon = p.icon(20, 16);
            p.fill((60, 6, 660, 42), 0, c.dim);
            p.fill((61, 7, 659, 41), 0, c.back);
            p.expect(&p.strips(), &[icon, (60, 6, 660, 42)]);
        }
    }
}

#[test]
fn nothing_to_see() {
    for f in [rows, strips] {
        assert!(f(&[], 0, 0, 96).is_empty());
        assert!(f(&[], 10, 0, 96).is_empty());
        assert!(f(&[], 0, 10, 96).is_empty());
        assert!(f(&[0; 99], 10, 10, 96).is_empty());
        assert!(f(&[0; 101], 10, 10, 96).is_empty());
        assert!(f(&[0; 16], usize::MAX, usize::MAX, 96).is_empty());
        assert!(f(&[0; 16], 1 << 32, 1 << 32, 96).is_empty());
        assert!(f(&[], 1 << 63, 2, 96).is_empty());
        assert!(f(&vec![0; 20000], 20000, 1, 96).is_empty());
        assert!(f(&vec![0; 20000], 1, 20000, 96).is_empty());
        for color in [0, 0xffffff, 0xff1c2021, u32::MAX] {
            assert!(f(&vec![color; 300 * 200], 300, 200, 96).is_empty());
            assert!(f(&[color], 1, 1, 96).is_empty());
        }
    }
}

#[test]
fn never_more_than_the_maximum() {
    let mut p = Pic::new(232, 34 * 300, 96, DARK);
    let want: Vec<Box4> = (0..300).map(|i| p.entry(10 + 34 * i, 6)).collect();
    p.expect(&p.rows(), &want[..MAX_TARGETS]);
    let mut p = Pic::new(40 * 300, 48, 96, DARK);
    let want: Vec<Box4> = (0..300).map(|i| p.icon(10 + 40 * i, 16)).collect();
    p.expect(&p.strips(), &want[..MAX_TARGETS]);
}

#[test]
fn the_highest_byte_is_ignored() {
    let mut p = Pic::new(1200, 88, 96, DARK);
    window_top(&mut p);
    let (a, b) = (p.strips(), p.rows());
    for (i, q) in p.px.iter_mut().enumerate() {
        *q |= (i as u32 * 7) << 24;
    }
    assert!(a == p.strips() && b == p.rows());
}

#[test]
fn random_pictures_never_panic() {
    let mut r = Rng(0x9e37_79b9_7f4a_7c15);
    let mut found = 0;
    for round in 0..6000 {
        let (w, h) = (1 + r.below(if round % 10 == 0 { 400 } else { 90 }), 1 + r.below(120));
        let dpi = [0, 24, 25, 60, 96, 96, 120, 144, 192, 960, u32::MAX][r.below(11)];
        let colors: Vec<u32> = (0..4).map(|_| r.next() as u32).collect();
        let mut px = vec![colors[0]; w * h];
        // boxes, lines and specks
        for _ in 0..r.below(40) {
            let (x, y, c) = (r.below(w), r.below(h), colors[r.below(4)]);
            let (bw, bh) = match r.below(4) {
                0 => (1 + r.below(w), 1 + r.below(4)),
                1 => (1 + r.below(3), 1 + r.below(h)),
                2 => (1 + r.below(12), 1 + r.below(12)),
                _ => (1 + r.below(w), 1 + r.below(h)),
            };
            for row in px.chunks_mut(w).skip(y).take(bh) {
                for q in row.iter_mut().skip(x).take(bw) {
                    *q = c;
                }
            }
        }
        if round % 5 == 0 {
            for q in &mut px {
                *q = r.next() as u32;
            }
        }
        found += checked(rows(&px, w, h, dpi), w, h).len() + checked(strips(&px, w, h, dpi), w, h).len();
    }
    assert!(found > 5000, "only {found} rects: the pictures test nothing");
}
