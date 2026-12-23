//! Click targets in panels that draw themselves and tell UI Automation nothing (WinRust's file manager): found in a picture of the
//! panel by the gaps between the things drawn on it. No layout constants of the other program are used.
//!
//! The background is the most common colour along the panel's edges. Whatever differs from it clearly is ink (text, icons), whatever
//! differs slightly is at least a fill (highlighted entry, tab, address bar). All lengths below are px at 96 dpi and scale with the dpi.
use crate::geom::Rect;
#[cfg(verus_only)]
use vstd::prelude::*;

/// At most this many targets per panel.
#[cfg_attr(verus_only, verus_verify)]
pub const MAX_TARGETS: usize = 256;

/// Larger pictures are refused.
const MAX_SIDE: usize = 16384;
/// Colour distances (sum over R, G, B) above which a px belongs to a fill, and to text or an icon.
const FILL: u32 = 12;
const INK: u32 = 40;
/// Brightness values (R + G + B) and how far noise spreads them.
const TONES: usize = 766;
const SPREAD: usize = 6;
/// Counters stop here; more px than any accepted picture has.
const COUNT: u32 = 0x1000_0000;

#[cfg_attr(verus_only, verus_verify)]
struct Pic<'a> {
    px: &'a [u32],
    w: usize,
    h: usize,
}

/// Part of the picture; may be empty.
#[cfg_attr(verus_only, verus_verify)]
#[derive(Clone, Copy)]
struct Area {
    l: usize,
    t: usize,
    r: usize,
    b: usize,
}

/// What is drawn in one row of px: number of filled px, first and last + 1 of them, and whether any is ink.
#[cfg_attr(verus_only, verus_verify)]
#[derive(Clone, Copy)]
struct Line {
    n: usize,
    l: usize,
    r: usize,
    ink: bool,
}

/// What is drawn in one column of px: number of filled px, first and last + 1 ink px (0, 0 = none).
#[cfg_attr(verus_only, verus_verify)]
#[derive(Clone, Copy)]
struct Col {
    n: usize,
    t: usize,
    b: usize,
}

/// Columns or rows l..r.
#[cfg_attr(verus_only, verus_verify)]
#[derive(Clone, Copy)]
struct Span {
    l: usize,
    r: usize,
}

/// A possible entry of a list. `text` = where the text right of its icon starts, 0 = no icon.
#[cfg_attr(verus_only, verus_verify)]
#[derive(Clone, Copy)]
struct Entry {
    at: Area,
    text: usize,
    card: bool,
}

#[cfg_attr(verus_only, verus_verify)]
#[derive(Clone, Copy)]
struct Mean {
    n: u64,
    r: u64,
    g: u64,
    b: u64,
}

#[cfg(verus_only)]
verus! {

/// Not empty and inside a picture of w x h.
pub open spec fn good(a: Rect, w: int, h: int) -> bool { 0 <= a.l < a.r <= w && 0 <= a.t < a.b <= h }

/// What both public functions promise.
pub open spec fn targets_ok(s: Seq<Rect>, w: int, h: int) -> bool {
    s.len() <= MAX_TARGETS && forall|i: int| 0 <= i < s.len() ==> good(#[trigger] s[i], w, h)
}

spec fn pic_ok(p: Pic) -> bool { 0 < p.w <= MAX_SIDE && 0 < p.h <= MAX_SIDE && p.px@.len() == p.w * p.h }

spec fn area_ok(p: Pic, a: Area) -> bool { a.l <= a.r <= p.w && a.t <= a.b <= p.h }

spec fn lines_ok(v: Seq<Line>, w: int) -> bool {
    forall|i: int| 0 <= i < v.len() ==> (#[trigger] v[i]).l <= v[i].r <= w && v[i].n <= v[i].r - v[i].l
}

spec fn cols_ok(c: Seq<Col>, h: int) -> bool { forall|i: int| 0 <= i < c.len() ==> (#[trigger] c[i]).n <= h && c[i].t <= c[i].b <= h }

spec fn within(x: Area, a: Area) -> bool { x.l <= x.r <= a.r && x.t <= x.b <= a.b }

spec fn entries_ok(s: Seq<Entry>, a: Area) -> bool { forall|i: int| 0 <= i < s.len() ==> within((#[trigger] s[i]).at, a) }

spec fn mean_ok(m: Mean) -> bool { m.n <= COUNT && m.r <= 255 * m.n && m.g <= 255 * m.n && m.b <= 255 * m.n }

}

/// A length given at 96 dpi in px of the picture, at least 1.
#[cfg_attr(verus_only, verus_spec(r => requires v <= 100, ensures 1 <= r <= 1001))]
fn px96(v: usize, dpi: u32) -> usize {
    let d = dpi.clamp(24, 960) as usize;
    proof! { assert(v * d <= 100 * 960) by (nonlinear_arith) requires v <= 100, d <= 960; }
    ((v * d + 48) / 96).max(1)
}

#[cfg_attr(verus_only, verus_spec(r => ensures r <= 255))]
fn channel(a: u32, b: u32) -> u32 {
    let (x, y) = (a & 0xff, b & 0xff);
    proof! { assert(a & 0xff <= 255 && b & 0xff <= 255) by (bit_vector); }
    x.abs_diff(y)
}

/// Colour distance. The distance from black is the brightness.
#[cfg_attr(verus_only, verus_spec(r => ensures r < TONES))]
fn dist(a: u32, b: u32) -> u32 {
    channel(a >> 16, b >> 16) + channel(a >> 8, b >> 8) + channel(a, b)
}

/// Columns l..r of row y.
#[cfg_attr(verus_only, verus_spec(s => requires pic_ok(*p), y < p.h, l <= r <= p.w, ensures s@.len() == r - l))]
fn row<'a>(p: &Pic<'a>, y: usize, l: usize, r: usize) -> &'a [u32] {
    proof! {
        assert(0 <= y * p.w && y * p.w + p.w <= p.w * p.h) by (nonlinear_arith) requires y < p.h, 0 < p.w;
        assert(p.px.len() == p.px@.len());
    }
    let at = y * p.w;
    &p.px[at + l..at + r]
}

/// The px of row y that are less than `ring` px away from the edge of the area, in two parts.
#[cfg_attr(verus_only, verus_spec(requires pic_ok(*p), area_ok(*p, *a), a.t <= y < a.b))]
fn ring_row<'a>(p: &Pic<'a>, a: &Area, ring: usize, y: usize) -> (&'a [u32], &'a [u32]) {
    let middle = y - a.t >= ring && a.b - y > ring;
    if middle && (a.r - a.l) / 2 > ring {
        (row(p, y, a.l, a.l + ring), row(p, y, a.r - ring, a.r))
    } else {
        (row(p, y, a.l, a.r), row(p, y, a.r, a.r))
    }
}

/// Counts the brightness values.
fn tally(hist: &mut [u32; TONES], s: &[u32]) {
    let mut i = 0;
    #[cfg_attr(verus_only, verus_spec(invariant i <= s@.len(), decreases s@.len() - i))]
    while i < s.len() {
        let k = dist(s[i], 0) as usize;
        if hist[k] < COUNT {
            hist[k] += 1;
        }
        i += 1;
    }
}

/// The brightness with the most px around it.
#[cfg_attr(verus_only, verus_spec(r => ensures r < TONES))]
fn peak(hist: &[u32; TONES]) -> usize {
    let (mut best, mut at) = (0u64, 0);
    let mut c = 0;
    #[cfg_attr(verus_only, verus_spec(invariant at < TONES, c <= TONES, decreases TONES - c))]
    while c < TONES {
        let end = (c + SPREAD + 1).min(TONES);
        let mut k = c - c.min(SPREAD);
        let mut sum = 0u64;
        #[cfg_attr(verus_only, verus_spec(invariant
            k <= end <= TONES, end <= c + SPREAD + 1, c <= k + SPREAD, sum + (end - k) * 0x1_0000_0000 <= 13 * 0x1_0000_0000,
            decreases end - k))]
        while k < end {
            sum += hist[k] as u64;
            k += 1;
        }
        // the middle counts more, so that a pure colour is found itself and not a neighbour
        let score = 4 * sum + hist[c] as u64;
        if score > best {
            best = score;
            at = c;
        }
        c += 1;
    }
    at
}

/// Adds the colours whose brightness is near `at`.
#[cfg_attr(verus_only, verus_spec(r => requires mean_ok(m), at < TONES, ensures mean_ok(r)))]
fn collect(m: Mean, s: &[u32], at: usize) -> Mean {
    let mut m = m;
    let mut i = 0;
    #[cfg_attr(verus_only, verus_spec(invariant i <= s@.len(), mean_ok(m), at < TONES, decreases s@.len() - i))]
    while i < s.len() {
        let c = s[i];
        let k = dist(c, 0) as usize;
        if k + SPREAD >= at && k <= at + SPREAD && m.n < COUNT as u64 {
            m = Mean { n: m.n + 1, r: m.r + channel(c >> 16, 0) as u64, g: m.g + channel(c >> 8, 0) as u64, b: m.b + channel(c, 0) as u64 };
        }
        i += 1;
    }
    m
}

/// The most common colour less than `ring` px away from the edge of the area: the mean of the px around the most common brightness.
#[cfg_attr(verus_only, verus_spec(requires pic_ok(*p), area_ok(*p, *a)))]
fn common(p: &Pic, a: &Area, ring: usize) -> u32 {
    let mut hist = [0u32; TONES];
    let mut y = a.t;
    #[cfg_attr(verus_only, verus_spec(invariant pic_ok(*p), area_ok(*p, *a), a.t <= y <= a.b, decreases a.b - y))]
    while y < a.b {
        let (s, s2) = ring_row(p, a, ring, y);
        tally(&mut hist, s);
        tally(&mut hist, s2);
        y += 1;
    }
    let at = peak(&hist);
    let mut m = Mean { n: 0, r: 0, g: 0, b: 0 };
    y = a.t;
    #[cfg_attr(verus_only, verus_spec(invariant pic_ok(*p), area_ok(*p, *a), a.t <= y <= a.b, mean_ok(m), at < TONES, decreases a.b - y))]
    while y < a.b {
        let (s, s2) = ring_row(p, a, ring, y);
        m = collect(collect(m, s, at), s2, at);
        y += 1;
    }
    if m.n == 0 {
        return 0;
    }
    let half = m.n / 2;
    let (r, g, b) = ((m.r + half) / m.n, (m.g + half) / m.n, (m.b + half) / m.n);
    ((r.min(255) as u32) << 16) | ((g.min(255) as u32) << 8) | b.min(255) as u32
}

#[cfg_attr(verus_only, verus_spec(k => ensures k.l <= k.r <= s@.len(), k.n <= k.r - k.l))]
fn scan(s: &[u32], bg: u32) -> Line {
    let mut k = Line { n: 0, l: 0, r: 0, ink: false };
    let mut i = 0;
    #[cfg_attr(verus_only, verus_spec(invariant i <= s@.len(), k.l <= k.r <= i, k.n <= k.r - k.l, decreases s@.len() - i))]
    while i < s.len() {
        // most px are exactly the background
        if s[i] & 0xff_ffff != bg {
            let d = dist(s[i], bg);
            if d > FILL {
                k = Line { n: k.n + 1, l: if k.n == 0 { i } else { k.l }, r: i + 1, ink: k.ink || d > INK };
            }
        }
        i += 1;
    }
    k
}

/// One `Line` per row of the area, columns counted from its left edge.
#[cfg_attr(verus_only, verus_spec(v => requires pic_ok(*p), area_ok(*p, *a), ensures v@.len() == a.b - a.t, lines_ok(v@, a.r - a.l)))]
fn lines(p: &Pic, bg: u32, a: &Area) -> Vec<Line> {
    let mut v = Vec::with_capacity(a.b - a.t);
    let mut y = a.t;
    #[cfg_attr(verus_only, verus_spec(invariant
        pic_ok(*p), area_ok(*p, *a), a.t <= y <= a.b, v@.len() == y - a.t, lines_ok(v@, a.r - a.l), decreases a.b - y))]
    while y < a.b {
        v.push(scan(row(p, y, a.l, a.r), bg));
        y += 1;
    }
    v
}

/// Adds row number y to the columns.
#[cfg_attr(verus_only, verus_spec(requires cols_ok(old(c)@, y as int), y < MAX_SIDE,
    ensures final(c)@.len() == old(c)@.len(), cols_ok(final(c)@, y + 1)))]
fn add_row(c: &mut [Col], s: &[u32], bg: u32, y: usize) {
    let mut i = 0;
    #[cfg_attr(verus_only, verus_spec(invariant
        y < MAX_SIDE, c@.len() == old(c)@.len(), i <= s@.len(), cols_ok(c@, y + 1),
        forall|j: int| i <= j < c@.len() ==> (#[trigger] c@[j]).n <= y && c@[j].b <= y,
        decreases s@.len() - i))]
    while i < s.len() && i < c.len() {
        if s[i] & 0xff_ffff != bg {
            let d = dist(s[i], bg);
            if d > FILL {
                let k = c[i];
                c[i] = if d > INK {
                    Col { n: k.n + 1, t: if k.b == 0 { y } else { k.t }, b: y + 1 }
                } else {
                    Col { n: k.n + 1, t: k.t, b: k.b }
                };
            }
        }
        i += 1;
    }
}

/// One `Col` per column of the area, rows counted from its top edge.
#[cfg_attr(verus_only, verus_spec(c => requires pic_ok(*p), area_ok(*p, *a), ensures c@.len() == a.r - a.l, cols_ok(c@, a.b - a.t)))]
fn cols(p: &Pic, bg: u32, a: &Area) -> Vec<Col> {
    let n = a.r - a.l;
    let mut c = Vec::with_capacity(n);
    #[cfg_attr(verus_only, verus_spec(invariant c@.len() <= n, cols_ok(c@, 0), decreases n - c@.len()))]
    while c.len() < n {
        c.push(Col { n: 0, t: 0, b: 0 });
    }
    let mut y = a.t;
    #[cfg_attr(verus_only, verus_spec(invariant
        pic_ok(*p), area_ok(*p, *a), a.t <= y <= a.b, c@.len() == a.r - a.l, cols_ok(c@, y - a.t), decreases a.b - y))]
    while y < a.b {
        add_row(&mut c, row(p, y, a.l, a.r), bg, y - a.t);
        y += 1;
    }
    c
}

/// Column x has an unbroken run of at least `need` filled px: a border or a scroll bar.
#[cfg_attr(verus_only, verus_spec(requires pic_ok(*p), x < p.w))]
fn upright(p: &Pic, bg: u32, x: usize, need: usize) -> bool {
    let (mut run, mut y) = (0, 0);
    #[cfg_attr(verus_only, verus_spec(invariant pic_ok(*p), x < p.w, run <= y <= p.h, decreases p.h - y))]
    while y < p.h {
        run = if dist(row(p, y, x, x + 1)[0], bg) > FILL { run + 1 } else { 0 };
        if run >= need {
            return true;
        }
        y += 1;
    }
    false
}

/// The area without upright lines that begin within `zone` px of its left or right edge. A card reaches further in than that.
#[cfg_attr(verus_only, verus_spec(r => requires pic_ok(*p), area_ok(*p, *a), ensures area_ok(*p, r), r.t == a.t, r.b == a.b))]
fn without_borders(p: &Pic, bg: u32, a: &Area, zone: usize, need: usize) -> Area {
    let zone = zone.min((a.r - a.l) / 4);
    let (mut l, mut r) = (a.l, a.r);
    if zone == 0 {
        return *a;
    }
    let (left, right) = (!upright(p, bg, a.l + zone, need), !upright(p, bg, a.r - 1 - zone, need));
    let mut i = 0;
    #[cfg_attr(verus_only, verus_spec(invariant
        pic_ok(*p), area_ok(*p, *a), i <= zone <= (a.r - a.l) / 4, a.l <= l <= a.l + i, a.r - i <= r <= a.r, decreases zone - i))]
    while i < zone {
        if left && upright(p, bg, a.l + i, need) {
            l = a.l + i + 1;
        }
        if right && upright(p, bg, a.r - 1 - i, need) {
            r = a.r - 1 - i;
        }
        i += 1;
    }
    Area { l, t: a.t, r, b: a.b }
}

const EMPTY: u8 = 0;
const SOME: u8 = 1;
/// Filled over nearly the whole width.
const FULL: u8 = 2;

/// End of the run of equal rows that starts at y.
#[cfg_attr(verus_only, verus_spec(e => requires y < k@.len(), ensures y < e <= k@.len()))]
fn run_end(k: &[u8], y: usize) -> usize {
    let mut e = y + 1;
    #[cfg_attr(verus_only, verus_spec(invariant y < e <= k@.len(), decreases k@.len() - e))]
    while e < k.len() && k[e] == k[y] {
        e += 1;
    }
    e
}

/// Sorts the rows of a panel w px wide into EMPTY, SOME and FULL. Thin lines across the panel count as empty.
#[cfg_attr(verus_only, verus_spec(k => requires lines_ok(v@, w as int), w <= MAX_SIDE, ensures k@.len() == v@.len()))]
fn kinds(v: &[Line], w: usize, dpi: u32) -> Vec<u8> {
    // a card leaves a small margin on both sides; the usage bar of a drive leaves out at least the icon column
    let (margin, few, thin) = (px96(40, dpi).min(w / 4), px96(8, dpi), px96(3, dpi));
    let mut k = Vec::with_capacity(v.len());
    let mut i = 0;
    #[cfg_attr(verus_only, verus_spec(invariant
        i <= v@.len(), k@.len() == i, lines_ok(v@, w as int), w <= MAX_SIDE, margin <= 1001, decreases v@.len() - i))]
    while i < v.len() {
        let x = v[i];
        let wide = x.r - x.l;
        k.push(if wide > 0 && wide + margin >= w && x.n * 4 >= wide * 3 {
            FULL
        } else if x.ink || x.n >= few {
            SOME
        } else {
            EMPTY
        });
        i += 1;
    }
    i = 0;
    #[cfg_attr(verus_only, verus_spec(invariant i <= k@.len(), k@.len() == v@.len(), decreases k@.len() - i))]
    while i < k.len() {
        let e = run_end(&k, i);
        let line = k[i] == FULL && e - i <= thin;
        #[cfg_attr(verus_only, verus_spec(invariant i <= e <= k@.len(), k@.len() == v@.len(), decreases e - i))]
        while i < e {
            if line {
                k[i] = EMPTY;
            }
            i += 1;
        }
    }
    k
}

/// End of the group of rows that starts at y: goes on over gaps of at most `join` rows, but not into a card if `cards`.
#[cfg_attr(verus_only, verus_spec(e => requires y < k@.len(), join <= MAX_SIDE, ensures y < e <= k@.len()))]
fn group_end(k: &[u8], y: usize, join: usize, cards: bool) -> usize {
    proof! { assert(k.len() == k@.len()); }
    let (mut e, mut i) = (y + 1, y + 1);
    #[cfg_attr(verus_only, verus_spec(invariant y < e <= i <= k@.len(), decreases k@.len() - i))]
    while i < k.len() && i - e <= join && !(cards && k[i] == FULL) {
        if k[i] != EMPTY {
            e = i + 1;
        }
        i += 1;
    }
    e
}

/// The next columns from x on (up to `end`) that have ink, with gaps of less than `join`. Empty if there is no more ink.
#[cfg_attr(verus_only, verus_spec(s => requires x <= end <= c@.len(), ensures x <= s.l <= s.r <= end))]
fn next_ink(c: &[Col], x: usize, end: usize, join: usize) -> Span {
    let mut l = x;
    #[cfg_attr(verus_only, verus_spec(invariant x <= l <= end <= c@.len(), decreases end - l))]
    while l < end && c[l].b == 0 {
        l += 1;
    }
    let (mut r, mut i) = (l, l);
    #[cfg_attr(verus_only, verus_spec(invariant x <= l <= r <= i <= end <= c@.len(), decreases end - i))]
    while i < end && i - r < join {
        if c[i].b > 0 {
            r = i + 1;
        }
        i += 1;
    }
    Span { l, r }
}

/// First and last + 1 row with ink in the columns `s`.
#[cfg_attr(verus_only, verus_spec(q => requires cols_ok(c@, h as int), s.l <= s.r <= c@.len(), ensures q.l <= h, q.r <= h))]
fn height(c: &[Col], s: Span, h: usize) -> Span {
    let (mut t, mut b) = (h, 0);
    let mut i = s.l;
    #[cfg_attr(verus_only, verus_spec(invariant cols_ok(c@, h as int), i <= s.r <= c@.len(), t <= h, b <= h, decreases s.r - i))]
    while i < s.r {
        if c[i].b > 0 {
            t = t.min(c[i].t);
            b = b.max(c[i].b);
        }
        i += 1;
    }
    Span { l: t, r: b }
}

/// Adds a target. Only non-empty ones inside the picture get through, whatever the caller found.
#[cfg_attr(verus_only, verus_spec(requires pic_ok(*p), targets_ok(old(out)@, p.w as int, p.h as int),
    ensures targets_ok(final(out)@, p.w as int, p.h as int)))]
fn push(out: &mut Vec<Rect>, p: &Pic, a: Area) {
    if a.l < a.r && a.r <= p.w && a.t < a.b && a.b <= p.h && out.len() < MAX_TARGETS {
        out.push(Rect { l: a.l as i32, t: a.t as i32, r: a.r as i32, b: a.b as i32 });
    }
}

/// The picture, if its size makes sense.
#[cfg_attr(verus_only, verus_spec(r => ensures r matches Some(p) ==> pic_ok(p) && p.w == w && p.h == h))]
fn picture(px: &[u32], w: usize, h: usize) -> Option<Pic<'_>> {
    if w == 0 || h == 0 || w > MAX_SIDE || h > MAX_SIDE {
        return None;
    }
    proof! { assert(w * h <= MAX_SIDE * MAX_SIDE) by (nonlinear_arith) requires w <= MAX_SIDE, h <= MAX_SIDE; }
    if px.len() != w * h {
        return None;
    }
    Some(Pic { px, w, h })
}

/// The cards in the full rows y..e. Cards that touch each other are told apart by their round corners.
#[cfg_attr(verus_only, verus_spec(requires
    a.l <= a.r <= MAX_SIDE, a.t <= a.b, v@.len() == a.b - a.t, lines_ok(v@, a.r - a.l), y < e <= v@.len(), entries_ok(old(out)@, *a),
    ensures entries_ok(final(out)@, *a)))]
fn cards(a: &Area, v: &[Line], y: usize, e: usize, dpi: u32, out: &mut Vec<Entry>) {
    let (least, corner) = (px96(8, dpi), px96(3, dpi));
    let mut widest = 0;
    let mut i = y;
    #[cfg_attr(verus_only, verus_spec(invariant
        i <= e <= v@.len(), lines_ok(v@, a.r - a.l), widest <= a.r - a.l, decreases e - i))]
    while i < e {
        widest = widest.max(v[i].r - v[i].l);
        i += 1;
    }
    let (mut from, mut l, mut r) = (y, v[y].l, v[y].r);
    i = y;
    #[cfg_attr(verus_only, verus_spec(invariant
        a.l <= a.r <= MAX_SIDE, a.t <= a.b, v@.len() == a.b - a.t, lines_ok(v@, a.r - a.l), y <= from <= i <= e <= v@.len(), from < e,
        l <= r <= a.r - a.l, least <= 1001, corner <= 1001, entries_ok(out@, *a),
        decreases e - i))]
    while i < e {
        let k = v[i];
        if i > from && i - from >= least && e - i >= least && k.r - k.l + corner <= widest && v[i - 1].r - v[i - 1].l + corner <= widest {
            out.push(Entry { at: Area { l: a.l + l, t: a.t + from, r: a.l + r, b: a.t + i }, text: 0, card: true });
            from = i;
            l = k.l;
            r = k.r;
        }
        l = l.min(k.l);
        r = r.max(k.r);
        i += 1;
    }
    if e - from >= least {
        out.push(Entry { at: Area { l: a.l + l, t: a.t + from, r: a.l + r, b: a.t + e }, text: 0, card: true });
    }
}

/// What stands in rows t..b of the area: an icon, a clear gap and text make an entry.
#[cfg_attr(verus_only, verus_spec(r => requires pic_ok(*p), area_ok(*p, *a), t <= b <= a.b - a.t, ensures within(r.at, *a)))]
fn entry(p: &Pic, bg: u32, a: &Area, t: usize, b: usize, dpi: u32) -> Entry {
    let at = Area { l: a.l, t: a.t + t, r: a.r, b: a.t + b };
    let c = cols(p, bg, &at);
    let icon = next_ink(&c, 0, c.len(), px96(9, dpi));
    let rest = next_ink(&c, icon.r, c.len(), MAX_SIDE);
    let has_icon = icon.r - icon.l <= px96(32, dpi) && rest.l < rest.r;
    Entry {
        at: Area { l: a.l + icon.l, t: at.t, r: a.l + if rest.l < rest.r { rest.r } else { icon.r }, b: at.b },
        text: if has_icon { a.l + rest.l } else { 0 },
        card: false,
    }
}

/// A vertical list (navigation pane): one rect per entry, headings left out. `px` = w*h pixels 0x??RRGGBB, top row first.
/// Rects are relative to the picture, in reading order.
#[cfg_attr(verus_only, verus_spec(r => ensures targets_ok(r@, w as int, h as int)))]
pub fn rows(px: &[u32], w: usize, h: usize, dpi: u32) -> Vec<Rect> {
    let mut out = Vec::new();
    let Some(p) = picture(px, w, h) else {
        return out;
    };
    let all = Area { l: 0, t: 0, r: w, b: h };
    let bg = common(&p, &all, px96(4, dpi));
    let a = without_borders(&p, bg, &all, px96(3, dpi), h - h / 8);
    // a scroll bar is thin and longer than any entry is high
    let a = without_borders(&p, bg, &a, px96(20, dpi), px96(60, dpi));
    let v = lines(&p, bg, &a);
    let k = kinds(&v, a.r - a.l, dpi);
    let (join, least) = (px96(17, dpi) / 2, px96(8, dpi));
    let mut found: Vec<Entry> = Vec::new();
    // where the text of the entries starts
    let mut text = w;
    let mut y = 0;
    #[cfg_attr(verus_only, verus_spec(invariant
        pic_ok(p), area_ok(p, a), k@.len() == v@.len(), v@.len() == a.b - a.t, lines_ok(v@, a.r - a.l), y <= k@.len(),
        join <= MAX_SIDE, entries_ok(found@, a), decreases k@.len() - y))]
    while y < k.len() {
        let mut e = y + 1;
        if k[y] == FULL {
            e = run_end(&k, y);
            cards(&a, &v, y, e, dpi, &mut found);
        } else if k[y] == SOME {
            e = group_end(&k, y, join, true);
            if e - y >= least {
                let x = entry(&p, bg, &a, y, e, dpi);
                if x.text > 0 {
                    text = text.min(x.text);
                }
                found.push(x);
            }
        }
        y = e;
    }
    let near = px96(3, dpi);
    let mut i = 0;
    #[cfg_attr(verus_only, verus_spec(invariant
        pic_ok(p), p.w == w, p.h == h, area_ok(p, a), entries_ok(found@, a), i <= found@.len(), near <= 1001,
        targets_ok(out@, w as int, h as int), decreases found@.len() - i))]
    while i < found.len() {
        let x = found[i];
        // the icon of an entry cut off by the panel's edge may be out of sight; then its text still lines up with the others
        let cut = x.at.t <= near || x.at.b + near >= h;
        if x.card || x.text > 0 || (cut && x.at.l + near >= text) {
            push(&mut out, &p, x.at);
        }
        i += 1;
    }
    out
}

/// The column is filled over most of the band's height, or framed at its top and bottom.
#[cfg_attr(verus_only, verus_spec(requires c.n <= h, c.t <= c.b <= h, h <= MAX_SIDE))]
fn solid(c: &Col, h: usize) -> bool {
    c.n * 2 >= h || c.b - c.t >= h - h / 10
}

/// The next filled or framed box from column x on, empty if there is none.
#[cfg_attr(verus_only, verus_spec(s => requires cols_ok(c@, h as int), h <= MAX_SIDE, x <= c@.len(), ensures x <= s.l <= s.r <= c@.len()))]
fn next_box(c: &[Col], x: usize, h: usize, dpi: u32) -> Span {
    let n = c.len();
    let least = px96(28, dpi);
    let mut i = if h >= px96(18, dpi) { x } else { n };
    #[cfg_attr(verus_only, verus_spec(invariant
        cols_ok(c@, h as int), h <= MAX_SIDE, n == c@.len(), x <= i <= n, 1 <= least, decreases n - i))]
    while i < n {
        let mut e = i;
        #[cfg_attr(verus_only, verus_spec(invariant
            cols_ok(c@, h as int), h <= MAX_SIDE, n == c@.len(), x <= i <= e <= n, decreases n - e))]
        while e < n && solid(&c[e], h) {
            e += 1;
        }
        if e - i >= least {
            // round corners
            let (mut l, mut r) = (i, e);
            #[cfg_attr(verus_only, verus_spec(invariant x <= l <= i <= n, n == c@.len(), decreases l))]
            while l > x && i - l < h / 4 && c[l - 1].n > 0 {
                l -= 1;
            }
            #[cfg_attr(verus_only, verus_spec(invariant e <= r <= n, n == c@.len(), decreases n - r))]
            while r < n && r - e < h / 4 && c[r].n > 0 {
                r += 1;
            }
            return Span { l, r };
        }
        i = if e < n { e + 1 } else { n };
    }
    Span { l: n, r: n }
}

/// Buttons, text-only tabs: one target per group of ink in columns x..end of the band.
#[cfg_attr(verus_only, verus_spec(requires
    pic_ok(*p), area_ok(*p, *a), c@.len() == a.r - a.l, cols_ok(c@, a.b - a.t), x <= end <= c@.len(),
    targets_ok(old(out)@, p.w as int, p.h as int),
    ensures targets_ok(final(out)@, p.w as int, p.h as int)))]
fn buttons(p: &Pic, a: &Area, c: &[Col], x: usize, end: usize, dpi: u32, out: &mut Vec<Rect>) {
    let (join, least) = (px96(10, dpi), px96(3, dpi));
    let mut s = next_ink(c, x, end, join);
    #[cfg_attr(verus_only, verus_spec(invariant
        pic_ok(*p), area_ok(*p, *a), c@.len() == a.r - a.l, cols_ok(c@, a.b - a.t), s.l <= s.r <= end <= c@.len(),
        targets_ok(out@, p.w as int, p.h as int),
        decreases end - s.l))]
    while s.l < s.r {
        // anything narrower is a separator line
        if s.r - s.l >= least {
            push(out, p, part(a, c, s));
        }
        s = next_ink(c, s.r, end, join);
    }
}

/// The ink in columns `s` of an area.
#[cfg_attr(verus_only, verus_spec(r => requires
    a.l <= a.r, a.t <= a.b, c@.len() == a.r - a.l, cols_ok(c@, a.b - a.t), s.l <= s.r <= c@.len()))]
fn part(a: &Area, c: &[Col], s: Span) -> Area {
    let q = height(c, s, a.b - a.t);
    Area { l: a.l + s.l, t: a.t + q.l, r: a.l + s.r, b: a.t + q.r }
}

/// A tab: one target, and one for the close button at its right end. `c` = columns of the `inner` part of the box `a`.
#[cfg_attr(verus_only, verus_spec(requires
    pic_ok(*p), area_ok(*p, *a), area_ok(*p, *inner), c@.len() == inner.r - inner.l, cols_ok(c@, inner.b - inner.t),
    targets_ok(old(out)@, p.w as int, p.h as int),
    ensures targets_ok(final(out)@, p.w as int, p.h as int)))]
fn tab(p: &Pic, a: &Area, inner: &Area, c: &[Col], dpi: u32, out: &mut Vec<Rect>) {
    // wider than the space between two words
    let join = px96(7, dpi);
    let mut last = next_ink(c, 0, c.len(), join);
    let mut s = next_ink(c, last.r, c.len(), join);
    let several = s.l < s.r;
    #[cfg_attr(verus_only, verus_spec(invariant last.l <= last.r <= c@.len(), s.l <= s.r <= c@.len(), decreases c@.len() - s.l))]
    while s.l < s.r {
        last = s;
        s = next_ink(c, s.r, c.len(), join);
    }
    if several && last.r - last.l <= px96(16, dpi) && c.len() - last.r <= px96(20, dpi) {
        let x = inner.l + last.l;
        push(out, p, Area { l: a.l, t: a.t, r: x - x.min(px96(4, dpi)), b: a.b });
        push(out, p, part(inner, c, last));
    } else {
        push(out, p, *a);
    }
}

/// The empty rest of an address bar, columns l..r: a click there edits the path.
#[cfg_attr(verus_only, verus_spec(requires pic_ok(*p), area_ok(*p, *inner), l <= r <= inner.r - inner.l,
    targets_ok(old(out)@, p.w as int, p.h as int),
    ensures targets_ok(final(out)@, p.w as int, p.h as int)))]
fn rest(p: &Pic, inner: &Area, l: usize, r: usize, dpi: u32, out: &mut Vec<Rect>) {
    if r - l >= px96(36, dpi) {
        push(out, p, Area { l: inner.l + l + px96(6, dpi), t: inner.t, r: inner.l + r, b: inner.b });
    }
}

/// An address bar: one target per part of the path, none for the separators, one for the empty rest.
#[cfg_attr(verus_only, verus_spec(requires
    pic_ok(*p), area_ok(*p, *a), area_ok(*p, *inner), c@.len() == inner.r - inner.l, cols_ok(c@, inner.b - inner.t),
    targets_ok(old(out)@, p.w as int, p.h as int),
    ensures targets_ok(final(out)@, p.w as int, p.h as int)))]
fn path(p: &Pic, a: &Area, inner: &Area, c: &[Col], dpi: u32, out: &mut Vec<Rect>) {
    let (join, narrow, close) = (px96(10, dpi), px96(9, dpi), px96(28, dpi));
    let mut s = next_ink(c, 0, c.len(), join);
    if s.l >= s.r {
        push(out, p, *a);
        return;
    }
    let mut end = s.l;
    let (mut first, mut separator) = (true, false);
    #[cfg_attr(verus_only, verus_spec(invariant
        pic_ok(*p), area_ok(*p, *inner), c@.len() == inner.r - inner.l, cols_ok(c@, inner.b - inner.t), end <= s.l <= s.r <= c@.len(),
        targets_ok(out@, p.w as int, p.h as int), decreases c@.len() - s.l))]
    while s.l < s.r {
        rest(p, inner, end, s.l, dpi, out);
        // after a separator comes a name, however short it is
        separator = !first && !separator && s.r - s.l <= narrow && s.l - end <= close;
        if !separator {
            push(out, p, part(inner, c, s));
        }
        first = false;
        end = s.r;
        s = next_ink(c, s.r, c.len(), join);
    }
    rest(p, inner, end, c.len(), dpi, out);
}

/// A filled box. `tabs`: it stands in the row of tabs.
#[cfg_attr(verus_only, verus_spec(requires pic_ok(*p), area_ok(*p, *a), targets_ok(old(out)@, p.w as int, p.h as int),
    ensures targets_ok(final(out)@, p.w as int, p.h as int)))]
fn boxed(p: &Pic, a: &Area, tabs: bool, dpi: u32, out: &mut Vec<Rect>) {
    let (w, h) = (a.r - a.l, a.b - a.t);
    // leave out the frame, the round corners and the line that marks the current tab
    let (dx, dy) = (px96(6, dpi), px96(4, dpi).max(h / 6));
    if w <= px96(64, dpi) || w / 2 <= dx || h / 2 <= dy {
        push(out, p, *a);
        return;
    }
    let inner = Area { l: a.l + dx, t: a.t + dy, r: a.r - dx, b: a.b - dy };
    let c = cols(p, common(p, &inner, MAX_SIDE), &inner);
    if tabs {
        tab(p, a, &inner, &c, dpi, out);
    } else {
        path(p, a, &inner, &c, dpi, out);
    }
}

/// Horizontal strips (tabs, toolbar, address bar): one rect per button, tab or path part.
#[cfg_attr(verus_only, verus_spec(r => ensures targets_ok(r@, w as int, h as int)))]
pub fn strips(px: &[u32], w: usize, h: usize, dpi: u32) -> Vec<Rect> {
    let mut out = Vec::new();
    let Some(p) = picture(px, w, h) else {
        return out;
    };
    let all = Area { l: 0, t: 0, r: w, b: h };
    let bg = common(&p, &all, px96(4, dpi));
    let a = without_borders(&p, bg, &all, px96(3, dpi), h - h / 8);
    let k = kinds(&lines(&p, bg, &a), a.r - a.l, dpi);
    let (gap, least) = (px96(3, dpi), px96(5, dpi));
    let mut bands: Vec<Span> = Vec::new();
    let mut y = 0;
    #[cfg_attr(verus_only, verus_spec(invariant
        y <= k@.len(), gap <= MAX_SIDE, forall|i: int| 0 <= i < bands@.len() ==> (#[trigger] bands@[i]).l <= bands@[i].r <= k@.len(),
        decreases k@.len() - y))]
    while y < k.len() {
        let mut e = y + 1;
        if k[y] != EMPTY {
            e = group_end(&k, y, gap, false);
            if e - y >= least {
                bands.push(Span { l: y, r: e });
            }
        }
        y = e;
    }
    let mut i = 0;
    #[cfg_attr(verus_only, verus_spec(invariant
        pic_ok(p), p.w == w, p.h == h, area_ok(p, a), k@.len() == a.b - a.t, i <= bands@.len(),
        forall|i: int| 0 <= i < bands@.len() ==> (#[trigger] bands@[i]).l <= bands@[i].r <= k@.len(),
        targets_ok(out@, w as int, h as int), decreases bands@.len() - i))]
    while i < bands.len() {
        let band = Area { l: a.l, t: a.t + bands[i].l, r: a.r, b: a.t + bands[i].r };
        strip(&p, bg, &band, i, bands.len(), dpi, &mut out);
        i += 1;
    }
    out
}

/// One band, number `i` of `n`.
#[cfg_attr(verus_only, verus_spec(requires pic_ok(*p), area_ok(*p, *a), targets_ok(old(out)@, p.w as int, p.h as int),
    ensures targets_ok(final(out)@, p.w as int, p.h as int)))]
fn strip(p: &Pic, bg: u32, a: &Area, i: usize, n: usize, dpi: u32, out: &mut Vec<Rect>) {
    let c = cols(p, bg, a);
    // tabs are in the first of several bands; in a single band only their width tells them from an address bar
    let tab_width = if n > 1 && i == 0 {
        px96(100, dpi) * 4
    } else if n == 1 {
        px96(65, dpi) * 4
    } else {
        0
    };
    let mut x = 0;
    #[cfg_attr(verus_only, verus_spec(invariant
        pic_ok(*p), area_ok(*p, *a), c@.len() == a.r - a.l, cols_ok(c@, a.b - a.t), x <= c@.len(), targets_ok(out@, p.w as int, p.h as int),
        decreases c@.len() - x))]
    while x < c.len() {
        let s = next_box(&c, x, a.b - a.t, dpi);
        buttons(p, a, &c, x, s.l, dpi, out);
        if s.l < s.r {
            boxed(p, &Area { l: a.l + s.l, t: a.t, r: a.l + s.r, b: a.b }, s.r - s.l <= tab_width, dpi, out);
            x = s.r;
        } else {
            x = c.len();
        }
    }
}
