//! Antialiased rounded boxes and glyph masks on a premultiplied ARGB canvas, integer arithmetic only.
//!
//! Geometry is 24.8 fixed point (256 = one device px), shape coverage is 0..=256, glyph coverage 0..=255.
//! A corner pixel is covered by its distance to the arc, which looks like area sampling from 1 px radius up.
use crate::geom::Rect;
use crate::style::Argb;
#[cfg(verus_only)]
use vstd::prelude::*;

/// All lengths in 1/256 device px (already DPI-scaled); colours already carry the label opacity.
#[cfg_attr(verus_only, verus_verify)]
#[derive(Clone, Copy)]
pub struct BoxPaint {
    pub background: Argb,
    pub gradient: Option<(Argb, i32)>,
    pub border_width: i32,
    pub border_color: Argb,
    pub radius: i32,
    /// x, y, blur, spread, colour
    pub shadow: Option<(i32, i32, i32, i32, Argb)>,
}

#[cfg(verus_only)]
verus! {

pub open spec fn ca(p: u32) -> u32 { p >> 24 }
pub open spec fn cr(p: u32) -> u32 { (p >> 16) & 0xff }
pub open spec fn cg(p: u32) -> u32 { (p >> 8) & 0xff }
pub open spec fn cb(p: u32) -> u32 { p & 0xff }

/// Premultiplied: no colour channel exceeds alpha.
pub open spec fn pm(p: u32) -> bool { cr(p) <= ca(p) && cg(p) <= ca(p) && cb(p) <= ca(p) }

pub open spec fn pm_all(s: Seq<u32>) -> bool { forall|i: int| 0 <= i < s.len() ==> pm(#[trigger] s[i]) }

/// c * m / 255, rounded.
pub open spec fn m255(c: int, m: int) -> int { (c * m + 127) / 255 }

/// (a * (256 - t) + b * t) / 256, rounded.
pub open spec fn mix(a: int, b: int, t: int) -> int { (a * (256 - t) + b * t + 128) / 256 }

proof fn lemma_m255(c: int, d: int, m: int)
    requires 0 <= c <= d <= 255, 0 <= m <= 255,
    ensures 0 <= m255(c, m) <= m255(d, m) <= m, m255(d, m) <= d, 0 <= c * m <= d * m <= 65025,
{
    assert(0 <= c * m <= d * m && d * m <= 255 * m && d * m <= d * 255) by (nonlinear_arith)
        requires 0 <= c <= d <= 255, 0 <= m <= 255;
}

proof fn lemma_mix(a: int, b: int, c: int, d: int, t: int)
    requires 0 <= a <= c <= 255, 0 <= b <= d <= 255, 0 <= t <= 256,
    ensures 0 <= mix(a, b, t) <= mix(c, d, t) <= 255, 0 <= a * (256 - t) + b * t <= 65280,
{
    assert(0 <= a * (256 - t) <= c * (256 - t) && c * (256 - t) <= 255 * (256 - t)) by (nonlinear_arith)
        requires 0 <= a <= c <= 255, 0 <= t <= 256;
    assert(0 <= b * t <= d * t && d * t <= 255 * t) by (nonlinear_arith) requires 0 <= b <= d <= 255, 0 <= t <= 256;
}

/// Four numbers below 2^16 side by side: the channels b, r, g, a of a px with room to multiply.
spec fn lanes(b: int, r: int, g: int, a: int) -> int { b + r * 0x1_0000 + g * 0x1_0000_0000 + a * 0x1_0000_0000_0000 }

spec fn wide(p: u32) -> int { lanes(cb(p) as int, cr(p) as int, cg(p) as int, ca(p) as int) }

proof fn lemma_lanes(b: u64, r: u64, g: u64, a: u64)
    requires b < 0x1_0000, r < 0x1_0000, g < 0x1_0000, a < 0x1_0000,
    ensures lanes(b as int, r as int, g as int, a as int) == b | (r << 16) | (g << 32) | (a << 48),
{
    assert(b | (r << 16) | (g << 32) | (a << 48) == add(add(add(b, mul(r, 0x1_0000)), mul(g, 0x1_0000_0000)), mul(a, 0x1_0000_0000_0000))) by (bit_vector)
        requires b < 0x1_0000, r < 0x1_0000, g < 0x1_0000, a < 0x1_0000;
}

proof fn lemma_lanes_mul(b: int, r: int, g: int, a: int, k: int)
    ensures lanes(b, r, g, a) * k == lanes(b * k, r * k, g * k, a * k),
{
    assert((b + r * 0x1_0000 + g * 0x1_0000_0000 + a * 0x1_0000_0000_0000) * k
        == b * k + (r * k) * 0x1_0000 + (g * k) * 0x1_0000_0000 + (a * k) * 0x1_0000_0000_0000) by (nonlinear_arith);
}

proof fn lemma_round(x: u32)
    requires x <= 65025,
    ensures ((x + 128) + (x + 128) / 256) / 256 == (x + 127) / 255,
{
    assert(add(add(x, 128), add(x, 128) / 256) / 256 == add(x, 127) / 255) by (bit_vector) requires x <= 65025;
}

}

const LANES: u64 = 0x00ff_00ff_00ff_00ff;
const HALF: u64 = 0x0080_0080_0080_0080;

#[cfg_attr(verus_only, verus_spec(r => ensures r == ca(p), r <= 255))]
fn alpha(p: u32) -> u32 {
    proof! { assert(p >> 24 <= 255) by (bit_vector); }
    p >> 24
}

/// A px with its channels spread out to 16 bits each.
#[cfg_attr(verus_only, verus_spec(x => ensures x == wide(p), ca(p) <= 255, cr(p) <= 255, cg(p) <= 255, cb(p) <= 255))]
fn spread(p: u32) -> u64 {
    proof! {
        let (b, r, g, a) = (cb(p) as u64, cr(p) as u64, cg(p) as u64, ca(p) as u64);
        assert(p & 0xff <= 255 && (p >> 16) & 0xff <= 255 && (p >> 8) & 0xff <= 255 && p >> 24 <= 255) by (bit_vector);
        lemma_lanes(b, r, g, a);
        assert((p as u64 | (p as u64) << 24) & 0x00ff_00ff_00ff_00ff
            == ((p & 0xff) as u64) | ((((p >> 16) & 0xff) as u64) << 16) | ((((p >> 8) & 0xff) as u64) << 32) | (((p >> 24) as u64) << 48)) by (bit_vector);
    }
    (p as u64 | (p as u64) << 24) & LANES
}

/// The high bytes of the four lanes as a px.
#[cfg_attr(verus_only, verus_spec(p => requires
    exists|b: int, r: int, g: int, a: int| x == #[trigger] lanes(b, r, g, a) && 0 <= b < 0x1_0000 && 0 <= r < 0x1_0000 && 0 <= g < 0x1_0000 && 0 <= a < 0x1_0000,
    ensures forall|b: int, r: int, g: int, a: int| x == #[trigger] lanes(b, r, g, a) && 0 <= b < 0x1_0000 && 0 <= r < 0x1_0000 && 0 <= g < 0x1_0000 && 0 <= a < 0x1_0000
        ==> cb(p) == b / 256 && cr(p) == r / 256 && cg(p) == g / 256 && ca(p) == a / 256))]
fn gather(x: u64) -> u32 {
    let y = (x >> 8) & LANES;
    proof! {
        assert forall|b: int, r: int, g: int, a: int| x == #[trigger] lanes(b, r, g, a) && 0 <= b < 0x1_0000 && 0 <= r < 0x1_0000 && 0 <= g < 0x1_0000 && 0 <= a < 0x1_0000
            implies { let p = (y | y >> 24) as u32; cb(p) == b / 256 && cr(p) == r / 256 && cg(p) == g / 256 && ca(p) == a / 256 } by {
            let (b, r, g, a) = (b as u64, r as u64, g as u64, a as u64);
            lemma_lanes(b, r, g, a);
            let p = (y | y >> 24) as u32;
            assert((p & 0xff) as u64 == b / 256 && ((p >> 16) & 0xff) as u64 == r / 256 && ((p >> 8) & 0xff) as u64 == g / 256 && (p >> 24) as u64 == a / 256) by (bit_vector)
                requires b < 0x1_0000, r < 0x1_0000, g < 0x1_0000, a < 0x1_0000, x == b | (r << 16) | (g << 32) | (a << 48),
                    y == (x >> 8) & 0x00ff_00ff_00ff_00ff, p == (y | y >> 24) as u32;
        }
    }
    (y | y >> 24) as u32
}

/// Every channel times k / 255, rounded.
#[cfg_attr(verus_only, verus_spec(q => requires k <= 255,
    ensures ca(q) == m255(ca(p) as int, k as int), cr(q) == m255(cr(p) as int, k as int),
        cg(q) == m255(cg(p) as int, k as int), cb(q) == m255(cb(p) as int, k as int)))]
fn scale(p: u32, k: u32) -> u32 {
    let x = spread(p);
    proof! {
        let (b, r, g, a) = (cb(p) * k, cr(p) * k, cg(p) * k, ca(p) * k);
        lemma_m255(cb(p) as int, 255, k as int);
        lemma_m255(cr(p) as int, 255, k as int);
        lemma_m255(cg(p) as int, 255, k as int);
        lemma_m255(ca(p) as int, 255, k as int);
        lemma_lanes_mul(cb(p) as int, cr(p) as int, cg(p) as int, ca(p) as int, k as int);
        lemma_round(b as u32);
        lemma_round(r as u32);
        lemma_round(g as u32);
        lemma_round(a as u32);
    }
    let t = x * k as u64 + HALF;
    proof! {
        let (b, r, g, a) = (cb(p) * k, cr(p) * k, cg(p) * k, ca(p) * k);
        assert(t == lanes(b + 128, r + 128, g + 128, a + 128));
        let (tb, tr, tg, ta) = ((b + 128) as u64, (r + 128) as u64, (g + 128) as u64, (a + 128) as u64);
        lemma_lanes(tb, tr, tg, ta);
        lemma_lanes(tb / 256, tr / 256, tg / 256, ta / 256);
        assert((t >> 8) & 0x00ff_00ff_00ff_00ff == (tb / 256) | ((tr / 256) << 16) | ((tg / 256) << 32) | ((ta / 256) << 48)) by (bit_vector)
            requires tb < 0x1_0000, tr < 0x1_0000, tg < 0x1_0000, ta < 0x1_0000, t == tb | (tr << 16) | (tg << 32) | (ta << 48);
        assert(t + ((t >> 8) & 0x00ff_00ff_00ff_00ff) == lanes(tb + tb / 256, tr + tr / 256, tg + tg / 256, ta + ta / 256));
    }
    gather(t + ((t >> 8) & LANES))
}

/// Every channel (p * (256 - t) + q * t) / 256, rounded. Stays premultiplied.
#[cfg_attr(verus_only, verus_spec(r => requires t <= 256, ensures pm(p) && pm(q) ==> pm(r), ca(r) == mix(ca(p) as int, ca(q) as int, t as int)))]
fn blend(p: u32, q: u32, t: u32) -> u32 {
    let (x, y) = (spread(p), spread(q));
    proof! {
        let u = 256 - t;
        let (b, r, g, a) = (cb(p) * u + cb(q) * t, cr(p) * u + cr(q) * t, cg(p) * u + cg(q) * t, ca(p) * u + ca(q) * t);
        lemma_mix(cb(p) as int, cb(q) as int, 255, 255, t as int);
        lemma_mix(cr(p) as int, cr(q) as int, 255, 255, t as int);
        lemma_mix(cg(p) as int, cg(q) as int, 255, 255, t as int);
        lemma_mix(ca(p) as int, ca(q) as int, 255, 255, t as int);
        if pm(p) && pm(q) {
            lemma_mix(cb(p) as int, cb(q) as int, ca(p) as int, ca(q) as int, t as int);
            lemma_mix(cr(p) as int, cr(q) as int, ca(p) as int, ca(q) as int, t as int);
            lemma_mix(cg(p) as int, cg(q) as int, ca(p) as int, ca(q) as int, t as int);
        }
        lemma_lanes_mul(cb(p) as int, cr(p) as int, cg(p) as int, ca(p) as int, u as int);
        lemma_lanes_mul(cb(q) as int, cr(q) as int, cg(q) as int, ca(q) as int, t as int);
        assert(wide(p) * u + wide(q) * t + 0x0080_0080_0080_0080 == lanes(b + 128, r + 128, g + 128, a + 128));
        assert(0 <= wide(p) * u && 0 <= wide(q) * t) by (nonlinear_arith) requires 0 <= wide(p), 0 <= wide(q), 0 <= u, 0 <= t;
    }
    gather(x * (256 - t) as u64 + y * t as u64 + HALF)
}

/// A colour with its alpha replaced by `a`, premultiplied.
#[cfg_attr(verus_only, verus_spec(r => requires a <= 255, ensures pm(r), ca(r) == a))]
fn premul(c: Argb, a: u32) -> u32 {
    let p = c | 0xff00_0000;
    proof! {
        assert(p >> 24 == 255 && (p >> 16) & 0xff <= 255 && (p >> 8) & 0xff <= 255 && p & 0xff <= 255) by (bit_vector) requires p == c | 0xff00_0000;
        lemma_m255(cr(p) as int, 255, a as int);
        lemma_m255(cg(p) as int, 255, a as int);
        lemma_m255(cb(p) as int, 255, a as int);
    }
    scale(p, a)
}

/// `s` painted over `d`. Cannot overflow whatever `d` is; stays premultiplied when `d` is.
#[cfg_attr(verus_only, verus_spec(r => requires pm(s), ensures pm(d) ==> pm(r)))]
fn over(s: u32, d: u32) -> u32 {
    let k = 255 - alpha(s);
    let e = scale(d, k);
    proof! {
        assert(d >> 24 <= 255 && (d >> 16) & 0xff <= 255 && (d >> 8) & 0xff <= 255 && d & 0xff <= 255) by (bit_vector);
        lemma_m255(ca(d) as int, 255, k as int);
        lemma_m255(cr(d) as int, if pm(d) { ca(d) as int } else { 255 }, k as int);
        lemma_m255(cg(d) as int, if pm(d) { ca(d) as int } else { 255 }, k as int);
        lemma_m255(cb(d) as int, if pm(d) { ca(d) as int } else { 255 }, k as int);
        let r = add(s, e);
        assert(s + e <= u32::MAX && r >> 24 == add(s >> 24, e >> 24) && (r >> 16) & 0xff == add((s >> 16) & 0xff, (e >> 16) & 0xff)
            && (r >> 8) & 0xff == add((s >> 8) & 0xff, (e >> 8) & 0xff) && r & 0xff == add(s & 0xff, e & 0xff)) by (bit_vector)
            requires add(s >> 24, e >> 24) <= 255, add((s >> 16) & 0xff, (e >> 16) & 0xff) <= 255,
                add((s >> 8) & 0xff, (e >> 8) & 0xff) <= 255, add(s & 0xff, e & 0xff) <= 255, r == add(s, e);
    }
    s + e
}

/// Paints `s` over px[a..b].
#[cfg_attr(verus_only, verus_spec(requires pm(s), a <= b <= old(px)@.len(),
    ensures
        final(px)@.len() == old(px)@.len(),
        pm_all(old(px)@) ==> pm_all(final(px)@),
        forall|j: int| 0 <= j < old(px)@.len() && !(a <= j < b) ==> final(px)@[j] == old(px)@[j],
))]
fn run(px: &mut [u32], a: usize, b: usize, s: u32) {
    let n = px.len();
    if s == 0 || b > n {
        return;
    }
    // A run of untouched (zero) px, by far the most common case, needs no blending either.
    let mut under = 0;
    let mut i = a;
    #[cfg_attr(verus_only, verus_spec(invariant a <= i <= b, b <= n, n == px@.len(), px@ == old(px)@, decreases b - i))]
    while i < b {
        under |= px[i];
        i += 1;
    }
    let flat = under == 0 || alpha(s) == 255;
    i = a;
    #[cfg_attr(verus_only, verus_spec(invariant
        a <= i <= b, b <= n, n == px@.len(), n == old(px)@.len(), pm(s),
        pm_all(old(px)@) ==> pm_all(px@),
        forall|j: int| 0 <= j < n && !(a <= j < b) ==> px@[j] == old(px)@[j],
        decreases b - i))]
    while i < b {
        px[i] = if flat { s } else { over(s, px[i]) };
        i += 1;
    }
}

/// Fills the whole canvas (px.len() should be w*h; smaller slices are handled).
#[cfg_attr(verus_only, verus_spec(ensures final(px)@.len() == old(px)@.len(), pm_all(final(px)@)))]
pub fn clear(px: &mut [u32], color: Argb) {
    let c = premul(color, alpha(color));
    let n = px.len();
    let mut i = 0;
    #[cfg_attr(verus_only, verus_spec(invariant
        i <= n, n == px@.len(), n == old(px)@.len(), pm(c), forall|j: int| 0 <= j < i ==> pm(#[trigger] px@[j]),
        decreases n - i))]
    while i < n {
        px[i] = c;
        i += 1;
    }
}

/// One device px.
const ONE: i64 = 256;
/// Box edges are clamped to +-FAR px (a little more than geom::COORD), all other lengths to the same in 1/256 px.
const FAR: i64 = 0x10_0000;
const LEN: i64 = FAR * ONE;

/// Rounded rectangle, edges in 1/256 px. Empty when x1 <= x0 or y1 <= y0.
#[cfg_attr(verus_only, verus_verify)]
#[derive(Clone, Copy)]
struct Shape {
    x0: i64,
    y0: i64,
    x1: i64,
    y1: i64,
    r: i64,
    /// 2^24 / 2r (0 for square corners)
    inv: i64,
}

/// What one canvas row sees of a shape: columns c0..c1 are touched, s0..s1 of them evenly covered by `v`.
#[cfg_attr(verus_only, verus_verify)]
#[derive(Clone, Copy)]
struct Row {
    c0: i64,
    s0: i64,
    s1: i64,
    c1: i64,
    v: i64,
    /// Distance of the row's centre line from the corner centres; 0 = the row crosses no corner.
    dy: i64,
    /// The rows before this one look the same (saves work on the straight part of the sides).
    same_to: i64,
}

#[cfg(verus_only)]
verus! {

pub closed spec fn len_ok(v: int, n: int) -> bool { -n * LEN <= v <= n * LEN }

spec fn shape_ok(s: Shape) -> bool {
    len_ok(s.x0 as int, 8) && len_ok(s.y0 as int, 8) && len_ok(s.x1 as int, 8) && len_ok(s.y1 as int, 8)
    && (s.r == 0 || ONE / 2 <= s.r <= 4 * LEN) && 0 <= s.inv <= 0x1_0000
}

spec fn row_ok(s: Shape, a: Row) -> bool { 0 <= a.v <= ONE && 0 <= a.dy <= 16 * LEN && (a.dy > 0 ==> s.r > 0) }

}

#[cfg_attr(verus_only, verus_spec(r => ensures len_ok(r as int, 1)))]
fn length(v: i32) -> i64 {
    (v as i64).clamp(-LEN, LEN)
}

/// Radius limited to half the smaller side; below half a px the corners are square.
#[cfg_attr(verus_only, verus_spec(s => requires
    len_ok(x0 as int, 8), len_ok(y0 as int, 8), len_ok(x1 as int, 8), len_ok(y1 as int, 8), len_ok(rad as int, 4),
    ensures shape_ok(s), s.x0 == x0, s.y0 == y0, s.x1 == x1, s.y1 == y1, 0 <= rad ==> s.r <= rad))]
fn shape(x0: i64, y0: i64, x1: i64, y1: i64, rad: i64) -> Shape {
    let side = (x1 - x0).min(y1 - y0);
    let r = if side <= ONE { 0 } else { rad.min(side / 2) };
    if r < ONE / 2 {
        return Shape { x0, y0, x1, y1, r: 0, inv: 0 };
    }
    // the 32-bit division is much faster and nearly always possible
    let inv = if r <= 0x4000_0000 { (0x80_0000 / r as u32) as i64 } else { 0 };
    proof! { assert(0x80_0000int / r as int <= 0x1_0000) by (nonlinear_arith) requires r >= 128; }
    Shape { x0, y0, x1, y1, r, inv }
}

/// The px that contains (or, rounding up, ends at or after) a position; negative positions give 0.
#[cfg_attr(verus_only, verus_spec(r => ensures 0 <= r <= 0x80_0000, v <= 0 ==> r == 0, 0 < v <= 8 * LEN ==> r == v as int / 256))]
fn px_floor(v: i64) -> i64 {
    if v <= 0 {
        0
    } else {
        (v / ONE).min(0x80_0000)
    }
}

/// How much of px `p` lies in a..b.
#[cfg_attr(verus_only, verus_spec(r => requires 0 <= p <= 0x100_0000, ensures 0 <= r <= ONE))]
fn overlap(p: i64, a: i64, b: i64) -> i64 {
    let lo = a.max(p * ONE);
    let hi = b.min(p * ONE + ONE);
    if hi > lo {
        hi - lo
    } else {
        0
    }
}

/// Coverage of a px whose centre is (dx, dy) away from the centre of a corner arc.
#[cfg_attr(verus_only, verus_spec(c => requires 0 <= dx <= 16 * LEN, 0 <= dy <= 16 * LEN, shape_ok(*s), s.r > 0,
    ensures 0 <= c <= ONE,
        // the distance d = r + 128 - c is the rounded-down root of dx^2 + dy^2 whenever the px is cut by the arc
        0 < c < ONE ==> (s.r + 128 - c) * (s.r + 128 - c) <= dx * dx + dy * dy < (s.r + 129 - c) * (s.r + 129 - c)))]
fn corner(dx: i64, dy: i64, s: &Shape) -> i64 {
    let (lo, hi) = (s.r - ONE / 2, s.r + ONE / 2);
    if dx >= hi || dy >= hi {
        return 0;
    }
    proof! {
        assert(0 <= dx * dx <= hi * hi && 0 <= dy * dy <= hi * hi && 0 <= lo * lo <= hi * hi && 0 <= s.r * s.r <= hi * hi && hi * hi <= 0x1900_0000_0000_0000)
            by (nonlinear_arith) requires 0 <= dx <= hi, 0 <= dy <= hi, 0 <= lo <= s.r <= hi, hi <= 0x5000_0000;
    }
    let d2 = dx * dx + dy * dy;
    if d2 >= hi * hi {
        return 0;
    }
    if d2 <= lo * lo {
        return ONE;
    }
    // sqrt(r^2 + e) is about r + q - q^2/2r with q = e/2r; the loops then make it exact (0 or 1 steps from 4 px radius up)
    let e = (d2 - s.r * s.r).clamp(-0x40_0000_0000, 0x40_0000_0000);
    proof! { assert(-0x40_0000_0000 * 0x1_0000 <= e * s.inv <= 0x40_0000_0000 * 0x1_0000) by (nonlinear_arith)
    requires -0x40_0000_0000 <= e <= 0x40_0000_0000, 0 <= s.inv <= 0x1_0000; }
    let q = shr24(e * s.inv).clamp(-ONE, ONE);
    proof! {
        assert(0 <= q * q <= 0x1_0000) by (nonlinear_arith) requires -256 <= q <= 256;
        assert(0 <= q * q * s.inv <= 0x1_0000_0000) by (nonlinear_arith) requires 0 <= q * q <= 0x1_0000, 0 <= s.inv <= 0x1_0000;
    }
    let mut d = (s.r + q - shr24(q * q * s.inv)).max(lo).min(hi - 1);
    #[cfg_attr(verus_only, verus_spec(invariant
        lo <= d < hi, 0 <= lo, hi <= 0x5000_0000, lo * lo <= d2, hi * hi <= 0x1900_0000_0000_0000,
        ensures lo <= d < hi, d * d <= d2, decreases d))]
    while {
        proof! { assert(0 <= d * d <= hi * hi) by (nonlinear_arith) requires 0 <= d <= hi; }
        d * d > d2
    } {
        d -= 1;
    }
    #[cfg_attr(verus_only, verus_spec(invariant
        lo <= d < hi, 0 <= lo, hi <= 0x5000_0000, d * d <= d2, d2 < hi * hi, hi * hi <= 0x1900_0000_0000_0000,
        ensures lo <= d < hi, d * d <= d2 < (d + 1) * (d + 1), decreases hi - d))]
    while {
        proof! { assert(0 <= (d + 1) * (d + 1) <= hi * hi) by (nonlinear_arith) requires 0 <= d < hi; }
        (d + 1) * (d + 1) <= d2
    } {
        d += 1;
    }
    hi - d
}

/// v / 2^24, rounded down.
#[cfg_attr(verus_only, verus_spec(r => ensures r == v as int / 0x100_0000))]
fn shr24(v: i64) -> i64 {
    proof! { assert(v >> 24 == v / 0x100_0000) by (bit_vector); }
    v >> 24
}

#[cfg_attr(verus_only, verus_spec(a => requires shape_ok(*s), 0 <= y <= 0x100_0000, ensures row_ok(*s, a)))]
fn row_of(s: &Shape, y: i64) -> Row {
    let v = overlap(y, s.y0, s.y1);
    if v == 0 || s.x1 <= s.x0 {
        return Row { c0: 0, s0: 0, s1: 0, c1: 0, v: 0, dy: 0, same_to: y + 1 };
    }
    let mid = y * ONE + ONE / 2;
    let dy = if s.r == 0 { 0 } else { (s.y0 + s.r - mid).max(mid - (s.y1 - s.r)).clamp(0, 16 * LEN) };
    let inset = if dy > 0 { s.r } else { 0 };
    Row {
        c0: px_floor(s.x0),
        s0: px_floor(s.x0 + inset + ONE - 1),
        s1: px_floor(s.x1 - inset),
        c1: px_floor(s.x1 + ONE - 1),
        v,
        dy,
        same_to: if dy == 0 && v == ONE { px_floor(s.y1 - s.r) } else { y + 1 },
    }
}

/// Coverage from column x on, and the column (at most `to`) up to which it stays the same.
#[cfg_attr(verus_only, verus_spec(q => requires shape_ok(*s), row_ok(*s, *a), 0 <= x < to <= 0x100_0000,
    ensures 0 <= q.0 <= ONE, x < q.1 <= to))]
#[inline]
fn coverage(s: &Shape, a: &Row, x: i64, to: i64) -> (i64, i64) {
    if x >= a.c1 {
        return (0, to);
    }
    if x < a.c0 {
        return (0, a.c0.min(to));
    }
    if a.s0 <= x && x < a.s1 {
        return (a.v, a.s1.min(to));
    }
    if a.dy > 0 {
        let mid = x * ONE + ONE / 2;
        let dx = (s.x0 + s.r - mid).max(mid - (s.x1 - s.r));
        if dx > 0 {
            return (corner(dx.min(16 * LEN), a.dy, s), x + 1);
        }
    }
    let u = overlap(x, s.x0, s.x1);
    proof! { assert(0 <= u * a.v <= 65536) by (nonlinear_arith) requires 0 <= u <= 256, 0 <= a.v <= 256; }
    (u * a.v / ONE, x + 1)
}

/// Two premultiplied colours and the position between them (24 fraction bits) as a linear function of the px:
/// t0 at (ox, oy), gx more per column, gy more per row.
#[cfg_attr(verus_only, verus_verify)]
#[derive(Clone, Copy)]
struct Grad {
    p0: u32,
    p1: u32,
    t0: i64,
    gx: i64,
    gy: i64,
    ox: i64,
    oy: i64,
}

#[cfg_attr(verus_only, verus_verify)]
#[derive(Clone, Copy)]
struct Ink {
    color: Argb,
    grad: Option<Grad>,
}

const T_ONE: i64 = 0x100_0000;
const T_MAX: i64 = 0x100_0000_0000_0000;

#[cfg(verus_only)]
verus! {

spec fn grad_ok(g: Grad) -> bool {
    pm(g.p0) && pm(g.p1) && -4 * T_ONE <= g.t0 <= 4 * T_ONE && -T_ONE <= g.gx <= T_ONE && -T_ONE <= g.gy <= T_ONE
    && -FAR <= g.ox <= FAR && -FAR <= g.oy <= FAR
}

spec fn ink_ok(k: Ink) -> bool { k.grad matches Some(g) ==> grad_ok(g) }

/// Px `i` of a canvas `w` wide lies in columns l..r and rows t..b.
pub open spec fn within(i: int, w: int, l: int, t: int, r: int, b: int) -> bool { l <= i % w < r && t <= i / w < b }

/// Nothing changed except possibly in columns l..r of rows t..b.
pub open spec fn only_within(s0: Seq<u32>, s1: Seq<u32>, w: int, l: int, t: int, r: int, b: int) -> bool {
    s1.len() == s0.len() && forall|i: int| 0 <= i < s0.len() && !within(i, w, l, t, r, b) ==> #[trigger] s1[i] == s0[i]
}

/// Canvas index of column x in row y.
proof fn lemma_index(x: int, y: int, w: int, rows: int, len: int)
    requires 0 <= x < w, 0 <= y < rows, rows * w <= len,
    ensures 0 <= y * w, y * w + x < len, y * w + w <= len, (y * w + x) / w == y, (y * w + x) % w == x,
{
    assert(y * w + w <= rows * w && 0 <= y * w) by (nonlinear_arith) requires 0 <= y < rows, 0 < w;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(y * w + x, w, y, x);
}

}

/// Like `run`, with the colour moving from px to px. `t` is the gradient position at px[a].
#[cfg_attr(verus_only, verus_spec(requires grad_ok(*g), a <= b <= old(px)@.len(), cov <= 256, -T_MAX <= t0 <= T_MAX,
    ensures
        final(px)@.len() == old(px)@.len(),
        pm_all(old(px)@) ==> pm_all(final(px)@),
        forall|j: int| 0 <= j < old(px)@.len() && !(a <= j < b) ==> final(px)@[j] == old(px)@[j],
))]
fn run_grad(px: &mut [u32], a: usize, b: usize, g: &Grad, t0: i64, cov: u32) {
    let mut t = t0;
    let mut i = a;
    #[cfg_attr(verus_only, verus_spec(invariant
        a <= i <= b, b <= px@.len(), px@.len() == old(px)@.len(), grad_ok(*g), cov <= 256, -T_MAX <= t <= T_MAX,
        pm_all(old(px)@) ==> pm_all(px@),
        forall|j: int| 0 <= j < px@.len() && !(a <= j < b) ==> px@[j] == old(px)@[j],
        decreases b - i))]
    while i < b {
        let c = blend(g.p0, g.p1, ((t.clamp(0, T_ONE) + T_ONE / 512) / (T_ONE / 256)) as u32);
        proof! { assert(pm(0u32)) by { assert((0u32 >> 16) & 0xff == 0 && (0u32 >> 8) & 0xff == 0 && 0u32 & 0xff == 0) by (bit_vector); } }
        px[i] = over(if cov == 256 { c } else { blend(0, c, cov) }, px[i]);
        t = (t + g.gx).clamp(-T_MAX, T_MAX);
        i += 1;
    }
}

/// Paints the px covered by `s` but not by `hole`. The canvas has `rows` complete rows of `w` px.
#[cfg_attr(verus_only, verus_spec(requires
    shape_ok(*s), shape_ok(*hole), ink_ok(*ink), w > 0, rows * w <= old(px)@.len(),
    ensures
        pm_all(old(px)@) ==> pm_all(final(px)@),
        only_within(old(px)@, final(px)@, w as int, s.x0 as int / 256, s.y0 as int / 256, (s.x1 + 255) / 256, (s.y1 + 255) / 256),
))]
fn fill(px: &mut [u32], w: usize, rows: usize, s: &Shape, hole: &Shape, ink: &Ink) {
    let (xa, ya) = (px_floor(s.x0), px_floor(s.y0));
    let (xe, ye) = (px_floor(s.x1 + ONE - 1), px_floor(s.y1 + ONE - 1));
    let xb = if xe as usize > w { w as i64 } else { xe };
    let yb = if ye as usize > rows { rows as i64 } else { ye };
    let ink_a = alpha(ink.color);
    proof! { assert(px.len() == px@.len()); }
    let (mut on, mut off) = (row_of(s, ya), row_of(hole, ya));
    let mut y = ya;
    #[cfg_attr(verus_only, verus_spec(invariant
        0 <= xa, 0 <= ya <= y, xb <= w, yb <= rows, xb <= 0x80_0000, yb <= 0x80_0000, row_ok(*s, on), row_ok(*hole, off),
        shape_ok(*s), shape_ok(*hole), ink_ok(*ink), w > 0, rows * w <= px@.len() <= usize::MAX, ink_a <= 255,
        s.x0 as int / 256 <= xa, s.y0 as int / 256 <= ya, xa < xb ==> xb <= (s.x1 + 255) / 256, ya < yb ==> yb <= (s.y1 + 255) / 256,
        pm_all(old(px)@) ==> pm_all(px@),
        only_within(old(px)@, px@, w as int, s.x0 as int / 256, s.y0 as int / 256, (s.x1 + 255) / 256, (s.y1 + 255) / 256),
        decreases yb - y))]
    while y < yb {
        if y >= on.same_to {
            on = row_of(s, y);
        }
        if y >= off.same_to {
            off = row_of(hole, y);
        }
        proof! { lemma_index(0, y as int, w as int, rows as int, px@.len() as int); }
        let base = y as usize * w;
        let mut x = xa;
        #[cfg_attr(verus_only, verus_spec(invariant
            0 <= xa <= x, 0 <= ya <= y < yb, xb <= w, yb <= rows, xb <= 0x80_0000, yb <= 0x80_0000, base == y * w,
            shape_ok(*s), shape_ok(*hole), ink_ok(*ink), w > 0, rows * w <= px@.len() <= usize::MAX, ink_a <= 255,
            row_ok(*s, on), row_ok(*hole, off),
            s.x0 as int / 256 <= xa, s.y0 as int / 256 <= ya, xa < xb ==> xb <= (s.x1 + 255) / 256, yb <= (s.y1 + 255) / 256,
            pm_all(old(px)@) ==> pm_all(px@),
            only_within(old(px)@, px@, w as int, s.x0 as int / 256, s.y0 as int / 256, (s.x1 + 255) / 256, (s.y1 + 255) / 256),
            decreases xb - x))]
        while x < xb {
            let (c1, to1) = coverage(s, &on, x, xb);
            let (c2, to) = coverage(hole, &off, x, to1);
            if c1 > c2 {
                let cov = (c1 - c2) as u32;
                proof! {
                    lemma_index(to - 1, y as int, w as int, rows as int, px@.len() as int);
                    assert forall|j: int| base + x <= j < base + to implies
                        #[trigger] within(j, w as int, s.x0 as int / 256, s.y0 as int / 256, (s.x1 + 255) / 256, (s.y1 + 255) / 256) by {
                        lemma_index(j - base, y as int, w as int, rows as int, px@.len() as int);
                    }
                }
                let (a, b) = (base + x as usize, base + to as usize);
                if let Some(g) = &ink.grad {
                    proof! {
                        assert(-0x2_0000_0000_0000 <= (x - g.ox) * g.gx <= 0x2_0000_0000_0000 && -0x2_0000_0000_0000 <= (y - g.oy) * g.gy <= 0x2_0000_0000_0000)
                            by (nonlinear_arith)
                            requires -0x200_0000 <= x - g.ox <= 0x200_0000, -0x200_0000 <= y - g.oy <= 0x200_0000,
                                -T_ONE <= g.gx <= T_ONE, -T_ONE <= g.gy <= T_ONE;
                    }
                    run_grad(px, a, b, g, g.t0 + (x - g.ox) * g.gx + (y - g.oy) * g.gy, cov);
                } else {
                    proof! { assert(ink_a * cov <= 255 * 256) by (nonlinear_arith) requires ink_a <= 255, cov <= 256; }
                    run(px, a, b, premul(ink.color, (ink_a * cov + 128) / 256));
                }
            }
            x = to;
        }
        y += 1;
    }
}

/// sin of whole degrees 0..=90, times 16384.
const SINE: [u16; 91] = [
    0, 286, 572, 857, 1143, 1428, 1713, 1997, 2280, 2563, 2845, 3126, 3406, 3686, 3964, 4240, 4516, 4790, 5063, 5334, 5604, 5872, 6138,
    6402, 6664, 6924, 7182, 7438, 7692, 7943, 8192, 8438, 8682, 8923, 9162, 9397, 9630, 9860, 10087, 10311, 10531, 10749, 10963, 11174,
    11381, 11585, 11786, 11982, 12176, 12365, 12551, 12733, 12911, 13085, 13255, 13421, 13583, 13741, 13894, 14044, 14189, 14330, 14466,
    14598, 14726, 14849, 14968, 15082, 15191, 15296, 15396, 15491, 15582, 15668, 15749, 15826, 15897, 15964, 16026, 16083, 16135, 16182,
    16225, 16262, 16294, 16322, 16344, 16362, 16374, 16382, 16384,
];

/// sin of `a` thousandths of a degree (0..=90000), times 16384.
#[cfg_attr(verus_only, verus_spec(r => requires 0 <= a <= 90000, ensures 0 <= r <= 16384))]
fn quarter(a: i64) -> i64 {
    let k = (a / 1000) as usize;
    if k >= 90 {
        return 16384;
    }
    let (f, lo, hi) = (a % 1000, SINE[k] as i64, SINE[k + 1] as i64);
    proof! { assert(0 <= lo * (1000 - f) <= 65535 * 1000 && 0 <= hi * f <= 65535 * 1000) by (nonlinear_arith)
    requires 0 <= lo <= 65535, 0 <= hi <= 65535, 0 <= f < 1000; }
    ((lo * (1000 - f) + hi * f + 500) / 1000).min(16384)
}

/// sin of any angle in thousandths of a degree, times 16384.
#[cfg_attr(verus_only, verus_spec(r => requires 0 <= angle <= 0x2_0000_0000, ensures -16384 <= r <= 16384))]
fn sine(angle: i64) -> i64 {
    let a = angle % 360_000;
    if a <= 90_000 {
        quarter(a)
    } else if a <= 180_000 {
        quarter(180_000 - a)
    } else if a <= 270_000 {
        -quarter(a - 180_000)
    } else {
        -quarter(360_000 - a)
    }
}

/// n / d rounded towards zero, clamped to +-max.
#[cfg_attr(verus_only, verus_spec(r => requires d > 0, -0x4000_0000_0000_0000 <= n, 0 <= max <= T_MAX, ensures -max <= r <= max))]
fn ratio(n: i64, d: i64, max: i64) -> i64 {
    if n >= 0 {
        (n / d).min(max)
    } else {
        -(((-n) / d).min(max))
    }
}

/// CSS linear-gradient over a box: the corners on the gradient line get the pure end colours. angle: 0 = to top, 90000 = to right.
#[cfg_attr(verus_only, verus_spec(g => requires -FAR <= l < r <= FAR, -FAR <= t < b <= FAR, ensures grad_ok(g)))]
fn gradient(l: i64, t: i64, r: i64, b: i64, c0: Argb, c1: Argb, angle: i32) -> Grad {
    let turn = angle as i64 + 5966 * 360_000; // whole turns added so that it cannot be negative
    let (dx, dy) = (sine(turn), sine(turn + 270_000));
    let (w, h) = (r - l, b - t);
    let (ax, ay) = (dx.max(-dx), dy.max(-dy));
    proof! {
        assert(0 <= w * ax <= 0x20_0000 * 16384 && 0 <= h * ay <= 0x20_0000 * 16384) by (nonlinear_arith)
            requires 0 < w <= 0x20_0000, 0 < h <= 0x20_0000, 0 <= ax <= 16384, 0 <= ay <= 16384;
        assert(-0x20_0000 * 16384 <= (1 - w) * dx <= 0x20_0000 * 16384 && -0x20_0000 * 16384 <= (1 - h) * dy <= 0x20_0000 * 16384) by (nonlinear_arith)
            requires 0 < w <= 0x20_0000, 0 < h <= 0x20_0000, -16384 <= dx <= 16384, -16384 <= dy <= 16384;
    }
    let len = (w * ax + h * ay).max(1);
    let first = (1 - w) * dx + (1 - h) * dy; // twice the way from the middle of the box to the centre of its first px
    Grad {
        p0: premul(c0, alpha(c0)),
        p1: premul(c1, alpha(c1)),
        t0: T_ONE / 2 + ratio(T_ONE / 2 * first, len, T_ONE),
        gx: ratio(T_ONE * dx, len, T_ONE),
        gy: ratio(T_ONE * dy, len, T_ONE),
        ox: l,
        oy: t,
    }
}

/// The shape with every edge moved inwards by d.
#[cfg_attr(verus_only, verus_spec(r => requires shape_ok(*s), 0 <= d <= LEN,
    len_ok(s.x0 as int, 1), len_ok(s.y0 as int, 1), len_ok(s.x1 as int, 1), len_ok(s.y1 as int, 1), ensures shape_ok(r)))]
fn inset(s: &Shape, d: i64) -> Shape {
    shape(s.x0 + d, s.y0 + d, s.x1 - d, s.y1 - d, (s.r - d).max(0))
}

/// Alpha of one of `k` equal layers that together reach alpha `total`: the nearest a with (1 - a/255)^k = 1 - total/255.
#[cfg_attr(verus_only, verus_spec(r => requires total <= 255, 1 <= k <= 8, ensures r <= 255, k == 1 ==> r == total))]
fn layer_alpha(total: u32, k: i64) -> u32 {
    if k <= 1 {
        return total;
    }
    let want = (255 - total as i64) * 0x1_0000_0000;
    let (mut lo, mut hi) = (0i64, total as i64 + 1);
    #[cfg_attr(verus_only, verus_spec(invariant 0 <= lo < hi <= 256, 1 < k <= 8, 0 <= want, decreases hi - lo))]
    while hi - lo > 1 {
        let a = lo + (hi - lo) / 2;
        let mut p = 0x1_0000_0000i64;
        let mut i = 0;
        #[cfg_attr(verus_only, verus_spec(invariant 0 <= i <= k, k <= 8, 0 < a < 256, 0 <= p <= 0x1_0000_0000, decreases k - i))]
        while i < k {
            proof! { assert(0 <= p * (511 - 2 * a) <= p * 510) by (nonlinear_arith) requires 0 <= p, 0 < a < 256; }
            p = p * (511 - 2 * a) / 510;
            i += 1;
        }
        if want <= 255 * p {
            lo = a;
        } else {
            hi = a;
        }
    }
    lo as u32
}

/// Box shadow: k translucent boxes from blur wider to blur narrower than the shadow itself.
#[cfg_attr(verus_only, verus_spec(requires
    shape_ok(*of), shape_ok(*hole), w > 0, rows * w <= old(px)@.len(),
    len_ok(of.x0 as int, 1), len_ok(of.y0 as int, 1), len_ok(of.x1 as int, 1), len_ok(of.y1 as int, 1), len_ok(of.r as int, 1),
    ensures final(px)@.len() == old(px)@.len(), pm_all(old(px)@) ==> pm_all(final(px)@)))]
fn draw_shadow(px: &mut [u32], w: usize, rows: usize, of: &Shape, hole: &Shape, (x, y, blur, spread, color): (i32, i32, i32, i32, Argb)) {
    let (x, y, blur, spread) = (length(x), length(y), length(blur).max(0), length(spread));
    let k = if blur <= ONE / 2 { 1 } else { ((blur + ONE - 1) / ONE).clamp(2, 8) };
    let a = layer_alpha(alpha(color), k);
    if a == 0 {
        return;
    }
    let ink = Ink { color: a << 24 | color & 0xff_ffff, grad: None };
    let mut i = 0;
    #[cfg_attr(verus_only, verus_spec(invariant
        0 <= i <= k, 1 <= k <= 8, len_ok(x as int, 1), len_ok(y as int, 1), 0 <= blur <= LEN, len_ok(spread as int, 1), ink_ok(ink),
        shape_ok(*of), shape_ok(*hole), w > 0, rows * w <= px@.len(), px@.len() == old(px)@.len(),
        len_ok(of.x0 as int, 1), len_ok(of.y0 as int, 1), len_ok(of.x1 as int, 1), len_ok(of.y1 as int, 1), len_ok(of.r as int, 1),
        pm_all(old(px)@) ==> pm_all(px@),
        decreases k - i))]
    while i < k {
        proof! {
            assert(0 <= blur * (2 * i + 1) <= blur * 16 && blur * (2 * i + 1) <= 2 * blur * k) by (nonlinear_arith) requires 0 <= blur, 0 <= i < k, k <= 8;
            let n = blur * (2 * i + 1);
            assert(0 <= n / k as int <= 2 * blur) by (nonlinear_arith) requires 0 <= n <= 2 * blur * k, k > 0;
        }
        let grow = if k == 1 { spread } else { spread + blur - blur * (2 * i + 1) / k };
        let s = shape(of.x0 + x - grow, of.y0 + y - grow, of.x1 + x + grow, of.y1 + y + grow, (of.r + grow).max(0));
        fill(px, w, rows, &s, hole, &ink);
        i += 1;
    }
}

/// Shadow, background, border of one label; everything is clipped to the canvas.
#[cfg_attr(verus_only, verus_spec(ensures
    final(px)@.len() == old(px)@.len(),
    pm_all(old(px)@) ==> pm_all(final(px)@),
    // without a shadow no px outside the box changes
    p.shadow is None ==> only_within(old(px)@, final(px)@, w as int, at.l as int, at.t as int, at.r as int, at.b as int),
))]
#[allow(clippy::manual_map)] // closures are not provable
pub fn draw_box(px: &mut [u32], w: usize, h: usize, at: Rect, p: &BoxPaint) {
    let (l, t) = ((at.l as i64).clamp(-FAR, FAR), (at.t as i64).clamp(-FAR, FAR));
    let (r, b) = ((at.r as i64).clamp(-FAR, FAR), (at.b as i64).clamp(-FAR, FAR));
    if w == 0 || l >= r || t >= b {
        return;
    }
    let rows = h.min(px.len() / w);
    proof! {
        assert(rows * w <= px@.len()) by (nonlinear_arith) requires rows <= px@.len() as int / w as int, w > 0;
    }
    let outer = shape(l * ONE, t * ONE, r * ONE, b * ONE, length(p.radius).max(0));
    let none = Shape { x0: 0, y0: 0, x1: 0, y1: 0, r: 0, inv: 0 };
    let grad = match p.gradient {
        Some((end, angle)) => Some(gradient(l, t, r, b, p.background, end, angle)),
        None => None,
    };
    if let Some(sh) = p.shadow {
        let opaque = alpha(p.background) == 255
            && match p.gradient {
                Some((end, _)) => alpha(end) == 255,
                None => true,
            };
        // An opaque label hides the shadow anyway: skip what is at least 1 px inside it. A translucent one must not let it through.
        let hole = if opaque { inset(&outer, ONE) } else { outer };
        draw_shadow(px, w, rows, &outer, &hole, sh);
    }
    if alpha(p.background) > 0 || grad.is_some() {
        fill(px, w, rows, &outer, &none, &Ink { color: p.background, grad });
    }
    let bw = length(p.border_width);
    if bw > 0 && alpha(p.border_color) > 0 {
        fill(px, w, rows, &outer, &inset(&outer, bw), &Ink { color: p.border_color, grad: None });
    }
}

/// Blends `color` through an 8-bit coverage mask of mw*mh whose top-left lands on (x, y).
/// A mask shorter than mw*mh paints its complete rows.
#[cfg_attr(verus_only, verus_spec(ensures
    final(px)@.len() == old(px)@.len(),
    pm_all(old(px)@) ==> pm_all(final(px)@),
    only_within(old(px)@, final(px)@, w as int, x as int, y as int, x + mw, y + mh),
))]
#[allow(clippy::too_many_arguments)]
pub fn blit_mask(px: &mut [u32], w: usize, h: usize, x: i32, y: i32, mask: &[u8], mw: usize, mh: usize, color: Argb) {
    let ca = alpha(color);
    if w == 0 || mw == 0 || ca == 0 {
        return;
    }
    let (n, mn) = (px.len(), mask.len());
    let (rows, mrows) = (h.min(n / w), mh.min(mn / mw));
    proof! {
        assert(rows * w <= n) by (nonlinear_arith) requires rows <= n as int / w as int, w > 0;
        assert(mrows * mw <= mn) by (nonlinear_arith) requires mrows <= mn as int / mw as int, mw > 0;
    }
    // First canvas column/row, first mask column/row, number of columns/rows.
    let (cx, sx) = if x >= 0 { (x as usize, 0) } else { (0, (-(x as i64)) as usize) };
    let (cy, sy) = if y >= 0 { (y as usize, 0) } else { (0, (-(y as i64)) as usize) };
    if cx >= w || sx >= mw || cy >= rows || sy >= mrows {
        return;
    }
    let (nx, ny) = ((w - cx).min(mw - sx), (rows - cy).min(mrows - sy));
    let full = premul(color, ca);
    let mut j = 0;
    #[cfg_attr(verus_only, verus_spec(invariant
        w > 0, mw > 0, ca <= 255, pm(full), n == px@.len(), mn == mask@.len(), rows * w <= n, mrows * mw <= mn,
        cx + nx <= w, sx + nx <= mw, cy + ny <= rows, sy + ny <= mrows, cx - sx == x, cy - sy == y,
        pm_all(old(px)@) ==> pm_all(px@),
        only_within(old(px)@, px@, w as int, x as int, y as int, x + mw, y + mh), mrows <= mh,
        decreases ny - j))]
    while j < ny {
        proof! {
            lemma_index(0, cy + j, w as int, rows as int, n as int);
            lemma_index(0, sy + j, mw as int, mrows as int, mn as int);
        }
        let (to, from) = ((cy + j) * w + cx, (sy + j) * mw + sx);
        let mut i = 0;
        #[cfg_attr(verus_only, verus_spec(invariant
            ca <= 255, pm(full), n == px@.len(), mn == mask@.len(), rows * w <= n, j < ny,
            cx + nx <= w, sx + nx <= mw, cy + ny <= rows, sy + ny <= mrows, cx - sx == x, cy - sy == y,
            to == (cy + j) * w + cx, to + nx <= n, from + nx <= mn,
            pm_all(old(px)@) ==> pm_all(px@),
            only_within(old(px)@, px@, w as int, x as int, y as int, x + mw, y + mh), mrows <= mh,
            decreases nx - i))]
        while i < nx {
            let cov = mask[from + i] as u32;
            if cov > 0 {
                proof! { lemma_index(cx + i, cy + j, w as int, rows as int, n as int); lemma_m255(cov as int, cov as int, ca as int); }
                let s = if cov == 255 { full } else { premul(color, (cov * ca + 127) / 255) };
                px[to + i] = over(s, px[to + i]);
            }
            i += 1;
        }
        j += 1;
    }
}
