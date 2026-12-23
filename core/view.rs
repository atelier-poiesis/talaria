//! Layout and painting of all labels of one activation, given glyph masks supplied by the app.
use crate::geom::{Rect, Size};
use crate::grid::cell;
use crate::input::Input;
use crate::labels::Labels;
use crate::place::place;
#[cfg(verus_only)]
use crate::raster::pm_all;
use crate::raster::{blit_mask, clear, draw_box, BoxPaint};
use crate::style::{Align, Argb, LineHeight, Style, Transform, TypedStyle};
#[cfg(verus_only)]
use vstd::prelude::*;

/// Transparent columns left and right of each glyph mask (overhang of bold/italic).
#[cfg_attr(verus_only, verus_verify)]
pub const PAD: usize = 2;

/// One glyph per alphabet index (already text-transformed by the app via `glyph_char`).
/// masks[k] is (adv[k] + 2*PAD) x cell_h coverage bytes, glyph origin at x = PAD.
#[cfg_attr(verus_only, verus_verify)]
pub struct Glyphs {
    pub cell_h: i32,
    pub adv: Vec<i32>,
    pub masks: Vec<Vec<u8>>,
}

/// Layout arithmetic is exact in 1/96000 px: milli-px times dpi.
const UNIT: i64 = 96_000;
/// Limits for untrusted input: milli-px, glyph px, px on the canvas, letters per label.
const MILLI: i64 = 10_000_000;
const GLYPH: i64 = 100_000;
const FAR: i64 = 0x10_0000;
const LETTERS: usize = 64;
/// No scaled length exceeds this (MILLI at 960 dpi).
#[cfg(verus_only)]
const LONG: i64 = 9_600_000_000;

/// The style lengths layout and painting share, scaled to the monitor.
#[cfg_attr(verus_only, verus_verify)]
struct Metrics {
    border: i64,
    pad_t: i64,
    pad_r: i64,
    pad_b: i64,
    pad_l: i64,
    min_w: i64,
    spacing: i64,
    /// Height of the line box and of a glyph in whole px.
    line: i64,
    cell: i64,
}

#[cfg(verus_only)]
verus! {

spec fn long(v: int) -> bool { -LONG <= v <= LONG }

spec fn metrics_ok(m: Metrics) -> bool {
    0 <= m.border <= LONG && long(m.pad_t as int) && long(m.pad_r as int) && long(m.pad_b as int) && long(m.pad_l as int)
    && long(m.min_w as int) && long(m.spacing as int) && 0 <= m.line <= 0x1_0000_0000 && 0 <= m.cell <= GLYPH
}

}

/// n / d to the nearest integer, halves to the even one.
#[cfg_attr(verus_only, verus_spec(r => requires 0 < d <= 0x1000_0000, -0x4000_0000_0000_0000 <= n <= 0x4000_0000_0000_0000,
    ensures -d <= 2 * (r * d - n) <= d, 2 * (r * d - n) == d || 2 * (r * d - n) == -d ==> r % 2 == 0, n >= 0 ==> r >= 0, n <= 0 ==> r <= 0))]
fn round_div(n: i64, d: i64) -> i64 {
    let m = if n < 0 { -n } else { n };
    let (q, rest) = (m / d, m % d);
    proof! { vstd::arithmetic::div_mod::lemma_fundamental_div_mod(m as int, d as int); }
    let up = 2 * rest > d || (2 * rest == d && q % 2 == 1);
    proof! {
        assert(q <= m) by (nonlinear_arith) requires m == d * q + rest, d >= 1, rest >= 0, q >= 0;
        assert((q + 1) * d == d * q + d && q * d == d * q) by (nonlinear_arith);
        assert((-q) * d == -(d * q) && (-(q + 1)) * d == -(d * q + d)) by (nonlinear_arith);
    }
    let q = if up { q + 1 } else { q };
    if n < 0 {
        -q
    } else {
        q
    }
}

#[cfg_attr(verus_only, verus_spec(r => ensures 24 <= r <= 960, 24 <= dpi <= 960 ==> r == dpi))]
fn sane_dpi(dpi: u32) -> i64 {
    dpi.clamp(24, 960) as i64
}

/// A CSS length in milli-px, scaled.
#[cfg_attr(verus_only, verus_spec(r => requires 24 <= dpi <= 960, ensures long(r as int), v >= 0 ==> r >= 0))]
fn scaled(v: i32, dpi: i64) -> i64 {
    let v = (v as i64).clamp(-MILLI, MILLI);
    proof! { assert(-LONG <= v * dpi <= LONG && (v >= 0 ==> v * dpi >= 0)) by (nonlinear_arith) requires -MILLI <= v <= MILLI, 24 <= dpi <= 960; }
    v * dpi
}

/// A scaled length in the 1/256 px of the rasteriser.
#[cfg_attr(verus_only, verus_spec(requires long(v as int)))]
fn fine(v: i64) -> i32 {
    round_div(v, UNIT / 256) as i32
}

/// The font size, scaled; at least 6 px.
#[cfg_attr(verus_only, verus_spec(r => requires 24 <= dpi <= 960, ensures 6 * UNIT <= r <= LONG))]
fn font_size(st: &Style, dpi: i64) -> i64 {
    scaled(st.font_size, dpi).max(6 * UNIT)
}

#[cfg_attr(verus_only, verus_spec(m => requires 24 <= dpi <= 960, ensures metrics_ok(m)))]
fn metrics(st: &Style, cell_h: i32, dpi: i64) -> Metrics {
    let cell = (cell_h as i64).clamp(0, GLYPH);
    let line = match st.line_height {
        LineHeight::Px(v) if v > 0 => round_div(scaled(v, dpi), UNIT),
        LineHeight::Mul(m) if m > 0 => {
            let (size, m) = (font_size(st, dpi), (m as i64).min(MILLI));
            proof! { assert(0 <= size * m <= LONG * MILLI) by (nonlinear_arith) requires 0 <= size <= LONG, 0 <= m <= MILLI; }
            round_div(size * m / 1000, UNIT)
        }
        _ => cell,
    };
    Metrics {
        border: scaled(st.border_width, dpi).max(0),
        pad_t: scaled(st.pad_t, dpi),
        pad_r: scaled(st.pad_r, dpi),
        pad_b: scaled(st.pad_b, dpi),
        pad_l: scaled(st.pad_l, dpi),
        min_w: scaled(st.min_width, dpi),
        spacing: scaled(st.letter_spacing, dpi),
        line,
        cell,
    }
}

/// Advance width of glyph k in px; 0 when there is none.
#[cfg_attr(verus_only, verus_spec(r => ensures 0 <= r <= GLYPH))]
fn advance(g: &Glyphs, k: usize) -> i64 {
    match g.adv.get(k) {
        Some(&a) => (a as i64).clamp(0, GLYPH),
        None => 0,
    }
}

/// Width of the text of label i, scaled.
#[cfg_attr(verus_only, verus_spec(r => requires long(spacing as int), ensures -0x400_0000_0000 <= r <= 0x400_0000_0000))]
fn text_width(labels: &Labels, i: usize, g: &Glyphs, spacing: i64) -> i64 {
    let n = labels.len().min(LETTERS);
    let mut w = 0i64;
    #[cfg_attr(verus_only, verus_spec(invariant n <= LETTERS, long(spacing as int), -pos * 0x5_0000_0000 <= w <= pos * 0x5_0000_0000))]
    for pos in 0..n {
        w += advance(g, labels.digit(i, pos)) * UNIT + spacing;
    }
    w
}

/// The whole px needed for a scaled length.
#[cfg_attr(verus_only, verus_spec(r => ensures 0 <= r <= FAR))]
fn px_ceil(v: i64) -> i32 {
    if v <= 0 {
        0
    } else {
        ((v - 1) / UNIT + 1).min(FAR) as i32
    }
}

/// `c` with its alpha multiplied by num/den.
#[cfg_attr(verus_only, verus_spec(requires 0 <= num <= den, 0 < den <= 1_000_000))]
fn fade(c: Argb, num: i64, den: i64) -> Argb {
    let a = (c >> 24) as i64;
    proof! {
        assert(c >> 24 <= 255) by (bit_vector);
        assert(0 <= a * num <= a * den && a * den <= 255 * den) by (nonlinear_arith) requires 0 <= a <= 255, 0 <= num <= den;
    }
    let a = round_div(a * num, den);
    (a.min(255) as u32) << 24 | c & 0xff_ffff
}

/// The character to rasterise for alphabet letter `c` under the style's text-transform.
#[cfg_attr(verus_only, verus_spec(r => ensures
    st.transform is None ==> r == c,
    st.transform is Upper ==> r == if 97 <= c <= 122 { (c - 32) as u8 } else { c },
    st.transform is Lower ==> r == if 65 <= c <= 90 { (c + 32) as u8 } else { c }))]
pub fn glyph_char(c: u8, st: &Style) -> u8 {
    match (st.transform, c) {
        (Transform::Upper, b'a'..=b'z') => c - 32,
        (Transform::Lower, b'A'..=b'Z') => c + 32,
        _ => c,
    }
}

/// Font height in device px for CreateFont (>= 6).
#[cfg_attr(verus_only, verus_spec(r => ensures 6 <= r <= 100_000))]
pub fn font_px(st: &Style, dpi: u32) -> i32 {
    round_div(font_size(st, sane_dpi(dpi)), UNIT) as i32
}

/// Whether the typed letters need their own (different weight) glyph set, and whether that one is bold.
#[cfg_attr(verus_only, verus_spec(r => ensures r == match ty.weight { Some(w) => w >= 600, None => st.weight >= 600 }))]
pub fn typed_bold(st: &Style, ty: &TypedStyle) -> bool {
    match ty.weight {
        Some(w) => w >= 600,
        None => st.weight >= 600,
    }
}

/// Label boxes in screen coordinates, one per hint rect.
#[cfg_attr(verus_only, verus_spec(r => ensures r@.len() == rects@.len()))]
pub fn layout(rects: &[Rect], labels: &Labels, st: &Style, g: &Glyphs, dpi: u32, canvas: Rect) -> Vec<Rect> {
    let m = metrics(st, g.cell_h, sane_dpi(dpi));
    let h = px_ceil(m.line * UNIT + m.pad_t + m.pad_b + 2 * m.border);
    let mut sizes: Vec<Size> = Vec::with_capacity(rects.len());
    #[cfg_attr(verus_only, verus_spec(invariant metrics_ok(m), sizes@.len() == i))]
    for i in 0..rects.len() {
        let content = text_width(labels, i, g, m.spacing).max(m.min_w);
        sizes.push(Size { w: px_ceil(content + m.pad_l + m.pad_r + 2 * m.border), h });
    }
    place(rects, &sizes, st.shift_x, st.shift_y, dpi, canvas)
}

/// How the typed and the remaining letters look.
#[cfg_attr(verus_only, verus_verify)]
struct Text<'a> {
    g: &'a Glyphs,
    g_typed: &'a Glyphs,
    color: Argb,
    typed_color: Argb,
    typed: usize,
    align: Align,
}

/// The letters of label i in its box, whose corner is at (l, t) on the canvas and which is `width` px wide.
#[cfg_attr(verus_only, verus_spec(requires metrics_ok(*m), -FAR <= l <= FAR, -FAR <= t <= FAR, 0 <= width <= 2 * FAR,
    ensures final(px)@.len() == old(px)@.len(), pm_all(old(px)@) ==> pm_all(final(px)@)))]
#[allow(clippy::too_many_arguments)]
fn draw_text(px: &mut [u32], w: usize, h: usize, l: i64, t: i64, width: i64, labels: &Labels, i: usize, m: &Metrics, tx: &Text) {
    // Positions are doubled so that centring stays exact; every letter starts on a whole px.
    let free = width * UNIT - 2 * m.border - m.pad_l - m.pad_r - text_width(labels, i, tx.g, m.spacing);
    let mut x = 2 * (l * UNIT + m.border + m.pad_l)
        + match tx.align {
            Align::Left => 0,
            Align::Center => free,
            Align::Right => 2 * free,
        };
    let y = round_div(2 * (t * UNIT + m.border + m.pad_t) + (m.line - m.cell) * UNIT, 2 * UNIT);
    let n = labels.len().min(LETTERS);
    #[cfg_attr(verus_only, verus_spec(invariant
        n <= LETTERS, metrics_ok(*m), -0x1000_0000_0000 - pos * 0xa_0000_0000 <= x <= 0x1000_0000_0000 + pos * 0xa_0000_0000,
        px@.len() == old(px)@.len(), pm_all(old(px)@) ==> pm_all(px@)))]
    for pos in 0..n {
        let k = labels.digit(i, pos);
        let (g, color) = if pos < tx.typed { (tx.g_typed, tx.typed_color) } else { (tx.g, tx.color) };
        if let Some(mask) = g.masks.get(k) {
            let left = round_div(x, 2 * UNIT) - PAD as i64;
            blit_mask(px, w, h, left as i32, y as i32, mask, advance(g, k) as usize + 2 * PAD, m.cell as usize, color);
        }
        x += 2 * (advance(tx.g, k) * UNIT + m.spacing);
    }
}

/// The box of a label style, scaled; colours carry the label's opacity.
#[cfg_attr(verus_only, verus_spec(requires metrics_ok(*m), 24 <= dpi <= 960))]
#[allow(clippy::manual_map)] // closures are not provable
fn box_paint(st: &Style, m: &Metrics, dpi: i64) -> BoxPaint {
    let op = st.opacity.clamp(0, 1000) as i64;
    BoxPaint {
        background: fade(st.background, op, 1000),
        gradient: match st.gradient {
            Some(gr) => Some((fade(gr.end, op, 1000), gr.angle)),
            None => None,
        },
        border_width: fine(m.border),
        border_color: fade(st.border_color, op, 1000),
        radius: fine(scaled(st.radius, dpi)),
        shadow: match st.shadow {
            Some(s) => Some((
                fine(scaled(s.x, dpi)),
                fine(scaled(s.y, dpi)),
                fine(scaled(s.blur, dpi)),
                fine(scaled(s.spread, dpi)),
                fade(s.color, op, 1000),
            )),
            None => None,
        },
    }
}

/// Paints the overlay background and every matching label. A transparent overlay paints no background, so the caller passes a cleared
/// canvas (this saves touching every pixel twice). `origin` = screen position of the canvas; px is w*h.
/// `g_typed` = glyphs for already typed letters (may be the same as `g`).
#[cfg_attr(verus_only, verus_spec(ensures final(px)@.len() == old(px)@.len(),
    overlay >> 24 != 0 || pm_all(old(px)@) ==> pm_all(final(px)@)))]
#[allow(clippy::too_many_arguments)]
pub fn paint(
    px: &mut [u32],
    w: usize,
    h: usize,
    origin_x: i32,
    origin_y: i32,
    boxes: &[Rect],
    input: &Input,
    st: &Style,
    ty: &TypedStyle,
    g: &Glyphs,
    g_typed: &Glyphs,
    dpi: u32,
    overlay: Argb,
) {
    if overlay >> 24 != 0 {
        clear(px, overlay);
    }
    let dpi = sane_dpi(dpi);
    let m = metrics(st, g.cell_h, dpi);
    let op = st.opacity.clamp(0, 1000) as i64;
    let typed_op = ty.opacity.clamp(0, 1000) as i64;
    proof! { assert(0 <= op * typed_op <= 1_000_000) by (nonlinear_arith) requires 0 <= op <= 1000, 0 <= typed_op <= 1000; }
    let look = box_paint(st, &m, dpi);
    let typed_color = match ty.color {
        Some(c) => c,
        None => st.color,
    };
    let text = Text {
        g,
        g_typed,
        color: fade(st.color, op, 1000),
        typed_color: fade(typed_color, op * typed_op, 1_000_000),
        typed: input.typed_len(),
        align: st.align,
    };
    let (first, end) = input.matching();
    let mut i = end.min(boxes.len());
    // back to front: the first (top-left) labels end on top
    #[cfg_attr(verus_only, verus_spec(invariant
        i <= boxes@.len(), metrics_ok(m), px@.len() == old(px)@.len(), overlay >> 24 != 0 || pm_all(old(px)@) ==> pm_all(px@), decreases i))]
    while i > first {
        i -= 1;
        let b = boxes[i];
        let l = (b.l as i64 - origin_x as i64).clamp(-FAR, FAR);
        let t = (b.t as i64 - origin_y as i64).clamp(-FAR, FAR);
        let r = (b.r as i64 - origin_x as i64).clamp(-FAR, FAR);
        let b = (b.b as i64 - origin_y as i64).clamp(-FAR, FAR);
        if r <= l || b <= t || r < 0 || b < 0 || (l > 0 && l as usize > w) || (t > 0 && t as usize > h) {
            continue;
        }
        draw_box(px, w, h, Rect { l: l as i32, t: t as i32, r: r as i32, b: b as i32 }, &look);
        draw_text(px, w, h, l, t, r - l, input.labels(), i, &m, &text);
    }
}

// ---------------------------------------------------------------- grid mode

/// 4/5 of UNIT: how much of a cell its label may take up.
const CELL_SHARE: i64 = 76_800;

/// Thickness of the grid's lines in whole px; a visible line has at least one.
#[cfg_attr(verus_only, verus_spec(r => ensures 0 <= r <= 1000))]
pub fn grid_line(grid: &Style, dpi: u32) -> i32 {
    if grid.border_width <= 0 || grid.border_color >> 24 == 0 {
        return 0;
    }
    round_div(scaled(grid.border_width, sane_dpi(dpi)), UNIT).clamp(1, 1000) as i32
}

/// The DPI at which a cell's letter is drawn: the monitor's, or less so that the label takes up at most 4/5 of a cell of the area.
/// None = the cells are too small for a legible letter.
#[cfg_attr(verus_only, verus_spec(r => ensures r matches Some(d) ==> 24 <= d <= 960))]
pub fn grid_label_dpi(st: &Style, area: &Rect, dpi: u32) -> Option<u32> {
    let dpi = sane_dpi(dpi);
    let c = cell(area, 4);
    let (w, h) = ((c.r as i64 - c.l as i64).min(FAR), (c.b as i64 - c.t as i64).min(FAR));
    // the label's size in milli-px; the font's own line height is not known here, but close to 5/4
    let font = (st.font_size as i64).clamp(6000, MILLI);
    let line = match st.line_height {
        LineHeight::Px(v) if v > 0 => (v as i64).min(MILLI),
        LineHeight::Mul(m) if m > 0 => {
            let m = (m as i64).min(MILLI);
            proof! { assert(0 <= font * m <= MILLI * MILLI) by (nonlinear_arith) requires 0 <= font <= MILLI, 0 <= m <= MILLI; }
            font * m / 1000
        }
        _ => font * 5 / 4,
    };
    let border = 2 * (st.border_width as i64).clamp(0, MILLI);
    let need_w = font.max(st.min_width as i64) + st.pad_l as i64 + st.pad_r as i64 + border;
    let need_h = line.max(font) + st.pad_t as i64 + st.pad_b as i64 + border;
    let fits = (w * CELL_SHARE / need_w.max(1)).min(h * CELL_SHARE / need_h.max(1));
    if fits >= dpi {
        return Some(dpi as u32);
    }
    if fits < 24 {
        return None;
    }
    proof! { assert(0 <= font * fits <= MILLI * 960) by (nonlinear_arith) requires 0 <= font <= MILLI, 0 <= fits <= 960; }
    if font * fits < 6 * UNIT {
        return None;
    }
    Some(fits as u32)
}

/// A rectangle in one colour.
#[cfg_attr(verus_only, verus_spec(ensures final(px)@.len() == old(px)@.len(), pm_all(old(px)@) ==> pm_all(final(px)@)))]
fn bar(px: &mut [u32], w: usize, h: usize, at: Rect, background: Argb) {
    let look = BoxPaint { background, gradient: None, border_width: 0, border_color: 0, radius: 0, shadow: None };
    draw_box(px, w, h, at, &look);
}

/// The letter of a cell in a box of the style `look`, centred in the cell. All boxes are `width` px wide.
#[cfg_attr(verus_only, verus_spec(
    requires metrics_ok(*m), 0 <= width <= FAR,
        -FAR <= c.l <= FAR, -FAR <= c.t <= FAR, -FAR <= c.r <= FAR, -FAR <= c.b <= FAR,
    ensures final(px)@.len() == old(px)@.len(), pm_all(old(px)@) ==> pm_all(final(px)@),
))]
#[allow(clippy::too_many_arguments)]
fn draw_key(px: &mut [u32], w: usize, h: usize, c: &Rect, width: i64, m: &Metrics, look: &BoxPaint, g: &Glyphs, k: usize, color: Argb) {
    let height = px_ceil(m.line * UNIT + m.pad_t + m.pad_b + 2 * m.border) as i64;
    let l = c.l as i64 + (c.r as i64 - c.l as i64 - width) / 2;
    let t = c.t as i64 + (c.b as i64 - c.t as i64 - height) / 2;
    draw_box(px, w, h, Rect { l: l as i32, t: t as i32, r: (l + width) as i32, b: (t + height) as i32 }, look);
    if let Some(mask) = g.masks.get(k) {
        let adv = advance(g, k);
        let x = round_div(2 * l * UNIT + width * UNIT + m.pad_l - m.pad_r - adv * UNIT, 2 * UNIT) - PAD as i64;
        let y = round_div(2 * (t * UNIT + m.border + m.pad_t) + (m.line - m.cell) * UNIT, 2 * UNIT);
        blit_mask(px, w, h, x as i32, y as i32, mask, adv as usize + 2 * PAD, m.cell as usize, color);
    }
}

/// Paints the grid over `area` (screen coordinates): the fill, the two lines each way, a frame just outside the area, so that it never
/// hides the target, and the letters. `labels` = glyphs of `grid::LETTERS` and the DPI from `grid_label_dpi`; None = no letters.
/// The caller passes a canvas that is clear where the last grid was; `origin` = its screen position, px is w*h.
#[cfg_attr(verus_only, verus_spec(ensures final(px)@.len() == old(px)@.len(), pm_all(old(px)@) ==> pm_all(final(px)@)))]
#[allow(clippy::too_many_arguments, clippy::manual_map)] // closures are not provable
pub fn paint_grid(
    px: &mut [u32],
    w: usize,
    h: usize,
    origin_x: i32,
    origin_y: i32,
    area: &Rect,
    grid: &Style,
    dpi: u32,
    st: &Style,
    labels: Option<(&Glyphs, u32)>,
) {
    let l = (area.l as i64 - origin_x as i64).clamp(-FAR, FAR) as i32;
    let t = (area.t as i64 - origin_y as i64).clamp(-FAR, FAR) as i32;
    let r = (area.r as i64 - origin_x as i64).clamp(-FAR, FAR) as i32;
    let b = (area.b as i64 - origin_y as i64).clamp(-FAR, FAR) as i32;
    if r <= l || b <= t {
        return;
    }
    let at = Rect { l, t, r, b };
    let gradient = match grid.gradient {
        Some(gr) => Some((gr.end, gr.angle)),
        None => None,
    };
    let fill = BoxPaint { background: grid.background, gradient, border_width: 0, border_color: 0, radius: 0, shadow: None };
    draw_box(px, w, h, at, &fill);

    let line = grid_line(grid, dpi);
    let color = grid.border_color;
    if line > 0 {
        let frame = BoxPaint { background: 0, gradient: None, border_width: line * 256, border_color: color, radius: 0, shadow: None };
        draw_box(px, w, h, Rect { l: l - line, t: t - line, r: r + line, b: b + line }, &frame);
        let mid = cell(&at, 4);
        // lines that would fill most of a cell are left out
        let (upright, level) = (mid.r - mid.l >= 3 * line, mid.b - mid.t >= 3 * line);
        let (x1, x2) = (mid.l - line / 2, mid.r - line / 2);
        if upright {
            bar(px, w, h, Rect { l: x1, t, r: x1 + line, b }, color);
            bar(px, w, h, Rect { l: x2, t, r: x2 + line, b }, color);
        }
        if level {
            // in pieces, because a translucent colour would show the crossings
            let gap = if upright { line } else { 0 };
            let (y1, y2) = (mid.t - line / 2, mid.b - line / 2);
            bar(px, w, h, Rect { l, t: y1, r: x1, b: y1 + line }, color);
            bar(px, w, h, Rect { l: x1 + gap, t: y1, r: x2, b: y1 + line }, color);
            bar(px, w, h, Rect { l: x2 + gap, t: y1, r, b: y1 + line }, color);
            bar(px, w, h, Rect { l, t: y2, r: x1, b: y2 + line }, color);
            bar(px, w, h, Rect { l: x1 + gap, t: y2, r: x2, b: y2 + line }, color);
            bar(px, w, h, Rect { l: x2 + gap, t: y2, r, b: y2 + line }, color);
        }
    }

    if let Some((g, dpi)) = labels {
        let dpi = sane_dpi(dpi);
        let m = metrics(st, g.cell_h, dpi);
        let look = box_paint(st, &m, dpi);
        let color = fade(st.color, st.opacity.clamp(0, 1000) as i64, 1000);
        let mut widest = 0i64;
        #[cfg_attr(verus_only, verus_spec(invariant 0 <= widest <= GLYPH))]
        for k in 0..9 {
            widest = widest.max(advance(g, k));
        }
        let width = px_ceil((widest * UNIT).max(m.min_w) + m.pad_l + m.pad_r + 2 * m.border) as i64;
        #[cfg_attr(verus_only, verus_spec(invariant
            metrics_ok(m), 0 <= width <= FAR, at.l <= at.r && at.t <= at.b,
            -FAR <= at.l, -FAR <= at.t, at.r <= FAR, at.b <= FAR,
            px@.len() == old(px)@.len(), pm_all(old(px)@) ==> pm_all(px@)))]
        for k in 0..9 {
            draw_key(px, w, h, &cell(&at, k), width, &m, &look, g, k, color);
        }
    }
}
