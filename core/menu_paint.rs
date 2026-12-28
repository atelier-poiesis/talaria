//! The look of the popup menu: dark or light panel with a soft shadow, hover and keyboard highlight,
//! line icons, text from glyph masks supplied by the app.
#![allow(clippy::manual_range_contains, clippy::needless_range_loop, clippy::too_many_arguments)]
use crate::config::Theme;
use crate::geom::Rect;
use crate::menu::{scaled, selectable, Icon, Item, Kind, Layout, BLUR, DROP};
#[cfg(verus_only)]
use crate::raster::pm_all;
use crate::raster::{blit_mask, clear, draw_box, BoxPaint};
use crate::view::{Glyphs, PAD};
#[cfg(verus_only)]
use vstd::prelude::*;

/// The colours of the menu (ARGB).
#[cfg_attr(verus_only, verus_verify)]
#[derive(Clone, Copy)]
pub struct Palette {
    pub panel: u32,
    pub text: u32,
    /// The accel texts.
    pub secondary: u32,
    /// The keyboard outline.
    pub accent: u32,
    /// The check mark.
    pub check: u32,
    /// Separators and the panel's border.
    pub line: u32,
    pub hover: u32,
    /// The highlight under the top border.
    pub glint: u32,
    /// Alpha of the shadow.
    pub shadow: u8,
}

/// Lines and hover are the text colour at 14% and 10%; the glint is white at 6%; the shadow is at 50%.
#[cfg_attr(verus_only, verus_verify)]
pub const DARK: Palette = Palette {
    panel: 0xFF1C_2021,
    text: 0xFFE8_E0D0,
    secondary: 0xFFBF_AF95,
    accent: 0xFFF9_3F2D,
    check: 0xFFF9_3F2D,
    line: 0x24E8_E0D0,
    hover: 0x1AE8_E0D0,
    glint: 0x0FFF_FFFF,
    shadow: 128,
};

/// A darker red for the check mark, which is thin; a weaker shadow.
#[cfg_attr(verus_only, verus_verify)]
pub const LIGHT: Palette = Palette {
    panel: 0xFFF4_F5F2,
    text: 0xFF1C_2021,
    secondary: 0xFF5F_676A,
    accent: 0xFFF9_3F2D,
    check: 0xFFD9_2B1A,
    line: 0x241C_2021,
    hover: 0x141C_2021,
    glint: 0x99FF_FFFF,
    shadow: 72,
};

#[cfg_attr(verus_only, verus_verify)]
pub fn palette(theme: Theme) -> Palette {
    match theme {
        Theme::Dark => DARK,
        Theme::Light => LIGHT,
    }
}

/// Alpha of disabled rows (38%).
#[cfg_attr(verus_only, verus_verify)]
const DIMMED: u32 = 97;

/// Row padding left and right, icon size, gap after the icon, smallest gap before the accel text (px at 96 DPI).
#[cfg_attr(verus_only, verus_verify)]
const LEFT: i32 = 16;
#[cfg_attr(verus_only, verus_verify)]
const RIGHT: i32 = 14;
#[cfg_attr(verus_only, verus_verify)]
const ICON: i32 = 16;
#[cfg_attr(verus_only, verus_verify)]
const GAP: i32 = 12;
#[cfg_attr(verus_only, verus_verify)]
const ACCEL_GAP: i32 = 24;

/// Font sizes in px at 96 DPI: labels, secondary text, header (bold).
#[cfg_attr(verus_only, verus_verify)]
pub const FONT: i32 = 13;
#[cfg_attr(verus_only, verus_verify)]
pub const SMALL_FONT: i32 = 12;

/// The first character of the glyph sets; glyph k is character FIRST_CHAR + k.
#[cfg_attr(verus_only, verus_verify)]
pub const FIRST_CHAR: u8 = 32;
#[cfg_attr(verus_only, verus_verify)]
pub const LAST_CHAR: u8 = 126;

/// Glyphs of FIRST_CHAR..=LAST_CHAR: labels, secondary text, header.
#[cfg_attr(verus_only, verus_verify)]
pub struct Fonts<'a> {
    pub text: &'a Glyphs,
    pub small: &'a Glyphs,
    pub bold: &'a Glyphs,
}

/// Longest text drawn, in characters, and widest text measured, in px.
#[cfg_attr(verus_only, verus_verify)]
const CHARS: usize = 128;
#[cfg_attr(verus_only, verus_verify)]
pub const WIDE: i32 = 4096;

#[cfg_attr(verus_only, verus_spec(r => ensures r <= 94 || r == usize::MAX))]
fn glyph(c: u8) -> usize {
    if c >= FIRST_CHAR && c <= LAST_CHAR {
        (c - FIRST_CHAR) as usize
    } else {
        usize::MAX
    }
}

#[cfg_attr(verus_only, verus_spec(r => ensures 0 <= r <= 256))]
fn advance(g: &Glyphs, c: u8) -> i32 {
    let k = glyph(c);
    if k < g.adv.len() {
        g.adv[k].clamp(0, 256)
    } else {
        0
    }
}

/// Width of a text in px.
#[cfg_attr(verus_only, verus_spec(r => ensures 0 <= r <= WIDE))]
pub fn width(g: &Glyphs, text: &[u8]) -> i32 {
    let n = if text.len() <= CHARS { text.len() } else { CHARS };
    let mut w = 0i32;
    let mut i = 0;
    #[cfg_attr(verus_only, verus_spec(invariant i <= n, n <= text@.len(), 0 <= w <= WIDE, decreases n - i))]
    while i < n {
        w = (w + advance(g, text[i])).min(WIDE);
        i += 1;
    }
    w
}

/// Width the widest row needs (without the panel's border).
#[cfg_attr(verus_only, verus_spec(r => ensures 0 <= r))]
pub fn content_width(items: &[Item], f: &Fonts, dpi: u32) -> i32 {
    let edges = scaled(LEFT, dpi) + scaled(RIGHT, dpi);
    let icon = scaled(ICON, dpi) + scaled(GAP, dpi);
    let gap = scaled(ACCEL_GAP, dpi);
    let mut widest = 0i32;
    let mut i = 0;
    #[cfg_attr(verus_only, verus_spec(invariant
        i <= items@.len(), 0 <= edges <= 20_000, 0 <= icon <= 20_000, 0 <= gap <= 10_000, 0 <= widest <= 100_000,
        decreases items@.len() - i))]
    while i < items.len() {
        let it = &items[i];
        let (lead, g) = match it.kind {
            Kind::Header => (0, f.bold),
            _ => (icon, f.text),
        };
        let accel = if it.accel.is_empty() { 0 } else { gap + width(f.small, it.accel.as_slice()) };
        let need = edges + lead + width(g, it.label.as_slice()) + accel;
        if need > widest {
            widest = need;
        }
        i += 1;
    }
    widest
}

/// Text with its left edge at x, centred on the line between `top` and `bottom`.
#[cfg_attr(verus_only, verus_spec(requires -0x200_0000 <= x <= 0x200_0000, -0x100_0000 <= top <= 0x100_0000, -0x100_0000 <= bottom <= 0x100_0000,
    ensures final(px)@.len() == old(px)@.len(), pm_all(old(px)@) ==> pm_all(final(px)@)))]
fn draw_text(px: &mut [u32], w: usize, h: usize, x: i32, top: i32, bottom: i32, g: &Glyphs, text: &[u8], color: u32) {
    let cell = g.cell_h.clamp(0, 512);
    let y = top + (bottom - top - cell) / 2;
    let n = if text.len() <= CHARS { text.len() } else { CHARS };
    let mut left = x - PAD as i32;
    let mut i = 0;
    #[cfg_attr(verus_only, verus_spec(invariant
        i <= n, n <= text@.len(), n <= CHARS, 0 <= cell <= 512, -0x200_0002 <= left <= 0x200_0000 + i * 256,
        px@.len() == old(px)@.len(), pm_all(old(px)@) ==> pm_all(px@),
        decreases n - i))]
    while i < n {
        let k = glyph(text[i]);
        let adv = advance(g, text[i]);
        if k < g.masks.len() {
            blit_mask(px, w, h, left, y, g.masks[k].as_slice(), adv as usize + 2 * PAD, cell as usize, color);
        }
        left += adv;
        i += 1;
    }
}

// ---- icons ----

/// Strokes of an icon on a 24x24 grid: x0, y0, x1, y1.
#[cfg_attr(verus_only, verus_spec(r => ensures true))]
fn strokes(icon: Icon) -> &'static [[u8; 4]] {
    match icon {
        Icon::None => &[],
        Icon::Pause => &[[8, 6, 8, 18], [16, 6, 16, 18]],
        Icon::Play => &[[8, 5, 19, 12], [19, 12, 8, 19], [8, 19, 8, 5]],
        Icon::Check => &[[5, 12, 10, 17], [10, 17, 19, 7]],
        // two sliders
        Icon::Config => &[[4, 8, 20, 8], [4, 16, 20, 16], [15, 5, 15, 11], [9, 13, 9, 19]],
        // </>
        Icon::Style => &[[8, 7, 3, 12], [3, 12, 8, 17], [16, 7, 21, 12], [21, 12, 16, 17], [14, 5, 10, 19]],
        // three quarters of a circle with an arrow head
        Icon::Reload => &[
            [19, 14, 16, 18],
            [16, 18, 12, 19],
            [12, 19, 7, 17],
            [7, 17, 5, 12],
            [5, 12, 7, 7],
            [7, 7, 12, 5],
            [12, 5, 16, 6],
            [16, 6, 19, 9],
            [19, 4, 19, 9],
            [19, 9, 14, 9],
        ],
        // door with an arrow out
        Icon::Exit => &[[10, 4, 4, 4], [4, 4, 4, 20], [4, 20, 10, 20], [10, 12, 21, 12], [17, 8, 21, 12], [21, 12, 17, 16]],
    }
}

/// Is the point within `r` of the stroke? All in the same units.
#[cfg_attr(verus_only, verus_spec(requires 0 <= px <= 40_000, 0 <= py <= 40_000, 0 <= ax <= 40_000, 0 <= ay <= 40_000,
    0 <= bx <= 40_000, 0 <= by <= 40_000, 0 <= r <= 10_000))]
fn near(px: i64, py: i64, ax: i64, ay: i64, bx: i64, by: i64, r: i64) -> bool {
    let (dx, dy, x, y) = (bx - ax, by - ay, px - ax, py - ay);
    proof! {
        assert(-1_600_000_000 <= x * dx <= 1_600_000_000 && -1_600_000_000 <= y * dy <= 1_600_000_000) by (nonlinear_arith)
            requires -40_000 <= x <= 40_000, -40_000 <= y <= 40_000, -40_000 <= dx <= 40_000, -40_000 <= dy <= 40_000;
        assert(0 <= dx * dx <= 1_600_000_000 && 0 <= dy * dy <= 1_600_000_000) by (nonlinear_arith)
            requires -40_000 <= dx <= 40_000, -40_000 <= dy <= 40_000;
        assert(0 <= x * x <= 1_600_000_000 && 0 <= y * y <= 1_600_000_000) by (nonlinear_arith)
            requires -40_000 <= x <= 40_000, -40_000 <= y <= 40_000;
        assert(0 <= r * r <= 100_000_000) by (nonlinear_arith) requires 0 <= r <= 10_000;
    }
    let (t, len) = (x * dx + y * dy, dx * dx + dy * dy);
    if t <= 0 {
        return x * x + y * y <= r * r;
    }
    if t >= len {
        let (u, v) = (px - bx, py - by);
        proof! {
            assert(0 <= u * u <= 1_600_000_000 && 0 <= v * v <= 1_600_000_000) by (nonlinear_arith)
                requires -40_000 <= u <= 40_000, -40_000 <= v <= 40_000;
        }
        return u * u + v * v <= r * r;
    }
    proof! {
        assert(-1_600_000_000 <= x * dy <= 1_600_000_000 && -1_600_000_000 <= y * dx <= 1_600_000_000) by (nonlinear_arith)
            requires -40_000 <= x <= 40_000, -40_000 <= y <= 40_000, -40_000 <= dx <= 40_000, -40_000 <= dy <= 40_000;
    }
    let cross = (x * dy - y * dx) as i128;
    proof! {
        assert(0 <= cross * cross <= 10_240_000_000_000_000_000) by (nonlinear_arith) requires -3_200_000_000 <= cross <= 3_200_000_000;
        assert(0 <= (r * r) * len <= 320_000_000_000_000_000) by (nonlinear_arith) requires 0 <= r * r <= 100_000_000, 0 <= len <= 3_200_000_000;
    }
    cross * cross <= (r * r) as i128 * len as i128
}

/// Coverage mask (size x size) of the icon: stroke width 1.8 of 24, sampled 4x4 per px.
#[cfg_attr(verus_only, verus_spec(r => ensures r@.len() == size * size || size > 64))]
pub fn icon_mask(icon: Icon, size: usize) -> Vec<u8> {
    if size > 64 {
        return Vec::new();
    }
    let segs = strokes(icon);
    proof! { assert(size * size <= 4096) by (nonlinear_arith) requires size <= 64; }
    let n = size * size;
    let mut mask: Vec<u8> = Vec::with_capacity(n);
    let s = size as i64;
    let mut i = 0;
    // sample positions and stroke ends in units of 1/(8 size) of a grid step
    let r = 9 * s * 8 / 10;
    #[cfg_attr(verus_only, verus_spec(invariant i <= n, n == size * size, mask@.len() == i, s == size, size <= 64, 0 <= r <= 10_000,
        decreases n - i))]
    while i < n {
        proof! { assert(size > 0) by (nonlinear_arith) requires i < size * size; }
        let (x, y) = ((i % size) as i64, (i / size) as i64);
        proof! {
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(i as int, size as int);
            assert(i as int / (size as int) < size) by (nonlinear_arith)
                requires i < size * size, size > 0, i == size * (i as int / size as int) + i as int % size as int, i as int % size as int >= 0;
        }
        let mut inside = 0u32;
        let mut k = 0;
        #[cfg_attr(verus_only, verus_spec(invariant k <= 16, inside <= k, 0 <= x < 64, 0 <= y < 64, s <= 64, 0 <= s, 0 <= r <= 10_000,
            decreases 16 - k))]
        while k < 16 {
            let px = (x * 8 + 2 * (k % 4) as i64 + 1) * 24;
            let py = (y * 8 + 2 * (k / 4) as i64 + 1) * 24;
            let mut hit = false;
            let mut j = 0;
            #[cfg_attr(verus_only, verus_spec(invariant j <= segs@.len(), 0 <= px <= 40_000, 0 <= py <= 40_000, 0 <= s <= 64,
                0 <= r <= 10_000, decreases segs@.len() - j))]
            while j < segs.len() {
                let g = segs[j];
                let (ax, ay, bx, by) = (g[0].min(24) as i64, g[1].min(24) as i64, g[2].min(24) as i64, g[3].min(24) as i64);
                proof! {
                    assert(0 <= ax * s * 8 <= 12288 && 0 <= ay * s * 8 <= 12288 && 0 <= bx * s * 8 <= 12288 && 0 <= by * s * 8 <= 12288)
                        by (nonlinear_arith) requires 0 <= ax <= 24, 0 <= ay <= 24, 0 <= bx <= 24, 0 <= by <= 24, 0 <= s <= 64;
                }
                if near(px, py, ax * s * 8, ay * s * 8, bx * s * 8, by * s * 8, r) {
                    hit = true;
                }
                j += 1;
            }
            if hit {
                inside += 1;
            }
            k += 1;
        }
        mask.push((inside * 255 / 16) as u8);
        i += 1;
    }
    mask
}

// ---- shadow ----

/// How much of the shadow's blurred edge at `lo` lies before position p, 0..=1024: a smooth step over lo +- blur.
#[cfg_attr(verus_only, verus_spec(r => requires 0 < blur <= 10_000, -0x400_0000 <= p <= 0x400_0000, -0x400_0000 <= lo <= 0x400_0000,
    ensures 0 <= r <= 1024))]
fn ramp(p: i64, lo: i64, blur: i64) -> i64 {
    let d = (p - lo + blur).clamp(0, 2 * blur);
    let t = d * 1024 / (2 * blur);
    proof! {
        assert(0 <= t <= 1024) by (nonlinear_arith) requires t == d * 1024 / (2 * blur), 0 <= d <= 2 * blur, blur > 0;
        assert(0 <= t * t <= 1_048_576) by (nonlinear_arith) requires 0 <= t <= 1024;
        assert(0 <= t * t * (3072 - 2 * t) <= 1024 * 1_048_576) by (nonlinear_arith) requires 0 <= t <= 1024;
    }
    t * t * (3072 - 2 * t) / 1_048_576
}

/// Black with the alpha of a Gaussian-like blurred rectangle: the product of the two edge profiles.
#[cfg_attr(verus_only, verus_spec(ensures final(px)@.len() == old(px)@.len(), pm_all(old(px)@) ==> pm_all(final(px)@)))]
fn shadow(px: &mut [u32], w: usize, of: Rect, blur: i32, alpha: u8) {
    if w == 0 || w > 0x10_0000 {
        return;
    }
    let b = blur.clamp(1, 10_000) as i64;
    let alpha = alpha as i64;
    let (l, t) = ((of.l as i64).clamp(-0x10_0000, 0x10_0000), (of.t as i64).clamp(-0x10_0000, 0x10_0000));
    let (r, bottom) = ((of.r as i64).clamp(-0x10_0000, 0x10_0000), (of.b as i64).clamp(-0x10_0000, 0x10_0000));
    let n = px.len();
    let mut i = 0;
    #[cfg_attr(verus_only, verus_spec(invariant
        i <= n, n == px@.len(), n == old(px)@.len(), 0 < w <= 0x10_0000, 0 < b <= 10_000, 0 <= alpha <= 255,
        -0x10_0000 <= l <= 0x10_0000, -0x10_0000 <= t <= 0x10_0000, -0x10_0000 <= r <= 0x10_0000, -0x10_0000 <= bottom <= 0x10_0000,
        pm_all(old(px)@) ==> pm_all(px@),
        decreases n - i))]
    while i < n {
        let (x, y) = ((i % w) as i64, (i / w).min(0x100_0000) as i64);
        let across = (ramp(x, l, b) - ramp(x, r, b)).clamp(0, 1024);
        let down = (ramp(y, t, b) - ramp(y, bottom, b)).clamp(0, 1024);
        proof! {
            assert(0 <= across * down <= 1_048_576) by (nonlinear_arith) requires 0 <= across <= 1024, 0 <= down <= 1024;
            let area = across * down;
            assert(0 <= alpha * area <= 255 * 1_048_576) by (nonlinear_arith) requires 0 <= alpha <= 255, 0 <= area <= 1_048_576;
        }
        let a = (alpha * (across * down) / 1_048_576) as u32;
        if a > 0 {
            proof! {
                let p = a << 24;
                assert((p >> 16) & 0xff == 0 && (p >> 8) & 0xff == 0 && p & 0xff == 0) by (bit_vector) requires p == a << 24;
            }
            px[i] = a << 24;
        }
        i += 1;
    }
}

// ---- the menu ----

#[cfg_attr(verus_only, verus_verify)]
fn plain(background: u32, radius: i32) -> BoxPaint {
    BoxPaint { background, gradient: None, border_width: 0, border_color: 0, radius, shadow: None }
}

/// The colour with its alpha at 38% for a disabled row.
#[cfg_attr(verus_only, verus_verify)]
fn shade(color: u32, enabled: bool) -> u32 {
    if enabled {
        color
    } else {
        color & 0x00FF_FFFF | DIMMED << 24
    }
}

/// One row: highlight, icon, label, accel.
#[cfg_attr(verus_only, verus_spec(requires -0x100_0000 <= at.l <= 0x100_0000, -0x100_0000 <= at.t <= 0x100_0000,
        -0x100_0000 <= at.r <= 0x100_0000, -0x100_0000 <= at.b <= 0x100_0000,
    ensures final(px)@.len() == old(px)@.len(), pm_all(old(px)@) ==> pm_all(final(px)@)))]
fn row(px: &mut [u32], w: usize, h: usize, at: Rect, it: &Item, selected: bool, keyboard: bool, f: &Fonts, dpi: u32, c: &Palette) {
    let left = at.l + scaled(LEFT, dpi);
    let right = at.r - scaled(RIGHT, dpi);
    if matches!(it.kind, Kind::Separator) {
        let line = scaled(1, dpi).max(1);
        let y = at.t + (at.b - at.t - line) / 2;
        draw_box(px, w, h, Rect { l: at.l, t: y, r: at.r, b: y + line }, &plain(c.line, 0));
        return;
    }
    if selected {
        draw_box(px, w, h, at, &plain(c.hover, 0));
        if keyboard {
            let ring = BoxPaint { border_width: scaled(2, dpi) * 256, border_color: c.accent, ..plain(0, 0) };
            draw_box(px, w, h, at, &ring);
        }
    }
    let mut x = left;
    let header = matches!(it.kind, Kind::Header);
    if !header {
        let size = scaled(ICON, dpi).min(64);
        let color = match it.icon {
            Icon::Check => c.check,
            // icons at 85%
            _ => c.text & 0x00FF_FFFF | 0xD900_0000,
        };
        if !matches!(it.icon, Icon::None) {
            let mask = icon_mask(it.icon, size as usize);
            let y = at.t + (at.b - at.t - size) / 2;
            blit_mask(px, w, h, x, y, mask.as_slice(), size as usize, size as usize, shade(color, it.enabled));
        }
        x += scaled(ICON, dpi) + scaled(GAP, dpi);
    }
    let g = if header { f.bold } else { f.text };
    draw_text(px, w, h, x, at.t, at.b, g, it.label.as_slice(), shade(c.text, it.enabled));
    let accel = width(f.small, it.accel.as_slice());
    draw_text(px, w, h, right - accel, at.t, at.b, f.small, it.accel.as_slice(), shade(c.secondary, it.enabled));
}

/// Paints the whole menu into a bitmap of `l.size`. `sel` is highlighted; with `keyboard` it also gets the accent outline.
#[cfg_attr(verus_only, verus_spec(ensures final(px)@.len() == old(px)@.len(), pm_all(final(px)@)))]
pub fn paint(px: &mut [u32], l: &Layout, items: &[Item], sel: Option<usize>, keyboard: bool, f: &Fonts, c: &Palette) {
    clear(px, 0);
    let dpi = l.dpi;
    let w = l.size.w.clamp(0, 0x10_0000) as usize;
    let h = l.size.h.clamp(0, 0x10_0000) as usize;
    let p = Rect {
        l: l.panel.l.clamp(-0x10_0000, 0x10_0000),
        t: l.panel.t.clamp(-0x10_0000, 0x10_0000),
        r: l.panel.r.clamp(-0x10_0000, 0x10_0000),
        b: l.panel.b.clamp(-0x10_0000, 0x10_0000),
    };
    let down = scaled(DROP, dpi);
    shadow(px, w, Rect { l: p.l, t: p.t + down, r: p.r, b: p.b + down }, scaled(BLUR, dpi), c.shadow);
    let radius = scaled(12, dpi);
    let border = scaled(1, dpi).max(1);
    let body = BoxPaint { border_width: border * 256, border_color: c.line, ..plain(c.panel, radius * 256) };
    draw_box(px, w, h, p, &body);
    // the one px highlight under the top border, between the corners
    draw_box(px, w, h, Rect { l: p.l + radius, t: p.t + border, r: p.r - radius, b: p.t + 2 * border }, &plain(c.glint, 0));
    let mut i = 0;
    #[cfg_attr(verus_only, verus_spec(invariant
        i <= items@.len(), px@.len() == old(px)@.len(), pm_all(px@),
        decreases items@.len() - i))]
    while i < items.len() && i < l.rows.len() {
        let r = l.rows[i];
        let at = Rect {
            l: r.l.clamp(-0x10_0000, 0x10_0000),
            t: r.t.clamp(-0x10_0000, 0x10_0000),
            r: r.r.clamp(-0x10_0000, 0x10_0000),
            b: r.b.clamp(-0x10_0000, 0x10_0000),
        };
        let selected = sel == Some(i) && selectable(items, i);
        row(px, w, h, at, &items[i], selected, keyboard, f, dpi, c);
        i += 1;
    }
}
