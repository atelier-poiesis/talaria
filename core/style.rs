//! Resolved label style: plain data shared by css (producer) and place/view/raster (consumers).
//! Lengths are milli-px (1/1000 CSS px at 96 DPI), so CSS decimals are exact and no floats are needed.
#[cfg(verus_only)]
use vstd::prelude::*;

/// Every parsed length and number is clamped to +-MILLI_MAX.
#[cfg_attr(verus_only, verus_verify)]
pub const MILLI_MAX: i32 = 10_000_000;

/// 0xAARRGGBB, not premultiplied.
pub type Argb = u32;

#[cfg_attr(verus_only, verus_verify)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Align {
    Left,
    Center,
    Right,
}

#[cfg_attr(verus_only, verus_verify)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Transform {
    None,
    Upper,
    Lower,
}

/// Crisp applies the contrast curve to the glyph mask; Smooth uses it as rasterised.
#[cfg_attr(verus_only, verus_verify)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TextRendering {
    Crisp,
    Smooth,
}

#[cfg_attr(verus_only, verus_verify)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum LineHeight {
    Normal,
    Mul(i32),
    Px(i32),
}

#[cfg_attr(verus_only, verus_verify)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Shadow {
    pub x: i32,
    pub y: i32,
    pub blur: i32,
    pub spread: i32,
    pub color: Argb,
}

/// angle: CSS degrees * 1000 (0 = to top, 90000 = to right). `end` is the second colour; the first is Style.background.
#[cfg_attr(verus_only, verus_verify)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Gradient {
    pub end: Argb,
    pub angle: i32,
}

/// value: milli-px, or milli-percent of the label's own size when pct.
#[cfg_attr(verus_only, verus_verify)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Shift {
    pub value: i32,
    pub pct: bool,
}

#[cfg_attr(verus_only, verus_verify)]
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Style {
    pub background: Argb,
    pub gradient: Option<Gradient>,
    pub color: Argb,
    /// 0..=1000
    pub opacity: i32,
    pub border_width: i32,
    pub border_color: Argb,
    pub radius: i32,
    pub pad_t: i32,
    pub pad_r: i32,
    pub pad_b: i32,
    pub pad_l: i32,
    /// UTF-8 family names in order of preference, unquoted, original case.
    pub families: Vec<Vec<u8>>,
    pub font_size: i32,
    /// 1..=1000; bold when >= 600
    pub weight: i32,
    pub italic: bool,
    pub line_height: LineHeight,
    pub letter_spacing: i32,
    pub transform: Transform,
    pub text_rendering: TextRendering,
    pub shadow: Option<Shadow>,
    pub min_width: i32,
    pub align: Align,
    pub shift_x: Shift,
    pub shift_y: Shift,
}

/// The already typed letters ('.h b'); None = inherit from the label. Opacity multiplies the label's.
#[cfg_attr(verus_only, verus_verify)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct TypedStyle {
    pub color: Option<Argb>,
    pub opacity: i32,
    pub weight: Option<i32>,
}
