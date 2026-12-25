//! The popup menu's logic: row sizes, hit test, keyboard selection, placement on the screen. `menu_paint` draws it.
#![allow(clippy::manual_range_contains)] // the prover wants the plain comparisons
use crate::geom::{Rect, Size};
#[cfg(verus_only)]
use vstd::prelude::*;

/// Rows beyond this are not shown.
#[cfg_attr(verus_only, verus_verify)]
pub const MAX_ITEMS: usize = 64;

#[cfg_attr(verus_only, verus_verify)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[cfg_attr(verus_only, derive(Structural))]
pub enum Kind {
    Item,
    /// Title row: `label` on the left, `accel` (the version) on the right.
    Header,
    Separator,
}

#[cfg_attr(verus_only, verus_verify)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Icon {
    None,
    Pause,
    Play,
    Check,
    Config,
    Style,
    Reload,
    Exit,
}

#[cfg_attr(verus_only, verus_verify)]
pub struct Item {
    /// What the app gets back when the row is chosen.
    pub id: i32,
    pub kind: Kind,
    pub icon: Icon,
    pub enabled: bool,
    /// Printable ASCII; the first letter is the access key.
    pub label: Vec<u8>,
    /// Right-aligned secondary text.
    pub accel: Vec<u8>,
}

#[cfg(verus_only)]
verus! {

pub open spec fn selectable_at(s: Seq<Item>, i: int) -> bool { 0 <= i < s.len() && s[i].kind == Kind::Item && s[i].enabled }

pub open spec fn none_selectable(s: Seq<Item>, a: int, b: int) -> bool { forall|j: int| a <= j < b ==> !#[trigger] selectable_at(s, j) }

pub open spec fn holds(r: Rect, x: int, y: int) -> bool { r.l <= x < r.r && r.t <= y < r.b }

}

#[cfg_attr(verus_only, verus_spec(r => ensures r == selectable_at(items@, i as int)))]
pub fn selectable(items: &[Item], i: usize) -> bool {
    i < items.len() && matches!(items[i].kind, Kind::Item) && items[i].enabled
}

/// The first selectable row in from..to.
#[cfg_attr(verus_only, verus_spec(r => ensures match r {
    Some(i) => from <= i < to && selectable_at(items@, i as int) && none_selectable(items@, from as int, i as int),
    None => none_selectable(items@, from as int, to as int),
}))]
fn find_from(items: &[Item], from: usize, to: usize) -> Option<usize> {
    let mut i = from;
    #[cfg_attr(verus_only, verus_spec(invariant from <= i, i <= to || i == from, none_selectable(items@, from as int, i as int), decreases to - i))]
    while i < to {
        if selectable(items, i) {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// The last selectable row in from..to.
#[cfg_attr(verus_only, verus_spec(r => ensures match r {
    Some(i) => from <= i < to && selectable_at(items@, i as int) && none_selectable(items@, i + 1, to as int),
    None => none_selectable(items@, from as int, to as int),
}))]
fn find_back(items: &[Item], from: usize, to: usize) -> Option<usize> {
    let mut i = to;
    #[cfg_attr(verus_only, verus_spec(invariant i <= to, from <= i || i == to, none_selectable(items@, i as int, to as int), decreases i))]
    while i > from {
        i -= 1;
        if selectable(items, i) {
            return Some(i);
        }
    }
    None
}

/// Home.
#[cfg_attr(verus_only, verus_spec(r => ensures match r {
    Some(i) => selectable_at(items@, i as int) && none_selectable(items@, 0, i as int),
    None => none_selectable(items@, 0, items@.len() as int),
}))]
pub fn first(items: &[Item]) -> Option<usize> {
    find_from(items, 0, items.len())
}

/// End.
#[cfg_attr(verus_only, verus_spec(r => ensures match r {
    Some(i) => selectable_at(items@, i as int) && none_selectable(items@, i + 1, items@.len() as int),
    None => none_selectable(items@, 0, items@.len() as int),
}))]
pub fn last(items: &[Item]) -> Option<usize> {
    find_back(items, 0, items.len())
}

/// Down (or Up) from the selection, wrapping around; with none selected, the first (or last) row.
#[cfg_attr(verus_only, verus_spec(r => ensures match r {
    Some(i) => selectable_at(items@, i as int),
    None => none_selectable(items@, 0, items@.len() as int),
}))]
pub fn step(items: &[Item], sel: Option<usize>, down: bool) -> Option<usize> {
    let n = items.len();
    if down {
        let start = match sel {
            Some(s) if s < n => s + 1,
            _ => 0,
        };
        match find_from(items, start, n) {
            Some(i) => Some(i),
            None => {
                let r = find_from(items, 0, start);
                proof! {
                    if r.is_none() {
                        assert forall|j: int| 0 <= j < n implies !#[trigger] selectable_at(items@, j) by {
                            if j < start { } else { }
                        }
                    }
                }
                r
            }
        }
    } else {
        let start = match sel {
            Some(s) if s < n => s,
            _ => n,
        };
        match find_back(items, 0, start) {
            Some(i) => Some(i),
            None => {
                let r = find_back(items, start, n);
                proof! {
                    if r.is_none() {
                        assert forall|j: int| 0 <= j < n implies !#[trigger] selectable_at(items@, j) by {
                            if j < start { } else { }
                        }
                    }
                }
                r
            }
        }
    }
}

/// What a key or letter does to the menu.
#[cfg_attr(verus_only, verus_verify)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[cfg_attr(verus_only, derive(Structural))]
pub enum Act {
    Stay,
    Select(usize),
    Choose(usize),
    Close,
}

#[cfg(verus_only)]
verus! {

/// Only selectable rows are ever selected or chosen.
pub open spec fn act_ok(s: Seq<Item>, a: Act) -> bool {
    match a {
        Act::Select(i) => selectable_at(s, i as int),
        Act::Choose(i) => selectable_at(s, i as int),
        _ => true,
    }
}

}

/// A key press by virtual-key code. Esc, Alt and F10 close; Enter and Space choose the selection, or close without one.
#[cfg_attr(verus_only, verus_spec(r => ensures
    act_ok(items@, r),
    vk == 0x1B ==> r == Act::Close,
    r matches Act::Choose(i) ==> sel == Some(i),
))]
pub fn key(items: &[Item], sel: Option<usize>, vk: u32) -> Act {
    let to = match vk {
        0x1B | 0x12 | 0x79 => return Act::Close,
        0x0D | 0x20 => {
            return match sel {
                Some(i) if selectable(items, i) => Act::Choose(i),
                _ => Act::Close,
            }
        }
        0x26 => step(items, sel, false),
        0x28 => step(items, sel, true),
        0x24 => first(items),
        0x23 => last(items),
        _ => None,
    };
    match to {
        Some(i) => Act::Select(i),
        None => Act::Stay,
    }
}

#[cfg_attr(verus_only, verus_verify)]
fn lower(c: u8) -> u8 {
    if b'A' <= c && c <= b'Z' {
        c + 32
    } else {
        c
    }
}

#[cfg_attr(verus_only, verus_spec(r => ensures r ==> selectable_at(items@, i as int)))]
fn starts_with(items: &[Item], i: usize, c: u8) -> bool {
    selectable(items, i)
        && match items[i].label.first() {
            Some(&f) => lower(f) == lower(c),
            None => false,
        }
}

/// An access key, as in native menus: the only row starting with the letter is chosen; several are selected in turn.
#[cfg_attr(verus_only, verus_spec(r => ensures act_ok(items@, r)))]
pub fn letter(items: &[Item], sel: Option<usize>, c: u8) -> Act {
    let n = items.len();
    let after = match sel {
        Some(s) if s < n => s,
        _ => n,
    };
    let (mut first_hit, mut next, mut count) = (None, None, 0usize);
    let mut i = 0;
    #[cfg_attr(verus_only, verus_spec(invariant
        i <= n, n == items@.len(), count <= i,
        first_hit matches Some(k) ==> selectable_at(items@, k as int),
        next matches Some(k) ==> selectable_at(items@, k as int),
        decreases n - i))]
    while i < n {
        if starts_with(items, i, c) {
            count += 1;
            if first_hit.is_none() {
                first_hit = Some(i);
            }
            if next.is_none() && i > after {
                next = Some(i);
            }
        }
        i += 1;
    }
    match (next, first_hit) {
        (_, Some(f)) if count == 1 => Act::Choose(f),
        (Some(k), _) => Act::Select(k),
        (None, Some(f)) => Act::Select(f),
        (None, None) => Act::Stay,
    }
}

/// Where everything is, in device px of the menu's bitmap (the panel plus room for its shadow).
#[cfg_attr(verus_only, verus_verify)]
pub struct Layout {
    pub size: Size,
    pub panel: Rect,
    /// One per shown item, inside the panel's border, top to bottom.
    pub rows: Vec<Rect>,
    pub dpi: u32,
}

/// The shadow is `0 18px 50px`: how far the bitmap reaches beyond the panel, in px at 96 DPI.
#[cfg_attr(verus_only, verus_verify)]
pub const BLUR: i32 = 50;
#[cfg_attr(verus_only, verus_verify)]
pub const DROP: i32 = 18;
/// Smallest panel width, row heights, vertical padding (px at 96 DPI).
#[cfg_attr(verus_only, verus_verify)]
pub const MIN_WIDTH: i32 = 290;
#[cfg_attr(verus_only, verus_verify)]
pub const ITEM_H: i32 = 32;
#[cfg_attr(verus_only, verus_verify)]
pub const HEADER_H: i32 = 30;
#[cfg_attr(verus_only, verus_verify)]
pub const SEPARATOR_H: i32 = 13;
#[cfg_attr(verus_only, verus_verify)]
pub const PAD_Y: i32 = 6;

/// A length of 0..=1000 px at 96 DPI in device px (rounded; DPI limited to 48..=960).
#[cfg_attr(verus_only, verus_spec(r => ensures
    0 <= r <= 10_000,
    1 <= v <= 1000 ==> r >= v / 2,
    (dpi == 96 && 0 <= v <= 1000) ==> r == v,
))]
pub fn scaled(v: i32, dpi: u32) -> i32 {
    let (v, d) = (v.clamp(0, 1000), dpi.clamp(48, 960) as i32);
    proof! {
        assert(0 <= v * d <= 960_000) by (nonlinear_arith) requires 0 <= v <= 1000, 48 <= d <= 960;
        assert(v * d >= v * 48) by (nonlinear_arith) requires 0 <= v, 48 <= d;
        assert(d == 96 ==> (v * d + 48) / 96 == v) by (nonlinear_arith) requires 0 <= v <= 1000;
    }
    (v * d + 48) / 96
}

/// `content`: the widest row's text and padding in device px; the panel is at least MIN_WIDTH wide.
#[cfg_attr(verus_only, verus_spec(l => ensures
    l.rows@.len() == if items@.len() <= MAX_ITEMS { items@.len() } else { MAX_ITEMS as nat },
    0 <= l.panel.l < l.panel.r <= l.size.w <= 60_000,
    0 <= l.panel.t < l.panel.b <= l.size.h,
    l.size.h <= 800_000,
    forall|i: int| 0 <= i < l.rows@.len() ==> {
        let r = #[trigger] l.rows@[i];
        l.panel.l <= r.l < r.r <= l.panel.r && l.panel.t <= r.t <= r.b <= l.panel.b
    },
    forall|i: int, j: int| 0 <= i < j < l.rows@.len() ==> (#[trigger] l.rows@[i]).b <= (#[trigger] l.rows@[j]).t,
))]
pub fn layout(items: &[Item], content: i32, dpi: u32) -> Layout {
    let border = scaled(1, dpi).max(1);
    let (side, above) = (scaled(BLUR, dpi), scaled(BLUR - DROP, dpi));
    let below = scaled(BLUR + DROP, dpi);
    let width = content.clamp(0, 8192).max(scaled(MIN_WIDTH - 2, dpi).max(1));
    let (left, top) = (side, above);
    let right = left + width + 2 * border;
    let pad = scaled(PAD_Y, dpi);
    let n = if items.len() <= MAX_ITEMS { items.len() } else { MAX_ITEMS };
    let mut rows: Vec<Rect> = Vec::new();
    let mut y = top + border + pad;
    let mut i = 0;
    #[cfg_attr(verus_only, verus_spec(invariant
        i <= n, n <= items@.len(), n <= MAX_ITEMS, rows@.len() == i,
        0 < border <= 10_000, 0 <= left <= 10_000, 0 < width <= 10_000, right == left + width + 2 * border,
        0 <= top <= 10_000, 0 <= pad <= 10_000, top + border <= y <= top + border + pad + i * 10_000,
        forall|k: int| 0 <= k < i ==> {
            let r = #[trigger] rows@[k];
            r.l == left + border && r.r == right - border && top + border <= r.t <= r.b <= y
        },
        forall|k: int, m: int| 0 <= k < m < i ==> (#[trigger] rows@[k]).b <= (#[trigger] rows@[m]).t,
        decreases n - i))]
    while i < n {
        let h = scaled(
            match items[i].kind {
                Kind::Item => ITEM_H,
                Kind::Header => HEADER_H,
                Kind::Separator => SEPARATOR_H,
            },
            dpi,
        );
        rows.push(Rect { l: left + border, t: y, r: right - border, b: y + h });
        y += h;
        i += 1;
    }
    let bottom = y + pad + border;
    Layout { size: Size { w: right + side, h: bottom + below }, panel: Rect { l: left, t: top, r: right, b: bottom }, rows, dpi }
}

/// The selectable row under a point of the bitmap.
#[cfg_attr(verus_only, verus_spec(r => ensures
    r matches Some(i) ==> selectable_at(items@, i as int) && i < l.rows@.len() && holds(l.rows@[i as int], x as int, y as int),
))]
pub fn hit(items: &[Item], l: &Layout, x: i32, y: i32) -> Option<usize> {
    let mut i = 0;
    #[cfg_attr(verus_only, verus_spec(invariant i <= l.rows@.len(), decreases l.rows@.len() - i))]
    while i < l.rows.len() {
        let r = l.rows[i];
        if r.l <= x && x < r.r && r.t <= y && y < r.b {
            return if selectable(items, i) { Some(i) } else { None };
        }
        i += 1;
    }
    None
}

#[cfg_attr(verus_only, verus_verify)]
pub fn in_panel(l: &Layout, x: i32, y: i32) -> bool {
    l.panel.l <= x && x < l.panel.r && l.panel.t <= y && y < l.panel.b
}

/// One axis of the placement: after the anchor if that fits, else before it, and always pushed into lo..hi.
#[cfg_attr(verus_only, verus_spec(r => ensures
    lo as int <= r,
    len <= hi - lo && len >= 0 ==> r + len <= hi,
    (lo <= at && at + len <= hi && len >= 0 && -0x100_0000 <= lo && hi <= 0x100_0000) ==> r == at,
))]
fn axis(at: i32, len: i32, lo: i32, hi: i32) -> i32 {
    let (a, n, h) = (at as i64, len as i64, hi as i64);
    let p = if a + n <= h { a } else { a - n };
    let p = p.min(h - n).max(lo as i64);
    p.min(i32::MAX as i64) as i32
}

/// Top-left corner of the panel for a menu opened at `(x, y)`, like a native menu: it goes right and down, flips to the other side
/// of the point where it does not fit, and stays inside the work area (above the taskbar).
#[cfg_attr(verus_only, verus_spec(r => ensures
    work.l <= r.0 && work.t <= r.1,
    0 <= panel.w <= work.r - work.l ==> r.0 + panel.w <= work.r,
    0 <= panel.h <= work.b - work.t ==> r.1 + panel.h <= work.b,
))]
pub fn place_menu(x: i32, y: i32, panel: Size, work: Rect) -> (i32, i32) {
    (axis(x, panel.w, work.l, work.r), axis(y, panel.h, work.t, work.b))
}
