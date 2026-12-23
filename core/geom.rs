//! Integer geometry shared by all core modules.
#[cfg(verus_only)]
use vstd::prelude::*;

/// Coordinates are clamped to +-COORD, so sums of a few of them can never overflow i32.
#[cfg_attr(verus_only, verus_verify)]
pub const COORD: i32 = 1_000_000;

#[cfg_attr(verus_only, verus_verify)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Rect {
    pub l: i32,
    pub t: i32,
    pub r: i32,
    pub b: i32,
}

#[cfg_attr(verus_only, verus_verify)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Size {
    pub w: i32,
    pub h: i32,
}

#[cfg(verus_only)]
verus! {

pub open spec fn coord_ok(v: int) -> bool { -COORD <= v <= COORD }

/// All four edges are within the coordinate range (says nothing about emptiness).
pub open spec fn rect_ok(a: Rect) -> bool {
    coord_ok(a.l as int) && coord_ok(a.t as int) && coord_ok(a.r as int) && coord_ok(a.b as int)
}

/// The two rects share at least one pixel.
pub open spec fn hit(a: Rect, b: Rect) -> bool { a.l < b.r && b.l < a.r && a.t < b.b && b.t < a.b }

pub open spec fn inside(a: Rect, b: Rect) -> bool { b.l <= a.l && b.t <= a.t && a.r <= b.r && a.b <= b.b }

}

#[cfg_attr(verus_only, verus_spec(r => ensures
    coord_ok(r as int),
    coord_ok(v as int) ==> r == v,
))]
pub fn clamp_coord(v: i32) -> i32 {
    v.clamp(-COORD, COORD)
}

/// Any rect with its edges clamped into range.
#[cfg_attr(verus_only, verus_spec(r => ensures rect_ok(r), rect_ok(a) ==> r == a))]
pub fn sane(a: Rect) -> Rect {
    Rect { l: clamp_coord(a.l), t: clamp_coord(a.t), r: clamp_coord(a.r), b: clamp_coord(a.b) }
}

#[cfg_attr(verus_only, verus_spec(r => ensures r == hit(*a, *b)))]
pub fn overlaps(a: &Rect, b: &Rect) -> bool {
    a.l < b.r && b.l < a.r && a.t < b.b && b.t < a.b
}

#[cfg_attr(verus_only, verus_spec(r => ensures r == inside(*a, *b)))]
pub fn contains(b: &Rect, a: &Rect) -> bool {
    b.l <= a.l && b.t <= a.t && a.r <= b.r && a.b <= b.b
}

/// Intersection; may be empty (r <= l or b <= t).
#[cfg_attr(verus_only, verus_spec(r => ensures
    inside(r, *a), inside(r, *b),
    rect_ok(*a) && rect_ok(*b) ==> rect_ok(r),
))]
pub fn intersect(a: &Rect, b: &Rect) -> Rect {
    Rect {
        l: if a.l > b.l { a.l } else { b.l },
        t: if a.t > b.t { a.t } else { b.t },
        r: if a.r < b.r { a.r } else { b.r },
        b: if a.b < b.b { a.b } else { b.b },
    }
}
