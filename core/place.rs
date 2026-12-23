//! Label placement: one box per element, inside the canvas, avoiding boxes already placed.
#![allow(clippy::needless_range_loop)] // Verus proves index loops, not iterators

use crate::geom::{contains, overlaps, Rect, Size};
#[cfg(verus_only)]
use crate::geom::{hit, inside};
use crate::style::Shift;
#[cfg(verus_only)]
use vstd::{
    arithmetic::div_mod::{lemma_div_is_ordered, lemma_div_pos_is_pos},
    prelude::*,
};

// ---------------------------------------------------------------- coordinate range

pub use crate::geom::COORD;

#[cfg(verus_only)]
verus! {

pub open spec fn clamp_to(v: int, lo: int, hi: int) -> int { if v < lo { lo } else if v > hi { hi } else { v } }

pub open spec fn rect_ok(a: Rect) -> bool {
    -COORD <= a.l <= COORD && -COORD <= a.t <= COORD && -COORD <= a.r <= COORD && -COORD <= a.b <= COORD
}

/// geom::sane, with the range spelled out.
pub open spec fn saned(a: Rect) -> Rect {
    Rect {
        l: clamp_to(a.l as int, -COORD, COORD as int) as i32,
        t: clamp_to(a.t as int, -COORD, COORD as int) as i32,
        r: clamp_to(a.r as int, -COORD, COORD as int) as i32,
        b: clamp_to(a.b as int, -COORD, COORD as int) as i32,
    }
}

}

#[cfg_attr(verus_only, verus_spec(r => requires lo <= hi, ensures r == clamp_to(v as int, lo as int, hi as int)))]
fn clamp(v: i32, lo: i32, hi: i32) -> i32 {
    if v < lo {
        lo
    } else if v > hi {
        hi
    } else {
        v
    }
}

#[cfg_attr(verus_only, verus_spec(r => ensures r == saned(*a), rect_ok(r), rect_ok(*a) ==> r == *a))]
pub(crate) fn sane(a: &Rect) -> Rect {
    Rect { l: clamp(a.l, -COORD, COORD), t: clamp(a.t, -COORD, COORD), r: clamp(a.r, -COORD, COORD), b: clamp(a.b, -COORD, COORD) }
}

// ---------------------------------------------------------------- buckets

/// "No node": a Vec index is always smaller.
const NONE: usize = usize::MAX;

#[cfg_attr(verus_only, verus_verify)]
#[derive(Clone, Copy)]
struct Node<T> {
    val: T,
    /// Only the proofs read it.
    #[allow(dead_code)]
    cell: usize,
    next: usize,
}

/// Values filed under cell numbers, all in one Vec: the entries of a cell are linked in insertion order.
#[cfg_attr(verus_only, verus_verify)]
pub(crate) struct Buckets<T> {
    head: Vec<usize>,
    tail: Vec<usize>,
    nodes: Vec<Node<T>>,
}

#[cfg(verus_only)]
verus! {

impl<T> Buckets<T> {
    pub(crate) closed spec fn cells(&self) -> int { self.head@.len() as int }

    /// Every (cell, value) pair ever added, oldest first.
    pub(crate) closed spec fn entries(&self) -> Seq<(int, T)> {
        Seq::new(self.nodes@.len(), |i: int| (self.nodes@[i].cell as int, self.nodes@[i].val))
    }

    /// The links skip nothing: `head` is the oldest node of its cell, `next` the next younger one, `tail` the youngest.
    pub(crate) closed spec fn wf(&self) -> bool {
        let n = self.nodes@;
        &&& self.tail@.len() == self.head@.len()
        &&& n.len() <= NONE
        &&& forall|i: int| 0 <= i < n.len() ==> #[trigger] n[i].cell < self.head@.len()
        &&& forall|i: int| 0 <= i < n.len()
            ==> #[trigger] n[i].next == NONE || i < n[i].next < n.len() && n[n[i].next as int].cell == n[i].cell
        &&& forall|i: int, k: int| 0 <= i < k < n.len() && k < #[trigger] n[i].next ==> #[trigger] n[k].cell != n[i].cell
        &&& forall|c: int| 0 <= c < self.head@.len()
            ==> #[trigger] self.head@[c] == NONE || self.head@[c] < n.len() && n[self.head@[c] as int].cell == c
        &&& forall|c: int, k: int| 0 <= c < self.head@.len() && 0 <= k < n.len() && k < #[trigger] self.head@[c]
            ==> #[trigger] n[k].cell != c
        &&& forall|c: int| 0 <= c < self.tail@.len() ==> (#[trigger] self.tail@[c] == NONE <==> self.head@[c] == NONE)
        &&& forall|c: int| 0 <= c < self.tail@.len() && #[trigger] self.tail@[c] != NONE ==>
            self.tail@[c] < n.len() && n[self.tail@[c] as int].cell == c && n[self.tail@[c] as int].next == NONE
    }
}

}

#[cfg_attr(verus_only, verus_verify)]
impl<T: Copy> Buckets<T> {
    #[cfg_attr(verus_only, verus_spec(r => ensures r.wf(), r.cells() == cells, r.entries() == Seq::<(int, T)>::empty()))]
    pub(crate) fn new(cells: usize) -> Buckets<T> {
        let r = Buckets { head: vec![NONE; cells], tail: vec![NONE; cells], nodes: Vec::new() };
        proof! { assert(r.entries() =~= Seq::<(int, T)>::empty()); }
        r
    }

    #[cfg_attr(verus_only, verus_spec(
        requires old(self).wf(), cell < old(self).cells(),
        ensures
            final(self).wf(),
            final(self).cells() == old(self).cells(),
            final(self).entries() == old(self).entries().push((cell as int, val)),
    ))]
    pub(crate) fn add(&mut self, cell: usize, val: T) {
        let at = self.nodes.len();
        let last = self.tail[cell];
        if last == NONE {
            self.head[cell] = at;
        } else {
            self.nodes[last].next = at;
        }
        self.tail[cell] = at;
        self.nodes.push(Node { val, cell, next: NONE });
        proof! {
            assert(self.nodes@.len() == self.nodes.len());
            assert(self.entries() =~= old(self).entries().push((cell as int, val)));
        }
    }

    /// Oldest entry of a cell, or the number of entries.
    #[cfg_attr(verus_only, verus_spec(r =>
        requires self.wf(), cell < self.cells(),
        ensures
            r <= self.entries().len(),
            r < self.entries().len() ==> self.entries()[r as int].0 == cell,
            forall|k: int| 0 <= k < r ==> (#[trigger] self.entries()[k]).0 != cell,
    ))]
    pub(crate) fn first(&self, cell: usize) -> usize {
        self.nodes.len().min(self.head[cell])
    }

    /// Next younger entry of the same cell, or the number of entries.
    #[cfg_attr(verus_only, verus_spec(r =>
        requires self.wf(), i < self.entries().len(),
        ensures
            i < r <= self.entries().len(),
            r < self.entries().len() ==> self.entries()[r as int].0 == self.entries()[i as int].0,
            forall|k: int| i < k < r ==> (#[trigger] self.entries()[k]).0 != self.entries()[i as int].0,
    ))]
    pub(crate) fn next(&self, i: usize) -> usize {
        self.nodes.len().min(self.nodes[i].next)
    }

    /// The value of an entry; None at the end of a chain.
    #[cfg_attr(verus_only, verus_spec(r => ensures
        i < self.entries().len() ==> r == Some(self.entries()[i as int].1),
        i >= self.entries().len() ==> r is None,
    ))]
    pub(crate) fn get(&self, i: usize) -> Option<T> {
        if i < self.nodes.len() {
            Some(self.nodes[i].val)
        } else {
            None
        }
    }
}

// ---------------------------------------------------------------- grid

/// Labels larger than this are treated as this large.
#[cfg_attr(verus_only, verus_verify)]
pub const SIZE_MAX: i32 = 4096;

const CELL: i32 = 32;
const CELL_MAX: i32 = 4096;
const CELLS: i32 = 512;

/// Placed boxes in a coarse grid over the canvas, so that overlap queries only look at nearby boxes.
#[cfg_attr(verus_only, verus_verify)]
struct Grid {
    filed: Buckets<Rect>,
    ox: i32,
    oy: i32,
    cell: i32,
    cols: usize,
    rows: usize,
}

#[cfg(verus_only)]
verus! {

/// Within twice the coordinate range and not inside out (empty is fine).
spec fn box_ok(r: Rect) -> bool {
    -2 * COORD <= r.l <= r.r <= 2 * COORD && -2 * COORD <= r.t <= r.b <= 2 * COORD
}

/// Column (or row) of a coordinate; everything outside the canvas belongs to the nearest edge cell.
spec fn slot_of(v: int, origin: int, cell: int, n: int) -> int {
    if v < origin { 0 } else if (v - origin) / cell >= n { n - 1 } else { (v - origin) / cell }
}

proof fn slot_order(a: int, b: int, origin: int, cell: int, n: int)
    requires a <= b, cell > 0, n > 0,
    ensures 0 <= slot_of(a, origin, cell, n) <= slot_of(b, origin, cell, n) < n,
{
    if a >= origin {
        lemma_div_is_ordered(a - origin, b - origin, cell);
    }
    if b >= origin {
        lemma_div_pos_is_pos(b - origin, cell);
    }
    if a >= origin {
        lemma_div_pos_is_pos(a - origin, cell);
    }
}

pub(crate) proof fn push_contains<A>(s: Seq<A>, x: A)
    ensures s.push(x).contains(x), forall|y: A| s.contains(y) ==> #[trigger] s.push(x).contains(y),
{
    assert(s.push(x)[s.len() as int] == x);
    assert forall|y: A| s.contains(y) implies #[trigger] s.push(x).contains(y) by {
        let i = choose|i: int| 0 <= i < s.len() && s[i] == y;
        assert(s.push(x)[i] == y);
    }
}

/// Number of the cell in column cx, row cy.
spec fn cell_no(cols: int, cx: int, cy: int) -> int { cy * cols + cx }

impl Grid {
    spec fn col(&self, x: i32) -> int { slot_of(x as int, self.ox as int, self.cell as int, self.cols as int) }

    spec fn row(&self, y: i32) -> int { slot_of(y as int, self.oy as int, self.cell as int, self.rows as int) }

    spec fn wf(&self) -> bool {
        &&& self.filed.wf()
        &&& self.cell > 0 && 0 < self.cols <= CELLS && 0 < self.rows <= CELLS
        &&& self.filed.cells() == self.cols * self.rows
        &&& -COORD <= self.ox <= COORD && -COORD <= self.oy <= COORD
        &&& forall|i: int| 0 <= i < self.filed.entries().len() ==> box_ok((#[trigger] self.filed.entries()[i]).1)
    }

    spec fn same_shape(&self, o: &Grid) -> bool {
        self.ox == o.ox && self.oy == o.oy && self.cell == o.cell && self.cols == o.cols && self.rows == o.rows
    }

    spec fn in_cell(&self, r: Rect, cx: int, cy: int) -> bool { self.filed.entries().contains((cell_no(self.cols as int, cx, cy), r)) }

    /// `r` is filed under every cell it touches.
    spec fn has(&self, r: Rect) -> bool {
        &&& box_ok(r)
        &&& forall|cx: int, cy: int| self.col(r.l) <= cx <= self.col(r.r) && self.row(r.t) <= cy <= self.row(r.b)
            ==> #[trigger] self.in_cell(r, cx, cy)
    }

    spec fn knows(&self, r: Rect) -> bool { exists|i: int| 0 <= i < self.filed.entries().len()
        && (#[trigger] self.filed.entries()[i]).1 == r }

    /// No filed box overlaps `b`.
    spec fn free(&self, b: Rect) -> bool { forall|r: Rect| #[trigger] self.has(r) ==> !hit(r, b) }

    proof fn at_bound(&self, cx: int, cy: int)
        requires self.wf(), 0 <= cx < self.cols, 0 <= cy < self.rows,
        ensures 0 <= cell_no(self.cols as int, cx, cy) < self.filed.cells() <= CELLS * CELLS,
            0 <= cy * self.cols <= cell_no(self.cols as int, cx, cy),
    {
        let (c, r) = (self.cols as int, self.rows as int);
        assert(0 <= cy * c && cy * c + cx < c * r <= CELLS * CELLS) by (nonlinear_arith)
            requires 0 <= cx < c <= CELLS, 0 <= cy < r <= CELLS;
    }

    /// Two overlapping boxes share a cell: the one of their common top-left corner.
    proof fn common_cell(&self, a: Rect, b: Rect) -> (c: (int, int))
        requires self.wf(), box_ok(a), box_ok(b), hit(a, b),
        ensures
            self.col(a.l) <= c.0 <= self.col(a.r), self.row(a.t) <= c.1 <= self.row(a.b),
            self.col(b.l) <= c.0 <= self.col(b.r), self.row(b.t) <= c.1 <= self.row(b.b),
    {
        let (ox, oy, s, w, h) = (self.ox as int, self.oy as int, self.cell as int, self.cols as int, self.rows as int);
        slot_order(a.l as int, a.r as int, ox, s, w);
        slot_order(b.l as int, b.r as int, ox, s, w);
        slot_order(a.l as int, b.r as int, ox, s, w);
        slot_order(b.l as int, a.r as int, ox, s, w);
        slot_order(a.t as int, a.b as int, oy, s, h);
        slot_order(b.t as int, b.b as int, oy, s, h);
        slot_order(a.t as int, b.b as int, oy, s, h);
        slot_order(b.t as int, a.b as int, oy, s, h);
        (if self.col(a.l) > self.col(b.l) { self.col(a.l) } else { self.col(b.l) },
            if self.row(a.t) > self.row(b.t) { self.row(a.t) } else { self.row(b.t) })
    }
}

}

#[cfg_attr(verus_only, verus_spec(r =>
    requires cell > 0, n > 0, -2 * COORD <= v <= 2 * COORD, -COORD <= origin <= COORD,
    ensures r == slot_of(v as int, origin as int, cell as int, n as int), r < n,
))]
fn slot(v: i32, origin: i32, cell: i32, n: usize) -> usize {
    if v < origin {
        return 0;
    }
    proof! { lemma_div_pos_is_pos(v - origin, cell as int); }
    // the usual cell size as a constant: a shift instead of a division
    let c = if cell == CELL { (v - origin) / CELL } else { (v - origin) / cell } as usize;
    if c >= n {
        n - 1
    } else {
        c
    }
}

/// 32 px, or more for a huge canvas or huge labels, so that neither the grid nor the cells per box explode.
#[cfg_attr(verus_only, verus_spec(r => requires 0 <= w, 0 <= h, 0 <= label, ensures r > 0))]
fn cell_size(w: i32, h: i32, label: i32) -> i32 {
    let mut cell = CELL;
    #[cfg_attr(verus_only, verus_spec(invariant 0 < cell < 2 * CELL_MAX, 0 <= w, 0 <= h, 0 <= label, decreases 2 * CELL_MAX - cell))]
    while cell < CELL_MAX && (w / cell >= CELLS || h / cell >= CELLS || label / cell > 8) {
        cell *= 2;
    }
    cell
}

#[cfg_attr(verus_only, verus_verify)]
impl Grid {
    /// `label` = the longest side of any label.
    #[cfg_attr(verus_only, verus_spec(r => requires rect_ok(*canvas), 0 <= label, ensures r.wf(), forall|o: Rect| !r.knows(o)))]
    fn new(canvas: &Rect, label: i32) -> Grid {
        let (w, h) = ((canvas.r - canvas.l).max(0), (canvas.b - canvas.t).max(0));
        let cell = cell_size(w, h, label);
        proof! {
            lemma_div_pos_is_pos(w as int, cell as int);
            lemma_div_pos_is_pos(h as int, cell as int);
        }
        let cols = (w / cell).min(CELLS - 1) as usize + 1;
        let rows = (h / cell).min(CELLS - 1) as usize + 1;
        proof! { assert(0 < cols * rows <= CELLS * CELLS) by (nonlinear_arith) requires 0 < cols <= CELLS, 0 < rows <= CELLS; }
        Grid { filed: Buckets::new(cols * rows), ox: canvas.l, oy: canvas.t, cell, cols, rows }
    }

    #[cfg_attr(verus_only, verus_spec(
        requires old(self).wf(), box_ok(r),
        ensures
            final(self).wf(), final(self).same_shape(old(self)), final(self).has(r),
            forall|o: Rect| old(self).has(o) ==> #[trigger] final(self).has(o),
            forall|o: Rect| #[trigger] final(self).knows(o) ==> old(self).knows(o) || o == r,
    ))]
    fn add(&mut self, r: Rect) {
        let (c0, c1) = (slot(r.l, self.ox, self.cell, self.cols), slot(r.r, self.ox, self.cell, self.cols));
        let (r0, r1) = (slot(r.t, self.oy, self.cell, self.rows), slot(r.b, self.oy, self.cell, self.rows));
        let mut y = r0;
        #[cfg_attr(verus_only, verus_spec(
            invariant
                self.wf(), self.same_shape(old(self)), box_ok(r), c1 < self.cols, r1 < self.rows,
                forall|e: (int, Rect)| old(self).filed.entries().contains(e) ==> #[trigger] self.filed.entries().contains(e),
                forall|i: int| 0 <= i < self.filed.entries().len()
                    ==> old(self).knows((#[trigger] self.filed.entries()[i]).1) || self.filed.entries()[i].1 == r,
                forall|cx: int, cy: int| c0 <= cx <= c1 && r0 <= cy < y ==> #[trigger] self.in_cell(r, cx, cy),
            decreases r1 + 1 - y,
        ))]
        while y <= r1 {
            let mut x = c0;
            #[cfg_attr(verus_only, verus_spec(
                invariant
                    self.wf(), self.same_shape(old(self)), box_ok(r), c1 < self.cols, r1 < self.rows, y <= r1,
                    forall|e: (int, Rect)| old(self).filed.entries().contains(e) ==> #[trigger] self.filed.entries().contains(e),
                forall|i: int| 0 <= i < self.filed.entries().len()
                    ==> old(self).knows((#[trigger] self.filed.entries()[i]).1) || self.filed.entries()[i].1 == r,
                    forall|cx: int, cy: int| c0 <= cx <= c1 && r0 <= cy < y ==> #[trigger] self.in_cell(r, cx, cy),
                    forall|cx: int| c0 <= cx < x ==> #[trigger] self.in_cell(r, cx, y as int),
                decreases c1 + 1 - x,
            ))]
            while x <= c1 {
                proof! {
                    self.at_bound(x as int, y as int);
                    let (e, new) = (self.filed.entries(), (cell_no(self.cols as int, x as int, y as int), r));
                    push_contains(e, new);
                    assert forall|cx: int, cy: int| self.in_cell(r, cx, cy)
                        implies #[trigger] e.push(new).contains((cell_no(self.cols as int, cx, cy), r)) by {}
                }
                self.filed.add(y * self.cols + x, r);
                x += 1;
            }
            y += 1;
        }
        proof! {
            assert forall|o: Rect| old(self).has(o) implies #[trigger] self.has(o) by {
                assert forall|cx: int, cy: int| self.col(o.l) <= cx <= self.col(o.r) && self.row(o.t) <= cy <= self.row(o.b)
                    implies #[trigger] self.in_cell(o, cx, cy) by { assert(old(self).in_cell(o, cx, cy)); }
            }
        }
    }

    /// The first placed box that overlaps `b`: cells row by row, oldest box first inside a cell.
    #[cfg_attr(verus_only, verus_spec(r =>
        requires self.wf(), box_ok(*b),
        ensures
            r is None ==> self.free(*b),
            r matches Some(k) ==> self.knows(k) && box_ok(k) && hit(k, *b),
    ))]
    fn find(&self, b: &Rect) -> Option<Rect> {
        let (c0, c1) = (slot(b.l, self.ox, self.cell, self.cols), slot(b.r, self.ox, self.cell, self.cols));
        let (r0, r1) = (slot(b.t, self.oy, self.cell, self.rows), slot(b.b, self.oy, self.cell, self.rows));
        let mut y = r0;
        #[cfg_attr(verus_only, verus_spec(
            invariant
                self.wf(), c1 < self.cols, r1 < self.rows,
                forall|cx: int, cy: int, r: Rect| c0 <= cx <= c1 && r0 <= cy < y && #[trigger] self.in_cell(r, cx, cy) ==> !hit(r, *b),
            decreases r1 + 1 - y,
        ))]
        while y <= r1 {
            let mut x = c0;
            #[cfg_attr(verus_only, verus_spec(
                invariant
                    self.wf(), c1 < self.cols, r1 < self.rows, y <= r1,
                    forall|cx: int, cy: int, r: Rect| c0 <= cx <= c1 && r0 <= cy < y && #[trigger] self.in_cell(r, cx, cy) ==> !hit(r, *b),
                    forall|cx: int, r: Rect| c0 <= cx < x && #[trigger] self.in_cell(r, cx, y as int) ==> !hit(r, *b),
                decreases c1 + 1 - x,
            ))]
            while x <= c1 {
                proof! { self.at_bound(x as int, y as int); }
                let found = self.find_in(y * self.cols + x, b);
                if found.is_some() {
                    return found;
                }
                x += 1;
            }
            y += 1;
        }
        proof! {
            assert forall|r: Rect| #[trigger] self.has(r) implies !hit(r, *b) by {
                if hit(r, *b) {
                    let (cx, cy) = self.common_cell(r, *b);
                    assert(self.in_cell(r, cx, cy));
                }
            }
        }
        None
    }

    /// The oldest box in one cell that overlaps `b`.
    #[cfg_attr(verus_only, verus_spec(r =>
        requires self.wf(), cell < self.filed.cells(),
        ensures
            r is None ==> forall|k: Rect| #[trigger] self.filed.entries().contains((cell as int, k)) ==> !hit(k, *b),
            r matches Some(k) ==> self.knows(k) && box_ok(k) && hit(k, *b),
    ))]
    fn find_in(&self, cell: usize, b: &Rect) -> Option<Rect> {
        let mut i = self.filed.first(cell);
        #[cfg_attr(verus_only, verus_spec(
            invariant
                self.wf(), i <= self.filed.entries().len(),
                i < self.filed.entries().len() ==> self.filed.entries()[i as int].0 == cell,
                forall|k: int| 0 <= k < i && (#[trigger] self.filed.entries()[k]).0 == cell ==> !hit(self.filed.entries()[k].1, *b),
            ensures i == self.filed.entries().len(),
            decreases self.filed.entries().len() - i,
        ))]
        while let Some(k) = self.filed.get(i) {
            if overlaps(&k, b) {
                return Some(k);
            }
            i = self.filed.next(i);
        }
        None
    }
}

// ---------------------------------------------------------------- candidates

/// In its own module only to keep the literal out of every proof (its contents do not matter there, i8 bounds the offsets).
mod ring {
    /// Last-resort offsets within +-40 x +-24 px (step 4), nearest first; ties: below before above, then left to right.
    #[rustfmt::skip]
    pub const RING: [(i8, i8); 272] = [
        (0, 4), (-4, 0), (4, 0), (0, -4), (-4, 4), (4, 4), (-4, -4), (4, -4), (0, 8), (-8, 0), (8, 0), (0, -8), (-4, 8), (4, 8), (-8, 4),
        (8, 4), (-8, -4), (8, -4), (-4, -8), (4, -8), (-8, 8), (8, 8), (-8, -8), (8, -8), (0, 12), (-12, 0), (12, 0), (0, -12), (-4, 12),
        (4, 12), (-12, 4), (12, 4), (-12, -4), (12, -4), (-4, -12), (4, -12), (-8, 12), (8, 12), (-12, 8), (12, 8), (-12, -8), (12, -8),
        (-8, -12), (8, -12), (0, 16), (-16, 0), (16, 0), (0, -16), (-4, 16), (4, 16), (-16, 4), (16, 4), (-16, -4), (16, -4), (-4, -16),
        (4, -16), (-12, 12), (12, 12), (-12, -12), (12, -12), (-8, 16), (8, 16), (-16, 8), (16, 8), (-16, -8), (16, -8), (-8, -16),
        (8, -16), (0, 20), (-12, 16), (12, 16), (-16, 12), (16, 12), (-20, 0), (20, 0), (-16, -12), (16, -12), (-12, -16), (12, -16),
        (0, -20), (-4, 20), (4, 20), (-20, 4), (20, 4), (-20, -4), (20, -4), (-4, -20), (4, -20), (-8, 20), (8, 20), (-20, 8), (20, 8),
        (-20, -8), (20, -8), (-8, -20), (8, -20), (-16, 16), (16, 16), (-16, -16), (16, -16), (-12, 20), (12, 20), (-20, 12), (20, 12),
        (-20, -12), (20, -12), (-12, -20), (12, -20), (0, 24), (-24, 0), (24, 0), (0, -24), (-4, 24), (4, 24), (-24, 4), (24, 4), (-24, -4),
        (24, -4), (-4, -24), (4, -24), (-8, 24), (8, 24), (-24, 8), (24, 8), (-24, -8), (24, -8), (-8, -24), (8, -24), (-16, 20), (16, 20),
        (-20, 16), (20, 16), (-20, -16), (20, -16), (-16, -20), (16, -20), (-12, 24), (12, 24), (-24, 12), (24, 12), (-24, -12), (24, -12),
        (-12, -24), (12, -24), (-28, 0), (28, 0), (-20, 20), (20, 20), (-28, 4), (28, 4), (-28, -4), (28, -4), (-20, -20), (20, -20),
        (-16, 24), (16, 24), (-24, 16), (24, 16), (-24, -16), (24, -16), (-16, -24), (16, -24), (-28, 8), (28, 8), (-28, -8), (28, -8),
        (-28, 12), (28, 12), (-28, -12), (28, -12), (-20, 24), (20, 24), (-24, 20), (24, 20), (-24, -20), (24, -20), (-20, -24), (20, -24),
        (-32, 0), (32, 0), (-28, 16), (28, 16), (-32, 4), (32, 4), (-32, -4), (32, -4), (-28, -16), (28, -16), (-32, 8), (32, 8), (-32, -8),
        (32, -8), (-24, 24), (24, 24), (-24, -24), (24, -24), (-32, 12), (32, 12), (-32, -12), (32, -12), (-28, 20), (28, 20), (-28, -20),
        (28, -20), (-32, 16), (32, 16), (-32, -16), (32, -16), (-36, 0), (36, 0), (-36, 4), (36, 4), (-36, -4), (36, -4), (-28, 24),
        (28, 24), (-36, 8), (36, 8), (-36, -8), (36, -8), (-28, -24), (28, -24), (-32, 20), (32, 20), (-32, -20), (32, -20), (-36, 12),
        (36, 12), (-36, -12), (36, -12), (-36, 16), (36, 16), (-36, -16), (36, -16), (-32, 24), (32, 24), (-40, 0), (40, 0), (-32, -24),
        (32, -24), (-40, 4), (40, 4), (-40, -4), (40, -4), (-40, 8), (40, 8), (-40, -8), (40, -8), (-36, 20), (36, 20), (-36, -20),
        (36, -20), (-40, 12), (40, 12), (-40, -12), (40, -12), (-40, 16), (40, 16), (-40, -16), (40, -16), (-36, 24), (36, 24), (-36, -24),
        (36, -24), (-40, 20), (40, 20), (-40, -20), (40, -20), (-40, 24), (40, 24), (-40, -24), (40, -24),
    ];
}
use ring::RING;

/// DPI values above this are treated as this.
#[cfg_attr(verus_only, verus_verify)]
pub const DPI_MAX: u32 = 9600;

#[cfg(verus_only)]
verus! {

/// p / den, halves away from zero.
pub open spec fn round_away(p: int, den: int) -> int { if p >= 0 { (p + den / 2) / den } else { -((-p + den / 2) / den) } }

/// CSS translate() on one axis in physical px, for a label of the given length on that axis.
pub open spec fn shift_px(s: Shift, own: int, dpi: int) -> int {
    if s.pct { round_away(s.value * own, 100_000) } else { round_away(s.value * dpi, 96_000) }
}

/// Start of a segment pushed into lo..hi; when it does not fit, lo wins.
pub open spec fn pushed(v: int, len: int, lo: int, hi: int) -> int {
    let a = if v + len > hi { hi - len } else { v };
    if a < lo { lo } else { a }
}

pub open spec fn box_at(x: int, y: int, w: int, h: int, c: Rect) -> Rect {
    let (l, t) = (pushed(x, w, c.l as int, c.r as int), pushed(y, h, c.t as int, c.b as int));
    Rect { l: l as i32, t: t as i32, r: (l + w) as i32, b: (t + h) as i32 }
}

/// Where a label goes when nothing is in its way: the element's top-left corner plus the CSS shift, pushed into the canvas.
pub open spec fn start_box(el: Rect, size: Size, sx: Shift, sy: Shift, dpi: u32, canvas: Rect) -> Rect {
    let (w, h) = (clamp_to(size.w as int, 0, SIZE_MAX as int), clamp_to(size.h as int, 0, SIZE_MAX as int));
    let d = if dpi > DPI_MAX { DPI_MAX as int } else { dpi as int };
    box_at(saned(el).l + shift_px(sx, w, d), saned(el).t + shift_px(sy, h, d), w, h, saned(canvas))
}

pub open spec fn sized(b: Rect, w: int, h: int) -> bool { b.r - b.l == w && b.b - b.t == h }

pub open spec fn fits(w: int, h: int, canvas: Rect) -> bool { w <= canvas.r - canvas.l && h <= canvas.b - canvas.t }

/// `b` overlaps none of the first n boxes.
pub open spec fn clear(boxes: Seq<Rect>, n: int, b: Rect) -> bool { forall|j: int| 0 <= j < n ==> !hit(#[trigger] boxes[j], b) }

/// Spot k of the last-resort ring around `start`.
pub closed spec fn ring_spot(start: Rect, k: int) -> Rect {
    let (dx, dy) = RING@[k];
    Rect { l: (start.l + dx) as i32, t: (start.t + dy) as i32, r: (start.r + dx) as i32, b: (start.b + dy) as i32 }
}

/// Box n overlaps no earlier box, unless the start position and every ring spot inside the canvas are taken: then it stays at the start.
pub open spec fn settled(boxes: Seq<Rect>, n: int, start: Rect, canvas: Rect) -> bool {
    clear(boxes, n, boxes[n]) || {
        &&& boxes[n] == start
        &&& !clear(boxes, n, start)
        &&& forall|k: int| 0 <= k < 272 && inside(#[trigger] ring_spot(start, k), canvas) ==> !clear(boxes, n, ring_spot(start, k))
    }
}

/// A legal position for a label of start's size: inside the canvas whenever start is.
spec fn legal(b: Rect, start: Rect, canvas: Rect) -> bool {
    box_ok(b) && sized(b, start.r - start.l, start.b - start.t) && (inside(start, canvas) ==> inside(b, canvas))
}

impl Grid {
    /// The grid files exactly these boxes.
    spec fn holds(&self, boxes: Seq<Rect>) -> bool {
        &&& self.wf()
        &&& forall|j: int| 0 <= j < boxes.len() ==> self.has(#[trigger] boxes[j])
        &&& forall|o: Rect| #[trigger] self.knows(o) ==> boxes.contains(o)
    }

    spec fn blocked(&self, b: Rect) -> bool { exists|k: Rect| #[trigger] self.knows(k) && hit(k, b) }

    proof fn verdict(&self, boxes: Seq<Rect>, b: Rect)
        requires self.holds(boxes),
        ensures self.free(b) ==> clear(boxes, boxes.len() as int, b), self.blocked(b) ==> !clear(boxes, boxes.len() as int, b),
    {
        if self.blocked(b) {
            let k = choose|k: Rect| #[trigger] self.knows(k) && hit(k, b);
            let j = choose|j: int| 0 <= j < boxes.len() && boxes[j] == k;
            assert(hit(boxes[j], b));
        }
    }
}

/// Placing one more box changes nothing for the earlier ones.
proof fn clear_push(boxes: Seq<Rect>, x: Rect, n: int, b: Rect)
    requires 0 <= n <= boxes.len(),
    ensures clear(boxes.push(x), n, b) == clear(boxes, n, b),
{
    if clear(boxes.push(x), n, b) {
        assert forall|j: int| 0 <= j < n implies !hit(#[trigger] boxes[j], b) by { assert(boxes.push(x)[j] == boxes[j]); }
    }
}

proof fn settled_push(boxes: Seq<Rect>, x: Rect, n: int, start: Rect, canvas: Rect)
    requires 0 <= n < boxes.len(), settled(boxes, n, start, canvas),
    ensures settled(boxes.push(x), n, start, canvas),
{
    clear_push(boxes, x, n, boxes[n]);
    clear_push(boxes, x, n, start);
    assert forall|k: int| 0 <= k < 272 && !clear(boxes, n, #[trigger] ring_spot(start, k))
        implies !clear(boxes.push(x), n, ring_spot(start, k)) by {
        clear_push(boxes, x, n, ring_spot(start, k));
    }
}

/// The new box is settled: it is free, or it is the start and every candidate that must be ruled out is blocked.
proof fn settled_new(g: &Grid, boxes: Seq<Rect>, b: Rect, start: Rect, canvas: Rect)
    requires
        g.holds(boxes),
        g.free(b) || {
            &&& b == start
            &&& g.blocked(start)
            &&& forall|k: int| 0 <= k < 272 && inside(#[trigger] ring_spot(start, k), canvas) ==> g.blocked(ring_spot(start, k))
        },
    ensures settled(boxes.push(b), boxes.len() as int, start, canvas),
{
    let n = boxes.len() as int;
    g.verdict(boxes, b);
    clear_push(boxes, b, n, b);
    if !g.free(b) {
        assert forall|k: int| 0 <= k < 272 && inside(#[trigger] ring_spot(start, k), canvas)
            implies !clear(boxes.push(b), n, ring_spot(start, k)) by {
            g.verdict(boxes, ring_spot(start, k));
            clear_push(boxes, b, n, ring_spot(start, k));
        }
    }
}

}

#[cfg_attr(verus_only, verus_spec(r =>
    requires -0x2000_0000_0000 <= p <= 0x2000_0000_0000, 0 < den <= 100_000,
    ensures r == round_away(p as int, den as int), -0x4000_0000_0000 <= r <= 0x4000_0000_0000,
))]
fn div_round(p: i64, den: i64) -> i64 {
    let a = if p >= 0 { p } else { -p } + den / 2;
    proof! { assert(0 <= a as int / den as int <= a) by (nonlinear_arith) requires a >= 0, den > 0; }
    if p >= 0 {
        a / den
    } else {
        -(a / den)
    }
}

#[cfg_attr(verus_only, verus_spec(r =>
    requires 0 <= own <= SIZE_MAX, dpi <= DPI_MAX,
    ensures r == shift_px(s, own as int, dpi as int), -0x4000_0000_0000 <= r <= 0x4000_0000_0000,
))]
fn shift(s: Shift, own: i32, dpi: u32) -> i64 {
    let (by, den) = if s.pct { (own as i64, 100_000) } else { (dpi as i64, 96_000) };
    let v = s.value as i64;
    proof! { assert(-0x2000_0000_0000 <= v * by <= 0x2000_0000_0000) by (nonlinear_arith) requires -0x8000_0000 <= v <= 0x8000_0000,
    0 <= by <= 9600; }
    div_round(v * by, den)
}

/// Space between a label and the one it was moved past: 1 CSS px, rounded with halves to even, at least 1.
#[cfg_attr(verus_only, verus_spec(r => requires dpi <= DPI_MAX, ensures 1 <= r <= 101))]
fn gap_px(dpi: u32) -> i32 {
    let (q, rem) = (dpi / 96, dpi % 96);
    let up = rem > 48 || (rem == 48 && q % 2 == 1);
    (q as i32 + if up { 1 } else { 0 }).max(1)
}

#[cfg_attr(verus_only, verus_spec(r =>
    requires -0x8000_0000_0000 <= v <= 0x8000_0000_0000, 0 <= len <= SIZE_MAX, -COORD <= lo <= COORD, -COORD <= hi <= COORD,
    ensures r == pushed(v as int, len as int, lo as int, hi as int), lo <= r <= COORD, len <= hi - lo ==> r + len <= hi,
))]
fn push_into(v: i64, len: i32, lo: i32, hi: i32) -> i32 {
    let v = if v + len as i64 > hi as i64 { hi as i64 - len as i64 } else { v };
    if v < lo as i64 {
        lo
    } else {
        v as i32
    }
}

#[cfg_attr(verus_only, verus_spec(r =>
    requires
        -0x8000_0000_0000 <= x <= 0x8000_0000_0000, -0x8000_0000_0000 <= y <= 0x8000_0000_0000,
        0 <= w <= SIZE_MAX, 0 <= h <= SIZE_MAX, rect_ok(*c),
    ensures
        r == box_at(x as int, y as int, w as int, h as int, *c), box_ok(r), sized(r, w as int, h as int),
        c.l <= r.l <= COORD, c.t <= r.t <= COORD, fits(w as int, h as int, *c) ==> inside(r, *c),
))]
fn clamped_box(x: i64, y: i64, w: i32, h: i32, c: &Rect) -> Rect {
    let (l, t) = (push_into(x, w, c.l, c.r), push_into(y, h, c.t, c.b));
    Rect { l, t, r: l + w, b: t + h }
}

/// Moves `from` right past whatever blocks it, up to `limit` and the canvas edge.
#[cfg_attr(verus_only, verus_spec(r =>
    requires g.wf(), box_ok(from), from.r - from.l <= SIZE_MAX, 1 <= gap <= 101, rect_ok(*canvas),
    ensures
        r matches Some(b) ==> g.free(b) && box_ok(b) && sized(b, from.r - from.l, from.b - from.t) && (inside(from, *canvas)
            ==> inside(b, *canvas)),
        r is None ==> g.blocked(from),
))]
fn shift_right(g: &Grid, from: Rect, limit: i32, gap: i32, canvas: &Rect) -> Option<Rect> {
    let w = from.r - from.l;
    let mut c = from;
    let mut tries = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant
            g.wf(), box_ok(from), box_ok(c), w == from.r - from.l, 0 <= w <= SIZE_MAX, 1 <= gap <= 101, rect_ok(*canvas),
            sized(c, from.r - from.l, from.b - from.t), inside(from, *canvas) ==> inside(c, *canvas),
            tries == 0 ==> c == from, tries > 0 ==> g.blocked(from), 0 <= tries <= 64,
        decreases 64 - tries,
    ))]
    while tries < 64 {
        let Some(k) = g.find(&c) else { return Some(c) };
        proof! { assert(g.blocked(c)); }
        let x = k.r + gap;
        if x > limit || x + w > canvas.r {
            return None;
        }
        c = Rect { l: x, t: c.t, r: x + w, b: c.b };
        tries += 1;
    }
    None
}

#[cfg_attr(verus_only, verus_spec(r => ensures r ==> exists|j: int| 0 <= j < boxes@.len() && hit(#[trigger] boxes@[j], *b)))]
fn hits_any(boxes: &[Rect], b: &Rect) -> bool {
    for i in 0..boxes.len() {
        if overlaps(&boxes[i], b) {
            return true;
        }
    }
    false
}

/// The first free candidate: right of the start, the next rows inside the element, its bottom-left corner, the ring.
#[cfg_attr(verus_only, verus_spec(r =>
    requires
        g.wf(), rect_ok(*el), rect_ok(*canvas), box_ok(start), 1 <= gap <= 101,
        start.r - start.l <= SIZE_MAX, start.b - start.t <= SIZE_MAX,
        canvas.l <= start.l <= COORD, canvas.t <= start.t <= COORD,
    ensures
        r matches Some(b) ==> g.free(b) && legal(b, start, *canvas),
        r is None ==> g.blocked(start) && forall|k: int| 0 <= k < 272 && inside(#[trigger] ring_spot(start, k), *canvas)
            ==> g.blocked(ring_spot(start, k)),
))]
fn free_spot(g: &Grid, el: &Rect, start: Rect, gap: i32, canvas: &Rect) -> Option<Rect> {
    let (w, h) = (start.r - start.l, start.b - start.t);
    let limit = el.r + (el.r - el.l).max(0) / 2;
    let right = shift_right(g, start, limit, gap, canvas);
    if right.is_some() {
        return right;
    }
    let mut row = 1;
    let mut y = start.t + h;
    #[cfg_attr(verus_only, verus_spec(
        invariant
            g.wf(), rect_ok(*el), rect_ok(*canvas), box_ok(start), 1 <= gap <= 101, w == start.r - start.l, h == start.b - start.t,
            0 <= w <= SIZE_MAX, 0 <= h <= SIZE_MAX, start.t <= y <= COORD + SIZE_MAX, 1 <= row <= 9,
        decreases 9 - row,
    ))]
    while row <= 8 && y < el.b && y + h <= canvas.b {
        let spot = shift_right(g, Rect { l: start.l, t: y, r: start.r, b: y + h }, limit, gap, canvas);
        if spot.is_some() {
            return spot;
        }
        y += h;
        row += 1;
    }
    let corner = shift_right(g, clamped_box(el.l as i64, el.b as i64 - h as i64, w, h, canvas), limit, gap, canvas);
    if corner.is_some() {
        return corner;
    }
    let mut k = 0;
    let mut seen: Vec<Rect> = Vec::new(); // the few boxes nearby block one spot after the other
    #[cfg_attr(verus_only, verus_spec(
        invariant
            g.wf(), rect_ok(*canvas), box_ok(start), canvas.l <= start.l <= COORD, canvas.t <= start.t <= COORD,
            start.r - start.l <= SIZE_MAX, start.b - start.t <= SIZE_MAX, k <= 272,
            forall|j: int| 0 <= j < seen@.len() ==> g.knows(#[trigger] seen@[j]),
            forall|j: int| 0 <= j < k && inside(#[trigger] ring_spot(start, j), *canvas) ==> g.blocked(ring_spot(start, j)),
        decreases 272 - k,
    ))]
    while k < 272 {
        let (dx, dy) = (RING[k].0 as i32, RING[k].1 as i32);
        let b = Rect { l: start.l + dx, t: start.t + dy, r: start.r + dx, b: start.b + dy };
        proof! { assert(b == ring_spot(start, k as int)); }
        if contains(canvas, &b) && !hits_any(&seen, &b) {
            let Some(blocker) = g.find(&b) else { return Some(b) };
            seen.push(blocker);
        }
        k += 1;
    }
    None
}

/// The longest side of any label.
#[cfg_attr(verus_only, verus_spec(r => ensures 0 <= r <= SIZE_MAX))]
fn longest(sizes: &[Size]) -> i32 {
    let mut m = 0;
    #[cfg_attr(verus_only, verus_spec(invariant 0 <= m <= SIZE_MAX))]
    for i in 0..sizes.len() {
        m = clamp(sizes[i].w.max(sizes[i].h), m, SIZE_MAX);
    }
    m
}

/// Boxes in the order of `elems`; sizes beyond the shorter slice are ignored.
///
/// Start = the element's top-left corner plus the CSS shift, pushed into the canvas. If that is taken: right past the blockers (up to
/// half the element's width beyond its right edge), the next rows inside the element, its bottom-left corner, the nearest spot around
/// the start. The first free candidate wins; if none is free the label stays at the start.
#[cfg_attr(verus_only, verus_spec(r => ensures
    r@.len() == if elems@.len() < sizes@.len() { elems@.len() } else { sizes@.len() },
    forall|i: int| 0 <= i < r@.len()
        ==> sized(#[trigger] r@[i], clamp_to(sizes@[i].w as int, 0, SIZE_MAX as int), clamp_to(sizes@[i].h as int, 0, SIZE_MAX as int)),
    forall|i: int| 0 <= i < r@.len() && fits(#[trigger] r@[i].r - r@[i].l, r@[i].b - r@[i].t, saned(canvas))
        ==> inside(r@[i], saned(canvas)),
    forall|i: int| 0 <= i < r@.len() ==> #[trigger] settled(r@, i, start_box(elems@[i], sizes@[i], sx, sy, dpi, canvas), saned(canvas)),
))]
pub fn place(elems: &[Rect], sizes: &[Size], sx: Shift, sy: Shift, dpi: u32, canvas: Rect) -> Vec<Rect> {
    let n = elems.len().min(sizes.len());
    let res = dpi.min(DPI_MAX);
    let gap = gap_px(res);
    let area = sane(&canvas);
    let mut grid = Grid::new(&area, longest(sizes));
    let mut out: Vec<Rect> = Vec::with_capacity(n);
    #[cfg_attr(verus_only, verus_spec(invariant
        out@.len() == i, n <= elems@.len(), n <= sizes@.len(), res == if dpi > DPI_MAX { DPI_MAX } else { dpi }, 1 <= gap <= 101,
        rect_ok(area), area == saned(canvas), grid.holds(out@),
        forall|j: int| 0 <= j < i
            ==> sized(#[trigger] out@[j], clamp_to(sizes@[j].w as int, 0, SIZE_MAX as int), clamp_to(sizes@[j].h as int, 0, SIZE_MAX as int)),
        forall|j: int| 0 <= j < i && fits(#[trigger] out@[j].r - out@[j].l, out@[j].b - out@[j].t, area) ==> inside(out@[j], area),
        forall|j: int| 0 <= j < i ==> #[trigger] settled(out@, j, start_box(elems@[j], sizes@[j], sx, sy, dpi, canvas), area),
    ))]
    for i in 0..n {
        let el = sane(&elems[i]);
        let (w, h) = (clamp(sizes[i].w, 0, SIZE_MAX), clamp(sizes[i].h, 0, SIZE_MAX));
        let start = clamped_box(el.l as i64 + shift(sx, w, res), el.t as i64 + shift(sy, h, res), w, h, &area);
        let spot = free_spot(&grid, &el, start, gap, &area);
        let b = spot.unwrap_or(start);
        proof! {
            push_contains(out@, b);
            settled_new(&grid, out@, b, start, area);
            assert forall|j: int| 0 <= j < i
                implies #[trigger] settled(out@.push(b), j, start_box(elems@[j], sizes@[j], sx, sy, dpi, canvas), area) by {
                settled_push(out@, b, j, start_box(elems@[j], sizes@[j], sx, sy, dpi, canvas), area);
            }
        }
        grid.add(b);
        out.push(b);
    }
    out
}
