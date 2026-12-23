//! From raw UI elements to the final, ordered list of hints.
#![allow(clippy::needless_range_loop)] // Verus proves index loops, not iterators

use crate::geom::Rect;
use crate::labels::MAX_COUNT;
use crate::place::{sane, Buckets, COORD};
#[cfg(verus_only)]
use crate::{
    geom::inside,
    place::{push_contains, rect_ok, saned},
};
#[cfg(verus_only)]
use vstd::{
    arithmetic::div_mod::{lemma_div_is_ordered, lemma_fundamental_div_mod_converse},
    prelude::*,
    seq_lib::{to_multiset_build, to_multiset_contains, to_multiset_insert},
};

#[cfg_attr(verus_only, verus_verify)]
pub const INVOKE: u8 = 1;
#[cfg_attr(verus_only, verus_verify)]
pub const TOGGLE: u8 = 2;
#[cfg_attr(verus_only, verus_verify)]
pub const SELECT: u8 = 4;
#[cfg_attr(verus_only, verus_verify)]
pub const EXPAND: u8 = 8;

/// One UI element. `kind` = UIA control type id (50000..), `src` = the caller's index of the live element.
#[cfg_attr(verus_only, verus_verify)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Elem {
    pub rect: Rect,
    pub kind: u32,
    pub pats: u8,
    pub focusable: bool,
    pub src: u32,
}

/// UIA control type ids.
pub mod kind {
    #[cfg(verus_only)]
    use vstd::prelude::*;
    macro_rules! ids {
        ($($name:ident = $id:literal)*) => { $(#[cfg_attr(verus_only, verus_verify)] pub const $name: u32 = $id;)* };
    }
    ids! {
        BUTTON = 50000 CHECK_BOX = 50002 COMBO_BOX = 50003 EDIT = 50004 HYPERLINK = 50005 IMAGE = 50006 LIST_ITEM = 50007 MENU_ITEM = 50011
        RADIO_BUTTON = 50013 TAB_ITEM = 50019 TEXT = 50020 TREE_ITEM = 50024 CUSTOM = 50025 THUMB = 50027 DATA_ITEM = 50029
        SPLIT_BUTTON = 50031 HEADER_ITEM = 50035
    }
}
use kind::{
    BUTTON, CHECK_BOX, COMBO_BOX, CUSTOM, DATA_ITEM, EDIT, HEADER_ITEM, HYPERLINK, IMAGE, LIST_ITEM, MENU_ITEM, RADIO_BUTTON, SPLIT_BUTTON,
    TAB_ITEM, TEXT, THUMB, TREE_ITEM,
};

/// Rects whose edges all differ by at most this many px are the same element.
#[cfg_attr(verus_only, verus_verify)]
pub const SAME_TOL: i32 = 2;
/// Elements whose tops are within this many px of the row's topmost element share a row.
#[cfg_attr(verus_only, verus_verify)]
pub const ROW_TOL: i32 = 6;

// ---------------------------------------------------------------- what is computed

#[cfg(verus_only)]
verus! {

pub open spec fn item_kind(kind: u32) -> bool { kind == LIST_ITEM || kind == TREE_ITEM || kind == DATA_ITEM }

pub open spec fn clickable(e: Elem) -> bool {
    e.kind != THUMB && (item_kind(e.kind) || e.kind == BUTTON || e.kind == HYPERLINK || e.kind == MENU_ITEM || e.kind == TAB_ITEM
        || e.kind == CHECK_BOX || e.kind == RADIO_BUTTON || e.kind == COMBO_BOX || e.kind == EDIT || e.kind == SPLIT_BUTTON
        || e.kind == HEADER_ITEM || e.pats & 15 != 0)
}

pub open spec fn full(r: Rect) -> bool { r.l < r.r && r.t < r.b }

/// The element with its rect cut to the visible area.
pub open spec fn cut(e: Elem, visible: Rect) -> Elem {
    let (a, v) = (saned(e.rect), saned(visible));
    let rect = Rect {
        l: if a.l > v.l { a.l } else { v.l },
        t: if a.t > v.t { a.t } else { v.t },
        r: if a.r < v.r { a.r } else { v.r },
        b: if a.b < v.b { a.b } else { v.b },
    };
    Elem { rect, kind: e.kind, pats: e.pats, focusable: e.focusable, src: e.src }
}

pub open spec fn usable(e: Elem, visible: Rect) -> bool { clickable(e) && full(cut(e, visible).rect) }

pub open spec fn close(a: i32, b: i32) -> bool { a - b <= SAME_TOL && b - a <= SAME_TOL }

pub open spec fn near(a: Rect, b: Rect) -> bool { close(a.l, b.l) && close(a.t, b.t) && close(a.r, b.r) && close(a.b, b.b) }

/// The last of the first n elements whose rect is nearly r, or -1.
pub open spec fn last_near(kept: Seq<Elem>, n: int, r: Rect) -> int
    decreases n,
{
    if n <= 0 { -1 } else if near(kept[n - 1].rect, r) { n - 1 } else { last_near(kept, n - 1, r) }
}

/// A row's cell of the same size: nothing of its own to act on, while acting on the row opens it.
pub open spec fn same_size_cell(row: Elem, e: Elem) -> bool {
    item_kind(row.kind) && (e.kind == EDIT || e.kind == TEXT || e.kind == IMAGE) && e.pats & 15 == 0
}

/// Pass 1: usable elements in tree order; a near-identical later one (= more specific) takes the place of the last such earlier one,
/// unless it is only the cell of that row.
pub open spec fn deduped(raws: Seq<Elem>, visible: Rect) -> Seq<Elem>
    decreases raws.len(),
{
    if raws.len() == 0 {
        Seq::empty()
    } else {
        let kept = deduped(raws.drop_last(), visible);
        let e = cut(raws.last(), visible);
        let twin = last_near(kept, kept.len() as int, e.rect);
        if !usable(raws.last(), visible) {
            kept
        } else if twin < 0 {
            kept.push(e)
        } else if same_size_cell(kept[twin], e) {
            kept
        } else {
            kept.update(twin, e)
        }
    }
}

/// Cells of a list row: no action of their own. A focusable Edit is a real input.
pub open spec fn passive(e: Elem) -> bool {
    (e.kind == DATA_ITEM || e.kind == EDIT || e.kind == TEXT || e.kind == IMAGE || e.kind == CUSTOM) && e.pats & 11 == 0
        && !(e.kind == EDIT && e.focusable)
}

/// r lies in the row (1 px of slack) and is not the row itself.
pub open spec fn covers(row: Rect, r: Rect) -> bool {
    row != r && row.l - 1 <= r.l && row.t - 1 <= r.t && r.r <= row.r + 1 && r.b <= row.b + 1
}

pub open spec fn in_row(list: Seq<Elem>, r: Rect) -> bool {
    exists|j: int| 0 <= j < list.len() && item_kind(list[j].kind) && covers((#[trigger] list[j]).rect, r)
}

/// Pass 2: one hint per list row, plus the real controls in it.
pub open spec fn without_cells(list: Seq<Elem>) -> Seq<Elem> { list.filter(keeps(list)) }

pub open spec fn keeps(list: Seq<Elem>) -> spec_fn(Elem) -> bool { |e: Elem| !(passive(e) && in_row(list, e.rect)) }

/// Element i in the row starting at `a` is read before element j in the row starting at `b`: the row is higher up by more than
/// ROW_TOL, or it is the same row and (left, top, element order) is smaller.
pub open spec fn before(list: Seq<Elem>, a: int, i: int, b: int, j: int) -> bool {
    let (p, q) = (list[i].rect, list[j].rect);
    a + ROW_TOL < b || a == b && (p.l < q.l || p.l == q.l && (p.t < q.t || p.t == q.t && i < j))
}

/// Pass 3: `order` is the list's indices in reading order, `rows[p]` the top of the row that position p is in.
/// A row starts at its topmost element and takes everything whose top is at most ROW_TOL lower.
pub open spec fn reading_order(list: Seq<Elem>, order: Seq<int>, rows: Seq<int>) -> bool {
    &&& order.len() == list.len() && rows.len() == list.len() && order.no_duplicates()
    &&& forall|p: int| 0 <= p < order.len()
        ==> 0 <= #[trigger] order[p] < list.len() && rows[p] <= list[order[p]].rect.t <= rows[p] + ROW_TOL
    &&& forall|p: int, q: int| 0 <= p < q < order.len() ==> before(list, rows[p], #[trigger] order[p], rows[q], #[trigger] order[q])
    &&& forall|p: int| 0 <= p < rows.len() ==> #[trigger] row_opened(list, order, rows, p)
}

/// Some element of position p's row has its top exactly at the row's top.
pub open spec fn row_opened(list: Seq<Elem>, order: Seq<int>, rows: Seq<int>, p: int) -> bool {
    exists|q: int| 0 <= q < order.len() && rows[q] == rows[p] && list[#[trigger] order[q]].rect.t == rows[p]
}

/// `out` is the start of the list in reading order.
pub open spec fn is_reading(list: Seq<Elem>, out: Seq<Elem>) -> bool {
    exists|order: Seq<int>, rows: Seq<int>| #[trigger] reading_order(list, order, rows) && out.len() <= list.len()
        && forall|p: int| 0 <= p < out.len() ==> #[trigger] out[p] == list[order[p]]
}

/// Everything but the rect is copied from one usable input element; the rect is that element's, cut to the visible area.
pub open spec fn from_input(e: Elem, raws: Seq<Elem>, visible: Rect) -> bool {
    exists|j: int| 0 <= j < raws.len() && usable(#[trigger] raws[j], visible) && e == cut(raws[j], visible)
}

}

/// List/tree/data item: acting on it means "open", not "select".
#[cfg_attr(verus_only, verus_spec(r => ensures r == item_kind(kind)))]
pub fn is_item(kind: u32) -> bool {
    kind == LIST_ITEM || kind == TREE_ITEM || kind == DATA_ITEM
}

#[cfg_attr(verus_only, verus_spec(r => ensures r == clickable(*e)))]
fn is_clickable(e: &Elem) -> bool {
    let k = e.kind;
    let kinds = k == BUTTON || k == HYPERLINK || k == MENU_ITEM || k == TAB_ITEM || k == CHECK_BOX || k == RADIO_BUTTON;
    let more = k == COMBO_BOX || k == EDIT || k == SPLIT_BUTTON || k == HEADER_ITEM;
    k != THUMB && (kinds || more || is_item(k) || e.pats & 15 != 0)
}

#[cfg_attr(verus_only, verus_spec(r => ensures r == passive(*e)))]
fn is_passive(e: &Elem) -> bool {
    let k = e.kind;
    (k == DATA_ITEM || k == EDIT || k == TEXT || k == IMAGE || k == CUSTOM) && e.pats & 11 == 0 && !(k == EDIT && e.focusable)
}

#[cfg_attr(verus_only, verus_spec(r => ensures r == same_size_cell(*row, *e)))]
fn is_same_size_cell(row: &Elem, e: &Elem) -> bool {
    is_item(row.kind) && (e.kind == EDIT || e.kind == TEXT || e.kind == IMAGE) && e.pats & 15 == 0
}

/// `visible` is already sane.
#[cfg_attr(verus_only, verus_spec(r => requires rect_ok(*visible), ensures r == cut(*e, *visible), rect_ok(r.rect)))]
fn cut_to(e: &Elem, visible: &Rect) -> Elem {
    let a = sane(&e.rect);
    let rect = Rect { l: a.l.max(visible.l), t: a.t.max(visible.t), r: a.r.min(visible.r), b: a.b.min(visible.b) };
    Elem { rect, kind: e.kind, pats: e.pats, focusable: e.focusable, src: e.src }
}

#[cfg_attr(verus_only, verus_spec(r => requires rect_ok(*a), rect_ok(*b), ensures r == near(*a, *b)))]
fn nearly_same(a: &Rect, b: &Rect) -> bool {
    (a.l - b.l).max(b.l - a.l) <= SAME_TOL
        && (a.t - b.t).max(b.t - a.t) <= SAME_TOL
        && (a.r - b.r).max(b.r - a.r) <= SAME_TOL
        && (a.b - b.b).max(b.b - a.b) <= SAME_TOL
}

// ---------------------------------------------------------------- pass 1: dedupe

const TILE: i32 = 16;

/// Kept elements filed by the 16 px tile of their top-left corner, so that a near-identical rect is found without a full scan.
/// An element that was replaced may still be filed under its old tile as well.
#[cfg_attr(verus_only, verus_verify)]
struct Corners {
    slots: Buckets<usize>,
    count: usize,
}

#[cfg(verus_only)]
verus! {

spec fn tile_of(v: int) -> int { (v + COORD + SAME_TOL) / TILE as int }

spec fn slot_no(tx: int, ty: int, count: int) -> int { (ty * 8191 + tx) % count }

spec fn home(r: Rect, count: int) -> int { slot_no(tile_of(r.l as int), tile_of(r.t as int), count) }

impl Corners {
    spec fn wf(&self, kept: Seq<Elem>) -> bool {
        &&& self.slots.wf() && self.count > 0 && self.slots.cells() == self.count
        &&& forall|i: int| 0 <= i < self.slots.entries().len() ==> (#[trigger] self.slots.entries()[i]).1 < kept.len()
        &&& forall|k: int| 0 <= k < kept.len() ==> self.files(#[trigger] kept[k].rect, k)
        &&& forall|k: int| 0 <= k < kept.len() ==> rect_ok(#[trigger] kept[k].rect)
    }

    /// Element k is found under the tile of r.
    spec fn files(&self, r: Rect, k: int) -> bool { self.slots.entries().contains((home(r, self.count as int), k as usize)) }
}

/// Cutting to the visible rect is the same before and after clamping it.
proof fn same_area(raws: Seq<Elem>, visible: Rect)
    ensures deduped(raws, visible) == deduped(raws, saned(visible)), forall|e: Elem| #[trigger] cut(e, saned(visible)) == cut(e, visible),
    decreases raws.len(),
{
    if raws.len() > 0 {
        same_area(raws.drop_last(), visible);
        assert(cut(raws.last(), saned(visible)) == cut(raws.last(), visible));
    }
}

proof fn tile_order(a: int, b: int)
    requires -COORD - SAME_TOL <= a <= b <= COORD + SAME_TOL,
    ensures 0 <= tile_of(a) <= tile_of(b) <= 125_001, b - a <= 2 * SAME_TOL ==> tile_of(b) <= tile_of(a) + 1,
{
}

proof fn last_near_is(kept: Seq<Elem>, n: int, r: Rect, at: int)
    requires
        -1 <= at < n <= kept.len(), at >= 0 ==> near(kept[at].rect, r),
        forall|k: int| at < k < n ==> !near(#[trigger] kept[k].rect, r),
    ensures last_near(kept, n, r) == at,
    decreases n,
{
    if n > 0 && at < n - 1 {
        last_near_is(kept, n - 1, r, at);
    }
}

}

#[cfg_attr(verus_only, verus_spec(r =>
    requires -COORD - SAME_TOL <= v <= COORD + SAME_TOL, ensures r == tile_of(v as int), r <= 125_001,
))]
fn tile(v: i32) -> usize {
    ((v + COORD + SAME_TOL) / TILE) as usize
}

#[cfg_attr(verus_only, verus_spec(r =>
    requires tx <= 125_001, ty <= 125_001, count > 0, ensures r == slot_no(tx as int, ty as int, count as int), r < count,
))]
fn slot(tx: usize, ty: usize, count: usize) -> usize {
    (ty * 8191 + tx) % count
}

#[cfg_attr(verus_only, verus_verify)]
impl Corners {
    /// Room for about n elements.
    #[cfg_attr(verus_only, verus_spec(r => ensures r.wf(Seq::empty())))]
    fn new(n: usize) -> Corners {
        let count = n.min(65_536) * 2 + 1;
        Corners { slots: Buckets::new(count), count }
    }

    /// 1 + the largest index >= `best` in this slot whose rect is nearly r; `best` if there is none.
    #[cfg_attr(verus_only, verus_spec(b =>
        requires self.wf(kept@), rect_ok(*r), cell < self.count, best <= kept@.len(),
        ensures
            best <= b <= kept@.len(), b > best ==> near(kept@[b - 1].rect, *r),
            forall|k: int| b <= k < kept@.len() && #[trigger] self.slots.entries().contains((cell as int, k as usize))
                ==> !near(kept@[k].rect, *r),
    ))]
    fn search(&self, kept: &[Elem], r: &Rect, cell: usize, best: usize) -> usize {
        let mut b = best;
        proof! { assert(kept@.len() == kept.len()); }
        let mut i = self.slots.first(cell);
        #[cfg_attr(verus_only, verus_spec(
            invariant
                self.wf(kept@), rect_ok(*r), i <= self.slots.entries().len(), best <= b <= kept@.len() <= usize::MAX,
                i < self.slots.entries().len() ==> self.slots.entries()[i as int].0 == cell,
                b > best ==> near(kept@[b - 1].rect, *r),
                forall|n: int| 0 <= n < i && (#[trigger] self.slots.entries()[n]).0 == cell && self.slots.entries()[n].1 >= b
                    ==> !near(kept@[self.slots.entries()[n].1 as int].rect, *r),
            ensures i == self.slots.entries().len(),
            decreases self.slots.entries().len() - i,
        ))]
        while let Some(k) = self.slots.get(i) {
            if k >= b && nearly_same(&kept[k].rect, r) {
                b = k + 1;
            }
            i = self.slots.next(i);
        }
        b
    }

    /// The last kept element whose rect is nearly r.
    #[cfg_attr(verus_only, verus_spec(at =>
        requires self.wf(kept@), rect_ok(*r),
        ensures
            at matches Some(k) ==> k < kept@.len() && last_near(kept@, kept@.len() as int, *r) == k,
            at is None ==> last_near(kept@, kept@.len() as int, *r) == -1,
    ))]
    fn twin(&self, kept: &[Elem], r: &Rect) -> Option<usize> {
        let (x0, x1) = (tile(r.l - SAME_TOL), tile(r.l + SAME_TOL));
        let (y0, y1) = (tile(r.t - SAME_TOL), tile(r.t + SAME_TOL));
        proof! {
            tile_order(r.l - SAME_TOL, r.l + SAME_TOL);
            tile_order(r.t - SAME_TOL, r.t + SAME_TOL);
        }
        let mut b = self.search(kept, r, slot(x0, y0, self.count), 0);
        if x1 > x0 {
            b = self.search(kept, r, slot(x1, y0, self.count), b);
        }
        if y1 > y0 {
            b = self.search(kept, r, slot(x0, y1, self.count), b);
            if x1 > x0 {
                b = self.search(kept, r, slot(x1, y1, self.count), b);
            }
        }
        proof! {
            assert forall|k: int| b <= k < kept@.len() implies !near(#[trigger] kept@[k].rect, *r) by {
                let a = kept@[k].rect;
                if near(a, *r) {
                    tile_order(r.l - SAME_TOL, a.l as int);
                    tile_order(a.l as int, r.l + SAME_TOL);
                    tile_order(r.t - SAME_TOL, a.t as int);
                    tile_order(a.t as int, r.t + SAME_TOL);
                    assert(self.files(a, k));
                }
            }
            last_near_is(kept@, kept@.len() as int, *r, b - 1);
        }
        if b > 0 {
            Some(b - 1)
        } else {
            None
        }
    }

    /// Adds e to the kept elements: in the place of its last near-identical one, or at the end. The cell of a kept row is left out.
    #[cfg_attr(verus_only, verus_spec(
        requires old(self).wf(old(kept)@), rect_ok(e.rect),
        ensures
            final(self).wf(final(kept)@),
            final(kept)@ == {
                let twin = last_near(old(kept)@, old(kept)@.len() as int, e.rect);
                if twin < 0 { old(kept)@.push(e) } else if same_size_cell(old(kept)@[twin], e) { old(kept)@ } else { old(kept)@.update(twin, e) }
            },
    ))]
    fn put(&mut self, kept: &mut Vec<Elem>, e: Elem) {
        let to = slot(tile(e.rect.l), tile(e.rect.t), self.count);
        let (k, from) = match self.twin(kept, &e.rect) {
            Some(k) if is_same_size_cell(&kept[k], &e) => return,
            Some(k) => (k, slot(tile(kept[k].rect.l), tile(kept[k].rect.t), self.count)),
            None => (kept.len(), self.count),
        };
        if to != from {
            proof! { push_contains(self.slots.entries(), (to as int, k)); }
            self.slots.add(to, k);
        }
        if k < kept.len() {
            kept[k] = e;
        } else {
            kept.push(e);
        }
        proof! {
            assert(kept@.len() == kept.len());
            assert(self.files(e.rect, k as int));
            assert forall|j: int| 0 <= j < kept@.len() implies self.files(#[trigger] kept@[j].rect, j) by {
                if j != k {
                    assert(kept@[j] == old(kept)@[j]);
                    assert(old(self).files(old(kept)@[j].rect, j));
                }
            }
        }
    }
}

#[cfg_attr(verus_only, verus_spec(r =>
    requires rect_ok(*visible),
    ensures r@ == deduped(raws@, *visible), forall|k: int| 0 <= k < r@.len()
        ==> from_input(#[trigger] r@[k], raws@, *visible) && rect_ok(r@[k].rect),
))]
fn dedupe(raws: &[Elem], visible: &Rect) -> Vec<Elem> {
    let mut kept: Vec<Elem> = Vec::new();
    let mut corners = Corners::new(raws.len());
    proof! { assert(raws@.take(0) =~= Seq::empty()); assert(kept@ =~= Seq::empty()); }
    #[cfg_attr(verus_only, verus_spec(invariant
        rect_ok(*visible), corners.wf(kept@), kept@ == deduped(raws@.take(i as int), *visible),
        forall|k: int| 0 <= k < kept@.len() ==> from_input(#[trigger] kept@[k], raws@, *visible),
    ))]
    for i in 0..raws.len() {
        proof! {
            assert(raws@.take(i + 1).drop_last() =~= raws@.take(i as int));
            assert(raws@.take(i + 1).last() == raws@[i as int]);
        }
        let e = cut_to(&raws[i], visible);
        if is_clickable(&e) && e.rect.l < e.rect.r && e.rect.t < e.rect.b {
            proof! { assert(from_input(e, raws@, *visible)); }
            corners.put(&mut kept, e);
        }
    }
    proof! { assert(raws@.take(raws@.len() as int) =~= raws@); }
    kept
}

// ---------------------------------------------------------------- sorting

/// At most this many keys are sorted by insertion.
const SHORT: usize = 16;

#[cfg(verus_only)]
verus! {

spec fn ascending(s: Seq<u128>) -> bool { forall|i: int, j: int| 0 <= i <= j < s.len() ==> s[i] <= s[j] }

spec fn same_items(a: Seq<u128>, b: Seq<u128>) -> bool { a.to_multiset() == b.to_multiset() }

/// Sorting distinct keys gives the same keys, still distinct.
proof fn same_items_facts(a: Seq<u128>, b: Seq<u128>)
    requires same_items(a, b),
    ensures a.len() == b.len(), forall|x: u128| a.contains(x) == b.contains(x), a.no_duplicates() ==> b.no_duplicates(),
{
    a.to_multiset_ensures();
    b.to_multiset_ensures();
    assert forall|x: u128| a.contains(x) == b.contains(x) by {
        to_multiset_contains(a, x);
        to_multiset_contains(b, x);
    }
    if a.no_duplicates() {
        a.lemma_multiset_has_no_duplicates();
        b.lemma_multiset_has_no_duplicates_conv();
    }
}

proof fn take_push(s: Seq<u128>, i: int)
    requires 0 <= i < s.len(),
    ensures s.take(i + 1).to_multiset() == s.take(i).to_multiset().insert(s[i]),
{
    assert(s.take(i + 1) =~= s.take(i).push(s[i]));
    to_multiset_build(s.take(i), s[i]);
}

}

#[cfg_attr(verus_only, verus_spec(r => ensures ascending(r@), same_items(r@, v@)))]
fn insertion_sorted(v: &[u128]) -> Vec<u128> {
    let mut out: Vec<u128> = Vec::with_capacity(v.len());
    proof! { assert(out@ =~= v@.take(0)); }
    #[cfg_attr(verus_only, verus_spec(invariant out@.len() == i, ascending(out@), same_items(out@, v@.take(i as int))))]
    for i in 0..v.len() {
        let x = v[i];
        let mut p = out.len();
        #[cfg_attr(verus_only, verus_spec(
            invariant p <= out@.len(), ascending(out@), forall|k: int| p <= k < out@.len() ==> x < #[trigger] out@[k],
            ensures p <= out@.len(), p > 0 ==> out@[p - 1] <= x, forall|k: int| p <= k < out@.len() ==> x < #[trigger] out@[k],
            decreases p,
        ))]
        while p > 0 && out[p - 1] > x {
            p -= 1;
        }
        proof! {
            take_push(v@, i as int);
            to_multiset_insert(out@, p as int, x);
        }
        out.insert(p, x);
    }
    proof! { assert(v@.take(v@.len() as int) =~= v@); }
    out
}

#[cfg_attr(verus_only, verus_spec(r =>
    requires ascending(a@), ascending(b@), ensures ascending(r@), r@.to_multiset() == a@.to_multiset().add(b@.to_multiset()),
))]
fn merged(a: &[u128], b: &[u128]) -> Vec<u128> {
    let mut out: Vec<u128> = Vec::with_capacity(a.len());
    let (mut i, mut j) = (0, 0);
    proof! {
        a@.take(0).to_multiset_ensures();
        b@.take(0).to_multiset_ensures();
        out@.to_multiset_ensures();
        assert(out@.to_multiset() =~= a@.take(0).to_multiset().add(b@.take(0).to_multiset()));
    }
    #[cfg_attr(verus_only, verus_spec(
        invariant
            i <= a@.len(), j <= b@.len(), ascending(a@), ascending(b@), ascending(out@),
            out@.len() > 0 && i < a@.len() ==> out@.last() <= a@[i as int], out@.len() > 0 && j < b@.len() ==> out@.last() <= b@[j as int],
            out@.to_multiset() == a@.take(i as int).to_multiset().add(b@.take(j as int).to_multiset()),
        decreases a@.len() - i + b@.len() - j,
    ))]
    while i < a.len() || j < b.len() {
        let left = j >= b.len() || (i < a.len() && a[i] <= b[j]);
        let x = if left { a[i] } else { b[j] };
        proof! {
            to_multiset_build(out@, x);
            let (s, t) = (a@.take(i as int).to_multiset(), b@.take(j as int).to_multiset());
            if left {
                take_push(a@, i as int);
                assert(s.add(t).insert(x) =~= s.insert(x).add(t));
            } else {
                take_push(b@, j as int);
                assert(s.add(t).insert(x) =~= s.add(t.insert(x)));
            }
        }
        out.push(x);
        if left {
            i += 1;
        } else {
            j += 1;
        }
    }
    proof! {
        assert(a@.take(a@.len() as int) =~= a@);
        assert(b@.take(b@.len() as int) =~= b@);
    }
    out
}

/// Merge sort.
#[cfg_attr(verus_only, verus_spec(r => ensures ascending(r@), same_items(r@, v@), decreases v@.len()))]
fn sorted(v: &[u128]) -> Vec<u128> {
    if v.len() <= SHORT {
        return insertion_sorted(v);
    }
    let mid = v.len() / 2;
    let (a, b) = (sorted(&v[..mid]), sorted(&v[mid..]));
    proof! {
        let (x, y) = (v@.subrange(0, mid as int), v@.subrange(mid as int, v@.len() as int));
        assert(x + y =~= v@);
        vstd::seq_lib::lemma_multiset_commutative(x, y);
    }
    merged(&a, &b)
}

#[cfg(verus_only)]
verus! {

/// Orders by a, then b, then c, then i.
#[verifier::opaque]
spec fn packed(a: int, b: int, c: int, i: int) -> int {
    (((a + COORD) * 0x20_0000 + (b + COORD)) * 0x20_0000 + (c + COORD)) * 0x1_0000_0000_0000_0000 + i
}

spec fn index_of(key: u128) -> int { key as int % 0x1_0000_0000_0000_0000 }

spec fn first_of(key: u128) -> int { key as int / 0x400_0000_0000_0000_0000_0000_0000 - COORD }

proof fn unpack(key: u128, a: i32, b: i32, c: i32, i: usize)
    requires key == packed(a as int, b as int, c as int, i as int), -COORD <= a <= COORD, -COORD <= b <= COORD, -COORD <= c <= COORD,
    ensures index_of(key) == i, first_of(key) == a,
{
    reveal(packed);
    let low = ((b + COORD) * 0x20_0000 + (c + COORD)) * 0x1_0000_0000_0000_0000 + i;
    assert(i < 0x1_0000_0000_0000_0000);
    lemma_fundamental_div_mod_converse(key as int, 0x1_0000_0000_0000_0000,
        ((a + COORD) * 0x20_0000 + (b + COORD)) * 0x20_0000 + (c + COORD), i as int);
    lemma_fundamental_div_mod_converse(key as int, 0x400_0000_0000_0000_0000_0000_0000, a + COORD, low);
}

}

#[cfg(verus_only)]
verus! {

proof fn packed_order(a: Rect, i: int, b: Rect, j: int)
    requires rect_ok(a), rect_ok(b), 0 <= i <= usize::MAX, 0 <= j <= usize::MAX, packed(a.l as int, a.t as int, a.r as int,
        i) <= packed(b.l as int, b.t as int, b.r as int, j),
    ensures a.l < b.l || a.l == b.l && (a.t < b.t || a.t == b.t && (a.r < b.r || a.r == b.r && i <= j)),
{
    reveal(packed);
    assert(i < 0x1_0000_0000_0000_0000 && j < 0x1_0000_0000_0000_0000);
}

}

#[cfg_attr(verus_only, verus_spec(r =>
    requires -COORD <= a <= COORD, -COORD <= b <= COORD, -COORD <= c <= COORD,
    ensures r == packed(a as int, b as int, c as int, i as int),
))]
fn pack(a: i32, b: i32, c: i32, i: usize) -> u128 {
    proof! { reveal(packed); assert(i < 0x1_0000_0000_0000_0000); }
    let (a, b, c) = ((a + COORD) as u128, (b + COORD) as u128, (c + COORD) as u128);
    ((a * 0x20_0000 + b) * 0x20_0000 + c) * 0x1_0000_0000_0000_0000 + i as u128
}

/// Element order is the last sort key, so the index sits in the low 64 bits.
#[cfg_attr(verus_only, verus_spec(r => requires index_of(key) <= usize::MAX, ensures r == index_of(key)))]
fn index(key: u128) -> usize {
    (key % 0x1_0000_0000_0000_0000) as usize
}

// ---------------------------------------------------------------- pass 2: list rows

/// Rects of the row-like elements by top; reach[i] = the lowest bottom edge among the first i + 1.
#[cfg_attr(verus_only, verus_verify)]
struct Rows {
    rects: Vec<Rect>,
    reach: Vec<i32>,
}

#[cfg(verus_only)]
verus! {

/// The sort key of a row-like element: its top, then its index.
spec fn row_key(list: Seq<Elem>, key: u128) -> bool {
    let i = index_of(key);
    0 <= i < list.len() <= usize::MAX && item_kind(list[i].kind) && key == packed(list[i].rect.t as int, 0, 0, i)
}

impl Rows {
    spec fn wf(&self) -> bool {
        &&& self.reach@.len() == self.rects@.len()
        &&& forall|i: int| 0 <= i < self.rects@.len() ==> rect_ok(#[trigger] self.rects@[i])
        &&& forall|i: int, j: int| 0 <= i <= j < self.rects@.len() ==> (#[trigger] self.rects@[i]).t <= (#[trigger] self.rects@[j]).t
        &&& forall|i: int, j: int| 0 <= i <= j < self.rects@.len() ==> (#[trigger] self.rects@[i]).b <= #[trigger] self.reach@[j]
        &&& forall|j: int| 0 <= j < self.reach@.len() ==> #[trigger] self.reach@[j] <= COORD
    }

    spec fn any(&self, r: Rect) -> bool { exists|i: int| 0 <= i < self.rects@.len() && covers(#[trigger] self.rects@[i], r) }
}

}

#[cfg_attr(verus_only, verus_spec(b => requires rect_ok(*row), rect_ok(*r), ensures b == covers(*row, *r)))]
fn is_cell_of(row: &Rect, r: &Rect) -> bool {
    row.l - 1 <= r.l
        && row.t - 1 <= r.t
        && r.r <= row.r + 1
        && r.b <= row.b + 1
        && !(row.l == r.l && row.t == r.t && row.r == r.r && row.b == r.b)
}

#[cfg_attr(verus_only, verus_verify)]
impl Rows {
    #[cfg_attr(verus_only, verus_spec(rows =>
        requires forall|j: int| 0 <= j < list@.len() ==> rect_ok(#[trigger] list@[j].rect),
        ensures
            rows.wf(), forall|r: Rect| #[trigger] rows.any(r) == in_row(list@, r),
    ))]
    fn of(list: &[Elem]) -> Rows {
        let mut keys: Vec<u128> = Vec::new();
        #[cfg_attr(verus_only, verus_spec(invariant
            forall|j: int| 0 <= j < list@.len() ==> rect_ok(#[trigger] list@[j].rect),
            forall|p: int| 0 <= p < keys@.len() ==> row_key(list@, #[trigger] keys@[p]),
            forall|j: int| 0 <= j < i && item_kind(list@[j].kind)
                ==> exists|p: int| 0 <= p < keys@.len() && index_of(#[trigger] keys@[p]) == j,
        ))]
        for i in 0..list.len() {
            if is_item(list[i].kind) {
                let t = list[i].rect.t;
                let key = pack(t, 0, 0, i);
                proof! {
                    unpack(key, t, 0, 0, i);
                    assert(keys@.push(key)[keys@.len() as int] == key);
                    assert forall|j: int| 0 <= j < i && item_kind(list@[j].kind)
                        implies exists|p: int| 0 <= p < keys@.len() + 1 && index_of(#[trigger] keys@.push(key)[p]) == j by {
                        let p = choose|p: int| 0 <= p < keys@.len() && index_of(#[trigger] keys@[p]) == j;
                        assert(keys@.push(key)[p] == keys@[p]);
                    }
                }
                keys.push(key);
            }
        }
        let by_top = sorted(&keys);
        proof! {
            same_items_facts(by_top@, keys@);
            assert forall|p: int| 0 <= p < by_top@.len() implies row_key(list@, #[trigger] by_top@[p]) by {
                assert(keys@.contains(by_top@[p]));
            }
        }
        let mut rows = Rows { rects: Vec::with_capacity(by_top.len()), reach: Vec::with_capacity(by_top.len()) };
        let mut low = -COORD;
        #[cfg_attr(verus_only, verus_spec(invariant
            forall|j: int| 0 <= j < list@.len() ==> rect_ok(#[trigger] list@[j].rect),
            ascending(by_top@), forall|p: int| 0 <= p < by_top@.len() ==> row_key(list@, #[trigger] by_top@[p]),
            rows.wf(), rows.rects@.len() == i, -COORD <= low <= COORD,
            forall|p: int| 0 <= p < i ==> #[trigger] rows.rects@[p] == list@[index_of(by_top@[p])].rect && rows.rects@[p].b <= low,
        ))]
        for i in 0..by_top.len() {
            let r = list[index(by_top[i])].rect;
            low = low.max(r.b);
            proof! {
                assert forall|p: int| 0 <= p < i implies (#[trigger] rows.rects@[p]).t <= r.t by {
                    assert(by_top@[p] <= by_top@[i as int]);
                    let (a, b) = (index_of(by_top@[p]), index_of(by_top@[i as int]));
                    assert(row_key(list@, by_top@[p]) && row_key(list@, by_top@[i as int]));
                    packed_order(Rect { l: list@[a].rect.t, t: 0, r: 0, b: 0 }, a, Rect { l: list@[b].rect.t, t: 0, r: 0, b: 0 }, b);
                }
            }
            rows.rects.push(r);
            rows.reach.push(low);
        }
        proof! {
            assert forall|r: Rect| #[trigger] rows.any(r) == in_row(list@, r) by {
                if rows.any(r) {
                    let i = choose|i: int| 0 <= i < rows.rects@.len() && covers(#[trigger] rows.rects@[i], r);
                    let key = by_top@[i];
                    assert(row_key(list@, key) && rows.rects@[i] == list@[index_of(key)].rect);
                }
                if in_row(list@, r) {
                    let j = choose|j: int| 0 <= j < list@.len() && item_kind(list@[j].kind) && covers((#[trigger] list@[j]).rect, r);
                    let p = choose|p: int| 0 <= p < keys@.len() && index_of(#[trigger] keys@[p]) == j;
                    assert(by_top@.contains(keys@[p]));
                    let q = choose|q: int| 0 <= q < by_top@.len() && by_top@[q] == keys@[p];
                    assert(rows.rects@[q] == list@[j].rect);
                }
            }
        }
        rows
    }

    /// Is r inside any row that is not r itself? Looks at rows from the lowest possible one upwards until none above reaches down to r.
    #[cfg_attr(verus_only, verus_spec(b =>
        requires self.wf(), rect_ok(*r),
        ensures b == self.any(*r),
    ))]
    fn cover(&self, r: &Rect) -> bool {
        let (mut i, mut end) = (0, self.rects.len());
        #[cfg_attr(verus_only, verus_spec(
            invariant
                self.wf(), rect_ok(*r), i <= end <= self.rects@.len(),
                forall|k: int| end <= k < self.rects@.len() ==> !covers(#[trigger] self.rects@[k], *r),
            decreases end - i,
        ))]
        while i < end {
            let mid = i + (end - i) / 2;
            if self.rects[mid].t - 1 <= r.t {
                i = mid + 1;
            } else {
                end = mid;
            }
        }
        #[cfg_attr(verus_only, verus_spec(
            invariant
                self.wf(), rect_ok(*r), i <= self.rects@.len(),
                forall|k: int| i <= k < self.rects@.len() ==> !covers(#[trigger] self.rects@[k], *r),
            decreases i,
        ))]
        while i > 0 && self.reach[i - 1] + 1 >= r.b {
            i -= 1;
            if is_cell_of(&self.rects[i], r) {
                return true;
            }
        }
        false
    }
}

#[cfg_attr(verus_only, verus_spec(r =>
    requires forall|j: int| 0 <= j < list@.len() ==> rect_ok(#[trigger] list@[j].rect),
    ensures r@ == without_cells(list@), forall|i: int| 0 <= i < r@.len() ==> list@.contains(#[trigger] r@[i]),
))]
fn drop_cells(list: &[Elem]) -> Vec<Elem> {
    let rows = Rows::of(list);
    let mut out: Vec<Elem> = Vec::with_capacity(list.len());
    proof! { reveal(Seq::filter); assert(list@.take(0).filter(keeps(list@)) =~= Seq::empty()); }
    #[cfg_attr(verus_only, verus_spec(invariant
        forall|j: int| 0 <= j < list@.len() ==> rect_ok(#[trigger] list@[j].rect), rows.wf(),
        forall|r: Rect| #[trigger] rows.any(r) == in_row(list@, r),
        out@ == list@.take(i as int).filter(keeps(list@)),
        forall|k: int| 0 <= k < out@.len() ==> list@.contains(#[trigger] out@[k]),
    ))]
    for i in 0..list.len() {
        let e = list[i];
        proof! {
            reveal(Seq::filter);
            assert(list@.take(i + 1).drop_last() =~= list@.take(i as int));
            assert(list@.take(i + 1).last() == e);
        }
        if !(is_passive(&e) && rows.cover(&e.rect)) {
            out.push(e);
        }
    }
    proof! { assert(list@.take(list@.len() as int) =~= list@); }
    out
}

// ---------------------------------------------------------------- pass 3: reading order

#[cfg(verus_only)]
verus! {

/// First sort key of element i: top, left, element order.
spec fn top_key(list: Seq<Elem>, key: u128) -> bool {
    let i = index_of(key);
    0 <= i < list.len() <= usize::MAX && key == packed(list[i].rect.t as int, list[i].rect.l as int, 0, i)
}

/// Second sort key: top of its row, left, top, element order.
spec fn seat(list: Seq<Elem>, key: u128) -> bool {
    let (i, row) = (index_of(key), first_of(key));
    0 <= i < list.len() <= usize::MAX && key == packed(row, list[i].rect.l as int, list[i].rect.t as int, i)
        && -COORD <= row <= list[i].rect.t <= row + ROW_TOL
}

/// Different rows start more than ROW_TOL apart, and every row has an element right at its top.
spec fn rows_apart(list: Seq<Elem>, keys: Seq<u128>) -> bool {
    &&& forall|p: int, q: int| 0 <= p < keys.len() && 0 <= q < keys.len() && first_of(#[trigger] keys[p]) < first_of(#[trigger] keys[q])
        ==> first_of(keys[p]) + ROW_TOL < first_of(keys[q])
    &&& forall|p: int| 0 <= p < keys.len() ==> #[trigger] opened(list, keys, p)
}

/// Some element in the row of key p has its top exactly at the row's top.
spec fn opened(list: Seq<Elem>, keys: Seq<u128>, p: int) -> bool {
    exists|q: int| 0 <= q < keys.len() && first_of(#[trigger] keys[q]) == first_of(keys[p])
        && list[index_of(keys[q])].rect.t == first_of(keys[p])
}

/// A new key joins the last row, or opens one at its own top.
proof fn rows_apart_push(list: Seq<Elem>, keys: Seq<u128>, key: u128)
    requires
        rows_apart(list, keys),
        forall|p: int| 0 <= p < keys.len() ==> first_of(#[trigger] keys[p]) == first_of(key) || first_of(keys[p]) + ROW_TOL < first_of(key),
        list[index_of(key)].rect.t == first_of(key) || keys.len() > 0 && first_of(keys.last()) == first_of(key),
    ensures rows_apart(list, keys.push(key)),
{
    let (all, n) = (keys.push(key), keys.len() as int);
    assert forall|p: int, q: int| 0 <= p < all.len() && 0 <= q < all.len() && first_of(#[trigger] all[p]) < first_of(#[trigger] all[q])
        implies first_of(all[p]) + ROW_TOL < first_of(all[q]) by {
        if p < n { assert(all[p] == keys[p]); }
        if q < n { assert(all[q] == keys[q]); }
    }
    assert forall|p: int| 0 <= p < all.len() implies #[trigger] opened(list, all, p) by {
        if p == n && list[index_of(key)].rect.t == first_of(key) {
            assert(all[n] == key);
        } else {
            let old = if p < n { p } else { n - 1 };
            assert(opened(list, keys, old));
            let q = choose|q: int| 0 <= q < keys.len() && first_of(#[trigger] keys[q]) == first_of(keys[old])
                && list[index_of(keys[q])].rect.t == first_of(keys[old]);
            assert(all[q] == keys[q] && all[old] == keys[old]);
        }
    }
}

spec fn order_of(keys: Seq<u128>) -> Seq<int> { Seq::new(keys.len(), |p: int| index_of(keys[p])) }

spec fn rows_of(keys: Seq<u128>) -> Seq<int> { Seq::new(keys.len(), |p: int| first_of(keys[p])) }

proof fn seat_order(list: Seq<Elem>, a: u128, b: u128)
    requires seat(list, a), seat(list, b), a < b, first_of(a) < first_of(b)
        ==> first_of(a) + ROW_TOL < first_of(b), rect_ok(list[index_of(a)].rect), rect_ok(list[index_of(b)].rect),
    ensures before(list, first_of(a), index_of(a), first_of(b), index_of(b)),
{
    let (i, j) = (index_of(a), index_of(b));
    let (p, q) = (list[i].rect, list[j].rect);
    packed_order(Rect { l: first_of(a) as i32, t: p.l, r: p.t, b: 0 }, i, Rect { l: first_of(b) as i32, t: q.l, r: q.t, b: 0 }, j);
}

/// Sorted keys describe the reading order.
proof fn keys_read(list: Seq<Elem>, unsorted: Seq<u128>, keys: Seq<u128>)
    requires
        same_items(keys, unsorted), ascending(keys), unsorted.no_duplicates(), unsorted.len() == list.len(),
        forall|p: int| 0 <= p < unsorted.len() ==> seat(list, #[trigger] unsorted[p]),
        rows_apart(list, unsorted),
        forall|j: int| 0 <= j < list.len() ==> rect_ok(#[trigger] list[j].rect),
    ensures
        reading_order(list, order_of(keys), rows_of(keys)),
        forall|p: int| 0 <= p < keys.len() ==> 0 <= index_of(#[trigger] keys[p]) < list.len(),
{
    same_items_facts(unsorted, keys);
    let (order, rows) = (order_of(keys), rows_of(keys));
    assert forall|p: int| 0 <= p < keys.len() implies seat(list, #[trigger] keys[p]) by { assert(unsorted.contains(keys[p])); }
    assert forall|p: int, q: int| 0 <= p < q < order.len()
        implies before(list, rows[p], #[trigger] order[p], rows[q], #[trigger] order[q]) by {
        let (a, b) = (keys[p], keys[q]);
        assert(a <= b && a != b);
        assert(unsorted.contains(a) && unsorted.contains(b));
        let x = choose|x: int| 0 <= x < unsorted.len() && unsorted[x] == a;
        let y = choose|y: int| 0 <= y < unsorted.len() && unsorted[y] == b;
        assert(first_of(unsorted[x]) < first_of(unsorted[y]) ==> first_of(a) + ROW_TOL < first_of(b));
        seat_order(list, a, b);
    }
    assert(order.no_duplicates()) by {
        assert forall|p: int, q: int| 0 <= p < order.len() && 0 <= q < order.len() && p != q implies order[p] != order[q] by {
            if p < q { assert(before(list, rows[p], order[p], rows[q], order[q])); } else { assert(before(list, rows[q], order[q], rows[p],
                order[p])); }
            assert(seat(list, keys[p]) && seat(list, keys[q]));
        }
    }
    assert forall|p: int| 0 <= p < rows.len() implies #[trigger] row_opened(list, order, rows, p) by {
        assert(unsorted.contains(keys[p]));
        let x = choose|x: int| 0 <= x < unsorted.len() && unsorted[x] == keys[p];
        assert(opened(list, unsorted, x));
        let y = choose|y: int| 0 <= y < unsorted.len() && first_of(#[trigger] unsorted[y]) == first_of(unsorted[x])
            && list[index_of(unsorted[y])].rect.t == first_of(unsorted[x]);
        assert(keys.contains(unsorted[y]));
        let q = choose|q: int| 0 <= q < keys.len() && keys[q] == unsorted[y];
        assert(rows[q] == rows[p] && list[order[q]].rect.t == rows[p]);
    }
}

}

/// The keys of the second sort: `by_top` with every element's row filled in.
#[cfg_attr(verus_only, verus_spec(r =>
    requires
        ascending(by_top@), by_top@.no_duplicates(),
        forall|p: int| 0 <= p < by_top@.len() ==> top_key(list@, #[trigger] by_top@[p]),
        forall|j: int| 0 <= j < list@.len() ==> rect_ok(#[trigger] list@[j].rect),
    ensures
        r@.len() == by_top@.len(), r@.no_duplicates(), rows_apart(list@, r@),
        forall|p: int| 0 <= p < r@.len() ==> seat(list@, #[trigger] r@[p]),
))]
fn seats(list: &[Elem], by_top: &[u128]) -> Vec<u128> {
    let mut out: Vec<u128> = Vec::with_capacity(by_top.len());
    let mut row = -COORD;
    #[cfg_attr(verus_only, verus_spec(invariant
        ascending(by_top@), by_top@.no_duplicates(), out@.len() == i, out@.no_duplicates(), -COORD <= row <= COORD,
        forall|p: int| 0 <= p < by_top@.len() ==> top_key(list@, #[trigger] by_top@[p]),
        forall|j: int| 0 <= j < list@.len() ==> rect_ok(#[trigger] list@[j].rect),
        forall|p: int| 0 <= p < i ==> seat(list@, #[trigger] out@[p]) && index_of(out@[p]) == index_of(by_top@[p])
            && (first_of(out@[p]) == row || first_of(out@[p]) + ROW_TOL < row),
        rows_apart(list@, out@),
        i > 0 ==> first_of(out@[i - 1]) == row,
    ))]
    for i in 0..by_top.len() {
        let k = index(by_top[i]);
        let r = list[k].rect;
        proof! {
            if i > 0 {
                let (a, b) = (by_top@[i - 1], by_top@[i as int]);
                assert(a <= b && top_key(list@, a) && top_key(list@, b) && seat(list@, out@[i - 1]));
                let (p, q) = (list@[index_of(a)].rect, list@[index_of(b)].rect);
                packed_order(Rect { l: p.t, t: p.l, r: 0, b: 0 }, index_of(a), Rect { l: q.t, t: q.l, r: 0, b: 0 }, index_of(b));
            }
        }
        if i == 0 || r.t - row > ROW_TOL {
            row = r.t;
        }
        let key = pack(row, r.l, r.t, k);
        proof! {
            unpack(key, row, r.l, r.t, k);
            rows_apart_push(list@, out@, key);
            assert forall|p: int| 0 <= p < i implies index_of(#[trigger] out@[p]) != k by {
                assert(top_key(list@, by_top@[p]) && top_key(list@, by_top@[i as int]));
                assert(by_top@[p] != by_top@[i as int]);
            }
        }
        out.push(key);
    }
    out
}

/// The first `max` elements of the list in reading order.
#[cfg_attr(verus_only, verus_spec(r =>
    requires forall|j: int| 0 <= j < list@.len() ==> rect_ok(#[trigger] list@[j].rect),
    ensures is_reading(list@, r@), r@.len() == if list@.len() < max { list@.len() } else { max as nat },
))]
fn in_reading_order(list: &[Elem], max: usize) -> Vec<Elem> {
    let mut keys: Vec<u128> = Vec::with_capacity(list.len());
    #[cfg_attr(verus_only, verus_spec(invariant
        keys@.len() == i, forall|j: int| 0 <= j < list@.len() ==> rect_ok(#[trigger] list@[j].rect),
        forall|p: int| 0 <= p < i ==> top_key(list@, #[trigger] keys@[p]) && index_of(keys@[p]) == p,
    ))]
    for i in 0..list.len() {
        let r = list[i].rect;
        let key = pack(r.t, r.l, 0, i);
        proof! { unpack(key, r.t, r.l, 0, i); }
        keys.push(key);
    }
    let by_top = sorted(&keys);
    proof! {
        same_items_facts(keys@, by_top@);
        assert forall|p: int| 0 <= p < by_top@.len()
            implies top_key(list@, #[trigger] by_top@[p]) by { assert(keys@.contains(by_top@[p])); }
    }
    let seats = seats(list, &by_top);
    let keys = sorted(&seats);
    proof! { keys_read(list@, seats@, keys@); }
    let n = keys.len().min(max);
    let mut out: Vec<Elem> = Vec::with_capacity(n);
    #[cfg_attr(verus_only, verus_spec(invariant
        out@.len() == i, n <= keys@.len(),
        forall|p: int| 0 <= p < keys@.len() ==> 0 <= index_of(#[trigger] keys@[p]) < list@.len() <= usize::MAX,
        forall|p: int| 0 <= p < i ==> #[trigger] out@[p] == list@[index_of(keys@[p])],
    ))]
    for i in 0..n {
        out.push(list[index(keys[i])]);
    }
    proof! { assert(reading_order(list@, order_of(keys@), rows_of(keys@))); }
    out
}

// ---------------------------------------------------------------- all passes

/// Clickable elements clipped to `visible`, deduplicated, in reading order, at most `max` (and MAX_COUNT).
#[cfg_attr(verus_only, verus_spec(r => ensures
    r@.len() <= max, r@.len() <= MAX_COUNT,
    is_reading(without_cells(deduped(raws@, visible)), r@),
    r@.len() == max || r@.len() == MAX_COUNT || r@.len() == without_cells(deduped(raws@, visible)).len(),
    forall|i: int| 0 <= i < r@.len() ==> from_input(#[trigger] r@[i], raws@, visible) && full(r@[i].rect) && inside(r@[i].rect, visible),
))]
pub fn build(raws: &[Elem], visible: Rect, max: usize) -> Vec<Elem> {
    let area = sane(&visible);
    let kept = dedupe(raws, &area);
    let list = drop_cells(&kept);
    let out = in_reading_order(&list, max.min(MAX_COUNT));
    proof! {
        same_area(raws@, visible);
        assert forall|i: int| 0 <= i < out@.len()
            implies from_input(#[trigger] out@[i], raws@, visible) && full(out@[i].rect) && inside(out@[i].rect, visible) by {
            assert(list@.contains(out@[i]));
            assert(kept@.contains(out@[i]));
            assert(from_input(out@[i], raws@, area));
            let j = choose|j: int| 0 <= j < raws@.len() && usable(#[trigger] raws@[j], area) && out@[i] == cut(raws@[j], area);
            assert(cut(raws@[j], visible) == cut(raws@[j], area));
        }
    }
    out
}
