use talaria_core::geom::Rect;
use talaria_core::hints::{build, is_item, kind::*, Elem, EXPAND, INVOKE, ROW_TOL, SELECT, TOGGLE};
use talaria_core::labels::MAX_COUNT;

fn rect(l: i32, t: i32, r: i32, b: i32) -> Rect {
    Rect { l, t, r, b }
}

fn el(kind: u32, l: i32, t: i32, r: i32, b: i32, pats: u8, focusable: bool) -> Elem {
    Elem { rect: rect(l, t, r, b), kind, pats, focusable, src: 0 }
}

/// Numbers the elements, so that results can be traced back.
fn numbered(mut raws: Vec<Elem>) -> Vec<Elem> {
    for (i, e) in raws.iter_mut().enumerate() {
        e.src = i as u32;
    }
    raws
}

fn srcs(hints: &[Elem]) -> Vec<u32> {
    hints.iter().map(|e| e.src).collect()
}

fn count(hints: &[Elem], kind: u32) -> usize {
    hints.iter().filter(|e| e.kind == kind).count()
}

const PANE: u32 = 50033;
const VIS: Rect = Rect { l: 0, t: 0, r: 1200, b: 900 };

// ---------------------------------------------------------------- a naive model as the reference

fn naive_clickable(e: &Elem) -> bool {
    let types = [
        BUTTON,
        HYPERLINK,
        MENU_ITEM,
        TAB_ITEM,
        LIST_ITEM,
        TREE_ITEM,
        CHECK_BOX,
        RADIO_BUTTON,
        COMBO_BOX,
        EDIT,
        SPLIT_BUTTON,
        DATA_ITEM,
        HEADER_ITEM,
    ];
    e.rect.r > e.rect.l
        && e.rect.b > e.rect.t
        && e.kind != THUMB
        && (types.contains(&e.kind) || e.pats & (INVOKE | TOGGLE | SELECT | EXPAND) != 0)
}

fn naive_near(a: &Rect, b: &Rect) -> bool {
    (a.l - b.l).abs() <= 2 && (a.t - b.t).abs() <= 2 && (a.r - b.r).abs() <= 2 && (a.b - b.b).abs() <= 2
}

/// The whole filter written for clarity instead of speed, with stable sorts.
fn naive_build(raws: &[Elem], vis: Rect, max: usize) -> Vec<Elem> {
    let mut kept: Vec<Elem> = Vec::new();
    for e in raws {
        let r = rect(e.rect.l.max(vis.l), e.rect.t.max(vis.t), e.rect.r.min(vis.r), e.rect.b.min(vis.b));
        if !naive_clickable(e) || r.r <= r.l || r.b <= r.t {
            continue;
        }
        let h = Elem { rect: r, ..*e };
        match kept.iter().rposition(|k| naive_near(&k.rect, &r)) {
            Some(k) if is_item(kept[k].kind) && [EDIT, TEXT, IMAGE].contains(&h.kind) && h.pats == 0 => {}
            Some(k) => kept[k] = h,
            None => kept.push(h),
        }
    }
    let rows: Vec<Rect> = kept.iter().filter(|e| [LIST_ITEM, TREE_ITEM, DATA_ITEM].contains(&e.kind)).map(|e| e.rect).collect();
    // element order (= position in `kept`) decides ties, so sort (position, element) pairs
    let mut list: Vec<(usize, Elem)> = kept
        .iter()
        .filter(|e| {
            let passive = [DATA_ITEM, EDIT, TEXT, IMAGE, CUSTOM].contains(&e.kind)
                && e.pats & (INVOKE | TOGGLE | EXPAND) == 0
                && !(e.kind == EDIT && e.focusable);
            let h = e.rect;
            !(passive && rows.iter().any(|w| *w != h && w.l - 1 <= h.l && w.t - 1 <= h.t && h.r <= w.r + 1 && h.b <= w.b + 1))
        })
        .copied()
        .enumerate()
        .collect();
    list.sort_by_key(|(i, e)| (e.rect.t, e.rect.l, *i));
    let mut i = 0;
    while i < list.len() {
        let top = list[i].1.rect.t;
        let mut j = i + 1;
        while j < list.len() && list[j].1.rect.t - top <= 6 {
            j += 1;
        }
        list[i..j].sort_by_key(|(i, e)| (e.rect.l, e.rect.t, *i));
        i = j;
    }
    list.truncate(max.min(MAX_COUNT));
    list.into_iter().map(|(_, e)| e).collect()
}

struct Rng(u64);
impl Rng {
    fn below(&mut self, n: i32) -> i32 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        ((self.0 >> 33) % n as u64) as i32
    }
}

const KINDS: [u32; 12] = [BUTTON, LIST_ITEM, DATA_ITEM, EDIT, TEXT, CUSTOM, THUMB, TREE_ITEM, HYPERLINK, IMAGE, PANE, CHECK_BOX];

/// `span` controls how crowded the elements are.
fn random_elems(rng: &mut Rng, n: usize, span: i32, size: i32) -> Vec<Elem> {
    let mut raws = Vec::new();
    for _ in 0..n {
        let (l, t) = (rng.below(span) - 20, rng.below(span) - 20);
        let (w, h) = (rng.below(size) - 1, rng.below(size / 2 + 2) - 1);
        let kind = KINDS[rng.below(12) as usize];
        raws.push(el(kind, l, t, l + w, t + h, if rng.below(3) == 0 { rng.below(16) as u8 } else { 0 }, rng.below(4) == 0));
    }
    numbered(raws)
}

#[test]
fn same_as_the_model_on_random_input() {
    let mut rng = Rng(7);
    let (mut shown, mut raw) = (0, 0);
    for round in 0..3000 {
        let n = 1 + rng.below(120) as usize;
        let (span, size) = [(60, 12), (200, 60), (400, 200), (40, 40), (2000, 90)][round % 5];
        let raws = random_elems(&mut rng, n, span, size);
        let vis = rect(rng.below(30) - 10, rng.below(30) - 10, 10 + rng.below(span + 50), 10 + rng.below(span + 50));
        let max = if rng.below(4) == 0 { rng.below(40) as usize } else { 600 };
        let got = build(&raws, vis, max);
        assert_eq!(got, naive_build(&raws, vis, max), "round {round}: {n} elements, visible {vis:?}, max {max}");
        shown += got.len();
        raw += n;
    }
    assert!(shown > raw / 10, "the random input is not trivial: {shown} hints from {raw} elements");
}

#[test]
fn same_as_the_model_on_large_input() {
    let raws = random_elems(&mut Rng(3), 20_000, 3000, 120);
    let vis = rect(0, 0, 2560, 1440);
    let want = naive_build(&raws, vis, usize::MAX);
    assert_eq!(want.len(), MAX_COUNT);
    assert_eq!(build(&raws, vis, usize::MAX), want);
}

// ---------------------------------------------------------------- single rules

#[test]
fn filter_dedupe_clip_order() {
    let vis = rect(0, 0, 1000, 800);
    let hints = build(
        &numbered(vec![
            el(PANE, 0, 0, 1000, 800, 0, false),         // not clickable
            el(LIST_ITEM, 100, 300, 400, 330, 0, false), // wrapper
            el(BUTTON, 101, 301, 399, 329, 0, false),    // nested, nearly the same rect: innermost wins
            el(BUTTON, 600, 10, 700, 40, 0, false),
            el(BUTTON, 10, 10, 100, 40, 0, false),
            el(TEXT, 10, 50, 100, 70, 0, false),        // not clickable
            el(BUTTON, 10, 180, 10, 200, 0, false),     // empty
            el(BUTTON, 2000, 10, 2100, 40, 0, false),   // outside visible
            el(THUMB, 10, 400, 40, 430, INVOKE, false), // excluded even with a pattern
            el(PANE, 10, 500, 90, 520, INVOKE, false),  // pattern only
            el(BUTTON, 950, 600, 1100, 640, 0, false),  // partially visible: clipped
        ]),
        vis,
        600,
    );
    assert_eq!(srcs(&hints), [4, 3, 2, 9, 10]);
    assert_eq!(hints[4].rect, rect(950, 600, 1000, 640));
}

#[test]
fn near_identical_tolerance_is_two() {
    let two = |b: Rect| build(&[el(BUTTON, 0, 0, 10, 10, 0, false), el(BUTTON, b.l, b.t, b.r, b.b, 0, false)], VIS, 600).len();
    assert_eq!(two(rect(2, 2, 12, 12)), 1);
    assert_eq!(two(rect(3, 0, 10, 10)), 2);
    assert_eq!(two(rect(0, 0, 10, 13)), 2);
}

/// WinRust's file list: the name cell is an Edit as large as the row, focusable and without any pattern.
#[test]
fn row_wins_over_its_own_cell() {
    let after = |first: Elem, later: Elem| srcs(&build(&numbered(vec![first, later]), VIS, 600));
    let cell = |kind, pats| el(kind, 1, 11, 301, 39, pats, true);
    for row in [LIST_ITEM, TREE_ITEM, DATA_ITEM] {
        let row = el(row, 0, 10, 300, 40, SELECT, true);
        for kind in [EDIT, TEXT, IMAGE] {
            assert_eq!(after(row, cell(kind, 0)), [0], "{kind}");
            // with an action of its own the later one wins as before
            for pats in [INVOKE, TOGGLE, SELECT, EXPAND] {
                assert_eq!(after(row, cell(kind, pats)), [1], "{kind} {pats}");
            }
        }
        for kind in [BUTTON, HYPERLINK, CHECK_BOX, COMBO_BOX, LIST_ITEM, DATA_ITEM] {
            assert_eq!(after(row, cell(kind, 0)), [1], "{kind}");
        }
        assert_eq!(after(cell(EDIT, 0), row), [1]);
        // one pixel beyond the tolerance it is a real input inside the row
        assert_eq!(after(row, el(EDIT, 0, 13, 300, 40, 0, true)), [0, 1]);
    }
    for first in [BUTTON, EDIT, HYPERLINK, TAB_ITEM, MENU_ITEM] {
        assert_eq!(after(el(first, 0, 10, 300, 40, INVOKE, true), cell(EDIT, 0)), [1], "{first}");
    }
}

/// The cell that was left out does not count for what follows.
#[test]
fn a_left_out_cell_leaves_no_trace() {
    let raws = numbered(vec![
        el(LIST_ITEM, 0, 10, 300, 40, SELECT, true),
        el(EDIT, 2, 12, 302, 42, 0, true),
        el(BUTTON, 4, 14, 304, 44, 0, true), // near the cell, not near the row
        el(BUTTON, 0, 10, 300, 40, 0, true), // still finds the row, and replaces it
    ]);
    assert_eq!(srcs(&build(&raws[..3], VIS, 600)), [0, 2]);
    assert_eq!(srcs(&build(&raws, VIS, 600)), [3, 2]);
}

#[test]
fn replaced_element_keeps_its_position() {
    // 2 replaces 0 (same place in element order as 0), so it wins the tie against 1
    let hints = build(
        &numbered(vec![el(BUTTON, 5, 5, 50, 20, 0, false), el(BUTTON, 5, 5, 90, 20, 0, false), el(LIST_ITEM, 5, 5, 51, 21, 0, false)]),
        VIS,
        600,
    );
    assert_eq!(srcs(&hints), [2, 1]);
}

#[test]
fn jittered_tops_stay_one_row() {
    let row = numbered(vec![
        el(BUTTON, 300, 22, 350, 50, 0, false),
        el(BUTTON, 100, 20, 150, 50, 0, false),
        el(BUTTON, 200, 24, 250, 50, 0, false),
    ]);
    assert_eq!(srcs(&build(&row, VIS, 600)), [1, 2, 0]);
    // the row is measured from its topmost element, not from neighbour to neighbour
    let stairs = numbered(vec![
        el(BUTTON, 300, 0, 350, 30, 0, false),
        el(BUTTON, 200, ROW_TOL, 250, 30, 0, false),
        el(BUTTON, 100, ROW_TOL + 1, 150, 30, 0, false),
    ]);
    assert_eq!(srcs(&build(&stairs, VIS, 600)), [1, 0, 2]);
}

#[test]
fn caps() {
    let many: Vec<Elem> =
        (0..6000).map(|i| el(BUTTON, (i % 100) * 40, (i / 100) * 25, (i % 100) * 40 + 30, (i / 100) * 25 + 20, 0, false)).collect();
    let vis = rect(0, 0, 5000, 5000);
    for (max, want) in [(600, 600), (100, 100), (0, 0), (usize::MAX, MAX_COUNT)] {
        assert_eq!(build(&many, vis, max).len(), want);
    }
    assert!(build(&[], vis, 600).is_empty());
}

#[test]
fn details_view_has_one_hint_per_row() {
    let mut raws = Vec::new();
    for i in 0..20 {
        let y = 100 + i * 24;
        raws.push(el(LIST_ITEM, 200, y, 1000, y + 22, INVOKE | SELECT, true));
        raws.push(el(EDIT, 230, y, 500, y + 22, 0, false));
        raws.push(el(DATA_ITEM, 500, y, 700, y + 22, 0, false));
        raws.push(el(TEXT, 700, y, 800, y + 22, 0, false));
        raws.push(el(CUSTOM, 800, y, 900, y + 22, SELECT, false));
    }
    let hints = build(&raws, VIS, 600);
    assert_eq!((hints.len(), count(&hints, LIST_ITEM)), (20, 20));
}

#[test]
fn real_controls_in_rows_are_kept() {
    let hints = build(
        &numbered(vec![
            el(LIST_ITEM, 200, 100, 1000, 124, INVOKE | SELECT, true),
            el(CHECK_BOX, 205, 102, 225, 122, TOGGLE, true),
            el(BUTTON, 900, 102, 960, 122, INVOKE, true),
            el(CUSTOM, 800, 102, 880, 122, INVOKE, false),
            el(CUSTOM, 700, 102, 780, 122, EXPAND, false),
            el(EDIT, 300, 102, 500, 122, 0, true),       // a real input
            el(EDIT, 520, 102, 680, 122, 0, false),      // read-only cell
            el(DATA_ITEM, 520, 102, 680, 122, 0, false), // same place: replaces the cell, still passive
        ]),
        VIS,
        600,
    );
    assert_eq!(srcs(&hints), [0, 1, 5, 4, 3, 2]);
}

#[test]
fn outside_rows_nothing_is_dropped() {
    let raws = [el(DATA_ITEM, 10, 10, 100, 30, 0, false), el(EDIT, 10, 40, 100, 60, 0, false), el(CUSTOM, 10, 70, 100, 90, SELECT, false)];
    assert_eq!(build(&raws, VIS, 600).len(), 3);
}

#[test]
fn data_grid() {
    let mut raws = Vec::new();
    for i in 0..5 {
        let y = 50 + i * 30;
        raws.push(el(DATA_ITEM, 10, y, 600, y + 28, SELECT, false));
        for x in [10, 200, 400] {
            raws.push(el(DATA_ITEM, x, y, x + 190, y + 28, 0, false));
        }
    }
    raws.push(el(EDIT, 580, 50, 700, 78, 0, false)); // sticks out of row 0
    let hints = build(&raws, VIS, 600);
    assert_eq!((hints.len(), count(&hints, EDIT)), (6, 1));
}

#[test]
fn nested_rows_are_kept() {
    let raws = [
        el(LIST_ITEM, 0, 0, 500, 200, SELECT, false),
        el(LIST_ITEM, 10, 10, 490, 40, SELECT, false),
        el(TREE_ITEM, 10, 50, 490, 80, EXPAND, false),
    ];
    assert_eq!(build(&raws, VIS, 600).len(), 3);
}

#[test]
fn items() {
    for (kind, want) in [(LIST_ITEM, true), (TREE_ITEM, true), (DATA_ITEM, true), (BUTTON, false), (0, false), (u32::MAX, false)] {
        assert_eq!(is_item(kind), want);
    }
}

#[test]
fn extreme_input_is_harmless() {
    let (lo, hi) = (i32::MIN, i32::MAX);
    let raws = [el(BUTTON, lo, lo, hi, hi, 0, false), el(BUTTON, hi, hi, lo, lo, 0, false), el(LIST_ITEM, lo, 0, hi, 10, 255, true)];
    for vis in [rect(lo, lo, hi, hi), rect(hi, hi, lo, lo), rect(hi - 5, 0, hi, 10), rect(0, 0, 0, 0)] {
        for e in build(&raws, vis, 600) {
            assert!(e.rect.l < e.rect.r && e.rect.t < e.rect.b);
        }
    }
}

/// cargo test --release --test hints -- --ignored --nocapture
#[test]
#[ignore = "prints timings"]
fn timing() {
    for (n, span) in [(600, 1500), (5_000, 2500), (50_000, 2500), (50_000, 400)] {
        let raws = random_elems(&mut Rng(1), n, span, 120);
        let mut best = u128::MAX;
        for _ in 0..20 {
            let t = std::time::Instant::now();
            std::hint::black_box(build(&raws, rect(0, 0, 2560, 1440), 600));
            best = best.min(t.elapsed().as_micros());
        }
        println!("build: {n} elements within {span} px: {best} us");
    }
}
