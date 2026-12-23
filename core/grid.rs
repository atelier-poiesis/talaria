//! Grid mode: a monitor split 3x3 like a numpad, zoomed one cell per key, then clicked at the centre of what is left.
#[cfg(verus_only)]
use crate::geom::inside;
use crate::geom::Rect;
#[cfg(verus_only)]
use crate::input::{bit_at, is_mod, kind_of, slot, track};
use crate::input::{has_bit, is_modifier, with_bit, Mod, Mods};
#[cfg(verus_only)]
use vstd::prelude::*;

/// What the cells show, row by row; `key_cell` maps the letter keys and the numeric keypad the same way.
pub const LETTERS: [u8; 9] = *b"uiojklm,.";

#[cfg_attr(verus_only, verus_verify)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Event {
    None,
    Redraw,
    Close,
    /// Click at `Grid::target`.
    Click(Mod),
}

#[cfg_attr(verus_only, verus_verify)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Decision {
    pub swallow: bool,
    pub event: Event,
}

#[cfg_attr(verus_only, verus_verify)]
pub struct Grid {
    monitors: Vec<Rect>,
    /// The monitor being shown.
    at: usize,
    /// The areas zoomed into, each a cell of the one before; empty = the whole monitor.
    zooms: Vec<Rect>,
    mods: Mods,
    /// The hotkey's own key while it is still down since before the grid opened (0 = no longer): its auto-repeat must not close the grid.
    opener: u32,
    /// Close or Click was reported.
    finished: bool,
    /// Bit per virtual key: its key-down was swallowed, so its key-up must be too.
    held: [u64; 4],
}

#[cfg(verus_only)]
verus! {

pub open spec fn full(a: Rect) -> bool { a.l < a.r && a.t < a.b }

pub open spec fn has(a: Rect, x: int, y: int) -> bool { a.l <= x < a.r && a.t <= y < a.b }

/// Where the k-th of the three equal parts of a..b begins (k = 3: where the last one ends).
pub open spec fn cut(a: int, b: int, k: int) -> int {
    if k <= 0 { a } else if k == 1 { a + (b - a) / 3 } else if k == 2 { a + (b - a) * 2 / 3 } else { b }
}

/// `c` is cell `i` of `a`.
pub open spec fn is_cell(a: Rect, i: int, c: Rect) -> bool {
    &&& c.l == cut(a.l as int, a.r as int, i % 3) && c.r == cut(a.l as int, a.r as int, i % 3 + 1)
    &&& c.t == cut(a.t as int, a.b as int, i / 3) && c.b == cut(a.t as int, a.b as int, i / 3 + 1)
}

/// Each side has a pixel for every third, and at least one side gives cells of 3 px or more.
pub open spec fn splits(a: Rect) -> bool {
    a.r - a.l >= 3 && a.b - a.t >= 3 && (a.r - a.l >= 9 || a.b - a.t >= 9)
}

/// The numeric keypad's keys have the same code with and without NumLock (0x60..=0x69, 0x6E): without it, or with Shift, they send
/// the navigation keys' codes, but without the extended flag that the real navigation keys have.
pub open spec fn unified(vk: u32, extended: bool) -> u32 {
    if extended { vk }
    else if vk == 0x2D { 0x60 } else if vk == 0x23 { 0x61 } else if vk == 0x28 { 0x62 } else if vk == 0x22 { 0x63 }
    else if vk == 0x25 { 0x64 } else if vk == 0x0C { 0x65 } else if vk == 0x27 { 0x66 } else if vk == 0x24 { 0x67 }
    else if vk == 0x26 { 0x68 } else if vk == 0x21 { 0x69 } else if vk == 0x2E { 0x6E } else { vk }
}

/// The cell a key stands for: u i o / j k l / m , . and 7 8 9 / 4 5 6 / 1 2 3 on the numeric keypad
pub open spec fn cell_of(vk: u32) -> Option<int> {
    if vk == 0x55 { Some(0) } else if vk == 0x49 { Some(1) } else if vk == 0x4F { Some(2) }
    else if vk == 0x4A { Some(3) } else if vk == 0x4B { Some(4) } else if vk == 0x4C { Some(5) }
    else if vk == 0x4D { Some(6) } else if vk == 0xBC { Some(7) } else if vk == 0xBE { Some(8) }
    else if 0x67 <= vk <= 0x69 { Some(vk - 0x67) } else if 0x64 <= vk <= 0x66 { Some(vk - 0x61) }
    else if 0x61 <= vk <= 0x63 { Some(vk - 0x5B) } else { None }
}

/// The third of a..b that contains x.
pub open spec fn third(a: int, b: int, x: int) -> int { if x < cut(a, b, 1) { 0 } else if x < cut(a, b, 2) { 1 } else { 2 } }

/// The 9 cells tile the area: every pixel of it is in exactly one of them, and they have no others (see `cell`).
pub proof fn cells_tile(a: Rect, cells: Seq<Rect>, x: int, y: int)
    requires
        full(a),
        cells.len() == 9,
        forall|i: int| 0 <= i < 9 ==> is_cell(a, i, #[trigger] cells[i]),
        has(a, x, y),
    ensures
        exists|i: int| 0 <= i < 9 && has(#[trigger] cells[i], x, y),
        forall|i: int, j: int| 0 <= i < 9 && 0 <= j < 9 && has(#[trigger] cells[i], x, y) && has(#[trigger] cells[j], x, y) ==> i == j,
{
    let n = 3 * third(a.t as int, a.b as int, y) + third(a.l as int, a.r as int, x);
    assert(is_cell(a, n, cells[n]));
    assert(has(cells[n], x, y));
    assert forall|i: int| 0 <= i < 9 && has(#[trigger] cells[i], x, y) implies i == n by {
        assert(is_cell(a, i, cells[i]));
        assert(i == 3 * (i / 3) + i % 3);
        let (c, r) = (i % 3, i / 3);
        assert(c == 0 || c == 1 || c == 2);
        assert(r == 0 || r == 1 || r == 2);
    }
}

pub open spec fn all_full(m: Seq<Rect>) -> bool { m.len() > 0 && forall|i: int| 0 <= i < m.len() ==> full(#[trigger] m[i]) }

/// Every zoomed area is non-empty, on the monitor and inside the one before.
spec fn nested(m: Rect, z: Seq<Rect>) -> bool {
    &&& forall|i: int| 0 <= i < z.len() ==> full(#[trigger] z[i]) && inside(z[i], m)
    &&& forall|i: int, j: int| 0 <= i && j == i + 1 && j < z.len() ==> inside(#[trigger] z[j], #[trigger] z[i])
}

/// What the grid shows and whether it is over.
pub struct Shown {
    pub at: int,
    pub zooms: Seq<Rect>,
    pub done: bool,
}

impl Grid {
    pub closed spec fn all(&self) -> Seq<Rect> { self.monitors@ }

    pub closed spec fn shown(&self) -> Shown { Shown { at: self.at as int, zooms: self.zooms@, done: self.finished } }

    pub open spec fn screen(&self) -> Rect { self.all()[self.shown().at] }

    /// The area that the next key divides or clicks.
    pub open spec fn now(&self) -> Rect {
        let z = self.shown().zooms;
        if z.len() == 0 { self.screen() } else { z.last() }
    }

    pub closed spec fn mod_keys(&self) -> (bool, bool, bool, bool) { self.mods.keys() }

    /// The key-down of `vk` (a `unified` code) was swallowed and its key-up has not come yet.
    pub closed spec fn holds(&self, vk: u32) -> bool { bit_at(self.held@, slot(vk)) }

    /// `vk` opened the grid and is still down.
    pub closed spec fn opened_by(&self, vk: u32) -> bool { vk != 0 && vk == self.opener }

    #[verifier::type_invariant]
    closed spec fn ok(&self) -> bool {
        &&& all_full(self.monitors@)
        &&& self.at < self.monitors@.len()
        &&& nested(self.monitors@[self.at as int], self.zooms@)
    }
}

/// What the first key-down of a non-modifier key does (`vk`: its `unified` code) while the grid is open: `o` becomes `f`. `n` = number of monitors, `now` = the area.
pub open spec fn pressed(n: int, now: Rect, kind: Mod, o: Shown, f: Shown, vk: u32, e: Event) -> bool {
    if cell_of(vk) is Some {
        if splits(now) {
            &&& e == Event::Redraw && f.at == o.at && !f.done
            &&& f.zooms.len() == o.zooms.len() + 1 && f.zooms.drop_last() == o.zooms
            &&& is_cell(now, cell_of(vk).unwrap(), f.zooms.last())
        } else {
            e == Event::None && f == o
        }
    } else if vk == 0x08 || vk == 0x60 {
        &&& f.at == o.at && !f.done
        &&& f.zooms == if o.zooms.len() == 0 { o.zooms } else { o.zooms.drop_last() }
        &&& e == if o.zooms.len() == 0 { Event::None } else { Event::Redraw }
    } else if vk == 0x09 {
        let next = if kind == Mod::Right { if o.at == 0 { n - 1 } else { o.at - 1 } } else if o.at + 1 == n { 0 } else { o.at + 1 };
        e == Event::Redraw && f == Shown { at: next, zooms: Seq::empty(), done: false }
    } else {
        &&& e == if vk == 0x0D || vk == 0x20 || vk == 0x6B { Event::Click(kind) } else { Event::Close }
        &&& f == Shown { done: true, ..o }
    }
}

}

#[cfg_attr(verus_only, verus_spec(r =>
    requires a <= b, k <= 3,
    ensures r == cut(a as int, b as int, k as int), a <= r <= b,
))]
fn edge(a: i32, b: i32, k: usize) -> i32 {
    let size = b as i64 - a as i64;
    match k {
        0 => a,
        1 => (a as i64 + size / 3) as i32,
        2 => (a as i64 + size * 2 / 3) as i32,
        _ => b,
    }
}

/// Cell `i` (0..9, row by row) of an area; the sizes of two cells differ by at most 1 px. An area that is turned inside out counts as
/// empty and an index beyond the last cell as the last one.
#[cfg_attr(verus_only, verus_spec(r => ensures
    a.l <= a.r && a.t <= a.b && i < 9 ==> is_cell(*a, i as int, r),
    a.l <= a.r && a.t <= a.b ==> inside(r, *a),
    a.r - a.l >= 3 && a.b - a.t >= 3 ==> full(r),
    r.l <= r.r, r.t <= r.b,
))]
pub fn cell(a: &Rect, i: usize) -> Rect {
    let i = if i < 9 { i } else { 8 };
    let (right, bottom) = (a.r.max(a.l), a.b.max(a.t));
    let (col, row) = (i % 3, i / 3);
    Rect { l: edge(a.l, right, col), t: edge(a.t, bottom, row), r: edge(a.l, right, col + 1), b: edge(a.t, bottom, row + 1) }
}

/// Can the area be divided once more?
#[cfg_attr(verus_only, verus_spec(r => ensures r == splits(*a)))]
pub fn can_split(a: &Rect) -> bool {
    let (w, h) = (a.r as i64 - a.l as i64, a.b as i64 - a.t as i64);
    w >= 3 && h >= 3 && (w >= 9 || h >= 9)
}

/// One code per key of the numeric keypad, whatever NumLock and Shift make of it. `extended` = the hook's flag; the real arrow keys,
/// Home, Insert and so on have it and stay what they are.
#[cfg_attr(verus_only, verus_spec(r => ensures r == unified(vk, extended)))]
pub fn unify(vk: u32, extended: bool) -> u32 {
    if extended {
        return vk;
    }
    match vk {
        0x2D => 0x60, // Insert
        0x23 => 0x61, // End
        0x28 => 0x62, // Down
        0x22 => 0x63, // Page Down
        0x25 => 0x64, // Left
        0x0C => 0x65, // Clear
        0x27 => 0x66, // Right
        0x24 => 0x67, // Home
        0x26 => 0x68, // Up
        0x21 => 0x69, // Page Up
        0x2E => 0x6E, // Delete
        _ => vk,
    }
}

/// With NumLock on, holding Shift while pressing a keypad digit makes Windows report Shift as released for as long as the digit is
/// down. It marks these events, which no key caused, with 0x200 in the scan code; the grid must not see them.
#[cfg_attr(verus_only, verus_spec(r => ensures r == ((vk == 0x10 || vk == 0xA0 || vk == 0xA1) && (scan == 0x22A || scan == 0x236))))]
pub fn is_fake_shift(vk: u32, scan: u32) -> bool {
    (vk == 0x10 || vk == 0xA0 || vk == 0xA1) && (scan == 0x22A || scan == 0x236)
}

/// The cell of a virtual key (a code from `unify`).
#[cfg_attr(verus_only, verus_spec(r => ensures match r { Some(i) => i < 9 && cell_of(vk) == Some(i as int), None => cell_of(vk) is None }))]
pub fn key_cell(vk: u32) -> Option<usize> {
    match vk {
        0x55 => Some(0),
        0x49 => Some(1),
        0x4F => Some(2),
        0x4A => Some(3),
        0x4B => Some(4),
        0x4C => Some(5),
        0x4D => Some(6),
        0xBC => Some(7),
        0xBE => Some(8),
        0x67..=0x69 => Some((vk - 0x67) as usize),
        0x64..=0x66 => Some((vk - 0x61) as usize),
        0x61..=0x63 => Some((vk - 0x5B) as usize),
        _ => None,
    }
}

/// The first monitor that contains the point, else the first one.
#[cfg_attr(verus_only, verus_spec(r => ensures
    monitors@.len() > 0 ==> r < monitors@.len(),
    (exists|i: int| 0 <= i < monitors@.len() && has(#[trigger] monitors@[i], x as int, y as int)) ==> has(monitors@[r as int], x as int, y as int),
))]
fn find_monitor(monitors: &[Rect], x: i32, y: i32) -> usize {
    let mut i: usize = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant i <= monitors@.len(), forall|j: int| 0 <= j < i ==> !has(#[trigger] monitors@[j], x as int, y as int),
        decreases monitors@.len() - i,
    ))]
    while i < monitors.len() {
        let m = monitors[i];
        if m.l <= x && x < m.r && m.t <= y && y < m.b {
            return i;
        }
        i += 1;
    }
    0
}

#[cfg_attr(verus_only, verus_spec(r => ensures r == all_full(monitors@)))]
fn usable(monitors: &[Rect]) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant i <= monitors@.len(), forall|j: int| 0 <= j < i ==> full(#[trigger] monitors@[j]),
        decreases monitors@.len() - i,
    ))]
    while i < monitors.len() {
        let m = monitors[i];
        if m.l >= m.r || m.t >= m.b {
            return false;
        }
        i += 1;
    }
    !monitors.is_empty()
}

#[cfg_attr(verus_only, verus_verify)]
impl Grid {
    /// Opens on the monitor with the point (x, y). None if there is no monitor or one of them is empty. `opener` = the hotkey's key if it is
    /// still down, else 0; `mods` = the modifier keys that are physically down right now.
    #[cfg_attr(verus_only, verus_spec(r => ensures
        r is Some == all_full(monitors@),
        r matches Some(g) ==> {
            &&& g.all() == monitors@
            &&& 0 <= g.shown().at < monitors@.len() && g.shown().zooms.len() == 0 && !g.shown().done
            &&& (exists|i: int| 0 <= i < monitors@.len() && has(#[trigger] monitors@[i], x as int, y as int)) ==> has(g.screen(), x as int, y as int)
            &&& g.mod_keys() == mods.keys()
            &&& forall|k: u32| !g.holds(k)
            &&& forall|k: u32| g.opened_by(k) == (k != 0 && k == opener)
        },
    ))]
    pub fn new(monitors: Vec<Rect>, x: i32, y: i32, opener: u32, mods: Mods) -> Option<Grid> {
        if !usable(&monitors) {
            return None;
        }
        let at = find_monitor(&monitors, x, y);
        proof! {
            assert forall|b: u32| b < 64 implies 0u64 & (1u64 << b) == 0 by {
                assert(0u64 & (1u64 << b) == 0) by (bit_vector);
            }
        }
        Some(Grid { monitors, at, zooms: Vec::new(), mods, opener, finished: false, held: [0; 4] })
    }

    /// One physical (non-injected) key event from the low-level hook, with its extended-key flag.
    #[cfg_attr(verus_only, verus_spec(r => ensures
        final(self).all() == old(self).all(),
        final(self).mod_keys() == if is_mod(vk) { track(old(self).mod_keys(), vk, down) } else { old(self).mod_keys() },
        // modifiers and key-ups change nothing but themselves
        is_mod(vk) || !down ==> final(self).shown() == old(self).shown(),
        is_mod(vk) ==> {
            &&& !r.swallow
            &&& r.event == if kind_of(final(self).mod_keys()) == kind_of(old(self).mod_keys()) { Event::None } else { Event::Redraw }
            &&& forall|k: u32| final(self).holds(k) == old(self).holds(k)
        },
        // the key that opened the grid: its repeats are swallowed, its key-up passes, and from then on it is a key like any other
        !is_mod(vk) && old(self).opened_by(vk) ==> {
            &&& r == Decision { swallow: down, event: Event::None }
            &&& final(self).shown() == old(self).shown()
            &&& final(self).opened_by(vk) == down
            &&& forall|k: u32| final(self).holds(k) == old(self).holds(k)
        },
        !is_mod(vk) && !old(self).opened_by(vk) ==> {
            &&& r.swallow == (down || old(self).holds(unified(vk, extended)))
            &&& final(self).holds(unified(vk, extended)) == down
            &&& forall|k: u32| slot(k) != slot(unified(vk, extended)) ==> final(self).holds(k) == old(self).holds(k)
            &&& !down ==> r.event == Event::None
        },
        // auto-repeat and keys after the end do nothing
        !is_mod(vk) && down && (old(self).shown().done || old(self).holds(unified(vk, extended))) ==> {
            r.event == Event::None && final(self).shown() == old(self).shown()
        },
        !is_mod(vk) && down && !old(self).opened_by(vk) && !old(self).shown().done && !old(self).holds(unified(vk, extended)) ==> pressed(
            old(self).all().len() as int, old(self).now(), kind_of(old(self).mod_keys()), old(self).shown(), final(self).shown(),
            unified(vk, extended), r.event,
        ),
    ))]
    pub fn on_key(&mut self, vk: u32, extended: bool, down: bool) -> Decision {
        proof! { use_type_invariant(&*self); }
        if is_modifier(vk) {
            let before = self.mods.kind();
            self.mods = self.mods.after(vk, down);
            let event = if self.mods.kind() == before { Event::None } else { Event::Redraw };
            return Decision { swallow: false, event };
        }
        if vk != 0 && vk == self.opener {
            if !down {
                self.opener = 0;
            }
            return Decision { swallow: down, event: Event::None };
        }
        let key = unify(vk, extended);
        let repeat = has_bit(&self.held, key);
        self.held = with_bit(self.held, key, down);
        let event = if down && !repeat && !self.finished { self.press(key) } else { Event::None };
        Decision { swallow: down || repeat, event }
    }

    /// The prover allows no growing or shrinking in place, because the type invariant would be open meanwhile.
    #[cfg_attr(verus_only, verus_spec(r => ensures
        r@ == old(self).zooms@,
        final(self).zooms@.len() == 0,
        final(self).monitors == old(self).monitors, final(self).at == old(self).at, final(self).mods == old(self).mods,
        final(self).opener == old(self).opener, final(self).finished == old(self).finished, final(self).held == old(self).held,
    ))]
    fn take_zooms(&mut self) -> Vec<Rect> {
        let mut zooms = Vec::new();
        proof! { use_type_invariant(&*self); }
        core::mem::swap(&mut self.zooms, &mut zooms);
        zooms
    }

    #[cfg_attr(verus_only, verus_spec(r =>
        requires !old(self).shown().done,
        ensures
            final(self).all() == old(self).all(),
            final(self).mod_keys() == old(self).mod_keys(),
            forall|k: u32| final(self).holds(k) == old(self).holds(k),
            forall|k: u32| final(self).opened_by(k) == old(self).opened_by(k),
            pressed(
                old(self).all().len() as int, old(self).now(), kind_of(old(self).mod_keys()), old(self).shown(), final(self).shown(), vk, r,
            ),
    ))]
    fn press(&mut self, vk: u32) -> Event {
        proof! { use_type_invariant(&*self); }
        if let Some(i) = key_cell(vk) {
            let now = self.area();
            if !can_split(&now) {
                return Event::None;
            }
            let next = cell(&now, i);
            let mut zooms = self.take_zooms();
            zooms.push(next);
            self.zooms = zooms;
            proof! { assert(self.zooms@.drop_last() =~= old(self).zooms@); }
            return Event::Redraw;
        }
        match vk {
            0x08 | 0x60 => {
                if self.zooms.is_empty() {
                    return Event::None;
                }
                let mut zooms = self.take_zooms();
                zooms.pop();
                self.zooms = zooms;
                Event::Redraw
            }
            0x09 => {
                let last = self.monitors.len() - 1;
                let next = if self.mods.kind() == Mod::Right {
                    if self.at == 0 {
                        last
                    } else {
                        self.at - 1
                    }
                } else if self.at == last {
                    0
                } else {
                    self.at + 1
                };
                self.zooms = Vec::new();
                self.at = next;
                proof! { assert(self.zooms@ =~= Seq::<Rect>::empty()); }
                Event::Redraw
            }
            0x0D | 0x20 | 0x6B => {
                self.finished = true;
                Event::Click(self.mods.kind())
            }
            _ => {
                self.finished = true;
                Event::Close
            }
        }
    }

    /// The part of the monitor that the next key divides or clicks.
    #[cfg_attr(verus_only, verus_spec(r => ensures r == self.now(), full(r), inside(r, self.screen())))]
    pub fn area(&self) -> Rect {
        proof! { use_type_invariant(self); }
        let n = self.zooms.len();
        if n == 0 {
            self.monitors[self.at]
        } else {
            self.zooms[n - 1]
        }
    }

    /// The centre of the area; always a pixel of it.
    #[cfg_attr(verus_only, verus_spec(r => ensures
        has(self.now(), r.0 as int, r.1 as int),
        r.0 == self.now().l + (self.now().r - self.now().l) / 2,
        r.1 == self.now().t + (self.now().b - self.now().t) / 2,
    ))]
    pub fn target(&self) -> (i32, i32) {
        let a = self.area();
        ((a.l as i64 + (a.r as i64 - a.l as i64) / 2) as i32, (a.t as i64 + (a.b as i64 - a.t as i64) / 2) as i32)
    }

    /// The whole monitor being shown.
    #[cfg_attr(verus_only, verus_spec(r => ensures r == self.screen(), full(r)))]
    pub fn screen_rect(&self) -> Rect {
        proof! { use_type_invariant(self); }
        self.monitors[self.at]
    }

    /// Position of the shown monitor in the list given to `new`.
    #[cfg_attr(verus_only, verus_spec(r => ensures r == self.shown().at, r < self.all().len()))]
    pub fn monitor(&self) -> usize {
        proof! { use_type_invariant(self); }
        self.at
    }

    /// Shift wins over Ctrl.
    #[cfg_attr(verus_only, verus_spec(r => ensures r == kind_of(self.mod_keys())))]
    pub fn modifier(&self) -> Mod {
        self.mods.kind()
    }
}
