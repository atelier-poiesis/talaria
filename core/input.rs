//! Keyboard state machine while hints are visible: modifiers, typed prefix, which keys to swallow.
#[cfg(verus_only)]
use crate::labels::{digit_of, prefix_digits, same_digits_same_number};
use crate::labels::{find, Labels};
#[cfg(verus_only)]
use vstd::arithmetic::{div_mod::*, power::*};
#[cfg(verus_only)]
use vstd::prelude::*;

#[cfg_attr(verus_only, verus_verify)]
#[cfg_attr(verus_only, derive(Structural))]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Mod {
    None,
    Right,
    Double,
}

#[cfg_attr(verus_only, verus_verify)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Event {
    None,
    Redraw,
    Close,
    Complete { index: usize, kind: Mod },
}

#[cfg_attr(verus_only, verus_verify)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Decision {
    pub swallow: bool,
    pub event: Event,
}

/// The typed letters as a number of `len` digits. `span` = how many label numbers share this prefix = n^(label length - len).
#[cfg_attr(verus_only, verus_verify)]
#[derive(Clone, Copy)]
struct Prefix {
    len: usize,
    value: usize,
    span: usize,
}

/// Which physical modifier keys are down.
#[cfg_attr(verus_only, verus_verify)]
#[derive(Clone, Copy)]
pub struct Mods {
    pub lshift: bool,
    pub rshift: bool,
    pub lctrl: bool,
    pub rctrl: bool,
}

#[cfg_attr(verus_only, verus_verify)]
pub struct Input {
    labels: Labels,
    typed: Prefix,
    mods: Mods,
    /// Close or Complete was reported.
    finished: bool,
    /// Bit per virtual key: its key-down was swallowed, so its key-up must be too.
    held: [u64; 4],
}

#[cfg(verus_only)]
verus! {

pub open spec fn is_mod(vk: u32) -> bool {
    vk == 0x10 || vk == 0x11 || vk == 0x12 || 0xA0 <= vk <= 0xA5 || vk == 0x5B || vk == 0x5C
}

/// The character a virtual key types, 0 for keys that are neither a letter nor a digit.
pub open spec fn char_of(vk: u32) -> u8 {
    if 0x41 <= vk <= 0x5A { (vk + 32) as u8 } else if 0x30 <= vk <= 0x39 { vk as u8 } else { 0 }
}

/// Real virtual keys are 1..=255; everything else shares slot 0.
pub open spec fn slot(vk: u32) -> u32 { if vk < 256 { vk } else { 0 } }

pub open spec fn bit_at(h: Seq<u64>, k: u32) -> bool { h[k as int / 64] & (1u64 << (k % 64)) != 0 }

/// `v` as `k` digits in base `n`.
spec fn digits(n: int, k: int, v: int) -> Seq<int> { Seq::new(k as nat, |p: int| digit_of(n, k, v, p)) }

/// Shift wins over Ctrl.
pub open spec fn kind_of(m: (bool, bool, bool, bool)) -> Mod {
    if m.0 || m.1 { Mod::Right } else if m.2 || m.3 { Mod::Double } else { Mod::None }
}

impl Mods {
    pub open spec fn keys(self) -> (bool, bool, bool, bool) { (self.lshift, self.rshift, self.lctrl, self.rctrl) }
}

spec fn prefix_ok(l: Labels, p: Prefix) -> bool {
    &&& p.len <= l.width()
    &&& p.span == pow(l.n(), (l.width() - p.len) as nat)
    &&& p.value < pow(l.n(), p.len as nat)
    &&& p.value == 0 && p.len == 0 || p.value * p.span < l.total()
}

impl Input {
    pub closed spec fn lab(&self) -> Labels { self.labels }

    /// The typed letters as alphabet indices.
    pub closed spec fn letters(&self) -> Seq<int> { digits(self.labels.n(), self.typed.len as int, self.typed.value as int) }

    /// Close or Complete was reported.
    pub closed spec fn done(&self) -> bool { self.finished }

    /// The key-down of `vk` was swallowed and its key-up has not come yet.
    pub closed spec fn holds(&self, vk: u32) -> bool { bit_at(self.held@, slot(vk)) }

    /// Down state of (left Shift, right Shift, left Ctrl, right Ctrl).
    pub closed spec fn mod_keys(&self) -> (bool, bool, bool, bool) { self.mods.keys() }

    /// Shift wins over Ctrl.
    pub open spec fn mod_now(&self) -> Mod { kind_of(self.mod_keys()) }

    #[verifier::type_invariant]
    closed spec fn ok(&self) -> bool {
        &&& self.labels.ok()
        &&& prefix_ok(self.labels, self.typed)
        &&& self.typed.len == self.labels.width() ==> self.finished
    }

    /// Nothing but the modifier keys differs.
    pub open spec fn same_but_mods(&self, o: &Input) -> bool {
        &&& self.lab() == o.lab()
        &&& self.letters() == o.letters()
        &&& self.done() == o.done()
        &&& forall|k: u32| self.holds(k) == o.holds(k)
    }
}

/// Label `i` starts with the letters `typed`.
pub open spec fn starts_with(l: Labels, i: int, typed: Seq<int>) -> bool { typed.is_prefix_of(l.label(i)) }

/// (left Shift, right Shift, left Ctrl, right Ctrl) after a modifier key event.
pub open spec fn track(m: (bool, bool, bool, bool), vk: u32, down: bool) -> (bool, bool, bool, bool) {
    (
        if vk == 0xA0 || vk == 0x10 { down } else { m.0 },
        if vk == 0xA1 || vk == 0x10 { down } else { m.1 },
        if vk == 0xA2 || vk == 0x11 { down } else { m.2 },
        if vk == 0xA3 || vk == 0x11 { down } else { m.3 },
    )
}

/// What a non-modifier key-down does while the session is running: typed letters `o` become `f`, `done` = the session is over.
pub open spec fn pressed(l: Labels, kind: Mod, o: Seq<int>, f: Seq<int>, done: bool, vk: u32, e: Event) -> bool {
    let alpha = l.letters();
    if vk == 0x08 {
        &&& !done
        &&& f == if o.len() == 0 { o } else { o.drop_last() }
        &&& e == if o.len() == 0 { Event::None } else { Event::Redraw }
    } else if vk == 0x1B || !alpha.contains(char_of(vk)) {
        e == Event::Close && done && f == o
    } else {
        exists|d: int| 0 <= d < alpha.len() && alpha[d] == char_of(vk) && typed_letter(l, kind, o, f, done, #[trigger] o.push(d), e)
    }
}

/// `pressed` for a letter that would make the typed letters `next`.
pub open spec fn typed_letter(l: Labels, kind: Mod, o: Seq<int>, f: Seq<int>, done: bool, next: Seq<int>, e: Event) -> bool {
    if forall|i: int| 0 <= i < l.total() ==> !starts_with(l, i, next) {
        // no such label: the key is ignored
        e == Event::None && !done && f == o
    } else if next.len() < l.width() {
        e == Event::Redraw && !done && f == next
    } else {
        // the label is complete
        &&& done && f == next
        &&& e matches Event::Complete { index, kind: k } && index < l.total() && l.label(index as int) == next && k == kind
    }
}

/// Labels have at most 36 * MAX_COUNT possible numbers.
proof fn cap_bound(l: Labels)
    requires l.ok(),
    ensures pow(l.n(), l.width() as nat) <= 180_000,
{
    let n = l.n();
    lemma_pow1(n);
    if l.width() > 1 {
        let m = (l.width() - 1) as nat;
        lemma_pow_adds(n, 1, m);
        assert(n * pow(n, m) <= 36 * 5000) by (nonlinear_arith) requires 2 <= n <= 36, pow(n, m) < 5000;
    }
}

/// Backspace on a valid prefix.
proof fn pop_ok(l: Labels, p: Prefix)
    requires
        l.ok(),
        prefix_ok(l, p),
        p.len >= 1,
    ensures
        p.span * l.n() == pow(l.n(), (l.width() - p.len + 1) as nat) <= 180_000,
        p.value as int / l.n() < pow(l.n(), (p.len - 1) as nat),
        (p.value as int / l.n()) * (p.span * l.n()) < l.total(),
        digits(l.n(), p.len - 1, p.value as int / l.n()) == digits(l.n(), p.len as int, p.value as int).drop_last(),
{
    let (n, len, v, span) = (l.n(), p.len as int, p.value as int, p.span as int);
    cap_bound(l);
    lemma_pow1(n);
    lemma_pow_adds(n, (l.width() - len) as nat, 1);
    lemma_pow_increases(n as nat, (l.width() - len + 1) as nat, l.width() as nat);
    lemma_pow_adds(n, 1, (len - 1) as nat);
    lemma_multiply_divide_lt(v, n, pow(n, (len - 1) as nat));
    lemma_fundamental_div_mod(v, n);
    lemma_mod_bound(v, n);
    let q = v / n;
    assert(q * (span * n) <= v * span) by (nonlinear_arith) requires n * q <= v, span >= 0;
    digits_pop(n, len, v);
}

/// A valid prefix extended by one letter; it may match no label.
proof fn push_ok(l: Labels, p: Prefix, d: int)
    requires
        l.ok(),
        prefix_ok(l, p),
        p.len < l.width(),
        0 <= d < l.n(),
    ensures
        p.span as int / l.n() == pow(l.n(), (l.width() - p.len - 1) as nat) >= 1,
        p.value * l.n() + d < pow(l.n(), (p.len + 1) as nat) <= 180_000,
        (p.value * l.n() + d) * (p.span as int / l.n()) <= 180_000,
        digits(l.n(), p.len + 1, p.value * l.n() + d) == digits(l.n(), p.len as int, p.value as int).push(d),
{
    let (n, len, v) = (l.n(), p.len as int, p.value as int);
    let s = pow(n, (l.width() - len - 1) as nat);
    let (a, b) = (pow(n, len as nat), pow(n, (len + 1) as nat));
    let w = v * n + d;
    cap_bound(l);
    lemma_pow1(n);
    lemma_pow_positive(n, (l.width() - len - 1) as nat);
    lemma_pow_adds(n, (l.width() - len - 1) as nat, 1);
    lemma_fundamental_div_mod_converse(p.span as int, n, s, 0);
    lemma_pow_adds(n, len as nat, 1);
    assert(0 <= w < b) by (nonlinear_arith) requires w == v * n + d, 0 <= d < n, 0 <= v < a, b == a * n;
    lemma_pow_adds(n, (len + 1) as nat, (l.width() - len - 1) as nat);
    lemma_pow_increases(n as nat, (len + 1) as nat, l.width() as nat);
    assert(w * s <= b * s) by (nonlinear_arith) requires w <= b, s >= 1;
    digits_push(n, len, v, d);
}

/// A label that starts with as many letters as it has is the typed one.
proof fn completes(l: Labels, kind: Mod, o: Seq<int>, next: Seq<int>, index: usize)
    requires
        index < l.total(),
        next.len() == l.width(),
        starts_with(l, index as int, next),
    ensures
        typed_letter(l, kind, o, next, true, next, Event::Complete { index, kind }),
{
    let label = l.label(index as int);
    assert(label.subrange(0, next.len() as int) =~= label);
}

/// The labels that start with the k digits of `v` are exactly v*n^(len-k) .. (v+1)*n^(len-k).
proof fn range_is_prefix(l: Labels, k: int, v: int, i: int)
    requires
        l.ok(),
        0 <= k <= l.width(),
        0 <= v < pow(l.n(), k as nat),
        0 <= i < l.total(),
    ensures
        digits(l.n(), k, v).is_prefix_of(l.label(i)) <==> v * pow(l.n(), (l.width() - k) as nat) <= i < (v + 1) * pow(
            l.n(), (l.width() - k) as nat),
{
    let (n, len) = (l.n(), l.width());
    let span = pow(n, (len - k) as nat);
    let q = i / span;
    let d = digits(n, k, v);
    lemma_pow_positive(n, (len - k) as nat);
    lemma_pow_adds(n, (len - k) as nat, k as nat);
    lemma_fundamental_div_mod(i, span);
    lemma_mod_bound(i, span);
    lemma_div_pos_is_pos(i, span);
    lemma_multiply_divide_lt(i, span, pow(n, k as nat));
    assert forall|p: int| 0 <= p < k implies #[trigger] l.label(i)[p] == digit_of(n, k, q, p) by {
        prefix_digits(n, len, k, i, p);
    }
    if d.is_prefix_of(l.label(i)) {
        assert forall|p: int| 0 <= p < k implies #[trigger] digit_of(n, k, v, p) == digit_of(n, k, q, p) by {
            assert(d[p] == l.label(i).subrange(0, k)[p]);
            assert(l.label(i)[p] == digit_of(n, k, q, p));
        }
        same_digits_same_number(n, k as nat, v, q);
        assert(v * span <= i < (v + 1) * span) by (nonlinear_arith)
            requires i == span * v + i % span, 0 <= i % span < span;
    }
    if v * span <= i < (v + 1) * span {
        assert((v + 1) * span == v * span + span) by (nonlinear_arith);
        lemma_fundamental_div_mod_converse(i, span, v, i - v * span);
        assert(d =~= l.label(i).subrange(0, k));
    }
}

/// Typing a letter appends a digit.
proof fn digits_push(n: int, k: int, v: int, d: int)
    requires n >= 2, k >= 0, v >= 0, 0 <= d < n,
    ensures digits(n, k + 1, v * n + d) == digits(n, k, v).push(d),
{
    let w = v * n + d;
    lemma_pow0(n);
    lemma_pow1(n);
    lemma_fundamental_div_mod_converse(w, n, v, d);
    assert(w >= 0) by (nonlinear_arith) requires w == v * n + d, v >= 0, d >= 0, n >= 2;
    lemma_div_basics(w);
    assert forall|p: int| 0 <= p < k implies digit_of(n, k + 1, w, p) == digit_of(n, k, v, p) by {
        prefix_digits(n, k + 1, k, w, p);
    }
    assert(digits(n, k + 1, w) =~= digits(n, k, v).push(d));
}

/// Backspace drops the last digit.
proof fn digits_pop(n: int, k: int, v: int)
    requires n >= 2, k >= 1, v >= 0,
    ensures digits(n, k - 1, v / n) == digits(n, k, v).drop_last(),
{
    lemma_pow1(n);
    assert forall|p: int| 0 <= p < k - 1 implies digit_of(n, k - 1, v / n, p) == digit_of(n, k, v, p) by {
        prefix_digits(n, k, k - 1, v, p);
    }
    assert(digits(n, k - 1, v / n) =~= digits(n, k, v).drop_last());
}

}

#[cfg_attr(verus_only, verus_spec(r => ensures r == is_mod(vk)))]
pub(crate) fn is_modifier(vk: u32) -> bool {
    matches!(vk, 0x10..=0x12 | 0xA0..=0xA5 | 0x5B | 0x5C)
}

#[cfg_attr(verus_only, verus_spec(r => ensures r == bit_at(h@, slot(vk))))]
pub(crate) fn has_bit(h: &[u64; 4], vk: u32) -> bool {
    let k = if vk < 256 { vk } else { 0 };
    h[(k / 64) as usize] & (1u64 << (k % 64)) != 0
}

#[cfg_attr(verus_only, verus_spec(r => ensures
    bit_at(r@, slot(vk)) == on,
    forall|o: u32| slot(o) != slot(vk) ==> bit_at(r@, slot(o)) == bit_at(h@, slot(o)),
))]
pub(crate) fn with_bit(h: [u64; 4], vk: u32, on: bool) -> [u64; 4] {
    let k = if vk < 256 { vk } else { 0 };
    let (word, bit) = ((k / 64) as usize, k % 64);
    let old = h[word];
    let new = if on { old | (1u64 << bit) } else { old & !(1u64 << bit) };
    let mut r = h;
    r[word] = new;
    proof! {
        assert((old | (1u64 << bit)) & (1u64 << bit) != 0) by (bit_vector) requires bit < 64;
        assert((old & !(1u64 << bit)) & (1u64 << bit) == 0) by (bit_vector);
        assert forall|o: u32| slot(o) != slot(vk) implies bit_at(r@, slot(o)) == bit_at(h@, slot(o)) by {
            let b = slot(o) % 64;
            if slot(o) as int / 64 == word {
                assert(b != bit);
                assert((old | (1u64 << bit)) & (1u64 << b) == old & (1u64 << b)) by (bit_vector)
                    requires b != bit, b < 64, bit < 64;
                assert((old & !(1u64 << bit)) & (1u64 << b) == old & (1u64 << b)) by (bit_vector)
                    requires b != bit, b < 64, bit < 64;
            }
        }
    }
    r
}

#[cfg_attr(verus_only, verus_verify)]
impl Mods {
    /// The state after a key event; keys other than Shift and Ctrl change nothing.
    #[cfg_attr(verus_only, verus_spec(r => ensures r.keys() == track(self.keys(), vk, down)))]
    pub(crate) fn after(self, vk: u32, down: bool) -> Mods {
        Mods {
            lshift: if vk == 0xA0 || vk == 0x10 { down } else { self.lshift },
            rshift: if vk == 0xA1 || vk == 0x10 { down } else { self.rshift },
            lctrl: if vk == 0xA2 || vk == 0x11 { down } else { self.lctrl },
            rctrl: if vk == 0xA3 || vk == 0x11 { down } else { self.rctrl },
        }
    }

    /// Shift wins over Ctrl.
    #[cfg_attr(verus_only, verus_spec(r => ensures r == kind_of(self.keys())))]
    pub(crate) fn kind(self) -> Mod {
        if self.lshift || self.rshift {
            Mod::Right
        } else if self.lctrl || self.rctrl {
            Mod::Double
        } else {
            Mod::None
        }
    }
}

#[cfg_attr(verus_only, verus_verify)]
impl Input {
    /// Seeds with the modifier keys that are physically down right now.
    #[cfg_attr(verus_only, verus_spec(r => ensures
        r.lab() == labels,
        r.letters().len() == 0,
        !r.done(),
        r.mod_keys() == (lshift, rshift, lctrl, rctrl),
        forall|k: u32| !r.holds(k),
    ))]
    pub fn new(labels: Labels, lshift: bool, rshift: bool, lctrl: bool, rctrl: bool) -> Input {
        let (n, len) = (labels.alphabet().len(), labels.len());
        let mut span = 1;
        let mut i = 0;
        proof! { cap_bound(labels); lemma_pow0(n as int); }
        #[cfg_attr(verus_only, verus_spec(
            invariant
                2 <= n, i <= len, span == pow(n as int, i as nat), pow(n as int, len as nat) <= 180_000,
            decreases len - i,
        ))]
        while i < len {
            proof! {
                lemma_pow1(n as int);
                lemma_pow_adds(n as int, i as nat, 1);
                lemma_pow_increases(n as nat, (i + 1) as nat, len as nat);
            }
            span *= n;
            i += 1;
        }
        proof! {
            assert forall|b: u32| b < 64 implies 0u64 & (1u64 << b) == 0 by {
                assert(0u64 & (1u64 << b) == 0) by (bit_vector);
            }
        }
        Input {
            labels,
            typed: Prefix { len: 0, value: 0, span },
            mods: Mods { lshift, rshift, lctrl, rctrl },
            finished: false,
            held: [0; 4],
        }
    }

    /// One physical (non-injected) key event from the low-level hook.
    #[cfg_attr(verus_only, verus_spec(r => ensures
        final(self).lab() == old(self).lab(),
        is_mod(vk) ==> {
            &&& final(self).same_but_mods(old(self))
            &&& final(self).mod_keys() == track(old(self).mod_keys(), vk, down)
            &&& !r.swallow
            &&& r.event == if final(self).mod_now() == old(self).mod_now() { Event::None } else { Event::Redraw }
        },
        !is_mod(vk) ==> {
            &&& final(self).mod_keys() == old(self).mod_keys()
            &&& final(self).holds(vk) == down
            &&& forall|k: u32| slot(k) != slot(vk) ==> final(self).holds(k) == old(self).holds(k)
        },
        !is_mod(vk) && !down ==> {
            &&& r.swallow == old(self).holds(vk)
            &&& r.event == Event::None
            &&& final(self).letters() == old(self).letters()
            &&& final(self).done() == old(self).done()
        },
        !is_mod(vk) && down ==> r.swallow,
        !is_mod(vk) && down && old(self).done() ==> {
            &&& r.event == Event::None
            &&& final(self).letters() == old(self).letters()
            &&& final(self).done()
        },
        !is_mod(vk) && down && !old(self).done() ==> pressed(
            old(self).lab(), old(self).mod_now(), old(self).letters(), final(self).letters(), final(self).done(), vk, r.event,
        ),
    ))]
    pub fn on_key(&mut self, vk: u32, down: bool) -> Decision {
        proof! { use_type_invariant(&*self); }
        if is_modifier(vk) {
            let before = self.modifier();
            self.mods = self.mods.after(vk, down);
            let event = if self.modifier() == before { Event::None } else { Event::Redraw };
            return Decision { swallow: false, event };
        }
        let swallow = down || has_bit(&self.held, vk);
        self.held = with_bit(self.held, vk, down);
        let event = if down && !self.finished { self.press(vk) } else { Event::None };
        Decision { swallow, event }
    }

    /// A non-modifier key-down while the session is running.
    #[cfg_attr(verus_only, verus_spec(r => requires !old(self).done(), ensures
        final(self).lab() == old(self).lab(),
        final(self).mod_keys() == old(self).mod_keys(),
        forall|k: u32| final(self).holds(k) == old(self).holds(k),
        pressed(old(self).lab(), old(self).mod_now(), old(self).letters(), final(self).letters(), final(self).done(), vk, r),
    ))]
    fn press(&mut self, vk: u32) -> Event {
        proof! { use_type_invariant(&*self); cap_bound(self.labels); }
        let Prefix { len, value, span } = self.typed;
        let n = self.labels.alphabet().len();
        if vk == 0x08 {
            if len == 0 {
                return Event::None;
            }
            proof! { pop_ok(self.labels, self.typed); }
            self.typed = Prefix { len: len - 1, value: value / n, span: span * n };
            return Event::Redraw;
        }
        let c = match vk {
            0x41..=0x5A => (vk + 32) as u8,
            0x30..=0x39 => vk as u8,
            _ => 0,
        };
        let d = match find(self.labels.alphabet(), c) {
            Some(d) => d,
            None => {
                // Esc and every other key that is not a label letter
                self.finished = true;
                return Event::Close;
            }
        };
        proof! {
            push_ok(self.labels, self.typed, d as int);
            assert(value * n + d >= 0 && value * n <= 180_000);
        }
        let next = Prefix { len: len + 1, value: value * n + d, span: span / n };
        proof! {
            let l = self.labels;
            let typed = old(self).letters().push(d as int); // the witness for `pressed`
            assert(typed.len() == next.len);
            assert forall|i: int| 0 <= i < l.total() implies (starts_with(l, i, typed) <==> next.value * next.span <= i < (
                next.value + 1) * next.span) by {
                range_is_prefix(l, next.len as int, next.value as int, i);
            }
            let first = next.value * next.span;
            assert((next.value + 1) * next.span == next.value * next.span + next.span) by (nonlinear_arith);
            assert(first < l.total() ==> starts_with(l, first, typed));
            lemma_pow0(l.n());
        }
        if next.value * next.span >= self.labels.count() {
            return Event::None; // no such label
        }
        if next.len < self.labels.len() {
            self.typed = next;
            return Event::Redraw;
        }
        self.finished = true;
        self.typed = next;
        let (index, kind) = (next.value, self.modifier());
        proof! {
            let (l, typed) = (self.labels, old(self).letters().push(d as int));
            assert(l.width() - len - 1 == 0);
            assert(next.value * next.span <= next.value < (next.value + 1) * next.span) by (nonlinear_arith) requires next.span == 1;
            assert(starts_with(l, index as int, typed));
            assert(self.letters() == typed);
            completes(l, kind, old(self).letters(), typed, index);
        }
        Event::Complete { index, kind }
    }

    /// Shift wins over Ctrl.
    #[cfg_attr(verus_only, verus_spec(r => ensures r == self.mod_now()))]
    pub fn modifier(&self) -> Mod {
        self.mods.kind()
    }

    #[cfg_attr(verus_only, verus_spec(r => ensures r == self.letters().len(), r <= self.lab().width()))]
    pub fn typed_len(&self) -> usize {
        proof! { use_type_invariant(self); }
        self.typed.len
    }

    /// Labels start..end are the ones that still match what was typed.
    #[cfg_attr(verus_only, verus_spec(r => ensures
        r.0 <= r.1 <= self.lab().total(),
        self.lab().total() > 0 ==> r.0 < r.1,
        forall|i: int| 0 <= i < self.lab().total() ==> (starts_with(self.lab(), i, self.letters()) <==> r.0 <= i < r.1),
    ))]
    pub fn matching(&self) -> (usize, usize) {
        proof! {
            use_type_invariant(self);
            let (l, p) = (self.labels, self.typed);
            cap_bound(l);
            lemma_pow_positive(l.n(), (l.width() - p.len) as nat);
            lemma_pow_increases(l.n() as nat, (l.width() - p.len) as nat, l.width() as nat);
            assert((p.value + 1) * p.span == p.value * p.span + p.span) by (nonlinear_arith);
            assert forall|i: int| 0 <= i < l.total() implies (starts_with(l, i, self.letters()) <==> p.value * p.span <= i < (
                p.value + 1) * p.span) by {
                range_is_prefix(l, p.len as int, p.value as int, i);
            }
        }
        let (start, count) = (self.typed.value * self.typed.span, self.labels.count());
        let end = start + self.typed.span;
        (start, if end < count { end } else { count })
    }

    #[cfg_attr(verus_only, verus_spec(r => ensures *r == self.lab(), r.ok()))]
    pub fn labels(&self) -> &Labels {
        proof! { use_type_invariant(self); }
        &self.labels
    }
}
