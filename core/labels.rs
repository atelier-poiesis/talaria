//! Hint labels as base-n numbers: label i is i written with `len` digits over the alphabet.
//! Nothing is stored per label.
#[cfg(verus_only)]
use vstd::arithmetic::{div_mod::*, power::*};
#[cfg(verus_only)]
use vstd::prelude::*;
#[cfg(verus_only)]
use vstd::set_lib::*;

/// Hard cap on hints per activation (the INI allows 1..=4999).
#[cfg_attr(verus_only, verus_verify)] // lets other modules' proofs see the value
pub const MAX_COUNT: usize = 5000;

/// "sadfjklewcmpgh"; spelled out because the prover knows nothing about the bytes of a literal.
#[allow(clippy::byte_char_slices)]
const DEFAULT: [u8; 14] = [b's', b'a', b'd', b'f', b'j', b'k', b'l', b'e', b'w', b'c', b'm', b'p', b'g', b'h'];

#[cfg_attr(verus_only, verus_verify)]
pub struct Labels {
    alpha: Vec<u8>,
    count: usize,
    len: usize,
}

#[cfg(verus_only)]
verus! {

/// Digit `pos` (0 = most significant) of `v` written with `len` digits in base `n`.
pub open spec fn digit_of(n: int, len: int, v: int, pos: int) -> int {
    (v / pow(n, (len - 1 - pos) as nat)) % n
}

pub open spec fn lower_of(c: u8) -> u8 { if 65 <= c <= 90 { (c + 32) as u8 } else { c } }

pub open spec fn is_letter(c: u8) -> bool { 97 <= c <= 122 || 48 <= c <= 57 }

/// The letters of `s`, lower-cased, first occurrences only, in order.
pub open spec fn kept(s: Seq<u8>) -> Seq<u8>
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty()
    } else {
        let p = kept(s.drop_last());
        let c = lower_of(s.last());
        if is_letter(c) && !p.contains(c) { p.push(c) } else { p }
    }
}

pub closed spec fn default_letters() -> Seq<u8> { DEFAULT@ }

/// Between 2 and 36 different characters out of a-z0-9.
pub open spec fn alphabet_ok(a: Seq<u8>) -> bool {
    &&& 2 <= a.len() <= 36
    &&& a.no_duplicates()
    &&& forall|i: int| 0 <= i < a.len() ==> is_letter(#[trigger] a[i])
}

proof fn kept_ok(s: Seq<u8>)
    ensures
        kept(s).len() <= 36,
        kept(s).no_duplicates(),
        forall|i: int| 0 <= i < kept(s).len() ==> is_letter(#[trigger] kept(s)[i]),
    decreases s.len(),
{
    if s.len() > 0 {
        kept_ok(s.drop_last());
    }
    let k = kept(s);
    let m = k.map_values(|c: u8| c as int);
    let all = set_int_range(48, 58) + set_int_range(97, 123);
    assert(m.no_duplicates());
    m.unique_seq_to_set();
    lemma_int_range(48, 58);
    lemma_int_range(97, 123);
    lemma_len_union(set_int_range(48, 58), set_int_range(97, 123));
    assert(m.to_set().subset_of(all)) by {
        assert forall|x: int| m.to_set().contains(x) implies all.contains(x) by {
            let i = choose|i: int| 0 <= i < m.len() && m[i] == x;
            assert(is_letter(k[i]));
        }
    }
    lemma_len_subset(m.to_set(), all);
}

impl Labels {
    pub closed spec fn letters(&self) -> Seq<u8> { self.alpha@ }

    /// Number of labels.
    pub closed spec fn total(&self) -> int { self.count as int }

    /// Letters per label.
    pub closed spec fn width(&self) -> int { self.len as int }

    pub open spec fn n(&self) -> int { self.letters().len() as int }

    /// Label `i` as alphabet indices, first letter first.
    pub open spec fn label(&self, i: int) -> Seq<int> {
        Seq::new(self.width() as nat, |pos: int| digit_of(self.n(), self.width(), i, pos))
    }

    /// Holds for every value of the type. The last two lines say that `width` is minimal.
    #[verifier::type_invariant]
    pub open spec fn ok(&self) -> bool {
        &&& alphabet_ok(self.letters())
        &&& 0 <= self.total() <= MAX_COUNT
        &&& 1 <= self.width() <= 13
        &&& self.total() <= pow(self.n(), self.width() as nat)
        &&& self.width() == 1 || pow(self.n(), (self.width() - 1) as nat) < self.total()
    }

    /// Two different labels are different strings.
    pub proof fn labels_differ(self, i: int, j: int)
        requires
            self.ok(),
            0 <= i < self.total(),
            0 <= j < self.total(),
            i != j,
        ensures
            self.label(i) != self.label(j),
    {
        if self.label(i) == self.label(j) {
            let (n, len) = (self.n(), self.width());
            assert forall|p: int| 0 <= p < len implies #[trigger] digit_of(n, len, i, p) == digit_of(n, len, j, p) by {
                assert(self.label(i)[p] == self.label(j)[p]);
            }
            same_digits_same_number(n, len as nat, i, j);
        }
    }
}

/// The first k digits of `v` are the digits of `v / n^(len-k)`.
pub proof fn prefix_digits(n: int, len: int, k: int, v: int, pos: int)
    requires
        n >= 2,
        0 <= pos < k <= len,
        v >= 0,
    ensures
        digit_of(n, len, v, pos) == digit_of(n, k, v / pow(n, (len - k) as nat), pos),
{
    let hi = (len - k) as nat;
    let lo = (k - 1 - pos) as nat;
    lemma_pow_positive(n, hi);
    lemma_pow_positive(n, lo);
    lemma_pow_adds(n, hi, lo);
    lemma_div_denominator(v, pow(n, hi), pow(n, lo));
}

pub proof fn same_digits_same_number(n: int, len: nat, a: int, b: int)
    requires
        n >= 2,
        0 <= a < pow(n, len),
        0 <= b < pow(n, len),
        forall|p: int| 0 <= p < len ==> #[trigger] digit_of(n, len as int, a, p) == digit_of(n, len as int, b, p),
    ensures
        a == b,
    decreases len,
{
    lemma_pow0(n);
    if len > 0 {
        let m = (len - 1) as nat;
        lemma_pow1(n);
        lemma_pow_adds(n, m, 1);
        assert(n * pow(n, m) == pow(n, m) * n) by (nonlinear_arith);
        lemma_fundamental_div_mod(a, n);
        lemma_fundamental_div_mod(b, n);
        lemma_div_pos_is_pos(a, n);
        lemma_div_pos_is_pos(b, n);
        lemma_multiply_divide_lt(a, n, pow(n, m));
        lemma_multiply_divide_lt(b, n, pow(n, m));
        assert forall|p: int| 0 <= p < m implies #[trigger] digit_of(n, m as int, a / n, p) == digit_of(n, m as int, b / n, p) by {
            prefix_digits(n, len as int, m as int, a, p);
            prefix_digits(n, len as int, m as int, b, p);
            assert(digit_of(n, len as int, a, p) == digit_of(n, len as int, b, p));
        }
        same_digits_same_number(n, m, a / n, b / n);
        assert(digit_of(n, len as int, a, m as int) == digit_of(n, len as int, b, m as int));
        lemma_div_basics(a);
        lemma_div_basics(b);
    }
}

}

/// Position of `c` in `a`.
#[cfg_attr(verus_only, verus_spec(r => ensures match r {
    Some(i) => i < a@.len() && a@[i as int] == c,
    None => !a@.contains(c),
}))]
pub(crate) fn find(a: &[u8], c: u8) -> Option<usize> {
    let mut i = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant i <= a@.len(), forall|j: int| 0 <= j < i ==> a@[j] != c,
        decreases a@.len() - i,
    ))]
    while i < a.len() {
        if a[i] == c {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// Lower-cases, keeps the first occurrence of each a-z0-9; fewer than 2 left = the default alphabet.
#[cfg_attr(verus_only, verus_spec(r => ensures
    alphabet_ok(r@),
    r@ == if kept(alphabet@).len() < 2 { default_letters() } else { kept(alphabet@) },
))]
pub fn normalize(alphabet: &[u8]) -> Vec<u8> {
    let mut out: Vec<u8> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant i <= alphabet@.len(), out@ == kept(alphabet@.take(i as int)),
        decreases alphabet@.len() - i,
    ))]
    while i < alphabet.len() {
        let c = match alphabet[i] {
            c @ b'A'..=b'Z' => c + 32,
            c => c,
        };
        proof! {
            let t = alphabet@.take(i + 1);
            assert(t.drop_last() =~= alphabet@.take(i as int));
            assert(t.last() == alphabet@[i as int]);
        }
        if matches!(c, b'a'..=b'z' | b'0'..=b'9') && find(&out, c).is_none() {
            out.push(c);
        }
        i += 1;
    }
    proof! {
        assert(alphabet@.take(i as int) =~= alphabet@);
        kept_ok(alphabet@);
    }
    if out.len() < 2 {
        out.clear();
        out.extend_from_slice(&DEFAULT);
        proof! { assert(out@ =~= DEFAULT@); }
    }
    out
}

#[cfg_attr(verus_only, verus_verify)]
#[allow(clippy::len_without_is_empty)]
impl Labels {
    /// `count` is capped at MAX_COUNT.
    #[cfg_attr(verus_only, verus_spec(r => ensures
        r.ok(),
        r.total() == if count <= MAX_COUNT { count } else { MAX_COUNT },
        r.letters() == if kept(alphabet@).len() < 2 { default_letters() } else { kept(alphabet@) },
    ))]
    pub fn new(count: usize, alphabet: &[u8]) -> Labels {
        let alpha = normalize(alphabet);
        let count = if count <= MAX_COUNT { count } else { MAX_COUNT };
        let n = alpha.len();
        let mut len = 1;
        let mut cap = n;
        proof! { lemma_pow1(n as int); lemma_pow1(2); }
        #[cfg_attr(verus_only, verus_spec(
            invariant
                2 <= n <= 36,
                count <= MAX_COUNT,
                1 <= len <= 13,
                cap == pow(n as int, len as nat),
                cap >= pow(2, len as nat),
                len == 1 || pow(n as int, (len - 1) as nat) < count,
            decreases 13 - len,
        ))]
        while cap < count {
            proof! {
                reveal_with_fuel(pow, 14);
                assert(pow(2, 13) == 8192);
                if len >= 13 { lemma_pow_increases(2, 13, len as nat); }
                assert(pow(n as int, (len + 1) as nat) == n * pow(n as int, len as nat));
                assert(pow(2, (len + 1) as nat) == 2 * pow(2, len as nat));
                assert(2 * cap <= cap * n <= 36 * 5000 && cap * n == n * cap) by (nonlinear_arith) requires 2 <= n <= 36, cap <= 5000;
            }
            cap *= n;
            len += 1;
        }
        Labels { alpha, count, len }
    }

    #[cfg_attr(verus_only, verus_spec(r => ensures r == self.total(), self.ok()))]
    pub fn count(&self) -> usize {
        proof! { use_type_invariant(self); }
        self.count
    }

    /// Letters per label (all labels have the same length; at least 1).
    #[cfg_attr(verus_only, verus_spec(r => ensures r == self.width(), self.ok()))]
    pub fn len(&self) -> usize {
        proof! { use_type_invariant(self); }
        self.len
    }

    #[cfg_attr(verus_only, verus_spec(r => ensures r@ == self.letters(), self.ok()))]
    pub fn alphabet(&self) -> &[u8] {
        proof! { use_type_invariant(self); }
        &self.alpha
    }

    /// Alphabet index of letter `pos` (0 = first letter) of label `i`; 0 when out of range.
    #[cfg_attr(verus_only, verus_spec(r => ensures
        r < self.n(),
        r == if i < self.total() && pos < self.width() { self.label(i as int)[pos as int] } else { 0 },
    ))]
    pub fn digit(&self, i: usize, pos: usize) -> usize {
        proof! { use_type_invariant(self); }
        if i >= self.count || pos >= self.len {
            return 0;
        }
        let n = self.alpha.len();
        let mut v = i;
        let mut k = self.len - 1 - pos;
        proof! { lemma_pow0(n as int); lemma_div_basics(i as int); }
        #[cfg_attr(verus_only, verus_spec(
            invariant 2 <= n, k <= self.len - 1 - pos, v == i as int / pow(n as int, (self.len - 1 - pos - k) as nat),
            decreases k,
        ))]
        while k > 0 {
            proof! {
                let done = (self.len - 1 - pos - k) as nat;
                lemma_pow1(n as int);
                lemma_pow_adds(n as int, done, 1);
                lemma_pow_positive(n as int, done);
                lemma_div_denominator(i as int, pow(n as int, done), n as int);
            }
            v /= n;
            k -= 1;
        }
        proof! { lemma_mod_bound(v as int, n as int); }
        v % n
    }
}

// By hand: the prover does not see that a derived clone keeps the type invariant.
#[cfg_attr(verus_only, verus_verify)]
impl Clone for Labels {
    #[cfg_attr(verus_only, verus_spec(r => ensures
        r.letters() == self.letters(), r.total() == self.total(), r.width() == self.width(),
    ))]
    fn clone(&self) -> Labels {
        proof! { use_type_invariant(self); }
        let alpha = self.alpha.clone();
        proof! { assert(alpha@ =~= self.alpha@); }
        Labels { alpha, count: self.count, len: self.len }
    }
}
