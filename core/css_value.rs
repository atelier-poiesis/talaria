//! The values of hints.css: byte slicing, numbers, lengths, colours and the smaller property values.
// These lints ask for iterator, range and Option forms that are not all supported by the prover.
#![allow(clippy::len_zero, clippy::manual_range_contains, clippy::needless_range_loop, clippy::manual_unwrap_or)]
#![allow(clippy::question_mark, clippy::manual_filter, clippy::assign_op_pattern, clippy::vec_init_then_push)]
use crate::style::{Argb, LineHeight, Shift};
#[cfg(verus_only)]
use vstd::prelude::*;

// ---------------------------------------------------------------- bytes

#[cfg_attr(verus_only, verus_spec(r => ensures r == (c == 32 || (9 <= c && c <= 13))))]
pub(crate) fn is_ws(c: u8) -> bool {
    c == 32 || (9 <= c && c <= 13)
}

#[cfg_attr(verus_only, verus_spec(r => ensures true))]
pub(crate) fn lower(c: u8) -> u8 {
    if b'A' <= c && c <= b'Z' {
        c + 32
    } else {
        c
    }
}

/// Equality ignoring ASCII case; `lit` is given in lower case.
#[cfg_attr(verus_only, verus_spec(r => ensures r ==> s@.len() == lit@.len()))]
pub(crate) fn eq_ci(s: &[u8], lit: &[u8]) -> bool {
    if s.len() != lit.len() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_only, verus_spec(invariant i <= s.len(), s.len() == lit.len(), decreases s.len() - i))]
    while i < s.len() {
        if lower(s[i]) != lit[i] {
            return false;
        }
        i += 1;
    }
    true
}

#[cfg_attr(verus_only, verus_spec(r => ensures r ==> s@.len() >= lit@.len()))]
pub(crate) fn starts_ci(s: &[u8], lit: &[u8]) -> bool {
    s.len() >= lit.len() && eq_ci(&s[0..lit.len()], lit)
}

#[cfg_attr(verus_only, verus_spec(r => ensures r ==> s@.len() >= lit@.len()))]
pub(crate) fn ends_ci(s: &[u8], lit: &[u8]) -> bool {
    s.len() >= lit.len() && eq_ci(&s[s.len() - lit.len()..s.len()], lit)
}

#[cfg_attr(verus_only, verus_spec(r => ensures r@.len() <= s@.len()))]
pub(crate) fn trim(s: &[u8]) -> &[u8] {
    let mut a = 0;
    let mut b = s.len();
    #[cfg_attr(verus_only, verus_spec(invariant a <= b, b == s.len(), decreases b - a))]
    while a < b && is_ws(s[a]) {
        a += 1;
    }
    #[cfg_attr(verus_only, verus_spec(invariant a <= b, b <= s.len(), decreases b - a))]
    while a < b && is_ws(s[b - 1]) {
        b -= 1;
    }
    &s[a..b]
}

/// Index of the first `c`.
#[cfg_attr(verus_only, verus_spec(r => ensures r matches Some(i) ==> i < s@.len()))]
pub(crate) fn find(s: &[u8], c: u8) -> Option<usize> {
    let mut i = 0;
    #[cfg_attr(verus_only, verus_spec(invariant i <= s.len(), decreases s.len() - i))]
    while i < s.len() {
        if s[i] == c {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// Tracks quotes and parentheses; true when `c` is an ordinary byte outside quotes (depth is the caller's business).
#[cfg_attr(verus_only, verus_spec(r => ensures true))]
pub(crate) fn lex(c: u8, quote: &mut u8, depth: &mut i32) -> bool {
    if *quote != 0 {
        if c == *quote {
            *quote = 0;
        }
        false
    } else if c == b'"' || c == b'\'' {
        *quote = c;
        false
    } else if c == b'(' {
        if *depth < 1_000_000 {
            *depth += 1;
        }
        false
    } else if c == b')' {
        if *depth > -1_000_000 {
            *depth -= 1;
        }
        false
    } else {
        true
    }
}

/// Splits at `sep` outside quotes and parentheses; every piece is trimmed, empty pieces are kept.
#[cfg_attr(verus_only, verus_spec(r => ensures r@.len() >= 1))]
pub(crate) fn split_top(s: &[u8], sep: u8) -> Vec<&[u8]> {
    let mut res: Vec<&[u8]> = Vec::new();
    let mut quote = 0u8;
    let mut depth = 0i32;
    let mut start = 0;
    let mut i = 0;
    #[cfg_attr(verus_only, verus_spec(invariant start <= s.len(), start <= i, i <= s.len(), decreases s.len() - i))]
    while i < s.len() {
        if lex(s[i], &mut quote, &mut depth) && s[i] == sep && depth <= 0 {
            res.push(trim(&s[start..i]));
            start = i + 1;
        }
        i += 1;
    }
    res.push(trim(&s[start..s.len()]));
    res
}

/// Whitespace separated tokens; whitespace inside (), "" and '' does not split.
#[cfg_attr(verus_only, verus_spec(r => ensures true))]
pub(crate) fn tokens(s: &[u8]) -> Vec<&[u8]> {
    let mut res: Vec<&[u8]> = Vec::new();
    let mut quote = 0u8;
    let mut depth = 0i32;
    let mut start = 0;
    let mut i = 0;
    #[cfg_attr(verus_only, verus_spec(invariant start <= s.len(), i <= s.len(), start <= i, decreases s.len() - i))]
    while i < s.len() {
        if lex(s[i], &mut quote, &mut depth) && is_ws(s[i]) && depth <= 0 {
            if start < i {
                res.push(&s[start..i]);
            }
            start = i + 1;
        }
        i += 1;
    }
    if start < s.len() {
        res.push(&s[start..s.len()]);
    }
    res
}

// ---------------------------------------------------------------- numbers and colours

pub use crate::style::MILLI_MAX as LIMIT;

#[cfg(verus_only)]
verus! {

pub open spec fn milli_ok(v: int) -> bool { -LIMIT <= v <= LIMIT }

pub open spec fn extent_ok(v: int) -> bool { 0 <= v <= LIMIT }

pub open spec fn weight_ok(v: int) -> bool { 1 <= v <= 1000 }

pub open spec fn line_height_ok(h: LineHeight) -> bool {
    match h {
        LineHeight::Normal => true,
        LineHeight::Mul(v) => 0 < v <= LIMIT,
        LineHeight::Px(v) => 0 < v <= LIMIT,
    }
}

}

/// Decimal number in thousandths, rounded half away from zero at the fourth decimal, clamped to +-LIMIT.
/// No exponents.
#[cfg_attr(verus_only, verus_spec(r => ensures r matches Some(v) ==> milli_ok(v as int)))]
pub(crate) fn number(s: &[u8]) -> Option<i32> {
    let s = trim(s);
    let mut i = 0;
    let mut neg = false;
    if i < s.len() && (s[i] == b'+' || s[i] == b'-') {
        neg = s[i] == b'-';
        i += 1;
    }
    let mut whole: i64 = 0;
    let mut frac: i64 = 0;
    let mut decimals = 0u8;
    let mut up: i64 = 0;
    let mut dot = false;
    let mut any = false;
    #[cfg_attr(verus_only, verus_spec(invariant
        i <= s.len(),
        0 <= whole <= 10_001,
        decimals <= 4,
        decimals == 0 ==> frac == 0,
        decimals == 1 ==> 0 <= frac <= 9,
        decimals == 2 ==> 0 <= frac <= 99,
        decimals >= 3 ==> 0 <= frac <= 999,
        0 <= up <= 1,
        decreases s.len() - i,
    ))]
    while i < s.len() {
        let c = s[i];
        if c == b'.' && !dot {
            dot = true;
        } else if b'0' <= c && c <= b'9' {
            let d = (c - b'0') as i64;
            any = true;
            if !dot {
                whole = whole * 10 + d;
                if whole > 10_000 {
                    whole = 10_001;
                }
            } else if decimals < 3 {
                frac = frac * 10 + d;
                decimals += 1;
            } else if decimals == 3 {
                decimals = 4;
                if d >= 5 {
                    up = 1;
                }
            }
        } else {
            return None;
        }
        i += 1;
    }
    if !any {
        return None;
    }
    if decimals == 1 {
        frac *= 100;
    } else if decimals == 2 {
        frac *= 10;
    }
    let mut v = whole * 1000 + frac + up;
    if v > LIMIT as i64 {
        v = LIMIT as i64;
    }
    Some(if neg { -(v as i32) } else { v as i32 })
}

/// px, pt (1pt = 4/3 px) or a bare 0. Result in milli-px.
#[cfg_attr(verus_only, verus_spec(r => ensures r matches Some(v) ==> milli_ok(v as int)))]
pub(crate) fn length(t: &[u8]) -> Option<i32> {
    let t = trim(t);
    if eq_ci(t, b"0") {
        return Some(0);
    }
    if ends_ci(t, b"px") {
        return number(&t[0..t.len() - 2]);
    }
    if ends_ci(t, b"pt") {
        let v = match number(&t[0..t.len() - 2]) {
            Some(v) => v as i64,
            None => return None,
        };
        // v * 4 / 3 is never exactly halfway, so adding one before dividing rounds to nearest.
        let mut p = if v >= 0 { (v * 4 + 1) / 3 } else { -((-v * 4 + 1) / 3) };
        if p > LIMIT as i64 {
            p = LIMIT as i64;
        }
        if p < -(LIMIT as i64) {
            p = -(LIMIT as i64);
        }
        return Some(p as i32);
    }
    None
}

/// A length that is not negative.
#[cfg_attr(verus_only, verus_spec(r => ensures r matches Some(v) ==> 0 <= v <= LIMIT))]
pub(crate) fn extent(t: &[u8]) -> Option<i32> {
    match length(t) {
        Some(v) => {
            if v >= 0 {
                Some(v)
            } else {
                None
            }
        }
        None => None,
    }
}

/// n / d rounded half to even, as .NET's Math.Round does.
#[cfg_attr(verus_only, verus_spec(r =>
    requires 0 <= n <= 1_000_000_000_000i64, 0 < d <= 1_000_000,
    ensures 0 <= r <= 1_000_000_000_001i64,
))]
pub(crate) fn round_even(n: i64, d: i64) -> i64 {
    proof! {
        assert(0 <= n / d <= n) by (nonlinear_arith) requires 0 <= n, 0 < d;
    }
    let q = n / d;
    let m = n % d;
    if m > d - m || (m == d - m && q % 2 == 1) {
        q + 1
    } else {
        q
    }
}

#[cfg_attr(verus_only, verus_spec(v => ensures true))]
pub(crate) fn argb(a: u32, r: u32, g: u32, b: u32) -> Argb {
    (a << 24) | (r << 16) | (g << 8) | b
}

#[cfg_attr(verus_only, verus_spec(r => ensures r matches Some(v) ==> v <= 15))]
pub(crate) fn hex(c: u8) -> Option<u32> {
    if b'0' <= c && c <= b'9' {
        Some((c - b'0') as u32)
    } else if b'a' <= c && c <= b'f' {
        Some((c - b'a') as u32 + 10)
    } else if b'A' <= c && c <= b'F' {
        Some((c - b'A') as u32 + 10)
    } else {
        None
    }
}

/// The digits after '#'.
#[cfg_attr(verus_only, verus_spec(r => ensures true))]
pub(crate) fn hex_color(h: &[u8]) -> Option<Argb> {
    let n = h.len();
    if n != 3 && n != 4 && n != 6 && n != 8 {
        return None;
    }
    let mut d = [0u32; 8];
    let mut i = 0;
    #[cfg_attr(verus_only, verus_spec(invariant
        i <= n, n == h.len(), n <= 8,
        forall|k: int| 0 <= k < 8 ==> #[trigger] d[k] <= 15,
        decreases n - i,
    ))]
    while i < n {
        d[i] = hex(h[i])?;
        i += 1;
    }
    if n <= 4 {
        let a = if n == 4 { d[3] * 17 } else { 255 };
        Some(argb(a, d[0] * 17, d[1] * 17, d[2] * 17))
    } else {
        let a = if n == 8 { d[6] * 16 + d[7] } else { 255 };
        Some(argb(a, d[0] * 16 + d[1], d[2] * 16 + d[3], d[4] * 16 + d[5]))
    }
}

#[cfg_attr(verus_only, verus_spec(r => ensures true))]
pub(crate) fn named(s: &[u8]) -> Option<Argb> {
    if eq_ci(s, b"black") {
        Some(0xFF000000)
    } else if eq_ci(s, b"silver") {
        Some(0xFFC0C0C0)
    } else if eq_ci(s, b"gray") || eq_ci(s, b"grey") {
        Some(0xFF808080)
    } else if eq_ci(s, b"white") {
        Some(0xFFFFFFFF)
    } else if eq_ci(s, b"maroon") {
        Some(0xFF800000)
    } else if eq_ci(s, b"red") {
        Some(0xFFFF0000)
    } else if eq_ci(s, b"purple") {
        Some(0xFF800080)
    } else if eq_ci(s, b"fuchsia") {
        Some(0xFFFF00FF)
    } else if eq_ci(s, b"green") {
        Some(0xFF008000)
    } else if eq_ci(s, b"lime") {
        Some(0xFF00FF00)
    } else if eq_ci(s, b"olive") {
        Some(0xFF808000)
    } else if eq_ci(s, b"yellow") {
        Some(0xFFFFFF00)
    } else if eq_ci(s, b"navy") {
        Some(0xFF000080)
    } else if eq_ci(s, b"blue") {
        Some(0xFF0000FF)
    } else if eq_ci(s, b"teal") {
        Some(0xFF008080)
    } else if eq_ci(s, b"aqua") {
        Some(0xFF00FFFF)
    } else if eq_ci(s, b"orange") {
        Some(0xFFFFA500)
    } else if eq_ci(s, b"gold") {
        Some(0xFFFFD700)
    } else if eq_ci(s, b"crimson") {
        Some(0xFFDC143C)
    } else if eq_ci(s, b"dodgerblue") {
        Some(0xFF1E90FF)
    } else if eq_ci(s, b"transparent") {
        Some(0)
    } else {
        None
    }
}

/// A colour channel from a number or percentage; `one` is the milli value that, like 100%, means 255.
#[cfg_attr(verus_only, verus_spec(r =>
    requires one == 1000 || one == 255_000,
    ensures r matches Some(v) ==> v <= 255,
))]
pub(crate) fn channel(p: &[u8], one: i64) -> Option<u32> {
    let pct = ends_ci(p, b"%");
    let num = if pct && p.len() > 0 { &p[0..p.len() - 1] } else { p };
    let mut v = match number(num) {
        Some(v) => v as i64,
        None => return None,
    };
    let full = if pct { 100_000 } else { one };
    if v < 0 {
        v = 0;
    }
    if v > full {
        v = full;
    }
    let r = round_even(v * 255, full);
    Some(if r > 255 { 255 } else { r as u32 })
}

/// Pieces of an rgb() argument list separated by spaces or tabs.
#[cfg_attr(verus_only, verus_spec(r => ensures true))]
pub(crate) fn blank_parts(s: &[u8]) -> Vec<&[u8]> {
    let mut res: Vec<&[u8]> = Vec::new();
    let mut start = 0;
    let mut i = 0;
    #[cfg_attr(verus_only, verus_spec(invariant start <= s.len(), start <= i, i <= s.len(), decreases s.len() - i))]
    while i < s.len() {
        if s[i] == b' ' || s[i] == b'\t' {
            if start < i {
                res.push(&s[start..i]);
            }
            start = i + 1;
        }
        i += 1;
    }
    if start < s.len() {
        res.push(&s[start..s.len()]);
    }
    res
}

/// Splits at every `sep` (no quoting); pieces are trimmed.
#[cfg_attr(verus_only, verus_spec(r => ensures r@.len() >= 1))]
pub(crate) fn split_plain(s: &[u8], sep: u8) -> Vec<&[u8]> {
    let mut res: Vec<&[u8]> = Vec::new();
    let mut start = 0;
    let mut i = 0;
    #[cfg_attr(verus_only, verus_spec(invariant start <= s.len(), start <= i, i <= s.len(), decreases s.len() - i))]
    while i < s.len() {
        if s[i] == sep {
            res.push(trim(&s[start..i]));
            start = i + 1;
        }
        i += 1;
    }
    res.push(trim(&s[start..s.len()]));
    res
}

/// The text between the parentheses of rgb() / rgba().
#[cfg_attr(verus_only, verus_spec(r => ensures true))]
pub(crate) fn rgb_color(inner: &[u8]) -> Option<Argb> {
    let mut body = inner;
    let mut alpha: Option<&[u8]> = None;
    if let Some(k) = find(inner, b'/') {
        let n = inner.len();
        alpha = Some(trim(&inner[k + 1..n]));
        body = &inner[0..k];
    }
    let parts = if find(body, b',').is_some() { split_plain(body, b',') } else { blank_parts(body) };
    let mut n = parts.len();
    if alpha.is_none() && n == 4 {
        alpha = Some(parts[3]);
        n = 3;
    }
    if n != 3 {
        return None;
    }
    let r = channel(parts[0], 255_000)?;
    let g = channel(parts[1], 255_000)?;
    let b = channel(parts[2], 255_000)?;
    let a = match alpha {
        Some(p) => channel(p, 1000)?,
        None => 255,
    };
    Some(argb(a, r, g, b))
}

#[cfg_attr(verus_only, verus_spec(r => ensures true))]
pub(crate) fn color(s: &[u8]) -> Option<Argb> {
    let s = trim(s);
    if s.len() == 0 {
        return None;
    }
    if s[0] == b'#' {
        return hex_color(&s[1..s.len()]);
    }
    if let Some(c) = named(s) {
        return Some(c);
    }
    let open: usize = if starts_ci(s, b"rgba(") {
        5
    } else if starts_ci(s, b"rgb(") {
        4
    } else {
        return None;
    };
    if s.len() > open && s[s.len() - 1] == b')' {
        rgb_color(&s[open..s.len() - 1])
    } else {
        None
    }
}

// ---------------------------------------------------------------- declaration values

#[cfg_attr(verus_only, verus_spec(r => ensures true))]
pub(crate) fn copy(s: &[u8]) -> Vec<u8> {
    let mut v = Vec::new();
    v.extend_from_slice(s);
    v
}

/// a + b + c, the shape of every message.
#[cfg_attr(verus_only, verus_spec(r => ensures true))]
pub(crate) fn text3(a: &[u8], b: &[u8], c: &[u8]) -> Vec<u8> {
    let mut v = copy(a);
    v.extend_from_slice(b);
    v.extend_from_slice(c);
    v
}

#[cfg_attr(verus_only, verus_spec(r => ensures true))]
pub(crate) fn lowered(s: &[u8]) -> Vec<u8> {
    let mut v = Vec::new();
    for i in 0..s.len() {
        v.push(lower(s[i]));
    }
    v
}

#[cfg_attr(verus_only, verus_spec(r => ensures r matches Some(v) ==> 0 <= v <= 1000))]
pub(crate) fn opacity(t: &[u8]) -> Option<i32> {
    let pct = ends_ci(t, b"%");
    let num = if pct && t.len() > 0 { &t[0..t.len() - 1] } else { t };
    let mut v = number(num)?;
    if v < 0 {
        v = 0;
    }
    if pct {
        if v > 100_000 {
            v = 100_000;
        }
        v = (v + 50) / 100;
    }
    Some(if v > 1000 { 1000 } else { v })
}

/// A number from 1 to 1000, rounded to the nearest integer.
#[cfg_attr(verus_only, verus_spec(r => ensures r matches Some(v) ==> weight_ok(v as int)))]
pub(crate) fn weight_number(t: &[u8]) -> Option<i32> {
    let v = number(t)?;
    if v < 1000 || v > 1_000_000 {
        return None;
    }
    let w = round_even(v as i64, 1000);
    Some(if w > 1000 {
        1000
    } else if w < 1 {
        1
    } else {
        w as i32
    })
}

#[cfg_attr(verus_only, verus_spec(r => ensures r matches Some(v) ==> weight_ok(v as int)))]
pub(crate) fn weight(t: &[u8]) -> Option<i32> {
    let t = trim(t);
    if eq_ci(t, b"normal") {
        Some(400)
    } else if eq_ci(t, b"bold") || eq_ci(t, b"bolder") {
        Some(700)
    } else if eq_ci(t, b"lighter") {
        Some(300)
    } else {
        weight_number(t)
    }
}

#[cfg_attr(verus_only, verus_spec(r => ensures r matches Ok(h) ==> line_height_ok(h)))]
pub(crate) fn line_height(t: &[u8]) -> Result<LineHeight, Vec<u8>> {
    let t = trim(t);
    if eq_ci(t, b"normal") {
        return Ok(LineHeight::Normal);
    }
    if ends_ci(t, b"%") && t.len() > 0 {
        if let Some(v) = number(&t[0..t.len() - 1]) {
            if v > 0 && v <= LIMIT {
                let m = (v + 50) / 100;
                return Ok(LineHeight::Mul(if m > 0 { m } else { 1 }));
            }
        }
    }
    if let Some(v) = length(t) {
        if v > 0 {
            return Ok(LineHeight::Px(v));
        }
    }
    if let Some(v) = number(t) {
        if v > 0 {
            return Ok(LineHeight::Mul(v));
        }
    }
    let l = lowered(t);
    Err(text3(b"bad line-height '", l.as_slice(), b"'"))
}

/// linear-gradient(...) -> (first colour, second colour, angle).
#[cfg_attr(verus_only, verus_spec(r => ensures r matches Ok(g) ==> milli_ok(g.2 as int)))]
pub(crate) fn gradient(v: &[u8]) -> Result<(Argb, Argb, i32), Vec<u8>> {
    let n = v.len();
    let mut close = n;
    #[cfg_attr(verus_only, verus_spec(invariant close <= n, n == v.len(), decreases close))]
    while close > 0 && v[close - 1] != b')' {
        close -= 1;
    }
    let open = match find(v, b'(') {
        Some(o) => o,
        None => return Err(copy(b"bad linear-gradient()")),
    };
    // `close` is one past the last ')'.
    if close == 0 || close - 1 < open + 1 {
        return Err(copy(b"bad linear-gradient()"));
    }
    let args = split_top(&v[open + 1..close - 1], b',');
    let a0 = args[0];
    let mut angle: i32 = 180_000;
    let mut first: usize = 0;
    if ends_ci(a0, b"deg") {
        match number(&a0[0..a0.len() - 3]) {
            Some(x) => angle = x,
            None => {
                let l = lowered(a0);
                return Err(text3(b"bad gradient angle '", l.as_slice(), b"'"));
            }
        }
        first = 1;
    } else if starts_ci(a0, b"to ") {
        if eq_ci(a0, b"to bottom") {
            angle = 180_000;
        } else if eq_ci(a0, b"to top") {
            angle = 0;
        } else if eq_ci(a0, b"to right") {
            angle = 90_000;
        } else if eq_ci(a0, b"to left") {
            angle = 270_000;
        } else {
            let l = lowered(a0);
            return Err(text3(b"unsupported gradient direction '", l.as_slice(), b"' (use an angle, to bottom or to right)"));
        }
        first = 1;
    }
    if args.len() < first + 2 {
        return Err(copy(b"linear-gradient() needs two colours"));
    }
    let t1 = tokens(args[first]);
    let t2 = tokens(args[args.len() - 1]);
    if t1.len() > 0 && t2.len() > 0 {
        if let (Some(c1), Some(c2)) = (color(t1[0]), color(t2[0])) {
            return Ok((c1, c2, angle));
        }
    }
    Err(copy(b"bad colour in linear-gradient()"))
}

/// Comma separated family names, unquoted; empty names are dropped.
#[cfg_attr(verus_only, verus_spec(r => ensures true))]
pub(crate) fn families(list: &[u8]) -> Vec<Vec<u8>> {
    let parts = split_top(list, b',');
    let mut res: Vec<Vec<u8>> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_only, verus_spec(invariant i <= parts.len(), decreases parts.len() - i))]
    while i < parts.len() {
        let mut f = trim(parts[i]);
        let n = f.len();
        if n >= 2 && (f[0] == b'"' || f[0] == b'\'') && f[n - 1] == f[0] {
            f = trim(&f[1..n - 1]);
        }
        if f.len() > 0 {
            res.push(copy(f));
        }
        i += 1;
    }
    res
}

#[cfg_attr(verus_only, verus_spec(r => ensures r matches Some(c) ==> milli_ok(c.value as int)))]
pub(crate) fn component(t: &[u8]) -> Option<Shift> {
    let t = trim(t);
    if ends_ci(t, b"%") && t.len() > 0 {
        Some(Shift { value: number(&t[0..t.len() - 1])?, pct: true })
    } else {
        Some(Shift { value: length(t)?, pct: false })
    }
}
