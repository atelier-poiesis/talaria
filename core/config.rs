//! talaria.ini.
use crate::labels::normalize;
#[cfg(verus_only)]
use vstd::prelude::*;

pub const MOD_ALT: u32 = 1;
pub const MOD_CONTROL: u32 = 2;
pub const MOD_SHIFT: u32 = 4;
pub const MOD_WIN: u32 = 8;

/// The INI's `theme`.
#[cfg_attr(verus_only, verus_verify)]
#[cfg_attr(verus_only, derive(Structural))]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ThemeSetting {
    /// Follow the Windows taskbar.
    Auto,
    Dark,
    Light,
}

/// The look of the tray icon, the start logo and the tray menu.
#[cfg_attr(verus_only, verus_verify)]
#[cfg_attr(verus_only, derive(Structural))]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Theme {
    Dark,
    Light,
}

#[cfg_attr(verus_only, verus_verify)]
pub struct Config {
    /// Display text, e.g. Alt+`
    pub hotkey: Vec<u8>,
    pub mods: u32,
    pub vk: u32,
    /// The INI's hotkey text when it was invalid (hotkey/mods/vk then hold the default).
    pub bad_hotkey: Option<Vec<u8>>,
    /// The same four for the grid's hotkey.
    pub grid_hotkey: Vec<u8>,
    pub grid_mods: u32,
    pub grid_vk: u32,
    pub bad_grid_hotkey: Option<Vec<u8>>,
    pub alphabet: Vec<u8>,
    pub max_hints: usize,
    pub persistent: bool,
    /// Put the mouse cursor back where it was after a click.
    pub restore_cursor: bool,
    pub theme: ThemeSetting,
    /// The INI's comma-separated list of programs that Talaria leaves alone; `may_act` reads it.
    pub exclude: Vec<u8>,
    /// The log may contain names of programs, window classes and controls.
    pub debug: bool,
}

#[cfg(verus_only)]
verus! {

pub open spec fn is_ws(b: u8) -> bool { b == 32 || 9 <= b <= 13 }

pub open spec fn lower_byte(b: u8) -> u8 { if 65 <= b <= 90 { (b + 32) as u8 } else { b } }

pub open spec fn lower(s: Seq<u8>) -> Seq<u8> { Seq::new(s.len(), |i: int| lower_byte(s[i])) }

pub open spec fn trim_lo(s: Seq<u8>, a: int) -> int
    decreases s.len() - a
{
    if 0 <= a < s.len() && is_ws(s[a]) { trim_lo(s, a + 1) } else { a }
}

pub open spec fn trim_hi(s: Seq<u8>, a: int, b: int) -> int
    decreases b - a
{
    if a < b && is_ws(s[b - 1]) { trim_hi(s, a, b - 1) } else { b }
}

pub open spec fn trimmed(s: Seq<u8>) -> Seq<u8> {
    s.subrange(trim_lo(s, 0), trim_hi(s, trim_lo(s, 0), s.len() as int))
}

/// Index of the first `c` at or after `i`, or the length.
pub open spec fn find_from(s: Seq<u8>, c: u8, i: int) -> int
    decreases s.len() - i
{
    if 0 <= i < s.len() && s[i] != c { find_from(s, c, i + 1) } else { i }
}

/// The trimmed (key, value) of a line, if it is a `key=value` line.
pub open spec fn line_kv(line: Seq<u8>) -> Option<(Seq<u8>, Seq<u8>)> {
    let t = trimmed(line);
    let eq = find_from(t, 61u8, 0);
    if t.len() == 0 || t[0] == 59 || t[0] == 35 || t[0] == 91 || eq == 0 || eq >= t.len() {
        None
    } else {
        Some((trimmed(t.subrange(0, eq)), trimmed(t.subrange(eq + 1, t.len() as int))))
    }
}

/// Length of a UTF-8 BOM at the start of `s`.
pub open spec fn bom_len(s: Seq<u8>) -> int {
    if s.len() >= 3 && s[0] == 0xEF && s[1] == 0xBB && s[2] == 0xBF { 3 } else { 0 }
}

/// The BOM length to skip for the line that starts at `i`.
pub open spec fn skip_at(ini: Seq<u8>, i: int) -> int {
    if i == 0 { bom_len(ini.subrange(0, find_from(ini, 10u8, 0))) } else { 0 }
}

pub open spec fn line_at(ini: Seq<u8>, i: int) -> Seq<u8> {
    ini.subrange(i, find_from(ini, 10u8, i))
}

pub open spec fn line_sets(ini: Seq<u8>, i: int, key: Seq<u8>) -> bool {
    let line = line_at(ini, i);
    match line_kv(line.subrange(skip_at(ini, i), line.len() as int)) {
        Some(kv) => lower(kv.0) == key,
        None => false,
    }
}

/// Some line starting at or after `i` (a line start) sets `key`.
pub open spec fn has_key(ini: Seq<u8>, key: Seq<u8>, i: int) -> bool
    decreases ini.len() - i
    via has_key_decreases
{
    let e = find_from(ini, 10u8, i);
    line_sets(ini, i, key) || (0 <= i && e < ini.len() && has_key(ini, key, e + 1))
}

#[via_fn]
proof fn has_key_decreases(ini: Seq<u8>, key: Seq<u8>, i: int) {
    lemma_find(ini, 10u8, i);
}

pub open spec fn line_out(ini: Seq<u8>, i: int, key: Seq<u8>, value: Seq<u8>) -> Seq<u8> {
    let line = line_at(ini, i);
    if line_sets(ini, i, key) {
        let cr = if line.len() > 0 && line.last() == 13 { seq![13u8] } else { Seq::<u8>::empty() };
        line.subrange(0, skip_at(ini, i)) + key + seq![61u8] + value + cr
    } else {
        line
    }
}

/// The lines from `i` on, with every line that sets `key` replaced.
pub open spec fn rewritten(ini: Seq<u8>, key: Seq<u8>, value: Seq<u8>, i: int) -> Seq<u8>
    decreases ini.len() - i
    via rewritten_decreases
{
    let e = find_from(ini, 10u8, i);
    if 0 <= i && e < ini.len() {
        line_out(ini, i, key, value) + seq![10u8] + rewritten(ini, key, value, e + 1)
    } else {
        line_out(ini, i, key, value)
    }
}

#[via_fn]
proof fn rewritten_decreases(ini: Seq<u8>, key: Seq<u8>, value: Seq<u8>, i: int) {
    lemma_find(ini, 10u8, i);
}

/// CRLF unless the file has line feeds and none of them follows a CR.
pub open spec fn lf_only(s: Seq<u8>) -> bool {
    (exists|i: int| 0 <= i < s.len() && s[i] == 10)
        && !(exists|i: int| 0 < i < s.len() && #[trigger] s[i] == 10 && s[i - 1] == 13)
}

/// What `with_key` appends to a file that does not set `key`.
pub open spec fn appended(ini: Seq<u8>, key: Seq<u8>, value: Seq<u8>) -> Seq<u8> {
    let nl = if lf_only(ini) { seq![10u8] } else { seq![13u8, 10u8] };
    let sep = if ini.len() > bom_len(ini) && ini.last() != 10 { nl } else { Seq::<u8>::empty() };
    ini + sep + key + seq![61u8] + value + nl
}

proof fn lemma_find(s: Seq<u8>, c: u8, i: int)
    ensures
        i <= find_from(s, c, i),
        0 <= i <= s.len() ==> find_from(s, c, i) <= s.len(),
        0 <= i && find_from(s, c, i) < s.len() ==> s[find_from(s, c, i)] == c,
    decreases s.len() - i
{
    if 0 <= i < s.len() && s[i] != c {
        lemma_find(s, c, i + 1);
    }
}

/// Some item of the comma-separated `list`, from the item that starts at `i` on, is `name` (ASCII case and outer spaces ignored).
pub open spec fn listed(list: Seq<u8>, name: Seq<u8>, i: int) -> bool
    decreases list.len() - i
    via listed_decreases
{
    let e = find_from(list, 44u8, i);
    lower(trimmed(list.subrange(i, e))) == lower(name) || (0 <= i && e < list.len() && listed(list, name, e + 1))
}

#[via_fn]
proof fn listed_decreases(list: Seq<u8>, name: Seq<u8>, i: int) {
    lemma_find(list, 44u8, i);
}

/// Does `list` rule out the program `name` (a file name without `.exe`)? An empty name means that the program hides it.
pub open spec fn ruled_out(list: Seq<u8>, name: Seq<u8>) -> bool {
    list.len() > 0 && (name.len() == 0 || listed(list, name, 0) || listed(list, name + seq![46u8, 101u8, 120u8, 101u8], 0))
}

/// Without a matching line, rewriting changes nothing.
proof fn lemma_unchanged(ini: Seq<u8>, key: Seq<u8>, value: Seq<u8>, i: int)
    requires 0 <= i <= ini.len(), !has_key(ini, key, i),
    ensures rewritten(ini, key, value, i) == ini.subrange(i, ini.len() as int),
    decreases ini.len() - i
{
    let e = find_from(ini, 10u8, i);
    lemma_find(ini, 10u8, i);
    if e < ini.len() {
        lemma_unchanged(ini, key, value, e + 1);
        assert(rewritten(ini, key, value, i) =~= ini.subrange(i, ini.len() as int));
    }
}

}

#[cfg_attr(verus_only, verus_spec(r => ensures r == is_ws(b)))]
fn ws(b: u8) -> bool {
    b == b' ' || matches!(b, 9..=13)
}

#[cfg_attr(verus_only, verus_spec(r => ensures r@ == trimmed(s@)))]
fn trim(s: &[u8]) -> &[u8] {
    let mut a: usize = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant a <= s.len(), trim_lo(s@, a as int) == trim_lo(s@, 0),
        decreases s.len() - a,
    ))]
    while a < s.len() && ws(s[a]) {
        a += 1;
    }
    let mut b: usize = s.len();
    #[cfg_attr(verus_only, verus_spec(
        invariant a <= b <= s.len(), trim_hi(s@, a as int, b as int) == trim_hi(s@, a as int, s.len() as int),
        decreases b,
    ))]
    while a < b && ws(s[b - 1]) {
        b -= 1;
    }
    &s[a..b]
}

#[cfg_attr(verus_only, verus_spec(r =>
    requires i <= s.len(),
    ensures r == find_from(s@, c, i as int), i <= r <= s.len(),
))]
fn find(s: &[u8], c: u8, i: usize) -> usize {
    let mut j = i;
    #[cfg_attr(verus_only, verus_spec(
        invariant i <= j <= s.len(), find_from(s@, c, j as int) == find_from(s@, c, i as int),
        decreases s.len() - j,
    ))]
    while j < s.len() && s[j] != c {
        j += 1;
    }
    j
}

/// ASCII case-insensitive: the lower-cased `a` equals `b`.
#[cfg_attr(verus_only, verus_spec(r => ensures r == (lower(a@) == b@)))]
fn eq_lower(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant a.len() == b.len(), i <= a.len(),
            forall|j: int| 0 <= j < i ==> lower_byte(#[trigger] a@[j]) == b@[j],
        decreases a.len() - i,
    ))]
    while i < a.len() {
        let c = if a[i] >= b'A' && a[i] <= b'Z' { a[i] + 32 } else { a[i] };
        if c != b[i] {
            proof! { assert(lower(a@)[i as int] != b@[i as int]); }
            return false;
        }
        i += 1;
    }
    proof! { assert(lower(a@) =~= b@); }
    true
}

#[cfg_attr(verus_only, verus_spec(r => ensures r == bom_len(s@), r <= s.len()))]
fn bom(s: &[u8]) -> usize {
    if s.len() >= 3 && s[0] == 0xEF && s[1] == 0xBB && s[2] == 0xBF {
        3
    } else {
        0
    }
}

#[cfg_attr(verus_only, verus_spec(r => ensures
    match r {
        Some(kv) => line_kv(line@) == Some((kv.0@, kv.1@)),
        None => line_kv(line@) is None,
    },
))]
fn split_line(line: &[u8]) -> Option<(&[u8], &[u8])> {
    let t = trim(line);
    if t.is_empty() || t[0] == b';' || t[0] == b'#' || t[0] == b'[' {
        return None;
    }
    let eq = find(t, b'=', 0);
    if eq == 0 || eq >= t.len() {
        return None;
    }
    Some((trim(&t[0..eq]), trim(&t[eq + 1..t.len()])))
}

#[cfg_attr(verus_only, verus_spec(r => ensures r@ == s@))]
fn copy(s: &[u8]) -> Vec<u8> {
    let mut r: Vec<u8> = Vec::new();
    r.extend_from_slice(s);
    proof! { assert(r@ =~= s@); }
    r
}

/// Decimal number with an optional `+`; None if it is not one or is 5000 or more.
#[cfg_attr(verus_only, verus_spec(r => ensures r matches Some(n) ==> n < 5000))]
fn number(s: &[u8]) -> Option<usize> {
    let start: usize = if !s.is_empty() && s[0] == b'+' { 1 } else { 0 };
    if start >= s.len() {
        return None;
    }
    let mut n: usize = 0;
    let mut i = start;
    #[cfg_attr(verus_only, verus_spec(
        invariant i <= s.len(), n < 5000,
        decreases s.len() - i,
    ))]
    while i < s.len() {
        let c = s[i];
        if !c.is_ascii_digit() {
            return None;
        }
        n = n * 10 + (c - b'0') as usize;
        if n >= 5000 {
            return None;
        }
        i += 1;
    }
    Some(n)
}

#[cfg_attr(verus_only, verus_verify)]
fn boolean(v: &[u8]) -> Option<bool> {
    if eq_lower(v, b"1") || eq_lower(v, b"true") || eq_lower(v, b"yes") || eq_lower(v, b"on") {
        Some(true)
    } else if eq_lower(v, b"0") || eq_lower(v, b"false") || eq_lower(v, b"no") || eq_lower(v, b"off") {
        Some(false)
    } else {
        None
    }
}

#[cfg_attr(verus_only, verus_spec(r => ensures r <= 0xFF))]
fn char_vk(c: u8) -> u32 {
    match c {
        b'a'..=b'z' => 0x41 + (c - b'a') as u32,
        b'A'..=b'Z' => 0x41 + (c - b'A') as u32,
        b'0'..=b'9' => 0x30 + (c - b'0') as u32,
        b'`' => 0xC0,
        b'-' => 0xBD,
        b'=' | b'+' => 0xBB,
        b'[' => 0xDB,
        b']' => 0xDD,
        b';' => 0xBA,
        b'\'' => 0xDE,
        b',' => 0xBC,
        b'.' => 0xBE,
        b'/' => 0xBF,
        b'\\' => 0xDC,
        _ => 0,
    }
}

/// Virtual key of a trimmed key name; 0 = unknown.
#[cfg_attr(verus_only, verus_spec(r => ensures r <= 0xFF))]
fn key_vk(p: &[u8]) -> u32 {
    if p.len() == 1 {
        return char_vk(p[0]);
    }
    if p.len() > 1 && (p[0] == b'f' || p[0] == b'F') {
        if let Some(n) = number(trim(&p[1..p.len()])) {
            if matches!(n, 1..=24) {
                return 0x6F + n as u32;
            }
        }
    }
    if eq_lower(p, b"space") {
        0x20
    } else if eq_lower(p, b"tab") {
        0x09
    } else if eq_lower(p, b"enter") {
        0x0D
    } else if eq_lower(p, b"backtick") || eq_lower(p, b"grave") {
        0xC0
    } else if eq_lower(p, b"esc") || eq_lower(p, b"escape") {
        0x1B
    } else if eq_lower(p, b"insert") {
        0x2D
    } else if eq_lower(p, b"delete") {
        0x2E
    } else if eq_lower(p, b"home") {
        0x24
    } else if eq_lower(p, b"end") {
        0x23
    } else if eq_lower(p, b"pageup") {
        0x21
    } else if eq_lower(p, b"pagedown") {
        0x22
    } else {
        0
    }
}

/// Modifier flag of a trimmed name; 0 = unknown.
#[cfg_attr(verus_only, verus_spec(r => ensures r == 0 || r == 1 || r == 2 || r == 4 || r == 8))]
fn modifier(p: &[u8]) -> u32 {
    if eq_lower(p, b"alt") {
        MOD_ALT
    } else if eq_lower(p, b"ctrl") || eq_lower(p, b"control") {
        MOD_CONTROL
    } else if eq_lower(p, b"shift") {
        MOD_SHIFT
    } else if eq_lower(p, b"win") {
        MOD_WIN
    } else {
        0
    }
}

/// `+`-joined modifier names.
#[cfg_attr(verus_only, verus_spec(r => ensures r matches Some(m) ==> m < 16))]
fn modifiers(s: &[u8]) -> Option<u32> {
    let mut mods: u32 = 0;
    let mut i: usize = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant i <= s.len(), mods < 16,
        decreases s.len() - i,
    ))]
    loop {
        let e = find(s, b'+', i);
        let m = modifier(trim(&s[i..e]));
        if m == 0 {
            return None;
        }
        proof! {
            assert((mods | m) < 16) by (bit_vector)
                requires mods < 16, m == 1 || m == 2 || m == 4 || m == 8;
        }
        mods |= m;
        if e >= s.len() {
            return Some(mods);
        }
        i = e + 1;
    }
}

#[cfg_attr(verus_only, verus_verify)]
fn theme(v: &[u8]) -> Option<ThemeSetting> {
    if eq_lower(v, b"auto") {
        Some(ThemeSetting::Auto)
    } else if eq_lower(v, b"dark") {
        Some(ThemeSetting::Dark)
    } else if eq_lower(v, b"light") {
        Some(ThemeSetting::Light)
    } else {
        None
    }
}

/// The theme to show. `system_uses_light` is the registry's SystemUsesLightTheme: 1 = the taskbar is light; anything else,
/// or no value, counts as dark.
#[cfg_attr(verus_only, verus_spec(r => ensures
    (r == Theme::Light) == (setting == ThemeSetting::Light || (setting == ThemeSetting::Auto && system_uses_light == Some(1u32))),
))]
pub fn resolve_theme(setting: ThemeSetting, system_uses_light: Option<u32>) -> Theme {
    match setting {
        ThemeSetting::Dark => Theme::Dark,
        ThemeSetting::Light => Theme::Light,
        ThemeSetting::Auto => match system_uses_light {
            Some(1) => Theme::Light,
            _ => Theme::Dark,
        },
    }
}

/// The INI being read; the hotkeys are resolved at the end.
#[cfg_attr(verus_only, verus_verify)]
struct Raw<'a> {
    hotkey: Option<&'a [u8]>,
    grid_hotkey: Option<&'a [u8]>,
    alphabet: Option<&'a [u8]>,
    max_hints: usize,
    persistent: bool,
    restore_cursor: bool,
    theme: ThemeSetting,
    exclude: &'a [u8],
    debug: bool,
}

#[cfg_attr(verus_only, verus_spec(
    requires 1 <= old(c).max_hints <= 4999,
    ensures 1 <= final(c).max_hints <= 4999,
))]
fn apply<'a>(c: &mut Raw<'a>, k: &[u8], v: &'a [u8]) {
    if eq_lower(k, b"hotkey") {
        if !v.is_empty() {
            c.hotkey = Some(v);
        }
    } else if eq_lower(k, b"grid_hotkey") {
        if !v.is_empty() {
            c.grid_hotkey = Some(v);
        }
    } else if eq_lower(k, b"alphabet") {
        c.alphabet = Some(v);
    } else if eq_lower(k, b"max_hints") {
        if let Some(n) = number(v) {
            if n > 0 {
                c.max_hints = n;
            }
        }
    } else if eq_lower(k, b"persistent") {
        if let Some(b) = boolean(v) {
            c.persistent = b;
        }
    } else if eq_lower(k, b"restore_cursor") {
        if let Some(b) = boolean(v) {
            c.restore_cursor = b;
        }
    } else if eq_lower(k, b"theme") {
        if let Some(t) = theme(v) {
            c.theme = t;
        }
    } else if eq_lower(k, b"exclude") {
        c.exclude = v;
    } else if eq_lower(k, b"debug") {
        if let Some(b) = boolean(v) {
            c.debug = b;
        }
    }
}

/// A hotkey as text, modifiers, virtual key and the INI's text if that was invalid.
#[cfg_attr(verus_only, verus_verify)]
struct Hotkey {
    text: Vec<u8>,
    mods: u32,
    vk: u32,
    bad: Option<Vec<u8>>,
}

/// The INI's hotkey if it is there and valid, else the default.
#[cfg_attr(verus_only, verus_spec(r =>
    requires mods < 16, vk != 0,
    ensures r.mods < 16, r.vk != 0,
))]
fn hotkey(ini: Option<&[u8]>, default: &[u8], mods: u32, vk: u32) -> Hotkey {
    if let Some(h) = ini {
        return match parse_hotkey(h) {
            Some((mods, vk)) => Hotkey { text: copy(h), mods, vk, bad: None },
            None => Hotkey { text: copy(default), mods, vk, bad: Some(copy(h)) },
        };
    }
    Hotkey { text: copy(default), mods, vk, bad: None }
}

#[cfg_attr(verus_only, verus_spec(r => ensures
    1 <= r.max_hints <= 4999,
    r.vk != 0 && r.grid_vk != 0,
    r.mods < 16 && r.grid_mods < 16,
))]
pub fn parse(ini: &[u8]) -> Config {
    let empty: &[u8] = b"";
    let mut raw = Raw {
        hotkey: None,
        grid_hotkey: None,
        alphabet: None,
        max_hints: 600,
        persistent: false,
        restore_cursor: true,
        theme: ThemeSetting::Auto,
        exclude: empty,
        debug: false,
    };
    let mut i: usize = bom(ini);
    #[cfg_attr(verus_only, verus_spec(
        invariant i <= ini.len(), 1 <= raw.max_hints <= 4999,
        decreases ini.len() - i,
    ))]
    loop {
        let e = find(ini, b'\n', i);
        if let Some((k, v)) = split_line(&ini[i..e]) {
            apply(&mut raw, k, v);
        }
        if e >= ini.len() {
            break;
        }
        i = e + 1;
    }

    let hints = hotkey(raw.hotkey, b"Alt+`", MOD_ALT, 0xC0);
    let grid = hotkey(raw.grid_hotkey, b"Alt+Shift+`", MOD_ALT + MOD_SHIFT, 0xC0);
    let alphabet = match raw.alphabet {
        Some(a) => normalize(a),
        None => normalize(empty),
    };
    Config {
        hotkey: hints.text,
        mods: hints.mods,
        vk: hints.vk,
        bad_hotkey: hints.bad,
        grid_hotkey: grid.text,
        grid_mods: grid.mods,
        grid_vk: grid.vk,
        bad_grid_hotkey: grid.bad,
        alphabet,
        max_hints: raw.max_hints,
        persistent: raw.persistent,
        restore_cursor: raw.restore_cursor,
        theme: raw.theme,
        exclude: copy(raw.exclude),
        debug: raw.debug,
    }
}

#[cfg_attr(verus_only, verus_spec(r => ensures r@ == lower(s@)))]
fn lowered(s: &[u8]) -> Vec<u8> {
    let mut r: Vec<u8> = Vec::new();
    let mut i: usize = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant i <= s.len(), r@.len() == i, forall|j: int| 0 <= j < i ==> #[trigger] r@[j] == lower_byte(s@[j]),
        decreases s.len() - i,
    ))]
    while i < s.len() {
        r.push(if s[i] >= b'A' && s[i] <= b'Z' { s[i] + 32 } else { s[i] });
        i += 1;
    }
    proof! { assert(r@ =~= lower(s@)); }
    r
}

/// Is the program `name` in the comma-separated `list`? Never true for an empty name.
#[cfg_attr(verus_only, verus_spec(r => ensures r == (name@.len() > 0 && listed(list@, name@, 0))))]
pub fn excludes(list: &[u8], name: &[u8]) -> bool {
    if name.is_empty() {
        return false;
    }
    let name_lower = lowered(name);
    let mut i: usize = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant i <= list.len(), name_lower@ == lower(name@), listed(list@, name@, i as int) == listed(list@, name@, 0), name@.len() > 0,
        decreases list.len() - i,
    ))]
    loop {
        let e = find(list, b',', i);
        if eq_lower(trim(&list[i..e]), &name_lower) {
            return true;
        }
        if e >= list.len() {
            return false;
        }
        i = e + 1;
    }
}

/// `name` without `.exe`; the list may have it either way. A program that hides its name (an empty one) counts as listed, because a
/// protected game may do that. An empty list rules out nothing.
#[cfg_attr(verus_only, verus_spec(r => ensures r == ruled_out(list@, name@)))]
fn rules_out(list: &[u8], name: &[u8]) -> bool {
    if list.is_empty() {
        return false;
    }
    if name.is_empty() || excludes(list, name) {
        return true;
    }
    let mut exe = copy(name);
    exe.push(b'.');
    exe.push(b'e');
    exe.push(b'x');
    exe.push(b'e');
    proof! { assert(exe@ =~= name@ + seq![46u8, 101u8, 120u8, 101u8]); }
    excludes(list, &exe)
}

/// May Talaria install hooks, draw or send input when these programs own the windows concerned? Not if `list` rules out any of them.
#[cfg_attr(verus_only, verus_spec(r => ensures
    r == (forall|i: int| 0 <= i < programs@.len() ==> !ruled_out(list@, #[trigger] programs@[i]@)),
))]
pub fn may_act(list: &[u8], programs: &[Vec<u8>]) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant i <= programs@.len(), forall|j: int| 0 <= j < i ==> !ruled_out(list@, #[trigger] programs@[j]@),
        decreases programs@.len() - i,
    ))]
    while i < programs.len() {
        if rules_out(list, &programs[i]) {
            proof! { assert(ruled_out(list@, programs@[i as int]@)); }
            return false;
        }
        i += 1;
    }
    true
}

/// Default file content for the first run (CRLF).
#[cfg_attr(verus_only, verus_verify)]
pub fn default_ini() -> Vec<u8> {
    copy(
        b"; Talaria configuration\r\n\
; hotkey: modifiers Alt/Ctrl/Shift/Win joined with '+', then one key (a letter, digit, F1-F24, `, Space, ...)\r\n\
hotkey=Alt+`\r\n\
; grid_hotkey: opens the 3x3 grid that moves the mouse by keyboard; written like hotkey\r\n\
grid_hotkey=Alt+Shift+`\r\n\
; alphabet: letters/digits used for hint labels (typed case-insensitively)\r\n\
alphabet=sadfjklewcmpgh\r\n\
max_hints=600\r\n\
; persistent: 1 = after each hint action the hints re-open (until Esc); also a tray menu toggle\r\n\
persistent=0\r\n\
; restore_cursor: 1 = after a click the mouse cursor goes back to where it was; also a tray menu toggle\r\n\
restore_cursor=1\r\n\
; theme: auto (follows the Windows taskbar), dark or light; for the tray icon, the start logo and the tray menu\r\n\
theme=auto\r\n\
; exclude: programs that Talaria leaves alone (neither hints nor grid nor clicks), all on one line, separated by commas\r\n\
;   e.g. exclude=game.exe, obs64, ApplicationFrameHost   (names from the 2nd column of talaria --list)\r\n\
;   spaces, upper/lower case and .exe do not matter; only the last exclude line counts\r\n\
exclude=\r\n\
; debug: 1 = the log also names programs, window classes and the controls that were clicked\r\n\
debug=0\r\n",
    )
}

#[cfg_attr(verus_only, verus_spec(r => ensures r == lf_only(s@)))]
fn only_lf(s: &[u8]) -> bool {
    let mut lf = false;
    let mut i: usize = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant i <= s.len(),
            lf == (exists|j: int| 0 <= j < i && s@[j] == 10),
            forall|j: int| 0 < j < i && #[trigger] s@[j] == 10 ==> s@[j - 1] != 13,
        decreases s.len() - i,
    ))]
    while i < s.len() {
        if s[i] == b'\n' {
            if i > 0 && s[i - 1] == b'\r' {
                return false;
            }
            lf = true;
        }
        i += 1;
    }
    lf
}

/// Appends the (possibly replaced) line starting at `i`; true if it sets `key`.
#[cfg_attr(verus_only, verus_spec(r =>
    requires i <= ini.len(),
    ensures
        r == line_sets(ini@, i as int, key@),
        final(out)@ == old(out)@ + line_out(ini@, i as int, key@, value@),
))]
fn put_line(out: &mut Vec<u8>, ini: &[u8], i: usize, key: &[u8], value: &[u8]) -> bool {
    let e = find(ini, b'\n', i);
    let line = &ini[i..e];
    let skip = if i == 0 { bom(line) } else { 0 };
    let set = match split_line(&line[skip..line.len()]) {
        Some((k, _)) => eq_lower(k, key),
        None => false,
    };
    proof! {
        assert(line@ == line_at(ini@, i as int));
        assert(skip == skip_at(ini@, i as int));
    }
    if set {
        out.extend_from_slice(&line[0..skip]);
        out.extend_from_slice(key);
        out.push(b'=');
        out.extend_from_slice(value);
        if !line.is_empty() && line[line.len() - 1] == b'\r' {
            out.push(b'\r');
        }
    } else {
        out.extend_from_slice(line);
    }
    proof! { assert(out@ =~= old(out)@ + line_out(ini@, i as int, key@, value@)); }
    set
}

/// Sets or appends one `key=value` line, leaving every other byte as it is.
#[cfg_attr(verus_only, verus_spec(r => ensures
    has_key(ini@, key@, 0) ==> r@ == rewritten(ini@, key@, value@, 0),
    !has_key(ini@, key@, 0) ==> r@ == appended(ini@, key@, value@),
    !has_key(ini@, key@, 0) ==> ini@.is_prefix_of(r@),
))]
pub fn with_key(ini: &[u8], key: &[u8], value: &[u8]) -> Vec<u8> {
    let mut out: Vec<u8> = Vec::new();
    let mut found = false;
    let mut i: usize = 0;
    proof! { assert(out@ + rewritten(ini@, key@, value@, 0) =~= rewritten(ini@, key@, value@, 0)); }
    #[cfg_attr(verus_only, verus_spec(
        invariant_except_break
            i <= ini.len(),
            out@ + rewritten(ini@, key@, value@, i as int) == rewritten(ini@, key@, value@, 0),
            (found || has_key(ini@, key@, i as int)) == has_key(ini@, key@, 0),
        ensures
            out@ == rewritten(ini@, key@, value@, 0),
            found == has_key(ini@, key@, 0),
        decreases ini.len() - i,
    ))]
    loop {
        let e = find(ini, b'\n', i);
        if put_line(&mut out, ini, i, key, value) {
            found = true;
        }
        if e >= ini.len() {
            break;
        }
        out.push(b'\n');
        proof! {
            assert(out@ + rewritten(ini@, key@, value@, e + 1) =~= rewritten(ini@, key@, value@, 0));
        }
        i = e + 1;
    }
    if found {
        return out;
    }
    proof! {
        lemma_unchanged(ini@, key@, value@, 0);
        assert(out@ =~= ini@);
    }
    let lf = only_lf(ini);
    if out.len() > bom(ini) && out[out.len() - 1] != b'\n' {
        if !lf {
            out.push(b'\r');
        }
        out.push(b'\n');
    }
    out.extend_from_slice(key);
    out.push(b'=');
    out.extend_from_slice(value);
    if !lf {
        out.push(b'\r');
    }
    out.push(b'\n');
    proof! {
        assert(out@ =~= appended(ini@, key@, value@));
        assert(out@.subrange(0, ini@.len() as int) =~= ini@);
    }
    out
}

/// (modifiers, virtual key)
#[cfg_attr(verus_only, verus_spec(r => ensures
    r matches Some(mk) ==> mk.0 < 16 && mk.1 != 0 && mk.1 <= 0xFF,
))]
pub fn parse_hotkey(text: &[u8]) -> Option<(u32, u32)> {
    let n = text.len();
    // `end`: where the modifier list stops; a trailing "++" means the key is '+'.
    let mut end: usize = 0;
    let mut has_mods = false;
    let mut start: usize = 0;
    if n >= 2 && text[n - 1] == b'+' && text[n - 2] == b'+' {
        end = n - 2;
        has_mods = true;
        start = n - 1;
    } else {
        let mut i: usize = 0;
        #[cfg_attr(verus_only, verus_spec(
            invariant n == text.len(), i <= n, end <= n, start <= n,
            decreases n - i,
        ))]
        while i < n {
            if text[i] == b'+' {
                end = i;
                has_mods = true;
                start = i + 1;
            }
            i += 1;
        }
    }
    let mods = if has_mods { modifiers(&text[0..end])? } else { 0 };
    let vk = key_vk(trim(&text[start..n]));
    if vk == 0 {
        return None;
    }
    Some((mods, vk))
}
