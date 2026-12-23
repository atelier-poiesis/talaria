//! hints.css: a small CSS subset -> resolved styles.
// These lints ask for iterator, range and Option forms that are not all supported by the prover.
#![allow(clippy::len_zero, clippy::manual_range_contains, clippy::needless_range_loop, clippy::manual_unwrap_or)]
#![allow(clippy::question_mark, clippy::manual_filter, clippy::assign_op_pattern, clippy::vec_init_then_push)]
use crate::css_value::{
    color, component, copy, ends_ci, eq_ci, extent, families, find, gradient, is_ws, length, lex, line_height, lower, lowered, opacity,
    split_plain, split_top, starts_ci, text3, tokens, trim, weight, weight_number,
};
#[cfg(verus_only)]
use crate::css_value::{extent_ok, line_height_ok, milli_ok, weight_ok, LIMIT};
use crate::style::{Align, Argb, Gradient, LineHeight, Shadow, Shift, Style, TextRendering, Transform, TypedStyle};
#[cfg(verus_only)]
use vstd::prelude::*;

#[cfg_attr(verus_only, verus_verify)]
pub struct Msg {
    pub line: u32,
    pub text: Vec<u8>,
}

/// Index 0 = plain, 1 = Shift (.right), 2 = Ctrl (.double). When `error` is set the caller keeps its previous style.
#[cfg_attr(verus_only, verus_verify)]
pub struct Css {
    pub styles: [Style; 3],
    pub typed: [TypedStyle; 3],
    pub overlay: Argb,
    /// Grid mode: background and border are the fill and the lines, the rest is unused.
    pub grid: Style,
    /// Grid mode: the letters in the cells, indexed like `styles`.
    pub grid_labels: [Style; 3],
    pub warnings: Vec<Msg>,
    pub error: Option<Msg>,
}

// ---------------------------------------------------------------- properties

#[cfg(verus_only)]
verus! {

pub open spec fn shadow_ok(s: Shadow) -> bool {
    milli_ok(s.x as int) && milli_ok(s.y as int) && extent_ok(s.blur as int) && milli_ok(s.spread as int)
}

/// The documented ranges of every number in a resolved style.
pub open spec fn style_ok(s: Style) -> bool {
    &&& 0 <= s.opacity <= 1000
    &&& weight_ok(s.weight as int)
    &&& 0 < s.font_size <= LIMIT
    &&& extent_ok(s.border_width as int) && extent_ok(s.radius as int) && extent_ok(s.min_width as int)
    &&& extent_ok(s.pad_t as int) && extent_ok(s.pad_r as int) && extent_ok(s.pad_b as int) && extent_ok(s.pad_l as int)
    &&& milli_ok(s.letter_spacing as int)
    &&& milli_ok(s.shift_x.value as int) && milli_ok(s.shift_y.value as int)
    &&& line_height_ok(s.line_height)
    &&& (s.shadow matches Some(h) ==> shadow_ok(h))
    &&& (s.gradient matches Some(g) ==> milli_ok(g.angle as int))
}

pub open spec fn typed_ok(t: TypedStyle) -> bool {
    0 <= t.opacity <= 1000 && (t.weight matches Some(w) ==> weight_ok(w as int))
}

}

/// What a declaration did: applied, ignored with a warning, or rejected.
#[cfg_attr(verus_only, verus_verify)]
enum Outcome {
    Done,
    Warn(Vec<u8>),
    Bad(Vec<u8>),
}

#[cfg_attr(verus_only, verus_spec(r => ensures r is Bad))]
fn bad(a: &[u8], b: &[u8], c: &[u8]) -> Outcome {
    Outcome::Bad(text3(a, b, c))
}

#[cfg_attr(verus_only, verus_spec(r =>
    requires style_ok(*old(s)),
    ensures style_ok(*final(s)),
))]
fn set_background(s: &mut Style, name: &[u8], v: &[u8]) -> Outcome {
    if eq_ci(v, b"none") {
        s.background = 0;
        s.gradient = None;
    } else if starts_ci(v, b"linear-gradient(") {
        if eq_ci(name, b"background-color") {
            return Outcome::Bad(copy(b"background-color takes a colour, not a gradient"));
        }
        match gradient(v) {
            Ok((c1, c2, angle)) => {
                s.background = c1;
                s.gradient = Some(Gradient { end: c2, angle });
            }
            Err(e) => return Outcome::Bad(e),
        }
    } else {
        match color(v) {
            Some(c) => {
                s.background = c;
                s.gradient = None;
            }
            None => {
                let m = text3(b"bad colour '", v, b"' for ");
                let l = lowered(name);
                return Outcome::Bad(text3(m.as_slice(), l.as_slice(), b""));
            }
        }
    }
    Outcome::Done
}

#[cfg_attr(verus_only, verus_spec(r =>
    requires style_ok(*old(s)),
    ensures style_ok(*final(s)),
))]
fn set_border(s: &mut Style, v: &[u8]) -> Outcome {
    let mut width: Option<i32> = None;
    let mut col: Option<Argb> = None;
    let mut none = false;
    let toks = tokens(v);
    let mut i = 0;
    #[cfg_attr(verus_only, verus_spec(invariant
        i <= toks.len(), style_ok(*s),
        width matches Some(w) ==> extent_ok(w as int),
        decreases toks.len() - i,
    ))]
    while i < toks.len() {
        let t = toks[i];
        if eq_ci(t, b"none") || eq_ci(t, b"hidden") {
            none = true;
        } else if eq_ci(t, b"solid")
            || eq_ci(t, b"dashed")
            || eq_ci(t, b"dotted")
            || eq_ci(t, b"double")
            || eq_ci(t, b"groove")
            || eq_ci(t, b"ridge")
            || eq_ci(t, b"inset")
            || eq_ci(t, b"outset")
        {
        } else if eq_ci(t, b"thin") {
            width = Some(1000);
        } else if eq_ci(t, b"medium") {
            width = Some(3000);
        } else if eq_ci(t, b"thick") {
            width = Some(5000);
        } else if let Some(w) = extent(t) {
            width = Some(w);
        } else if let Some(c) = color(t) {
            col = Some(c);
        } else {
            return bad(b"bad border value '", t, b"' (expected <width>px solid <colour>)");
        }
        i += 1;
    }
    s.border_width = if none {
        0
    } else {
        match width {
            Some(w) => w,
            None => 3000,
        }
    };
    s.border_color = match col {
        Some(c) => c,
        None => s.color,
    };
    Outcome::Done
}

#[cfg_attr(verus_only, verus_spec(r =>
    requires style_ok(*old(s)),
    ensures style_ok(*final(s)),
))]
fn set_padding(s: &mut Style, v: &[u8]) -> Outcome {
    let toks = tokens(v);
    let n = toks.len();
    if n < 1 || n > 4 {
        return Outcome::Bad(copy(b"padding takes 1 to 4 values"));
    }
    let mut p = [0i32; 4];
    let mut i = 0;
    #[cfg_attr(verus_only, verus_spec(invariant
        i <= n, n == toks.len(), n <= 4, style_ok(*s),
        forall|k: int| 0 <= k < 4 ==> extent_ok(#[trigger] p[k] as int),
        decreases n - i,
    ))]
    while i < n {
        match extent(toks[i]) {
            Some(x) => p[i] = x,
            None => return bad(b"bad padding value '", toks[i], b"' (use px)"),
        }
        i += 1;
    }
    s.pad_t = p[0];
    s.pad_r = if n > 1 { p[1] } else { p[0] };
    s.pad_b = if n > 2 { p[2] } else { p[0] };
    s.pad_l = if n > 3 {
        p[3]
    } else if n > 1 {
        p[1]
    } else {
        p[0]
    };
    Outcome::Done
}

/// font: [style] [weight] size[/line-height] family-list
#[cfg_attr(verus_only, verus_spec(r =>
    requires style_ok(*old(s)),
    ensures style_ok(*final(s)),
))]
fn set_font(s: &mut Style, v: &[u8]) -> Outcome {
    let t = tokens(v);
    let n = t.len();
    let mut italic = false;
    let mut wt: i32 = 400;
    let mut size: i32 = 0;
    let mut lh = LineHeight::Normal;
    let mut i = 0;
    #[cfg_attr(verus_only, verus_spec(invariant
        i <= n, n == t.len(), weight_ok(wt as int), 0 <= size <= LIMIT, line_height_ok(lh), style_ok(*s),
    decreases n - i,
    ))]
    while i < n {
        let tok = t[i];
        if eq_ci(tok, b"normal") {
        } else if eq_ci(tok, b"italic") || eq_ci(tok, b"oblique") {
            italic = true;
        } else if eq_ci(tok, b"bold") || eq_ci(tok, b"bolder") {
            wt = 700;
        } else if eq_ci(tok, b"lighter") {
            wt = 300;
        } else if let Some(w) = weight_number(tok) {
            wt = w;
        } else {
            let mut size_part = tok;
            let mut lh_part: Option<&[u8]> = None;
            if let Some(k) = find(tok, b'/') {
                let len = tok.len();
                size_part = &tok[0..k];
                lh_part = Some(&tok[k + 1..len]);
            }
            match extent(size_part) {
                Some(x) if x > 0 => size = x,
                _ => return bad(b"bad font shorthand: expected a size like 12px, found '", tok, b"'"),
            }
            i += 1;
            match lh_part {
                Some(p) => {
                    if p.len() == 0 && i < n {
                        lh_part = Some(t[i]);
                        i += 1;
                    }
                }
                None => {
                    if i < n && eq_ci(t[i], b"/") && i + 1 < n {
                        lh_part = Some(t[i + 1]);
                        i += 2;
                    }
                }
            }
            if let Some(p) = lh_part {
                match line_height(p) {
                    Ok(h) => lh = h,
                    Err(e) => return Outcome::Bad(e),
                }
            }
            break;
        }
        i += 1;
    }
    if size <= 0 {
        return Outcome::Bad(copy(b"bad font shorthand: no size found"));
    }
    let mut list: Vec<u8> = Vec::new();
    let mut k = i;
    #[cfg_attr(verus_only, verus_spec(invariant i <= k, k <= n, n == t.len(), decreases n - k))]
    while k < n {
        if k > i {
            list.push(b' ');
        }
        list.extend_from_slice(t[k]);
        k += 1;
    }
    let fam = families(list.as_slice());
    if fam.len() == 0 {
        return Outcome::Bad(copy(b"bad font shorthand: no font family"));
    }
    s.italic = italic;
    s.weight = wt;
    s.font_size = size;
    s.line_height = lh;
    s.families = fam;
    Outcome::Done
}

#[cfg_attr(verus_only, verus_spec(r =>
    requires style_ok(*old(s)),
    ensures style_ok(*final(s)),
))]
fn set_shadow(s: &mut Style, v: &[u8]) -> Outcome {
    if eq_ci(v, b"none") {
        s.shadow = None;
        return Outcome::Done;
    }
    let shadows = split_top(v, b',');
    let toks = tokens(shadows[0]);
    let mut nums = [0i32; 4];
    let mut count: usize = 0;
    let mut col: Option<Argb> = None;
    let mut i = 0;
    #[cfg_attr(verus_only, verus_spec(invariant
        i <= toks.len(), count <= 5, style_ok(*s),
        forall|k: int| 0 <= k < 4 ==> milli_ok(#[trigger] nums[k] as int),
        decreases toks.len() - i,
    ))]
    while i < toks.len() {
        let t = toks[i];
        if eq_ci(t, b"inset") {
            return Outcome::Bad(copy(b"inset shadows are not supported"));
        }
        if let Some(x) = length(t) {
            if count < 4 {
                nums[count] = x;
            }
            if count < 5 {
                count += 1;
            }
        } else {
            let c = if col.is_none() { color(t) } else { None };
            if c.is_none() {
                return bad(b"bad box-shadow value '", t, b"' (expected x y blur [spread] colour)");
            }
            col = c;
        }
        i += 1;
    }
    if count < 2 || count > 4 {
        return Outcome::Bad(copy(b"box-shadow needs 2 to 4 lengths (x y blur [spread])"));
    }
    let blur = if count > 2 && nums[2] > 0 { nums[2] } else { 0 };
    let spread = if count > 3 { nums[3] } else { 0 };
    let color = match col {
        Some(c) => c,
        None => 0x73000000,
    };
    s.shadow = Some(Shadow { x: nums[0], y: nums[1], blur, spread, color });
    Outcome::Done
}

#[cfg_attr(verus_only, verus_spec(r =>
    requires style_ok(*old(s)),
    ensures style_ok(*final(s)),
))]
fn set_transform(s: &mut Style, v: &[u8]) -> Outcome {
    let zero = Shift { value: 0, pct: false };
    if eq_ci(v, b"none") {
        s.shift_x = zero;
        s.shift_y = zero;
        return Outcome::Done;
    }
    // "translate(" is 10 bytes and the ')' one more.
    if !(starts_ci(v, b"translate(") && ends_ci(v, b")") && v.len() >= 11) {
        return bad(b"unsupported transform '", v, b"' (only translate(x, y))");
    }
    let a = split_top(&v[10..v.len() - 1], b',');
    if a.len() <= 2 {
        if let Some(x) = component(a[0]) {
            let y = if a.len() == 2 { component(a[1]) } else { Some(zero) };
            if let Some(y) = y {
                s.shift_x = x;
                s.shift_y = y;
                return Outcome::Done;
            }
        }
    }
    bad(b"bad translate() '", v, b"' (px or %)")
}

/// The properties that fill the label's box.
#[cfg_attr(verus_only, verus_spec(r =>
    requires style_ok(*old(s)),
    ensures style_ok(*final(s)),
))]
fn set_box(s: &mut Style, prop: &[u8], v: &[u8]) -> Outcome {
    if eq_ci(prop, b"background") || eq_ci(prop, b"background-color") {
        return set_background(s, prop, v);
    } else if eq_ci(prop, b"border") {
        return set_border(s, v);
    } else if eq_ci(prop, b"border-width") {
        match extent(v) {
            Some(x) => s.border_width = x,
            None => return bad(b"bad border-width '", v, b"' (use px)"),
        }
    } else if eq_ci(prop, b"border-color") {
        match color(v) {
            Some(c) => s.border_color = c,
            None => return bad(b"bad colour '", v, b"' for border-color"),
        }
    } else if eq_ci(prop, b"border-radius") {
        let t = tokens(v);
        let first = if t.len() >= 1 && t.len() <= 4 { extent(t[0]) } else { None };
        match first {
            Some(x) => s.radius = x,
            None => return bad(b"bad border-radius '", v, b"' (use px)"),
        }
    } else if eq_ci(prop, b"padding") {
        return set_padding(s, v);
    } else if eq_ci(prop, b"box-shadow") {
        return set_shadow(s, v);
    } else if eq_ci(prop, b"min-width") {
        if eq_ci(v, b"auto") || eq_ci(v, b"none") {
            s.min_width = 0;
        } else {
            match extent(v) {
                Some(x) => s.min_width = x,
                None => return bad(b"bad min-width '", v, b"' (use px)"),
            }
        }
    } else if eq_ci(prop, b"transform") {
        return set_transform(s, v);
    } else {
        let l = lowered(prop);
        return Outcome::Warn(text3(b"unknown property '", l.as_slice(), b"' ignored"));
    }
    Outcome::Done
}

/// Applies one declaration of a label rule; text properties here, the rest in set_box.
#[cfg_attr(verus_only, verus_spec(r =>
    requires style_ok(*old(s)),
    ensures style_ok(*final(s)),
))]
fn set(s: &mut Style, prop: &[u8], v: &[u8]) -> Outcome {
    if eq_ci(prop, b"color") {
        match color(v) {
            Some(c) => s.color = c,
            None => return bad(b"bad colour '", v, b"' for color"),
        }
    } else if eq_ci(prop, b"opacity") {
        match opacity(v) {
            Some(x) => s.opacity = x,
            None => return bad(b"bad opacity '", v, b"'"),
        }
    } else if eq_ci(prop, b"font") {
        return set_font(s, v);
    } else if eq_ci(prop, b"font-family") {
        let fam = families(v);
        if fam.len() == 0 {
            return Outcome::Bad(copy(b"empty font-family"));
        }
        s.families = fam;
    } else if eq_ci(prop, b"font-size") {
        match extent(v) {
            Some(x) if x > 0 => s.font_size = x,
            _ => return bad(b"bad font-size '", v, b"' (use px or pt)"),
        }
    } else if eq_ci(prop, b"font-weight") {
        match weight(v) {
            Some(w) => s.weight = w,
            None => return bad(b"bad font-weight '", v, b"'"),
        }
    } else if eq_ci(prop, b"font-style") {
        if eq_ci(v, b"normal") {
            s.italic = false;
        } else if eq_ci(v, b"italic") || eq_ci(v, b"oblique") {
            s.italic = true;
        } else {
            return bad(b"bad font-style '", v, b"'");
        }
    } else if eq_ci(prop, b"line-height") {
        match line_height(v) {
            Ok(h) => s.line_height = h,
            Err(e) => return Outcome::Bad(e),
        }
    } else if eq_ci(prop, b"letter-spacing") {
        if eq_ci(v, b"normal") {
            s.letter_spacing = 0;
        } else {
            match length(v) {
                Some(x) => s.letter_spacing = x,
                None => return bad(b"bad letter-spacing '", v, b"' (use px)"),
            }
        }
    } else if eq_ci(prop, b"text-transform") {
        if eq_ci(v, b"none") {
            s.transform = Transform::None;
        } else if eq_ci(v, b"uppercase") {
            s.transform = Transform::Upper;
        } else if eq_ci(v, b"lowercase") {
            s.transform = Transform::Lower;
        } else {
            return bad(b"bad text-transform '", v, b"' (none, uppercase, lowercase)");
        }
    } else if eq_ci(prop, b"-talaria-text-rendering") {
        if eq_ci(v, b"crisp") || eq_ci(v, b"auto") {
            s.text_rendering = TextRendering::Crisp;
        } else if eq_ci(v, b"gridfit") || eq_ci(v, b"grayscale") || eq_ci(v, b"smooth") {
            s.text_rendering = TextRendering::Smooth;
        } else {
            return bad(b"bad -talaria-text-rendering '", v, b"' (crisp, smooth)");
        }
    } else if eq_ci(prop, b"text-align") {
        if eq_ci(v, b"left") || eq_ci(v, b"start") {
            s.align = Align::Left;
        } else if eq_ci(v, b"center") {
            s.align = Align::Center;
        } else if eq_ci(v, b"right") || eq_ci(v, b"end") {
            s.align = Align::Right;
        } else {
            return bad(b"bad text-align '", v, b"'");
        }
    } else {
        return set_box(s, prop, v);
    }
    Outcome::Done
}

/// '.h b' takes only color, opacity and font-weight.
#[cfg_attr(verus_only, verus_spec(r =>
    requires typed_ok(*old(t)),
    ensures typed_ok(*final(t)),
))]
fn set_typed(t: &mut TypedStyle, prop: &[u8], v: &[u8]) -> Outcome {
    if eq_ci(prop, b"color") {
        match color(v) {
            Some(c) => t.color = Some(c),
            None => return bad(b"bad colour '", v, b"' for color"),
        }
    } else if eq_ci(prop, b"opacity") {
        match opacity(v) {
            Some(x) => t.opacity = x,
            None => return bad(b"bad opacity '", v, b"'"),
        }
    } else if eq_ci(prop, b"font-weight") {
        match weight(v) {
            Some(w) => t.weight = Some(w),
            None => return bad(b"bad font-weight '", v, b"'"),
        }
    } else {
        let l = lowered(prop);
        return Outcome::Warn(text3(
            b"property '",
            l.as_slice(),
            b"' is not supported for the typed part (only color, opacity, font-weight), ignored",
        ));
    }
    Outcome::Done
}

// ---------------------------------------------------------------- rules

#[cfg_attr(verus_only, verus_verify)]
#[derive(Clone, Copy)]
struct Decl<'a> {
    prop: &'a [u8],
    value: &'a [u8],
    line: u32,
}

/// One selector of one rule: the declarations from..to apply to `target`.
#[cfg_attr(verus_only, verus_verify)]
#[derive(Clone, Copy)]
struct Rule {
    target: u8,
    from: usize,
    to: usize,
}

/// Number of supported selectors.
#[cfg_attr(verus_only, verus_verify)]
const TARGETS: u8 = 11;

/// Warnings and the first error.
#[cfg_attr(verus_only, verus_verify)]
struct Report {
    warnings: Vec<Msg>,
    error: Option<Msg>,
}

/// A pathological file cannot make the warning list grow without bound.
#[cfg_attr(verus_only, verus_verify)]
const MAX_WARNINGS: usize = 1000;

#[cfg_attr(verus_only, verus_spec(r => ensures true))]
fn warn(rep: &mut Report, line: u32, text: Vec<u8>) {
    if rep.warnings.len() < MAX_WARNINGS {
        rep.warnings.push(Msg { line, text });
    }
}

/// Keeps the error with the lowest line; among equals the first.
#[cfg_attr(verus_only, verus_spec(r => ensures true))]
fn fail(rep: &mut Report, line: u32, text: Vec<u8>) {
    let earlier = match &rep.error {
        Some(e) => line < e.line,
        None => true,
    };
    if earlier {
        rep.error = Some(Msg { line, text });
    }
}

#[cfg_attr(verus_only, verus_spec(r => ensures true))]
fn after(line: u32, c: u8) -> u32 {
    if c == b'\n' && line < u32::MAX {
        line + 1
    } else {
        line
    }
}

/// Replaces comments by spaces, keeping newlines. An unterminated comment ends the text; its line is returned.
#[cfg_attr(verus_only, verus_spec(r => ensures true))]
fn strip_comments(t: &[u8]) -> (Vec<u8>, Option<u32>) {
    let n = t.len();
    let mut out: Vec<u8> = Vec::new();
    let mut line: u32 = 1;
    let mut i = 0;
    let mut inside = false;
    let mut start: u32 = 1;
    #[cfg_attr(verus_only, verus_spec(invariant i <= n, n == t.len(), decreases n - i))]
    while i < n {
        let c = t[i];
        let next = if i + 1 < n { t[i + 1] } else { 0 };
        if !inside && c == b'/' && next == b'*' {
            inside = true;
            start = line;
            out.push(b' ');
            out.push(b' ');
            i += 2;
            continue;
        }
        if inside && c == b'*' && next == b'/' {
            inside = false;
            out.push(b' ');
            out.push(b' ');
            i += 2;
            continue;
        }
        out.push(if inside && c != b'\n' { b' ' } else { c });
        line = after(line, c);
        i += 1;
    }
    if inside {
        // Everything from the comment on is blank, so scanning the rest finds nothing.
        (out, Some(start))
    } else {
        (out, None)
    }
}

/// Offset of the first "!important", ignoring case.
#[cfg_attr(verus_only, verus_spec(r => ensures r matches Some(k) ==> k <= v@.len()))]
fn important(v: &[u8]) -> Option<usize> {
    let n = v.len();
    let mut i = 0;
    #[cfg_attr(verus_only, verus_spec(invariant i <= n, n == v.len(), decreases n - i))]
    while i < n {
        if starts_ci(&v[i..n], b"!important") {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// First ':' outside quotes and parentheses.
#[cfg_attr(verus_only, verus_spec(r => ensures r matches Some(k) ==> k < d@.len()))]
fn colon_of(d: &[u8]) -> Option<usize> {
    let mut quote = 0u8;
    let mut depth = 0i32;
    let mut i = 0;
    #[cfg_attr(verus_only, verus_spec(invariant i <= d.len(), decreases d.len() - i))]
    while i < d.len() {
        if lex(d[i], &mut quote, &mut depth) && d[i] == b':' && depth == 0 {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// One `property: value` piece of a rule body.
#[cfg_attr(verus_only, verus_spec(r => ensures true))]
fn declaration<'a>(piece: &'a [u8], line: u32, decls: &mut Vec<Decl<'a>>, rep: &mut Report) {
    let d = trim(piece);
    let n = d.len();
    if n == 0 {
        return;
    }
    match colon_of(d) {
        Some(k) if k > 0 => {
            let prop = trim(&d[0..k]);
            let mut value = trim(&d[k + 1..n]);
            if let Some(m) = important(value) {
                value = trim(&value[0..m]);
            }
            if value.len() == 0 {
                let l = lowered(prop);
                fail(rep, line, text3(b"property '", l.as_slice(), b"' has no value"));
            } else {
                decls.push(Decl { prop, value, line });
            }
        }
        _ => fail(rep, line, text3(b"expected 'property: value' but found '", d, b"'")),
    }
}

/// Splits a rule body at ';' outside quotes and parentheses.
#[cfg_attr(verus_only, verus_spec(r => ensures true))]
fn declarations<'a>(body: &'a [u8], first_line: u32, decls: &mut Vec<Decl<'a>>, rep: &mut Report) {
    let n = body.len();
    let mut line = first_line;
    let mut quote = 0u8;
    let mut depth = 0i32;
    let mut start = 0;
    // 0 = the current piece has no visible byte yet.
    let mut piece_line: u32 = 0;
    let mut i = 0;
    #[cfg_attr(verus_only, verus_spec(invariant start <= i, i <= n, n == body.len(), decreases n - i))]
    while i < n {
        let c = body[i];
        if lex(c, &mut quote, &mut depth) && c == b';' && depth <= 0 {
            declaration(&body[start..i], piece_line, decls, rep);
            piece_line = 0;
            start = i + 1;
        } else if piece_line == 0 && !is_ws(c) {
            piece_line = line;
        }
        line = after(line, c);
        i += 1;
    }
    declaration(&body[start..n], piece_line, decls, rep);
}

/// Lower case, runs of blanks collapsed to one space, none at the ends.
#[cfg_attr(verus_only, verus_spec(r => ensures true))]
fn normal_selector(s: &[u8]) -> Vec<u8> {
    let mut v: Vec<u8> = Vec::new();
    let mut gap = false;
    for i in 0..s.len() {
        let c = s[i];
        if c == b' ' || c == b'\t' || c == b'\r' || c == b'\n' {
            gap = v.len() > 0;
        } else {
            if gap {
                v.push(b' ');
                gap = false;
            }
            v.push(lower(c));
        }
    }
    v
}

#[cfg_attr(verus_only, verus_spec(r => ensures r matches Some(t) ==> t < TARGETS))]
fn target(sel: &[u8]) -> Option<u8> {
    if eq_ci(sel, b".h") {
        Some(0)
    } else if eq_ci(sel, b".h.right") {
        Some(1)
    } else if eq_ci(sel, b".h.double") {
        Some(2)
    } else if eq_ci(sel, b".h b") {
        Some(3)
    } else if eq_ci(sel, b".h.right b") {
        Some(4)
    } else if eq_ci(sel, b".h.double b") {
        Some(5)
    } else if eq_ci(sel, b".overlay") {
        Some(6)
    } else if eq_ci(sel, b".grid") {
        Some(7)
    } else if eq_ci(sel, b".grid .h") {
        Some(8)
    } else if eq_ci(sel, b".grid .h.right") {
        Some(9)
    } else if eq_ci(sel, b".grid .h.double") {
        Some(10)
    } else {
        None
    }
}

/// Hands the declarations from..to to every selector of the list.
#[cfg_attr(verus_only, verus_spec(r => ensures true))]
fn assign(list: &[u8], line: u32, from: usize, to: usize, rules: &mut Vec<Rule>, rep: &mut Report) {
    let sels = split_plain(list, b',');
    // A block applied twice in a row equals the same block applied more often, so two entries per target are
    // enough and ".h,.h,.h,..." cannot make the work quadratic.
    let mut seen = [0u8; TARGETS as usize];
    let mut i = 0;
    #[cfg_attr(verus_only, verus_spec(invariant i <= sels.len(), decreases sels.len() - i))]
    while i < sels.len() {
        let sel = normal_selector(sels[i]);
        match target(sel.as_slice()) {
            Some(t) => {
                let k = t as usize;
                if seen[k] < 2 {
                    seen[k] = seen[k] + 1;
                    rules.push(Rule { target: t, from, to });
                }
            }
            None => warn(rep, line, text3(b"selector '", sel.as_slice(), b"' is not supported, rule ignored")),
        }
        i += 1;
    }
}

/// Finds the rules; stops at the first broken one.
#[cfg_attr(verus_only, verus_spec(r => ensures true))]
fn scan<'a>(s: &'a [u8], decls: &mut Vec<Decl<'a>>, rules: &mut Vec<Rule>, rep: &mut Report) {
    let n = s.len();
    let mut line: u32 = 1;
    let mut i = 0;
    #[cfg_attr(verus_only, verus_spec(invariant i <= n, n == s.len(), decreases n - i))]
    while i < n {
        let _top = i;
        #[cfg_attr(verus_only, verus_spec(invariant _top <= i, i <= n, n == s.len(), decreases n - i))]
        while i < n && is_ws(s[i]) {
            line = after(line, s[i]);
            i += 1;
        }
        if i >= n {
            return;
        }
        let rule_line = line;
        let sel_start = i;
        #[cfg_attr(verus_only, verus_spec(invariant _top <= sel_start <= i, i <= n, n == s.len(), decreases n - i))]
        while i < n && s[i] != b'{' {
            if s[i] == b'}' {
                fail(rep, line, copy(b"unexpected '}' (expected a selector and '{')"));
                return;
            }
            if s[i] == b';' {
                fail(rep, line, copy(b"unexpected ';' (expected a selector and '{')"));
                return;
            }
            line = after(line, s[i]);
            i += 1;
        }
        if i >= n {
            let sel = trim(&s[sel_start..n]);
            fail(rep, rule_line, text3(b"expected '{' after selector '", sel, b"'"));
            return;
        }
        let selector = &s[sel_start..i];
        i += 1;
        let body_start = i;
        let body_line = line;
        let mut quote = 0u8;
        #[cfg_attr(verus_only, verus_spec(invariant _top < body_start <= i, i <= n, n == s.len(), decreases n - i))]
        while i < n {
            let c = s[i];
            if quote != 0 {
                if c == quote {
                    quote = 0;
                }
            } else if c == b'"' || c == b'\'' {
                quote = c;
            } else if c == b'{' {
                fail(rep, line, copy(b"nested rules are not supported"));
                return;
            } else if c == b'}' {
                break;
            }
            line = after(line, c);
            i += 1;
        }
        if i >= n {
            fail(rep, rule_line, text3(b"missing '}' for rule '", trim(selector), b"'"));
            return;
        }
        let from = decls.len();
        declarations(&s[body_start..i], body_line, decls, rep);
        i += 1;
        assign(selector, rule_line, from, decls.len(), rules, rep);
    }
}

// ---------------------------------------------------------------- cascade

#[cfg_attr(verus_only, verus_spec(r => ensures style_ok(r)))]
fn initial() -> Style {
    let mut families: Vec<Vec<u8>> = Vec::new();
    families.push(copy(b"Segoe UI"));
    Style {
        background: 0,
        gradient: None,
        color: 0xFF000000,
        opacity: 1000,
        border_width: 0,
        border_color: 0xFF000000,
        radius: 0,
        pad_t: 0,
        pad_r: 0,
        pad_b: 0,
        pad_l: 0,
        families,
        font_size: 12_000,
        weight: 400,
        italic: false,
        line_height: LineHeight::Normal,
        letter_spacing: 0,
        transform: Transform::None,
        text_rendering: TextRendering::Crisp,
        shadow: None,
        min_width: 0,
        align: Align::Left,
        shift_x: Shift { value: 0, pct: false },
        shift_y: Shift { value: 0, pct: false },
    }
}

#[cfg_attr(verus_only, verus_spec(r => requires style_ok(*s), ensures style_ok(r)))]
fn duplicate(s: &Style) -> Style {
    let mut families: Vec<Vec<u8>> = Vec::new();
    for i in 0..s.families.len() {
        families.push(copy(s.families[i].as_slice()));
    }
    Style {
        background: s.background,
        gradient: s.gradient,
        color: s.color,
        opacity: s.opacity,
        border_width: s.border_width,
        border_color: s.border_color,
        radius: s.radius,
        pad_t: s.pad_t,
        pad_r: s.pad_r,
        pad_b: s.pad_b,
        pad_l: s.pad_l,
        families,
        font_size: s.font_size,
        weight: s.weight,
        italic: s.italic,
        line_height: s.line_height,
        letter_spacing: s.letter_spacing,
        transform: s.transform,
        text_rendering: s.text_rendering,
        shadow: s.shadow,
        min_width: s.min_width,
        align: s.align,
        shift_x: s.shift_x,
        shift_y: s.shift_y,
    }
}

#[cfg_attr(verus_only, verus_spec(r => ensures true))]
fn record(out: Outcome, line: u32, place: &[u8], rep: &mut Report) {
    match out {
        Outcome::Done => {}
        Outcome::Warn(m) => {
            let tail = text3(b" (", place, b")");
            warn(rep, line, text3(m.as_slice(), tail.as_slice(), b""));
        }
        Outcome::Bad(m) => fail(rep, line, m),
    }
}

/// The declarations of `target`, in file order, applied to a label style.
#[cfg_attr(verus_only, verus_spec(r =>
    requires style_ok(*old(s)),
    ensures style_ok(*final(s)),
))]
fn cascade(s: &mut Style, target: u8, place: &[u8], decls: &[Decl], rules: &[Rule], rep: &mut Report) {
    let mut i = 0;
    #[cfg_attr(verus_only, verus_spec(invariant i <= rules.len(), style_ok(*s), decreases rules.len() - i))]
    while i < rules.len() {
        let rule = rules[i];
        if rule.target == target {
            let mut k = rule.from;
            #[cfg_attr(verus_only, verus_spec(invariant style_ok(*s), decreases decls.len() - k))]
            while k < rule.to && k < decls.len() {
                let d = decls[k];
                let out = set(s, d.prop, d.value);
                record(out, d.line, place, rep);
                k += 1;
            }
        }
        i += 1;
    }
}

/// The same for the typed part.
#[cfg_attr(verus_only, verus_spec(r =>
    requires typed_ok(*old(t)),
    ensures typed_ok(*final(t)),
))]
fn cascade_typed(t: &mut TypedStyle, target: u8, place: &[u8], decls: &[Decl], rules: &[Rule], rep: &mut Report) {
    let mut i = 0;
    #[cfg_attr(verus_only, verus_spec(invariant i <= rules.len(), typed_ok(*t), decreases rules.len() - i))]
    while i < rules.len() {
        let rule = rules[i];
        if rule.target == target {
            let mut k = rule.from;
            #[cfg_attr(verus_only, verus_spec(invariant typed_ok(*t), decreases decls.len() - k))]
            while k < rule.to && k < decls.len() {
                let d = decls[k];
                let out = set_typed(t, d.prop, d.value);
                record(out, d.line, place, rep);
                k += 1;
            }
        }
        i += 1;
    }
}

/// '.overlay' knows only its background.
#[cfg_attr(verus_only, verus_spec(r => ensures true))]
fn overlay_of(decls: &[Decl], rules: &[Rule], rep: &mut Report) -> Argb {
    let mut overlay: Argb = 0;
    let mut i = 0;
    #[cfg_attr(verus_only, verus_spec(invariant i <= rules.len(), decreases rules.len() - i))]
    while i < rules.len() {
        let rule = rules[i];
        if rule.target == 6 {
            let mut k = rule.from;
            #[cfg_attr(verus_only, verus_spec(invariant true, decreases decls.len() - k))]
            while k < rule.to && k < decls.len() {
                let d = decls[k];
                if eq_ci(d.prop, b"background") || eq_ci(d.prop, b"background-color") {
                    if let Some(c) = color(d.value) {
                        overlay = c;
                    } else if eq_ci(d.value, b"none") {
                        overlay = 0;
                    } else {
                        fail(rep, d.line, text3(b"'.overlay' background must be a colour, got '", d.value, b"'"));
                    }
                } else {
                    let l = lowered(d.prop);
                    warn(rep, d.line, text3(b"property '", l.as_slice(), b"' is not supported in '.overlay' (only background), ignored"));
                }
                k += 1;
            }
        }
        i += 1;
    }
    overlay
}

/// '.grid' knows its background and its border, which gives the lines. Without any rule: a light dim and thin lines in the hints' red.
#[cfg_attr(verus_only, verus_spec(r => ensures style_ok(r)))]
fn grid_of(decls: &[Decl], rules: &[Rule], rep: &mut Report) -> Style {
    let mut s = initial();
    s.background = 0x1F00_0000;
    s.border_width = 1000;
    s.border_color = 0x99FF_2D20;
    let mut i = 0;
    #[cfg_attr(verus_only, verus_spec(invariant i <= rules.len(), style_ok(s), decreases rules.len() - i))]
    while i < rules.len() {
        let rule = rules[i];
        if rule.target == 7 {
            let mut k = rule.from;
            #[cfg_attr(verus_only, verus_spec(invariant style_ok(s), decreases decls.len() - k))]
            while k < rule.to && k < decls.len() {
                let d = decls[k];
                if eq_ci(d.prop, b"background")
                    || eq_ci(d.prop, b"background-color")
                    || eq_ci(d.prop, b"border")
                    || eq_ci(d.prop, b"border-width")
                    || eq_ci(d.prop, b"border-color")
                {
                    let out = set_box(&mut s, d.prop, d.value);
                    record(out, d.line, b".grid", rep);
                } else {
                    let l = lowered(d.prop);
                    warn(
                        rep,
                        d.line,
                        text3(b"property '", l.as_slice(), b"' is not supported in '.grid' (only background and border), ignored"),
                    );
                }
                k += 1;
            }
        }
        i += 1;
    }
    s
}

/// The letters in the grid's cells look like the plain hints, only larger, until '.grid .h' says otherwise.
#[cfg_attr(verus_only, verus_spec(r => requires style_ok(*plain), ensures style_ok(r)))]
fn grid_label(plain: &Style, decls: &[Decl], rules: &[Rule], rep: &mut Report) -> Style {
    let mut s = duplicate(plain);
    s.font_size = 48_000;
    cascade(&mut s, 8, b".grid .h", decls, rules, rep);
    s
}

#[cfg_attr(verus_only, verus_spec(r => ensures
    forall|i: int| 0 <= i < 3 ==> style_ok(#[trigger] r.styles[i]),
    forall|i: int| 0 <= i < 3 ==> typed_ok(#[trigger] r.typed[i]),
    style_ok(r.grid),
    forall|i: int| 0 <= i < 3 ==> style_ok(#[trigger] r.grid_labels[i]),
))]
pub fn parse(text: &[u8]) -> Css {
    let n = text.len();
    let body = if n >= 3 && text[0] == 0xEF && text[1] == 0xBB && text[2] == 0xBF { &text[3..n] } else { text };
    let (src, open_comment) = strip_comments(body);
    let mut rep = Report { warnings: Vec::new(), error: None };
    let mut decls: Vec<Decl> = Vec::new();
    let mut rules: Vec<Rule> = Vec::new();
    match open_comment {
        Some(line) => fail(&mut rep, line, copy(b"unterminated comment")),
        None => scan(src.as_slice(), &mut decls, &mut rules, &mut rep),
    }
    let d = decls.as_slice();
    let r = rules.as_slice();

    let mut plain = initial();
    cascade(&mut plain, 0, b".h", d, r, &mut rep);
    let mut right = duplicate(&plain);
    cascade(&mut right, 1, b".h.right", d, r, &mut rep);
    let mut double = duplicate(&plain);
    cascade(&mut double, 2, b".h.double", d, r, &mut rep);

    let mut typed = TypedStyle { color: None, opacity: 1000, weight: None };
    cascade_typed(&mut typed, 3, b".h b", d, r, &mut rep);
    let mut typed_right = typed;
    cascade_typed(&mut typed_right, 4, b".h.right b", d, r, &mut rep);
    let mut typed_double = typed;
    cascade_typed(&mut typed_double, 5, b".h.double b", d, r, &mut rep);

    let overlay = overlay_of(d, r, &mut rep);

    let grid = grid_of(d, r, &mut rep);
    // The rules of '.h.right' and '.h.double' come after those of '.grid .h', so Shift and Ctrl recolour the grid like the hints.
    // Problems in them were reported above.
    let mut known = Report { warnings: Vec::new(), error: None };
    let grid_plain = grid_label(&plain, d, r, &mut rep);
    let mut grid_right = duplicate(&grid_plain);
    cascade(&mut grid_right, 1, b".h.right", d, r, &mut known);
    cascade(&mut grid_right, 9, b".grid .h.right", d, r, &mut rep);
    let mut grid_double = duplicate(&grid_plain);
    cascade(&mut grid_double, 2, b".h.double", d, r, &mut known);
    cascade(&mut grid_double, 10, b".grid .h.double", d, r, &mut rep);

    Css {
        styles: [plain, right, double],
        typed: [typed, typed_right, typed_double],
        overlay,
        grid,
        grid_labels: [grid_plain, grid_right, grid_double],
        warnings: rep.warnings,
        error: rep.error,
    }
}
