//! Public behaviour of core/css.rs.
use talaria_core::css::{parse, Css};
use talaria_core::style::{Align, Gradient, LineHeight, Shadow, Shift, Style, TextRendering, Transform, TypedStyle, MILLI_MAX};

fn p(s: &str) -> Css {
    parse(s.as_bytes())
}

/// Parses and requires no error.
fn ok(s: &str) -> Css {
    let c = p(s);
    if let Some(e) = &c.error {
        panic!("{s:?}: line {}: {}", e.line, String::from_utf8_lossy(&e.text));
    }
    c
}

fn h(body: &str) -> Style {
    ok(&format!(".h {{ {body} }}")).styles[0].clone()
}

fn error(s: &str) -> (u32, String) {
    let e = p(s).error.unwrap_or_else(|| panic!("no error for {s:?}"));
    (e.line, String::from_utf8_lossy(&e.text).into_owned())
}

fn warnings(c: &Css) -> Vec<(u32, String)> {
    c.warnings.iter().map(|w| (w.line, String::from_utf8_lossy(&w.text).into_owned())).collect()
}

fn families(s: &Style) -> Vec<String> {
    s.families.iter().map(|f| String::from_utf8_lossy(f).into_owned()).collect()
}

fn px(v: i32) -> Shift {
    Shift { value: v, pct: false }
}

fn initial() -> Style {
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
        families: vec![b"Segoe UI".to_vec()],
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
        shift_x: px(0),
        shift_y: px(0),
    }
}

const NO_TYPED: TypedStyle = TypedStyle { color: None, opacity: 1000, weight: None };

#[test]
fn shipped_theme() {
    let c = ok(include_str!("../themes/hints.css"));
    assert!(c.warnings.is_empty());
    let plain = Style {
        background: 0x80808080,
        color: 0xFFFF2D20,
        radius: 4000,
        pad_t: 2000,
        pad_r: 5000,
        pad_b: 2000,
        pad_l: 5000,
        families: vec![b"Consolas".to_vec(), b"Segoe UI".to_vec(), b"monospace".to_vec()],
        weight: 700,
        line_height: LineHeight::Mul(1250),
        transform: Transform::Upper,
        shift_x: px(6000),
        shift_y: px(-7000),
        ..initial()
    };
    assert_eq!(c.styles[0], plain);
    assert_eq!(c.styles[1], Style { color: 0xFF2F6BFF, ..plain.clone() });
    assert_eq!(c.styles[2], Style { color: 0xFF12A43A, ..plain });
    assert_eq!(c.typed, [TypedStyle { opacity: 450, ..NO_TYPED }; 3]);
    assert_eq!(c.overlay, 0);
}

#[test]
fn empty_input_gives_initial_values() {
    for s in ["", "   \n /* only a comment */ ", "\u{FEFF}", ".h {}", ".h { ;;; }"] {
        let c = ok(s);
        assert_eq!(c.styles, [initial(), initial(), initial()], "{s:?}");
        assert_eq!(c.typed, [NO_TYPED; 3]);
        assert_eq!(c.overlay, 0);
        assert!(c.warnings.is_empty());
    }
}

#[test]
fn colours() {
    let good: &[(&str, u32)] = &[
        ("#f93", 0xFFFF9933),
        ("#f938", 0x88FF9933),
        ("#F93F2D", 0xFFF93F2D),
        ("#11223344", 0x44112233),
        ("rgb(10, 20, 30)", 0xFF0A141E),
        ("rgba(0,0,0,0.25)", 0x40000000),
        ("rgba(0,0,0,0.5)", 0x80000000),
        ("rgba(0,0,0,0.45)", 0x73000000),
        ("rgb(255 128 0 / 50%)", 0x80FF8000),
        ("rgb(1 2 3 4)", 0xFF010203),
        ("RGB(100% 0% 0%)", 0xFFFF0000),
        ("rgb(50%, 300, -4)", 0xFF80FF00),
        ("rgb(0.5, 1.5, 2.5)", 0xFF000202),
        ("rgba(1,2,3,7)", 0xFF010203),
        ("transparent", 0),
        ("DodgerBlue", 0xFF1E90FF),
    ];
    for &(text, want) in good {
        assert_eq!(h(&format!("color: {text}")).color, want, "{text}");
    }
    let names: &[(&str, u32)] = &[
        ("black", 0x000000),
        ("silver", 0xC0C0C0),
        ("gray", 0x808080),
        ("grey", 0x808080),
        ("white", 0xFFFFFF),
        ("maroon", 0x800000),
        ("red", 0xFF0000),
        ("purple", 0x800080),
        ("fuchsia", 0xFF00FF),
        ("green", 0x008000),
        ("lime", 0x00FF00),
        ("olive", 0x808000),
        ("yellow", 0xFFFF00),
        ("navy", 0x000080),
        ("blue", 0x0000FF),
        ("teal", 0x008080),
        ("aqua", 0x00FFFF),
        ("orange", 0xFFA500),
        ("gold", 0xFFD700),
        ("crimson", 0xDC143C),
    ];
    for &(name, rgb) in names {
        assert_eq!(h(&format!("color: {name}")).color, 0xFF000000 | rgb, "{name}");
    }
    for bad in ["#12", "#ggg", "#12345", "#", "rgb(1,2)", "notacolor", "rgb(a,b,c)", "rgb()", "rgb(1,2,3", "hsl(1,2,3)", "rgb(1,2,3,)"] {
        assert_eq!(error(&format!(".h {{ color: {bad} }}")), (1, format!("bad colour '{bad}' for color")));
    }
}

#[test]
fn every_property() {
    let c = ok("/* hi */ .h { background-color: #102030; color: rgb(1,2,3); opacity: 0.5; border-width: 2px; border-color: red; border-radius: 6px;\n \
                padding: 2px 3px 4px 5px; font-family: 'Nope Font', \"Segoe UI\"; font-size: 9pt; font-weight: bold; font-style: italic;\n \
                line-height: 20px; letter-spacing: 1px; text-transform: lowercase; box-shadow: 1px 2px 3px 4px #000; min-width: 40px; text-align: center;\n \
                transform: translate(-50%, 10px); -talaria-text-rendering: smooth }");
    assert!(c.warnings.is_empty());
    let want = Style {
        background: 0xFF102030,
        gradient: None,
        color: 0xFF010203,
        opacity: 500,
        border_width: 2000,
        border_color: 0xFFFF0000,
        radius: 6000,
        pad_t: 2000,
        pad_r: 3000,
        pad_b: 4000,
        pad_l: 5000,
        families: vec![b"Nope Font".to_vec(), b"Segoe UI".to_vec()],
        font_size: 12_000,
        weight: 700,
        italic: true,
        line_height: LineHeight::Px(20_000),
        letter_spacing: 1000,
        transform: Transform::Lower,
        text_rendering: TextRendering::Smooth,
        shadow: Some(Shadow { x: 1000, y: 2000, blur: 3000, spread: 4000, color: 0xFF000000 }),
        min_width: 40_000,
        align: Align::Center,
        shift_x: Shift { value: -50_000, pct: true },
        shift_y: px(10_000),
    };
    assert_eq!(c.styles[0], want);
}

#[test]
fn property_forms() {
    for (v, want) in [("3px", [3, 3, 3, 3]), ("1px 2px", [1, 2, 1, 2]), ("1px 2px 3px", [1, 2, 3, 2])] {
        let s = h(&format!("padding: {v}"));
        assert_eq!([s.pad_t, s.pad_r, s.pad_b, s.pad_l], want.map(|x| x * 1000), "{v}");
    }
    let s = h("border: 2px solid #00ff00");
    assert_eq!((s.border_width, s.border_color), (2000, 0xFF00FF00));
    assert_eq!(h("border: none").border_width, 0);
    assert_eq!(h("border: 4px hidden").border_width, 0);
    assert_eq!(h("border: solid").border_width, 3000);
    assert_eq!(h("border: thin dashed").border_width, 1000);
    assert_eq!(h("border: medium dotted").border_width, 3000);
    assert_eq!(h("border: thick double").border_width, 5000);
    // Without a colour the border takes the text colour of that moment.
    assert_eq!(h("color: red; border: 1px groove; color: blue").border_color, 0xFFFF0000);
    assert_eq!(h("border-radius: 2px 3px 4px 5px").radius, 2000);

    let s = h("font: italic 600 10px/15px Arial, sans-serif");
    assert_eq!((s.italic, s.weight, s.font_size, s.line_height), (true, 600, 10_000, LineHeight::Px(15_000)));
    assert_eq!(families(&s), ["Arial", "sans-serif"]);
    let s = h("font-style: italic; line-height: 2; font: 11px Verdana");
    assert_eq!((s.italic, s.weight, s.font_size, s.line_height), (false, 400, 11_000, LineHeight::Normal));
    for v in ["12px/ 1.5 A", "12px / 1.5 A", "normal 12px/150% A", "oblique bolder 12px/1.5 A", "lighter 12px/1.5 A"] {
        let s = h(&format!("font: {v}"));
        assert_eq!((s.font_size, s.line_height, families(&s)), (12_000, LineHeight::Mul(1500), vec!["A".into()]), "{v}");
    }
    assert_eq!(families(&h("font: 12px Segoe   UI,  \"A, (B)\" , ''")), ["Segoe UI", "A, (B)"]);
    assert_eq!(families(&h("font-family: ' Fira ' , Grüße")), ["Fira", "Grüße"]);

    assert_eq!(h("box-shadow: 1px 2px; box-shadow: none").shadow, None);
    let s = h("box-shadow: 0 1px 4px rgba(0,0,0,0.45), 9px 9px red");
    assert_eq!(s.shadow, Some(Shadow { x: 0, y: 1000, blur: 4000, spread: 0, color: 0x73000000 }));
    let s = h("box-shadow: -1px -2px -3px -4px");
    assert_eq!(s.shadow, Some(Shadow { x: -1000, y: -2000, blur: 0, spread: -4000, color: 0x73000000 }));

    let s = h("background: linear-gradient(to bottom, #fff, rgb(0,0,0))");
    assert_eq!((s.background, s.gradient), (0xFFFFFFFF, Some(Gradient { end: 0xFF000000, angle: 180_000 })));
    for (dir, angle) in
        [("to right, ", 90_000), ("to top, ", 0), ("to left, ", 270_000), ("45deg, ", 45_000), ("-1.5DEG, ", -1500), ("", 180_000)]
    {
        let s = h(&format!("background: linear-gradient({dir}red 0%, lime 50%, blue 100%)"));
        assert_eq!((s.background, s.gradient), (0xFFFF0000, Some(Gradient { end: 0xFF0000FF, angle })), "{dir}");
    }
    assert_eq!(h("background: linear-gradient(red, blue); background: red").gradient, None);
    assert_eq!(h("background: linear-gradient(red, blue); background: NONE"), initial());

    assert_eq!(h("transform: translate(6px)").shift_x, px(6000));
    assert_eq!(h("transform: translate(10%, -100%)").shift_y, Shift { value: -100_000, pct: true });
    assert_eq!(h("transform: translate(1px, 2px); transform: none"), initial());
    assert_eq!(h("font-size: 12px; line-height: 1.5").line_height, LineHeight::Mul(1500));
    assert_eq!(h("line-height: 150%").line_height, LineHeight::Mul(1500));
    assert_eq!(h("line-height: 2; line-height: normal").line_height, LineHeight::Normal);
    assert_eq!(h("letter-spacing: -0.5px").letter_spacing, -500);
    assert_eq!(h("letter-spacing: 1px; letter-spacing: normal").letter_spacing, 0);
    assert_eq!(h("min-width: 4px; min-width: auto").min_width, 0);
    assert_eq!(h("min-width: 4px; min-width: none").min_width, 0);
    for (v, a) in [("left", Align::Left), ("start", Align::Left), ("right", Align::Right), ("END", Align::Right)] {
        assert_eq!(h(&format!("text-align: center; text-align: {v}")).align, a);
    }
    for (v, t) in [("none", Transform::None), ("Uppercase", Transform::Upper)] {
        assert_eq!(h(&format!("text-transform: lowercase; text-transform: {v}")).transform, t);
    }
    for (v, t) in [
        ("crisp", TextRendering::Crisp),
        ("auto", TextRendering::Crisp),
        ("gridfit", TextRendering::Smooth),
        ("grayscale", TextRendering::Smooth),
    ] {
        assert_eq!(h(&format!("-talaria-text-rendering: {v}")).text_rendering, t);
    }
    assert!(!h("font-style: italic; font-style: normal").italic);
    assert!(h("font-style: oblique").italic);
    for (v, w) in
        [("normal", 400), ("bold", 700), ("bolder", 700), ("lighter", 300), ("1", 1), ("1000", 1000), ("100.5", 100), ("101.5", 102)]
    {
        assert_eq!(h(&format!("font-weight: {v}")).weight, w, "{v}");
    }
    for (v, o) in [("0", 0), ("1", 1000), ("7", 1000), ("-1", 0), ("45%", 450), ("250%", 1000), (".25", 250), ("+.5", 500)] {
        assert_eq!(h(&format!("opacity: {v}")).opacity, o, "{v}");
    }
}

#[test]
fn numbers_are_exact_and_clamped() {
    for (v, want) in [
        ("1.2345px", 1235),
        ("-1.2345px", -1235),
        ("1.2344999px", 1234),
        ("5.px", 5000),
        (".5px", 500),
        ("9pt", 12_000),
        ("1pt", 1333),
        ("-2pt", -2667),
        ("1 px", 1000),
        ("2PX", 2000),
        ("0", 0),
        ("99999999999999999999px", MILLI_MAX),
        ("-99999999999999999999pt", -MILLI_MAX),
        ("9999pt", MILLI_MAX),
    ] {
        assert_eq!(h(&format!("letter-spacing: {v}")).letter_spacing, want, "{v}");
    }
    for v in ["1e3px", "px", ".px", "1..px", "--1px", "1", "0.0", "infpx", "nanpx", "1,5px", "1em"] {
        assert_eq!(error(&format!(".h {{ letter-spacing: {v} }}")).1, format!("bad letter-spacing '{v}' (use px)"), "{v}");
    }
    assert_eq!(h("font-size: 1000000px").font_size, MILLI_MAX);
}

#[test]
fn cascade() {
    let c = ok(".h.right { background: #00f; } .h { background: #f00; color: #fff; } .h { color: #000; } .h b { opacity: 0.2; } .h.double b { opacity: 0.9; color: yellow }");
    assert_eq!(c.styles[0].background, 0xFFFF0000);
    assert_eq!(c.styles[0].color, 0xFF000000);
    assert_eq!(c.styles[1].background, 0xFF0000FF);
    assert_eq!(c.styles[1].color, 0xFF000000);
    assert_eq!(c.typed.map(|t| t.opacity), [200, 200, 900]);
    assert_eq!(c.typed[0].color, None);
    assert_eq!(c.typed[2].color, Some(0xFFFFFF00));

    let c = ok(".h,\n .H.Right { background: #123456 } .h.double { background: #654321 } .h.right\t B { font-weight: 800; color: red }");
    assert_eq!(c.styles[1].background, 0xFF123456);
    assert_eq!(c.styles[2].background, 0xFF654321);
    assert_eq!(c.typed[1], TypedStyle { color: Some(0xFFFF0000), weight: Some(800), opacity: 1000 });
    assert_eq!(c.typed[0], NO_TYPED);
    // Listing a selector many times is the same as listing it twice.
    let many = format!("{} .h {{ border: 1px; color: blue }}", ".h,".repeat(5000));
    assert_eq!(ok(&many).styles[0].border_color, 0xFF0000FF);

    assert_eq!(ok(".overlay { background: rgba(0,0,0,0.15) }").overlay, 0x26000000);
    assert_eq!(ok(".overlay { background-color: red } .overlay { background: none }").overlay, 0);
    assert_eq!(ok(".overlay { background: red } .overlay { background: blue }").overlay, 0xFF0000FF);
}

#[test]
fn comments_bom_crlf_important() {
    let c = ok(".h { /* a */ background /* b */ : /* c */ #123; /* d } */ color: #fff }");
    assert_eq!((c.styles[0].background, c.styles[0].color), (0xFF112233, 0xFFFFFFFF));
    assert_eq!(ok(".h { color: #fff; }\r\n\r\n.h.right { color: #000 }").styles[1].color, 0xFF000000);
    assert_eq!(ok("\u{FEFF}.h { color: #fff }").styles[0].color, 0xFFFFFFFF);
    assert_eq!(ok(".h { background: #fff !important }").styles[0].background, 0xFFFFFFFF);
    assert_eq!(ok(".h { color: red !IMPORTANT ignored }").styles[0].color, 0xFFFF0000);
    assert_eq!(ok("/**/.h/**/{/**/}/*/ still a comment */").styles[0], initial());
    // ';' inside quotes or parentheses does not end a declaration.
    assert_eq!(families(&h("font-family: \"a;b\", c")), ["a;b", "c"]);
    assert_eq!(error(".h { color: rgb(1;2;3) }").1, "bad colour 'rgb(1;2;3)' for color");
    // Line numbers survive multi-line comments.
    assert_eq!(error("/*\n\n*/ .h {\n color: x }").0, 4);
}

#[test]
fn warnings_are_collected_not_errors() {
    let c = ok(".h { color: #fff; position: absolute; Z-Index: 3 }\n.foo  >\n a { color: red }\n.h b { background: red; font: 12px A }\n.overlay { color: red }");
    let typed = "is not supported for the typed part (only color, opacity, font-weight), ignored (.h b)";
    let want: Vec<(u32, String)> = vec![
        (2, "selector '.foo > a' is not supported, rule ignored".into()),
        (1, "unknown property 'position' ignored (.h)".into()),
        (1, "unknown property 'z-index' ignored (.h)".into()),
        (4, format!("property 'background' {typed}")),
        (4, format!("property 'font' {typed}")),
        (5, "property 'color' is not supported in '.overlay' (only background), ignored".into()),
    ];
    assert_eq!(warnings(&c), want);
    assert_eq!(c.styles[0].color, 0xFFFFFFFF);
    let c = ok(".h.right, .h.double { x: 1 } .h.right b { y: 1 } .h.double b { z: 1 } { a: b }");
    let places: Vec<String> = warnings(&c).into_iter().map(|w| w.1).collect();
    assert_eq!(places[0], "selector '' is not supported, rule ignored");
    assert_eq!(places[1], "unknown property 'x' ignored (.h.right)");
    assert_eq!(places[2], "unknown property 'x' ignored (.h.double)");
    assert!(places[3].ends_with("(.h.right b)") && places[4].ends_with("(.h.double b)"));
    assert_eq!(ok(&".x{}".repeat(5000)).warnings.len(), 1000);
}

#[test]
fn syntax_errors() {
    let cases: &[(&str, u32, &str)] = &[
        (".h {\n  color: #fff;\n", 1, "missing '}' for rule '.h'"),
        ("\n\n.h { font-family: \"}", 3, "missing '}' for rule '.h'"),
        ("\n\n.h color: red; }", 3, "unexpected ';' (expected a selector and '{')"),
        ("a\n}", 2, "unexpected '}' (expected a selector and '{')"),
        ("\n.h \n x ", 2, "expected '{' after selector '.h \n x'"),
        (".h { .x { color: red } }", 1, "nested rules are not supported"),
        ("/* x\n y", 1, "unterminated comment"),
        (".h { color: red }\n\n/*/", 3, "unterminated comment"),
        (".h {\n color\n}", 2, "expected 'property: value' but found 'color'"),
        (".h { : red }", 1, "expected 'property: value' but found ': red'"),
        (".h { a(:) }", 1, "expected 'property: value' but found 'a(:)'"),
        (".h { Color: }", 1, "property 'color' has no value"),
        (".h { color: !important }", 1, "property 'color' has no value"),
    ];
    for &(text, line, msg) in cases {
        assert_eq!(error(text), (line, msg.to_string()), "{text:?}");
    }
    // A broken rule stops the scan, but the rules before it are still checked and the lowest line wins.
    assert_eq!(error(".h { color: x }\n.h {"), (1, "bad colour 'x' for color".into()));
    // Nothing after an unterminated comment is looked at, nor anything before it.
    assert_eq!(error(".h { color: x }\n/*"), (2, "unterminated comment".into()));
}

#[test]
fn value_errors() {
    let cases: &[(&str, &str)] = &[
        ("background: Nonsense", "bad colour 'Nonsense' for background"),
        ("Background-Color: x", "bad colour 'x' for background-color"),
        ("background-color: linear-gradient(red, blue)", "background-color takes a colour, not a gradient"),
        ("background: linear-gradient(red, blue", "bad linear-gradient()"),
        ("background: linear-gradient(xdeg, red, blue)", "bad gradient angle 'xdeg'"),
        (
            "background: linear-gradient(To Top Left, red, blue)",
            "unsupported gradient direction 'to top left' (use an angle, to bottom or to right)",
        ),
        ("background: linear-gradient(90deg, red)", "linear-gradient() needs two colours"),
        ("background: linear-gradient()", "linear-gradient() needs two colours"),
        ("background: linear-gradient(red, nope)", "bad colour in linear-gradient()"),
        ("background: linear-gradient(red, )", "bad colour in linear-gradient()"),
        ("color: #zzz", "bad colour '#zzz' for color"),
        ("opacity: x", "bad opacity 'x'"),
        ("border: 1px solid nocolour", "bad border value 'nocolour' (expected <width>px solid <colour>)"),
        ("border: -1px", "bad border value '-1px' (expected <width>px solid <colour>)"),
        ("border-width: -1px", "bad border-width '-1px' (use px)"),
        ("border-color: 3", "bad colour '3' for border-color"),
        ("border-radius: -1px", "bad border-radius '-1px' (use px)"),
        ("border-radius: 1px 1px 1px 1px 1px", "bad border-radius '1px 1px 1px 1px 1px' (use px)"),
        ("padding: 1px 2px 3px 4px 5px", "padding takes 1 to 4 values"),
        ("padding: 1px -2px", "bad padding value '-2px' (use px)"),
        ("font-family: '', \"\"", "empty font-family"),
        ("font-size: abc", "bad font-size 'abc' (use px or pt)"),
        ("font-size: 0px", "bad font-size '0px' (use px or pt)"),
        ("font-weight: 1001", "bad font-weight '1001'"),
        ("font-weight: 0.5", "bad font-weight '0.5'"),
        ("font-style: slanted", "bad font-style 'slanted'"),
        ("line-height: 0", "bad line-height '0'"),
        ("line-height: -1PX", "bad line-height '-1px'"),
        ("letter-spacing: wide", "bad letter-spacing 'wide' (use px)"),
        ("text-transform: capitalize", "bad text-transform 'capitalize' (none, uppercase, lowercase)"),
        ("-talaria-text-rendering: cleartype", "bad -talaria-text-rendering 'cleartype' (crisp, smooth)"),
        ("box-shadow: inset 1px 1px", "inset shadows are not supported"),
        ("box-shadow: 1px", "box-shadow needs 2 to 4 lengths (x y blur [spread])"),
        ("box-shadow: 1px 1px 1px 1px 1px 1px 1px", "box-shadow needs 2 to 4 lengths (x y blur [spread])"),
        ("box-shadow: 1px 1px red blue", "bad box-shadow value 'blue' (expected x y blur [spread] colour)"),
        ("min-width: -1px", "bad min-width '-1px' (use px)"),
        ("text-align: justify", "bad text-align 'justify'"),
        ("transform: rotate(5deg)", "unsupported transform 'rotate(5deg)' (only translate(x, y))"),
        ("transform: translate()", "bad translate() 'translate()' (px or %)"),
        ("transform: translate(1px, 2)", "bad translate() 'translate(1px, 2)' (px or %)"),
        ("transform: translate(1px,2px,3px)", "bad translate() 'translate(1px,2px,3px)' (px or %)"),
        ("font: 700 Consolas", "bad font shorthand: expected a size like 12px, found 'Consolas'"),
        ("font: 0px A", "bad font shorthand: expected a size like 12px, found '0px'"),
        ("font: italic bold", "bad font shorthand: no size found"),
        ("font: 12px", "bad font shorthand: no font family"),
        ("font: 12px ''", "bad font shorthand: no font family"),
        ("font: 12px/x A", "bad line-height 'x'"),
        ("font: 12px/", "bad line-height ''"),
    ];
    for &(decl, msg) in cases {
        let text = format!(".h {{\n color: red;\n {decl};\n}}");
        assert_eq!(error(&text), (3, msg.to_string()), "{decl}");
        // A rejected declaration leaves the style alone.
        assert_eq!(p(&text).styles[0], Style { color: 0xFFFF0000, ..initial() }, "{decl}");
    }
    for (decl, msg) in
        [("color: x", "bad colour 'x' for color"), ("opacity: x", "bad opacity 'x'"), ("font-weight: x", "bad font-weight 'x'")]
    {
        assert_eq!(error(&format!(".h b {{ {decl} }}")), (1, msg.to_string()));
    }
    assert_eq!(error("\n.overlay { background: Blurple }"), (2, "'.overlay' background must be a colour, got 'Blurple'".into()));
}

#[test]
fn first_error_by_line_wins() {
    let text = ".h {\n color: #fff;\n}\n.h.right {\n background: #zzz;\n}\n.h b {\n opacity: x;\n}";
    assert_eq!(error(text).0, 5);
    // .h is resolved before .h.right although it comes later in the file.
    assert_eq!(error(".h.right { color: x }\n.h { opacity: y }"), (1, "bad colour 'x' for color".into()));
    // Same line: the first one resolved.
    assert_eq!(error(".h.right { color: x } .h { opacity: y }"), (1, "bad opacity 'y'".into()));
}

struct Rng(u64);
impl Rng {
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 % n as u64) as usize
    }
}

fn in_range(c: &Css) {
    let len = |v: i32| (0..=MILLI_MAX).contains(&v);
    for s in &c.styles {
        assert!((0..=1000).contains(&s.opacity) && (1..=1000).contains(&s.weight));
        assert!(s.font_size > 0 && len(s.font_size));
        assert!([s.border_width, s.radius, s.min_width, s.pad_t, s.pad_r, s.pad_b, s.pad_l].into_iter().all(len));
        assert!([s.letter_spacing, s.shift_x.value, s.shift_y.value].into_iter().all(|v| v.unsigned_abs() <= MILLI_MAX as u32));
    }
    for t in &c.typed {
        assert!((0..=1000).contains(&t.opacity) && t.weight.is_none_or(|w| (1..=1000).contains(&w)));
    }
}

#[test]
fn random_input_never_panics() {
    const BITS: &[&str] = &[
        ".h",
        ".right",
        ".double",
        " b",
        ".overlay",
        ",",
        "{",
        "}",
        ":",
        ";",
        " ",
        "\n",
        "/*",
        "*/",
        "\"",
        "'",
        "(",
        ")",
        "/",
        "%",
        "#",
        "-",
        "+",
        ".",
        "0",
        "1",
        "9",
        "99999999999",
        "px",
        "pt",
        "deg",
        "to ",
        "none",
        "normal",
        "bold",
        "italic",
        "inset",
        "solid",
        "red",
        "rgb(",
        "rgba(",
        "linear-gradient(",
        "translate(",
        "!important",
        "color",
        "background",
        "background-color",
        "opacity",
        "border",
        "border-width",
        "border-color",
        "border-radius",
        "padding",
        "font",
        "font-family",
        "font-size",
        "font-weight",
        "font-style",
        "line-height",
        "letter-spacing",
        "text-transform",
        "box-shadow",
        "min-width",
        "text-align",
        "transform",
        "-talaria-text-rendering",
        "é",
        "\u{FEFF}",
        "\t",
    ];
    const HEADS: &[&str] = &[
        "",
        ".h{",
        ".h b{",
        ".overlay{",
        ".h{font:",
        ".h{background:linear-gradient(",
        ".h{transform:translate(",
        ".h{box-shadow:",
        ".h{color:rgb(",
    ];
    let mut r = Rng(0x2545_F491_4F6C_DD1D);
    for round in 0..20_000 {
        let mut s: Vec<u8> = HEADS[r.below(HEADS.len())].as_bytes().to_vec();
        for _ in 0..r.below(30) {
            s.extend_from_slice(BITS[r.below(BITS.len())].as_bytes());
        }
        if round % 2 == 0 {
            s.push(b'}');
        }
        // Now and then an arbitrary byte, or a cut in the middle of anything.
        if round % 5 == 0 && !s.is_empty() {
            let i = r.below(s.len());
            s[i] = r.below(256) as u8;
        }
        if round % 7 == 0 {
            s.truncate(r.below(s.len() + 1));
        }
        in_range(&parse(&s));
    }
}

#[test]
fn grid_defaults() {
    // a hints.css from before the grid gives the same grid as the shipped one
    let theme = include_str!("../themes/hints.css");
    let (new, old) = (ok(theme), ok(theme.split("\n.grid ").next().unwrap()));
    assert!(theme.contains("\n.grid .h "));
    assert_eq!((&new.grid, &new.grid_labels), (&old.grid, &old.grid_labels));
    assert_eq!((new.grid.background, new.grid.border_width, new.grid.border_color), (0x1F000000, 1000, 0x99FF2D20));
    for (label, hint) in new.grid_labels.iter().zip(&new.styles) {
        assert_eq!(*label, Style { font_size: 48_000, ..hint.clone() });
    }
    assert_eq!(ok("").grid_labels[0], Style { font_size: 48_000, ..initial() });
}

#[test]
fn grid_rules() {
    let c = ok(".grid { background: #123456; border: 2px solid #fff } .GRID { border-color: red; border-width: 3px }");
    assert_eq!((c.grid.background, c.grid.border_width, c.grid.border_color), (0xFF123456, 3000, 0xFFFF0000));
    assert_eq!(c.styles[0], initial());
    // '.h', then '.grid .h', then '.h.right', then '.grid .h.right', wherever they stand in the file
    let c = ok(".grid .h.right { opacity: 0.5 } .h.right { color: blue } .grid  .h { color: red; font-size: 40px } .h { color: lime; padding: 1px }");
    let [plain, right, double] = &c.grid_labels;
    assert_eq!((plain.color, plain.font_size, plain.pad_t, plain.opacity), (0xFFFF0000, 40_000, 1000, 1000));
    assert_eq!((right.color, right.font_size, right.opacity), (0xFF0000FF, 40_000, 500));
    assert_eq!(double, plain);
    assert_eq!((c.styles[0].color, c.styles[0].font_size, c.styles[1].opacity), (0xFF00FF00, 12_000, 1000));
    let c = ok(".grid .h, .grid .h.double { font-weight: 700 } .grid .h.double { color: gold }");
    assert_eq!((c.grid_labels[0].weight, c.grid_labels[2].weight, c.grid_labels[2].color), (700, 700, 0xFFFFD700));
}

#[test]
fn grid_problems_are_reported_once() {
    let c = ok(".grid { padding: 1px }\n.h.right { foo: 1 }\n.grid .h { bar: 1 }\n.grid .h.right { baz: 1 }\n.grid b { color: red }");
    let mut seen = warnings(&c);
    seen.sort();
    let want = [
        (1, "property 'padding' is not supported in '.grid' (only background and border), ignored"),
        (2, "unknown property 'foo' ignored (.h.right)"),
        (3, "unknown property 'bar' ignored (.grid .h)"),
        (4, "unknown property 'baz' ignored (.grid .h.right)"),
        (5, "selector '.grid b' is not supported, rule ignored"),
    ];
    assert_eq!(seen, want.map(|(line, text)| (line, text.to_string())));
    assert_eq!(error("\n.grid { border: 1px solid blurple }").0, 2);
    assert_eq!(error("\n\n.grid .h.double { color: blurple }").0, 3);
}
