use talaria_core::config::*;

const DEFAULT_ALPHABET: &[u8] = b"sadfjklewcmpgh";

fn wk(ini: &str, key: &str, value: &str) -> String {
    String::from_utf8(with_key(ini.as_bytes(), key.as_bytes(), value.as_bytes())).unwrap()
}

fn hk(s: &str) -> Option<(u32, u32)> {
    parse_hotkey(s.as_bytes())
}

// font_size is not a setting: unknown keys are skipped
#[test]
fn parse_values() {
    let c = parse(b"; c\r\nhotkey = Ctrl+Shift+F5\r\nalphabet=ASDF\r\nmax_hints=50\r\nfont_size=14\r\n");
    assert_eq!(c.hotkey, b"Ctrl+Shift+F5");
    assert_eq!((c.mods, c.vk), (MOD_CONTROL | MOD_SHIFT, 0x74));
    assert_eq!(c.alphabet, b"asdf");
    assert_eq!(c.max_hints, 50);
    assert!(c.bad_hotkey.is_none());
}

#[test]
fn invalid_values_give_defaults() {
    let d = parse(b"max_hints=-3\r\nfont_size=999\r\nalphabet=a");
    assert_eq!(d.max_hints, 600);
    assert_eq!(d.alphabet, DEFAULT_ALPHABET);
    for bad in ["0", "5000", "99999999999999999999", "1x", "", "+", "1.5"] {
        assert_eq!(parse(format!("max_hints={bad}").as_bytes()).max_hints, 600, "{bad}");
    }
    for (text, n) in [("1", 1), ("4999", 4999), ("+7", 7), ("0050", 50)] {
        assert_eq!(parse(format!("max_hints={text}").as_bytes()).max_hints, n, "{text}");
    }
}

#[test]
fn lines_comments_bom_and_order() {
    let c = parse(b"\xEF\xBB\xBFMAX_Hints=1\n[max_hints=2]\n#max_hints=3\n;max_hints=4\n=5\nnoise\n");
    assert_eq!(c.max_hints, 1);
    assert_eq!(parse(b"max_hints=1\n max_hints\t=\t2 \r\n").max_hints, 2);
    assert_eq!(parse(b"hotkey=Alt+Q\nhotkey=\n").hotkey, b"Alt+Q");
}

#[test]
fn defaults_round_trip() {
    for c in [parse(b""), parse(&default_ini())] {
        assert_eq!(c.hotkey, b"Alt+`");
        assert_eq!((c.mods, c.vk), (MOD_ALT, 0xC0));
        assert_eq!(c.alphabet, DEFAULT_ALPHABET);
        assert_eq!(c.max_hints, 600);
        assert!(!c.persistent && c.restore_cursor && !c.debug && c.exclude.is_empty());
        assert_eq!(c.theme, ThemeSetting::Auto);
        assert!(c.bad_hotkey.is_none());
    }
    let ini = default_ini();
    let text = String::from_utf8(ini.clone()).unwrap();
    assert_eq!(text.matches("\r\n").count(), text.matches('\n').count());
    assert!(text.ends_with("debug=0\r\n"));
    assert_eq!(text.lines().filter(|l| l.starts_with("exclude")).count(), 1, "the example is a comment");
    assert!(parse(&with_key(&ini, b"persistent", b"1")).persistent);
}

#[test]
fn invalid_hotkey_falls_back() {
    let c = parse(b"hotkey = Foo+Q \r\n");
    assert_eq!(c.bad_hotkey.as_deref(), Some(&b"Foo+Q"[..]));
    assert_eq!(c.hotkey, b"Alt+`");
    assert_eq!((c.mods, c.vk), (MOD_ALT, 0xC0));
}

#[test]
fn grid_hotkey() {
    for ini in ["", "hotkey=Ctrl+Q", "grid_hotkey="] {
        let c = parse(ini.as_bytes());
        assert_eq!((c.grid_hotkey.as_slice(), c.grid_mods, c.grid_vk), (&b"Alt+Shift+`"[..], MOD_ALT | MOD_SHIFT, 0xC0), "{ini}");
        assert!(c.bad_grid_hotkey.is_none());
    }
    let c = parse(b"Grid_Hotkey = Win+F9\r\n");
    assert_eq!((c.grid_hotkey.as_slice(), c.grid_mods, c.grid_vk), (&b"Win+F9"[..], MOD_WIN, 0x78));
    assert_eq!((c.hotkey.as_slice(), c.mods, c.vk), (&b"Alt+`"[..], MOD_ALT, 0xC0));
    let c = parse(b"grid_hotkey=Foo+Q\nhotkey=Alt+Q");
    assert_eq!((c.bad_grid_hotkey.as_deref(), c.bad_hotkey.as_deref()), (Some(&b"Foo+Q"[..]), None));
    assert_eq!((c.grid_mods, c.grid_vk, c.vk), (MOD_ALT | MOD_SHIFT, 0xC0, 0x51));
    // the first-run file spells the defaults out
    let ini = String::from_utf8(default_ini()).unwrap();
    assert!(ini.contains("\r\ngrid_hotkey=Alt+Shift+`\r\n"));
    assert_eq!(parse(ini.as_bytes()).grid_hotkey, parse(b"").grid_hotkey);
}

#[test]
fn hotkeys() {
    assert_eq!(hk("Alt+`"), Some((MOD_ALT, 0xC0)));
    assert_eq!(hk("ctrl+shift+F5"), Some((MOD_CONTROL | MOD_SHIFT, 0x74)));
    assert_eq!(hk("Alt+Q"), Some((MOD_ALT, 0x51)));
    assert_eq!(hk("Win+Space"), Some((MOD_WIN, 0x20)));
    assert_eq!(hk(" Control + Alt + 7 "), Some((MOD_CONTROL | MOD_ALT, 0x37)));
    assert_eq!(hk("Alt++"), Some((MOD_ALT, 0xBB)));
    assert_eq!(hk("q"), Some((0, 0x51)));
    for bad in ["", "+", "++", "Alt+", "Foo+Q", "Alt+Nonsense", "+Q", "Alt++Q", "Alt+++", "Q+Alt", "F0", "F25", "Alt+\u{e9}"] {
        assert_eq!(hk(bad), None, "{bad}");
    }
    let named = [
        ("`", 0xC0),
        ("-", 0xBD),
        ("=", 0xBB),
        ("[", 0xDB),
        ("]", 0xDD),
        (";", 0xBA),
        ("'", 0xDE),
        (",", 0xBC),
        (".", 0xBE),
        ("/", 0xBF),
        ("\\", 0xDC),
        ("F1", 0x70),
        ("f24", 0x87),
        ("F", 0x46),
        ("Space", 0x20),
        ("Tab", 0x09),
        ("Enter", 0x0D),
        ("Backtick", 0xC0),
        ("Grave", 0xC0),
        ("Esc", 0x1B),
        ("Escape", 0x1B),
        ("Insert", 0x2D),
        ("Delete", 0x2E),
        ("Home", 0x24),
        ("End", 0x23),
        ("PageUp", 0x21),
        ("PageDown", 0x22),
        ("0", 0x30),
        ("Z", 0x5A),
    ];
    for (name, vk) in named {
        assert_eq!(hk(name), Some((0, vk)), "{name}");
    }
}

#[test]
fn restore_cursor() {
    for on in ["", "restore_cursor=1", "Restore_Cursor = yes", "restore_cursor=maybe", "restore_cursor=0\nrestore_cursor=on"] {
        assert!(parse(on.as_bytes()).restore_cursor, "{on}");
    }
    assert!(!parse(b"restore_cursor=0").restore_cursor);
    let c = parse(&with_key(b"persistent=1\r\n", b"restore_cursor", b"0"));
    assert!(c.persistent && !c.restore_cursor);
}

#[test]
fn theme() {
    use ThemeSetting::{Auto, Dark, Light};
    let cases = [("theme=auto", Auto), ("theme=dark", Dark), ("Theme = LIGHT \r\n", Light), ("theme=Dark", Dark), ("theme=AuTo", Auto)];
    for (ini, want) in cases {
        assert_eq!(parse(ini.as_bytes()).theme, want, "{ini}");
    }
    // an invalid value is skipped, like that of a switch
    for ini in ["", "theme=", "theme=blue", "theme=1", ";theme=light", "hotkey=Alt+Q"] {
        assert_eq!(parse(ini.as_bytes()).theme, Auto, "{ini}");
    }
    assert_eq!(parse(b"theme=light\ntheme=blue").theme, Light);
    assert!(String::from_utf8(default_ini()).unwrap().contains("\r\ntheme=auto\r\n"));
    let ini = with_key(b"theme=light\r\n", b"persistent", b"1");
    assert_eq!(ini, b"theme=light\r\npersistent=1\r\n");
    assert_eq!(parse(&ini).theme, Light);
}

#[test]
fn theme_resolution() {
    use ThemeSetting::{Auto, Dark, Light};
    // the registry value: missing (or unreadable), dark, light, anything else
    for (setting, want) in [(Auto, [Theme::Dark, Theme::Dark, Theme::Light, Theme::Dark]), (Dark, [Theme::Dark; 4]), (Light, [Theme::Light; 4])] {
        assert_eq!([None, Some(0), Some(1), Some(2)].map(|v| resolve_theme(setting, v)), want, "{setting:?}");
    }
}

#[test]
fn debug() {
    for off in ["", "debug=0", "debug=maybe", "debug=1\ndebug=off", "debug=", ";debug=1"] {
        assert!(!parse(off.as_bytes()).debug, "{off}");
    }
    for on in ["debug=1", "Debug = yes", "debug=1\ndebug=maybe"] {
        assert!(parse(on.as_bytes()).debug, "{on}");
    }
}

#[test]
fn exclude() {
    let c = parse(b"restore_cursor=0\r\nExclude = game.exe, Other One.exe \r\ndebug=1\r\n");
    assert_eq!(c.exclude, b"game.exe, Other One.exe");
    assert!(c.debug && !c.restore_cursor && !c.persistent);
    assert_eq!(parse(b"exclude=a.exe\nexclude=b.exe").exclude, b"b.exe", "the last line counts");
    assert!(parse(b"exclude=a.exe\nexclude=").exclude.is_empty());

    for name in ["game.exe", "GAME.EXE", "other one.exe"] {
        assert!(excludes(&c.exclude, name.as_bytes()), "{name}");
    }
    for name in ["", "game", "ame.exe", "game.exe,", "game.exe, Other One.exe", "one.exe", " game.exe"] {
        assert!(!excludes(&c.exclude, name.as_bytes()), "{name}");
    }
    assert!(excludes(b",, \t,A.exe,", b"a.EXE"));
    for list in ["", ",", " , ", "a.exe b.exe", "a.exe;b.exe"] {
        assert!(!excludes(list.as_bytes(), b"") && !excludes(list.as_bytes(), b"a.exe"), "{list}");
    }
    assert!(excludes("\u{17c}.exe".as_bytes(), "\u{17c}.EXE".as_bytes()));
}

#[test]
fn programs_left_alone() {
    let act = |list: &str, programs: &[&str]| may_act(list.as_bytes(), &programs.iter().map(|p| p.as_bytes().to_vec()).collect::<Vec<_>>());
    for list in ["game.exe", "a.exe, GAME.EXE", "game", " Game ,b"] {
        // one listed program is enough, wherever it stands
        for programs in [&["Game"][..], &["shell", "gAME"], &["Game", "shell"], &["x", "Game", "y"]] {
            assert!(!act(list, programs), "{list} {programs:?}");
        }
        assert!(act(list, &["game2", "gam", "shell"]) && act(list, &[]), "{list}");
        assert!(!act(list, &[""]) && !act(list, &["shell", ""]), "{list}: a hidden name counts as listed");
    }
    assert!(act("", &["Game", ""]), "without a list nothing is left alone");
}

#[test]
fn persistent() {
    assert!(!parse(b"hotkey=Alt+Q").persistent);
    for on in ["persistent=1", "Persistent = true", "persistent=on", "persistent=YES"] {
        assert!(parse(on.as_bytes()).persistent, "{on}");
    }
    for off in ["persistent=0", "persistent=nonsense", "persistent=1\npersistent=off", "persistent=no"] {
        assert!(!parse(off.as_bytes()).persistent, "{off}");
    }
    assert!(parse(b"persistent=1\npersistent=maybe").persistent);
}

#[test]
fn with_key_replaces_or_appends_one_line() {
    let orig = "; my comment\r\nhotkey=Alt+Q\r\npersistent=0\r\nmax_hints=50\r\n";
    assert_eq!(wk(orig, "persistent", "1"), "; my comment\r\nhotkey=Alt+Q\r\npersistent=1\r\nmax_hints=50\r\n");
    assert_eq!(wk("hotkey=Alt+Q\r\n", "persistent", "1"), "hotkey=Alt+Q\r\npersistent=1\r\n");
    assert_eq!(wk("hotkey=Alt+Q", "persistent", "1"), "hotkey=Alt+Q\r\npersistent=1\r\n");
    assert_eq!(wk("", "persistent", "0"), "persistent=0\r\n");
    assert_eq!(wk("; persistent=1 is on\nPERSISTENT = 0\n", "persistent", "1"), "; persistent=1 is on\npersistent=1\n");
    assert_eq!(wk("a=1\n", "persistent", "1"), "a=1\npersistent=1\n");
    assert_eq!(wk("persistent=0\na\npersistent=0", "persistent", "1"), "persistent=1\na\npersistent=1");
}

#[test]
fn with_key_keeps_bom() {
    assert_eq!(wk("\u{feff}persistent=0\r\n", "persistent", "1"), "\u{feff}persistent=1\r\n");
    assert_eq!(wk("\u{feff}", "persistent", "1"), "\u{feff}persistent=1\r\n");
    assert_eq!(wk("\u{feff}a=1", "persistent", "1"), "\u{feff}a=1\r\npersistent=1\r\n");
}

#[test]
fn random_inputs() {
    const PIECES: [&[u8]; 32] = [
        b"hotkey",
        b"alphabet",
        b"max_hints",
        b"persistent",
        b"=",
        b"=",
        b"\n",
        b"\n",
        b"\r",
        b" ",
        b"+",
        b"+",
        b";",
        b"#",
        b"[",
        b"Alt",
        b"ctrl",
        b"F",
        b"1",
        b"9",
        b"0",
        b"a",
        b"Q",
        b"`",
        b"yes",
        b"\xEF\xBB\xBF",
        b"\xff",
        b"\0",
        b"space",
        b"exclude",
        b"debug",
        b",",
    ];
    let mut seed: u64 = 0x2545_F491_4F6C_DD1D;
    let mut next = |n: usize| {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        (seed % n as u64) as usize
    };
    for _ in 0..20_000 {
        let mut ini = Vec::new();
        for _ in 0..next(40) {
            if next(10) == 0 {
                ini.push(next(256) as u8);
            } else {
                ini.extend_from_slice(PIECES[next(PIECES.len())]);
            }
        }
        let c = parse(&ini);
        assert!((1..=4999).contains(&c.max_hints));
        assert!(c.vk != 0 && c.mods < 16);
        assert_eq!(parse_hotkey(&c.hotkey), Some((c.mods, c.vk)));
        if let Some((m, v)) = parse_hotkey(&ini) {
            assert!(v != 0 && m < 16);
        }
        let name = &ini[..next(4).min(ini.len())];
        let same = |item: &[u8]| item.trim_ascii().eq_ignore_ascii_case(name);
        // a vertical tab is white space for the parser, but not for trim_ascii
        if !ini.contains(&0x0B) {
            assert_eq!(excludes(&ini, name), !name.is_empty() && ini.split(|&b| b == b',').any(same));
        }
        let once = with_key(&ini, b"persistent", b"1");
        assert!(parse(&once).persistent);
        assert_eq!(with_key(&once, b"persistent", b"1"), once);
        let other = with_key(&ini, b"zzz", b"1");
        assert!(other.starts_with(&ini));
    }
}
