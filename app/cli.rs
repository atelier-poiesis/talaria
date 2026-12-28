//! --list, --dump, --bench, --click, --help.
use crate::collect::{collect, Collected};
use crate::ffi::*;
use crate::uia::{self, ElemRef};
use crate::{act, store, win};
use std::io::Write;
use std::time::Duration;
use talaria_core::config::Config;
use talaria_core::geom::Rect;
use talaria_core::hints::{Elem, EXPAND, INVOKE, SELECT, TOGGLE};
use talaria_core::input::Mod;
use talaria_core::labels::Labels;

const HELP: &str = "\
Talaria: keyboard hints for every window. Without arguments it runs in the tray and registers the hotkeys.\r
  --list                                         visible windows: handle, process, class, size, title\r
  --dump <target> [--out <file>] [--repeat N]    the hints of a window as JSON\r
  --bench <target> [--out <file>] [--repeat N]   collection time per phase\r
  --click <target> [--name <text>] [--type <control type>] [--kind left|right|double]   LIVE: clicks the first match\r
  --render <target> --out <png> [--css <file>] [--mod shift|ctrl] [--typed <prefix>]\r
  --render --grid --out <png> [--css <file>] [--mod shift|ctrl] [--typed <cells>] [--dpi N]   the grid on an empty monitor\r
  --render-menu <folder> [--dpi <n>] [--theme dark|light]   pictures of the tray menu\r
  --benchdraw [count] [--css <file>] [--png <file> [--typed <prefix>] [--mod shift|ctrl]]\r
<target> = window handle in hex | process name | title:<part of the title>";

/// Control type names, from id 50000 on.
const KINDS: [&str; 39] = [
    "Button",
    "Calendar",
    "CheckBox",
    "ComboBox",
    "Edit",
    "Hyperlink",
    "Image",
    "ListItem",
    "List",
    "Menu",
    "MenuBar",
    "MenuItem",
    "ProgressBar",
    "RadioButton",
    "ScrollBar",
    "Slider",
    "Spinner",
    "StatusBar",
    "Tab",
    "TabItem",
    "Text",
    "ToolBar",
    "ToolTip",
    "Tree",
    "TreeItem",
    "Custom",
    "Group",
    "Thumb",
    "DataGrid",
    "DataItem",
    "Document",
    "SplitButton",
    "Window",
    "Pane",
    "Header",
    "HeaderItem",
    "Table",
    "TitleBar",
    "Separator",
];

#[link(name = "user32", kind = "raw-dylib")]
unsafe extern "system" {
    safe fn SetForegroundWindow(h: HWND) -> BOOL;
    safe fn keybd_event(vk: u8, scan: u8, flags: u32, extra: usize);
}

/// Exit codes: 0 done, 2 bad arguments, 3 cannot write --out, 4 no such window, 5 nothing collected or found, 6 target not in front.
pub fn run(args: &[String]) -> i32 {
    let mode = args.first().map_or("", String::as_str);
    let target = args.get(1).map(String::as_str).filter(|a| !a.starts_with("--"));
    let out = value(args, "--out");
    let on_target = |f: &dyn Fn(HWND) -> i32| match target {
        None => fail(4, "missing target (hwnd-hex | process-name | title:text)", out),
        Some(t) => match win::find(t) {
            None => fail(4, &format!("no matching visible window for '{t}'"), out),
            Some(h) => {
                uia::enter_mta();
                f(h)
            }
        },
    };
    match mode {
        "--list" => emit(&list(), out),
        "--dump" => on_target(&|h| dump(h, out, repeat(args, 1, 50))),
        "--bench" => on_target(&|h| bench(h, out, repeat(args, 6, 100))),
        "--click" => on_target(&|h| click(h, args)),
        "--help" | "-h" | "/?" => emit(HELP, out),
        _ => fail(2, &format!("unknown argument: {mode}"), out),
    }
}

fn value<'a>(args: &'a [String], name: &str) -> Option<&'a str> {
    let at = args.iter().position(|a| a == name)?;
    args.get(at + 1).map(String::as_str)
}

/// --repeat N if it is within 1..=max.
fn repeat(args: &[String], default: usize, max: usize) -> usize {
    value(args, "--repeat").and_then(|v| v.parse().ok()).filter(|n| (1..=max).contains(n)).unwrap_or(default)
}

fn print(text: &str) {
    let mut stdout = std::io::stdout().lock();
    // nobody left to tell when stdout is closed
    let _ = write!(stdout, "{text}\r\n").and_then(|()| stdout.flush());
}

fn save(text: &str, file: &str) -> i32 {
    match std::fs::write(file, format!("{text}\r\n")) {
        Ok(()) => 0,
        Err(e) => {
            print(&format!("error: {file}: {e}"));
            3
        }
    }
}

/// To stdout, and to the --out file if there is one.
fn emit(text: &str, out: Option<&str>) -> i32 {
    print(text);
    out.map_or(0, |file| save(text, file))
}

fn fail(code: i32, message: &str, out: Option<&str>) -> i32 {
    emit(message, out);
    code
}

/// The user's settings if there are any; never creates the file.
fn settings() -> Config {
    store::load_config()
}

fn size(r: Rect) -> String {
    format!("{}x{}", r.r - r.l, r.b - r.t)
}

fn place(r: Rect) -> String {
    format!("{},{},{}", r.l, r.t, size(r))
}

fn list() -> String {
    let line = |(h, r): (HWND, Rect)| {
        format!("0x{h:X}\t{}\t{}\t{}\t{}", win::process_name(win::pid(h)), win::class_name(h), size(r), win::title(h))
    };
    win::visible_windows().into_iter().map(line).collect::<Vec<_>>().join("\r\n")
}

fn kind_name(kind: u32) -> String {
    let known = kind.checked_sub(50000).and_then(|i| KINDS.get(i as usize));
    known.map_or_else(|| format!("Unknown{kind}"), |k| k.to_string())
}

/// A JSON string literal.
fn json(s: &str) -> String {
    let mut o = String::with_capacity(s.len() + 2);
    o.push('"');
    for c in s.chars() {
        match c {
            '"' => o.push_str("\\\""),
            '\\' => o.push_str("\\\\"),
            '\n' => o.push_str("\\n"),
            '\r' => o.push_str("\\r"),
            '\t' => o.push_str("\\t"),
            c if c < ' ' => o.push_str(&format!("\\u{:04x}", c as u32)),
            c => o.push(c),
        }
    }
    o.push('"');
    o
}

fn total(c: &Collected) -> f64 {
    c.laps.iter().map(|l| l.1).sum()
}

/// The hints and how long the phases took. The output of two builds for the same window can be compared line by line.
fn dump(h: HWND, out: Option<&str>, repeat: usize) -> i32 {
    let settings = settings();
    let mut c = collect(h, settings.max_hints);
    let mut runs = vec![format!("{:.1}", total(&c))];
    for _ in 1..repeat {
        c = collect(h, settings.max_hints);
        runs.push(format!("{:.1}", total(&c)));
    }
    let labels = Labels::new(c.hints.len(), &settings.alphabet);
    let label = |i: usize| -> String {
        (0..labels.len()).filter_map(|pos| labels.alphabet().get(labels.digit(i, pos))).map(|&b| char::from(b)).collect()
    };
    // optional check of the live elements: their clickable points
    let points = std::env::var_os("TALARIA_DUMP_CLICK").is_some_and(|v| v == "1");
    let point = |i: usize, r: Option<&ElemRef>| {
        if !points || i >= 12 {
            return String::new(); // the live call is slow (several ms)
        }
        r.and_then(ElemRef::clickable_point).map_or("none".to_string(), |(x, y)| format!("{x},{y}"))
    };
    let hint = |(i, (e, r)): (usize, (&Elem, &Option<ElemRef>))| {
        let r = r.as_ref();
        let pats: String =
            [(INVOKE, 'I'), (TOGGLE, 'T'), (SELECT, 'S'), (EXPAND, 'E')].iter().filter(|p| e.pats & p.0 != 0).map(|p| p.1).collect();
        format!(
            "    {{\"label\": {}, \"type\": {}, \"name\": {}, \"rect\": {}, \"patterns\": {}, \"clickpoint\": {}, \"focusable\": {}}}",
            json(&label(i)),
            json(&kind_name(e.kind)),
            json(&r.map(ElemRef::name).unwrap_or_default()),
            json(&place(e.rect)),
            json(&pats),
            json(&point(i, r)),
            e.focusable
        )
    };
    let hints: Vec<String> = c.hints.iter().zip(&c.refs).enumerate().map(hint).collect();
    let laps: String = c.laps.iter().map(|(phase, ms)| format!("{}: {ms:.1}, ", json(phase))).collect();
    let fields = [
        ("hwnd", json(&format!("0x{h:X}"))),
        ("process", json(&win::process_name(win::pid(h)))),
        ("class", json(&win::class_name(h))),
        ("title", json(&win::title(h))),
        ("window_rect", json(&place(win::window_rect(h)))),
        ("visible_rect", json(&place(c.visible))),
        ("error", json(c.error.as_deref().unwrap_or_default())),
        ("raw_elements_returned", c.raw_count.to_string()),
        ("count", c.hints.len().to_string()),
        ("attempts", c.attempts.to_string()),
        ("timings_ms", format!("{{{laps}\"total\": {:.1}}}", total(&c))),
        ("runs_total_ms", format!("[{}]", runs.join(", "))),
        ("hints", format!("[\n{}\n  ]", hints.join(",\n"))),
    ];
    let text = format!("{{\n{}\n}}", fields.map(|(k, v)| format!("  \"{k}\": {v}")).join(",\n"));
    let written = match out {
        None => emit(&text, None),
        Some(file) => {
            let laps: String = c.laps.iter().map(|(phase, ms)| format!("{phase}={ms:.1}ms ")).collect();
            print(&format!("dump: {} hints, {laps}total={:.1}ms", c.hints.len(), total(&c)));
            save(&text, file)
        }
    };
    if c.error.is_some() {
        5
    } else {
        written
    }
}

/// The first run is cold (it loads the UIA client), the rest are warm.
fn bench(h: HWND, out: Option<&str>, repeat: usize) -> i32 {
    const PHASES: [&str; 6] = ["window", "wake", "uia", "panels", "filter", "TOTAL"];
    let max = settings().max_hints;
    let mut rows: Vec<[f64; 6]> = Vec::with_capacity(repeat);
    let mut summary = String::new();
    for _ in 0..repeat {
        let c = collect(h, max);
        let mut row = [0.0, 0.0, 0.0, 0.0, 0.0, total(&c)];
        for (phase, ms) in &c.laps {
            let column = match *phase {
                "window" => 0,
                "wake" => 1,
                "panels" => 3,
                "filter+labels" => 4,
                _ => 2, // the attempts and the waits between them
            };
            row[column] += ms;
        }
        rows.push(row);
        summary =
            format!("raw={} hints={} attempts={} error={}", c.raw_count, c.hints.len(), c.attempts, c.error.as_deref().unwrap_or("-"));
    }
    let line = |name: &str, row: &[f64; 6]| format!("{name:<7}{}", row.map(|ms| format!("{ms:>9.1}")).concat());
    let mut lines = vec![
        format!("bench {} [{}] {}", win::process_name(win::pid(h)), win::class_name(h), win::title(h)),
        format!("{summary} (last run; times in ms)"),
        format!("{:<7}{}", "run", PHASES.map(|p| format!("{p:>9}")).concat()),
    ];
    for (i, row) in rows.iter().enumerate() {
        lines.push(line(&if i == 0 { "cold".to_string() } else { format!("w{i}") }, row));
    }
    if let Some(warm) = rows.get(1..).filter(|w| !w.is_empty()) {
        let median = |column: usize| {
            let mut v: Vec<f64> = warm.iter().filter_map(|row| row.get(column).copied()).collect();
            v.sort_by(f64::total_cmp);
            v.get(v.len() / 2).copied().unwrap_or_default()
        };
        lines.push(line("median", &[0, 1, 2, 3, 4, 5].map(median)));
    }
    emit(&lines.join("\r\n"), out)
}

/// LIVE (moves the mouse and clicks): acts on the first hint whose name contains --name.
fn click(h: HWND, args: &[String]) -> i32 {
    let name = value(args, "--name").unwrap_or_default().to_lowercase();
    let kind = match value(args, "--kind").map(str::to_lowercase).as_deref() {
        Some("right") => Mod::Right,
        Some("double") => Mod::Double,
        _ => Mod::None,
    };
    const VK_MENU: u8 = 0x12;
    const KEYEVENTF_KEYUP: u32 = 2;
    // Bring the target to the front as a user would have it; the Alt tap lifts the foreground lock.
    keybd_event(VK_MENU, 0, 0, 0);
    keybd_event(VK_MENU, 0, KEYEVENTF_KEYUP, 0);
    SetForegroundWindow(h);
    std::thread::sleep(Duration::from_millis(400));
    if win::foreground() != h {
        return fail(6, "could not bring the target to the front", None);
    }
    let c = collect(h, settings().max_hints);
    let wanted = value(args, "--type");
    for (hint, live) in c.hints.iter().zip(&c.refs) {
        let kind_text = kind_name(hint.kind);
        if wanted.is_some_and(|w| !w.eq_ignore_ascii_case(&kind_text)) {
            continue;
        }
        let live = live.as_ref();
        let label = live.map(ElemRef::name).unwrap_or_default();
        if label.to_lowercase().contains(&name) {
            print(&format!("target: {kind_text} '{label}' rect={}", place(hint.rect)));
            let done = act::perform(hint, live, kind, &act::Guard::default());
            print(&format!("act: via {} sent={} blocked={}", done.via, done.sent, done.blocked));
            act::finish_cursor(true, &act::Guard::default());
            return 0;
        }
    }
    fail(5, &format!("no hint named like '{name}' ({} hints)", c.hints.len()), None)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn json_strings() {
        assert_eq!(json("a\"\\\n\r\t\u{1}ż"), "\"a\\\"\\\\\\n\\r\\t\\u0001ż\"");
    }

    #[test]
    fn arguments() {
        let args: Vec<String> = ["--dump", "x", "--repeat", "7", "--out"].map(String::from).to_vec();
        assert_eq!((repeat(&args, 1, 50), repeat(&args, 1, 5)), (7, 1));
        assert_eq!((value(&args, "--out"), value(&args, "--name")), (None, None));
    }

    #[test]
    fn kinds() {
        assert_eq!([50000, 50038, 50039, 0].map(kind_name), ["Button", "Separator", "Unknown50039", "Unknown0"]);
    }
}
