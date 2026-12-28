//! --render, --render-menu and --benchdraw (nothing is shown on screen).
use crate::ffi::*;
use crate::overlay::{self, mod_index, GlyphCache, GridView};
use crate::win_ui::{last_error, Canvas};
use crate::{collect, menu_ui, png, store, uia, win};
use std::fmt::Write as _;
use std::io::Write;
use std::path::Path;
use std::time::Instant;
use talaria_core::config::Theme;
use talaria_core::css::{self, Css};
use talaria_core::geom::Rect;
use talaria_core::grid::Grid;
use talaria_core::input::{Input, Mod, Mods};
use talaria_core::labels::{Labels, MAX_COUNT};
use talaria_core::view;

#[link(name = "user32", kind = "raw-dylib")]
unsafe extern "system" {
    safe fn PrintWindow(h: HWND, dc: HANDLE, flags: u32) -> BOOL;
}

/// (exit code, message)
type Failure = (i32, String);

fn say(text: &str) {
    let _ = writeln!(std::io::stdout(), "{text}");
}

fn option<'a>(args: &'a [String], name: &str) -> Option<&'a str> {
    let at = args.iter().position(|a| a == name)?;
    args.get(at + 1).map(String::as_str)
}

fn ms(since: Instant) -> f64 {
    since.elapsed().as_secs_f64() * 1000.0
}

pub fn run(args: &[String]) -> i32 {
    let result = match (args.first().map(String::as_str), args.get(1).map(String::as_str)) {
        (Some("--render"), Some("--grid")) => render_grid(args),
        (Some("--render"), _) => render(args),
        (Some("--render-menu"), _) => render_menu(args),
        _ => bench_draw(args),
    };
    match result {
        Ok(()) => 0,
        Err((code, text)) => {
            say(&text);
            code
        }
    }
}

fn write_png(path: &str, px: &[u32], w: usize) -> Result<(), Failure> {
    std::fs::write(path, png::encode(px, w)).map_err(|e| (3, format!("error: {path}: {e}")))
}

/// --css file if given, else the CSS embedded in the exe; never the user's file.
fn test_css(args: &[String]) -> Result<Css, Failure> {
    let Some(path) = option(args, "--css") else { return Ok(store::default_css()) };
    let text = store::read_text(Path::new(path)).map_err(|e| (3, format!("error: {path}: {e}")))?;
    let css = css::parse(&text);
    for w in &css.warnings {
        say(&format!("css warning: {}", store::css_msg(w)));
    }
    match &css.error {
        Some(e) => Err((2, format!("css error: {path}: {}", store::css_msg(e)))),
        None => Ok(css),
    }
}

fn option_mod(args: &[String]) -> Mod {
    match option(args, "--mod").map(str::to_ascii_lowercase).as_deref() {
        Some("shift" | "right") => Mod::Right,
        Some("ctrl" | "double") => Mod::Double,
        _ => Mod::None,
    }
}

/// Light left half, dark right half.
fn backdrop(w: usize, h: usize) -> Vec<u32> {
    (0..w * h).map(|i| if i % w < w / 2 { 0xF0_F0F0 } else { 0x18_181C }).collect()
}

/// Everything needed to paint one set of labels, with the keyboard state given by --mod and --typed.
struct Labelled<'a> {
    css: &'a Css,
    rects: Vec<Rect>,
    input: Input,
    dpi: u32,
    area: Rect,
}

impl<'a> Labelled<'a> {
    fn new(args: &[String], css: &'a Css, rects: Vec<Rect>, alphabet: &[u8], dpi: u32, area: Rect) -> Self {
        let kind = option_mod(args);
        let mut input = Input::new(Labels::new(rects.len(), alphabet), kind == Mod::Right, false, kind == Mod::Double, false);
        for c in option(args, "--typed").unwrap_or_default().bytes().filter(u8::is_ascii_alphanumeric) {
            let vk = c.to_ascii_uppercase().into();
            input.on_key(vk, true);
            input.on_key(vk, false);
        }
        Labelled { css, rects, input, dpi, area }
    }

    /// The overlay's work on a bitmap of the whole area: (bitmap, layout ms, total ms).
    fn paint(&self, cache: &mut GlyphCache) -> Result<(Canvas, f64, f64), Failure> {
        let failed = || (3, format!("error: no bitmap or glyphs (error {})", last_error()));
        let t0 = Instant::now();
        let m = mod_index(self.input.modifier());
        let (st, ty) = (&self.css.styles[m], &self.css.typed[m]);
        let (g, g_typed) = cache.ensure(st, ty, self.input.labels().alphabet(), self.dpi).ok_or_else(failed)?;
        let (g, g_typed) = cache.get(g).zip(cache.get(g_typed)).ok_or_else(failed)?;
        let boxes = view::layout(&self.rects, self.input.labels(), st, g, self.dpi, self.area);
        let mut canvas = Canvas::new(self.area.r - self.area.l, self.area.b - self.area.t).ok_or_else(failed)?;
        let layout = ms(t0);
        let (w, h) = (canvas.w(), canvas.h());
        view::paint(canvas.px(), w, h, self.area.l, self.area.t, &boxes, &self.input, st, ty, g, g_typed, self.dpi, self.css.overlay);
        Ok((canvas, layout, ms(t0)))
    }
}

/// Source-over of the premultiplied overlay onto an opaque picture, with the overlay's top-left at (x, y).
fn composite(dst: &mut [u32], dst_w: usize, over: &mut Canvas, x: i32, y: i32) {
    let w = over.w();
    for (row, src) in over.px().chunks_exact(w).enumerate() {
        let Ok(top) = usize::try_from(y + row as i32) else { continue };
        let Some(line) = dst.chunks_exact_mut(dst_w.max(1)).nth(top) else { return };
        for (col, &s) in src.iter().enumerate() {
            let Some(d) = usize::try_from(x + col as i32).ok().and_then(|c| line.get_mut(c)) else { continue };
            let keep = 255 - (s >> 24);
            let channel = |shift: u32| ((s >> shift & 255) + ((*d >> shift & 255) * keep + 127) / 255).min(255) << shift;
            *d = 0xFF00_0000 | channel(16) | channel(8) | channel(0);
        }
    }
}

/// --render <window> --out <png>: a PrintWindow capture with the labels exactly as the overlay paints them.
fn render(args: &[String]) -> Result<(), Failure> {
    const PW_RENDERFULLCONTENT: u32 = 2;
    let out = option(args, "--out").ok_or((2, "--render needs --out <png>".to_string()))?;
    let css = test_css(args)?;
    let spec = args.get(1).filter(|a| !a.starts_with("--"));
    let spec = spec.ok_or((4, "missing target (hwnd-hex | process-name | title:text)".to_string()))?;
    let h = win::find(spec).ok_or_else(|| (4, format!("no matching visible window for '{spec}'")))?;
    let cfg = store::load_config();
    uia::enter_mta();
    let t0 = Instant::now();
    let found = collect::collect(h, cfg.max_hints);
    let collected = ms(t0);
    if let Some(e) = &found.error {
        say(&format!("collect: {e}"));
    }

    let t0 = Instant::now();
    let wr = win::window_rect(h);
    let mut picture = Canvas::new(wr.r - wr.l, wr.b - wr.t).ok_or((6, "error: the window has no usable size".to_string()))?;
    if PrintWindow(h, picture.dc(), PW_RENDERFULLCONTENT) == 0 {
        picture.px().fill(0x80_8080);
    }
    let rects: Vec<Rect> = found.hints.iter().map(|e| e.rect).collect();
    let count = rects.len();
    let labels = Labelled::new(args, &css, rects, &cfg.alphabet, win::dpi(h), found.visible);
    let mut cache = GlyphCache::default();
    let (_, layout_cold, cold) = labels.paint(&mut cache)?;
    let (mut overlay, layout_warm, warm) = labels.paint(&mut cache)?;
    say(&format!(
        "overlay-equivalent layout+draw ({}x{}, {count} hints, mod={:?}): cold {cold:.1} ms (layout {layout_cold:.1}), warm {warm:.1} ms (layout {layout_warm:.1})",
        overlay.w(),
        overlay.h(),
        labels.input.modifier()
    ));
    let w = picture.w();
    composite(picture.px(), w, &mut overlay, found.visible.l - wr.l, found.visible.t - wr.t);
    write_png(out, picture.px(), w)?;
    let laps: String = found.laps.iter().map(|(name, ms)| format!("{name}={ms:.1}ms ")).collect();
    say(&format!("render: {count} hints; collect {laps}total={collected:.1}ms; render={:.1}ms -> {out}", ms(t0)));
    Ok(())
}

/// --render --grid --out <png>: the grid on an empty 1920x1080 monitor after typing the cells in --typed. Needs no window.
fn render_grid(args: &[String]) -> Result<(), Failure> {
    let failed = || (3, format!("error: no bitmap or glyphs (error {})", last_error()));
    const MONITOR: Rect = Rect { l: 0, t: 0, r: 1920, b: 1080 };
    let out = option(args, "--out").ok_or((2, "--render needs --out <png>".to_string()))?;
    let dpi = option(args, "--dpi").and_then(|v| v.parse().ok()).unwrap_or(96);
    let css = test_css(args)?;
    let mods = Mods { lshift: false, rshift: false, lctrl: false, rctrl: false };
    let mut grid = Grid::new(vec![MONITOR], 0, 0, 0, mods).ok_or_else(failed)?;
    for c in option(args, "--typed").unwrap_or_default().bytes() {
        let vk = match c {
            b',' => 0xBC,
            b'.' => 0xBE,
            c => c.to_ascii_uppercase().into(),
        };
        grid.on_key(vk, false, true);
        grid.on_key(vk, false, false);
    }
    let v = GridView { monitor: MONITOR, dpi, area: grid.area(), kind: option_mod(args) };
    let mut canvas = Canvas::new(MONITOR.r, MONITOR.b).ok_or_else(failed)?;
    let mut cache = GlyphCache::default();
    let t0 = Instant::now();
    overlay::paint_grid(&mut canvas, &v, &css, &mut cache).ok_or_else(failed)?;
    let w = canvas.w();
    let painted = ms(t0);
    let mut picture = backdrop(w, canvas.h());
    composite(&mut picture, w, &mut canvas, 0, 0);
    write_png(out, &picture, w)?;
    let (a, (x, y)) = (v.area, grid.target());
    say(&format!("grid: area {}x{} at {},{}, click at {x},{y}; paint {painted:.1} ms -> {out}", a.r - a.l, a.b - a.t, a.l, a.t));
    Ok(())
}

/// --render-menu <folder> [--dpi N] [--theme dark|light]: the tray menu over grey, as PNGs: plain, with a hovered row, with a row selected by keyboard.
/// The check marks are sample values; the hotkey is that of the config.
fn render_menu(args: &[String]) -> Result<(), Failure> {
    let dir = args.get(1).filter(|a| !a.starts_with("--")).ok_or((2, "--render-menu needs a folder".to_string()))?;
    let dpi: u32 = option(args, "--dpi").and_then(|v| v.parse().ok()).unwrap_or(96);
    let theme = match option(args, "--theme").map(str::to_ascii_lowercase).as_deref() {
        None | Some("dark") => Theme::Dark,
        Some("light") => Theme::Light,
        Some(other) => return Err((2, format!("--theme is dark or light, not '{other}'"))),
    };
    let hotkey = String::from_utf8_lossy(&store::load_config().hotkey).into_owned();
    let entries = menu_ui::items(false, true, false, true, &hotkey);
    let failed = || (3, format!("error: no bitmap or glyphs (error {})", last_error()));
    let mut menu = menu_ui::Picture::new(&entries, dpi, theme).ok_or_else(failed)?;
    std::fs::create_dir_all(dir).map_err(|e| (3, format!("error: {dir}: {e}")))?;
    let row = |menu: &menu_ui::Picture, id| menu.items.iter().position(|e| e.id == id);
    let shots =
        [("normal", None, false), ("hover", row(&menu, menu_ui::PERSISTENT), false), ("keyboard", row(&menu, menu_ui::CONFIG), true)];
    for (name, sel, keyboard) in shots {
        menu.paint(sel, keyboard);
        let w = menu.canvas.w();
        let mut picture = vec![0x9A_A0A6; w * menu.canvas.h()];
        composite(&mut picture, w, &mut menu.canvas, 0, 0);
        let path = Path::new(dir).join(format!("menu-{dpi}-{name}.png")).to_string_lossy().into_owned();
        write_png(&path, &picture, w)?;
        say(&path);
    }
    Ok(())
}

/// --benchdraw [count]: layout + paint of synthetic labels on a 1920x1080 canvas; --png writes them over light and dark halves.
fn bench_draw(args: &[String]) -> Result<(), Failure> {
    const AREA: Rect = Rect { l: 0, t: 0, r: 1920, b: 1080 };
    let n = args.get(1).and_then(|a| a.parse().ok()).filter(|n| (1..=MAX_COUNT).contains(n)).unwrap_or(150);
    let css = test_css(args)?;
    let at = |i: i32| Rect { l: 20 + i % 6 * 300, t: 30 + i / 6 * 26, r: 270 + i % 6 * 300, b: 52 + i / 6 * 26 };
    let labels = Labelled::new(args, &css, (0..n as i32).map(at).collect(), b"", 96, AREA);
    let mut cache = GlyphCache::default();
    let mut text = format!("{n} labels, 1920x1080 canvas");
    for run in 0..6 {
        let (_, layout, total) = labels.paint(&mut cache)?;
        let name = if run == 0 { "cold" } else { "warm" };
        let _ = write!(text, "\n{name}: layout+bitmap {layout:.2} ms, paint {:.2} ms, total {total:.2} ms", total - layout);
    }
    say(&text);
    if let Some(out) = option(args, "--out") {
        std::fs::write(out, text + "\n").map_err(|e| (3, format!("error: {out}: {e}")))?;
    }
    if let Some(png) = option(args, "--png") {
        let (mut overlay, ..) = labels.paint(&mut cache)?;
        let w = overlay.w();
        let mut picture = backdrop(w, overlay.h());
        composite(&mut picture, w, &mut overlay, 0, 0);
        write_png(png, &picture, w)?;
    }
    Ok(())
}
