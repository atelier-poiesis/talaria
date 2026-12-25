//! Layered click-through window, GDI glyph masks, UpdateLayeredWindowIndirect.
#![allow(clippy::upper_case_acronyms)] // Win32 type names
use crate::ffi::*;
use crate::store;
use crate::win_ui::{last_error, Canvas, GdiObject, Window};
use core::ffi::c_void;
use core::ptr::null;
use talaria_core::css::Css;
use talaria_core::geom::{contains, intersect, Rect};
use talaria_core::grid;
use talaria_core::input::{Input, Mod};
use talaria_core::menu_paint;
use talaria_core::style::{Style, TextRendering, Transform, TypedStyle};
use talaria_core::view::{self, Glyphs, PAD};

#[repr(C)]
struct LOGFONTW {
    size: [i32; 5],
    flags: [u8; 8],
    face: [u16; 32],
}

#[repr(C)]
struct UPDATELAYEREDWINDOWINFO {
    size: u32,
    dst_dc: HANDLE,
    dst: *const POINT,
    dims: *const SIZE,
    src_dc: HANDLE,
    src: *const POINT,
    key: u32,
    blend: *const [u8; 4],
    flags: u32,
    dirty: *const RECT,
}

type EnumFontProc = unsafe extern "system" fn(*const LOGFONTW, *const c_void, u32, isize) -> i32;

#[link(name = "gdi32", kind = "raw-dylib")]
unsafe extern "system" {
    fn CreateFontW(
        h: i32,
        w: i32,
        escapement: i32,
        orientation: i32,
        weight: i32,
        italic: u32,
        underline: u32,
        strike: u32,
        charset: u32,
        out_precision: u32,
        clip_precision: u32,
        quality: u32,
        pitch: u32,
        face: *const u16,
    ) -> HANDLE;
    fn EnumFontFamiliesExW(dc: HANDLE, lf: *const LOGFONTW, f: EnumFontProc, param: isize, flags: u32) -> i32;
    fn GetTextExtentPoint32W(dc: HANDLE, s: *const u16, n: i32, size: *mut SIZE) -> BOOL;
    fn ExtTextOutW(dc: HANDLE, x: i32, y: i32, options: u32, clip: *const RECT, s: *const u16, n: u32, dx: *const i32) -> BOOL;
    safe fn SetTextColor(dc: HANDLE, c: u32) -> u32;
    safe fn SetBkMode(dc: HANDLE, mode: i32) -> i32;
}

#[link(name = "user32", kind = "raw-dylib")]
unsafe extern "system" {
    fn UpdateLayeredWindowIndirect(h: HWND, info: *const UPDATELAYEREDWINDOWINFO) -> BOOL;
    safe fn ShowWindow(h: HWND, cmd: i32) -> BOOL;
    safe fn SetWindowPos(h: HWND, after: HWND, x: i32, y: i32, w: i32, height: i32, flags: u32) -> BOOL;
    fn DefWindowProcW(h: HWND, msg: u32, w: usize, l: isize) -> isize;
}

// ---- glyphs ----

#[derive(PartialEq, Eq)]
struct GlyphKey {
    families: Vec<Vec<u8>>,
    px: i32,
    bold: bool,
    italic: bool,
    crisp: bool,
    transform: Transform,
}

/// Coverage masks of the label alphabet per font. Kept across activations; replaced as a whole when the CSS or the alphabet changes,
/// because the key does not contain the alphabet. (Another DPI has another pixel size and so its own entry. The grid's letters are
/// another alphabet and need a cache of their own.)
#[derive(Default)]
pub struct GlyphCache(Vec<(GlyphKey, Glyphs)>);

impl GlyphCache {
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// Indices of the glyph sets for a label's open and already typed letters.
    pub fn ensure(&mut self, st: &Style, ty: &TypedStyle, alphabet: &[u8], dpi: u32) -> Option<(usize, usize)> {
        Some((self.plain(st, alphabet, dpi)?, self.set(st, view::typed_bold(st, ty), alphabet, dpi)?))
    }

    pub fn get(&self, i: usize) -> Option<&Glyphs> {
        self.0.get(i).map(|(_, g)| g)
    }

    /// Index of the glyph set for a style's own weight.
    fn plain(&mut self, st: &Style, alphabet: &[u8], dpi: u32) -> Option<usize> {
        self.set(st, st.weight >= 600, alphabet, dpi)
    }

    fn set(&mut self, st: &Style, bold: bool, alphabet: &[u8], dpi: u32) -> Option<usize> {
        const MAX_PX: i32 = 512;
        let key = GlyphKey {
            families: st.families.clone(),
            px: view::font_px(st, dpi).clamp(4, MAX_PX),
            bold,
            italic: st.italic,
            crisp: st.text_rendering == TextRendering::Crisp,
            transform: st.transform,
        };
        if let Some(i) = self.0.iter().position(|(k, _)| *k == key) {
            return Some(i);
        }
        let chars: Vec<u16> = alphabet.iter().map(|&c| view::glyph_char(c, st).into()).collect();
        let Some(g) = rasterise(&key, &chars) else {
            store::error(&format!("glyphs: GDI error {}", last_error()));
            return None;
        };
        self.0.push((key, g));
        Some(self.0.len() - 1)
    }
}

unsafe extern "system" fn on_font(_: *const LOGFONTW, _: *const c_void, kind: u32, found: isize) -> i32 {
    const RASTER_FONTTYPE: u32 = 1;
    if kind & RASTER_FONTTYPE != 0 {
        return 1;
    }
    // SAFETY: `found` is the &mut bool passed by `installed`, which is still waiting for the enumeration.
    unsafe { *(found as *mut bool) = true };
    0
}

fn installed(dc: HANDLE, name: &str) -> bool {
    const DEFAULT_CHARSET: u8 = 1;
    let units = wide(name);
    let mut lf = LOGFONTW { size: [0; 5], flags: [0, 0, 0, DEFAULT_CHARSET, 0, 0, 0, 0], face: [0; 32] };
    let Some(face) = lf.face.get_mut(..units.len()) else { return false };
    face.copy_from_slice(&units);
    let mut found = false;
    // SAFETY: lf and found outlive this synchronous enumeration; on_font writes a bool through the parameter.
    unsafe { EnumFontFamiliesExW(dc, &lf, on_font, &raw mut found as isize, 0) };
    found && units.len() > 1
}

/// CSS family list -> first installed font (generic names mapped to Windows fonts).
fn resolve(dc: HANDLE, families: &[Vec<u8>]) -> String {
    for f in families {
        let name = String::from_utf8_lossy(f);
        let name = name.trim();
        let mapped: &[&str] = match name.to_ascii_lowercase().as_str() {
            "monospace" | "ui-monospace" => &["Consolas", "Cascadia Mono", "Courier New"],
            "sans-serif" | "system-ui" | "ui-sans-serif" => &["Segoe UI", "Arial"],
            "serif" | "ui-serif" => &["Times New Roman"],
            _ => &[name],
        };
        if let Some(hit) = mapped.iter().find(|c| installed(dc, c)) {
            return (*hit).into();
        }
    }
    if installed(dc, "Segoe UI") { "Segoe UI" } else { "Arial" }.into()
}

/// Draws all letters side by side with GDI (hinted, integer advances, grey antialiasing) and reads their coverage back.
/// ClearType cannot be used: the overlay is a per-pixel-alpha surface over an unknown background.
fn rasterise(key: &GlyphKey, chars: &[u16]) -> Option<Glyphs> {
    const DEFAULT_CHARSET: u32 = 1;
    const ANTIALIASED_QUALITY: u32 = 4;
    const TRANSPARENT: i32 = 1;
    const ETO_CLIPPED: u32 = 4;
    const MARGIN: i32 = 2 * PAD as i32;
    let mut probe = Canvas::new(1, 1)?;
    let face = wide(&resolve(probe.dc(), &key.families));
    let weight = if key.bold { 700 } else { 400 };
    // SAFETY: face is NUL-terminated and outlives the call.
    let font = unsafe {
        CreateFontW(-key.px, 0, 0, 0, weight, key.italic.into(), 0, 0, DEFAULT_CHARSET, 0, 0, ANTIALIASED_QUALITY, 0, face.as_ptr())
    };
    if font == 0 {
        return None;
    }
    let font = GdiObject(font);
    let mut cell_h = 1;
    let adv: Vec<i32> = probe.with_font(&font, |dc| {
        let advance = |c: &u16| {
            let mut s = SIZE::default();
            // SAFETY: c points to one UTF-16 unit and s receives the size.
            unsafe { GetTextExtentPoint32W(dc, c, 1, &mut s) };
            cell_h = s.cy.max(cell_h);
            s.cx.max(0)
        };
        chars.iter().map(advance).collect()
    });
    drop(probe);

    let mut strip = Canvas::new(adv.iter().map(|a| a + MARGIN).sum(), cell_h)?;
    strip.with_font(&font, |dc| {
        SetBkMode(dc, TRANSPARENT);
        SetTextColor(dc, 0x00FF_FFFF);
        let mut left = 0;
        for (c, a) in chars.iter().zip(&adv) {
            let cell = RECT { left, top: 0, right: left + a + MARGIN, bottom: cell_h };
            // SAFETY: cell and the one-unit string outlive the call; no advance array is passed.
            unsafe { ExtTextOutW(dc, left + PAD as i32, 0, ETO_CLIPPED, &cell, c, 1, null()) };
            left = cell.right;
        }
    });

    let width = strip.w();
    let px = strip.px();
    let mut left = 0;
    let masks = adv.iter().map(|a| {
        let cell = left..left + (a + MARGIN) as usize;
        left = cell.end;
        px.chunks_exact(width).flat_map(|row| row.get(cell.clone()).unwrap_or_default()).map(|&p| coverage(p, key.crisp)).collect()
    });
    let masks = masks.collect();
    Some(Glyphs { cell_h, adv, masks })
}

/// Glyphs of the printable ASCII characters in one font, for the menu.
pub fn text_glyphs(family: &[u8], px: i32, bold: bool) -> Option<Glyphs> {
    let key = GlyphKey { families: vec![family.to_vec()], px, bold, italic: false, crisp: false, transform: Transform::None };
    let chars: Vec<u16> = (menu_paint::FIRST_CHAR..=menu_paint::LAST_CHAR).map(u16::from).collect();
    rasterise(&key, &chars)
}

/// White-on-black pixel -> coverage. Crisp adds a mild contrast curve around 50% (factor 1.4): sharper edges, same stem positions.
fn coverage(p: u32, crisp: bool) -> u8 {
    let grey = ((p & 255) + (p >> 8 & 255) + (p >> 16 & 255)) / 3;
    if crisp {
        ((grey * 14 + 5) / 10).saturating_sub(51).min(255) as u8
    } else {
        grey as u8
    }
}

// ---- overlay ----

pub fn mod_index(m: Mod) -> usize {
    match m {
        Mod::None => 0,
        Mod::Right => 1,
        Mod::Double => 2,
    }
}

fn union(a: Rect, b: Rect) -> Rect {
    Rect { l: a.l.min(b.l), t: a.t.min(b.t), r: a.r.max(b.r), b: a.b.max(b.b) }
}
fn grow(a: Rect, by: i32) -> Rect {
    Rect { l: a.l - by, t: a.t - by, r: a.r + by, b: a.b + by }
}
fn is_empty(a: Rect) -> bool {
    a.r <= a.l || a.b <= a.t
}

/// How far a label's paint can reach beyond its box, in device px.
fn overhang(st: &Style, g: &Glyphs, box_h: i32, dpi: u32) -> i32 {
    let px = |milli: i64| (milli.abs() * i64::from(dpi) / 96_000 + 1).min(20_000) as i32;
    let shadow = st.shadow.map_or(0, |s| px(i64::from(s.x.abs().max(s.y.abs())) + i64::from(s.blur) + i64::from(s.spread.max(0))));
    let text = PAD as i32 + px(st.letter_spacing.into()) + (g.cell_h - box_h).max(0);
    shadow.max(text) + 2
}

/// The part of `r` inside `at`, relative to the corner of `at`.
fn local(r: &Rect, at: &Rect) -> Rect {
    let c = intersect(r, at);
    Rect { l: c.l - at.l, t: c.t - at.t, r: c.r - at.l, b: c.b - at.t }
}

/// What the grid shows at the moment, in screen coordinates.
#[derive(Clone, Copy)]
pub struct GridView {
    pub monitor: Rect,
    pub dpi: u32,
    pub area: Rect,
    pub kind: Mod,
}

/// Paints the grid on a canvas of its monitor. Returns how far it can reach beyond the area; None = there are no glyphs.
pub fn paint_grid(canvas: &mut Canvas, v: &GridView, css: &Css, cache: &mut GlyphCache) -> Option<i32> {
    let st = css.grid_labels.get(mod_index(v.kind))?;
    let mut over = view::grid_line(&css.grid, v.dpi);
    let mut labels = None;
    if let Some(dpi) = view::grid_label_dpi(st, &v.area, v.dpi) {
        let i = cache.plain(st, &grid::LETTERS, dpi)?;
        let g = cache.get(i)?;
        over = over.max(overhang(st, g, 0, dpi));
        labels = Some((g, dpi));
    }
    let (w, h) = (canvas.w(), canvas.h());
    view::paint_grid(canvas.px(), w, h, v.monitor.l, v.monitor.t, &v.area, &css.grid, v.dpi, st, labels);
    Some(over)
}

/// The labels of one activation, or the grid (which has no elements and boxes, and whose area is the monitor).
struct Scene {
    /// The target's visible part, in screen coordinates.
    area: Rect,
    elems: Vec<Rect>,
    dpi: u32,
    /// Label boxes per modifier state; independent of what was typed, so labels never jump.
    boxes: [Option<Vec<Rect>>; 3],
    /// The bitmap and its place on the screen.
    canvas: Option<(Canvas, Rect)>,
    /// What the last paint may have touched (screen coordinates).
    painted: Vec<Rect>,
}

/// Borderless, click-through, never-activating, per-pixel-alpha topmost window. It exists all the time but is hidden and 1x1
/// between activations; the bitmap lives only while hints are up.
pub struct Overlay {
    win: Window,
    /// False in the smoke test: everything happens except showing the window.
    show: bool,
    shown: bool,
    scene: Option<Scene>,
}

/// For windows that only show a bitmap.
pub unsafe extern "system" fn overlay_proc(h: HWND, msg: u32, w: usize, l: isize) -> isize {
    const WM_DPICHANGED: u32 = 0x2E0;
    if msg == WM_DPICHANGED {
        return 0; // size and place are always given in device pixels
    }
    // SAFETY: plain forwarding of the arguments the system passed.
    unsafe { DefWindowProcW(h, msg, w, l) }
}

impl Overlay {
    pub fn new(show: bool) -> Option<Overlay> {
        const TOPMOST: u32 = 8;
        const TRANSPARENT: u32 = 0x20;
        const TOOLWINDOW: u32 = 0x80;
        const LAYERED: u32 = 0x8_0000;
        const NOACTIVATE: u32 = 0x0800_0000;
        let win = Window::create("TalariaOverlay", overlay_proc, TOPMOST | TRANSPARENT | TOOLWINDOW | LAYERED | NOACTIVATE)?;
        let o = Overlay { win, show, shown: false, scene: None };
        o.release_surface();
        Some(o)
    }

    pub fn hwnd(&self) -> HWND {
        self.win.hwnd()
    }

    pub fn open(&mut self, area: Rect, elems: Vec<Rect>, dpi: u32) {
        self.scene = Some(Scene { area, elems, dpi, boxes: [None, None, None], canvas: None, painted: Vec::new() });
    }

    /// The CSS changed: lay out again on the next redraw.
    pub fn restyle(&mut self) {
        if let Some(s) = &mut self.scene {
            s.boxes = [None, None, None];
        }
    }

    /// Paints what still matches and shows the window. False = the hints cannot be displayed.
    pub fn redraw(&mut self, input: &Input, css: &Css, cache: &mut GlyphCache) -> bool {
        self.present(|scene| scene.paint(input, css, cache))
    }

    /// The same for the grid.
    pub fn redraw_grid(&mut self, v: &GridView, css: &Css, cache: &mut GlyphCache) -> bool {
        self.present(|scene| scene.paint_grid(v, css, cache))
    }

    /// `paint` returns the changed part of the bitmap, like `Scene::paint`.
    fn present(&mut self, paint: impl FnOnce(&mut Scene) -> Option<Option<Rect>>) -> bool {
        const HWND_TOPMOST: HWND = -1;
        const NOSIZE: u32 = 1;
        const NOMOVE: u32 = 2;
        const NOACTIVATE: u32 = 0x10;
        const SHOWWINDOW: u32 = 0x40;
        let Some(scene) = &mut self.scene else { return false };
        let Some(dirty) = paint(scene) else {
            store::error(&format!("overlay: no bitmap or glyphs (error {})", last_error()));
            return false;
        };
        let Some((canvas, at)) = &scene.canvas else { return false };
        if !update(&self.win, canvas, *at, dirty) {
            store::error(&format!("UpdateLayeredWindow failed: {}", last_error()));
            return false;
        }
        if self.show && !self.shown {
            self.shown = true;
            SetWindowPos(self.win.hwnd(), HWND_TOPMOST, 0, 0, 0, 0, NOSIZE | NOMOVE | NOACTIVATE | SHOWWINDOW);
        }
        true
    }

    pub fn close(&mut self) {
        const SW_HIDE: i32 = 0;
        if self.shown {
            ShowWindow(self.win.hwnd(), SW_HIDE);
            self.shown = false;
        }
        if self.scene.take().is_some() {
            self.release_surface();
        }
    }

    /// The window manager keeps its own copy of a layered window's content; shrink that to one transparent pixel.
    fn release_surface(&self) {
        if let Some(c) = Canvas::new(1, 1) {
            update(&self.win, &c, Rect { l: 0, t: 0, r: 1, b: 1 }, None);
        }
    }

    /// The bitmap as (width, height, pixels), or None when there is none (smoke test).
    pub fn bitmap(&mut self) -> Option<(usize, usize, &[u32])> {
        let (c, _) = self.scene.as_mut()?.canvas.as_mut()?;
        Some((c.w(), c.h(), c.px()))
    }
}

/// Hands the bitmap to the window manager; `dirty` = the changed part in bitmap coordinates, None = all of it.
pub fn update(win: &Window, canvas: &Canvas, at: Rect, dirty: Option<Rect>) -> bool {
    update_faded(win, canvas, at, dirty, 255)
}

/// The same with an opacity for the whole window, on top of the bitmap's own.
pub fn update_faded(win: &Window, canvas: &Canvas, at: Rect, dirty: Option<Rect>, alpha: u8) -> bool {
    const ULW_ALPHA: u32 = 2;
    let dst = POINT { x: at.l, y: at.t };
    let dims = SIZE { cx: canvas.w() as i32, cy: canvas.h() as i32 };
    let src = POINT::default();
    let blend: [u8; 4] = [0, 0, alpha, 1]; // AC_SRC_OVER, whole-window alpha, AC_SRC_ALPHA
    let dirty = dirty.map(|r| RECT { left: r.l, top: r.t, right: r.r, bottom: r.b });
    let info = UPDATELAYEREDWINDOWINFO {
        size: size_of::<UPDATELAYEREDWINDOWINFO>() as u32,
        dst_dc: 0,
        dst: &dst,
        dims: &dims,
        src_dc: canvas.dc(),
        src: &src,
        key: 0,
        blend: &blend,
        flags: ULW_ALPHA,
        dirty: dirty.as_ref().map_or(null(), |r| r),
    };
    // SAFETY: every pointer in info refers to a local that outlives the call.
    unsafe { UpdateLayeredWindowIndirect(win.hwnd(), &info) != 0 }
}

impl Scene {
    /// Repaints the bitmap; returns the changed part in bitmap coordinates (Some(None) = everything).
    fn paint(&mut self, input: &Input, css: &Css, cache: &mut GlyphCache) -> Option<Option<Rect>> {
        let m = mod_index(input.modifier());
        let (st, ty) = (css.styles.get(m)?, css.typed.get(m)?);
        let (g, g_typed) = cache.ensure(st, ty, input.labels().alphabet(), self.dpi)?;
        let (g, g_typed) = (cache.get(g)?, cache.get(g_typed)?);
        let boxes = self.boxes.get_mut(m)?.get_or_insert_with(|| view::layout(&self.elems, input.labels(), st, g, self.dpi, self.area));
        let over = overhang(st, g, boxes.first().map_or(0, |b| b.b - b.t), self.dpi);

        // A dimmed overlay needs the whole area, otherwise the labels' bounding box is enough.
        let dimmed = css.overlay >> 24 != 0;
        let mut need = self.area;
        if !dimmed {
            if let Some(all) = boxes.iter().copied().reduce(union) {
                need = intersect(&grow(all, over), &self.area);
            }
        }
        if is_empty(need) {
            return None;
        }
        let mut fresh = false;
        if !self.canvas.as_ref().is_some_and(|(_, at)| contains(at, &need)) {
            let at = self.canvas.take().map_or(need, |(_, old)| union(old, need));
            self.canvas = Some((Canvas::new(at.r - at.l, at.b - at.t)?, at));
            self.painted.clear();
            fresh = true;
        }
        let (canvas, at) = self.canvas.as_mut()?;
        let (at, w, h) = (*at, canvas.w(), canvas.h());

        let px = canvas.px();
        let mut dirty: Option<Rect> = None;
        let mut touch = |r: Rect| dirty = Some(dirty.map_or(r, |d| union(d, r)));
        for r in self.painted.drain(..).map(|r| local(&r, &at)).filter(|r| !is_empty(*r)) {
            if !dimmed {
                clear(px, w, r); // a dimmed background overwrites everything anyway
            }
            touch(r);
        }
        view::paint(px, w, h, at.l, at.t, boxes, input, st, ty, g, g_typed, self.dpi, css.overlay);
        let (from, to) = input.matching();
        self.painted.extend(boxes.get(from..to).unwrap_or_default().iter().map(|b| grow(*b, over)));
        self.painted.iter().map(|r| local(r, &at)).filter(|r| !is_empty(*r)).for_each(touch);
        if dimmed {
            self.painted.clear();
            self.painted.push(at); // the next paint starts from an empty bitmap
        }
        Some(if fresh || dimmed { None } else { dirty.or(Some(Rect { l: 0, t: 0, r: 1, b: 1 })) })
    }

    /// The same for the grid; its bitmap always covers the whole monitor.
    fn paint_grid(&mut self, v: &GridView, css: &Css, cache: &mut GlyphCache) -> Option<Option<Rect>> {
        if self.area != v.monitor || self.canvas.is_none() {
            let at = v.monitor;
            self.canvas = Some((Canvas::new(at.r - at.l, at.b - at.t)?, at));
            self.area = at;
            self.painted.clear();
        }
        let (canvas, at) = self.canvas.as_mut()?;
        let w = canvas.w();
        let mut dirty = None;
        for r in self.painted.drain(..).map(|r| local(&r, at)) {
            clear(canvas.px(), w, r);
            dirty = Some(r);
        }
        let over = paint_grid(canvas, v, css, cache)?;
        let painted = grow(v.area, over);
        self.painted.push(painted);
        Some(dirty.map(|d| union(d, local(&painted, at))))
    }
}

fn clear(px: &mut [u32], w: usize, r: Rect) {
    let (l, right) = (r.l.max(0) as usize, r.r.max(0) as usize);
    for y in r.t.max(0) as usize..r.b.max(0) as usize {
        if let Some(row) = px.get_mut(y * w + l..y * w + right) {
            row.fill(0);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use talaria_core::css;

    #[test]
    fn contrast_curve() {
        for i in 0..=255u32 {
            let want = (((f64::from(i) / 255.0 - 0.5) * 1.4 + 0.5) * 255.0).round().clamp(0.0, 255.0);
            assert_eq!(f64::from(coverage(i * 0x01_0101, true)), want, "coverage {i}");
            assert_eq!(u32::from(coverage(i * 0x01_0101, false)), i);
        }
    }

    #[test]
    fn families_resolve_to_installed_fonts() {
        let c = Canvas::new(1, 1).unwrap();
        let pick = |names: &[&str]| resolve(c.dc(), &names.iter().map(|n| n.as_bytes().to_vec()).collect::<Vec<_>>());
        assert_eq!(pick(&["No Such Font", " consolas ", "Arial"]), "consolas");
        assert_eq!(pick(&["Monospace"]), "Consolas");
        assert_eq!(pick(&["", "a family name that is far longer than GDI's 31 characters", "serif"]), "Times New Roman");
        assert_eq!(pick(&[]), "Segoe UI");
    }

    /// Repaints clear only what was painted before, so every redraw must equal a paint on a fresh bitmap.
    #[test]
    fn redraws_leave_nothing_behind() {
        let css = |extra: &str| {
            let text = format!(
                ".h {{ background: #ffee88; color: #302505; font: 700 13px Consolas; padding: 2px 5px; letter-spacing: 2px; {extra} }}
                 .h.right {{ padding: 4px 12px; font-size: 22px; box-shadow: -9px 7px 11px 3px #f00; }} .h b {{ opacity: 0.4; font-weight: 400; }}"
            );
            let css = talaria_core::css::parse(text.as_bytes());
            assert!(css.error.is_none() && css.warnings.is_empty());
            css
        };
        let sheets = [css(""), css("box-shadow: 14px -10px 9px 6px #00f8;"), css("line-height: 6px; border: 3px solid #0008;")];
        let mut dimmed = css("");
        dimmed.overlay = 0x4000_0000;
        let area = Rect { l: -300, t: 40, r: 500, b: 640 };
        let elems: Vec<Rect> =
            (0..60).map(|i| Rect { l: -300 + i % 10 * 78, t: 40 + i / 10 * 110, r: -240 + i % 10 * 78, b: 60 + i / 10 * 110 }).collect();
        for dpi in [96, 144] {
            let scene = || Scene { area, elems: elems.clone(), dpi, boxes: [None, None, None], canvas: None, painted: Vec::new() };
            let mut cache = GlyphCache::default();
            let mut input = Input::new(talaria_core::labels::Labels::new(60, b"sadfjklewcmpgh"), false, false, false, false);
            let mut kept = scene();
            const SHIFT: u32 = 0xA0;
            let steps =
                [(0, None), (0, Some((0x53, true))), (0, Some((SHIFT, true))), (1, None), (1, Some((SHIFT, false))), (2, Some((8, true)))];
            for (n, (sheet, key)) in steps.into_iter().chain([(3, None), (1, Some((0x41, true))), (0, Some((8, true)))]).enumerate() {
                if let Some((vk, down)) = key {
                    input.on_key(vk, down);
                }
                let css = sheets.get(sheet).unwrap_or(&dimmed);
                kept.boxes = [None, None, None];
                kept.paint(&input, css, &mut cache).unwrap();
                let mut fresh = scene();
                fresh.paint(&input, css, &mut cache).unwrap();
                let grid = |s: &mut Scene| {
                    let (c, at) = s.canvas.as_mut().unwrap();
                    let w = c.w();
                    let mut all = vec![0u32; 800 * 600];
                    for (i, &p) in c.px().iter().enumerate() {
                        all[(at.t as usize - 40 + i / w) * 800 + (at.l + 300) as usize + i % w] = p;
                    }
                    all
                };
                let (a, b) = (grid(&mut kept), grid(&mut fresh));
                assert!(b.iter().any(|&p| p != 0));
                assert_eq!(a.iter().zip(&b).filter(|(x, y)| x != y).count(), 0, "step {n} at {dpi} dpi");
            }
        }
    }

    /// Zooming in and out, Shift and another monitor: every redraw must equal a paint on a fresh bitmap.
    #[test]
    fn grid_redraws_leave_nothing_behind() {
        let shadow = ".grid { border: 3px solid #f008; } .grid .h { box-shadow: 9px 5px 7px 4px #00f8; } .h.right { color: #00f; }";
        let css = [css::parse(b""), css::parse(shadow.as_bytes())];
        let monitors = [Rect { l: -800, t: -100, r: 0, b: 500 }, Rect { l: 0, t: 0, r: 640, b: 480 }];
        let mods = talaria_core::input::Mods { lshift: false, rshift: false, lctrl: false, rctrl: false };
        for css in &css {
            let mut grid = grid::Grid::new(monitors.to_vec(), -5, 0, 0, mods).unwrap();
            let scene =
                || Scene { area: monitors[0], elems: Vec::new(), dpi: 96, boxes: [None, None, None], canvas: None, painted: Vec::new() };
            let (mut kept, mut cache, mut full) = (scene(), GlyphCache::default(), 0);
            const SHIFT: u32 = 0xA0;
            for (n, vk) in [0, 0x55, 0x4B, 0xBE, 0x4C, 0x4C, 8, 8, SHIFT, 8, 0x4B, 9, 0x4F, 9].into_iter().enumerate() {
                if vk != 0 {
                    grid.on_key(vk, false, true);
                    grid.on_key(vk, false, vk == SHIFT);
                }
                let i = grid.monitor();
                let v = GridView { monitor: monitors[i], dpi: 96 + 48 * i as u32, area: grid.area(), kind: grid.modifier() };
                let dirty = kept.paint_grid(&v, css, &mut cache).unwrap();
                full += u32::from(dirty.is_none());
                let mut fresh = scene();
                fresh.paint_grid(&v, css, &mut cache).unwrap();
                let pixels = |s: &mut Scene| s.canvas.as_mut().unwrap().0.px().to_vec();
                let (a, b) = (pixels(&mut kept), pixels(&mut fresh));
                assert!(b.iter().any(|&p| p != 0));
                assert!(a == b, "step {n}");
            }
            assert_eq!(full, 3, "only a new monitor needs a whole new picture");
        }
    }
}
