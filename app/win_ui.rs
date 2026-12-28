//! Owned Win32 UI objects: every handle here is released in Drop.
#![allow(clippy::upper_case_acronyms)] // Win32 type names
use crate::ffi::*;
use core::ffi::c_void;
use core::marker::PhantomData;
use core::ptr::{null, null_mut, NonNull};
use talaria_core::config::Theme;

pub type WndProc = unsafe extern "system" fn(HWND, u32, usize, isize) -> isize;
pub type HookProc = unsafe extern "system" fn(i32, usize, isize) -> isize;
type WinEventProc = unsafe extern "system" fn(isize, u32, HWND, i32, i32, u32, u32);

#[repr(C)]
struct WNDCLASSW {
    style: u32,
    proc: WndProc,
    cls_extra: i32,
    wnd_extra: i32,
    instance: HANDLE,
    icon: HANDLE,
    cursor: HANDLE,
    background: HANDLE,
    menu_name: *const u16,
    class_name: *const u16,
}

#[repr(C)]
struct BITMAPINFOHEADER {
    size: u32,
    width: i32,
    height: i32,
    planes: u16,
    bit_count: u16,
    compression: u32,
    size_image: u32,
    x_ppm: i32,
    y_ppm: i32,
    clr_used: u32,
    clr_important: u32,
}

#[link(name = "user32", kind = "raw-dylib")]
unsafe extern "system" {
    fn RegisterClassW(c: *const WNDCLASSW) -> u16;
    fn CreateWindowExW(
        ex: u32,
        class: *const u16,
        title: *const u16,
        style: u32,
        x: i32,
        y: i32,
        w: i32,
        h: i32,
        parent: HWND,
        menu: HANDLE,
        instance: HANDLE,
        param: *const c_void,
    ) -> HWND;
    safe fn DestroyWindow(h: HWND) -> BOOL;
    fn SetWindowsHookExW(id: i32, f: HookProc, module: HANDLE, thread: u32) -> isize;
    safe fn UnhookWindowsHookEx(h: isize) -> BOOL;
    fn SetWinEventHook(min: u32, max: u32, module: HANDLE, f: WinEventProc, pid: u32, thread: u32, flags: u32) -> isize;
    safe fn UnhookWinEvent(h: isize) -> BOOL;
    fn LoadImageW(instance: HANDLE, name: *const u16, kind: u32, w: i32, h: i32, flags: u32) -> HANDLE;
    fn LoadIconW(instance: HANDLE, name: *const u16) -> HANDLE;
    safe fn DestroyIcon(h: HANDLE) -> BOOL;
    safe fn DrawIconEx(dc: HANDLE, x: i32, y: i32, icon: HANDLE, w: i32, h: i32, step: u32, brush: HANDLE, flags: u32) -> BOOL;
    safe fn GetSystemMetrics(i: i32) -> i32;
    safe fn PostMessageW(h: HWND, msg: u32, w: usize, l: isize) -> BOOL;
}

#[link(name = "gdi32", kind = "raw-dylib")]
unsafe extern "system" {
    safe fn CreateCompatibleDC(dc: HANDLE) -> HANDLE;
    safe fn DeleteDC(dc: HANDLE) -> BOOL;
    safe fn SelectObject(dc: HANDLE, obj: HANDLE) -> HANDLE;
    safe fn DeleteObject(obj: HANDLE) -> BOOL;
    safe fn GdiFlush() -> BOOL;
    fn CreateDIBSection(
        dc: HANDLE,
        bi: *const BITMAPINFOHEADER,
        usage: u32,
        bits: *mut *mut c_void,
        section: HANDLE,
        offset: u32,
    ) -> HANDLE;
}

#[link(name = "kernel32", kind = "raw-dylib")]
unsafe extern "system" {
    fn GetModuleHandleW(name: *const u16) -> HANDLE;
    safe fn GetLastError() -> u32;
    safe fn CloseHandle(h: HANDLE) -> BOOL;
}

pub fn last_error() -> u32 {
    GetLastError()
}

pub fn metric(i: i32) -> i32 {
    GetSystemMetrics(i)
}

pub fn post(h: HWND, msg: u32, w: usize, l: isize) -> bool {
    PostMessageW(h, msg, w, l) != 0
}

pub fn instance() -> HANDLE {
    // SAFETY: a null name asks for the exe's own module; nothing is dereferenced.
    unsafe { GetModuleHandleW(null()) }
}

/// A kernel handle closed on drop.
pub struct Handle(pub HANDLE);
impl Drop for Handle {
    fn drop(&mut self) {
        CloseHandle(self.0);
    }
}

/// A window of this process; must be dropped on the thread that created it (hence not Send).
pub struct Window(HWND, PhantomData<*const ()>);

impl Window {
    /// Creates a hidden top-level popup window of size 0 (registering its class first).
    pub fn create(class: &str, proc: WndProc, ex_style: u32) -> Option<Window> {
        const WS_POPUP: u32 = 0x8000_0000;
        let name = wide(class);
        let wc = WNDCLASSW {
            style: 0,
            proc,
            cls_extra: 0,
            wnd_extra: 0,
            instance: instance(),
            icon: 0,
            cursor: 0,
            background: 0,
            menu_name: null(),
            class_name: name.as_ptr(),
        };
        // SAFETY: wc and name are valid for both calls; a repeated registration just fails and the existing class is used.
        let h = unsafe {
            RegisterClassW(&wc);
            CreateWindowExW(ex_style, name.as_ptr(), name.as_ptr(), WS_POPUP, 0, 0, 0, 0, 0, 0, wc.instance, null())
        };
        (h != 0).then_some(Window(h, PhantomData))
    }
    pub fn hwnd(&self) -> HWND {
        self.0
    }
}

impl Drop for Window {
    fn drop(&mut self) {
        DestroyWindow(self.0);
    }
}

/// Low-level keyboard or mouse hook on the calling thread's message loop.
pub struct Hook(isize);

impl Hook {
    pub const KEYBOARD: i32 = 13;
    pub const MOUSE: i32 = 14;
    pub fn install(id: i32, f: HookProc) -> Option<Hook> {
        // SAFETY: f is a static function with the documented signature and stays loaded as long as the process lives.
        let h = unsafe { SetWindowsHookExW(id, f, instance(), 0) };
        (h != 0).then_some(Hook(h))
    }
}

impl Drop for Hook {
    fn drop(&mut self) {
        UnhookWindowsHookEx(self.0);
    }
}

/// Foreground-change notifications, delivered through the calling thread's message loop.
pub struct ForegroundHook(isize);

impl ForegroundHook {
    pub fn install(f: WinEventProc) -> Option<ForegroundHook> {
        const EVENT_SYSTEM_FOREGROUND: u32 = 3;
        // SAFETY: out-of-context hook, so f runs in this process only; it is a static function with the documented signature.
        let h = unsafe { SetWinEventHook(EVENT_SYSTEM_FOREGROUND, EVENT_SYSTEM_FOREGROUND, 0, f, 0, 0, 0) };
        (h != 0).then_some(ForegroundHook(h))
    }
}

impl Drop for ForegroundHook {
    fn drop(&mut self) {
        UnhookWinEvent(self.0);
    }
}

/// The app icon: icon group 1 of the exe (dark tile, also the exe's file icon) or group 2 (light tile).
pub struct Icon {
    pub h: HANDLE,
    owned: bool,
}

impl Icon {
    /// The app icon as a square of `side` pixels.
    pub fn logo(side: i32, theme: Theme) -> Option<Icon> {
        Icon::load(side, side, theme)
    }

    fn load(w: i32, h: i32, theme: Theme) -> Option<Icon> {
        let group = match theme {
            Theme::Dark => 1,
            Theme::Light => 2,
        };
        const IMAGE_ICON: u32 = 1;
        // SAFETY: a resource id passed as a MAKEINTRESOURCE pointer, which is never dereferenced.
        let h = unsafe { LoadImageW(instance(), core::ptr::without_provenance(group), IMAGE_ICON, w, h, 0) };
        (h != 0).then_some(Icon { h, owned: true })
    }

    /// At the small-icon size, or the shared system default.
    pub fn small(theme: Theme) -> Icon {
        const SM_CXSMICON: i32 = 49;
        const SM_CYSMICON: i32 = 50;
        const IDI_APPLICATION: usize = 32512;
        Icon::load(metric(SM_CXSMICON), metric(SM_CYSMICON), theme).unwrap_or_else(|| {
            // SAFETY: a predefined icon id, which is never dereferenced.
            Icon { h: unsafe { LoadIconW(0, core::ptr::without_provenance(IDI_APPLICATION)) }, owned: false }
        })
    }
}

impl Drop for Icon {
    fn drop(&mut self) {
        if self.owned {
            DestroyIcon(self.h);
        }
    }
}

/// A GDI object (font) deleted on drop; it must not be selected into a DC any more by then.
pub struct GdiObject(pub HANDLE);
impl Drop for GdiObject {
    fn drop(&mut self) {
        DeleteObject(self.0);
    }
}

/// Memory DC with a zero-filled top-down 32 bpp bitmap selected into it.
pub struct Canvas {
    dc: HANDLE,
    bmp: HANDLE,
    old: HANDLE,
    bits: NonNull<u32>,
    w: usize,
    h: usize,
}

impl Canvas {
    pub fn new(w: i32, h: i32) -> Option<Canvas> {
        if !(1..=32767).contains(&w) || !(1..=32767).contains(&h) {
            return None;
        }
        let dc = CreateCompatibleDC(0);
        if dc == 0 {
            return None;
        }
        let bi = BITMAPINFOHEADER {
            size: size_of::<BITMAPINFOHEADER>() as u32,
            width: w,
            height: -h,
            planes: 1,
            bit_count: 32,
            compression: 0,
            size_image: 0,
            x_ppm: 0,
            y_ppm: 0,
            clr_used: 0,
            clr_important: 0,
        };
        let mut bits: *mut c_void = null_mut();
        // SAFETY: bi and bits outlive the call; for 32 bpp BI_RGB no colour table follows the header.
        let bmp = unsafe { CreateDIBSection(dc, &bi, 0, &mut bits, 0, 0) };
        match NonNull::new(bits.cast::<u32>()) {
            Some(bits) if bmp != 0 => Some(Canvas { dc, bmp, old: SelectObject(dc, bmp), bits, w: w as usize, h: h as usize }),
            _ => {
                DeleteDC(dc);
                None
            }
        }
    }
    pub fn dc(&self) -> HANDLE {
        self.dc
    }
    pub fn w(&self) -> usize {
        self.w
    }
    pub fn h(&self) -> usize {
        self.h
    }
    /// The pixels, row by row from the top (premultiplied ARGB).
    pub fn px(&mut self) -> &mut [u32] {
        GdiFlush();
        // SAFETY: the DIB section owns w*h zero-initialised 32-bit pixels until Drop, and GDI has finished drawing into them.
        unsafe { core::slice::from_raw_parts_mut(self.bits.as_ptr(), self.w * self.h) }
    }
    /// Draws the icon over the whole canvas; on an empty one the result is premultiplied.
    pub fn draw_icon(&mut self, icon: &Icon) -> bool {
        const DI_NORMAL: u32 = 3;
        DrawIconEx(self.dc, 0, 0, icon.h, self.w as i32, self.h as i32, 0, 0, DI_NORMAL) != 0
    }
    /// Runs `f` with a font selected into the DC.
    pub fn with_font<R>(&mut self, font: &GdiObject, f: impl FnOnce(HANDLE) -> R) -> R {
        let old = SelectObject(self.dc, font.0);
        let r = f(self.dc);
        SelectObject(self.dc, old);
        r
    }
}

impl Drop for Canvas {
    fn drop(&mut self) {
        SelectObject(self.dc, self.old);
        DeleteObject(self.bmp);
        DeleteDC(self.dc);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Both icon groups are in the resources, and they differ: dark tile and light tile.
    #[test]
    fn icons_of_both_themes() {
        for side in [16, 32] {
            let picture = |theme| {
                let mut c = Canvas::new(side, side).unwrap();
                assert!(c.draw_icon(&Icon::logo(side, theme).unwrap()));
                c.px().to_vec()
            };
            let (dark, light) = (picture(Theme::Dark), picture(Theme::Light));
            // a point of the tile below the figure
            let at = (side * (side * 7 / 8) + side / 2) as usize;
            let red = |px: &[u32]| px[at] >> 16 & 255;
            assert!(red(&dark) < 0x60 && red(&light) > 0xC0, "{side}: {:#x} {:#x}", dark[at], light[at]);
        }
    }
}
