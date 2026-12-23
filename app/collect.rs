//! One activation's element collection (runs on a worker thread that joined the MTA).
use crate::ffi::*;
use crate::uia::{self, ElemRef};
use crate::{panels, win};
use std::time::{Duration, Instant};
use talaria_core::geom::Rect;
use talaria_core::hints::{self, Elem};

const WM_GETOBJECT: u32 = 0x3D;
const SMTO_ABORTIFHUNG: u32 = 2;
/// UiaRootObjectId and OBJID_CLIENT: either tells Chromium that an accessibility client is present.
const OBJECT_IDS: [isize; 2] = [-25, -4];
/// Fewer elements than this in a Chromium window means its accessibility tree is not built yet.
const SPARSE: usize = 5;
const RETRY_GAP: Duration = Duration::from_millis(150);
/// One lap name per attempt.
const ATTEMPTS: [&str; 4] = ["uia1", "uia2", "uia3", "uia4"];

#[link(name = "user32", kind = "raw-dylib")]
unsafe extern "system" {
    fn SendMessageTimeoutW(h: HWND, msg: u32, w: usize, l: isize, flags: u32, timeout_ms: u32, result: *mut usize) -> isize;
}

pub struct Collected {
    pub hints: Vec<Elem>,
    /// Same order as `hints`; None = found in a picture, there is no live element.
    pub refs: Vec<Option<ElemRef>>,
    pub visible: Rect,
    /// Elements that UI Automation returned.
    pub raw_count: usize,
    pub attempts: u32,
    pub error: Option<String>,
    /// (phase, ms)
    pub laps: Vec<(&'static str, f64)>,
}

impl Collected {
    /// Books the time since `clock` (the end of the previous lap) under `phase`.
    fn lap(&mut self, clock: &mut Instant, phase: &'static str) {
        let now = Instant::now();
        self.laps.push((phase, (now - *clock).as_secs_f64() * 1000.0));
        *clock = now;
    }
}

/// `src` of each returned hint is its own position, which is also the position of its reference.
pub fn collect(h: HWND, max: usize) -> Collected {
    let mut clock = Instant::now();
    let visible = win::visible_rect(h);
    let mut c =
        Collected { hints: Vec::new(), refs: Vec::new(), visible, raw_count: 0, attempts: 0, error: None, laps: Vec::with_capacity(10) };
    c.lap(&mut clock, "window");
    let chromium = win::is_chromium(h);
    if chromium {
        wake_chromium(h);
        c.lap(&mut clock, "wake");
    }

    let (mut raws, mut live) = (Vec::new(), Vec::new());
    for phase in ATTEMPTS {
        if c.attempts > 0 {
            std::thread::sleep(RETRY_GAP);
            c.lap(&mut clock, "retrywait");
        }
        c.attempts += 1;
        let mut found = uia::query(h, chromium);
        // the clickable-only condition cannot tell "not built yet" from "few controls", so a sparse result is checked with the plain one
        if chromium && found.as_ref().is_ok_and(|f| f.0.len() < SPARSE) {
            found = uia::query(h, false);
        }
        c.lap(&mut clock, phase);
        match found {
            Ok(f) => (raws, live) = f,
            Err(hr) => {
                c.error = Some(format!("UI Automation error 0x{hr:08X}"));
                return c;
            }
        }
        if !chromium || raws.len() >= SPARSE {
            break;
        }
    }

    c.raw_count = raws.len();
    if panels::present(h) {
        raws.extend(panels::targets(h, raws.len()));
        c.lap(&mut clock, "panels");
    }
    let mut live: Vec<Option<ElemRef>> = live.into_iter().map(Some).collect();
    for hint in hints::build(&raws, visible, max) {
        c.hints.push(Elem { src: c.refs.len() as u32, ..hint });
        // the panels' targets come after the last live element
        c.refs.push(live.get_mut(hint.src as usize).and_then(Option::take));
    }
    drop(live); // releases the elements that did not become hints
    c.lap(&mut clock, "filter+labels");
    c
}

fn wake_chromium(h: HWND) {
    let wake = |h: HWND| {
        for id in OBJECT_IDS {
            let mut result = 0;
            // SAFETY: `result` outlives the call; a hung or vanished window just makes it fail.
            unsafe { SendMessageTimeoutW(h, WM_GETOBJECT, 0, id, SMTO_ABORTIFHUNG, 300, &mut result) };
        }
    };
    wake(h);
    win::each_window(h, |child| {
        if win::class_name(child).starts_with("Chrome_RenderWidgetHostHWND") {
            wake(child);
        }
    });
}

/// Loads and exercises the UIA client on a window without children.
pub fn prewarm(empty: HWND) {
    uia::enter_mta();
    let _ = uia::query(empty, true);
    collect(empty, 1);
}
