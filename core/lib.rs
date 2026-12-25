//! Talaria core: every decision and every pixel, as total functions proved free of panics by Verus.
//! No I/O, no Win32, no unsafe. See docs/ARCHITECTURE.md.
#![forbid(unsafe_code)]
#![cfg_attr(verus_only, feature(proc_macro_hygiene))]

/// Proof blocks vanish in normal builds.
#[cfg(not(verus_only))]
#[allow(unused_macros)]
macro_rules! proof {
    ($($t:tt)*) => {};
}

pub mod chain;
pub mod config;
pub mod css;
pub mod css_value;
pub mod geom;
pub mod grid;
pub mod hints;
pub mod input;
pub mod labels;
pub mod menu;
pub mod menu_paint;
pub mod panes;
pub mod place;
pub mod raster;
pub mod splash;
pub mod style;
pub mod view;
