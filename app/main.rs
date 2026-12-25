//! Talaria: keyboard hints for every window. Win32 shell around the proved core.
#![windows_subsystem = "windows"]
#![deny(unsafe_op_in_unsafe_fn)]

mod act;
mod cli;
mod collect;
mod ffi;
mod menu_ui;
mod overlay;
mod panels;
mod png;
mod render_cli;
mod session;
mod splash;
mod store;
mod tray;
mod uia;
mod win;
mod win_ui;

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    win::init_process();
    let code = match args.first().map(String::as_str) {
        None => tray::run(),
        Some("--render" | "--render-menu" | "--benchdraw") => render_cli::run(&args),
        Some("--smoke") => tray::smoke(&args),
        Some(_) => cli::run(&args),
    };
    std::process::exit(code);
}
