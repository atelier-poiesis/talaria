# Architecture, proofs and tests

For contributors. [DESIGN.md](DESIGN.md) explains the behaviour, [PERF.md](PERF.md) where the time goes.

## Shape
- `core/` library: all decisions and all pixels. Pure, integer-only, `forbid(unsafe_code)`, proved by Verus. No dependencies.
- `app/` binary: Win32/COM shell. No decisions that could live in `core/`. No third-party crates; functions declared by hand with
  `#[link(name = "...", kind = "raw-dylib")] unsafe extern "system"`. Shared types in `app/ffi.rs`.
- Every handle, hook, GDI object and COM reference is owned by a type that releases it in `Drop`. Each `unsafe` block has a `// SAFETY:`
  line.
- Do not change the signature of a public core function without need: contracts, tests and shell depend on it.

## What is proved, and what is not
Proved for every function in `core/`: no panic, no out-of-bounds access, no integer overflow, no division by zero, termination; plus the
per-module properties below. The gate rejects every way to opt out that we know of (`scan` in `check.sh`, with canaries); it is a safeguard
against mistakes, not against someone determined to fool it. Not proved: running out of memory or stack, and everything outside `core/`.
Trusted: Verus and Z3, rustc/LLVM, `app/`, Windows. The app is unverified code, so **public core functions have no `requires`**: they
accept any input and guard inside. Private helpers may have `requires`.

| Module | Proved beyond safety |
|---|---|
| labels | equal length; labels of different hints differ; `len` is minimal; every digit is a valid alphabet index |
| input | `Complete.index` is a valid label index; `matching()` is exactly the set of labels with the typed prefix; Esc always closes |
| grid | the 9 cells tile the area (each pixel in exactly one) and lie inside it; every zoomed area is non-empty and on its monitor; the click point is in the area; the effect of every key; Esc always closes, unless Esc opened the grid and is still down |
| chain | cancel always ends in Off; at most one retry; detector never releases before the minimum, always by DELAY_MS |
| hints | output length <= max; every output rect is non-empty and inside `visible`; `src` values come from the input; reading order holds |
| place | one box per element; box size preserved (up to 4096 px); box inside the canvas whenever it fits; a box moved to a "free" spot hits no earlier box |
| css, config | numbers stay within their documented range; `with_key` keeps unrelated lines byte-identical; `excludes` is true exactly when an item of the list is the name; `may_act` is true exactly when the list rules out none of the programs; `resolve_theme` is light exactly when set to light, or to auto while the taskbar is light |
| panes | at most MAX_TARGETS rects; every rect non-empty and inside the picture |
| menu | only selectable rows are selected, chosen or hit; rows lie in the panel in order; the panel is placed inside the work area when it fits |
| menu_paint | canvas length unchanged; the result is premultiplied |
| splash | the logo is a non-empty square inside the work area; fully visible at first, gone at the end |
| raster, view | writes only inside the canvas; canvas length unchanged; result premultiplied (each colour channel <= alpha) if the canvas passed in is; `layout` returns one box per rect |

## Writing provable code (tested on this toolchain)
Proof syntax only through `#[cfg_attr(verus_only, ...)]`, so plain cargo never sees it:
```rust
#[cfg_attr(verus_only, verus_verify)]            // on every struct, enum and impl block
#[cfg_attr(verus_only, verus_spec(r => requires a <= b, ensures r@.len() == old(v)@.len(), final(v)@ == old(v)@))]   // on fns
#[cfg_attr(verus_only, verus_spec(invariant i <= n, decreases n - i))]     // on while/loop; `for i in 0..n` works too (no decreases needed)
proof! { assert(a@ =~= b@); lemma(x); }          // inside exec code
#[cfg(verus_only)] verus! { pub open spec fn ..  proof fn .. }             // ghost items
```
`&mut` parameters: `old(x)` / `final(x)` in ensures, `*x` inside the body. `core/geom.rs` is a finished example.
- Works: `v[i] = x` on Vec/slice/array fields, `&s[a..b]`, byte-string literals as `&[u8]`, const arrays, `match` with guards, `?`, `let else`,
  `.get(i)`, `.min/.max`, `as` casts, bit operations, `derive(Clone, Copy, PartialEq, Eq)`, `vec![..]`, `extend_from_slice`, `truncate`, `pop`,
  `core::mem::swap`, `Vec::with_capacity`, `==` on byte slices.
- Not supported: `match` on byte-string patterns (use an `eq` helper chain), `.to_vec()`, `saturating_*`, `str::from_utf8`, `for x in v.iter()`,
  closures/iterator chains, floats. Do arithmetic in i64 with values known to be bounded, then clamp.
- Bit tricks: `assert(...) by (bit_vector)`. Products: `assert(...) by (nonlinear_arith) requires ...`. Division: `vstd::arithmetic::div_mod`.
- A `pub const` has no known value in other modules' proofs unless it carries `verus_verify`.
- `==` on enums proves nothing without `#[cfg_attr(verus_only, derive(Structural))]`. The bytes of `*b"..."` are unknown to the prover; spell the array out.
- `#[verifier::type_invariant]` plus `use_type_invariant(self)` replaces `requires` on public methods; group linked fields into one `Copy` struct.
- `proof! { assert(s.len() == s@.len()); }` gives the `usize` bound on a length. A `let` inside `proof!` is local to that block.
- Slow or unstable proofs: isolate `nonlinear_arith` steps in lemmas, move loop bodies into helpers with their own `ensures`, name an inner
  `exists` as a spec fn, hide big tables in a private submodule. Try several `--smt-option smt.random_seed=N`.
- Forbidden (the gate rejects them): `assume`, `admit`, `external*`, any `cfg` other than the forms above, `#[path]`, `include!`, glob imports
  other than from vstd. `#[cfg(verus_only)]` may only stand in front of `verus! {`, `use` or `const`, on a line of its own. Do not weaken a specification to get a proof through;
  report the property as not proved instead.
- Prefer code that is easy to prove: small functions, clamped inputs, early returns.

## Gate
`./check.sh <module>` proves one core module (1-8 s). `./check.sh` runs everything: opt-out scan, canaries, all proofs, tests, clippy.
It has to print `CHECK OK` before a commit.

## Tests
- `tests/<module>.rs` tests the public API of a core module. `tests/hints.rs`, `tests/input.rs` and `tests/place.rs` also compare it with a
  naive model on random input. Tests of the shell live in `app/`, next to the code.
- **Tests stay off-screen**, because they run on the developer's desktop. Never show a window, move the mouse, send input, take the focus,
  start or close programs, register the hotkey, or touch `%APPDATA%\Talaria` and the registry. Read-only queries of windows that are already
  open are fine.
- `TALARIA_HOME=<folder> talaria --smoke <window>` runs the real session code (hints, persistent chain, grid, excluded programs, new
  settings, reload of `hints.css`) against an open window, without hotkeys, hooks, input or anything visible. It fails if handles, GDI or
  USER objects grow.
- `--render`, `--render --grid` and `--render-menu` write pictures of what would be on the screen.
- `--click` moves the mouse and clicks; it is for tests by hand only.

## Sessions
- The hotkey (registered without auto-repeat) starts a worker thread that collects the elements; the UI thread never waits for the target.
  The hotkey during a collection cancels it. The worker keeps the live elements and carries out the click.
- Hooks are installed first, then the foreground window and the key state are read: whatever changes later arrives as an event.
- The hook procedure only feeds the core's state machine and posts a message. It must return at once; Windows removes slow hooks.
- The grid shares the hook, the overlay window and the click code with hints, but has no worker until it clicks and never starts a
  persistent chain. `core/grid.rs` decides, `view::paint_grid` draws.
- Chromium builds its accessibility tree on demand: `WM_GETOBJECT` wakes it up, and up to four attempts 150 ms apart follow while fewer than
  5 elements are found.
- Limits: 5 s for a collection, 10 s without a key while something is visible.
- The caller clears the canvas; `view::paint` only fills it when the CSS has a visible overlay background.
- Only one instance runs per session (mutex `Local\talaria-single-instance`).

## Excluded programs
`Config::exclude` keeps the INI text and `config::may_act` decides; the shell supplies the program names of the windows concerned
(`win::none_excluded`).
- When a hotkey is pressed and a listed program is in front, nothing happens, not even the Alt masking key, and whatever is still open closes.
- While hints, the grid or the gap of a persistent chain are active, a foreground hook reports changes, and an excluded program in front ends
  them. If the list is set and this hook fails, neither hints nor grid open.
- Before any input: `act::Guard` checks the window in front, the window under the point and its top-level window, before the cursor moves,
  before each button press, before an Enter message and before the cursor goes back. **New code that sends input must ask the guard.**
- Command-line modes ignore the list.

## Log
`talaria.log` is always on and must be safe to share. Without `debug=1` no line may contain names of programs, process ids, window classes,
window titles, control texts, pressed keys (other than the completed label) or full paths. **New log calls must check `store::debug()`
before they add such text.** Errors of the file system are logged with the bare file name. The message of a panic can quote any text, so
without `debug=1` only its place in the source is logged.

## Programs that draw their own controls
WinRust's file manager (window class `RustExplorer`, process `rust-explorer`) has two child windows without any UI Automation content: `RxNav`
(navigation pane) and `RxChrome` (tabs, toolbar, address bar). For these, `app/panels.rs` takes an off-screen picture of the child window and
`core/panes.rs` finds the targets by the gaps in it. Such hints have no live element and are always clicked with the mouse. No WinRust code or
layout constants are used. If a picture cannot be taken or understood, the window simply has fewer hints.
In its file list the name cell is an Edit with the same bounds as the row, so in the dedupe pass a row wins over an Edit, Text or Image twin.
