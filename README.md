# Talaria

*Anywhere in an instant.*

A missing piece for full Windows control using only the keyboard. It has two modes:

- **Hints:** press a hotkey and every clickable control of the active window gets a short label. Type the label to click the control. The
  idea is known from browser extensions such as Vimium.
- **Grid:** press another hotkey and the monitor is divided into 3x3 cells. Each key zooms into one cell, until the point you want is in
  the middle; Enter clicks it. This works where a program has no controls to label.

Talaria is a small tray program. It sleeps until you press a hotkey. It is written in Rust without third-party crates, and the part that
makes the decisions and draws the labels is [formally verified](#architecture).

![Demo: typing labels opens two folders, then the grid zooms in and selects a file; the tray menu in dark and light](docs/images/demo.gif)

*A real run, with larger labels than the default. The captions are not part of Talaria.*

## Keys at a glance

| | Hints (Alt+`) | Grid (Alt+Shift+`) |
|---|---|---|
| Choose | type the label | u i o / j k l / m , . or the **numeric keypad** 7 8 9 / 4 5 6 / 1 2 3 |
| Left click | last letter of the label | Enter or Space; on the keypad Enter or + |
| **Right click** | **Shift** + last letter | **Shift** + Enter or Space |
| Double click | **Ctrl** + last letter | **Ctrl** + Enter or Space |
| **Undo a step** | **Backspace** removes the last letter | **Backspace**, or 0 on the keypad, zooms back out |
| Close without a click | Esc | Esc |

The keypad works with NumLock on or off. There is no middle click. Details: [Hints](#hints), [Grid](#grid).

## Why

From the first personal computers on, everything could be done from the keyboard: menus had underlined letters, dialogs had Tab order,
and shortcuts were learned once and used for life. Many newer apps forgot this. They are built for the mouse and the touchscreen, and the
keyboard reaches only part of them. Talaria brings the old promise back to every window, without waiting for each app to keep it.

Voice and AI agents are said to make the keyboard obsolete. But a command spoken aloud takes seconds and can be misheard; two keystrokes
take a fraction of one and cannot be. On the threshold of the singularity, that small margin, repeated thousands of times a day, is what
separates the good from the best.

## Requirements

- Windows 10, 64-bit (x64). Other versions are untested.
- No installation and no runtime. It runs without administrator rights, but then it cannot control windows of programs that run as
  administrator, such as some taskbar replacements. To control those, start Talaria as administrator too (see
  [Limitations](#limitations)).

## Get it

**[Download `talaria.exe` 2.2.0](https://github.com/atelier-poiesis/talaria/releases/download/v2.2.0/talaria.exe)** from the
[2.2.0 release](https://github.com/atelier-poiesis/talaria/releases/tag/v2.2.0); its `SHA256SUMS.txt` lets you check the download, see
[Safety](#safety). Or [build it from source](#build): one command once the Rust toolchain is installed.

Put the exe in a folder where it can stay, because **Start with Windows** remembers its location.

## First use

1. Start `talaria.exe`. The logo appears briefly in the middle of the screen and fades out, an icon appears in the tray, and a balloon
   names the two hotkeys.
2. Bring a window to the front, for example a folder, and press **Alt+`** (the backtick key, left of 1). Type one of the labels.
3. Press **Alt+Shift+`** for the grid. Press a few of the letters shown, then Enter.
4. Esc closes hints and grid without a click.

Both hotkeys can be changed in the [settings](#settings).

## Hints

| Key while hints are shown | Effect |
|---|---|
| label letters | narrow the choice; the last letter clicks |
| **Shift** + last letter | right click |
| **Ctrl** + last letter | double click (Shift wins if both are held) |
| Shift or Ctrl held | all labels change colour (blue or green by default) |
| Backspace | remove the last typed letter |
| Esc or any other key | close; the key does not reach the program |

Hints also close after 10 s without a key and when another window comes to the front. All labels have the same length and follow the
reading order.

A plain hint on a list or tree item (a file, for example) opens it, like a link. Other controls get a simulated mouse click.

**Persistent hints** (tray menu): after an action Talaria waits until the window has settled (80 to 300 ms) and shows hints on whatever
window is then in front, such as a new dialog, page or menu. This ends with Esc or any key that is not a label, when you use the keyboard
or mouse yourself between two sets of hints, after 10 s without a key, and on the desktop or taskbar.

## Grid

The grid clicks anywhere: on the desktop, on the taskbar and in windows that draw their own controls. It opens on the monitor with the
mouse cursor. There is one key per cell, on the letter keys or on the numeric keypad, with NumLock on or off:

```
letters      numeric keypad
u i o        7 8 9
j k l        4 5 6
m , .        1 2 3
```

![The grid on an empty 1920x1080 monitor](docs/images/grid.png)

*The grid on an empty test background, half light and half dark.*

| Key while the grid is shown | Effect |
|---|---|
| a cell's key | zoom into that cell, which is divided again |
| **Enter** or **Space** (on the keypad: Enter or +) | left click at the centre of the marked area |
| **Shift** + Enter or Space | right click |
| **Ctrl** + Enter or Space | double click (Shift wins if both are held) |
| Backspace, or 0 on the keypad | one zoom level back |
| Tab, **Shift** + Tab | next or previous monitor, from left to right; starts with all of it again |
| Esc or any other key | close; the key does not reach the program |

On a 1920x1080 monitor five keys lead to an area of about 8x4 px. It is not divided any further, and the cell keys then do nothing. The
letters shrink with the cells and disappear when they would be too small to read; the keys keep working. Holding a key down counts once.
The cells always show the letters, not the keypad digits. The arrow keys, Home, Insert and so on outside the keypad close the grid like
any other key.

The grid closes after 10 s without a key. It stays open when another window comes to the front, unless that window belongs to an
[excluded program](#excluded-programs). Persistent hints do not apply to it.

## Tray menu

Right-click the tray icon, or press the context-menu key on it.

![The tray menu, dark](docs/images/menu.png) ![The tray menu, light](docs/images/menu-light.png)

The menu, the tray icon and the start logo are dark or light like the Windows taskbar; `theme` in the [settings](#settings) fixes one.

| Item | Effect |
|---|---|
| Pause / Resume | releases both hotkeys, or takes them again |
| Start with Windows | autostart for the current user, for the exe at its present location |
| Persistent hints | after each action the hints come back, see [Hints](#hints) |
| Keep cursor position | after a click the mouse cursor goes back to where it was |
| Open config, Open hints CSS | opens the file for editing |
| Reload config | reads both files again and applies every setting, see [Settings](#settings) |
| Exit | |

**Keep cursor position** applies to hints and grid. The cursor returns 350 ms after the click, because some programs take an immediate move
for a drag. If you move the mouse in the meantime, it stays where you put it.

The menu works by keyboard like a native one: Up and Down, Home and End, Enter or Space, Esc; the first letter of an entry picks it
(entries that share a letter are taken in turn). A click outside closes it without reaching the window below.

## Settings

`%APPDATA%\Talaria\talaria.ini` is created on the first start. After editing it, use **Reload config** in the tray menu (or restart
Talaria). A balloon confirms it or says what is wrong; open hints or an open grid are closed, and a paused Talaria stays paused. The other
tray items take effect at once and are saved in the same file.

```ini
; modifiers Alt/Ctrl/Shift/Win joined with '+', then one key (a letter, digit, F1-F24, `, Space, ...)
hotkey=Alt+`
; the same for the grid
grid_hotkey=Alt+Shift+`
; letters and digits used for the labels
alphabet=sadfjklewcmpgh
; 1 to 4999
max_hints=600
; 1 = hints re-open after each action
persistent=0
; 1 = the cursor goes back after a click
restore_cursor=1
; tray icon, start logo and tray menu: auto (like the Windows taskbar), dark or light
theme=auto
; programs that Talaria leaves alone: one line, names separated by commas, e.g. exclude=game.exe, obs64, ApplicationFrameHost
exclude=
; 1 = the log also names programs, window classes and the controls you clicked
debug=0
```

A missing line means the default shown here. If another program already owns one of the hotkeys, a tray balloon says so, and the other one
still works. Errors, and a few lines per activation and click, are written to `talaria.log` in the same folder, see [Privacy](#privacy).

### Excluded programs

List all programs on one `exclude=` line, separated by commas:

```ini
exclude=game.exe, obs64, ApplicationFrameHost
```

- Take the names from the second column of `talaria --list`, which shows the open windows.
- Spaces around a name, upper or lower case (letters a-z) and `.exe` do not matter.
- Only the last `exclude` line counts, so do not write one line per program.
- Store apps can run in a window that belongs to `ApplicationFrameHost`; listing that name covers all of these apps.

Then use **Reload config** in the tray menu.

While a program listed in `exclude` is in front, both hotkeys do nothing: Talaria installs no hook, shows nothing and sends no input. In
addition:

- Hints, the grid and persistent hints close when an excluded program comes to the front.
- Talaria does not click if the window under the target, or the window in front, belongs to an excluded program. This matters for the
  grid, which can point at any window. It is checked before the mouse is moved and again right before each button press. The log then
  says `nothing (excluded program)`.
- The cursor is not put back after a click if that would move it onto an excluded program, or while one is in front.

If `exclude` is set, a program that hides its name from Talaria counts as excluded.

What `exclude` does not do:

- Windows reports a change of the foreground window with a short delay. Until the report arrives, usually within milliseconds, an open
  grid or a set of hints still holds the keyboard.
- A window can move or change between the last check and the button press that follows at once. A button that is down is always released.
- The grid covers a whole monitor, so it can be drawn over an excluded window that is visible but not in front. A click on it is refused.
- The hotkeys stay reserved, so an excluded program does not receive these key combinations. Pausing Talaria releases them.
- The [command-line modes](#command-line) ignore the list.

## Label style: hints.css

`%APPDATA%\Talaria\hints.css` is also created on the first start. Save it and the new look is used at once, even by hints that are
already open. If the file has an error, a balloon names the line and the last good look stays. Delete the file and use **Reload config**
to get the default back:

```css
.h {
  padding: 2px 5px;
  border-radius: 4px;
  font: 700 12px/1.25 Consolas, "Segoe UI", monospace;
  text-transform: uppercase;
  background: rgba(128, 128, 128, 0.5);
  color: #ff2d20;
  transform: translate(6px, -7px);
}
.h.right  { color: #2f6bff; }   /* Shift: right click */
.h.double { color: #12a43a; }   /* Ctrl: double click */
.h b      { opacity: 0.45; }    /* letters already typed */
.grid     { background: rgba(0, 0, 0, 0.12); border: 1px solid rgba(255, 45, 32, 0.6); }
.grid .h  { font-size: 48px; }
```

Selectors: `.h`, `.h.right`, `.h.double`, the typed letters `.h b`, `.h.right b`, `.h.double b`, and `.overlay`, which takes only a
`background` (`rgba(0,0,0,0.15)` dims the window). `.h.right` and `.h.double` build on `.h`; later rules win. Unknown selectors and
properties are skipped with a warning in the log; an invalid value is an error. Whatever the file leaves out has the initial value below.

The grid has its own selectors. If the file has none of them, the grid looks as in the default file above.

| Selector | Meaning |
|---|---|
| `.grid` | only `background` (colour or gradient) fills the area that is being divided, and `border`, `border-width`, `border-color` draw its lines and frame |
| `.grid .h` | the letters in the cells. They start with everything set for `.h`, at 48px. `transform` and `text-align` have no effect: letters are always centred |
| `.grid .h.right`, `.grid .h.double` | the letters while Shift or Ctrl is held. They build on `.grid .h`, then `.h.right` or `.h.double` |

| Property | Values (initial value in bold) |
|---|---|
| `background`, `background-color` | colour, or `linear-gradient(<angle> \| to bottom \| to right, c1, c2)` (`background-color`: colour only); **transparent** |
| `color`, `opacity` | colour (**black**); 0-1 or % (**1**). In `.h b` only `color`, `opacity` and `font-weight` apply |
| `border` | `<width>px solid <colour>`; also `border-width`, `border-color`, `border-radius`; **none**, radius **0** |
| `padding` | 1 to 4 values in px; **0** |
| `font` | `[style] [weight] size[/line-height] family, ...` |
| `font-family` | list, the first installed family wins (`monospace`, `sans-serif`, `serif` mean Consolas, Segoe UI, Times New Roman); **Segoe UI** |
| `font-size` | px or pt; **12px** |
| `font-weight`, `font-style` | `normal`, `bold` or a number (600 and up is bold, there are no other weights); `normal` or `italic`; **normal** |
| `line-height` | number, px or `normal`; rounded to whole pixels; **normal** |
| `letter-spacing` | px; **0** |
| `text-transform` | `none`, `uppercase`, `lowercase`; **none** |
| `box-shadow` | one shadow `x y blur [spread] colour`, or `none`; the blur is approximated; **none** |
| `min-width`, `text-align` | px; `left`, `center`, `right`; **0**, **left** |
| `transform` | `translate(x, y)` in px or % of the label's size: the offset from the element's top-left corner; **none** |
| `-talaria-text-rendering` | `crisp` (more contrast) or `smooth`; **crisp** |

Colours: `#rgb`, `#rgba`, `#rrggbb`, `#rrggbbaa`, `rgb()`, `rgba()`, `transparent`, the 16 basic CSS names, and `orange`, `gold`,
`crimson`, `dodgerblue`. Lengths are CSS px at 96 DPI and scale with the monitor.

Labels avoid each other: one that would cover an earlier label moves right, then down, then to the nearest free spot, and stays put only
if none is free. A list row gets a single hint, plus one for each real control in it.

## Limitations

- Windows of programs running as administrator can only be hinted if Talaria runs as administrator too. While such a window is in front,
  the grid opens but gets no keys and cannot click; its hotkey closes it again. If only the window under the grid's target is of that kind
  (some taskbar replacements are), Windows ignores the click. Talaria then shows a balloon, once per run, and the log says `sent=false`.
- Talaria finds controls through UI Automation, the Windows interface for assistive technology. Games and programs that draw their own
  controls show few or no hints: use the grid. Over a game in exclusive full-screen mode the grid cannot be seen.
- WinRust's file manager is an exception: the buttons in its side pane, tabs, toolbar and address bar are found in a picture of those
  panels, so an unusual theme can hide some, and disabled buttons get a hint too.
- Only the active window gets hints, never the desktop or the taskbar. The grid reaches both.
- The first activation in a freshly started browser or Electron app may show few hints, until the app has built its accessibility tree.
- Most of the waiting time is the other program answering; a File Explorer window can take about 0.3 s, see [docs/PERF.md](docs/PERF.md).
- A screen reader cannot read the tray menu.

## Safety

What Talaria does to your system:

- **Rights.** It runs with the rights of the user who starts it and never asks for more. Without administrator rights it cannot act on the
  windows of programs that have them.
- **Keyboard.** It captures the keyboard (with a low-level hook) while hints or the grid are visible, and at no other time. Keys then do
  not reach other programs, except Shift, Ctrl, Alt and Win. With persistent hints it also watches, in the gap of at most 0.3 s between
  two sets of hints, whether you press a key or mouse button. It blocks nothing then and does not record which one it was.
- **Clicks.** It clicks only when you complete a label, or press Enter or Space (on the keypad: Enter or +) in the grid. A click is
  simulated mouse input. For hints it can also be the control's own action, or an Enter key message sent to a selected list item.
- **Other simulated input.** A hotkey with Alt or Win is followed by a tap of an unassigned key, so that releasing Alt does not open a
  menu. Modifier keys that you still hold are released before a click, so that they do not change its meaning.
- **Reading other windows.** For hints it asks the active window for the type, position and abilities of its controls. For WinRust's file
  manager it also has two kinds of panels draw themselves into a picture in memory. With persistent hints it checks whether the title,
  position and processor time of the active window change. If `exclude` is set, it looks up which programs own the windows concerned. The
  log keeps only what [Privacy](#privacy) lists.
- **Autostart.** *Start with Windows* writes one registry value, `Talaria` under
  `HKCU\Software\Microsoft\Windows\CurrentVersion\Run`, and only when you turn it on. Turning it off deletes the value. Talaria writes
  nothing else to the registry.
- **Network.** It contains no code that uses the network.

`talaria.exe` is not code-signed, so SmartScreen or antivirus software may warn about it. Each release carries
`SHA256SUMS.txt`; compare its entry with the output of

```
certutil -hashfile talaria.exe SHA256
```

A match shows that the file is the one that was released. If you would rather not trust a binary, [build it yourself](#build).

## Privacy

There is no telemetry. Talaria keeps its files in `%APPDATA%\Talaria`: `talaria.ini`, `hints.css`, `talaria.log` and `talaria.log.1`.

With `debug=0`, the default, the log has:

- the time of each entry, the program start with your hotkeys and alphabet, and changes of settings;
- for hints: how many were found, how long that took, the label you typed, and the type, size and position of the control;
- for the grid: size, position and scaling of the monitor, the click position, and the rights level of the program there and of Talaria;
- how a click was carried out, and what became of the mouse cursor;
- errors and warnings. They can quote an invalid setting or a part of your `hints.css`. For a crash: the place in Talaria's source code.

It has no names or process ids of programs, no window classes, no window titles and no control texts. Paths that contain your user name are
not logged either.

With `debug=1` it also has the names of programs, their process ids and window classes, the text of the controls you clicked, whether
Enter, Space, Shift, Ctrl or Alt was down during a grid click, and the full message of a crash, which can quote any text that Talaria was
handling. Read such a log before you share it.

When the log has grown beyond 256 KB it is renamed to `talaria.log.1`, replacing the previous one, and a new file is started.

## Games and anti-cheat

While hints or the grid are open Talaria uses a low-level keyboard hook, and it clicks with simulated mouse input. The anti-cheat software
of some games may flag tools that do this. Add the game to [`exclude=`](#excluded-programs), or pause Talaria from the tray menu before you
play. To be certain, exit it: an excluded or paused Talaria does nothing in the game, but it is still a running program. Use at your own
risk.

## Build

You need [rustup](https://rustup.rs), but neither Visual Studio nor the Windows SDK. In a clone of this repository:

```sh
rustup toolchain install 1.100.1-x86_64-pc-windows-gnullvm --profile minimal -c rust-mingw -c clippy -c rustfmt --force-non-host
cargo build --release        # target/release/talaria.exe
```

A running Talaria locks its exe: exit it first, or build with `--target-dir <folder>`.

The icon, manifest and version information are linked from `assets/talaria.res.o`. After changing one of them, run
`node scripts/make-res.js`. Both icons, dark and light, are drawn by `scripts/make-icon.js` (run it with any Electron).

### Command line

These modes show nothing on screen and send no input, except `--click`:

```
talaria --list                                       visible windows: handle, process, class, size, title
talaria --dump <target> [--out f.json] [--repeat N]  the hints of a window as JSON
talaria --bench <target> [--repeat N]                collection time per phase
talaria --render <target> --out f.png [--css f.css] [--mod shift|ctrl] [--typed ab]
                                                     picture of a window with its labels
talaria --render --grid --out f.png [--css f.css] [--mod shift|ctrl] [--typed uk,] [--dpi N]
                                                     picture of the grid on an empty 1920x1080 monitor
talaria --render-menu <folder> [--dpi N] [--theme dark|light]
                                                     pictures of the tray menu (plain, hovered, keyboard)
talaria --benchdraw [count] [--css f.css] [--png f.png]   layout and paint time
talaria --click <target> [--name text] [--type type] [--kind left|right|double]
                                                     CLICKS the first match
```

`<target>` is a window handle in hex, a process name, or `title:<part of the title>`. `TALARIA_HOME` sets another folder for the settings
and log; `TALARIA_SETTLE=fixed` makes persistent hints always wait 300 ms.

## Architecture

| Folder | Content |
|---|---|
| `core/` | labels, key handling, element filtering, label placement, the grid, CSS and INI parsing, the tray menu, drawing; pure code without `unsafe` |
| `app/` | the Windows side: tray, hotkeys, hooks, UI Automation, overlay window, clicks |
| `tests/` | tests of `core/` |

[Verus](https://github.com/verus-lang/verus) proves for all of `core/` that no input can make it panic, overflow, read out of bounds or
loop forever, plus properties such as "different hints have different labels". `app/` is **not** proved, and neither are Windows, the
compiler or running out of memory.

```sh
./check.sh            # everything: proofs, tests, lints (git-bash, about 40 s)
./check.sh labels     # prove one module of core/ (a few seconds)
```

This needs Verus `0.2026.12.20.7c69201` in `%LOCALAPPDATA%\Programs\verus\0.2026.12.20.7c69201` (or the path of its exe in `VERUS`) and the
toolchain `1.100.1-x86_64-pc-windows-msvc`, which Verus uses. Building needs neither.

- [docs/ARCHITECTURE.md](docs/ARCHITECTURE.md): what is proved, how to write code that can be, rules for tests and for the log
- [docs/DESIGN.md](docs/DESIGN.md): why Talaria behaves the way it does
- [docs/PERF.md](docs/PERF.md): where the time goes

## Licence

[MIT](LICENSE). The software is provided as is, without warranty of any kind. `talaria.exe` contains parts of the Rust, LLVM and mingw-w64
runtimes; their notices are in [THIRD-PARTY-NOTICES.txt](THIRD-PARTY-NOTICES.txt).

Talaria is not affiliated with Vimium or its authors; the name is mentioned only to describe the style of the hints.
