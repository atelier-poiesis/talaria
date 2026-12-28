# Design

Why Talaria behaves the way it does. [ARCHITECTURE.md](ARCHITECTURE.md) describes how the code is organised and proved, the
[README](../README.md) how to use it.

## Basics
- **UI Automation finds the controls.** It is the interface that Windows offers for this, and most programs answer it.
- **The overlay never takes part in input.** It is a topmost, layered, click-through window that is never activated, so the focus stays in
  the target.
- **Asleep by default.** One thread, no timers and no polling while idle. The bitmap exists only while something is shown. `hints.css` is
  watched through a change notification that the main loop waits on.
- **The logo confirms the start.** It fades out within 1.5 s, because the tray icon is easily missed and Windows can suppress balloons.
- **Normal user rights.** Windows drops simulated clicks on windows of programs with higher rights, and `SendInput` reports success all the
  same. Talaria compares the integrity levels itself, says so in a balloon once per run, and never elevates itself.

## Hints
- **Only the active window** gets hints. Labels for several windows would be longer and would hide more.
- **All labels have the same length**, the shortest that suffices, so no label is the beginning of another one. They count up in reading
  order.
- **One label per list row.** Cells of a row that are not controls of their own are dropped.
- **Labels never cover each other** as long as there is a free spot. Each starts a little up and right of the element's top-left corner, so
  that the element's own text stays readable. The layout does not depend on what was typed, so labels never jump.
- **A plain hint on a list or tree item opens it.** A single click would only select it. Items are opened by their own action (Invoke, or
  Select and Enter). Everything else gets a mouse click, and its own action only if the click could not be sent.
- **Shift is right click, Ctrl is double click.** The labels change colour, so you see what the last letter will do.
- **Any key that is not a label closes the hints** and is swallowed, so that a slip does not type into the program.
- **The default hotkey, Alt+`,** can be reached with the left hand and is practically unused by Windows programs.

## Persistent hints
- After an action the hints open again on the window that is then in front, also when nothing changed.
- The wait after an action ends early once the window is quiet: same place, title and handle, and its process nearly idle, for 48 ms. It
  lasts at least 80 ms (160 ms for Chromium windows, whose work happens in other processes) and at most 300 ms.
- Any physical key or mouse button during the wait ends the chain: the user has taken over. Nothing is swallowed then.
- If no hints are found there is one retry after the full 300 ms, then the chain ends.

## Clicks
- Button down and up are separate events 15 ms apart, 25 ms after the move. Some controls take it as a click only when they see the press
  before the release.
- The cursor returns 350 ms after the click, and only if the user has not moved it. Moving it right after the release made busy programs see
  a drag.
- Modifier keys that are still held are released before the click, because they would change its meaning.

## Grid
- **3x3 on u i o / j k l / m , .** keeps one hand in place, and the numeric keypad has the same shape. The cells show the letters only.
- An area is divided while each side has at least 3 px and one side at least 9 px. A flat area so still gets finer in its long direction,
  and no cell is ever empty. The last area is at most about 8 px on a side.
- Auto-repeat of a held key is ignored; a long press would otherwise zoom to the bottom. The hotkey's own key does not close the grid while
  it is still held from opening it.
- Without NumLock the keypad sends the codes of the navigation keys. They are told apart by the extended-key flag, so the real arrow keys
  close the grid like any other key. The keypad's decimal key closes it too.
- With NumLock on, Windows reports Shift as released while a keypad digit is down. These fake events (scan code 0x22A or 0x236) are ignored,
  so Shift stays held for the grid.
- The default hotkey contains Shift, so the letters start in the Shift colour until it is released. They always show what Enter would do now.
- Monitors are taken from left to right, then top to bottom. Tab starts with the whole monitor.
- The grid belongs to the screen, not to a window. It stays when another window comes to the front (except one of an excluded program), it is
  not part of persistent hints, and opening it ends hints that are open or being collected.
- The frame is drawn just outside the area, so it never hides the target. Only the area being divided is dimmed.
- A label takes up at most 4/5 of a cell. Below a font size of 6 px, or 1/4 of its size at 96 DPI, there are none.
- `.grid .h` inherits from `.h`, so a customised look of the hints carries over.

## Excluded programs and the log
- `exclude` is meant for games whose anti-cheat software reacts to hooks and simulated input. So it covers everything that reaches the
  program: hooks, overlay, clicks, and the tap of an unassigned key that follows the hotkey.
- When in doubt it holds: a program that hides its name counts as listed, and with a list set neither hints nor grid open if Windows refuses
  to report foreground changes.
- A click checks the window in front, the window under the point and the top-level window around that one. A child window can belong to
  another program than its frame.
- The list is asked again right before each button press, because windows can move and open in the meantime. A gap between the check and the
  press remains; Windows offers no way to do both in one step.
- The log is on by default, so it must be safe to share. Whatever identifies a program or its content needs `debug=1`.

## Tray menu
- Talaria draws the menu itself, with the renderer of the labels, and falls back to a native menu if the window cannot be made. It has a dark
  and a light set of colours; `hints.css` does not style it.
- **The theme follows the taskbar setting** (`SystemUsesLightTheme`), not the one for apps: the tray icon sits on the taskbar and the menu
  opens next to it. A light taskbar gets the second icon, a dark figure on a light tile. The exe's file icon stays the dark one. A change of
  the Windows theme arrives as a broadcast message, so nothing has to be polled.
- The light check mark is a darker red, because the thin stroke is fainter on a light panel. The light shadow is weaker.
- It closes like a native menu. The click that dismisses it is swallowed (mouse capture), so it never reaches the window below. A
  right-click on the tray icon while it is open only closes it.
- It opens at the cursor, to the right and down, is flipped where it does not fit and is kept inside the work area. It does not scroll.
- It has no UI Automation tree, so a screen reader cannot read it.
- `talaria.ini` is reloaded by a menu item, not when it is saved: a half-edited file could otherwise move a hotkey or drop a program from
  `exclude`. For the same reason an unreadable file changes nothing.

## Not supported
Focusing a text field instead of clicking it, filtering hints by the name of the control, hints for several windows at once, and a way to
switch off the grid hotkey (it can only be changed).
