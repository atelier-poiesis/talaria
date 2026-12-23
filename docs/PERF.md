# Performance

Nearly all of the time between the hotkey and the labels is the other program answering UI Automation. This page shows how to measure it and
why the query and the drawing look the way they do.

## How to measure
Both modes show nothing on the screen and send no input:

```
talaria --bench <target> [--repeat N]       collection time per phase; the first run is cold, then the median of the others
talaria --benchdraw [count]                 layout and paint time for synthetic labels on a 1920x1080 canvas
```

`<target>` is an open window: a handle in hex, a process name or `title:<text>`. The times depend on what the window contains, so compare two
builds on the same window, right after each other. `talaria --dump <target>` shows whether both find the same hints.

## Representative results
**Measured with Talaria 1.x**, an earlier implementation of the same query in C#, on one Windows 10 x64 PC. They have not been repeated with
2.0. Times are in ms, from the hotkey to the finished overlay, without showing it.

| Window | Hints | First press after the start | Later presses |
|---|---|---|---|
| File Explorer, 7 files | 61 | 276 | 268 |
| Chromium-based browser | 68 | 71 | 64 |
| Electron app | 145 | 94 | 86 |
| Notepad | not recorded | 37 | 30 |
| Small Qt tool window | 1 | 13 | 9 |

The UI Automation call took 88 to 98 % of the total in File Explorer, Notepad, the browser and the Electron app.

## Lessons behind the code

### Query
- **One bulk call.** `FindAllBuildCache` returns all elements with their properties, so there is no call into the other process per element.
  Walking the tree step by step was slower (about 280 instead of 238 ms in Explorer).
- **Cache only what the filter needs.** Leaving out the name alone saved 19 ms in Explorer; it is read from the live element when it is needed.
  Whether an element is enabled and on the screen is part of the condition, so these properties are not fetched either.
- **Let Chromium filter.** With a condition for clickable elements a browser returned 87 instead of 181 elements and an Electron app 175
  instead of 312, which made the call 10 and 15 ms faster. Explorer evaluates the same condition slowly (311 instead of 278 ms), so other
  windows get the plain one. A sparse Chromium result is checked with the plain condition, because the tree may not be built yet.
- **One client for the life of the process**, built by a warm-up thread at the start. The first set-up costs about 16 ms.
- **Explorer's time is its own.** Its providers run on its one UI thread and take 0.7 to 3 ms per element, most of all in the navigation
  tree and the toolbars. Parallel queries of subtrees gained next to nothing (232 instead of 241 ms), a higher process priority nothing.
- **Do not prune by position.** Explorer has an element of size 0x0 whose children are on the screen.
- **No collection in advance.** UI Automation has no cheap and reliable sign that a tree is unchanged, so labels could be out of date. Showing
  a first part early would change labels while the user types, because they follow the reading order of the whole set.

### Drawing
- The labels are painted straight into the bitmap that the layered window reads. A second bitmap and the copy cost 1.5 to 2 ms per redraw.
- The layout is computed once per modifier state and does not depend on the typed letters.
- Placement looks up overlaps in a grid of 32 px tiles: 600 labels took about 2 ms.

### Waiting between persistent hints
- A fixed wait of 300 ms was replaced by a detector that ends it when the window is quiet. On idle windows it released after about 90 ms, and
  after 160 to 170 ms for Chromium windows, which have a higher minimum because their work happens in other processes.
- One sample (window rect, title, processor time) costs 0.05 ms. Comparing screen pixels instead cost 12.5 ms per sample, too much for a poll
  every 16 ms.
- 300 ms stays the upper limit, so the detector is never slower than the fixed wait. `TALARIA_SETTLE=fixed` switches it off.
