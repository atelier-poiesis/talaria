//! Public behaviour of core/menu.rs and core/menu_paint.rs.
use talaria_core::geom::{Rect, Size};
use talaria_core::menu::*;
use talaria_core::config::Theme;
use talaria_core::menu_paint::{self, Fonts, DARK, LIGHT};
use talaria_core::view::Glyphs;

fn item(kind: Kind, enabled: bool, label: &str) -> Item {
    Item { id: 0, kind, icon: Icon::None, enabled, label: label.into(), accel: Vec::new() }
}

/// header, separator, Pause, Start, disabled, separator, Open, Open, Exit
fn menu() -> Vec<Item> {
    use Kind::{Header, Item as Entry, Separator};
    vec![
        item(Header, true, "Talaria"),
        item(Separator, true, ""),
        item(Entry, true, "Pause"),
        item(Entry, true, "Start"),
        item(Entry, false, "Extra"),
        item(Separator, false, ""),
        item(Entry, true, "Open config"),
        item(Entry, true, "Open CSS"),
        item(Entry, true, "Exit"),
    ]
}

#[test]
fn up_and_down_wrap_and_skip_what_cannot_be_chosen() {
    let m = menu();
    let walk = |down| {
        let mut sel = None;
        (0..7)
            .map(|_| {
                sel = step(&m, sel, down);
                sel.unwrap()
            })
            .collect::<Vec<_>>()
    };
    assert_eq!(walk(true), [2, 3, 6, 7, 8, 2, 3]);
    assert_eq!(walk(false), [8, 7, 6, 3, 2, 8, 7]);
    assert_eq!((first(&m), last(&m)), (Some(2), Some(8)));
    // a selection that no longer exists
    assert_eq!((step(&m, Some(99), true), step(&m, Some(99), false)), (Some(2), Some(8)));
    let none = [item(Kind::Separator, true, ""), item(Kind::Item, false, "x")];
    assert_eq!((step(&none, None, true), step(&none, Some(1), false), first(&none), last(&[])), (None, None, None, None));
    let one = [item(Kind::Item, true, "x")];
    assert_eq!((step(&one, Some(0), true), step(&one, Some(0), false)), (Some(0), Some(0)));
}

#[test]
fn keys() {
    let m = menu();
    assert_eq!(key(&m, None, 0x28), Act::Select(2));
    assert_eq!(key(&m, None, 0x26), Act::Select(8));
    assert_eq!(key(&m, Some(6), 0x24), Act::Select(2));
    assert_eq!(key(&m, Some(2), 0x23), Act::Select(8));
    for vk in [0x0D, 0x20] {
        assert_eq!(key(&m, Some(3), vk), Act::Choose(3));
        assert_eq!(key(&m, None, vk), Act::Close);
        assert_eq!(key(&m, Some(4), vk), Act::Close);
    }
    for vk in [0x1B, 0x12, 0x79] {
        assert_eq!(key(&m, Some(3), vk), Act::Close);
    }
    assert_eq!(key(&m, Some(3), 0x10), Act::Stay);
    assert_eq!(key(&[], None, 0x28), Act::Stay);
}

#[test]
fn access_letters() {
    let m = menu();
    assert_eq!(letter(&m, None, b'S'), Act::Choose(3));
    assert_eq!(letter(&m, Some(8), b'p'), Act::Choose(2));
    assert_eq!(letter(&m, None, b'o'), Act::Select(6));
    assert_eq!(letter(&m, Some(6), b'o'), Act::Select(7));
    assert_eq!(letter(&m, Some(7), b'o'), Act::Select(6));
    // the header, a disabled row and unknown letters do nothing
    assert_eq!(letter(&m, None, b't'), Act::Stay);
    assert_eq!(letter(&m, None, b'e'), Act::Choose(8));
    assert_eq!(letter(&m, None, b'z'), Act::Stay);
}

#[test]
fn rows_at_96_and_144_dpi() {
    let m = menu();
    let l = layout(&m, 100, 96);
    assert_eq!(l.panel, Rect { l: 50, t: 32, r: 340, b: 32 + 1 + 6 + 30 + 13 + 6 * 32 + 13 + 6 + 1 });
    assert_eq!(l.size, Size { w: 390, h: l.panel.b + 68 });
    assert_eq!(l.rows[0], Rect { l: 51, t: 39, r: 339, b: 69 });
    assert_eq!(l.rows[2], Rect { l: 51, t: 82, r: 339, b: 114 });
    let big = layout(&m, 600, 144);
    assert_eq!(big.panel.r - big.panel.l, 600 + 2 * 2);
    assert_eq!(big.rows[2].b - big.rows[2].t, 48);
    assert_eq!(layout(&[], i32::MIN, 0).rows.len(), 0);
    let many: Vec<Item> = (0..200).map(|_| item(Kind::Item, true, "a")).collect();
    assert_eq!(layout(&many, i32::MAX, u32::MAX).rows.len(), MAX_ITEMS);
}

#[test]
fn hit_test() {
    let m = menu();
    let l = layout(&m, 0, 96);
    assert_eq!(hit(&m, &l, 51, 82), Some(2));
    assert_eq!(hit(&m, &l, 338, 113), Some(2));
    assert_eq!(hit(&m, &l, 338, 114), Some(3));
    // border, header, disabled row, shadow
    for (x, y) in [(50, 90), (339, 90), (100, 45), (100, l.rows[4].t + 3), (10, 90), (-5, -5)] {
        assert_eq!(hit(&m, &l, x, y), None, "({x}, {y})");
    }
    assert!(in_panel(&l, 50, 32) && !in_panel(&l, 49, 32) && !in_panel(&l, 340, 40));
}

#[test]
fn placement() {
    let work = Rect { l: 0, t: 0, r: 1920, b: 1040 };
    let size = Size { w: 290, h: 270 };
    // fits: right and below the point
    assert_eq!(place_menu(100, 100, size, work), (100, 100));
    // a tray icon on a bottom taskbar: flips left and up, then stays above the taskbar
    assert_eq!(place_menu(1800, 1060, size, work), (1510, 770));
    assert_eq!(place_menu(1800, 1000, size, work), (1510, 730));
    // top and left taskbars
    assert_eq!(place_menu(20, 5, size, Rect { l: 60, t: 40, r: 1920, b: 1080 }), (60, 40));
    // a second monitor to the left
    assert_eq!(place_menu(-100, 500, size, Rect { l: -1280, t: 0, r: 0, b: 984 }), (-390, 500));
    // larger than the work area: pinned to its top-left corner
    assert_eq!(place_menu(500, 500, Size { w: 3000, h: 2000 }, work), (0, 0));
    let _ = place_menu(i32::MIN, i32::MAX, Size { w: i32::MIN, h: i32::MAX }, Rect { l: i32::MAX, t: i32::MIN, r: i32::MIN, b: i32::MAX });
}

#[test]
fn icons() {
    let icons = [Icon::Pause, Icon::Play, Icon::Check, Icon::Config, Icon::Style, Icon::Reload, Icon::Exit];
    let masks: Vec<Vec<u8>> = icons.iter().map(|&i| menu_paint::icon_mask(i, 16)).collect();
    for (i, m) in masks.iter().enumerate() {
        assert_eq!(m.len(), 256);
        assert!(m.contains(&255) || m.iter().any(|&c| c > 128), "{:?} is faint", icons[i]);
        assert!(masks.iter().skip(i + 1).all(|other| other != m));
    }
    assert!(menu_paint::icon_mask(Icon::None, 16).iter().all(|&c| c == 0));
    assert!(menu_paint::icon_mask(Icon::Exit, 0).is_empty() && menu_paint::icon_mask(Icon::Exit, 65).is_empty());
}

#[test]
fn disabled_rows_are_faded_and_nothing_overflows() {
    // every character is a solid 4x6 block
    let glyphs = Glyphs { cell_h: 6, adv: vec![4; 95], masks: vec![vec![255; 8 * 6]; 95] };
    let fonts = Fonts { text: &glyphs, small: &glyphs, bold: &glyphs };
    for (theme, colours) in [(Theme::Dark, DARK), (Theme::Light, LIGHT)] {
        assert_eq!(menu_paint::palette(theme).panel, colours.panel);
        let draw = |enabled| {
            let m = [item(Kind::Item, enabled, "AB")];
            let l = layout(&m, menu_paint::content_width(&m, &fonts, 96), 96);
            let mut px = vec![0; (l.size.w * l.size.h) as usize];
            menu_paint::paint(&mut px, &l, &m, Some(0), true, &fonts, &colours);
            px
        };
        let (on, off) = (draw(true), draw(false));
        assert!(on.contains(&colours.text) && !off.contains(&colours.text));
        assert!(on.contains(&colours.accent) && !off.contains(&colours.accent), "a disabled row is never highlighted");
        assert!(on.contains(&colours.panel) && off.contains(&colours.panel));
    }

    // hostile input: short canvas, absurd glyphs, text and DPI
    let wild = Glyphs { cell_h: i32::MAX, adv: vec![i32::MAX; 3], masks: vec![vec![9; 5]] };
    let fonts = Fonts { text: &wild, small: &wild, bold: &wild };
    let m: Vec<Item> = (0..80).map(|_| Item { accel: vec![b'!'; 500], ..item(Kind::Item, true, &"!".repeat(500)) }).collect();
    for dpi in [0, 96, u32::MAX] {
        let mut l = layout(&m, menu_paint::content_width(&m, &fonts, dpi), dpi);
        let mut px = vec![0; 1000];
        menu_paint::paint(&mut px, &l, &m, Some(usize::MAX), true, &fonts, &LIGHT);
        l.size = Size { w: i32::MIN, h: i32::MAX };
        l.panel = Rect { l: i32::MIN, t: i32::MIN, r: i32::MAX, b: i32::MAX };
        menu_paint::paint(&mut px, &l, &m, None, false, &fonts, &DARK);
    }
}
