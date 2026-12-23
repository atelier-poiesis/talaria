//! Key handling, including a comparison with a simple model that works on strings.
use std::collections::HashSet;
use talaria_core::input::{Decision, Event, Input, Mod};
use talaria_core::labels::Labels;

const AB: &[u8] = b"sadfjklewcmpgh";
const ESC: u32 = 0x1B;
const BACK: u32 = 0x08;
const SWALLOWED: Decision = Decision { swallow: true, event: Event::None };
const PASSED: Decision = Decision { swallow: false, event: Event::None };
const REDRAW: Decision = Decision { swallow: true, event: Event::Redraw };
const CLOSE: Decision = Decision { swallow: true, event: Event::Close };

fn input(count: usize) -> Input {
    Input::new(Labels::new(count, AB), false, false, false, false)
}

fn key(c: char) -> u32 {
    c.to_ascii_uppercase() as u32
}

fn done(index: usize, kind: Mod) -> Decision {
    Decision { swallow: true, event: Event::Complete { index, kind } }
}

#[test]
fn narrow_backspace_complete() {
    let mut h = input(20); // ss sa sd .. (s*14, a*6)
    assert_eq!((h.typed_len(), h.matching()), (0, (0, 20)));
    assert_eq!(h.on_key(key('s'), true), REDRAW);
    assert_eq!((h.typed_len(), h.matching()), (1, (0, 14)));
    assert_eq!(h.on_key(BACK, true), REDRAW);
    assert_eq!((h.typed_len(), h.matching()), (0, (0, 20)));
    assert_eq!(h.on_key(BACK, true), SWALLOWED);
    assert_eq!(h.on_key(key('a'), true), REDRAW);
    assert_eq!(h.matching(), (14, 20));
    h.on_key(BACK, true);
    h.on_key(key('s'), true);
    assert_eq!(h.on_key(key('d'), true), done(2, Mod::None));
    assert_eq!((h.typed_len(), h.matching()), (2, (2, 3)));
}

#[test]
fn click_kind_follows_the_modifiers() {
    for (keys, kind) in [(&[0xA0][..], Mod::Right), (&[0xA3], Mod::Double), (&[0xA2, 0xA1], Mod::Right), (&[0xA4], Mod::None)] {
        let mut h = input(20);
        h.on_key(key('s'), true);
        for &k in keys {
            assert!(!h.on_key(k, true).swallow);
        }
        assert_eq!(h.on_key(key('d'), true), done(2, kind));
    }
    // held when the hints open, released before the label is complete
    let mut h = Input::new(Labels::new(5, AB), true, false, true, false);
    assert_eq!(h.modifier(), Mod::Right);
    assert_eq!(h.on_key(0xA0, false).event, Event::Redraw);
    assert_eq!(h.modifier(), Mod::Double);
    assert_eq!(h.on_key(key('j'), true), done(4, Mod::Double));
}

#[test]
fn keys_that_close() {
    for vk in [ESC, key('q'), 0x20, 0x70, key('1'), 0xC0, 0, 255, 256, 0x141, u32::MAX] {
        for typed in [false, true] {
            let mut h = input(20);
            if typed {
                h.on_key(key('s'), true);
            }
            assert_eq!(h.on_key(vk, true), CLOSE, "{vk:#x}");
            assert_eq!(h.on_key(vk, false), SWALLOWED, "{vk:#x}");
            assert_eq!(h.on_key(vk, false), PASSED, "{vk:#x}");
        }
    }
}

#[test]
fn modifiers_pass_and_redraw_only_on_change() {
    let mut h = input(20);
    let pass_redraw = Decision { swallow: false, event: Event::Redraw };
    for vk in [0x12, 0xA4, 0xA5, 0x5B, 0x5C] {
        assert_eq!((h.on_key(vk, true), h.on_key(vk, false)), (PASSED, PASSED));
    }
    assert_eq!(h.on_key(0xA2, true), pass_redraw);
    assert_eq!(h.on_key(0xA2, true), PASSED); // auto-repeat
    assert_eq!(h.on_key(0xA3, true), PASSED);
    assert_eq!(h.on_key(0xA2, false), PASSED); // the right one is still down
    assert_eq!(h.on_key(0x10, true), pass_redraw);
    assert_eq!(h.modifier(), Mod::Right);
    assert_eq!(h.on_key(0xA0, false), PASSED); // 0x10 set both sides
    assert_eq!(h.on_key(0x10, false), pass_redraw);
    assert_eq!(h.modifier(), Mod::Double);
    assert_eq!(h.on_key(0x11, false), pass_redraw);
    assert_eq!(h.modifier(), Mod::None);
}

#[test]
fn a_letter_without_a_label_is_ignored() {
    let mut h = input(20); // the last label is "ak"
    h.on_key(key('a'), true);
    assert_eq!(h.on_key(key('h'), true), SWALLOWED);
    assert_eq!((h.typed_len(), h.matching()), (1, (14, 20)));
    let mut h = input(0);
    assert_eq!(h.matching(), (0, 0));
    assert_eq!(h.on_key(key('s'), true), SWALLOWED);
    assert_eq!(h.on_key(ESC, true), CLOSE);
}

#[test]
fn single_letter_labels_complete_at_once() {
    assert_eq!(input(5).on_key(key('j'), true), done(4, Mod::None));
}

#[test]
fn everything_is_swallowed_after_the_end() {
    let mut h = input(5);
    h.on_key(key('j'), true);
    for vk in [ESC, BACK, key('s'), 0x20, 0xC0] {
        assert_eq!((h.on_key(vk, true), h.on_key(vk, false)), (SWALLOWED, SWALLOWED));
    }
    assert!(!h.on_key(0xA0, true).swallow);
    assert_eq!(h.on_key(key('j'), false), SWALLOWED);
    assert_eq!(h.on_key(key('j'), false), PASSED);
}

#[test]
fn only_swallowed_keys_lose_their_key_up() {
    let mut h = input(20);
    assert_eq!(h.on_key(0xC0, false), PASSED); // the hotkey's own key-up
    h.on_key(key('s'), true);
    h.on_key(key('a'), true);
    assert_eq!(h.on_key(key('d'), false), PASSED);
    assert_eq!(h.on_key(key('s'), false), SWALLOWED);
    assert_eq!(h.on_key(key('a'), false), SWALLOWED);
}

/// The same behaviour over real strings.
struct Model {
    labels: Vec<String>,
    alphabet: String,
    typed: String,
    mods: [bool; 4],
    down: HashSet<u32>,
    finishing: bool,
}

impl Model {
    fn kind(&self) -> Mod {
        match self.mods {
            [true, ..] | [_, true, ..] => Mod::Right,
            [_, _, true, _] | [.., true] => Mod::Double,
            _ => Mod::None,
        }
    }

    fn on_key(&mut self, vk: u32, down: bool) -> Decision {
        let before = self.kind();
        for (i, keys) in [[0xA0, 0x10], [0xA1, 0x10], [0xA2, 0x11], [0xA3, 0x11]].iter().enumerate() {
            if keys.contains(&vk) {
                self.mods[i] = down;
            }
        }
        if matches!(vk, 0x10..=0x12 | 0xA0..=0xA5 | 0x5B | 0x5C) {
            return Decision { swallow: false, event: if self.kind() == before { Event::None } else { Event::Redraw } };
        }
        if !down {
            return Decision { swallow: self.down.remove(&vk), event: Event::None };
        }
        self.down.insert(vk);
        let event = if self.finishing { Event::None } else { self.press(vk) };
        self.finishing |= matches!(event, Event::Close | Event::Complete { .. });
        Decision { swallow: true, event }
    }

    fn press(&mut self, vk: u32) -> Event {
        if vk == BACK {
            return if self.typed.pop().is_some() { Event::Redraw } else { Event::None };
        }
        let c = char::from_u32(vk).filter(char::is_ascii_alphanumeric).filter(|c| !c.is_ascii_lowercase());
        let Some(c) = c.map(|c| c.to_ascii_lowercase()).filter(|&c| self.alphabet.contains(c)) else {
            return Event::Close;
        };
        let next = format!("{}{c}", self.typed);
        let Some(index) = self.labels.iter().position(|l| l.starts_with(&next)) else {
            return Event::None;
        };
        self.typed = next;
        if self.typed.len() == self.labels[0].len() {
            Event::Complete { index, kind: self.kind() }
        } else {
            Event::Redraw
        }
    }
}

#[test]
fn random_keys_behave_like_the_model() {
    let mut seed = 12345u64;
    let mut rnd = |n: usize| {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (seed >> 33) as usize % n
    };
    for trial in 0..3000 {
        let alphabet = [&b"ab"[..], b"abc", AB, b"abcdefghijklmnopqrstuvwxyz0123456789"][trial % 4];
        let count = [0, 1, 2, 5, 20, 200, 1500][rnd(7)];
        let l = Labels::new(count, alphabet);
        let labels = (0..l.count()).map(|i| (0..l.len()).map(|p| l.alphabet()[l.digit(i, p)] as char).collect()).collect();
        let mods = [rnd(8) == 0, rnd(8) == 0, rnd(8) == 0, rnd(8) == 0];
        let mut new = Input::new(l, mods[0], mods[1], mods[2], mods[3]);
        let alphabet = String::from_utf8(alphabet.to_vec()).unwrap();
        let mut model = Model { labels, alphabet, typed: String::new(), mods, down: HashSet::new(), finishing: false };
        for _ in 0..40 {
            let vk = match rnd(20) {
                0 => rnd(256) as u32,
                1..=3 => BACK,
                4 => [0x10, 0x11, 0x12, 0x5B][rnd(4)],
                5..=7 => 0xA0 + rnd(6) as u32,
                _ => key(model.alphabet.as_bytes()[rnd(model.alphabet.len())] as char),
            };
            let down = rnd(3) > 0;
            assert_eq!(new.on_key(vk, down), model.on_key(vk, down), "vk {vk:#x} down {down} typed {}", model.typed);
            assert_eq!((new.typed_len(), new.modifier()), (model.typed.len(), model.kind()));
            let (start, end) = new.matching();
            for (i, s) in model.labels.iter().enumerate() {
                assert_eq!(s.starts_with(&model.typed), start <= i && i < end);
            }
        }
    }
}
