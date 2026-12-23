//! Labels: unique, equally long, as short as possible, in counting order.
use std::collections::HashSet;
use talaria_core::labels::{normalize, Labels, MAX_COUNT};

const AB: &[u8] = b"sadfjklewcmpgh";

fn text(l: &Labels, i: usize) -> String {
    (0..l.len()).map(|p| l.alphabet()[l.digit(i, p)] as char).collect()
}

fn all(count: usize, alphabet: &[u8]) -> Vec<String> {
    let l = Labels::new(count, alphabet);
    (0..l.count()).map(|i| text(&l, i)).collect()
}

#[test]
fn unique_equal_length_and_shortest() {
    for n in [1, 2, 13, 14, 15, 100, 196, 197, 600, 2744, 2745, 5000] {
        let l = all(n, AB);
        assert_eq!(l.len(), n);
        assert_eq!(l.iter().collect::<HashSet<_>>().len(), n, "unique {n}");
        let (mut len, mut cap) = (1, 14);
        while cap < n {
            cap *= 14;
            len += 1;
        }
        assert!(l.iter().all(|s| s.len() == len), "length {n}");
    }
}

/// Labels count up like numbers, with the first letter of the alphabet as zero.
#[test]
fn labels_count_up() {
    for alphabet in [AB, b"ab", b"abc", b"abcdefghijklmnopqrstuvwxyz0123456789"] {
        for count in [1, 2, 3, 4, 5, 36, 37, 1296, 1297, 4999] {
            let labels = all(count, alphabet);
            for (i, s) in labels.iter().enumerate() {
                let mut want = vec![0; s.len()];
                let mut v = i;
                for c in want.iter_mut().rev() {
                    *c = alphabet[v % alphabet.len()];
                    v /= alphabet.len();
                }
                assert_eq!(s.as_bytes(), want);
            }
        }
    }
}

#[test]
fn known_labels() {
    assert_eq!(all(14, AB)[13], "h");
    let l = all(15, AB);
    assert_eq!((l[0].as_str(), l[14].as_str()), ("ss", "as"));
    let l = all(3, b"ab");
    assert_eq!((l[0].as_str(), l[2].as_str()), ("aa", "ba"));
    assert!(all(0, AB).is_empty());
    assert_eq!(Labels::new(0, AB).len(), 1);
}

#[test]
fn normalizes_the_alphabet() {
    assert_eq!(normalize(b"SaSd!x"), b"sadx");
    for short in [&b""[..], b"a", b"AAaa", b"-- !", "\u{e4}\u{f6}\u{212a}".as_bytes()] {
        assert_eq!(normalize(short), AB);
    }
    let every: Vec<u8> = (0..=255).chain(0..=255).collect();
    assert_eq!(normalize(&every), b"0123456789abcdefghijklmnopqrstuvwxyz");
}

#[test]
fn any_input_is_safe() {
    let l = Labels::new(usize::MAX, b"ab");
    assert_eq!((l.count(), l.len()), (MAX_COUNT, 13));
    assert_eq!(l.digit(MAX_COUNT, 0), 0);
    assert_eq!(l.digit(0, 13), 0);
    assert_eq!(l.digit(usize::MAX, usize::MAX), 0);
    let c = l.clone();
    assert_eq!((c.count(), c.len(), c.alphabet()), (l.count(), l.len(), l.alphabet()));
}
