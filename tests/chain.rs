//! The chain of persistent hints and the detector that waits for a window to settle.
use talaria_core::chain::*;

const HINTABLE: Foreground = Foreground::Hintable;

fn begun() -> Chain {
    let mut c = Chain::new(true);
    c.begin();
    c
}

/// In the gap after a click.
fn in_gap() -> Chain {
    let mut c = begun();
    assert_eq!(c.on_session_ended(End::Action), Step::Wait);
    assert_eq!(c.on_action_done(), Step::Arm);
    c
}

/// The chain has started a session again.
fn rearmed() -> Chain {
    let mut c = in_gap();
    assert_eq!(c.on_timer(HINTABLE), Step::StartSession);
    c
}

#[test]
fn rounds_continue_until_esc() {
    let mut c = begun();
    assert!(c.active());
    for _ in 0..3 {
        assert_eq!(c.on_session_ended(End::Action), Step::Wait);
        assert_eq!(c.on_action_done(), Step::Arm);
        assert_eq!(c.on_timer(HINTABLE), Step::StartSession);
    }
    assert_eq!(c.on_session_ended(End::Closed), Step::Stop);
    assert!(!c.active());
    assert_eq!((c.on_timer(HINTABLE), c.on_action_done()), (Step::Stop, Step::Stop));
    assert!(!c.active());
}

#[test]
fn other_endings_stop_the_chain() {
    for why in [End::Idle, End::ForegroundChanged, End::Hotkey, End::Paused, End::Error, End::Dismissed, End::Closed, End::NoHints] {
        let mut c = begun();
        assert_eq!(c.on_session_ended(why), Step::Stop, "{why:?}");
        assert!(!c.active(), "{why:?}");
    }
}

#[test]
fn one_retry_per_round_when_nothing_is_found() {
    let mut c = rearmed();
    assert!(!c.retry_gap());
    assert_eq!(c.on_session_ended(End::NoHints), Step::Arm);
    assert!(c.active() && c.retry_gap());
    assert_eq!(c.on_timer(HINTABLE), Step::StartSession);
    assert!(!c.retry_gap());
    assert_eq!(c.on_session_ended(End::NoHints), Step::Stop);
    assert!(!c.active() && !c.retry_gap());

    let mut c = rearmed();
    c.on_session_ended(End::NoHints);
    c.on_timer(HINTABLE);
    assert_eq!(c.on_session_ended(End::Action), Step::Wait);
    assert_eq!(c.on_action_done(), Step::Arm);
    assert!(!c.retry_gap());
    assert_eq!(c.on_timer(HINTABLE), Step::StartSession);
    assert_eq!(c.on_session_ended(End::NoHints), Step::Arm);
}

#[test]
fn other_foregrounds_stop_the_chain() {
    for fg in [Foreground::Own, Foreground::Shell, Foreground::None] {
        let mut c = in_gap();
        assert_eq!(c.on_timer(fg), Step::Stop);
        assert!(!c.active());
    }
}

#[test]
fn the_user_takes_over() {
    let mut c = in_gap();
    assert_eq!(c.on_user_input(), Step::Stop);
    assert!(!c.active());
    assert_eq!(c.on_timer(HINTABLE), Step::Stop);
    let mut c = begun();
    assert_eq!(c.on_user_input(), Step::Wait);
    assert!(c.active());
    c.on_session_ended(End::Action);
    assert_eq!(c.on_user_input(), Step::Stop);
    assert!(!c.active());
    assert_eq!(Chain::new(true).on_user_input(), Step::Stop);
}

#[test]
fn the_setting() {
    let mut c = Chain::new(false);
    c.begin();
    assert!(!c.active());
    assert_eq!((c.on_session_ended(End::Action), c.on_action_done(), c.on_timer(HINTABLE)), (Step::Stop, Step::Stop, Step::Stop));

    let mut c = begun();
    c.on_session_ended(End::Action);
    c.set_enabled(false);
    assert_eq!(c.on_action_done(), Step::Stop);
    assert!(!c.active());

    let mut c = in_gap();
    c.set_enabled(false);
    assert_eq!(c.on_timer(HINTABLE), Step::Stop);
    assert!(!c.active());
    c.set_enabled(true);
    c.begin();
    assert!(c.active());
    assert_eq!(c.on_session_ended(End::Action), Step::Wait);
}

#[test]
fn cancel_in_the_gap() {
    let mut c = in_gap();
    assert_eq!(c.cancel(), Step::Stop);
    assert!(!c.active());
    assert_eq!(c.on_timer(HINTABLE), Step::Stop);
}

/// Feeds a sample every POLL_MS and returns the time and state of the decision.
fn settle(signature: impl Fn(u64) -> u64, busy: impl Fn(u64) -> bool, min: u64) -> (u64, Settle) {
    let mut d = Detector::start(0, min);
    let mut t = POLL_MS;
    loop {
        let s = d.on_sample(t, signature(t), busy(t));
        if s != Settle::Waiting {
            return (t, s);
        }
        assert!(t < 1000);
        t += POLL_MS;
    }
}

#[test]
fn settling() {
    let idle = |_| false;
    assert_eq!(settle(|_| 7, idle, MIN_MS), (80, Settle::Settled));
    assert_eq!(settle(|t| if t < 64 { 1 } else { 2 }, idle, MIN_MS), (112, Settle::Settled));
    assert_eq!(settle(|t| t, idle, MIN_MS), (304, Settle::Capped));
    assert_eq!(settle(|_| 5, |_| true, MIN_MS), (304, Settle::Capped));
    assert_eq!(settle(|_| 5, |t| (40..=96).contains(&t), MIN_MS), (144, Settle::Settled));
    assert_eq!(settle(|_| 5, idle, CHROMIUM_MIN_MS), (160, Settle::Settled));
    assert_eq!(settle(|_| 5, idle, 5000), (304, Settle::Capped));
}

#[test]
fn settling_from_any_clock_origin() {
    let mut d = Detector::start(1000, MIN_MS);
    assert_eq!(d.on_sample(1016, 9, false), Settle::Waiting);
    assert_eq!(d.on_sample(1016 + MIN_MS + QUIET_MS, 9, false), Settle::Settled);
}

#[test]
fn a_clock_that_runs_backwards_is_safe() {
    let mut d = Detector::start(1000, 0);
    for t in [10, 900, 999, 0] {
        assert_eq!(d.on_sample(t, 9, false), Settle::Waiting);
    }
    assert_eq!(d.on_sample(1040, 8, false), Settle::Waiting);
    assert_eq!(d.on_sample(1000, 8, false), Settle::Waiting); // before the last change
    assert_eq!(d.on_sample(u64::MAX, 8, false), Settle::Capped);
}

#[test]
fn random_observations() {
    let mut seed = 12345u64;
    let mut rnd = |n: u64| {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (seed >> 33) % n
    };
    for _ in 0..500 {
        let change = 3 * (1 + rnd(11));
        let mut current = 1;
        let samples: Vec<(u64, bool)> = (0..70)
            .map(|_| {
                current += (rnd(change) == 0) as u64;
                (current, rnd(25) == 0)
            })
            .collect();
        let min = [MIN_MS, CHROMIUM_MIN_MS][rnd(2) as usize];
        let at = |t: u64| samples[(t / POLL_MS - 1) as usize];
        let (t, state) = settle(|t| at(t).0, |t| at(t).1, min);
        if state == Settle::Capped {
            assert!((DELAY_MS..DELAY_MS + POLL_MS).contains(&t));
        } else {
            assert!(t >= min && t < DELAY_MS);
            for back in [0, POLL_MS, 2 * POLL_MS] {
                assert!(at(t - back).0 == at(t - back - POLL_MS).0 && !at(t - back).1);
            }
        }
    }
}

#[test]
fn busy_is_more_than_a_tenth_of_a_core() {
    assert!(is_busy(50_000, 16));
    assert!(!is_busy(10_000, 16));
    assert!(!is_busy(16_000, 16) && is_busy(16_001, 16));
    assert!(!is_busy(0, 16));
    assert!(!is_busy(99_999, 0));
    assert!(!is_busy(u64::MAX, u64::MAX));
}
