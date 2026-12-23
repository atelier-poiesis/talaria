//! Persistent hints: when to re-show hints after an action, and when the target has settled.
#[cfg(verus_only)]
use vstd::prelude::*;

#[cfg_attr(verus_only, verus_verify)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum End {
    Dismissed,
    Action,
    Closed,
    Idle,
    ForegroundChanged,
    Hotkey,
    Paused,
    NoHints,
    Error,
}

#[cfg_attr(verus_only, verus_verify)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Foreground {
    Hintable,
    Own,
    Shell,
    None,
}

/// What the caller does next. Stop: no timer, no watcher. Wait: nothing yet. Arm: start the DELAY_MS timer and watch for
/// user input. StartSession: show hints on the foreground window.
#[cfg_attr(verus_only, verus_verify)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Step {
    Stop,
    Wait,
    Arm,
    StartSession,
}

#[cfg_attr(verus_only, verus_verify)]
pub const DELAY_MS: u64 = 300;
#[cfg_attr(verus_only, verus_verify)]
pub const POLL_MS: u64 = 16;
#[cfg_attr(verus_only, verus_verify)]
pub const MIN_MS: u64 = 80;
#[cfg_attr(verus_only, verus_verify)]
pub const CHROMIUM_MIN_MS: u64 = 160;
#[cfg_attr(verus_only, verus_verify)]
pub const QUIET_MS: u64 = 48;

#[cfg_attr(verus_only, verus_verify)]
#[cfg_attr(verus_only, derive(Structural))]
#[derive(Clone, Copy, PartialEq, Eq)]
enum State {
    Off,
    /// Hints of a user-started session are shown.
    InSession,
    /// A label was chosen, the click is running.
    AwaitAction,
    /// Waiting for the timer.
    Gap,
    /// A session started by the chain is running.
    Rearming,
}

#[cfg_attr(verus_only, verus_verify)]
pub struct Chain {
    enabled: bool,
    state: State,
    /// This round's one retry after "no hints" is used up.
    retried: bool,
}

#[cfg(verus_only)]
verus! {

pub enum Ev { SetEnabled(bool), Begin, Cancel, Ended(End), ActionDone, Timer(Foreground), UserInput }

impl Chain {
    pub closed spec fn is_on(self) -> bool { self.state != State::Off }

    pub closed spec fn may_retry(self) -> bool { !self.retried }

    pub closed spec fn in_retry_gap(self) -> bool { self.state == State::Gap && self.retried }

    /// The whole transition table. SetEnabled and Begin report no step; Stop stands in.
    pub closed spec fn next(self, ev: Ev) -> (Chain, Step) {
        let off = (Chain { state: State::Off, ..self }, Step::Stop);
        match ev {
            Ev::SetEnabled(on) => (Chain { enabled: on, ..self }, Step::Stop),
            Ev::Begin => {
                (Chain { state: if self.enabled { State::InSession } else { State::Off }, retried: false, ..self }, Step::Stop)
            },
            Ev::Cancel => off,
            Ev::Ended(why) => if !self.enabled {
                off
            } else if why == End::Action && (self.state == State::InSession || self.state == State::Rearming) {
                (Chain { state: State::AwaitAction, ..self }, Step::Wait)
            } else if why == End::NoHints && self.state == State::Rearming && !self.retried {
                (Chain { state: State::Gap, retried: true, ..self }, Step::Arm)
            } else {
                off
            },
            Ev::ActionDone => if self.state != State::AwaitAction {
                (self, Step::Stop)
            } else if !self.enabled {
                off
            } else {
                (Chain { state: State::Gap, retried: false, ..self }, Step::Arm)
            },
            Ev::Timer(fg) => if self.state == State::Gap && self.enabled && fg == Foreground::Hintable {
                (Chain { state: State::Rearming, ..self }, Step::StartSession)
            } else {
                off
            },
            Ev::UserInput => match self.state {
                State::Off | State::Gap | State::AwaitAction => off,
                State::InSession | State::Rearming => (self, Step::Wait),
            },
        }
    }

    /// State after a sequence of events.
    pub open spec fn run(self, evs: Seq<Ev>) -> Chain
        decreases evs.len(),
    {
        if evs.len() == 0 { self } else { self.next(evs[0]).0.run(evs.drop_first()) }
    }

    /// How often a session that found nothing is retried during `evs`.
    pub open spec fn retries(self, evs: Seq<Ev>) -> nat
        decreases evs.len(),
    {
        if evs.len() == 0 {
            0
        } else {
            let (c, step) = self.next(evs[0]);
            (if evs[0] is Ended && step == Step::Arm { 1nat } else { 0 }) + c.retries(evs.drop_first())
        }
    }

    /// Without a new activation or a performed click in between, there is at most one retry.
    pub proof fn at_most_one_retry(self, evs: Seq<Ev>)
        requires
            forall|i: int| 0 <= i < evs.len() ==> !(#[trigger] evs[i] is Begin) && !(evs[i] is ActionDone),
        ensures
            self.retries(evs) <= if self.may_retry() { 1nat } else { 0 },
        decreases evs.len(),
    {
        if evs.len() > 0 {
            let rest = evs.drop_first();
            assert(!(evs[0] is Begin) && !(evs[0] is ActionDone));
            assert forall|i: int| 0 <= i < rest.len() implies !(#[trigger] rest[i] is Begin) && !(rest[i] is ActionDone) by {
                assert(rest[i] == evs[i + 1]);
            }
            self.next(evs[0]).0.at_most_one_retry(rest);
        }
    }

    /// Once off, only the user's next activation turns the chain on again, and until then no step does anything.
    pub proof fn off_stays_off(self, evs: Seq<Ev>)
        requires
            !self.is_on(),
            forall|i: int| 0 <= i < evs.len() ==> !(#[trigger] evs[i] is Begin),
        ensures
            !self.run(evs).is_on(),
            evs.len() > 0 ==> self.run(evs.drop_last()).next(evs.last()).1 == Step::Stop,
        decreases evs.len(),
    {
        if evs.len() > 0 {
            let rest = evs.drop_first();
            assert(!(evs[0] is Begin));
            assert forall|i: int| 0 <= i < rest.len() implies !(#[trigger] rest[i] is Begin) by {
                assert(rest[i] == evs[i + 1]);
            }
            self.next(evs[0]).0.off_stays_off(rest);
            if rest.len() > 0 {
                assert(evs.drop_last().drop_first() =~= rest.drop_last());
            }
        }
    }
}

}

#[cfg_attr(verus_only, verus_verify)]
impl Chain {
    #[cfg_attr(verus_only, verus_spec(r => ensures !r.is_on()))]
    pub fn new(enabled: bool) -> Chain {
        Chain { enabled, state: State::Off, retried: false }
    }

    /// Turning it off ends the chain at its next decision.
    #[cfg_attr(verus_only, verus_spec(ensures *final(self) == old(self).next(Ev::SetEnabled(on)).0))]
    pub fn set_enabled(&mut self, on: bool) {
        self.enabled = on;
    }

    /// Hints are shown, or the chain is waiting to show them again.
    #[cfg_attr(verus_only, verus_spec(r => ensures r == self.is_on()))]
    pub fn active(&self) -> bool {
        self.state != State::Off
    }

    /// The current wait follows a session without hints: it lasts the full DELAY_MS, without early settling.
    #[cfg_attr(verus_only, verus_spec(r => ensures r == self.in_retry_gap()))]
    pub fn retry_gap(&self) -> bool {
        self.state == State::Gap && self.retried
    }

    /// The user opened hints.
    #[cfg_attr(verus_only, verus_spec(ensures *final(self) == old(self).next(Ev::Begin).0))]
    pub fn begin(&mut self) {
        self.retried = false;
        self.state = if self.enabled { State::InSession } else { State::Off };
    }

    #[cfg_attr(verus_only, verus_spec(r => ensures
        !final(self).is_on(),
        r == Step::Stop,
        (*final(self), r) == old(self).next(Ev::Cancel),
    ))]
    pub fn cancel(&mut self) -> Step {
        self.state = State::Off;
        Step::Stop
    }

    #[cfg_attr(verus_only, verus_spec(r => ensures (*final(self), r) == old(self).next(Ev::Ended(why))))]
    pub fn on_session_ended(&mut self, why: End) -> Step {
        let shown = self.state == State::InSession || self.state == State::Rearming;
        match why {
            End::Action if self.enabled && shown => {
                self.state = State::AwaitAction;
                Step::Wait
            }
            End::NoHints if self.enabled && self.state == State::Rearming && !self.retried => {
                self.retried = true;
                self.state = State::Gap;
                Step::Arm
            }
            _ => self.cancel(),
        }
    }

    /// The click of the chosen label has been performed.
    #[cfg_attr(verus_only, verus_spec(r => ensures (*final(self), r) == old(self).next(Ev::ActionDone)))]
    pub fn on_action_done(&mut self) -> Step {
        if self.state != State::AwaitAction {
            return Step::Stop;
        }
        if !self.enabled {
            return self.cancel();
        }
        self.retried = false;
        self.state = State::Gap;
        Step::Arm
    }

    #[cfg_attr(verus_only, verus_spec(r => ensures (*final(self), r) == old(self).next(Ev::Timer(fg))))]
    pub fn on_timer(&mut self, fg: Foreground) -> Step {
        match fg {
            Foreground::Hintable if self.enabled && self.state == State::Gap => {
                self.state = State::Rearming;
                Step::StartSession
            }
            _ => self.cancel(),
        }
    }

    /// A physical key or mouse button while no hints are shown: the user is driving.
    #[cfg_attr(verus_only, verus_spec(r => ensures (*final(self), r) == old(self).next(Ev::UserInput)))]
    pub fn on_user_input(&mut self) -> Step {
        match self.state {
            State::InSession | State::Rearming => Step::Wait,
            _ => self.cancel(),
        }
    }
}

#[cfg_attr(verus_only, verus_verify)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Settle {
    Waiting,
    Settled,
    Capped,
}

/// Ends the wait after a click early: once the target was quiet for QUIET_MS, but not before the minimum.
#[cfg_attr(verus_only, verus_verify)]
pub struct Detector {
    start: u64,
    min: u64,
    last_change: u64,
    last_signature: u64,
    /// There was a first sample; it is only a baseline and counts as a change.
    sampled: bool,
}

#[cfg(verus_only)]
verus! {

pub struct Sample { pub now: u64, pub signature: u64, pub busy: bool }

impl Detector {
    pub closed spec fn started(self) -> int { self.start as int }

    pub closed spec fn minimum(self) -> int { self.min as int }

    pub closed spec fn fresh(self) -> bool { !self.sampled }

    #[verifier::type_invariant]
    pub closed spec fn ok(self) -> bool { self.min <= DELAY_MS }

    pub closed spec fn sample(self, s: Sample) -> (Detector, Settle) {
        let changed = !self.sampled || s.signature != self.last_signature || s.busy;
        let last = if changed { s.now } else { self.last_change };
        let elapsed = s.now - self.start;
        (
            Detector { last_change: last, last_signature: s.signature, sampled: true, ..self },
            if elapsed >= DELAY_MS {
                Settle::Capped
            } else if elapsed >= self.min && s.now - last >= QUIET_MS {
                Settle::Settled
            } else {
                Settle::Waiting
            },
        )
    }

    pub open spec fn run(self, s: Seq<Sample>) -> Detector
        decreases s.len(),
    {
        if s.len() == 0 { self } else { self.run(s.drop_last()).sample(s.last()).0 }
    }

    /// Settled means: every sample of the last QUIET_MS looked the same as the one before it and was not busy.
    pub proof fn settled_means_quiet(self, s: Seq<Sample>, k: int)
        requires
            self.fresh(),
            s.len() > 0,
            forall|i: int, j: int| 0 <= i <= j < s.len() ==> (#[trigger] s[i]).now <= (#[trigger] s[j]).now,
            self.run(s.drop_last()).sample(s.last()).1 == Settle::Settled,
            0 <= k < s.len(),
            s[k].now > s.last().now - QUIET_MS,
        ensures
            k > 0 && s[k].signature == s[k - 1].signature && !s[k].busy,
    {
        self.changes_are_seen(s, k);
    }

    proof fn changes_are_seen(self, s: Seq<Sample>, k: int)
        requires
            self.fresh(),
            0 <= k < s.len(),
            forall|i: int, j: int| 0 <= i <= j < s.len() ==> (#[trigger] s[i]).now <= (#[trigger] s[j]).now,
        ensures
            self.run(s).sampled,
            self.run(s).last_signature == s.last().signature,
            k == 0 || s[k].signature != s[k - 1].signature || s[k].busy ==> s[k].now <= self.run(s).last_change,
        decreases s.len(),
    {
        let p = s.drop_last();
        reveal_with_fuel(Detector::run, 2);
        if p.len() > 0 {
            assert(p.last() == s[s.len() - 2]);
            assert forall|i: int, j: int| 0 <= i <= j < p.len() implies (#[trigger] p[i]).now <= (#[trigger] p[j]).now by {
                assert(p[i] == s[i] && p[j] == s[j]);
            }
            self.changes_are_seen(p, if k < p.len() { k } else { 0 });
            assert(s[k].now <= s.last().now);
        }
    }
}

}

#[cfg_attr(verus_only, verus_verify)]
impl Detector {
    /// The minimum is capped at DELAY_MS.
    #[cfg_attr(verus_only, verus_spec(r => ensures
        r.fresh(),
        r.started() == now_ms,
        r.minimum() == if min_ms < DELAY_MS { min_ms } else { DELAY_MS },
    ))]
    pub fn start(now_ms: u64, min_ms: u64) -> Detector {
        let min = if min_ms < DELAY_MS { min_ms } else { DELAY_MS };
        Detector { start: now_ms, min, last_change: now_ms, last_signature: 0, sampled: false }
    }

    /// A clock that runs backwards counts as "nothing has elapsed".
    #[cfg_attr(verus_only, verus_spec(r => ensures
        (*final(self), r) == old(self).sample(Sample { now: now_ms, signature, busy }),
        final(self).started() == old(self).started(),
        final(self).minimum() == old(self).minimum(),
        r != Settle::Waiting ==> now_ms - old(self).started() >= old(self).minimum(),
        r == Settle::Capped <==> now_ms - old(self).started() >= DELAY_MS,
    ))]
    pub fn on_sample(&mut self, now_ms: u64, signature: u64, busy: bool) -> Settle {
        proof! { use_type_invariant(&*self); }
        if !self.sampled || signature != self.last_signature || busy {
            self.last_change = now_ms;
        }
        self.sampled = true;
        self.last_signature = signature;
        if now_ms < self.start {
            return Settle::Waiting;
        }
        let elapsed = now_ms - self.start;
        if elapsed >= DELAY_MS {
            Settle::Capped
        } else if elapsed >= self.min && now_ms >= self.last_change && now_ms - self.last_change >= QUIET_MS {
            Settle::Settled
        } else {
            Settle::Waiting
        }
    }
}

/// CPU time used between two samples above 10% of one core.
#[cfg_attr(verus_only, verus_spec(r => ensures r == (elapsed_ms > 0 && cpu_delta_100ns > elapsed_ms * 1000)))]
pub fn is_busy(cpu_delta_100ns: u64, elapsed_ms: u64) -> bool {
    elapsed_ms > 0 && cpu_delta_100ns as u128 > elapsed_ms as u128 * 1000
}
