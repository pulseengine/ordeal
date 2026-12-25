//! The wall-clock deadline of one bounded call (issue #375, crate-internal).
//!
//! [`crate::Solver::check_with_deadline`] and
//! [`crate::Solver::check_sliver_with_deadline`] promise that the deadline
//! bounds the WHOLE call: array elimination, lowering to the term DAG,
//! bit-blasting, Tseitin, loading the clause database and the search. Each
//! of those phases carries one [`Clock`] and charges it with the work it has
//! done; the clock reads the system time only once every [`STRIDE`] units,
//! so the cost of looking is negligible next to the work between looks.
//!
//! An expired clock is [`Expired`], an error every phase propagates to the
//! public entry points, which turn it into `CheckResult::Unknown` — sound
//! by construction (no verdict is claimed), and never an unchecked `Unsat`
//! or `Sat`. A call without a deadline carries [`Clock::unbounded`], which
//! never reads the time and never expires: the unbounded entry points are
//! unchanged.
//!
//! What a clock cannot interrupt is a single call into the trusted
//! `ordeal-lrat` kernel (`encode`, `compact`, `tseitin`, and the trusted
//! re-check that gates every verdict): those run to completion once
//! started, and the clock is consulted before each. They are linear in the
//! query, and their cost is part of the slack the tests measure.

use std::time::Instant;

/// Work units between two reads of the system clock. A unit is one cheap
/// step of a phase (a term node lowered, an AIG gate hinted, a clause
/// loaded, a literal propagated): a few nanoseconds to a few microseconds,
/// so a stride is well under a millisecond of work while the clock read it
/// amortizes is tens of nanoseconds.
pub(crate) const STRIDE: u64 = 4096;

/// The deadline passed: the call must answer `Unknown`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Expired;

/// A deadline and the work charged against it since the last look.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Clock {
    at: Option<Instant>,
    /// Units charged since the clock was last read.
    pending: u64,
}

impl Default for Clock {
    fn default() -> Self {
        Clock::unbounded()
    }
}

impl Clock {
    /// No deadline: [`Clock::charge`] and [`Clock::check`] always succeed
    /// without reading the time.
    pub(crate) fn unbounded() -> Self {
        Clock {
            at: None,
            pending: 0,
        }
    }

    /// A deadline at `at`.
    pub(crate) fn until(at: Instant) -> Self {
        Clock {
            at: Some(at),
            pending: 0,
        }
    }

    /// Whether this clock has a deadline at all. A pass that must do extra
    /// bookkeeping only to know what to charge (the per-subterm sizes of
    /// `DagBuilder::assert_root_until`, #387) skips it when there is none.
    pub(crate) fn is_bounded(&self) -> bool {
        self.at.is_some()
    }

    /// Charge `units` of work; once [`STRIDE`] units have accumulated, read
    /// the time and fail if the deadline has passed. A call whose whole
    /// work stays under one stride never reads the time, so a query small
    /// enough to decide outright is decided under any deadline.
    #[inline]
    pub(crate) fn charge(&mut self, units: u64) -> Result<(), Expired> {
        let Some(at) = self.at else {
            return Ok(());
        };
        self.pending = self.pending.saturating_add(units);
        if self.pending < STRIDE {
            return Ok(());
        }
        self.pending = 0;
        Self::read(at)
    }

    /// One read of the system clock against the deadline `at`.
    #[inline]
    fn read(at: Instant) -> Result<(), Expired> {
        #[cfg(test)]
        if reads::bump() {
            return Err(Expired);
        }
        if Instant::now() >= at {
            Err(Expired)
        } else {
            Ok(())
        }
    }

    /// Charge one unit.
    #[inline]
    pub(crate) fn tick(&mut self) -> Result<(), Expired> {
        self.charge(1)
    }

    /// Read the time now, regardless of the work charged (the SAT search's
    /// per-conflict site, where a conflict analysis dwarfs the read).
    #[inline]
    pub(crate) fn check(&mut self) -> Result<(), Expired> {
        let Some(at) = self.at else {
            return Ok(());
        };
        Self::read(at)
    }
}

/// How many times this thread read the clock, and a forced expiry at a
/// chosen read (test builds only). Counting reads checks the charges
/// without timing anything, so it gives the same answer on any machine
/// (#393).
#[cfg(test)]
pub(crate) mod reads {
    use std::cell::Cell;

    thread_local! {
        static READS: Cell<u64> = const { Cell::new(0) };
        static EXPIRE_AT: Cell<Option<u64>> = const { Cell::new(None) };
    }

    /// Count one read; `true` when this read is forced to find the deadline
    /// passed.
    pub(super) fn bump() -> bool {
        READS.with(|c| c.set(c.get() + 1));
        EXPIRE_AT.with(|e| e.get().is_some_and(|at| READS.with(|c| c.get()) >= at))
    }

    /// Run `f` with the deadline passed from its `k`-th clock read on.
    pub(crate) fn expiring_at<R>(k: u64, f: impl FnOnce() -> R) -> R {
        EXPIRE_AT.with(|e| e.set(Some(count() + k)));
        let r = f();
        EXPIRE_AT.with(|e| e.set(None));
        r
    }

    /// Clock reads on this thread so far.
    pub(crate) fn count() -> u64 {
        READS.with(|c| c.get())
    }
}

/// CPU time of this thread (test builds only): the stopwatch of the deadline
/// tests. Unlike wall time it does not advance while the thread is preempted,
/// so a busy machine cannot fail them (#393). It cannot see waiting either;
/// the bounded call takes no lock, sleeps nowhere and does no I/O.
#[cfg(test)]
pub(crate) mod cpu {
    use std::time::Duration;

    #[cfg(any(target_os = "macos", target_os = "linux"))]
    fn now() -> Duration {
        use std::ffi::{c_int, c_long};

        #[repr(C)]
        struct Timespec {
            sec: c_long,
            nsec: c_long,
        }
        unsafe extern "C" {
            fn clock_gettime(id: c_int, at: *mut Timespec) -> c_int;
        }
        // CLOCK_THREAD_CPUTIME_ID
        const THREAD: c_int = if cfg!(target_os = "macos") { 16 } else { 3 };
        const { assert!(size_of::<c_long>() == 8, "64-bit timespec only") };
        let mut t = Timespec { sec: 0, nsec: 0 };
        // SAFETY: `t` is a valid, writable timespec of the platform's layout
        // (two 64-bit integers, asserted above) for the whole call.
        let rc = unsafe { clock_gettime(THREAD, &mut t) };
        assert_eq!(rc, 0, "no thread CPU clock");
        Duration::new(t.sec as u64, t.nsec as u32)
    }

    /// Run `f` once; the CPU time it took, and its result.
    #[cfg(any(target_os = "macos", target_os = "linux"))]
    pub(crate) fn timed<R>(f: impl FnOnce() -> R) -> (Duration, R) {
        let start = now();
        let r = f();
        (now() - start, r)
    }

    /// No thread CPU clock bound here: wall time.
    #[cfg(not(any(target_os = "macos", target_os = "linux")))]
    pub(crate) fn timed<R>(f: impl FnOnce() -> R) -> (Duration, R) {
        let start = std::time::Instant::now();
        let r = f();
        (start.elapsed(), r)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The stopwatch sees work and not waiting; a stopwatch that stood still
    /// would pass every deadline test.
    #[cfg(any(target_os = "macos", target_os = "linux"))]
    #[test]
    fn cpu_time_counts_work_and_not_waiting() {
        let nap = Duration::from_millis(200);
        let (slept, ()) = cpu::timed(|| std::thread::sleep(nap));
        assert!(slept < nap / 4, "a {nap:?} sleep counted as {slept:?}");
        let (spun, wall) = cpu::timed(|| {
            let start = Instant::now();
            let mut x = 1u64;
            for i in 0..20_000_000u64 {
                x = std::hint::black_box(x.wrapping_mul(i | 1));
            }
            start.elapsed()
        });
        assert!(
            spun > Duration::from_millis(1),
            "a busy loop counted as {spun:?}"
        );
        assert!(
            spun <= wall + Duration::from_millis(5),
            "{spun:?} CPU in {wall:?}"
        );
    }
    use std::time::Duration;

    #[test]
    fn unbounded_never_expires() {
        let mut c = Clock::unbounded();
        assert_eq!(c.charge(u64::MAX), Ok(()));
        assert_eq!(c.check(), Ok(()));
    }

    #[test]
    fn a_passed_deadline_is_seen_once_a_stride_is_charged() {
        let mut c = Clock::until(Instant::now() - Duration::from_millis(1));
        // Under one stride the time is not read: small work is never cut.
        assert_eq!(c.charge(STRIDE - 1), Ok(()));
        assert_eq!(c.tick(), Err(Expired));
        assert_eq!(c.check(), Err(Expired));
    }

    #[test]
    fn a_future_deadline_does_not_expire() {
        let mut c = Clock::until(Instant::now() + Duration::from_secs(3600));
        for _ in 0..4 * STRIDE {
            assert_eq!(c.tick(), Ok(()));
        }
        assert_eq!(c.check(), Ok(()));
    }
}
