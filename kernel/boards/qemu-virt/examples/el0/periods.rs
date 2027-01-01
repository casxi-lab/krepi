//! The entries from EL0 by replenishment period, which the image `budget-schedule`
//! records and judges. It is plain code, with host tests.
//!
//! Feature: krepi.kernel.scheduling
//!
//! The root is the thread 0 and creates its children from the highest class down, so a
//! lower class has a higher number. An entry counts for the period of the ledger in which
//! its dispatch began. The deadline of a dispatch, later than its start and at the latest
//! the end of that period, gives it, however late an interrupt comes: the thread that
//! runs at the start of a period has that entry in the one before. The judgement needs
//! every thread to spin. A stop of the host makes an interrupt late, for which the thread
//! pays, and so only takes periods from the count.

/// The threads, one of each class.
const THREADS: usize = 3;
/// The periods that must count, and the number of the one that ends the judgement, at 10 s.
const NEEDED: u64 = 4;
const LIMIT: u64 = 100;

/// What the judgement has seen since it began, the first four fields in this period.
#[derive(Default)]
struct Watch {
    /// Whether the period began after the judgement.
    whole: bool,
    /// The time of the first entry of each thread, and whether its last is an early interrupt.
    first: [Option<u64>; THREADS],
    early: [bool; THREADS],
    /// The timer interrupts of the highest class.
    interrupts: u64,
    /// Whether each thread has stopped early, entered later, and run beyond its budget.
    stopped: [bool; THREADS],
    resumed: [bool; THREADS],
    beyond: [bool; THREADS],
    /// Whether a thread has entered after one of a lower class, and the periods that count.
    disordered: bool,
    counted: u64,
}

/// The record.
#[derive(Default)]
pub struct Periods {
    /// The epoch, the period and the time slice, in ticks.
    schedule: [u64; 3],
    /// The budget of each thread, the cap of its class.
    budgets: [u64; THREADS],
    last: [u64; 2],
    /// The number of the period.
    number: u64,
    watch: Watch,
}

impl Periods {
    /// The record without an entry.
    pub fn new(schedule: [u64; 3], budgets: [u64; THREADS]) -> Periods {
        let mut periods = Periods::default();
        (periods.schedule, periods.budgets) = (schedule, budgets);
        periods
    }

    /// Notes the entry of `thread` at `now`, an `interrupt` or not, from a dispatch with
    /// the deadline `deadline`. It gives the entry before: twice the number of its
    /// thread, with 1 more for an interrupt, and the deadline of its dispatch.
    pub fn enter(&mut self, thread: usize, interrupt: bool, now: u64, deadline: u64) -> [u64; 2] {
        let [epoch, period, _] = self.schedule;
        let number = (deadline - 1 - epoch) / period;
        if number != self.number {
            self.close();
            self.number = number;
        }
        let watch = &mut self.watch;
        if watch.whole && thread < THREADS {
            let first = *watch.first[thread].get_or_insert(now);
            watch.early[thread] = interrupt && now < epoch + (number + 1) * period;
            watch.interrupts += u64::from(interrupt && thread == 0);
            watch.resumed[thread] |= watch.stopped[thread];
            watch.beyond[thread] |= deadline > first + self.budgets[thread];
            watch.disordered |= watch.first[thread + 1..].iter().any(Option::is_some);
        }
        let entry = [2 * thread as u64 + u64::from(interrupt), deadline];
        core::mem::replace(&mut self.last, entry)
    }

    /// Ends the period. It counts when each thread has entered and the highest class has
    /// stopped after every slice of its budget, of which a late interrupt takes one.
    fn close(&mut self) {
        let (watch, slices) = (&mut self.watch, self.budgets[0].div_ceil(self.schedule[2]));
        for (stopped, early) in watch.stopped.iter_mut().zip(watch.early) {
            *stopped |= early;
        }
        let used = watch.early[0] && watch.interrupts >= slices;
        watch.counted += u64::from(used && watch.first.iter().all(Option::is_some));
        (watch.whole, watch.interrupts) = (true, 0);
        (watch.first, watch.early) = Default::default();
    }

    /// Begins the judgement anew for `begin`. It gives 1 once the judgement is over, since
    /// every check holds or at the limit, and 1 once `thread` has run beyond its budget.
    pub fn watch(&mut self, begin: bool, thread: usize) -> [u64; 2] {
        if begin {
            self.watch = Watch::default();
        }
        let held = self.checks() == ([true; 2 * THREADS], [true; 2]);
        let beyond = self.watch.beyond.get(thread) == Some(&true);
        [held || self.number >= LIMIT, beyond].map(u64::from)
    }

    /// The checks of `exhausted`, that each thread has stopped and gone on, and that none
    /// has run beyond its budget, and those of `control-reserve`, the order and the number
    /// of the periods.
    pub fn checks(&self) -> ([bool; 2 * THREADS], [bool; 2]) {
        let watch = &self.watch;
        let ([a, b, c], [d, e, f]) = (watch.resumed, watch.beyond);
        let reserve = [!watch.disordered, watch.counted >= NEEDED];
        ([a, b, c, !d, !e, !f], reserve)
    }
}

#[cfg(test)]
mod tests {
    use super::Periods;

    /// The bits of the failed checks, those of `control-reserve` from 6 on, after 8 periods
    /// of 100 with slices of 8 and the budgets 20, 50 and 20, each with the `runs`, a thread
    /// with its start and its end, and with interrupts that come `late`.
    fn failed(late: u64, runs: &[(usize, u64, u64)]) -> Vec<usize> {
        let mut periods = Periods::new([1000, 100, 8], [20, 50, 20]);
        let mut last = [0; 2];
        for start in (1000..1800).step_by(100) {
            for &(thread, from, to) in runs {
                for at in (from..to).step_by(8) {
                    let deadline = start + to.min(at + 8);
                    let entry = periods.enter(thread, true, deadline + late, deadline);
                    assert_eq!(entry, last);
                    last = [2 * thread as u64 + 1, deadline];
                }
            }
        }
        let (exhausted, reserve) = periods.checks();
        let held = [&exhausted[..], &reserve].concat();
        assert_eq!(periods.watch(false, 0)[0] == 1, held == [true; 8]);
        periods.enter(0, false, 11_001, 11_001);
        assert_eq!(periods.watch(true, 0), [1, 0]);
        (0..8).filter(|&bit| !held[bit]).collect()
    }

    #[test]
    fn the_judgement_finds_each_fault_of_a_schedule() {
        let [root, client, waiter] = [(0, 0, 20), (1, 20, 70), (2, 70, 90)];
        assert_eq!(failed(0, &[root, client, waiter]), []);
        // The last thread runs at the end of every period, or never.
        assert_eq!(failed(0, &[root, client, (2, 80, 100)]), [2]);
        assert_eq!(failed(0, &[root, client]), [2, 7]);
        // The root runs last, for less than its budget, or for more.
        assert_eq!(failed(0, &[client, waiter, (0, 90, 99)]), [6, 7]);
        assert_eq!(failed(0, &[(0, 0, 12), client, waiter]), [7]);
        assert_eq!(failed(0, &[(0, 0, 40), (1, 40, 70), waiter]), [3]);
        // A late interrupt puts no thread out of its order.
        assert_eq!(failed(11, &[root, client, waiter]), [2]);
    }
}
