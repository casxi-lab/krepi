//! The arithmetic of the ledger: the conversion and the checks of the
//! platform parameters, the period index and the end of the current period,
//! a record and a class ledger brought up to date, the closed form of a
//! charge, and the remaining credit and the debt.
//!
//! Feature: krepi.kernel.scheduling
//!
//! Every bringing up to date is one division, one multiplication and one
//! subtraction, and every charge a fixed number of 64-bit operations, so no
//! function loops over periods. The conversions of `Ledger::new` multiply in
//! `u128`, where the product of two 64-bit values fits. Under the premises
//! of time and the bounds of the records, which no entry checks, no sum or
//! product of a charge leaves 64 bits; the product of the boundaries and the
//! budget of a replenishment is checked, an overflow giving the `spent` 0,
//! which the exact value gives as well.

use super::{
    Amounts, CLEARED, Class, ClassLedger, Classes, Copies, FRESH_CLASS, Ledger, LedgerError,
    Parameters, RECORDS, Record, STAGE, amount, minus,
};

/// The microseconds of a second: a parameter $u$ in microseconds at the
/// frequency $f$ in hertz is $u f / 10^6$ ticks.
const MICROS: u128 = 1_000_000;

/// The largest value of 64 bits, as a `u128`.
const WORD: u128 = u64::MAX as u128;

/// The bound of the period, $2^{62}$ ticks, which a period stays below.
const PERIOD_BOUND: u64 = 1 << 62;

/// The epoch, the period, the caps and the margin of a ledger, which the
/// arithmetic reads.
#[derive(Clone, Copy)]
pub(super) struct Period {
    /// The epoch.
    epoch: u64,
    /// The period, at least 1 tick.
    period: u64,
    /// The cap of each class.
    caps: Amounts,
}

/// The body of `Ledger::new`: the conversions, the four checks in their
/// order and the starting state.
pub(super) fn new_ledger(
    parameters: Parameters,
    frequency: u64,
    now: u64,
) -> Result<Ledger, LedgerError> {
    if frequency == 0 {
        return Err(LedgerError::InvalidConfiguration);
    }
    let period = ticks_down(parameters.replenish_period, frequency);
    let control = ticks_down(parameters.control_cap, frequency);
    let interactive = ticks_down(parameters.interactive_cap, frequency);
    let background = ticks_down(parameters.background_cap, frequency);
    let margin = ticks_up(parameters.kernel_margin, frequency);
    if !all_fit(period, control, interactive, background, margin) {
        return Err(LedgerError::Overflow);
    }
    let period = period as u64;
    let caps = Amounts {
        control: control as u64,
        interactive: interactive as u64,
        background: background as u64,
    };
    let margin = margin as u64;
    if period == 0 {
        return Err(LedgerError::InvalidConfiguration);
    }
    if period >= PERIOD_BOUND {
        return Err(LedgerError::InvalidConfiguration);
    }
    if !within(caps, margin, period) {
        return Err(LedgerError::InvalidConfiguration);
    }
    let classes = Classes {
        control: FRESH_CLASS,
        interactive: FRESH_CLASS,
        background: FRESH_CLASS,
    };
    Ok(Ledger {
        epoch: now,
        period,
        caps,
        margin,
        classes,
        unallocated: caps,
        root: false,
        records: [CLEARED; RECORDS],
        copies: Copies {
            classes,
            unallocated: caps,
            root: false,
            at: [0; RECORDS],
            slots: [0; STAGE],
            records: [CLEARED; STAGE],
            len: 0,
        },
    })
}

/// A parameter $u$ in ticks at the frequency $f$, rounded down:
/// $\lfloor u f / 10^6 \rfloor$, exact in `u128`.
fn ticks_down(micros: u64, frequency: u64) -> u128 {
    micros as u128 * frequency as u128 / MICROS
}

/// A parameter $u$ in ticks at the frequency $f$, rounded up:
/// $\lceil u f / 10^6 \rceil$, exact in `u128` by adding $10^6 - 1$ before
/// the division.
fn ticks_up(micros: u64, frequency: u64) -> u128 {
    (micros as u128 * frequency as u128 + (MICROS - 1)) / MICROS
}

/// Check 2: whether each of the five converted values fits 64 bits.
fn all_fit(period: u128, control: u128, interactive: u128, background: u128, margin: u128) -> bool {
    if period > WORD {
        return false;
    }
    if control > WORD {
        return false;
    }
    if interactive > WORD {
        return false;
    }
    if background > WORD {
        return false;
    }
    margin <= WORD
}

/// Check 4: whether the caps and the margin add up to at most the period;
/// a sum that does not fit 64 bits exceeds it.
fn within(caps: Amounts, margin: u64, period: u64) -> bool {
    let two = match caps.control.checked_add(caps.interactive) {
        Some(sum) => sum,
        None => return false,
    };
    let three = match two.checked_add(caps.background) {
        Some(sum) => sum,
        None => return false,
    };
    match three.checked_add(margin) {
        Some(sum) => sum <= period,
        None => false,
    }
}

impl Ledger {
    /// The epoch, the period and the caps, which the arithmetic reads.
    pub(super) fn period_of(&self) -> Period {
        Period {
            epoch: self.epoch,
            period: self.period,
            caps: self.caps,
        }
    }
}

/// The period index $\pi(t) = \lfloor (t - E) / P \rfloor$ of the time `t`;
/// 0 for a time before the epoch, which the premises of time exclude.
pub(super) fn index(period: Period, time: u64) -> u64 {
    minus(time, period.epoch) / period.period
}

/// The end of the current period at `time`, $E + (\pi(t) + 1) P$.
pub(super) fn period_end(period: Period, time: u64) -> u64 {
    period.epoch + (index(period, time) + 1) * period.period
}

/// The cap of a class.
pub(super) fn cap(period: Period, class: Class) -> u64 {
    amount(period.caps, class)
}

/// The budget of a record: its holding of its own class.
pub(super) fn budget(record: Record) -> u64 {
    amount(record.holdings, record.class)
}

/// The `spent` $s$ after $k$ boundaries of the budget or cap $b$,
/// $\max(s - k b, 0)$; a product beyond 64 bits exceeds $s$.
fn replenished(spent: u64, budget: u64, boundaries: u64) -> u64 {
    match boundaries.checked_mul(budget) {
        Some(product) => minus(spent, product),
        None => 0,
    }
}

/// The remaining credit $\max(b - s, 0)$ of a `spent` for the budget or cap
/// `limit`.
pub(super) fn remaining(spent: u64, limit: u64) -> u64 {
    minus(limit, spent)
}

/// The record brought up to date at `time`: the boundaries since its stamp
/// applied to its `spent` with its budget, and the stamp $\pi(t)$. A stamp
/// later than $\pi(t)$ applies no boundary.
pub(super) fn up_to_date(period: Period, record: Record, time: u64) -> Record {
    let now = index(period, time);
    let spent = replenished(record.spent, budget(record), minus(now, record.stamp));
    Record {
        spent,
        stamp: now,
        ..record
    }
}

/// The class ledger of `class` brought up to date at `time`, by the same rule
/// with the cap of the class.
pub(super) fn class_up_to_date(
    period: Period,
    class: Class,
    ledger: ClassLedger,
    time: u64,
) -> ClassLedger {
    let now = index(period, time);
    ClassLedger {
        spent: replenished(ledger.spent, cap(period, class), minus(now, ledger.stamp)),
        stamp: now,
    }
}

/// The closed form of a charge from `since` to `now` of a `spent` up to date
/// at `since`, with the budget or cap `limit`: $s + (now - since)$ within
/// one period, and otherwise
/// $\max(s + (e - since) - b, 0) + (n - 1)(P - b) + (now - E - \pi(now) P)$,
/// with $e$ the end of the period of `since` and $n$ the boundaries that the
/// interval crosses.
fn charged(period: Period, limit: u64, spent: u64, since: u64, now: u64) -> u64 {
    let first = index(period, since);
    let last = index(period, now);
    if last == first {
        return spent + minus(now, since);
    }
    let end = period.epoch + (first + 1) * period.period;
    let old = minus(spent + minus(end, since), limit);
    let between = minus(minus(last, first), 1) * minus(period.period, limit);
    let current = minus(minus(now, period.epoch), last * period.period);
    old + between + current
}

/// The record charged with the interval from `since` to `now`: brought up to
/// date at `since`, then its `spent` by the closed form with its budget and
/// its stamp $\pi(now)$.
pub(super) fn charge_record(period: Period, record: Record, since: u64, now: u64) -> Record {
    let current = up_to_date(period, record, since);
    Record {
        spent: charged(period, budget(current), current.spent, since, now),
        stamp: index(period, now),
        ..current
    }
}

/// The class ledger of `class` charged with the interval from `since` to
/// `now`, by the same rule with the cap of the class.
pub(super) fn charge_class(
    period: Period,
    class: Class,
    ledger: ClassLedger,
    since: u64,
    now: u64,
) -> ClassLedger {
    let current = class_up_to_date(period, class, ledger, since);
    ClassLedger {
        spent: charged(period, cap(period, class), current.spent, since, now),
        stamp: index(period, now),
    }
}

/// The record that an admission writes for a new thread of `class` with the
/// ceiling and the holdings at `time`: `spent` 0 at the stamp $\pi(t)$, `cpu`
/// 0, no source, the effective class `class` and `pending` 0.
pub(super) fn admitted(
    period: Period,
    class: Class,
    ceiling: Class,
    holdings: Amounts,
    time: u64,
) -> Record {
    Record {
        class,
        ceiling,
        holdings,
        spent: 0,
        stamp: index(period, time),
        cpu: 0,
        source: None,
        effective: class,
        pending: 0,
    }
}
