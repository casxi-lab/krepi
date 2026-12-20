//! The arithmetic of the ledger: the checks of `Ledger::new` with their
//! order and their boundaries, the closed form of a charge against a model
//! that charges one tick at a time, the replenishment across any number of
//! boundaries, the repayment of a debt, and the independence of the
//! outcomes from the epoch and the counter frequency.
//!
//! Feature: krepi.kernel.scheduling
//!
//! The models below charge and replenish one tick and one boundary at a
//! time, by the rules of the contract's Charging and debt and
//! Replenishment; the code charges by the closed form and replenishes in
//! one step. The frequencies are 1,000,000 Hz, at which a microsecond is a
//! tick, and those of the counters of QEMU virt, 62,500,000 Hz, and of the
//! Raspberry Pi 5, 54,000,000 Hz.

use super::*;

/// The counter frequency of QEMU virt.
const QEMU_VIRT: u64 = 62_500_000;

/// The counter frequency of the Raspberry Pi 5.
const PI5: u64 = 54_000_000;

/// The bound of the period in ticks, $2^{62}$.
const BOUND: u64 = 1 << 62;

/// `Ledger::new` of the period, the caps and the margin at the frequency, at
/// the time 0, as its error.
fn refused(period: u64, caps: Amounts, margin: u64, frequency: u64) -> Option<LedgerError> {
    Ledger::new(parameters(period, caps, margin), frequency, 0).err()
}

/// Check 1: the frequency 0 is refused.
#[test]
fn a_frequency_of_zero_is_refused() {
    assert_eq!(
        Ledger::new(FIXTURE, 0, 0).err(),
        Some(LedgerError::InvalidConfiguration)
    );
}

/// Check 2: a parameter of $2^{64} - 1$ ticks fits and one of $2^{64}$ ticks
/// overflows, for the period, each cap and the margin, which rounds up.
#[test]
fn ticks_of_sixty_four_bits_fit_and_one_more_overflows() {
    use LedgerError::{InvalidConfiguration, Overflow};
    // At 1,000,000 Hz, u64::MAX microseconds are 2^64 - 1 ticks, which fit;
    // the later checks then refuse them. At 2,000,000 Hz, 2^63 microseconds
    // are 2^64 ticks.
    let half = 1 << 63;
    assert_eq!(
        refused(u64::MAX, NO_AMOUNTS, 0, MHZ),
        Some(InvalidConfiguration)
    );
    assert_eq!(refused(half, NO_AMOUNTS, 0, 2 * MHZ), Some(Overflow));
    for caps in [
        amounts(u64::MAX, 0, 0),
        amounts(0, u64::MAX, 0),
        amounts(0, 0, u64::MAX),
    ] {
        assert_eq!(refused(100, caps, 0, MHZ), Some(InvalidConfiguration));
    }
    for caps in [
        amounts(half, 0, 0),
        amounts(0, half, 0),
        amounts(0, 0, half),
    ] {
        assert_eq!(refused(100, caps, 0, 2 * MHZ), Some(Overflow));
    }
    assert_eq!(
        refused(100, NO_AMOUNTS, u64::MAX, MHZ),
        Some(InvalidConfiguration)
    );
    assert_eq!(refused(100, NO_AMOUNTS, half, 2 * MHZ), Some(Overflow));
    // At 1,200,000 Hz the margin 15,372,286,728,091,293,013 microseconds is
    // 2^64 - 2/5 ticks: 2^64 - 1 rounded down, as a cap, but 2^64 rounded
    // up, as the margin.
    let micros = 15_372_286_728_091_293_013;
    assert_eq!(micros as u128 * 6, 5 * u64::MAX as u128 + 3);
    assert_eq!(refused(100, NO_AMOUNTS, micros, 1_200_000), Some(Overflow));
    let cap = amounts(micros, 0, 0);
    assert_eq!(refused(100, cap, 0, 1_200_000), Some(InvalidConfiguration));
}

/// Check 3: periods of 1 tick and of $2^{62} - 1$ ticks are accepted, and
/// of 0 ticks and of $2^{62}$ ticks refused.
#[test]
fn a_period_lies_between_one_tick_and_two_to_the_sixty_second() {
    for period in [1, BOUND - 1] {
        let ledger = Ledger::new(parameters(period, NO_AMOUNTS, 0), MHZ, 0);
        assert_eq!(ledger.map(|ledger| ledger.period).ok(), Some(period));
    }
    for period in [0, BOUND] {
        let error = Some(LedgerError::InvalidConfiguration);
        assert_eq!(refused(period, NO_AMOUNTS, 0, MHZ), error);
    }
    // 1 microsecond at 999,999 Hz is no tick.
    let error = Some(LedgerError::InvalidConfiguration);
    assert_eq!(refused(1, NO_AMOUNTS, 0, 999_999), error);
}

/// Check 4: caps and a margin that add up to the period are accepted, and
/// to one tick more refused, also when their sum does not fit 64 bits.
#[test]
fn the_caps_and_the_margin_fit_the_period() {
    assert!(Ledger::new(FIXTURE, MHZ, 0).is_ok());
    let error = Some(LedgerError::InvalidConfiguration);
    assert_eq!(refused(100, amounts(20, 50, 20), 11, MHZ), error);
    assert_eq!(refused(100, amounts(21, 50, 20), 10, MHZ), error);
    assert_eq!(refused(100, amounts(20, 51, 20), 10, MHZ), error);
    assert_eq!(refused(100, amounts(20, 50, 21), 10, MHZ), error);
    let wide = amounts(1 << 63, 1 << 63, 0);
    assert_eq!(refused(BOUND - 1, wide, 0, MHZ), error);
}

/// At a frequency that does not divide $10^6$ the caps and the period round
/// down and the margin up: at 62,500,000 Hz a microsecond is 62.5 ticks.
#[test]
fn the_margin_rounds_up_and_the_caps_round_down() {
    let ledger = Ledger::new(parameters(4, amounts(1, 1, 1), 1), QEMU_VIRT, 0);
    let ledger = ledger.expect("caps of 186 ticks and a margin of 63 in 250");
    assert_eq!(
        (ledger.period, ledger.caps, ledger.margin),
        (250, amounts(62, 62, 62), 63)
    );
    // A margin of 2 microseconds is 125 ticks, which the period does not
    // hold beside the caps.
    let error = Some(LedgerError::InvalidConfiguration);
    assert_eq!(refused(4, amounts(1, 1, 1), 2, QEMU_VIRT), error);
}

/// For each pair of consecutive checks whose errors differ, parameters that
/// break both give the error of the earlier: the frequency 0 with a period
/// whose ticks overflow at 2,000,000 Hz, and a period of 0 microseconds with
/// a cap whose ticks overflow. Checks 3 and 4 give the same error.
#[test]
fn the_earlier_check_gives_its_error() {
    let error = Some(LedgerError::InvalidConfiguration);
    assert_eq!(
        refused(u64::MAX, NO_AMOUNTS, 0, 2 * MHZ),
        Some(LedgerError::Overflow)
    );
    assert_eq!(refused(u64::MAX, NO_AMOUNTS, 0, 0), error);
    assert_eq!(refused(0, NO_AMOUNTS, 0, MHZ), error);
    let wide = amounts(1 << 63, 0, 0);
    assert_eq!(refused(0, wide, 0, 2 * MHZ), Some(LedgerError::Overflow));
}

/// The ledger that `Ledger::new` returns: the parameters in ticks, the
/// epoch, every class ledger at `spent` 0 and the stamp 0, the unallocated
/// holdings equal to the caps, the root flag clear, every record cleared
/// and the copies empty; at the frequencies of QEMU virt and of the
/// Raspberry Pi 5 as well.
#[test]
fn a_new_ledger_holds_its_caps_unallocated() {
    let cases = [
        (MHZ, 10_000, amounts(2_000, 5_000, 2_000), 1_000),
        (
            QEMU_VIRT,
            625_000,
            amounts(125_000, 312_500, 125_000),
            62_500,
        ),
        (PI5, 540_000, amounts(108_000, 270_000, 108_000), 54_000),
    ];
    let micros = parameters(10_000, amounts(2_000, 5_000, 2_000), 1_000);
    for (frequency, period, caps, margin) in cases {
        let ledger = Ledger::new(micros, frequency, 37).expect("the ledger");
        assert_eq!(
            (ledger.period, ledger.caps, ledger.margin),
            (period, caps, margin)
        );
        assert_eq!(ledger.epoch, 37);
        let fresh = Classes {
            control: FRESH_CLASS,
            interactive: FRESH_CLASS,
            background: FRESH_CLASS,
        };
        assert_eq!(
            (ledger.classes, ledger.unallocated, ledger.root),
            (fresh, caps, false)
        );
        assert!(ledger.records.iter().all(|record| *record == CLEARED));
        assert_eq!(
            (ledger.copies.classes, ledger.copies.unallocated),
            (fresh, caps)
        );
        assert_eq!((ledger.copies.root, ledger.copies.len), (false, 0));
    }
}

/// The closed form of `charge`, for a record and for a class ledger, against
/// the tick model: periods from 1 to 1,000, budgets and caps from 0 to the
/// period, `spent` from 0 to three periods, up to date at the period of
/// `since` or up to three periods before it, and intervals that start in
/// any of 20 periods and cross up to five boundaries, with fixed seeds.
#[test]
fn the_closed_form_charges_as_the_tick_model() {
    let mut draw = Draw(0x4c45_4447_4552_0001);
    for _ in 0..2_000 {
        let period = draw.range(1, 1_000);
        let (budget, cap) = (draw.range(0, period), draw.range(0, period));
        let epoch = draw.range(0, 1_000);
        let first = draw.range(0, 20);
        let since = epoch + first * period + draw.range(0, period - 1);
        let now = since + draw.range(0, epoch + (first + 6) * period - 1 - since);
        let (spent, stamp) = (
            draw.range(0, 3 * period),
            first - draw.range(0, first.min(3)),
        );
        let (class_spent, class_stamp) = (
            draw.range(0, 3 * period),
            first - draw.range(0, first.min(3)),
        );
        let mut store = Store::new();
        let mut bench = Bench::new(&mut store, parameters(period, amounts(cap, 0, 0), 0), epoch);
        let thread = bench.occupy();
        bench.ledger.records[thread.slot as usize] = Record {
            class: Class::Control,
            ceiling: Class::Control,
            holdings: amounts(budget, 0, 0),
            spent,
            stamp,
            ..CLEARED
        };
        let class = ClassLedger {
            spent: class_spent,
            stamp: class_stamp,
        };
        bench.ledger.classes.control = class;
        bench.ledger.copies.classes.control = class;
        bench.charge(thread, thread, since, now).expect("a charge");
        let last = (now - epoch) / period;
        let record = bench.record(thread);
        let expected = tick_model(period, epoch, budget, spent, stamp, since, now);
        let case = (period, budget, spent, stamp, epoch, since, now);
        assert_eq!((record.spent, record.stamp), (expected, last), "{case:?}");
        assert_eq!(record.cpu, now - since);
        let class = bench.ledger.classes.control;
        let expected = tick_model(period, epoch, cap, class_spent, class_stamp, since, now);
        let case = (period, cap, class_spent, class_stamp, epoch, since, now);
        assert_eq!((class.spent, class.stamp), (expected, last), "{case:?}");
    }
}

/// A record of class control with the budget `budget` and the `spent`
/// `spent` up to date in period 0, in a thread slot of the bench.
fn placed(bench: &mut Bench<'_>, budget: u64, spent: u64) -> ObjectRef {
    let thread = bench.occupy();
    bench.ledger.records[thread.slot as usize] = Record {
        class: Class::Control,
        ceiling: Class::Control,
        holdings: amounts(budget, 0, 0),
        spent,
        effective: Class::Control,
        ..CLEARED
    };
    thread
}

/// `replenish` brings a record and a class ledger up to date across 0, 1 and
/// $10^{12}$ boundaries in one step each, as the closed form gives them;
/// with $10^{12}$ boundaries the product of the boundaries and the budget
/// is far beyond any `spent`.
#[test]
fn replenishment_takes_one_step_for_any_number_of_boundaries() {
    for (now, spent, class_spent) in [(99, 50, 30), (100, 30, 10), (100_000_000_000_000, 0, 0)] {
        let mut store = Store::new();
        let mut bench = Bench::new(&mut store, FIXTURE, 0);
        let thread = placed(&mut bench, 20, 50);
        let class = ClassLedger {
            spent: 30,
            stamp: 0,
        };
        bench.ledger.classes.control = class;
        bench.ledger.copies.classes.control = class;
        bench
            .replenish(ReplenishTarget::Thread(thread), now)
            .expect("a replenishment");
        assert_eq!(
            (bench.record(thread).spent, bench.record(thread).stamp),
            (spent, now / 100)
        );
        let class = bench.ledger.classes.control;
        assert_eq!((class.spent, class.stamp), (class_spent, now / 100));
    }
}

/// A record with the debt $d$ and the budget $b$ that is not charged has a
/// smaller debt or 0 at each boundary, and 0 after $\lceil d / b \rceil$
/// boundaries and not before, for $d$ from 1 to $5b$; a record with the
/// budget 0 is never replenished.
#[test]
fn a_debt_falls_at_each_boundary_until_it_is_repaid() {
    for budget in [1, 7, 20] {
        for owed in 1..=5 * budget {
            let mut store = Store::new();
            let mut bench = Bench::new(&mut store, FIXTURE, 0);
            let thread = placed(&mut bench, budget, budget + owed);
            let boundaries = owed.div_ceil(budget);
            let mut before = owed;
            for k in 1..=boundaries + 1 {
                bench
                    .replenish(ReplenishTarget::Thread(thread), 100 * k)
                    .expect("a replenishment");
                let now = debt(bench.record(thread));
                assert!(
                    now < before || now == 0,
                    "budget {budget} debt {owed} at {k}"
                );
                assert_eq!(
                    now == 0,
                    k >= boundaries,
                    "budget {budget} debt {owed} at {k}"
                );
                before = now;
            }
        }
    }
    let mut store = Store::new();
    let mut bench = Bench::new(&mut store, FIXTURE, 0);
    let thread = placed(&mut bench, 0, 30);
    let target = ReplenishTarget::Thread(thread);
    bench
        .replenish(target, 100_000_000_000_000)
        .expect("a replenishment");
    assert_eq!(bench.record(thread).spent, 30);
}

/// The outcomes of a run of entries depend on the times that the test
/// passes relative to the epoch, and on nothing else: the same run at the
/// epochs 0, 37 and $10^{12}$ gives the same credits, the same `spent` and
/// the same ends of periods relative to the epoch, and at the frequency of
/// the Raspberry Pi 5, with every time in ticks of it, the same in those
/// ticks.
#[test]
fn outcomes_depend_on_the_times_passed_alone() {
    let mut seen = Vec::new();
    for (frequency, epoch) in [(MHZ, 0), (MHZ, 37), (MHZ, 1_000_000_000_000), (PI5, 5)] {
        // A microsecond is `scale` ticks at this frequency.
        let scale = frequency / MHZ;
        let mut store = Store::new();
        let mut bench = Bench::at(&mut store, FIXTURE, frequency, epoch);
        let at = |time: u64| epoch + time * scale;
        let root = bench.root(at(0));
        let holdings = amounts(20 * scale, 0, 0);
        let thread = bench.admit(root, Class::Control, holdings, Class::Control, at(0));
        let thread = thread.expect("an admission");
        bench.run(thread, at(0), at(45)).expect("a run");
        bench.run(thread, at(150), at(160)).expect("a run");
        let given = bench.available(thread, at(250)).expect("the credit");
        let record = bench.record_at(thread, at(250));
        let class = bench.class_at(Class::Control, at(250));
        let outcome = (
            given.credit / scale,
            (given.end - epoch) / scale,
            record.spent / scale,
            record.cpu / scale,
            class.spent / scale,
        );
        seen.push(outcome);
    }
    // At 150 the record and the class have spent 45 - 20 = 25, and 35 after
    // the second run; at 250 they have 15, so the credit is 5 and the period
    // ends at 300.
    assert!(
        seen.iter().all(|outcome| *outcome == (5, 300, 15, 55, 15)),
        "{seen:?}"
    );
}
