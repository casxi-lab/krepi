//! The charge of a dispatch, the replenishment, the dispatch credit and the
//! CPU time, on the copies of a ledger, and the resolution of a thread
//! reference as the entries give it.
//!
//! Feature: krepi.kernel.scheduling
//!
//! A charge goes to the record of the owner of the context that the
//! dispatch had at its start and to the class ledger of the owner's class;
//! the `cpu` of the thread that ran takes the interval. A charge to a
//! record of another CPU, which would go to `pending`, does not arise with
//! one CPU.

use super::accounts::{
    budget, cap, charge_class, charge_record, class_up_to_date, period_end, remaining, up_to_date,
};
use super::copies::{class_at, class_key, class_of, record_at, set_class, set_record, slot_key};
use super::{
    Available, Charge, Class, Ledger, LedgerError, Record, ReplenishTarget, Source, minus,
};
use crate::objects::{ObjectError, ObjectRef, Slot, WriteKey};

/// The slot number of a thread reference whose resolution gave `resolved`:
/// that of the reference when it resolved, and otherwise the error of the
/// resolution, `WrongPool` as it is and every other as `StaleReference`.
/// For the kind thread `resolve` gives no other error than these two.
pub(super) fn slot_of(
    resolved: Result<Slot, ObjectError>,
    reference: ObjectRef,
) -> Result<u32, LedgerError> {
    match resolved {
        Ok(_) => Ok(reference.slot),
        Err(ObjectError::WrongPool) => Err(LedgerError::WrongPool),
        Err(_) => Err(LedgerError::StaleReference),
    }
}

/// The body of `charge`: `thread` and then `owner` resolve; then the record
/// of the owner and the class ledger of its class, each charged by the
/// closed form, and the `cpu` of `thread`. When `thread` is the owner, its
/// record takes both changes.
pub(super) fn charge(
    ledger: &mut Ledger,
    thread: ObjectRef,
    thread_slot: Result<Slot, ObjectError>,
    owner: ObjectRef,
    owner_slot: Result<Slot, ObjectError>,
    since: u64,
    now: u64,
) -> Result<(), LedgerError> {
    let thread_at = slot_of(thread_slot, thread)?;
    let owner_at = slot_of(owner_slot, owner)?;
    let period = ledger.period_of();
    let record = record_at(ledger, owner_at);
    let class = record.class;
    set_record(ledger, owner_at, charge_record(period, record, since, now));
    let charged = charge_class(period, class, class_at(ledger, class), since, now);
    set_class(ledger, class, charged);
    let ran = record_at(ledger, thread_at);
    let timed = Record {
        cpu: ran.cpu + minus(now, since),
        ..ran
    };
    set_record(ledger, thread_at, timed);
    Ok(())
}

/// The thread and the owner that `charge_if` resolves: those of the charge,
/// or, for none, the reference of the pool number 0, which no pool has and
/// whose resolution it does not read.
pub(super) fn references(run: Option<Charge>) -> (ObjectRef, ObjectRef) {
    let nowhere = ObjectRef {
        pool: 0,
        slot: 0,
        generation: 0,
    };
    match run {
        Some(run) => (run.thread, run.owner),
        None => (nowhere, nowhere),
    }
}

/// The keys of `charge_if`: those of the items of `charge` in their order,
/// or, for none, `key` in the place of each.
pub(super) fn keys(ledger: &Ledger, run: Option<Charge>, key: WriteKey) -> [WriteKey; 3] {
    match run {
        Some(run) => [
            slot_key(run.owner),
            class_key(class_of(ledger, run.owner)),
            slot_key(run.thread),
        ],
        None => [key; 3],
    }
}

/// The body of `charge_if`: that of `charge`, or nothing for none.
pub(super) fn charge_if(
    ledger: &mut Ledger,
    run: Option<Charge>,
    thread_slot: Result<Slot, ObjectError>,
    owner_slot: Result<Slot, ObjectError>,
    now: u64,
) -> Result<(), LedgerError> {
    match run {
        Some(run) => charge(
            ledger,
            run.thread,
            thread_slot,
            run.owner,
            owner_slot,
            run.since,
            now,
        ),
        None => Ok(()),
    }
}

/// The reference that `replenish` resolves: the thread of its target, or,
/// for a class, the reference of the pool number 0, which no pool has and
/// whose resolution the replenishment of a class does not read.
pub(super) fn target_reference(target: ReplenishTarget) -> ObjectRef {
    match target {
        ReplenishTarget::Thread(thread) => thread,
        ReplenishTarget::Class(_) => ObjectRef {
            pool: 0,
            slot: 0,
            generation: 0,
        },
    }
}

/// The class whose class ledger `replenish` writes: that of the record of
/// the thread of its target, as the copies give it, or the class itself.
pub(super) fn target_class(ledger: &Ledger, target: ReplenishTarget) -> Class {
    match target {
        ReplenishTarget::Thread(thread) => record_at(ledger, thread.slot).class,
        ReplenishTarget::Class(class) => class,
    }
}

/// The key of the first item of `replenish`: the thread slot of the thread
/// of its target, or the class ledger of the class.
pub(super) fn target_key(target: ReplenishTarget) -> WriteKey {
    match target {
        ReplenishTarget::Thread(thread) => slot_key(thread),
        ReplenishTarget::Class(class) => class_key(class),
    }
}

/// The body of `replenish`: for a thread, it resolves, and then its record
/// and the class ledger of its class are brought up to date at `now`; for a
/// class, its class ledger is.
pub(super) fn replenish(
    ledger: &mut Ledger,
    target: ReplenishTarget,
    thread_slot: Result<Slot, ObjectError>,
    now: u64,
) -> Result<(), LedgerError> {
    match target {
        ReplenishTarget::Thread(thread) => replenish_thread(ledger, thread, thread_slot, now),
        ReplenishTarget::Class(class) => {
            replenish_class(ledger, class, now);
            Ok(())
        }
    }
}

/// The replenishment of a thread: it resolves, and then its record and the
/// class ledger of its class are brought up to date.
fn replenish_thread(
    ledger: &mut Ledger,
    thread: ObjectRef,
    thread_slot: Result<Slot, ObjectError>,
    now: u64,
) -> Result<(), LedgerError> {
    let at = slot_of(thread_slot, thread)?;
    let record = record_at(ledger, at);
    set_record(ledger, at, up_to_date(ledger.period_of(), record, now));
    replenish_class(ledger, record.class, now);
    Ok(())
}

/// The replenishment of the class ledger of a class.
fn replenish_class(ledger: &mut Ledger, class: Class, now: u64) {
    let current = class_up_to_date(ledger.period_of(), class, class_at(ledger, class), now);
    set_class(ledger, class, current);
}

/// The owner of the context of `thread` with the record `record`: the thread
/// itself without a source, and the owner of its source with one.
fn context_owner(thread: ObjectRef, source: Option<Source>) -> ObjectRef {
    match source {
        Some(lent) => lent.owner,
        None => thread,
    }
}

/// The smaller of two values.
fn smaller(a: u64, b: u64) -> u64 {
    if a < b { a } else { b }
}

/// The body of `available`: the thread resolves, and then the owner of its
/// context, the dispatch credit, the end of the current period and its
/// effective class. The record of the owner is that of the slot of its
/// reference.
pub(super) fn available(
    ledger: &Ledger,
    thread: ObjectRef,
    thread_slot: Result<Slot, ObjectError>,
    now: u64,
) -> Result<Available, LedgerError> {
    let at = slot_of(thread_slot, thread)?;
    let record = record_at(ledger, at);
    let owner = context_owner(thread, record.source);
    let period = ledger.period_of();
    let context = up_to_date(period, record_at(ledger, owner.slot), now);
    let class = context.class;
    let ledger_of_class = class_up_to_date(period, class, class_at(ledger, class), now);
    let credit = smaller(
        remaining(context.spent, budget(context)),
        remaining(ledger_of_class.spent, cap(period, class)),
    );
    Ok(Available {
        owner,
        credit,
        end: period_end(period, now),
        effective: record.effective,
    })
}

/// The body of `cpu_time`: the thread resolves, and then the `cpu` of its
/// record.
pub(super) fn cpu_time(
    ledger: &Ledger,
    thread: ObjectRef,
    thread_slot: Result<Slot, ObjectError>,
) -> Result<u64, LedgerError> {
    let at = slot_of(thread_slot, thread)?;
    Ok(record_at(ledger, at).cpu)
}
