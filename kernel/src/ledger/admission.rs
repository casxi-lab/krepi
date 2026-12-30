//! The admission of the root's thread and of the thread of a new process,
//! and the release of the record of a reaped thread, on the copies of a
//! ledger.
//!
//! Feature: krepi.kernel.scheduling
//!
//! An admission carves the holdings of the new thread from those of its
//! creator, class by class, and a release adds them back to its owner. The
//! three classes of check 1, check 3 and a release are written out one by
//! one. That `class` and `ceiling` are not above the class of the creator
//! is a check of the scheduler's admission, which the composer makes; that
//! the child is new and holds nothing, and that the owner of a release is
//! the creator of the child, are premises of the composition. Checks 1 and 3
//! are also made alone, with the functions that the admission calls, for a
//! composer that makes them before its first write.

use super::accounts::{admitted, up_to_date};
use super::charging::slot_of;
use super::copies::{record_at, set_record, slot_key, unallocated_key};
use super::{Admitter, Amounts, CLEARED, Class, Ledger, LedgerError, NO_AMOUNTS, Record, Source};
use crate::objects::{ObjectError, ObjectRef, Slot, WriteKey};

/// The reference that `admit` resolves as the creator: the creator's, or,
/// for the kernel domain, which has no thread, the child's, whose result
/// the admission of the root does not read.
pub(super) fn creator_reference(admitter: Admitter, child: ObjectRef) -> ObjectRef {
    match admitter {
        Admitter::Kernel => child,
        Admitter::Creator(creator) => creator,
    }
}

/// The key of the item of the admitter: the thread slot of the creator, or
/// the unallocated holdings with the root flag for the kernel domain.
pub(super) fn creator_key(admitter: Admitter) -> WriteKey {
    match admitter {
        Admitter::Kernel => unallocated_key(),
        Admitter::Creator(creator) => slot_key(creator),
    }
}

/// The body of `admit`: the admission of the root for the kernel domain, of
/// a thread for a creator, with the resolutions that the entry made.
pub(super) fn admit(
    ledger: &mut Ledger,
    admitter: Admitter,
    creator_slot: Result<Slot, ObjectError>,
    child: ObjectRef,
    child_slot: Result<Slot, ObjectError>,
    class: Class,
    amounts: Amounts,
    ceiling: Class,
    now: u64,
) -> Result<(), LedgerError> {
    match admitter {
        Admitter::Kernel => admit_root(ledger, child, child_slot, now),
        Admitter::Creator(creator) => admit_thread(
            ledger,
            creator,
            creator_slot,
            child,
            child_slot,
            class,
            amounts,
            ceiling,
            now,
        ),
    }
}

/// The admission of the root: the root resolves, the root flag is clear
/// (`AdmissionRejected`), and then the record of the root and the
/// unallocated holdings with the root flag.
fn admit_root(
    ledger: &mut Ledger,
    root: ObjectRef,
    root_slot: Result<Slot, ObjectError>,
    now: u64,
) -> Result<(), LedgerError> {
    let slot = slot_of(root_slot, root)?;
    if ledger.copies.root {
        return Err(LedgerError::AdmissionRejected);
    }
    let holdings = ledger.copies.unallocated;
    let record = admitted(
        ledger.period_of(),
        Class::Control,
        Class::Control,
        holdings,
        now,
    );
    set_record(ledger, slot, record);
    ledger.copies.unallocated = NO_AMOUNTS;
    ledger.copies.root = true;
    Ok(())
}

/// The admission of a thread for a creator: checks 1 to 3 in their order,
/// then the record of the creator with its holdings lowered and the record
/// of the child.
fn admit_thread(
    ledger: &mut Ledger,
    creator: ObjectRef,
    creator_slot: Result<Slot, ObjectError>,
    child: ObjectRef,
    child_slot: Result<Slot, ObjectError>,
    class: Class,
    amounts: Amounts,
    ceiling: Class,
    now: u64,
) -> Result<(), LedgerError> {
    if !amounts_valid(class, amounts) {
        return Err(LedgerError::InvalidConfiguration);
    }
    let creator_at = slot_of(creator_slot, creator)?;
    let child_at = slot_of(child_slot, child)?;
    let record = record_at(ledger, creator_at);
    if !amounts_held(record.holdings, amounts) {
        return Err(LedgerError::AdmissionRejected);
    }
    let period = ledger.period_of();
    let current = up_to_date(period, record, now);
    let lowered = Record {
        holdings: carve(current.holdings, amounts),
        ..current
    };
    set_record(ledger, creator_at, lowered);
    set_record(
        ledger,
        child_at,
        admitted(period, class, ceiling, amounts, now),
    );
    Ok(())
}

/// Check 1 of `admit`: the amount of `class` is not 0, and the amount of
/// each class above it is 0.
fn amounts_valid(class: Class, amounts: Amounts) -> bool {
    match class {
        Class::Control => amounts.control != 0,
        Class::Interactive => interactive_valid(amounts),
        Class::Background => background_valid(amounts),
    }
}

/// Check 1 for the class interactive.
fn interactive_valid(amounts: Amounts) -> bool {
    if amounts.control != 0 {
        return false;
    }
    amounts.interactive != 0
}

/// Check 1 for the class background.
fn background_valid(amounts: Amounts) -> bool {
    if amounts.control != 0 {
        return false;
    }
    if amounts.interactive != 0 {
        return false;
    }
    amounts.background != 0
}

/// Check 3 of `admit`: the amount of each class does not exceed the holding
/// of that class.
fn amounts_held(holdings: Amounts, amounts: Amounts) -> bool {
    if amounts.control > holdings.control {
        return false;
    }
    if amounts.interactive > holdings.interactive {
        return false;
    }
    amounts.background <= holdings.background
}

/// The body of `check_amounts`: check 1 of `admit` alone.
pub(super) fn check_amounts(class: Class, amounts: Amounts) -> Result<(), LedgerError> {
    if amounts_valid(class, amounts) {
        Ok(())
    } else {
        Err(LedgerError::InvalidConfiguration)
    }
}

/// The body of `check_holdings`: the creator resolves, and then check 3 of
/// `admit`.
pub(super) fn check_holdings(
    ledger: &Ledger,
    creator: ObjectRef,
    creator_slot: Result<Slot, ObjectError>,
    amounts: Amounts,
) -> Result<(), LedgerError> {
    let creator_at = slot_of(creator_slot, creator)?;
    if amounts_held(record_at(ledger, creator_at).holdings, amounts) {
        Ok(())
    } else {
        Err(LedgerError::AdmissionRejected)
    }
}

/// The holdings lowered by the amounts, class by class, each amount at most
/// its holding by check 3.
fn carve(holdings: Amounts, amounts: Amounts) -> Amounts {
    Amounts {
        control: holdings.control - amounts.control,
        interactive: holdings.interactive - amounts.interactive,
        background: holdings.background - amounts.background,
    }
}

/// The holdings raised by those of a released record, class by class, with
/// `wrapping_add`, as the specification writes them back for any two
/// holdings.
fn restore(holdings: Amounts, returned: Amounts) -> Amounts {
    Amounts {
        control: holdings.control.wrapping_add(returned.control),
        interactive: holdings.interactive.wrapping_add(returned.interactive),
        background: holdings.background.wrapping_add(returned.background),
    }
}

/// The body of `release`: `owner` and then `child` resolve, `child` has no
/// source (`OutstandingLoan`), and then the record of the owner, brought up
/// to date, with the holdings of the child added, and the cleared record of
/// the child.
pub(super) fn release(
    ledger: &mut Ledger,
    owner: ObjectRef,
    owner_slot: Result<Slot, ObjectError>,
    child: ObjectRef,
    child_slot: Result<Slot, ObjectError>,
    now: u64,
) -> Result<(), LedgerError> {
    let owner_at = slot_of(owner_slot, owner)?;
    let child_at = slot_of(child_slot, child)?;
    let released = record_at(ledger, child_at);
    if has_source(released.source) {
        return Err(LedgerError::OutstandingLoan);
    }
    let current = up_to_date(ledger.period_of(), record_at(ledger, owner_at), now);
    let raised = Record {
        holdings: restore(current.holdings, released.holdings),
        ..current
    };
    set_record(ledger, owner_at, raised);
    set_record(ledger, child_at, CLEARED);
    Ok(())
}

/// Whether a record has a source.
pub(super) fn has_source(source: Option<Source>) -> bool {
    match source {
        Some(_) => true,
        None => false,
    }
}
