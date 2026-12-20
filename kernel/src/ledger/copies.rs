//! The copies of a ledger for the write set in progress: the records and
//! the class ledgers read through them, their writes, their write-back and
//! their discard, and the keys under which the items of the ledger take
//! their places in a write-set buffer.
//!
//! Feature: krepi.kernel.scheduling
//!
//! A record that the copies hold is read from them and every other record
//! from the record table; the class ledgers, the unallocated holdings and
//! the root flag are read from their copies, which equal those of the
//! ledger between two write sets. A write of a record goes to its copy,
//! which the first write of the record in a write set adds; the copies hold
//! the records of a write set of at most `STAGE` items, the capacity of a
//! write-set buffer, and a write that finds them full writes the record
//! table, which no write set within that capacity meets. A write at a slot
//! number at or beyond the record table changes nothing, and a read there
//! gives the cleared record. The copy of a record is found by its slot
//! number in `at`, so no read or write of an entry loops; the write-back
//! and the discard, which the composer calls, walk the copies once.

use super::{CLEARED, Class, ClassLedger, Classes, Ledger, RECORDS, Record, STAGE, level};
use crate::objects::{ObjectRef, Pool, WriteKey};

/// The number of the first key of another component that this module gives
/// in a write-set buffer: the ASCII bytes of `LEDGER` above the number of
/// the item. The class ledger of each class has the key of its level, and
/// the unallocated holdings with the root flag the key after them; each
/// names the item of the executing CPU, whose buffer holds no item of
/// another CPU.
const KEYS: u64 = 0x4c45_4447_4552_0000;

/// The number of the key of the unallocated holdings, after those of the
/// three class ledgers.
const UNALLOCATED: u64 = 3;

/// The key of the thread slot of a reference, which holds its record.
pub(super) fn slot_key(thread: ObjectRef) -> WriteKey {
    WriteKey::Slot(Pool::Thread, thread.slot)
}

/// The key of the class ledger of a class.
pub(super) fn class_key(class: Class) -> WriteKey {
    WriteKey::Other(KEYS + level(class) as u64)
}

/// The key of the unallocated holdings with the root flag.
pub(super) fn unallocated_key() -> WriteKey {
    WriteKey::Other(KEYS + UNALLOCATED)
}

/// The record of slot `slot` as the copies give it: its copy, or the record
/// of the record table, or the cleared record at or beyond the table.
pub(super) fn record_at(ledger: &Ledger, slot: u32) -> Record {
    let index = slot as usize;
    if index >= RECORDS {
        return CLEARED;
    }
    let at = ledger.copies.at[index];
    if at == 0 {
        ledger.records[index]
    } else {
        ledger.copies.records[(at - 1) as usize]
    }
}

/// The class of the record of the slot of a reference, as the copies give
/// it.
pub(super) fn class_of(ledger: &Ledger, thread: ObjectRef) -> Class {
    record_at(ledger, thread.slot).class
}

/// Writes `record` as the record of slot `slot`: into its copy, which the
/// first write adds, or into the record table when the copies are full;
/// nothing at or beyond the record table.
pub(super) fn set_record(ledger: &mut Ledger, slot: u32, record: Record) {
    let index = slot as usize;
    if index >= RECORDS {
        return;
    }
    let at = ledger.copies.at[index];
    if at != 0 {
        ledger.copies.records[(at - 1) as usize] = record;
        return;
    }
    let len = ledger.copies.len;
    if len < STAGE {
        ledger.copies.slots[len] = slot;
        ledger.copies.records[len] = record;
        ledger.copies.at[index] = (len + 1) as u8;
        ledger.copies.len = len + 1;
    } else {
        ledger.records[index] = record;
    }
}

/// The class ledger of a class as the copies give it.
pub(super) fn class_at(ledger: &Ledger, class: Class) -> ClassLedger {
    class_in(ledger.copies.classes, class)
}

/// The class ledger of a class among the class ledgers.
fn class_in(classes: Classes, class: Class) -> ClassLedger {
    match class {
        Class::Control => classes.control,
        Class::Interactive => classes.interactive,
        Class::Background => classes.background,
    }
}

/// Writes `value` as the copy of the class ledger of a class.
pub(super) fn set_class(ledger: &mut Ledger, class: Class, value: ClassLedger) {
    match class {
        Class::Control => ledger.copies.classes.control = value,
        Class::Interactive => ledger.copies.classes.interactive = value,
        Class::Background => ledger.copies.classes.background = value,
    }
}

/// The body of `Ledger::commit`: the class ledgers, the unallocated
/// holdings and the root flag of the copies, then each copied record, into
/// the ledger, and the copies emptied.
pub(super) fn commit(ledger: &mut Ledger) {
    ledger.classes = ledger.copies.classes;
    ledger.unallocated = ledger.copies.unallocated;
    ledger.root = ledger.copies.root;
    write_back(ledger);
    ledger.copies.len = 0;
}

/// Writes each copied record into the record table, in the order of the
/// copies, and forgets its copy.
fn write_back(ledger: &mut Ledger) {
    let mut index = 0;
    while index < ledger.copies.len && index < STAGE {
        let slot = ledger.copies.slots[index] as usize;
        if slot < RECORDS {
            ledger.records[slot] = ledger.copies.records[index];
            ledger.copies.at[slot] = 0;
        }
        index += 1;
    }
}

/// The body of `Ledger::discard`: the copies of the class ledgers, the
/// unallocated holdings and the root flag set to those of the ledger, and
/// the copies of the records dropped.
pub(super) fn discard(ledger: &mut Ledger) {
    ledger.copies.classes = ledger.classes;
    ledger.copies.unallocated = ledger.unallocated;
    ledger.copies.root = ledger.root;
    forget(ledger);
    ledger.copies.len = 0;
}

/// Forgets the copy of each copied record.
fn forget(ledger: &mut Ledger) {
    let mut index = 0;
    while index < ledger.copies.len && index < STAGE {
        let slot = ledger.copies.slots[index] as usize;
        if slot < RECORDS {
            ledger.copies.at[slot] = 0;
        }
        index += 1;
    }
}
