//! The host tests of the module `ledger`: the checks of `Ledger::new`, the
//! closed form of a charge against a model that charges one tick at a time,
//! the replenishment across any number of boundaries, the admission that
//! carves holdings by class and the release that returns them, the loans and
//! their withdrawal, the errors that change nothing, the write sets with
//! their fault-injection points, the examples of the feature document and
//! the frozen vectors of the contract.
//!
//! Feature: krepi.kernel.scheduling
//!
//! The expected values come from the contract, its frozen vectors and
//! independent models, never from an earlier run. Every test passes its
//! times and its parameters; none reads a counter. A test holds the ledger
//! with an object table and the write-set buffer of its CPU as a composer
//! does: a write entry is staged in the buffer, which is then written back
//! with the copies of the ledger, or discarded with them when the entry
//! fails. The table is that of the contract's fixtures: one process, 16
//! threads and one object of every other kind, with no reserve, at the
//! first pool number 1, so that the thread pool has the number 2.

extern crate std;

use super::*;
use crate::objects::{
    AllocClass, Audit, AuditCounts, Capacities, FaultPoint, ObjectOwner, ObjectSlot, Pool,
    ProcessSlot, Storage, WriteKey, validate_capacities,
};
use std::vec::Vec;

mod admission;
mod arithmetic;
mod examples;
mod lending;
mod results;
mod writes;

/// The counter frequency at which a microsecond is a tick.
const MHZ: u64 = 1_000_000;

/// The thread slots of the table of the tests.
const THREADS: usize = 16;

/// The first pool number of the table of the tests.
const FIRST: u64 = 1;

/// The pool number of the thread pool, the second pool.
const THREAD_POOL: u64 = FIRST + 1;

/// The reference of thread slot 0 with the pool number of the process pool.
const WRONG_POOL: ObjectRef = ObjectRef {
    pool: FIRST,
    slot: 0,
    generation: 1,
};

/// The ledger of the contract's fixtures: `period=100 caps=20/50/20
/// margin=10`, in microseconds.
const FIXTURE: Parameters = Parameters {
    replenish_period: 100,
    control_cap: 20,
    interactive_cap: 50,
    background_cap: 20,
    kernel_margin: 10,
};

/// The amounts `c/i/b`.
fn amounts(control: u64, interactive: u64, background: u64) -> Amounts {
    Amounts {
        control,
        interactive,
        background,
    }
}

/// The parameters `period=P caps=c/i/b margin=M`.
fn parameters(period: u64, caps: Amounts, margin: u64) -> Parameters {
    Parameters {
        replenish_period: period,
        control_cap: caps.control,
        interactive_cap: caps.interactive,
        background_cap: caps.background,
        kernel_margin: margin,
    }
}

/// The capacities of the tests: one process, 16 threads and one object of
/// every other kind, with no reserve, a table pool of 1 page and one CPU.
fn capacities() -> Capacities {
    let fields: [u32; 12] = [1, THREADS as u32, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0];
    let mut bytes = [0; 48];
    for (index, field) in fields.iter().enumerate() {
        bytes[index * 4..index * 4 + 4].copy_from_slice(&field.to_le_bytes());
    }
    validate_capacities(&bytes, u64::MAX, 1, 1, 0).expect("the record of the tests")
}

/// The storage of the five carved pools of the table of the tests.
struct Store {
    /// The process pool.
    processes: [ProcessSlot; 1],
    /// The thread pool.
    threads: [ObjectSlot; THREADS],
    /// The endpoint pool.
    endpoints: [ObjectSlot; 1],
    /// The notification pool.
    notifications: [ObjectSlot; 1],
    /// The device-grant pool.
    grants: [ObjectSlot; 1],
}

impl Store {
    /// Unwritten storage.
    fn new() -> Store {
        Store {
            processes: [ProcessSlot::UNWRITTEN],
            threads: [ObjectSlot::UNWRITTEN; THREADS],
            endpoints: [ObjectSlot::UNWRITTEN],
            notifications: [ObjectSlot::UNWRITTEN],
            grants: [ObjectSlot::UNWRITTEN],
        }
    }
}

/// A ledger with the object table of the tests and the write-set buffer and
/// the audit counters of its CPU.
struct Bench<'a> {
    /// The ledger.
    ledger: Ledger,
    /// The object table.
    table: ObjectTable<'a>,
    /// The write-set buffer.
    buffer: WriteSet,
    /// The audit counters.
    audit: Audit,
}

impl<'a> Bench<'a> {
    /// The ledger of `parameters` at 1,000,000 Hz at the time `epoch`, on a
    /// table of `store` with every thread slot free.
    fn new(store: &'a mut Store, parameters: Parameters, epoch: u64) -> Bench<'a> {
        Bench::at(store, parameters, MHZ, epoch)
    }

    /// The ledger of `parameters` at the frequency `frequency` at the time
    /// `epoch`, on a table of `store` with every thread slot free.
    fn at(store: &'a mut Store, parameters: Parameters, frequency: u64, epoch: u64) -> Bench<'a> {
        let storage = Storage {
            processes: &mut store.processes,
            threads: &mut store.threads,
            endpoints: &mut store.endpoints,
            notifications: &mut store.notifications,
            device_grants: &mut store.grants,
            capability_tables: &mut [],
        };
        Bench {
            ledger: Ledger::new(parameters, frequency, epoch).expect("the ledger of the test"),
            table: ObjectTable::new(capacities(), FIRST, storage).expect("the table of the tests"),
            buffer: WriteSet::empty(),
            audit: Audit {
                pools: [AuditCounts {
                    occupied: 0,
                    released: 0,
                }; 6],
            },
        }
    }

    /// The lowest free thread slot, occupied for the kernel domain in a
    /// write set of its own, and its reference.
    fn occupy(&mut self) -> ObjectRef {
        let slot = self.table.choose(THREAD_POOL, AllocClass::Ordinary);
        let slot = slot.expect("a free thread slot");
        self.stage_slot(slot);
        let thread = self
            .table
            .occupy(&mut self.buffer, THREAD_POOL, slot, ObjectOwner::Kernel);
        let thread = thread.expect("an occupation");
        self.commit_table();
        thread
    }

    /// The thread slot of `thread` released in a write set of its own.
    fn free(&mut self, thread: ObjectRef) {
        self.stage_slot(thread.slot);
        let released = self
            .table
            .release(&mut self.buffer, thread, ObjectKind::Thread);
        released.expect("a release");
        self.commit_table();
    }

    /// Stages a thread slot and the counts of the thread pool.
    fn stage_slot(&mut self, slot: u32) {
        let keys = [
            WriteKey::Slot(Pool::Thread, slot),
            WriteKey::Counts(Pool::Thread),
        ];
        for key in keys {
            self.buffer
                .stage(&self.table, key)
                .expect("room in the buffer");
        }
    }

    /// Writes back a write set of the table alone.
    fn commit_table(&mut self) {
        let committed = self
            .buffer
            .commit(&mut self.table, &mut self.audit, FaultPoint::NONE);
        committed.expect("the write-back");
    }

    /// Calls a write entry with the buffer and writes back its write set
    /// with the copies of the ledger, or discards both when it fails.
    fn write<T>(
        &mut self,
        entry: impl FnOnce(&mut Ledger, &ObjectTable<'a>, &mut WriteSet) -> Result<T, LedgerError>,
    ) -> Result<T, LedgerError> {
        let result = entry(&mut self.ledger, &self.table, &mut self.buffer);
        match result {
            Ok(_) => {
                self.commit_table();
                self.ledger.commit();
            }
            Err(_) => {
                self.buffer.discard();
                self.ledger.discard();
            }
        }
        result
    }

    /// The root's thread, in the lowest free thread slot, admitted by the
    /// kernel domain at `now`.
    fn root(&mut self, now: u64) -> ObjectRef {
        let root = self.occupy();
        let admitted = self.write(|ledger, table, buffer| {
            admit(
                ledger,
                table,
                buffer,
                Admitter::Kernel,
                root,
                Class::Control,
                NO_AMOUNTS,
                Class::Control,
                now,
            )
        });
        admitted.expect("the admission of the root");
        root
    }

    /// The admission of a new thread for `creator`, in the lowest free
    /// thread slot, which is released again when `admit` refuses it.
    fn admit(
        &mut self,
        creator: ObjectRef,
        class: Class,
        holdings: Amounts,
        ceiling: Class,
        now: u64,
    ) -> Result<ObjectRef, LedgerError> {
        let child = self.occupy();
        let admitted = self.write(|ledger, table, buffer| {
            let admitter = Admitter::Creator(creator);
            admit(
                ledger, table, buffer, admitter, child, class, holdings, ceiling, now,
            )
        });
        match admitted {
            Ok(()) => Ok(child),
            Err(error) => {
                self.free(child);
                Err(error)
            }
        }
    }

    /// The reap of `child` by `owner` at `now`: `release`, and the release
    /// of the thread slot of `child` when it passes.
    fn release(&mut self, owner: ObjectRef, child: ObjectRef, now: u64) -> Result<(), LedgerError> {
        self.write(|ledger, table, buffer| release(ledger, table, buffer, owner, child, now))?;
        self.free(child);
        Ok(())
    }

    /// "`thread` runs from `since` to `now`": the owner of its context that
    /// `available` gives at `since`, and `charge` of the interval to it.
    fn run(&mut self, thread: ObjectRef, since: u64, now: u64) -> Result<(), LedgerError> {
        let owner = self.available(thread, since)?.owner;
        self.charge(thread, owner, since, now)
    }

    /// `charge(thread, owner, since, now)`.
    fn charge(
        &mut self,
        thread: ObjectRef,
        owner: ObjectRef,
        since: u64,
        now: u64,
    ) -> Result<(), LedgerError> {
        self.write(|ledger, table, buffer| charge(ledger, table, buffer, thread, owner, since, now))
    }

    /// `replenish(target, now)`.
    fn replenish(&mut self, target: ReplenishTarget, now: u64) -> Result<(), LedgerError> {
        self.write(|ledger, table, buffer| replenish(ledger, table, buffer, target, now))
    }

    /// `lend(lender, borrower)`.
    fn lend(&mut self, lender: ObjectRef, borrower: ObjectRef) -> Result<(), LedgerError> {
        self.write(|ledger, table, buffer| lend(ledger, table, buffer, lender, borrower))
    }

    /// `withdraw(borrower)`.
    fn withdraw(&mut self, borrower: ObjectRef) -> Result<Withdrawal, LedgerError> {
        self.write(|ledger, table, buffer| withdraw(ledger, table, buffer, borrower))
    }

    /// `available(thread, now)`.
    fn available(&self, thread: ObjectRef, now: u64) -> Result<Available, LedgerError> {
        available(&self.ledger, &self.table, thread, now)
    }

    /// `cpu_time(thread)`.
    fn cpu_time(&self, thread: ObjectRef) -> Result<u64, LedgerError> {
        cpu_time(&self.ledger, &self.table, thread)
    }

    /// The record of the thread slot of `thread`, as the copies give it.
    fn record(&self, thread: ObjectRef) -> Record {
        copies::record_at(&self.ledger, thread.slot)
    }

    /// The record of `thread` brought up to date at `now`, without a write.
    fn record_at(&self, thread: ObjectRef, now: u64) -> Record {
        accounts::up_to_date(self.ledger.period_of(), self.record(thread), now)
    }

    /// The class ledger of `class` brought up to date at `now`, without a
    /// write.
    fn class_at(&self, class: Class, now: u64) -> ClassLedger {
        let current = copies::class_at(&self.ledger, class);
        accounts::class_up_to_date(self.ledger.period_of(), class, current, now)
    }

    /// Everything that the entries change, as the copies give it.
    fn view(&self) -> View {
        view(&self.ledger)
    }

    /// Everything that the entries change, as the last write-back left it.
    fn committed(&self) -> View {
        committed(&self.ledger)
    }
}

impl Ledger {
    /// Everything that the entries change, stored and as the copies give it,
    /// which the tests of the module `ipc` compare. Only this test module
    /// defines it.
    pub(crate) fn snapshot(&self) -> impl PartialEq + use<> {
        (committed(self), view(self), self.copies.len)
    }

    /// What the record of `thread` holds, which the tests of the module `ipc`
    /// compare with their model. Only this test module defines it.
    pub(crate) fn account(&self, thread: ObjectRef) -> Account {
        let record = copies::record_at(self, thread.slot);
        Account {
            spent: (record.spent, record.stamp),
            remaining: remaining(record),
            cpu: record.cpu,
            source: record.source.map(|source| (source.owner, source.depth)),
            effective: record.effective,
        }
    }

    /// The spent of a class ledger and its stamp, as `account` gives them for
    /// a record. Only this test module defines it.
    pub(crate) fn class_spent(&self, class: Class) -> (u64, u64) {
        let current = copies::class_at(self, class);
        (current.spent, current.stamp)
    }

    /// The class, the ceiling and the holdings of the record of each thread
    /// slot, the unallocated holdings and the root flag, as the last
    /// write-back left them, which the tests of the module `creation` compare
    /// with their model. Only this test module defines it.
    pub(crate) fn admitted(&self) -> (Vec<(Class, Class, Amounts)>, Amounts, bool) {
        let records = self.records.iter();
        let records = records.map(|record| (record.class, record.ceiling, record.holdings));
        (records.collect(), self.unallocated, self.root)
    }

    /// Whether the copies are empty, as between two write sets. Only this test
    /// module defines it.
    pub(crate) fn settled(&self) -> bool {
        committed(self) == view(self) && self.copies.len == 0
    }
}

/// What the tests of the module `ipc` read of a budget record.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Account {
    /// The spent and the period index at which it is up to date.
    pub(crate) spent: (u64, u64),
    /// The remaining credit at that period.
    pub(crate) remaining: u64,
    /// The CPU time.
    pub(crate) cpu: u64,
    /// The owner of the borrowed context and the depth of the loan, or none.
    pub(crate) source: Option<(ObjectRef, u8)>,
    /// The effective class.
    pub(crate) effective: Class,
}

/// Everything that the entries change, as the copies give it.
fn view(ledger: &Ledger) -> View {
    View {
        records: (0..RECORDS as u32)
            .map(|slot| copies::record_at(ledger, slot))
            .collect(),
        classes: ledger.copies.classes,
        unallocated: ledger.copies.unallocated,
        root: ledger.copies.root,
    }
}

/// Everything that the entries change, as the last write-back left it.
fn committed(ledger: &Ledger) -> View {
    View {
        records: ledger.records.to_vec(),
        classes: ledger.classes,
        unallocated: ledger.unallocated,
        root: ledger.root,
    }
}

/// The records of the record table, the class ledgers, the unallocated
/// holdings and the root flag, which tests compare field by field.
#[derive(Debug, PartialEq)]
struct View {
    /// The record of each slot of the record table.
    records: Vec<Record>,
    /// The class ledgers.
    classes: Classes,
    /// The unallocated holdings.
    unallocated: Amounts,
    /// The root flag.
    root: bool,
}

/// The remaining credit of a record up to date: its budget less its spent,
/// or 0.
fn remaining(record: Record) -> u64 {
    accounts::budget(record).saturating_sub(record.spent)
}

/// The debt of a record up to date: its spent less its budget, or 0.
fn debt(record: Record) -> u64 {
    record.spent.saturating_sub(accounts::budget(record))
}

/// The `spent` of the tick model: `spent` up to date at the period index
/// `stamp`, brought up to date at each boundary up to the period of `since`
/// and then charged one tick at a time from `since` to `now`, each boundary
/// lowering it by the budget `limit` and at most to 0, and brought up to
/// date at `now`.
fn tick_model(
    period: u64,
    epoch: u64,
    limit: u64,
    spent: u64,
    stamp: u64,
    since: u64,
    now: u64,
) -> u64 {
    let index = |time: u64| (time - epoch) / period;
    let (mut spent, mut current) = (spent, stamp);
    let mut tick = since;
    loop {
        while current < index(tick) {
            spent = spent.saturating_sub(limit);
            current += 1;
        }
        if tick == now {
            return spent;
        }
        spent += 1;
        tick += 1;
    }
}

/// The three classes from the highest.
const CLASSES: [Class; 3] = [Class::Control, Class::Interactive, Class::Background];

/// A generator of fixed seeds for the property tests: xorshift64*, which
/// the tests seed with a constant, so every run draws the same values.
struct Draw(u64);

impl Draw {
    /// The next value.
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }

    /// A value from `low` to `high`, both included.
    fn range(&mut self, low: u64, high: u64) -> u64 {
        low + self.next() % (high - low + 1)
    }
}
