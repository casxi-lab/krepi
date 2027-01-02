//! The reap of a dead process, by a call of its owner or by a step of the destruction of
//! its owner.
//!
//! Feature: krepi.kernel.process-lifecycle
//!
//! Both make the same transaction: the holdings of the thread and the limits of the
//! process return to the owner, and the slots of the two are released. After the
//! write-back the process leaves the chain of its owner, and its rows are emptied. An
//! error leaves every state as it was.
//!
//! The order of its parts matters twice, and nothing below checks it: the wrong one gives
//! no error. The current dispatch is charged before the holdings return, so that its
//! interval counts against the budget from before; and the limits return before the slot of
//! the process is released, since the release empties the record that holds them.

use super::{LifecycleError, NO_PROCESS, State, errors, records, transaction};
use crate::capabilities::{Handle, Rights, Tables};
use crate::context::Bounds;
use crate::ipc::{Codes, IpcCopies};
use crate::ledger::{self, Ledger, LedgerError};
use crate::objects::{
    AllocClass, FaultPoint, ObjectError, ObjectKind, ObjectOwner, ObjectRef, ObjectTable, Occupant,
    Pool, QuotaItem, QuotaRecord, WriteKey, WriteSet,
};
use crate::scheduler::{self, RunQueues};
use crate::waits::WaitCopies;
use crate::{Buffers, CallTables, PROCESSES, SlotTables, names, thread_of};

/// The parties of a reap, as its checks have fixed them.
#[derive(Clone, Copy)]
pub(super) struct Reaping {
    /// The dead process.
    child: ObjectRef,
    /// Its thread.
    thread: ObjectRef,
    /// Its owner.
    owner: ObjectRef,
    /// The thread of its owner.
    owner_thread: ObjectRef,
    /// The link of the child of the owner before it.
    previous: u32,
    /// The link of the child of the owner after it.
    next: u32,
}

/// The body of [`super::reap`], with the fault-injection point `point` of its one
/// transaction.
pub(super) fn reap(
    objects: &mut ObjectTable<'_>,
    tables: &mut Tables,
    slots: &mut SlotTables,
    calls: &mut CallTables,
    ledger: &mut Ledger,
    queues: &mut RunQueues,
    buffers: &mut Buffers,
    copies: &mut IpcCopies,
    w_copies: &mut WaitCopies,
    bounds: &Bounds,
    codes: &Codes,
    caller: ObjectRef,
    process: Handle,
    now: u64,
    point: FaultPoint,
) -> Result<(), LifecycleError> {
    let reaping = checked(objects, tables, slots, caller, process)?;
    let buffer = &mut buffers.buffer;
    let requeues = true;
    let made = stage_reap(objects, ledger, queues, buffer, reaping, requeues, now);
    transaction::conclude(
        objects, tables, slots, calls, ledger, queues, buffers, copies, w_copies, bounds, codes,
        made, point,
    )?;
    clear(slots, reaping);
    Ok(())
}

/// The reap of the dead process `child` by its owner, the dying process of the slot `owner`.
/// Its caller has found both, so it looks for their threads alone. No dispatch runs on the
/// context of the owner any more, so none is charged.
pub(super) fn by_owner(
    objects: &mut ObjectTable<'_>,
    tables: &mut Tables,
    slots: &mut SlotTables,
    calls: &mut CallTables,
    ledger: &mut Ledger,
    queues: &mut RunQueues,
    buffers: &mut Buffers,
    copies: &mut IpcCopies,
    w_copies: &mut WaitCopies,
    bounds: &Bounds,
    codes: &Codes,
    child: ObjectRef,
    owner: u32,
    now: u64,
    point: FaultPoint,
) -> Result<(), LifecycleError> {
    let owner = held(objects.occupant(Pool::Process, owner))?;
    let reaping = parties(objects, slots, child, owner)?;
    let buffer = &mut buffers.buffer;
    let requeues = false;
    let made = stage_reap(objects, ledger, queues, buffer, reaping, requeues, now);
    transaction::conclude(
        objects, tables, slots, calls, ledger, queues, buffers, copies, w_copies, bounds, codes,
        made, point,
    )?;
    clear(slots, reaping);
    Ok(())
}

/// The checks of `reap` in their order: the lookup, the owner whatever the state is, and
/// the state. They write nothing.
fn checked(
    objects: &mut ObjectTable<'_>,
    tables: &Tables,
    slots: &SlotTables,
    caller: ObjectRef,
    process: Handle,
) -> Result<Reaping, LifecycleError> {
    let (kind, rights) = (ObjectKind::Process, Rights::CONTROL);
    let child = errors::found(tables.lookup(objects, caller, process, kind, rights))?;
    if !owns(objects.occupant(Pool::Process, child.slot), caller) {
        return Err(LifecycleError::NotOwner);
    }
    match records::state_of(&slots.records, child.slot) {
        State::Dead => parties(objects, slots, child, caller),
        State::Alive | State::Dying => Err(LifecycleError::InvalidState),
    }
}

/// Whether the process `caller` owns the process in a slot. No process owns the root.
fn owns(occupant: Option<Occupant>, caller: ObjectRef) -> bool {
    match occupant {
        Some(Occupant { owner, .. }) => match owner {
            ObjectOwner::Process(owner) => names(Some(owner), caller),
            ObjectOwner::Kernel => false,
        },
        None => false,
    }
}

/// The parties of the reap of `child` by `owner`, or `InvalidState` when one of the two has
/// no thread, or `child` no record. It writes nothing.
pub(super) fn parties(
    objects: &mut ObjectTable<'_>,
    slots: &SlotTables,
    child: ObjectRef,
    owner: ObjectRef,
) -> Result<Reaping, LifecycleError> {
    // For a process without a thread the slot is beyond the pool.
    let slot = thread_of(&slots.processes, child) as u32;
    let thread = held(objects.occupant(Pool::Thread, slot))?;
    let slot = thread_of(&slots.processes, owner) as u32;
    let owner_thread = held(objects.occupant(Pool::Thread, slot))?;
    let index = child.slot as usize;
    if index >= PROCESSES {
        return Err(LifecycleError::InvalidState);
    }
    Ok(Reaping {
        child,
        thread,
        owner,
        owner_thread,
        previous: slots.records[index].previous_sibling,
        next: slots.records[index].next_sibling,
    })
}

/// The reference of the object in a slot, or `InvalidState` for a slot without one.
fn held(occupant: Option<Occupant>) -> Result<ObjectRef, LifecycleError> {
    match occupant {
        Some(Occupant { reference, .. }) => Ok(reference),
        None => Err(LifecycleError::InvalidState),
    }
}

/// Ends the process in the tables by slot number, after the write-back: first its place in
/// the chain of its owner, which its record gives, then that record, its other rows and
/// those of its thread.
fn clear(slots: &mut SlotTables, reaping: Reaping) {
    let child = reaping.child.slot;
    records::unlink(&mut slots.records, child, reaping.owner.slot);
    records::clear(&mut slots.records, child);
    slots.clear(child, reaping.thread.slot);
}

/// The items of a reap, on the copies. With `requeues` it first charges the current
/// dispatch if that runs on the context of the thread of the owner. It stages at most 10
/// items, and at most 7 without `requeues`, where the process is the first child.
pub(super) fn stage_reap(
    objects: &mut ObjectTable<'_>,
    ledger: &mut Ledger,
    queues: &mut RunQueues,
    buffer: &mut WriteSet,
    reaping: Reaping,
    requeues: bool,
    now: u64,
) -> Result<(), LifecycleError> {
    charge_dispatch(objects, ledger, queues, buffer, reaping, requeues, now)?;
    return_holdings(objects, ledger, buffer, reaping, now)?;
    return_limits(buffer, reaping.child.slot, reaping.owner.slot)?;
    release_slots(objects, buffer, reaping)
}

/// Charges the current dispatch up to `now` and continues it, when `requeues` asks for it
/// and the dispatch runs on the context of the thread of the owner.
fn charge_dispatch(
    objects: &mut ObjectTable<'_>,
    ledger: &mut Ledger,
    queues: &mut RunQueues,
    buffer: &mut WriteSet,
    reaping: Reaping,
    requeues: bool,
    now: u64,
) -> Result<(), LifecycleError> {
    if !requeues {
        return Ok(());
    }
    let current = match scheduler::running(queues) {
        Some(running) => running.thread,
        None => return Ok(()),
    };
    let owner = match ledger::available(ledger, objects, current, now) {
        Ok(available) => available.owner,
        Err(error) => return Err(errors::of_ledger(error)),
    };
    if !names(Some(owner), reaping.owner_thread) {
        return Ok(());
    }
    match scheduler::requeue(queues, ledger, objects, buffer, current, now) {
        Ok(()) => Ok(()),
        Err(error) => Err(errors::of_scheduler(error)),
    }
}

/// The return of the holdings of the thread to that of the owner, and the stages of the
/// other items. The function takes the table by `&`, so it has no branch.
fn return_holdings(
    objects: &ObjectTable<'_>,
    ledger: &mut Ledger,
    buffer: &mut WriteSet,
    reaping: Reaping,
    now: u64,
) -> Result<(), LifecycleError> {
    let (child, thread, owner) = (reaping.child.slot, reaping.thread, reaping.owner_thread);
    let released = ledger::release(ledger, objects, buffer, owner, thread, now);
    let staged = [
        buffer.stage(objects, WriteKey::Slot(Pool::Process, child)),
        buffer.stage(objects, WriteKey::Slot(Pool::Process, reaping.owner.slot)),
        buffer.stage(objects, WriteKey::Slot(Pool::Thread, thread.slot)),
        buffer.stage(objects, WriteKey::Counts(Pool::Process)),
        buffer.stage(objects, WriteKey::Counts(Pool::Thread)),
        buffer.stage(objects, sibling_key(reaping.previous, child)),
        buffer.stage(objects, sibling_key(reaping.next, child)),
    ];
    first_error(&staged, released)
}

/// The key of the process slot of a link, and that of the slot `child` again for no link.
fn sibling_key(link: u32, child: u32) -> WriteKey {
    if link == NO_PROCESS {
        WriteKey::Slot(Pool::Process, child)
    } else {
        WriteKey::Slot(Pool::Process, link - 1)
    }
}

/// The first error of the stages, or that of the return of the holdings.
fn first_error(
    staged: &[Result<(), ObjectError>],
    released: Result<(), LedgerError>,
) -> Result<(), LifecycleError> {
    let mut index = 0;
    while index < staged.len() {
        errors::staged(staged[index])?;
        index += 1;
    }
    match released {
        Ok(()) => Ok(()),
        Err(error) => Err(errors::of_ledger(error)),
    }
}

/// The return of the limits of the process slot `child` to the process slot `owner`, which
/// then has one child process less, in the copies of their quota records.
fn return_limits(buffer: &mut WriteSet, child: u32, owner: u32) -> Result<(), LifecycleError> {
    let child = WriteKey::Slot(Pool::Process, child);
    let owner = WriteKey::Slot(Pool::Process, owner);
    let mut left = record_of(buffer, child)?;
    let mut own = record_of(buffer, owner)?;
    errors::staged(own.merge(&mut left))?;
    errors::staged(own.credit(QuotaItem::ChildProcesses, 1, AllocClass::Ordinary))?;
    errors::staged(buffer.set_record(owner, own))?;
    errors::staged(buffer.set_record(child, left))
}

/// The quota record in the copy of the key, or `InvalidState` for a key without one.
fn record_of(buffer: &WriteSet, key: WriteKey) -> Result<QuotaRecord, LifecycleError> {
    match buffer.record(key) {
        Some(record) => Ok(record),
        None => Err(LifecycleError::InvalidState),
    }
}

/// The release of the slots of the thread and of the process, in the copies. The function
/// takes the table by `&`, so it has no branch.
fn release_slots(
    objects: &ObjectTable<'_>,
    buffer: &mut WriteSet,
    reaping: Reaping,
) -> Result<(), LifecycleError> {
    let thread = objects.release(buffer, reaping.thread, ObjectKind::Thread);
    let child = objects.release(buffer, reaping.child, ObjectKind::Process);
    errors::first(errors::staged(thread), errors::staged(child))
}
