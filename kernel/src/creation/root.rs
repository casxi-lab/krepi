//! The boot of the root: its checks, its write sets and the first plan of its
//! lower tables.
//!
//! Feature: krepi.kernel.root
//!
//! The first write set occupies the process and the thread of the root, and
//! the second admits the thread, since the ledger and the scheduler resolve it
//! in the object table as the last write-back left it. No entry runs between
//! the two and nothing refuses. Then the root takes its ASID, a third write
//! set records its address space, and the copy of the lower kernel set into
//! its segment is the first plan. The function that makes a write set on the
//! copies is not the one that writes it back.

use super::{
    Buffers, CreationError, PROCESS_SLOT, Process, RootBoot, Segments, Step, THREAD_SLOT, plans,
    staging,
};
use crate::address_space::{AsidChoice, Asids, RootPlan, Space, TablePool};
use crate::capabilities::{self, CapabilityError, Handle, Rights};
use crate::ledger::{self, Admitter, Amounts, Class, Ledger, LedgerError};
use crate::loader;
use crate::objects::{
    AllocClass, Capacities, FaultPoint, Limits, ObjectError, ObjectKind, ObjectOwner, ObjectRef,
    ObjectTable, Pool, QuotaItem, QuotaRecord, WriteKey, WriteSet,
};
use crate::scheduler::{self, RunQueues, SchedulerError};
use crate::{SlotTables, lifecycle, vm};

/// The fixed slots of the root, which its capability table must have.
const ROOT_SLOTS: u32 = 2;

/// The rights of the capability of the root to itself: every right to a
/// process.
const PROCESS_RIGHTS: u64 = THREAD_RIGHTS | Rights::CREATE.0 as u64;

/// The rights of the capability of the root to its thread: every right to a
/// thread.
const THREAD_RIGHTS: u64 =
    (Rights::OBSERVE.0 | Rights::CONTROL.0 | Rights::GRANT.0 | Rights::REVOKE.0) as u64;

/// The amounts of the admission of the root, which `ledger::admit` does not
/// read for the kernel domain.
const NO_AMOUNTS: Amounts = Amounts {
    control: 0,
    interactive: 0,
    background: 0,
};

/// What the checks of the boot have fixed: the ASID, the private pages of
/// loaded images with their limit, the two slots and the physical base of the
/// segment of the process slot.
pub(super) struct Checked {
    /// The choice of the ASID.
    asid: AsidChoice,
    /// The private pages that the root is charged.
    pages: u64,
    /// The limit of the root on these pages.
    loaded: u64,
    /// The process slot.
    process: u32,
    /// The thread slot.
    thread: u32,
    /// The base of the segment.
    base: u64,
}

/// The body of [`super::boot_root`] on the parts of the root, whose first
/// write set has the fault-injection point `point`. The first plan is made
/// after the last write-back, when no write set is in progress, so its error
/// discards nothing.
pub(super) fn boot<'s>(
    objects: &mut ObjectTable<'_>,
    capacities: Capacities,
    first_pool: u64,
    capabilities: &mut capabilities::Tables,
    asids: &mut Asids,
    tables: TablePool,
    limits: loader::Limits,
    slots: &mut SlotTables,
    ledger: &mut Ledger,
    queues: &mut RunQueues,
    buffers: &mut Buffers,
    segments: Segments<'s>,
    boot: RootBoot,
    point: FaultPoint,
) -> Result<(Process, Step<'s>), CreationError> {
    let lent = segments.segments.len();
    let checked = check(
        objects, capacities, first_pool, asids, tables, limits, ledger, lent, &boot,
    )?;
    let base = checked.base;
    let written = write(
        objects,
        capacities,
        first_pool,
        capabilities,
        asids,
        slots,
        ledger,
        queues,
        buffers,
        checked,
        &boot,
        point,
    );
    let reference = match written {
        Ok(reference) => reference,
        Err(error) => {
            discard(capabilities, ledger, queues, &mut buffers.buffer);
            return Err(error);
        }
    };
    match plans::clone_kernel(segments, reference.slot, base) {
        Ok(step) => Ok((Process { reference }, step)),
        Err(error) => Err(error),
    }
}

/// The checks of the boot, in the order of the contract, which write nothing:
/// `segments` is the number of segments that the caller lends.
pub(super) fn check(
    objects: &mut ObjectTable<'_>,
    capacities: Capacities,
    first_pool: u64,
    asids: &Asids,
    tables: TablePool,
    limits: loader::Limits,
    ledger: &Ledger,
    segments: usize,
    boot: &RootBoot,
) -> Result<Checked, CreationError> {
    if capacities.capability_slots() < ROOT_SLOTS {
        return Err(CreationError::RootSlots);
    }
    match ledger::check_root_flag(ledger) {
        Ok(()) => {}
        Err(error) => return Err(CreationError::Ledger(error)),
    }
    let asid = match asids.choose() {
        Ok(asid) => asid,
        Err(error) => return Err(CreationError::AddressSpace(error)),
    };
    let pages = loaded_pages(&boot.plan);
    let loaded = limits.root_private_pages as u64;
    if pages > loaded {
        return Err(CreationError::Object(ObjectError::QuotaExceeded));
    }
    let process = match objects.choose(first_pool, AllocClass::Control) {
        Ok(slot) => slot,
        Err(error) => return Err(CreationError::Object(error)),
    };
    // The number of the thread pool follows that of the process pool.
    let thread = match objects.choose(first_pool + 1, AllocClass::Control) {
        Ok(slot) => slot,
        Err(error) => return Err(CreationError::Object(error)),
    };
    let base = plans::segment(tables, segments, process)?;
    Ok(Checked {
        asid,
        pages,
        loaded,
        process,
        thread,
        base,
    })
}

/// The private pages of the plan that count as pages of loaded images: all but
/// the page of the boot information.
fn loaded_pages(plan: &RootPlan) -> u64 {
    let pages = plan.private_pages();
    if pages == 0 { 0 } else { pages - 1 }
}

/// The writes of the boot after its checks: the first write set, at `point`,
/// with the process of the thread, the cursor, the VM head and the lifecycle
/// record; the admission; and, once the ASID is taken, the address space. It gives
/// the process, or an error, whose write set the caller discards; the write sets
/// before it stay.
fn write(
    objects: &mut ObjectTable<'_>,
    capacities: Capacities,
    first_pool: u64,
    capabilities: &mut capabilities::Tables,
    asids: &mut Asids,
    slots: &mut SlotTables,
    ledger: &mut Ledger,
    queues: &mut RunQueues,
    buffers: &mut Buffers,
    checked: Checked,
    boot: &RootBoot,
    point: FaultPoint,
) -> Result<ObjectRef, CreationError> {
    let (process, thread) = create(
        objects,
        capacities,
        first_pool,
        capabilities,
        &mut buffers.buffer,
        &checked,
        boot,
    )?;
    write_back(objects, capabilities, ledger, queues, buffers, point)?;
    staging::set_process(slots, thread.slot, process);
    staging::set_cursor(slots, process.slot, staging::first(boot, thread));
    plans::empty_regions(slots, process.slot);
    lifecycle::init(&mut slots.records, process, ObjectOwner::Kernel);
    let buffer = &mut buffers.buffer;
    admit(objects, ledger, queues, buffer, thread, boot.now)?;
    let none = FaultPoint::NONE;
    write_back(objects, capabilities, ledger, queues, buffers, none)?;
    let space = Space::new(asids.take(checked.asid));
    stage_space(objects, &mut buffers.buffer, process.slot)?;
    plans::write_back(objects, capabilities, buffers, none)?;
    staging::set_space(slots, process.slot, space);
    Ok(process)
}

/// The first write set of the boot on the copies, 8 items: the process and its
/// thread in the slots that the checks chose, both of the kernel domain, which
/// is charged for the pair; the starting limits of the root and then, within
/// them, the charge of its private pages; and the two capabilities of the root
/// in its fixed slots. It gives the process and the thread. The process of the
/// thread, the cursor and the lifecycle record belong to the items of the two
/// slots, and the caller writes them after the write-back. The empty VM head of the
/// root has an item of its own and is written then too.
pub(super) fn create(
    objects: &mut ObjectTable<'_>,
    capacities: Capacities,
    first_pool: u64,
    capabilities: &mut capabilities::Tables,
    buffer: &mut WriteSet,
    checked: &Checked,
    boot: &RootBoot,
) -> Result<(ObjectRef, ObjectRef), CreationError> {
    let owner = ObjectOwner::Kernel;
    let number = first_pool;
    let pool = Pool::Process;
    let process = occupy(objects, buffer, pool, number, checked.process, owner)?;
    let number = number + 1;
    let pool = Pool::Thread;
    let thread = occupy(objects, buffer, pool, number, checked.thread, owner)?;
    let key = WriteKey::Kernel;
    let item = QuotaItem::ChildProcesses;
    plans::stage(objects, buffer, key)?;
    plans::stage(objects, buffer, vm::head_key(process.slot))?;
    charge(buffer, key, item, 1, AllocClass::Control)?;
    let key = WriteKey::Slot(Pool::Process, process.slot);
    let item = QuotaItem::LoadedPages;
    let limits = capacities.root_limits(boot.committed, checked.loaded);
    start(buffer, key, limits)?;
    charge(buffer, key, item, checked.pages, AllocClass::Ordinary)?;
    let kind = ObjectKind::Process;
    let slot = PROCESS_SLOT;
    install(
        objects,
        capabilities,
        buffer,
        process,
        slot,
        kind,
        process,
        PROCESS_RIGHTS,
    )?;
    let kind = ObjectKind::Thread;
    let slot = THREAD_SLOT;
    install(
        objects,
        capabilities,
        buffer,
        process,
        slot,
        kind,
        thread,
        THREAD_RIGHTS,
    )?;
    Ok((process, thread))
}

/// Occupies the slot of the pool, whose number is `number`, for `owner`, and
/// gives the reference of the new object. Without the copies of the slot and of
/// the counts, `ObjectTable::occupy` changes nothing.
pub(super) fn occupy(
    objects: &ObjectTable<'_>,
    buffer: &mut WriteSet,
    pool: Pool,
    number: u64,
    slot: u32,
    owner: ObjectOwner,
) -> Result<ObjectRef, CreationError> {
    let first = plans::stage(objects, buffer, WriteKey::Slot(pool, slot));
    let second = plans::stage(objects, buffer, WriteKey::Counts(pool));
    let occupied = objects.occupy(buffer, number, slot, owner);
    reference_of(plans::both(first, second), occupied)
}

/// The reference that an occupation gives, once its items are staged.
fn reference_of(
    staged: Result<(), CreationError>,
    occupied: Result<ObjectRef, ObjectError>,
) -> Result<ObjectRef, CreationError> {
    staged?;
    match occupied {
        Ok(reference) => Ok(reference),
        Err(error) => Err(CreationError::Object(error)),
    }
}

/// Charges `amount` to the item of the quota record of the key, in the
/// allocation class.
fn charge(
    buffer: &mut WriteSet,
    key: WriteKey,
    item: QuotaItem,
    amount: u64,
    allocation: AllocClass,
) -> Result<(), CreationError> {
    let mut record = record_of(buffer, key)?;
    plans::carried(record.charge(item, amount, allocation))?;
    plans::carried(buffer.set_record(key, record))
}

/// Writes the starting limits of the root into the quota record of the key.
fn start(buffer: &mut WriteSet, key: WriteKey, limits: Limits) -> Result<(), CreationError> {
    let mut record = record_of(buffer, key)?;
    plans::carried(record.start_root(limits))?;
    plans::carried(buffer.set_record(key, record))
}

/// The quota record in the copy of the key, or `InvalidState` of the objects
/// component for a key without one in the buffer.
pub(super) fn record_of(buffer: &WriteSet, key: WriteKey) -> Result<QuotaRecord, CreationError> {
    match buffer.record(key) {
        Some(record) => Ok(record),
        None => Err(CreationError::Object(ObjectError::InvalidState)),
    }
}

/// Installs a capability to the object of the reference, with the rights of
/// the mask, into the slot of the table of the process.
fn install(
    objects: &ObjectTable<'_>,
    capabilities: &mut capabilities::Tables,
    buffer: &mut WriteSet,
    process: ObjectRef,
    slot: u64,
    kind: ObjectKind,
    reference: ObjectRef,
    rights: u64,
) -> Result<(), CreationError> {
    let handle = capabilities.install(objects, buffer, process, slot, kind, reference, rights, 0);
    installed(handle)
}

/// The result of an installation, whose handle the slot fixes.
fn installed(handle: Result<Handle, CapabilityError>) -> Result<(), CreationError> {
    match handle {
        Ok(_) => Ok(()),
        Err(error) => Err(CreationError::Capability(error)),
    }
}

/// The second write set of the boot on the copies, 3 items: the admission of
/// the thread of the root by the kernel domain, in the class control, by the
/// ledger and then by the scheduler, which reads the copies of the ledger.
/// After an error of the ledger the scheduler still changes no more than the
/// buffer and its copies, which the caller discards with the others.
pub(super) fn admit(
    objects: &ObjectTable<'_>,
    ledger: &mut Ledger,
    queues: &mut RunQueues,
    buffer: &mut WriteSet,
    thread: ObjectRef,
    now: u64,
) -> Result<(), CreationError> {
    let (kernel, level) = (Admitter::Kernel, Class::Control);
    let amounts = NO_AMOUNTS;
    let recorded = ledger::admit(
        ledger, objects, buffer, kernel, thread, level, amounts, level, now,
    );
    let queued = scheduler::admit(
        queues, ledger, objects, buffer, kernel, thread, level, level, now,
    );
    admitted(recorded, queued)
}

/// The result of the two admissions: the error of the ledger before that of
/// the scheduler.
fn admitted(
    recorded: Result<(), LedgerError>,
    queued: Result<(), SchedulerError>,
) -> Result<(), CreationError> {
    match recorded {
        Ok(()) => {}
        Err(error) => return Err(CreationError::Ledger(error)),
    }
    match queued {
        Ok(()) => Ok(()),
        Err(error) => Err(CreationError::Scheduler(error)),
    }
}

/// The third write set of the boot, 1 item: the process slot, whose address
/// space the caller keeps beside the buffer and writes after the write-back.
pub(super) fn stage_space(
    objects: &ObjectTable<'_>,
    buffer: &mut WriteSet,
    slot: u32,
) -> Result<(), CreationError> {
    plans::stage(objects, buffer, WriteKey::Slot(Pool::Process, slot))
}

/// Writes the write set in progress back: the buffer first, at `point`, then
/// the changed counts, the ledger and the run queues. At an armed
/// fault-injection point it writes nothing, and the copies stay for their
/// discard.
pub(super) fn write_back(
    objects: &mut ObjectTable<'_>,
    capabilities: &mut capabilities::Tables,
    ledger: &mut Ledger,
    queues: &mut RunQueues,
    buffers: &mut Buffers,
    point: FaultPoint,
) -> Result<(), CreationError> {
    plans::write_back(objects, capabilities, buffers, point)?;
    ledger.commit();
    queues.commit();
    Ok(())
}

/// Discards the write set in progress: the buffer, the changed counts and the
/// copies of the ledger and of the run queues.
pub(super) fn discard(
    capabilities: &mut capabilities::Tables,
    ledger: &mut Ledger,
    queues: &mut RunQueues,
    buffer: &mut WriteSet,
) {
    buffer.discard();
    capabilities.drop_counts();
    ledger.discard();
    queues.discard();
}

#[cfg(test)]
pub(super) mod old;
