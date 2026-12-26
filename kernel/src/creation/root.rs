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
use crate::KernelRoot;
use crate::address_space::{AsidChoice, RootPlan, Space};
use crate::capabilities::Rights;
use crate::ledger::{self, Admitter, Amounts, Class, Ledger};
use crate::objects::{
    AllocClass, FaultPoint, ObjectError, ObjectKind, ObjectOwner, ObjectRef, Pool, WriteKey,
    WriteSet,
};
use crate::scheduler::{self, RunQueues};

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

/// What the checks of the boot have fixed: the ASID, the two slots and the
/// physical base of the segment of the process slot.
pub(super) struct Checked {
    /// The choice of the ASID.
    asid: AsidChoice,
    /// The process slot.
    process: u32,
    /// The thread slot.
    thread: u32,
    /// The base of the segment.
    base: u64,
}

/// The body of [`super::boot_root`], whose first write set has the
/// fault-injection point `point`.
pub(super) fn boot<'s>(
    root: &mut KernelRoot<'_>,
    ledger: &mut Ledger,
    queues: &mut RunQueues,
    buffers: &mut Buffers,
    segments: Segments<'s>,
    boot: RootBoot,
    point: FaultPoint,
) -> Result<(Process, Step<'s>), CreationError> {
    let checked = check(root, ledger, segments.segments.len(), &boot)?;
    let base = checked.base;
    let reference = match write(root, ledger, queues, buffers, checked, &boot, point) {
        Ok(reference) => reference,
        Err(error) => {
            discard(root, ledger, queues, &mut buffers.buffer);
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
    root: &mut KernelRoot<'_>,
    ledger: &Ledger,
    segments: usize,
    boot: &RootBoot,
) -> Result<Checked, CreationError> {
    if root.capacities.capability_slots() < ROOT_SLOTS {
        return Err(CreationError::RootSlots);
    }
    match ledger::check_root_flag(ledger) {
        Ok(()) => {}
        Err(error) => return Err(CreationError::Ledger(error)),
    }
    let asid = match root.asids.choose() {
        Ok(asid) => asid,
        Err(error) => return Err(CreationError::AddressSpace(error)),
    };
    if loaded_pages(&boot.plan) > boot.loaded {
        return Err(CreationError::Object(ObjectError::QuotaExceeded));
    }
    let range = AllocClass::Control;
    let process = match root.objects.choose(root.first_pool, range) {
        Ok(slot) => slot,
        Err(error) => return Err(CreationError::Object(error)),
    };
    let thread = match root.objects.choose(root.first_pool + 1, range) {
        Ok(slot) => slot,
        Err(error) => return Err(CreationError::Object(error)),
    };
    let base = plans::segment(root.tables, segments, process)?;
    Ok(Checked {
        asid,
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
/// with the process of the thread and the cursor; the admission; and the
/// address space. It gives the process, or an error, whose write set the
/// caller discards.
fn write(
    root: &mut KernelRoot<'_>,
    ledger: &mut Ledger,
    queues: &mut RunQueues,
    buffers: &mut Buffers,
    checked: Checked,
    boot: &RootBoot,
    point: FaultPoint,
) -> Result<ObjectRef, CreationError> {
    let buffer = &mut buffers.buffer;
    let (process, thread) = create(root, buffer, checked.process, checked.thread)?;
    write_back(root, ledger, queues, buffers, point)?;
    staging::set_process(root.slots, thread.slot, process);
    staging::set_cursor(root.slots, process.slot, staging::first(boot, thread));
    admit(root, ledger, queues, &mut buffers.buffer, thread, boot.now)?;
    write_back(root, ledger, queues, buffers, FaultPoint::NONE)?;
    let space = Space::new(root.asids.take(checked.asid));
    stage_space(root, &mut buffers.buffer, process.slot)?;
    plans::write_back(root, buffers, FaultPoint::NONE)?;
    staging::set_space(root.slots, process.slot, space);
    Ok(process)
}

/// The first write set of the boot on the copies: the process in slot
/// `process` and its thread in slot `thread`, both of the kernel domain, with
/// the two capabilities of the root in its fixed slots.
// Skeleton: the charge of the pair to the kernel domain, the limits of the
// root and the charge of its private pages are not written yet, so the
// function refuses after the writes on the copies, which its caller discards:
// no boot changes a state.
fn create(
    root: &mut KernelRoot<'_>,
    buffer: &mut WriteSet,
    process: u32,
    thread: u32,
) -> Result<(ObjectRef, ObjectRef), CreationError> {
    let process = occupy(root, buffer, Pool::Process, root.first_pool, process)?;
    let thread = occupy(root, buffer, Pool::Thread, root.first_pool + 1, thread)?;
    let kind = ObjectKind::Process;
    let slot = PROCESS_SLOT;
    install(root, buffer, process, slot, kind, process, PROCESS_RIGHTS)?;
    let kind = ObjectKind::Thread;
    let slot = THREAD_SLOT;
    install(root, buffer, process, slot, kind, thread, THREAD_RIGHTS)?;
    Err(CreationError::InvalidState)
}

/// Occupies the slot of the pool, whose number is `number`, for the kernel
/// domain, and gives the reference of the new object.
fn occupy(
    root: &mut KernelRoot<'_>,
    buffer: &mut WriteSet,
    pool: Pool,
    number: u64,
    slot: u32,
) -> Result<ObjectRef, CreationError> {
    plans::stage(root, buffer, WriteKey::Slot(pool, slot))?;
    plans::stage(root, buffer, WriteKey::Counts(pool))?;
    let owner = ObjectOwner::Kernel;
    match root.objects.occupy(buffer, number, slot, owner) {
        Ok(reference) => Ok(reference),
        Err(error) => Err(CreationError::Object(error)),
    }
}

/// Installs a capability to the object of the reference, with the rights of
/// the mask, into the slot of the table of the process.
fn install(
    root: &mut KernelRoot<'_>,
    buffer: &mut WriteSet,
    process: ObjectRef,
    slot: u64,
    kind: ObjectKind,
    reference: ObjectRef,
    rights: u64,
) -> Result<(), CreationError> {
    let table = &root.objects;
    let tables = &mut root.capabilities;
    match tables.install(table, buffer, process, slot, kind, reference, rights, 0) {
        Ok(_) => Ok(()),
        Err(error) => Err(CreationError::Capability(error)),
    }
}

/// The second write set of the boot on the copies, 3 items: the admission of
/// the thread of the root by the kernel domain, in the class control, by the
/// ledger and then by the scheduler, which reads the copies of the ledger.
pub(super) fn admit(
    root: &mut KernelRoot<'_>,
    ledger: &mut Ledger,
    queues: &mut RunQueues,
    buffer: &mut WriteSet,
    thread: ObjectRef,
    now: u64,
) -> Result<(), CreationError> {
    let table = &root.objects;
    let (kernel, level) = (Admitter::Kernel, Class::Control);
    let amounts = NO_AMOUNTS;
    match ledger::admit(
        ledger, table, buffer, kernel, thread, level, amounts, level, now,
    ) {
        Ok(()) => {}
        Err(error) => return Err(CreationError::Ledger(error)),
    }
    match scheduler::admit(
        queues, ledger, table, buffer, kernel, thread, level, level, now,
    ) {
        Ok(()) => Ok(()),
        Err(error) => Err(CreationError::Scheduler(error)),
    }
}

/// The third write set of the boot, 1 item: the process slot, whose address
/// space the caller keeps beside the buffer and writes after the write-back.
pub(super) fn stage_space(
    root: &mut KernelRoot<'_>,
    buffer: &mut WriteSet,
    slot: u32,
) -> Result<(), CreationError> {
    plans::stage(root, buffer, WriteKey::Slot(Pool::Process, slot))
}

/// Writes the write set in progress back: the buffer first, at `point`, then
/// the changed counts, the ledger and the run queues. At an armed
/// fault-injection point it writes nothing, and the copies stay for their
/// discard.
pub(super) fn write_back(
    root: &mut KernelRoot<'_>,
    ledger: &mut Ledger,
    queues: &mut RunQueues,
    buffers: &mut Buffers,
    point: FaultPoint,
) -> Result<(), CreationError> {
    plans::write_back(root, buffers, point)?;
    ledger.commit();
    queues.commit();
    Ok(())
}

/// Discards the write set in progress: the buffer, the changed counts and the
/// copies of the ledger and of the run queues.
fn discard(
    root: &mut KernelRoot<'_>,
    ledger: &mut Ledger,
    queues: &mut RunQueues,
    buffer: &mut WriteSet,
) {
    buffer.discard();
    root.capabilities.drop_counts();
    ledger.discard();
    queues.discard();
}
