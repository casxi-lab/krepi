//! The first write set of the boot of the root before the VM head of the root
//! was staged before its capabilities: the code of krepi commit 9b6241c at the
//! lines below, copied verbatim with the suffix `_old` added to each name and to
//! each call of a copied item, for the differential tests.
//!
//! - `kernel/src/creation/root.rs:217-273`: `create`;
//! - `kernel/src/creation/root.rs:275-289`: `occupy`.
//!
//! Feature: krepi.kernel.root

use super::*;

/// The first write set of the boot on the copies, 8 items: the process and its
/// thread in the slots that the checks chose, both of the kernel domain, which
/// is charged for the pair; the starting limits of the root and then, within
/// them, the charge of its private pages; and the two capabilities of the root
/// in its fixed slots. It gives the process and the thread. The process of the
/// thread and the cursor belong to the items of the two slots, and the caller
/// writes them after the write-back. The empty VM head of the root has an item of its
/// own and is written then too.
pub(in crate::creation) fn create_old(
    objects: &mut ObjectTable<'_>,
    capacities: Capacities,
    first_pool: u64,
    capabilities: &mut capabilities::Tables,
    buffer: &mut WriteSet,
    checked: &Checked,
    boot: &RootBoot,
) -> Result<(ObjectRef, ObjectRef), CreationError> {
    let number = first_pool;
    let process = occupy_old(objects, buffer, Pool::Process, number, checked.process)?;
    let number = number + 1;
    let thread = occupy_old(objects, buffer, Pool::Thread, number, checked.thread)?;
    let key = WriteKey::Kernel;
    let item = QuotaItem::ChildProcesses;
    plans::stage(objects, buffer, key)?;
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
    plans::stage(objects, buffer, vm::head_key(process.slot))?;
    Ok((process, thread))
}

/// Occupies the slot of the pool, whose number is `number`, for the kernel
/// domain, and gives the reference of the new object. Without the copies of
/// the slot and of the counts, `ObjectTable::occupy` changes nothing.
fn occupy_old(
    objects: &ObjectTable<'_>,
    buffer: &mut WriteSet,
    pool: Pool,
    number: u64,
    slot: u32,
) -> Result<ObjectRef, CreationError> {
    let first = plans::stage(objects, buffer, WriteKey::Slot(pool, slot));
    let second = plans::stage(objects, buffer, WriteKey::Counts(pool));
    let occupied = objects.occupy(buffer, number, slot, ObjectOwner::Kernel);
    reference_of(plans::both(first, second), occupied)
}
