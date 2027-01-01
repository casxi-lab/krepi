//! The creation of an endpoint and of a notification: the checks, and the write
//! set on the copies, which the dispatch ends.
//!
//! Feature: krepi.kernel.creation
//!
//! The two kinds have the same checks after their lookups and the same write set
//! but for the binding of an endpoint, so both take what differs between them
//! from an [`Object`].

use super::{CreationError, checks, plans, staging};
use crate::capabilities::{self, Handle, Rights};
use crate::ipc::{self, IpcCopies};
use crate::objects::{
    AllocClass, Capacities, ObjectError, ObjectKind, ObjectOwner, ObjectRef, ObjectTable, Pool,
    QuotaItem, WriteKey, WriteSet,
};
use crate::{SlotTables, lifecycle};

/// What the creation of an object of a kind takes.
#[derive(Clone, Copy)]
struct Object {
    /// The kind.
    kind: ObjectKind,
    /// The pool.
    pool: Pool,
    /// The number of the pool after that of the process pool.
    after: u64,
    /// The quota item that the object is charged to.
    item: QuotaItem,
    /// The rights of the first capability, every right of the kind.
    rights: u64,
}

/// An endpoint.
const ENDPOINT: Object = Object {
    kind: ObjectKind::Endpoint,
    pool: Pool::Endpoint,
    after: 2,
    item: QuotaItem::Endpoints,
    rights: (Rights::SEND.0 | Rights::RECEIVE.0 | Rights::GRANT.0 | Rights::REVOKE.0) as u64,
};

/// A notification.
const NOTIFICATION: Object = Object {
    kind: ObjectKind::Notification,
    pool: Pool::Notification,
    after: 3,
    item: QuotaItem::Notifications,
    rights: (Rights::SIGNAL.0 | Rights::WAIT.0 | Rights::GRANT.0 | Rights::REVOKE.0) as u64,
};

/// The body of [`super::create_endpoint`] on the parts of the root.
pub(super) fn endpoint(
    objects: &mut ObjectTable<'_>,
    capacities: Capacities,
    first_pool: u64,
    capabilities: &mut capabilities::Tables,
    slots: &SlotTables,
    copies: &mut IpcCopies,
    buffer: &mut WriteSet,
    caller: ObjectRef,
    create: Handle,
    thread: Handle,
    slot: u64,
) -> Result<Handle, CreationError> {
    let (chosen, bound) = check_endpoint(
        objects,
        capacities,
        first_pool,
        capabilities,
        slots,
        buffer,
        caller,
        create,
        thread,
        slot,
    )?;
    let (endpoint, handle) = make(
        objects,
        first_pool,
        capabilities,
        buffer,
        caller,
        slot,
        ENDPOINT,
        chosen,
    )?;
    match ipc::init_endpoint(copies, objects, buffer, endpoint, bound) {
        Ok(()) => Ok(handle),
        Err(error) => Err(CreationError::Ipc(error)),
    }
}

/// The body of [`super::create_notification`] on the parts of the root.
pub(super) fn notification(
    objects: &mut ObjectTable<'_>,
    capacities: Capacities,
    first_pool: u64,
    capabilities: &mut capabilities::Tables,
    buffer: &mut WriteSet,
    caller: ObjectRef,
    create: Handle,
    slot: u64,
) -> Result<Handle, CreationError> {
    let chosen = check_notification(
        objects,
        capacities,
        first_pool,
        capabilities,
        buffer,
        caller,
        create,
        slot,
    )?;
    let (_, handle) = make(
        objects,
        first_pool,
        capabilities,
        buffer,
        caller,
        slot,
        NOTIFICATION,
        chosen,
    )?;
    Ok(handle)
}

/// The checks of an endpoint, which write nothing: the slot of its pool, and the
/// thread that it is bound to. The process of this thread is alive, by
/// [`lifecycle::is_alive`].
fn check_endpoint(
    objects: &mut ObjectTable<'_>,
    capacities: Capacities,
    first_pool: u64,
    capabilities: &capabilities::Tables,
    slots: &SlotTables,
    buffer: &WriteSet,
    caller: ObjectRef,
    create: Handle,
    thread: Handle,
    slot: u64,
) -> Result<(u32, ObjectRef), CreationError> {
    checks::in_table(slot, capacities)?;
    let create = capabilities.lookup(objects, caller, create, ObjectKind::Process, Rights::CREATE);
    let thread = capabilities.lookup(objects, caller, thread, ObjectKind::Thread, Rights::CONTROL);
    let (create, thread) = checks::both(checks::found(create), checks::found(thread))?;
    checks::own_process(caller, create)?;
    let process = staging::process_at(slots, thread.object.slot);
    alive(objects, slots, process)?;
    let number = first_pool + ENDPOINT.after;
    let item = ENDPOINT.item;
    let chosen = check_object(objects, number, capabilities, buffer, caller, slot, item)?;
    Ok((chosen, thread.object))
}

/// The process of the bound thread is alive (`ProcessNotAlive`). A live thread has
/// a process.
fn alive(
    objects: &mut ObjectTable<'_>,
    slots: &SlotTables,
    process: Option<ObjectRef>,
) -> Result<(), CreationError> {
    match process {
        Some(process) => {
            if lifecycle::is_alive(objects, &slots.records, process) {
                Ok(())
            } else {
                Err(CreationError::ProcessNotAlive)
            }
        }
        None => Err(CreationError::ProcessNotAlive),
    }
}

/// The checks of a notification, which write nothing: the slot of its pool.
fn check_notification(
    objects: &mut ObjectTable<'_>,
    capacities: Capacities,
    first_pool: u64,
    capabilities: &capabilities::Tables,
    buffer: &WriteSet,
    caller: ObjectRef,
    create: Handle,
    slot: u64,
) -> Result<u32, CreationError> {
    checks::in_table(slot, capacities)?;
    let create = capabilities.lookup(objects, caller, create, ObjectKind::Process, Rights::CREATE);
    checks::own_process(caller, checks::found(create)?)?;
    let number = first_pool + NOTIFICATION.after;
    let item = NOTIFICATION.item;
    check_object(objects, number, capabilities, buffer, caller, slot, item)
}

/// The checks after the lookups: the slot of the table of the caller, its quota
/// for one object of the item, and the slot of the pool of the number, which they
/// give.
fn check_object(
    objects: &mut ObjectTable<'_>,
    number: u64,
    capabilities: &capabilities::Tables,
    buffer: &WriteSet,
    caller: ObjectRef,
    slot: u64,
    item: QuotaItem,
) -> Result<u32, CreationError> {
    checks::checked(capabilities.check_slot(objects, buffer, caller, slot))?;
    let record = checks::record_of(objects.resolve(caller, ObjectKind::Process))?;
    plans::carried(record.check(item, 1))?;
    match objects.choose(number, AllocClass::Ordinary) {
        Ok(chosen) => Ok(chosen),
        Err(error) => Err(CreationError::Object(error)),
    }
}

/// Makes the object in the chosen slot of its pool on the copies, 4 items: its
/// slot, for the process `owner`; the counts of the pool; the process slot of the
/// owner, which is charged for the object and for a capability slot; and the
/// entry `slot` of the table of the owner, with the first capability. It gives
/// the reference of the object and the handle.
fn make(
    objects: &mut ObjectTable<'_>,
    first_pool: u64,
    capabilities: &mut capabilities::Tables,
    buffer: &mut WriteSet,
    owner: ObjectRef,
    slot: u64,
    object: Object,
    chosen: u32,
) -> Result<(ObjectRef, Handle), CreationError> {
    let key = WriteKey::Slot(Pool::Process, owner.slot);
    plans::stage(objects, buffer, WriteKey::Slot(object.pool, chosen))?;
    plans::stage(objects, buffer, WriteKey::Counts(object.pool))?;
    plans::stage(objects, buffer, key)?;
    let (number, process) = (first_pool + object.after, ObjectOwner::Process(owner));
    let reference = match objects.occupy(buffer, number, chosen, process) {
        Ok(reference) => reference,
        Err(error) => return Err(CreationError::Object(error)),
    };
    charge(buffer, key, object.item)?;
    let (kind, rights) = (object.kind, object.rights);
    match capabilities.install(objects, buffer, owner, slot, kind, reference, rights, 0) {
        Ok(handle) => Ok((reference, handle)),
        Err(error) => Err(CreationError::Capability(error)),
    }
}

/// Charges one object of the item to the quota record of the key, in the
/// ordinary class.
fn charge(buffer: &mut WriteSet, key: WriteKey, item: QuotaItem) -> Result<(), CreationError> {
    let mut record = match buffer.record(key) {
        Some(record) => record,
        None => return Err(CreationError::Object(ObjectError::InvalidState)),
    };
    plans::carried(record.charge(item, 1, AllocClass::Ordinary))?;
    plans::carried(buffer.set_record(key, record))
}
