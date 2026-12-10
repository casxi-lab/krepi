//! The composed entries of the tests: the boot of the root, the creation of
//! a process with its thread and of an endpoint or a notification, their
//! release and reap, and a charge or credit of a counted item, each built
//! from the entries of the module in one write set, as the composing
//! contracts write them and as the composed layer of the specification
//! states them. Each prepares its write set: it makes its checks, stages
//! its keys and changes the copies, and leaves the commit to [`finish`], so
//! that a test can read the keys of the buffer before the write-back.
//!
//! Feature: krepi.kernel.object-table

use super::*;

/// An endpoint or a notification, the objects that the creation component
/// creates alone.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(super) enum Simple {
    /// An endpoint.
    Endpoint,
    /// A notification.
    Notification,
}

impl Simple {
    /// The pool of the objects.
    pub(super) fn pool(self) -> Pool {
        match self {
            Simple::Endpoint => Pool::Endpoint,
            Simple::Notification => Pool::Notification,
        }
    }

    /// The kind of the objects.
    pub(super) fn kind(self) -> ObjectKind {
        match self {
            Simple::Endpoint => ObjectKind::Endpoint,
            Simple::Notification => ObjectKind::Notification,
        }
    }

    /// The quota item that counts the objects.
    pub(super) fn item(self) -> QuotaItem {
        match self {
            Simple::Endpoint => QuotaItem::Endpoints,
            Simple::Notification => QuotaItem::Notifications,
        }
    }
}

/// The number of the pool in the table.
pub(super) fn number(table: &ObjectTable<'_>, pool: Pool) -> u64 {
    table.first + pool_index(pool) as u64
}

/// Stages the keys in their order.
fn stage_all(
    table: &mut ObjectTable<'_>,
    set: &mut WriteSet,
    keys: &[WriteKey],
) -> Result<(), ObjectError> {
    for key in keys {
        set.stage(table, *key)?;
    }
    Ok(())
}

/// Changes the copy of the record of `key` in the buffer with `change`: the
/// record of a copy of a process slot or the copy of the record of the
/// kernel domain; `InvalidState` when the buffer holds no such copy.
pub(super) fn with_record(
    set: &mut WriteSet,
    key: WriteKey,
    change: impl FnOnce(&mut QuotaRecord) -> Result<(), ObjectError>,
) -> Result<(), ObjectError> {
    let at = set.position(key).ok_or(ObjectError::InvalidState)?;
    match &mut set.copies[at] {
        WriteCopy::Slot(slot) => change(&mut slot.record),
        WriteCopy::Record(record) => change(record),
        _ => Err(ObjectError::InvalidState),
    }
}

/// Changes the copies of the records of `parent` and `child` with `change`.
fn with_records(
    set: &mut WriteSet,
    parent: WriteKey,
    child: WriteKey,
    change: impl FnOnce(&mut QuotaRecord, &mut QuotaRecord) -> Result<(), ObjectError>,
) -> Result<(), ObjectError> {
    let mut first = NO_USAGE;
    let mut second = NO_USAGE;
    with_record(set, parent, |record| {
        first = *record;
        Ok(())
    })?;
    with_record(set, child, |record| {
        second = *record;
        Ok(())
    })?;
    change(&mut first, &mut second)?;
    with_record(set, parent, |record| {
        *record = first;
        Ok(())
    })?;
    with_record(set, child, |record| {
        *record = second;
        Ok(())
    })
}

/// The key of the record of an owner: the record of the kernel domain, or
/// the process slot of a live process.
fn record_key(table: &mut ObjectTable<'_>, owner: ObjectOwner) -> Result<WriteKey, ObjectError> {
    match owner {
        ObjectOwner::Kernel => Ok(WriteKey::Kernel),
        ObjectOwner::Process(process) => {
            table.resolve(process, ObjectKind::Process)?;
            Ok(WriteKey::Slot(Pool::Process, process.slot))
        }
    }
}

/// The owner of an allocated slot; `StaleReference` for another slot.
fn owner_of(slot: Slot) -> Result<ObjectOwner, ObjectError> {
    match slot.state {
        SlotState::Allocated(owner) => Ok(owner),
        _ => Err(ObjectError::StaleReference),
    }
}

/// Commits the prepared buffer at the point, or discards it when the
/// preparation failed; the result of the preparation or of the commit.
pub(super) fn finish<T>(
    table: &mut ObjectTable<'_>,
    set: &mut WriteSet,
    audit: &mut Audit,
    prepared: Result<T, ObjectError>,
    point: FaultPoint,
) -> Result<T, ObjectError> {
    match prepared {
        Ok(value) => set.commit(table, audit, point).map(|()| value),
        Err(error) => {
            set.discard();
            Err(error)
        }
    }
}

/// The root's process and thread.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(super) struct Pair {
    /// The process.
    pub(super) process: ObjectRef,
    /// The thread.
    pub(super) thread: ObjectRef,
}

/// The boot of the root, prepared: the root's process and thread slots
/// occupied in the control class for the kernel domain, the pair charged to
/// the control usage of the kernel domain's child processes, the root's
/// starting limits written with `start_root`, and the private pages and the
/// capability slots of the initial capabilities charged to the root.
pub(super) fn boot_root(
    table: &mut ObjectTable<'_>,
    set: &mut WriteSet,
    vm: (u64, u64),
    pages: u64,
    capabilities: u64,
) -> Result<Pair, ObjectError> {
    let process = table.choose(number(table, Pool::Process), AllocClass::Control)?;
    let thread = table.choose(number(table, Pool::Thread), AllocClass::Control)?;
    let limits = table.capacities.root_limits(vm.0, vm.1);
    let root = WriteKey::Slot(Pool::Process, process);
    stage_all(
        table,
        set,
        &[
            root,
            WriteKey::Counts(Pool::Process),
            WriteKey::Slot(Pool::Thread, thread),
            WriteKey::Counts(Pool::Thread),
            WriteKey::Kernel,
        ],
    )?;
    let process = table.occupy(
        set,
        number(table, Pool::Process),
        process,
        ObjectOwner::Kernel,
    )?;
    let thread = table.occupy(
        set,
        number(table, Pool::Thread),
        thread,
        ObjectOwner::Kernel,
    )?;
    with_record(set, WriteKey::Kernel, |record| {
        record.charge(QuotaItem::ChildProcesses, 1, AllocClass::Control)
    })?;
    with_record(set, root, |record| record.start_root(limits))?;
    with_record(set, root, |record| {
        record.charge(QuotaItem::LoadedPages, pages, AllocClass::Ordinary)
    })?;
    with_record(set, root, |record| {
        record.charge(
            QuotaItem::CapabilitySlots,
            capabilities,
            AllocClass::Ordinary,
        )
    })?;
    Ok(Pair { process, thread })
}

/// The share of a split item in the limits.
pub(super) fn share(limits: &Limits, item: SplitItem) -> u64 {
    match item {
        SplitItem::ChildProcesses => limits.child_processes,
        SplitItem::Endpoints => limits.endpoints,
        SplitItem::Notifications => limits.notifications,
        SplitItem::CommittedPages => limits.committed_pages,
        SplitItem::LoadedPages => limits.loaded_pages,
    }
}

/// The five split items in the order of their indices.
pub(super) const SPLIT: [SplitItem; 5] = [
    SplitItem::ChildProcesses,
    SplitItem::Endpoints,
    SplitItem::Notifications,
    SplitItem::CommittedPages,
    SplitItem::LoadedPages,
];

/// The quota item of a split item.
pub(super) fn split_item(item: SplitItem) -> QuotaItem {
    match item {
        SplitItem::ChildProcesses => QuotaItem::ChildProcesses,
        SplitItem::Endpoints => QuotaItem::Endpoints,
        SplitItem::Notifications => QuotaItem::Notifications,
        SplitItem::CommittedPages => QuotaItem::CommittedPages,
        SplitItem::LoadedPages => QuotaItem::LoadedPages,
    }
}

/// The creation of a process and its thread by the process `creator`,
/// prepared: the creator live; `check` of the five shares, that of child
/// processes with one more, and of two capability slots; `choose` of an
/// ordinary process and thread slot; then, in one write set, `occupy` of
/// both for the creator, the charges of one child process and two
/// capability slots to the creator, the `split` of the five shares, and the
/// charges of the child's private pages and initial capabilities.
pub(super) fn spawn(
    table: &mut ObjectTable<'_>,
    set: &mut WriteSet,
    creator: ObjectRef,
    shares: Limits,
    pages: u64,
    capabilities: u64,
) -> Result<Pair, ObjectError> {
    let own = table.resolve(creator, ObjectKind::Process)?.record;
    for item in SPLIT {
        let more = if item == SplitItem::ChildProcesses {
            1
        } else {
            0
        };
        let n = share(&shares, item)
            .checked_add(more)
            .ok_or(ObjectError::QuotaExceeded)?;
        own.check(split_item(item), n)?;
    }
    own.check(QuotaItem::CapabilitySlots, 2)?;
    let process = table.choose(number(table, Pool::Process), AllocClass::Ordinary)?;
    let thread = table.choose(number(table, Pool::Thread), AllocClass::Ordinary)?;
    let parent = WriteKey::Slot(Pool::Process, creator.slot);
    let child = WriteKey::Slot(Pool::Process, process);
    stage_all(
        table,
        set,
        &[
            parent,
            child,
            WriteKey::Counts(Pool::Process),
            WriteKey::Slot(Pool::Thread, thread),
            WriteKey::Counts(Pool::Thread),
        ],
    )?;
    let owner = ObjectOwner::Process(creator);
    let process = table.occupy(set, number(table, Pool::Process), process, owner)?;
    let thread = table.occupy(set, number(table, Pool::Thread), thread, owner)?;
    with_record(set, parent, |record| {
        record.charge(QuotaItem::ChildProcesses, 1, AllocClass::Ordinary)
    })?;
    with_record(set, parent, |record| {
        record.charge(QuotaItem::CapabilitySlots, 2, AllocClass::Ordinary)
    })?;
    for item in SPLIT {
        with_records(set, parent, child, |p, c| {
            p.split(c, item, share(&shares, item))
        })?;
    }
    with_record(set, child, |record| {
        record.charge(QuotaItem::LoadedPages, pages, AllocClass::Ordinary)
    })?;
    with_record(set, child, |record| {
        record.charge(
            QuotaItem::CapabilitySlots,
            capabilities,
            AllocClass::Ordinary,
        )
    })?;
    Ok(Pair { process, thread })
}

/// The creation of an endpoint or a notification by the process `caller`
/// in the class, prepared: the caller live; for the ordinary class, `check`
/// of one object of the item; `check` of one capability slot; `choose`;
/// then, in one write set, `occupy` of the slot for the caller and the
/// charges of the object in the class and of its capability, ordinary.
pub(super) fn create(
    table: &mut ObjectTable<'_>,
    set: &mut WriteSet,
    caller: ObjectRef,
    kind: Simple,
    class: AllocClass,
) -> Result<ObjectRef, ObjectError> {
    let own = table.resolve(caller, ObjectKind::Process)?.record;
    if class == AllocClass::Ordinary {
        own.check(kind.item(), 1)?;
    }
    own.check(QuotaItem::CapabilitySlots, 1)?;
    let slot = table.choose(number(table, kind.pool()), class)?;
    let key = WriteKey::Slot(Pool::Process, caller.slot);
    stage_all(
        table,
        set,
        &[
            key,
            WriteKey::Slot(kind.pool(), slot),
            WriteKey::Counts(kind.pool()),
        ],
    )?;
    let object = table.occupy(
        set,
        number(table, kind.pool()),
        slot,
        ObjectOwner::Process(caller),
    )?;
    with_record(set, key, |record| record.charge(kind.item(), 1, class))?;
    with_record(set, key, |record| {
        record.charge(QuotaItem::CapabilitySlots, 1, AllocClass::Ordinary)
    })?;
    Ok(object)
}

/// The release of the endpoint or notification `object` with the credit of
/// its owner in the class and, at its last capability, the credit of one
/// capability slot to the process `holder` of the table, prepared: the
/// reference, its owner and the holder live; then, in one write set,
/// `release` of the slot and the two credits.
pub(super) fn release_object(
    table: &mut ObjectTable<'_>,
    set: &mut WriteSet,
    object: ObjectRef,
    kind: Simple,
    class: AllocClass,
    holder: Option<ObjectRef>,
) -> Result<(), ObjectError> {
    let slot = table.resolve(object, kind.kind())?;
    let owner = record_key(table, owner_of(slot)?)?;
    let holder = match holder {
        Some(process) => {
            table.resolve(process, ObjectKind::Process)?;
            Some(WriteKey::Slot(Pool::Process, process.slot))
        }
        None => None,
    };
    let mut staged = std::vec![
        WriteKey::Slot(kind.pool(), object.slot),
        WriteKey::Counts(kind.pool()),
        owner,
    ];
    staged.extend(holder);
    stage_all(table, set, &staged)?;
    table.release(set, object, kind.kind())?;
    with_record(set, owner, |record| record.credit(kind.item(), 1, class))?;
    match holder {
        Some(key) => with_record(set, key, |record| {
            record.credit(QuotaItem::CapabilitySlots, 1, AllocClass::Ordinary)
        }),
        None => Ok(()),
    }
}

/// The reap of the process `target` with its thread, crediting its owner in
/// the class, prepared: both live, the thread owned by the owner of the
/// process (`InvalidState` otherwise), the owner live; then, in one write
/// set, the `merge` of the target's limits into its owner's record before
/// `release` clears it, the release of both slots and the credit of one
/// child process.
pub(super) fn reap(
    table: &mut ObjectTable<'_>,
    set: &mut WriteSet,
    pair: Pair,
    class: AllocClass,
) -> Result<(), ObjectError> {
    let process = table.resolve(pair.process, ObjectKind::Process)?;
    let thread = table.resolve(pair.thread, ObjectKind::Thread)?;
    let owner = owner_of(process)?;
    if thread.state != SlotState::Allocated(owner) {
        return Err(ObjectError::InvalidState);
    }
    let owner = record_key(table, owner)?;
    let target = WriteKey::Slot(Pool::Process, pair.process.slot);
    stage_all(
        table,
        set,
        &[
            target,
            WriteKey::Counts(Pool::Process),
            WriteKey::Slot(Pool::Thread, pair.thread.slot),
            WriteKey::Counts(Pool::Thread),
            owner,
        ],
    )?;
    with_records(set, owner, target, |parent, child| parent.merge(child))?;
    table.release(set, pair.process, ObjectKind::Process)?;
    table.release(set, pair.thread, ObjectKind::Thread)?;
    with_record(set, owner, |record| {
        record.credit(QuotaItem::ChildProcesses, 1, class)
    })
}

/// A charge or a credit of `n` of a counted item of the live process, the
/// capability slots or the pages, ordinary, prepared in one write set of its
/// record.
pub(super) fn count(
    table: &mut ObjectTable<'_>,
    set: &mut WriteSet,
    process: ObjectRef,
    item: QuotaItem,
    n: u64,
    charge: bool,
) -> Result<(), ObjectError> {
    table.resolve(process, ObjectKind::Process)?;
    let key = WriteKey::Slot(Pool::Process, process.slot);
    stage_all(table, set, &[key])?;
    with_record(set, key, |record| {
        if charge {
            record.charge(item, n, AllocClass::Ordinary)
        } else {
            record.credit(item, n, AllocClass::Ordinary)
        }
    })
}

/// The record of a process slot or of the kernel domain in the table.
pub(super) fn record_of(table: &ObjectTable<'_>, owner: ObjectOwner) -> QuotaRecord {
    match owner {
        ObjectOwner::Kernel => table.kernel,
        ObjectOwner::Process(process) => table.processes[process.slot as usize].record,
    }
}
