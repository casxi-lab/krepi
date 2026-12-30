//! The commit of a child: its checks, its write sets and the first plan of its
//! lower tables.
//!
//! Feature: krepi.kernel.creation
//!
//! The first write set occupies the process and the thread of the child, with its
//! shares, the charges and the capabilities, and the second admits the thread,
//! since the ledger and the scheduler resolve it in the object table as the last
//! write-back left it. No entry runs between the two and nothing refuses: the
//! checks before the first write are those of the admission as well. Then the
//! child takes its ASID, a third write set records its address space, the page
//! pool gives its private pages, and a fourth records the frame of the first in
//! the cursor; the copy of the lower kernel set into the segment of the child is
//! the first plan. An error after the first write-back, which the checks exclude,
//! is a step of its own and no refusal.
//!
//! The first write set does not yet make the child alive, link it to the other
//! children of its creator or write the head of its region table (planned).

use super::staging::{self, Grants, Request};
use super::{
    Buffers, CreationError, PROCESS_SLOT, SPAWN_GRANTS, Segments, Step, THREAD_SLOT, checks, plans,
    root,
};
use crate::address_space::{AsidChoice, Asids, Space, TablePool};
use crate::capabilities::{self, CapabilityError, Handle, Rights, TransferMode};
use crate::ledger::{self, Admitter, Amounts, Class, Ledger, LedgerError};
use crate::loader::{self, Accepted, Plan};
use crate::objects::{
    AllocClass, FaultPoint, Limits, ObjectError, ObjectKind, ObjectOwner, ObjectRef, ObjectTable,
    Pool, QuotaItem, QuotaRecord, SplitItem, WriteKey, WriteSet,
};
use crate::scheduler::{self, RunQueues, SchedulerError};
use crate::{SlotTables, vm};

/// The rights of the capability of the creator to the child: every right to a
/// process.
const PROCESS_RIGHTS: u64 = 0b1_1111;

/// The rights of the capability of the creator to the thread of the child: every
/// right to a thread.
const THREAD_RIGHTS: u64 = 0b1111;

/// What the registers of `spawn_commit` ask for beside the creation right.
#[derive(Clone, Copy)]
pub(super) struct Arguments {
    /// The virtual address of the first instruction of the child.
    pub(super) entry: u64,
    /// The class of the thread of the child and its ceiling, 8 bits each.
    pub(super) class_and_ceiling: u64,
    /// The amounts that the thread of the child receives.
    pub(super) amounts: Amounts,
}

/// What the checks of a commit have fixed: what is staged but for the plan of the
/// image, the class, the ceiling and the amounts of the thread, the private pages,
/// the two slots, the ASID and the physical base of the segment of the process
/// slot.
pub(super) struct Checked {
    /// The request.
    request: Request,
    /// The grants.
    grants: Grants,
    /// The class of the thread.
    class: Class,
    /// The ceiling of the thread.
    ceiling: Class,
    /// The amounts of the thread.
    amounts: Amounts,
    /// The private pages of the image, with those of its stack.
    pages: u64,
    /// The process slot.
    process: u32,
    /// The thread slot.
    thread: u32,
    /// The choice of the ASID.
    asid: AsidChoice,
    /// The base of the segment.
    base: u64,
}

/// The body of [`super::spawn_commit`] on the parts of the root, for the process
/// `caller` with its thread `creator`, with the physical base `bundle` of the boot
/// bundle; its first write set has the fault-injection point `point`. The first
/// plan is made after the last write-back, when no write set is in progress, so
/// its error discards nothing.
pub(super) fn commit<'s>(
    objects: &mut ObjectTable<'_>,
    first_pool: u64,
    capabilities: &mut capabilities::Tables,
    asids: &mut Asids,
    tables: TablePool,
    limits: loader::Limits,
    pool: &mut vm::Pool<'_>,
    slots: &mut SlotTables,
    ledger: &mut Ledger,
    queues: &mut RunQueues,
    buffers: &mut Buffers,
    segments: Segments<'s>,
    bundle: u64,
    caller: ObjectRef,
    creator: ObjectRef,
    create: Handle,
    arguments: Arguments,
    now: u64,
    point: FaultPoint,
) -> Result<Step<'s>, CreationError> {
    let (free, lent) = (pool.free(), segments.segments.len());
    let checked = check(
        objects,
        first_pool,
        capabilities,
        asids,
        tables,
        limits,
        free,
        slots,
        ledger,
        queues,
        &buffers.buffer,
        lent,
        caller,
        creator,
        create,
        arguments,
        now,
    )?;
    let base = checked.base;
    let made = occupy(
        objects,
        first_pool,
        capabilities,
        buffers,
        caller,
        &checked,
        point,
    );
    let (process, thread) = match made {
        Ok(pair) => pair,
        Err(error) => {
            discard(capabilities, ledger, queues, &mut buffers.buffer);
            return Err(error);
        }
    };
    let cursor = staging::first_of_child(process, thread, arguments.entry, bundle);
    staging::set_process(slots, thread.slot, process);
    staging::set_cursor(slots, caller.slot, cursor);
    let written = write(
        objects,
        capabilities,
        asids,
        pool,
        slots,
        ledger,
        queues,
        buffers,
        caller,
        creator,
        process,
        thread,
        checked,
        now,
    );
    match written {
        Ok(()) => {}
        Err(error) => {
            discard(capabilities, ledger, queues, &mut buffers.buffer);
            return Ok(Step::Failed(error));
        }
    }
    match plans::clone_kernel(segments, process.slot, base) {
        Ok(step) => Ok(step),
        Err(error) => Ok(Step::Failed(error)),
    }
}

/// The checks of a commit, in the order of the contract, which write nothing:
/// `free` is the number of free frames of the page pool, and `lent` that of the
/// segments that the caller lends. The errors of the loading component and that of
/// the depth of the grants are known before their places and given at them. The last
/// check, that the storage has the segment of the child, fails for no call of the
/// dispatch.
pub(super) fn check(
    objects: &mut ObjectTable<'_>,
    first_pool: u64,
    capabilities: &capabilities::Tables,
    asids: &Asids,
    tables: TablePool,
    limits: loader::Limits,
    free: u64,
    slots: &SlotTables,
    ledger: &Ledger,
    queues: &RunQueues,
    buffer: &WriteSet,
    lent: usize,
    caller: ObjectRef,
    creator: ObjectRef,
    create: Handle,
    arguments: Arguments,
    now: u64,
) -> Result<Checked, CreationError> {
    let (slot, amounts) = (caller.slot, arguments.amounts);
    let loaded = loaded(staging::plan_at(slots, slot), arguments.entry, limits);
    // 1. The form of the arguments.
    let (class, ceiling) = classes(arguments.class_and_ceiling)?;
    in_ledger(ledger::check_amounts(class, amounts))?;
    aligned(loaded)?;
    // 2. The lookups of `create` and of the sources of the grants.
    let create = capabilities.lookup(objects, caller, create, ObjectKind::Process, Rights::CREATE);
    let grants = match staging::grants_at(slots, slot) {
        Some(grants) => grants,
        None => staging::NO_GRANTS,
    };
    let sources = check_sources(objects, capabilities, buffer, caller, grants);
    let (create, _) = checks::both(checks::found(create), sources.found)?;
    // 3. Object state.
    checks::own_process(caller, create)?;
    let request = match staging::request_at(slots, slot) {
        Some(request) => request,
        None => return Err(CreationError::NotStaged),
    };
    startable(loaded)?;
    let (own, other) = (request.process_slot, request.thread_slot);
    checks::checked(capabilities.check_slot(objects, buffer, caller, own))?;
    checks::checked(capabilities.check_slot(objects, buffer, caller, other))?;
    // 4. The quota of the caller.
    let record = checks::record_of(objects.resolve(caller, ObjectKind::Process))?;
    check_shares(record, request.shares)?;
    let pages = loaded?;
    if pages > request.shares.loaded_pages {
        return Err(CreationError::ImageShare);
    }
    let allowed = scheduler::check_class(queues, ledger, objects, creator, class, ceiling, now);
    in_scheduler(allowed)?;
    in_ledger(ledger::check_holdings(ledger, objects, creator, amounts))?;
    // 5. The shared capacities. The number of the thread pool follows that of the
    // process pool.
    let process = chosen(objects.choose(first_pool, AllocClass::Ordinary))?;
    let thread = chosen(objects.choose(first_pool + 1, AllocClass::Ordinary))?;
    let asid = match asids.choose() {
        Ok(asid) => asid,
        Err(error) => return Err(CreationError::AddressSpace(error)),
    };
    if free < pages {
        return Err(CreationError::Vm(vm::Error::OutOfPages));
    }
    sources.depth?;
    let base = plans::segment(tables, lent, process)?;
    Ok(Checked {
        request,
        grants,
        class,
        ceiling,
        amounts,
        pages,
        process,
        thread,
        asid,
        base,
    })
}

/// The private pages of the staged plan with the stack, or the error of the step of
/// a commit of the loading component. Its error `Entry` has two causes, whose
/// places differ, so it is one of two errors here.
fn loaded(plan: Option<Plan>, entry: u64, limits: loader::Limits) -> Result<u64, CreationError> {
    match loader::validate(plan, loader::Step::Commit(entry), limits) {
        Ok(Accepted::Commit(pages)) => Ok(pages),
        // The step of a commit gives no other value.
        Ok(_) => Err(CreationError::InvalidState),
        Err(loader::Error::Entry) => {
            if entry % 4 != 0 {
                Err(CreationError::EntryAlignment)
            } else {
                Err(CreationError::EntrySegment)
            }
        }
        Err(error) => Err(CreationError::Loader(error)),
    }
}

/// The error of [`loaded`] whose place is the form of the arguments, if it is that.
fn aligned(loaded: Result<u64, CreationError>) -> Result<(), CreationError> {
    match loaded {
        Err(CreationError::EntryAlignment) => Err(CreationError::EntryAlignment),
        _ => Ok(()),
    }
}

/// The error of [`loaded`] whose place is the object state or before it: every one
/// but that of the private pages, whose place is the quota of the caller.
fn startable(loaded: Result<u64, CreationError>) -> Result<(), CreationError> {
    match loaded {
        Ok(_) => Ok(()),
        Err(CreationError::Loader(loader::Error::PrivatePages)) => Ok(()),
        Err(error) => Err(error),
    }
}

/// The class in bits 0 to 7 of the register and the ceiling in bits 8 to 15, or
/// `InvalidClass` for a field that names no class. The ceiling is read from every
/// bit above the class, so another bit makes a number that names none.
fn classes(register: u64) -> Result<(Class, Class), CreationError> {
    let class = class_of(register & 0xff)?;
    let ceiling = class_of(register >> 8)?;
    Ok((class, ceiling))
}

/// The class of its number.
fn class_of(number: u64) -> Result<Class, CreationError> {
    match number {
        0 => Ok(Class::Background),
        1 => Ok(Class::Interactive),
        2 => Ok(Class::Control),
        _ => Err(CreationError::InvalidClass),
    }
}

/// The checks of the sources of the grants, which have two places.
#[derive(Clone, Copy)]
struct Sources {
    /// The error that decides of the lookups of the sources.
    found: Result<(), CreationError>,
    /// The first error of the depths of their copies.
    depth: Result<(), CreationError>,
}

/// The checks of the source of each grant, in the order of the grants.
fn check_sources(
    objects: &mut ObjectTable<'_>,
    capabilities: &capabilities::Tables,
    buffer: &WriteSet,
    caller: ObjectRef,
    grants: Grants,
) -> Sources {
    let mut sources = Sources {
        found: Ok(()),
        depth: Ok(()),
    };
    let mut index = 0;
    while index < SPAWN_GRANTS {
        let grant = grants.at(index);
        let (source, rights) = (grant.source, grant.rights);
        let next = check_source(objects, capabilities, buffer, caller, source, rights);
        sources = Sources {
            found: decided(checks::both(sources.found, next.found)),
            depth: plans::both(sources.depth, next.depth),
        };
        index += 1;
    }
    sources
}

/// The checks of one source, none for a place without a right, which holds no
/// grant. The depth is read only of a source that the lookup found.
fn check_source(
    objects: &mut ObjectTable<'_>,
    capabilities: &capabilities::Tables,
    buffer: &WriteSet,
    caller: ObjectRef,
    source: u64,
    rights: u64,
) -> Sources {
    if rights == 0 {
        return Sources {
            found: Ok(()),
            depth: Ok(()),
        };
    }
    let mask = Rights(rights as u8);
    match capabilities.check_source(objects, buffer, caller, Handle(source), mask) {
        Ok(entry) => Sources {
            found: Ok(()),
            depth: checks::checked(capabilities.check_depth(objects, buffer, entry)),
        },
        Err(error) => Sources {
            found: Err(CreationError::Capability(error)),
            depth: Ok(()),
        },
    }
}

/// The error that decides of two checks without a value.
fn decided(both: Result<((), ()), CreationError>) -> Result<(), CreationError> {
    match both {
        Ok(_) => Ok(()),
        Err(error) => Err(error),
    }
}

/// The shares are within what the record has left, that of child processes with
/// 1 more for the child itself, as at the begin of the creation.
fn check_shares(record: QuotaRecord, shares: Limits) -> Result<(), CreationError> {
    let children = shares.child_processes + 1;
    plans::carried(record.check(QuotaItem::ChildProcesses, children))?;
    plans::carried(record.check(QuotaItem::Endpoints, shares.endpoints))?;
    plans::carried(record.check(QuotaItem::Notifications, shares.notifications))?;
    plans::carried(record.check(QuotaItem::CommittedPages, shares.committed_pages))?;
    plans::carried(record.check(QuotaItem::LoadedPages, shares.loaded_pages))
}

/// The result of an entry of the budget ledger.
fn in_ledger(result: Result<(), LedgerError>) -> Result<(), CreationError> {
    match result {
        Ok(()) => Ok(()),
        Err(error) => Err(CreationError::Ledger(error)),
    }
}

/// The result of an entry of the scheduler.
fn in_scheduler(result: Result<(), SchedulerError>) -> Result<(), CreationError> {
    match result {
        Ok(()) => Ok(()),
        Err(error) => Err(CreationError::Scheduler(error)),
    }
}

/// The slot that a pool has for an object.
fn chosen(slot: Result<u32, ObjectError>) -> Result<u32, CreationError> {
    match slot {
        Ok(slot) => Ok(slot),
        Err(error) => Err(CreationError::Object(error)),
    }
}

/// Makes the first write set and writes it back at `point`: it gives the child and
/// its thread, or an error, whose write set the caller discards.
fn occupy(
    objects: &mut ObjectTable<'_>,
    first_pool: u64,
    capabilities: &mut capabilities::Tables,
    buffers: &mut Buffers,
    caller: ObjectRef,
    checked: &Checked,
    point: FaultPoint,
) -> Result<(ObjectRef, ObjectRef), CreationError> {
    let buffer = &mut buffers.buffer;
    let pair = create(objects, first_pool, capabilities, buffer, caller, checked)?;
    plans::write_back(objects, capabilities, buffers, point)?;
    Ok(pair)
}

/// The first write set of a commit on the copies, at most 25 items: the process
/// and its thread in the slots that the checks chose, of the process `caller`; the
/// shares and the charges; the capabilities of the caller to the two; and those of
/// the child, in its fixed slots and by the grants. It gives the process and the
/// thread. The process of the thread and the cursor belong to the items of the
/// thread slot and of the process slot of the caller, and the commit writes them
/// after the write-back.
pub(super) fn create(
    objects: &mut ObjectTable<'_>,
    first_pool: u64,
    capabilities: &mut capabilities::Tables,
    buffer: &mut WriteSet,
    caller: ObjectRef,
    checked: &Checked,
) -> Result<(ObjectRef, ObjectRef), CreationError> {
    let request = checked.request;
    let number = first_pool;
    let pool = Pool::Process;
    let process = occupied(objects, buffer, pool, number, checked.process, caller)?;
    let number = number + 1;
    let pool = Pool::Thread;
    let thread = occupied(objects, buffer, pool, number, checked.thread, caller)?;
    let creator = WriteKey::Slot(Pool::Process, caller.slot);
    let child = WriteKey::Slot(Pool::Process, process.slot);
    plans::stage(objects, buffer, creator)?;
    share(buffer, creator, child, request.shares, checked.pages)?;
    let (kind, slot) = (ObjectKind::Process, request.process_slot);
    let rights = PROCESS_RIGHTS;
    let placed = capabilities.install(objects, buffer, caller, slot, kind, process, rights, 0);
    let own = placed_at(placed)?;
    let (kind, slot) = (ObjectKind::Thread, request.thread_slot);
    let rights = THREAD_RIGHTS;
    let placed = capabilities.install(objects, buffer, caller, slot, kind, thread, rights, 0);
    let other = placed_at(placed)?;
    let (rights, slot) = (request.process_mask, PROCESS_SLOT);
    give(
        objects,
        capabilities,
        buffer,
        caller,
        own,
        rights,
        process,
        slot,
    )?;
    let (rights, slot) = (request.thread_mask, THREAD_SLOT);
    give(
        objects,
        capabilities,
        buffer,
        caller,
        other,
        rights,
        process,
        slot,
    )?;
    let grants = checked.grants;
    give_grants(objects, capabilities, buffer, caller, grants, process)?;
    Ok((process, thread))
}

/// Occupies the slot of the pool, whose number is `number`, for the process
/// `owner`, and gives the reference of the new object.
fn occupied(
    objects: &mut ObjectTable<'_>,
    buffer: &mut WriteSet,
    pool: Pool,
    number: u64,
    slot: u32,
    owner: ObjectRef,
) -> Result<ObjectRef, CreationError> {
    plans::stage(objects, buffer, WriteKey::Slot(pool, slot))?;
    plans::stage(objects, buffer, WriteKey::Counts(pool))?;
    match objects.occupy(buffer, number, slot, ObjectOwner::Process(owner)) {
        Ok(reference) => Ok(reference),
        Err(error) => Err(CreationError::Object(error)),
    }
}

/// Moves the five shares from the quota record of the creator to that of the
/// child, and charges the creator for a child process and the child for its
/// private pages. The capabilities are charged where they are placed.
fn share(
    buffer: &mut WriteSet,
    creator: WriteKey,
    child: WriteKey,
    shares: Limits,
    pages: u64,
) -> Result<(), CreationError> {
    let mut own = record_of(buffer, creator)?;
    let mut new = record_of(buffer, child)?;
    plans::carried(own.split(&mut new, SplitItem::ChildProcesses, shares.child_processes))?;
    plans::carried(own.split(&mut new, SplitItem::Endpoints, shares.endpoints))?;
    plans::carried(own.split(&mut new, SplitItem::Notifications, shares.notifications))?;
    plans::carried(own.split(&mut new, SplitItem::CommittedPages, shares.committed_pages))?;
    plans::carried(own.split(&mut new, SplitItem::LoadedPages, shares.loaded_pages))?;
    plans::carried(own.charge(QuotaItem::ChildProcesses, 1, AllocClass::Ordinary))?;
    plans::carried(new.charge(QuotaItem::LoadedPages, pages, AllocClass::Ordinary))?;
    plans::carried(buffer.set_record(creator, own))?;
    plans::carried(buffer.set_record(child, new))
}

/// The quota record in the copy of the key, or `InvalidState` of the objects
/// component for a key without one in the buffer.
fn record_of(buffer: &WriteSet, key: WriteKey) -> Result<QuotaRecord, CreationError> {
    match buffer.record(key) {
        Some(record) => Ok(record),
        None => Err(CreationError::Object(ObjectError::InvalidState)),
    }
}

/// The handle of a capability that is placed.
fn placed_at(handle: Result<Handle, CapabilityError>) -> Result<Handle, CreationError> {
    match handle {
        Ok(handle) => Ok(handle),
        Err(error) => Err(CreationError::Capability(error)),
    }
}

/// Copies the capability `source` of the process `sender` with the rights into the
/// slot of the table of `receiver`, by a reservation and its commit; nothing
/// without a right.
fn give(
    objects: &mut ObjectTable<'_>,
    capabilities: &mut capabilities::Tables,
    buffer: &mut WriteSet,
    sender: ObjectRef,
    source: Handle,
    rights: u64,
    receiver: ObjectRef,
    slot: u64,
) -> Result<(), CreationError> {
    if rights == 0 {
        return Ok(());
    }
    let mode = TransferMode::Copy;
    let reserved = capabilities.reserve(
        objects, buffer, sender, source, rights, mode, receiver, slot,
    );
    let reservation = match reserved {
        Ok(reservation) => reservation,
        Err(error) => return Err(CreationError::Capability(error)),
    };
    match capabilities.commit(objects, buffer, reservation) {
        Ok(_) => Ok(()),
        Err(error) => Err(CreationError::Capability(error)),
    }
}

/// Copies the source of each grant of the process `sender` to `receiver`, in the
/// order of the grants.
fn give_grants(
    objects: &mut ObjectTable<'_>,
    capabilities: &mut capabilities::Tables,
    buffer: &mut WriteSet,
    sender: ObjectRef,
    grants: Grants,
    receiver: ObjectRef,
) -> Result<(), CreationError> {
    let mut index = 0;
    while index < SPAWN_GRANTS {
        let grant = grants.at(index);
        let (source, rights, slot) = (Handle(grant.source), grant.rights, grant.slot);
        give(
            objects,
            capabilities,
            buffer,
            sender,
            source,
            rights,
            receiver,
            slot,
        )?;
        index += 1;
    }
    Ok(())
}

/// The writes of a commit after its first write-back, none of which the checks let
/// fail: the admission; the record of the address space, once the ASID is taken;
/// and the frame of the first private page in the cursor, once the frames are
/// taken. After an error the caller discards the write set in progress, and those
/// before it stay.
fn write(
    objects: &mut ObjectTable<'_>,
    capabilities: &mut capabilities::Tables,
    asids: &mut Asids,
    pool: &mut vm::Pool<'_>,
    slots: &mut SlotTables,
    ledger: &mut Ledger,
    queues: &mut RunQueues,
    buffers: &mut Buffers,
    caller: ObjectRef,
    creator: ObjectRef,
    process: ObjectRef,
    thread: ObjectRef,
    checked: Checked,
    now: u64,
) -> Result<(), CreationError> {
    let none = FaultPoint::NONE;
    let (class, ceiling, amounts) = (checked.class, checked.ceiling, checked.amounts);
    let buffer = &mut buffers.buffer;
    admit(
        objects, ledger, queues, buffer, creator, thread, class, ceiling, amounts, now,
    )?;
    root::write_back(objects, capabilities, ledger, queues, buffers, none)?;
    let space = Space::new(asids.take(checked.asid));
    root::stage_space(objects, &mut buffers.buffer, process.slot)?;
    plans::write_back(objects, capabilities, buffers, none)?;
    staging::set_space(slots, process.slot, space);
    if checked.pages == 0 {
        return Ok(());
    }
    let frame = take_frames(objects, pool, process, checked.pages)?;
    let cursor = WriteKey::Slot(Pool::Process, caller.slot);
    plans::stage(objects, &mut buffers.buffer, cursor)?;
    plans::write_back(objects, capabilities, buffers, none)?;
    staging::set_frame(slots, caller.slot, frame);
    Ok(())
}

/// The second write set of a commit on the copies, at most 5 items: the admission
/// of the thread by the thread `creator`, by the ledger and then by the scheduler,
/// which reads the copies of the ledger. The ledger changes the record of the
/// creator, so a dispatch that runs on that record is charged up to `now` first.
pub(super) fn admit(
    objects: &mut ObjectTable<'_>,
    ledger: &mut Ledger,
    queues: &mut RunQueues,
    buffer: &mut WriteSet,
    creator: ObjectRef,
    thread: ObjectRef,
    class: Class,
    ceiling: Class,
    amounts: Amounts,
    now: u64,
) -> Result<(), CreationError> {
    settle(objects, ledger, queues, buffer, creator, now)?;
    let admitter = Admitter::Creator(creator);
    in_ledger(ledger::admit(
        ledger, objects, buffer, admitter, thread, class, amounts, ceiling, now,
    ))?;
    in_scheduler(scheduler::admit(
        queues, ledger, objects, buffer, admitter, thread, class, ceiling, now,
    ))
}

/// Charges the current dispatch up to `now` and continues it, when the thread
/// `creator` is the owner of the context that it runs on.
fn settle(
    objects: &mut ObjectTable<'_>,
    ledger: &mut Ledger,
    queues: &mut RunQueues,
    buffer: &mut WriteSet,
    creator: ObjectRef,
    now: u64,
) -> Result<(), CreationError> {
    match dispatched_on(objects, ledger, queues, creator, now)? {
        Some(current) => in_scheduler(scheduler::requeue(
            queues, ledger, objects, buffer, current, now,
        )),
        None => Ok(()),
    }
}

/// The current thread, when the thread `creator` is the owner of the context that
/// it runs on; none for another owner and on a CPU without a dispatch.
fn dispatched_on(
    objects: &mut ObjectTable<'_>,
    ledger: &Ledger,
    queues: &RunQueues,
    creator: ObjectRef,
    now: u64,
) -> Result<Option<ObjectRef>, CreationError> {
    let current = match scheduler::running(queues) {
        Some(running) => running.thread,
        None => return Ok(None),
    };
    let owner = match ledger::available(ledger, objects, current, now) {
        Ok(available) => available.owner,
        Err(error) => return Err(CreationError::Ledger(error)),
    };
    if owner.pool == creator.pool
        && owner.slot == creator.slot
        && owner.generation == creator.generation
    {
        Ok(Some(current))
    } else {
        Ok(None)
    }
}

/// Takes `pages` frames, at least one, for the process and gives the last. Each
/// frame joins the head of the chain of the process, so the last is the frame of
/// its first private page and the chain has the order of the pages.
fn take_frames(
    objects: &mut ObjectTable<'_>,
    pool: &mut vm::Pool<'_>,
    process: ObjectRef,
    pages: u64,
) -> Result<u64, CreationError> {
    let mut frame = 0;
    let mut taken = 0;
    while taken < pages {
        frame = match pool.take(objects, process) {
            Ok(frame) => frame,
            Err(error) => return Err(CreationError::Vm(error)),
        };
        taken += 1;
    }
    Ok(frame)
}

/// Discards the write set in progress: the buffer, the changed counts and the
/// copies of the ledger and of the run queues.
fn discard(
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
