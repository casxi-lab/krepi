//! The life of a process: whether it is alive, dying or dead, what has ended it,
//! where its destruction stands, the registrations for its death notification and
//! its place among the children of its creator.
//!
//! Feature: krepi.kernel.process-lifecycle
//!
//! The rules are those of
//! `docs/domains/objects-capabilities/lifecycle/contract.md`. [`init`] makes the
//! process of a new record alive and links it last among the children of its
//! creator, [`chain_end`] gives the process slot whose link that changes, and
//! [`is_alive`] reads the state. [`exit`], [`fault`] and [`kill`] make a process dying,
//! with the end of its thread and its death notifications. Each kill of a dying process
//! then makes one step of its destruction, as [`destroy_step`] does, and after a plan
//! that the step gives, [`acknowledge`] goes on. [`reap`] frees the slots of a dead
//! process and returns its limits and holdings to its owner. [`query`] gives what others
//! learn of a process, and [`watch`] registers a death notification. The module `dispatch`
//! calls these eight but [`destroy_step`], and for a saved context that is refused at a
//! return [`refused`], which does what `fault` does. [`end_pause`] ends the pause of a
//! thread at a capability that a step of a revocation removes.
//!
//! The module is in layer 7 of the core: it refers to `objects`, `address_space` and
//! `context` of layer 1, to `page_tables` of layer 2, to the kernel root with the
//! tables that it lends, to `capabilities` and `ledger` of layer 4, to `scheduler`,
//! `vm` and `waits` of layer 5 and to `ipc` of layer 6.
//!
//! State: the [`Record`] of each process slot is shared. Its owner is the token of
//! the process slot, and a link is written under the token of the process that holds
//! it; with one CPU the executing CPU holds every token. The release of the token
//! after the write-back is the linearization point of a record and publishes it. A
//! write set holds no copy of a record: the composer of `init` stages the slots of
//! the new process, of its creator and of the former last child of the creator, and
//! calls `init` after their write-back; the other entries stage the slot of each record
//! that they change and write the record after the write-back.
//!
//! The module follows the provable Rust subset
//! (`docs/conventions/provable-subset.md`) in the code shapes of the component's
//! proof path (`docs/domains/objects-capabilities/lifecycle/proof.md`). `init`,
//! `chain_end`, `is_alive`, `refused` and `end_pause` are called below the entries that
//! take the kernel root, so they take its parts. The eight other entries take the root,
//! and do no more with it than lend its parts, once and in one call, to their bodies in
//! the submodules.

// The code shapes write a `match` where Clippy suggests `matches!` or `is_ok`, which
// would reach a library function without a model. A step holds its plan itself, since
// the core has no heap, and a function takes the parts of the root and of the CPU and
// the arguments of its rule one by one.
#![allow(
    clippy::large_enum_variant,
    clippy::match_like_matches_macro,
    clippy::redundant_pattern_matching,
    clippy::too_many_arguments
)]

mod destruction;
mod drains;
mod errors;
mod faults;
mod leaving;
mod memory;
mod observing;
mod reaping;
mod records;
#[cfg(test)]
pub(crate) mod states;
mod table;
#[cfg(test)]
mod tests;
mod transaction;

pub(crate) use faults::fault_record;

use crate::address_space::ReleasePlan;
use crate::capabilities::{Handle, Removal, Tables};
use crate::context::Bounds;
use crate::ipc::{Codes, IpcCopies};
use crate::ledger::Ledger;
use crate::objects::{
    FaultPoint, ObjectKind, ObjectOwner, ObjectRef, ObjectTable, Occupant, Pool, WriteSet,
};
use crate::page_tables::WritePlan;
use crate::scheduler::RunQueues;
use crate::vm::FramePlan;
use crate::waits::{self, Party, WaitCopies, Waits, WaitsError};
use crate::{
    AmbiguousIfClone, Buffers, CallTables, KernelRoot, PROCESSES, Segments, SlotTables, THREADS,
    thread_of,
};

/// `WATCH_SLOTS`, 4: the registrations that a process takes at most.
pub(crate) const WATCH_SLOTS: usize = 4;

/// `SCAN_BATCH`, 64: the slots of a pool that a step of a destruction examines at most.
pub(crate) const SCAN_BATCH: u64 = 64;

/// The link that names no process. Another link is the number of a process slot
/// plus 1.
const NO_PROCESS: u32 = 0;

/// The state of a process. That of a slot without one is the first, so that it is
/// 0 and never reads as alive.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum State {
    /// The destruction is over, or the slot holds no process.
    Dead,
    /// The process has left Alive, and its destruction goes on.
    Dying,
    /// The thread of the process runs, waits or is ready.
    Alive,
}

/// What has made a process leave Alive.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Reason {
    /// Nothing: the process is alive, or the slot holds none.
    None,
    /// Its exit, with the exit code of the record.
    Exited,
    /// Its kill, or the destruction of its owner.
    Killed,
    /// A user fault of its thread, with the fault record.
    Faulted,
}

/// The record of a user fault as numbers, each 0 without one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Fault {
    /// The value of the cause class, from 1 to 9.
    cause: u8,
    /// Bit 0 says that the record holds the bits of `EC`, and bit 1 that it holds
    /// an address.
    flags: u8,
    /// The bits of `EC` of `ESR_EL1`.
    ec: u8,
    /// The address of the faulting access, from `FAR_EL1`.
    address: u64,
}

/// A registration for the death notification of a process, or none, which has the
/// pool number 0.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Registration {
    /// The notification.
    notification: ObjectRef,
    /// The bits of its signal, not 0.
    bits: u64,
}

/// Where the destruction of a process stands. Its field is private, so only the
/// entries of this module give a progress.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Progress {
    /// The phase.
    phase: Phase,
}

/// The phase of a destruction with what is left of it: the next slot of a pool or of
/// the capability table, or whether the plan of the phase is in flight. The layout is
/// that of C and the phase of no destruction is first, so that every byte of it is 0.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
enum Phase {
    /// The process is not dying.
    None,
    /// The device grants.
    Devices,
    /// The endpoints that the process owns.
    Endpoints(u32),
    /// The endpoints of other processes that its thread is bound to.
    Bindings(u32),
    /// The notifications that it owns.
    Notifications(u32),
    /// Its capability table.
    Table(u64),
    /// The invalidation of its ASID.
    Asid(bool),
    /// The reset of its lower tables.
    Tables(bool),
    /// Its frames.
    Frames,
    /// The release of its ASID.
    Release,
    /// Its children.
    Children,
}

/// The record of a user fault as [`fault`] takes it: its cause, with the bits of `EC`
/// where the cause does not fix them and the address of `FAR_EL1` where it has one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum FaultRecord {
    /// A translation fault of a data access, with its address.
    DataTranslation(u64),
    /// A permission fault of a data access, with its address.
    DataPermission(u64),
    /// A translation fault of an instruction fetch, with its address.
    InstructionTranslation(u64),
    /// A permission fault of an instruction fetch, with its address.
    InstructionPermission(u64),
    /// An alignment fault of a data access, with its address.
    DataAlignment(u64),
    /// An alignment fault of the program counter, with its value.
    PcAlignment(u64),
    /// An alignment fault of the stack pointer.
    SpAlignment,
    /// An undefined instruction.
    Undefined,
    /// A trapped access, with the bits of `EC`.
    TrappedAccess(u8),
    /// `BRK`.
    Breakpoint,
    /// Any other exception, with the bits of `EC`.
    Other(u8),
    /// A saved context that `validate` refuses, for which EL0 took no exception.
    RefusedContext,
}

/// The results of [`query`], in the order of their registers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Status {
    /// Those of the selector 0.
    State {
        /// 0 Alive, 1 Dying, 2 Dead.
        state: u64,
        /// 0 none, 1 Exited, 2 Killed, 3 Faulted.
        reason: u64,
        /// The exit code, 0 unless the process exited.
        code: u64,
        /// The CPU time of the thread, in ticks of the virtual counter.
        cpu: u64,
    },
    /// Those of the selector 1, each 0 for a process that did not fault.
    Fault {
        /// The value of the cause class, 1 to 9.
        cause: u64,
        /// Bit 0: the record holds the bits of `EC`. Bit 1: it holds an address.
        flags: u64,
        /// The bits of `EC`.
        ec: u64,
        /// The address of the faulting access, or 0.
        address: u64,
    },
}

/// What an entry that ends a process gives its composer. It borrows nothing.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Step {
    /// The release plan of an ASID.
    Release(ReleasePlan),
    /// The write plan of the reset of the lower tables in the segment of the process
    /// slot.
    Reset(WritePlan, u32),
    /// The zero plan of a frame.
    Zero(FramePlan),
    /// The end of a step whose progress is stored: the call is made again.
    Again,
    /// The end of the operation, without a value.
    Done,
    /// The calling thread does not return.
    NoReturn,
    /// The halt of the system.
    Halt,
    /// An error of a transaction after the first write-back, or of any one of
    /// [`fault`], which no contract allows: what has been written back stays, the last
    /// write set is discarded, and the system halts.
    Failed(LifecycleError),
}

/// An error of an entry: the rule that the call breaks, as the error table of the
/// contract names it, in the order of that table, and last the error of a
/// fault-injection point.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum LifecycleError {
    /// An exit code above 32 bits.
    InvalidExitCode,
    /// A selector other than 0 and 1.
    InvalidSelector,
    /// Bits of 0.
    InvalidBits,
    /// A handle whose slot is beyond the table.
    InvalidHandle,
    /// A handle of a slot without a usable capability.
    NoCapability,
    /// A handle of another generation than that of its slot.
    StaleHandle,
    /// A capability to an object of another kind.
    WrongType,
    /// An object that no longer exists.
    StaleReference,
    /// A reference of another pool than the process pool.
    WrongPool,
    /// A capability without the right.
    PermissionDenied,
    /// A capability that a pending revocation withdraws.
    RevocationPending,
    /// The source of a pending move.
    TransferPending,
    /// A reap by a process that is not the owner.
    NotOwner,
    /// A state of the process that the call does not allow, or an error of a component
    /// below that the checks exclude.
    InvalidState,
    /// A registration without a free position.
    WatchCapacity,
    /// A fault-injection point of a test build.
    InjectedFault,
}

/// The record of a process slot: the state of its process, what has ended it, its
/// registrations, the progress of its destruction and its links in the two chains of
/// children, its own and that of its owner. The fields are private, so only the
/// entries of this module write a record; it is neither `Clone` nor `Copy`.
#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Record {
    /// The state.
    state: State,
    /// The exit reason.
    reason: Reason,
    /// The exit code, 0 unless the reason is `Exited`.
    code: u32,
    /// The fault record, empty unless the reason is `Faulted`.
    fault: Fault,
    /// The registrations.
    watches: [Registration; WATCH_SLOTS],
    /// The progress, that of no destruction unless the process is dying.
    progress: Progress,
    /// The link of the first of its children, in the order of their creation.
    first_child: u32,
    /// The link of the last of its children.
    last_child: u32,
    /// The link of the child of its owner before it.
    previous_sibling: u32,
    /// The link of the child of its owner after it.
    next_sibling: u32,
}

// A record is neither `Clone` nor `Copy`: a copy put back would make a process alive
// again, or take a step of its destruction twice.
const _: () = <Record as AmbiguousIfClone<_>>::CHECK;

/// No registration.
const NO_REGISTRATION: Registration = Registration {
    notification: ObjectRef {
        pool: 0,
        slot: 0,
        generation: 0,
    },
    bits: 0,
};

impl Record {
    /// The record of a slot without a process. Every byte is 0.
    pub(crate) const EMPTY: Record = Record::new(State::Dead);

    /// The record of the state without an exit reason, a registration, a progress or
    /// a link.
    const fn new(state: State) -> Record {
        Record {
            state,
            reason: Reason::None,
            code: 0,
            fault: Fault {
                cause: 0,
                flags: 0,
                ec: 0,
                address: 0,
            },
            watches: [NO_REGISTRATION; WATCH_SLOTS],
            progress: Progress { phase: Phase::None },
            first_child: NO_PROCESS,
            last_child: NO_PROCESS,
            previous_sibling: NO_PROCESS,
            next_sibling: NO_PROCESS,
        }
    }
}

/// `init(process, owner)`: writes every field of the record of a new process, which
/// is then alive, and links it last among the children of its owner, unless that is
/// the kernel domain, which keeps no chain. It checks nothing and does not fail: its
/// composer has occupied the slot of the process and written it back.
pub(crate) fn init(records: &mut [Record; PROCESSES], process: ObjectRef, owner: ObjectOwner) {
    let index = process.slot as usize;
    if index >= PROCESSES {
        return;
    }
    records[index] = Record::new(State::Alive);
    match owner {
        ObjectOwner::Process(owner) => link(records, index, owner.slot as usize),
        ObjectOwner::Kernel => {}
    }
}

/// Links the process slot `child` after the last child of the process slot `owner`.
fn link(records: &mut [Record; PROCESSES], child: usize, owner: usize) {
    if owner >= PROCESSES {
        return;
    }
    let last = records[owner].last_child;
    let own = child as u32 + 1;
    records[child].previous_sibling = last;
    records[owner].last_child = own;
    follow(records, owner, last, own);
}

/// Writes the link `own` where the chain of `owner` comes to it from: in the child before
/// it, of the link `last`, or in the owner without one.
fn follow(records: &mut [Record; PROCESSES], owner: usize, last: u32, own: u32) {
    if last == NO_PROCESS {
        records[owner].first_child = own;
    } else {
        let index = (last - 1) as usize;
        if index < PROCESSES {
            records[index].next_sibling = own;
        }
    }
}

/// `chain_end(process)`: the process slot of the last child of the process slot, or
/// `process` itself for one without a child. It is the slot, beside those of the two
/// processes, whose link a new child changes. It writes nothing.
pub(crate) fn chain_end(records: &[Record; PROCESSES], process: u32) -> u32 {
    let index = process as usize;
    if index >= PROCESSES {
        return process;
    }
    let last = records[index].last_child;
    if last == NO_PROCESS {
        process
    } else {
        last - 1
    }
}

/// `end_pause(place)`, on the copies: the end of the pause at the capability that a step of
/// a revocation removes at the place, if the thread of the process whose table held it is
/// paused there. It gives that thread, which the caller makes ready in the same write set,
/// and otherwise none. `pool` is the number of the process pool.
pub(crate) fn end_pause(
    objects: &mut ObjectTable<'_>,
    processes: &[Option<ObjectRef>; THREADS],
    waits: &Waits,
    copies: &mut WaitCopies,
    buffer: &mut WriteSet,
    pool: u64,
    place: Option<Removal>,
) -> Result<Option<ObjectRef>, WaitsError> {
    match place {
        Some(Removal { entry, .. }) => {
            let process = ObjectRef {
                pool,
                slot: entry.process,
                generation: entry.epoch,
            };
            // For a process without a thread the slot is beyond the pool.
            match objects.occupant(Pool::Thread, thread_of(processes, process) as u32) {
                Some(Occupant { reference, .. }) => {
                    waits::unpause(waits, copies, objects, buffer, reference, entry)
                }
                None => Ok(None),
            }
        }
        None => Ok(None),
    }
}

/// `is_alive(process)`: whether `process` is the reference of a live process whose
/// state is Alive, and false for every other reference. It writes nothing and does
/// not fail.
pub(crate) fn is_alive(
    objects: &mut ObjectTable<'_>,
    records: &[Record; PROCESSES],
    process: ObjectRef,
) -> bool {
    match objects.resolve(process, ObjectKind::Process) {
        Ok(_) => says_alive(records, process.slot),
        Err(_) => false,
    }
}

/// Whether the record of the process slot has the state Alive.
fn says_alive(records: &[Record; PROCESSES], slot: u32) -> bool {
    let index = slot as usize;
    if index >= PROCESSES {
        return false;
    }
    let state = records[index].state;
    match state {
        State::Alive => true,
        _ => false,
    }
}

/// `exit(caller, code, now)`: ends the process of the caller with the reason Exited and
/// the exit code. It checks the code (`InvalidExitCode`). For the root it then gives the
/// halt and writes nothing. Otherwise it makes phase 0 of the destruction and then the
/// death notifications, and the thread does not return. For a process that is not alive,
/// or a reference that is not live, it changes nothing and gives the same. An error of
/// phase 0 leaves every state as it was.
pub(crate) fn exit(
    root: &mut KernelRoot<'_>,
    ledger: &mut Ledger,
    queues: &mut RunQueues,
    buffers: &mut Buffers,
    copies: &mut IpcCopies,
    w_copies: &mut WaitCopies,
    bounds: &Bounds,
    codes: &Codes,
    caller: Party,
    code: u64,
    now: u64,
) -> Result<Step, LifecycleError> {
    leaving::exit(
        &mut root.objects,
        &mut root.capabilities,
        root.slots,
        root.calls,
        ledger,
        queues,
        buffers,
        copies,
        w_copies,
        bounds,
        codes,
        caller.process,
        code,
        now,
        FaultPoint::NONE,
    )
}

/// `fault(process, record, now)`: ends the process of the current thread with the reason
/// Faulted and the fault record, which [`fault_record`] makes of an exception. It makes
/// no check but those of the state, and does what [`exit`] does after that of its code.
/// It has no error: one of phase 0 gives [`Step::Failed`] too.
pub(crate) fn fault(
    root: &mut KernelRoot<'_>,
    ledger: &mut Ledger,
    queues: &mut RunQueues,
    buffers: &mut Buffers,
    copies: &mut IpcCopies,
    w_copies: &mut WaitCopies,
    bounds: &Bounds,
    codes: &Codes,
    process: ObjectRef,
    record: FaultRecord,
    now: u64,
) -> Step {
    leaving::fault(
        &mut root.objects,
        &mut root.capabilities,
        root.slots,
        root.calls,
        ledger,
        queues,
        buffers,
        copies,
        w_copies,
        bounds,
        codes,
        process,
        record,
        now,
        FaultPoint::NONE,
    )
}

/// `refused(process, now)`: what [`fault`] does, for the process of the current thread
/// whose saved context `validate` refuses at a return to EL0, with the record of a refused
/// context. The choice of the thread that returns calls it in a loop, below the entry that
/// has lent the parts of the root, so it takes the parts.
pub(crate) fn refused(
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
    process: ObjectRef,
    now: u64,
) -> Step {
    leaving::fault(
        objects,
        tables,
        slots,
        calls,
        ledger,
        queues,
        buffers,
        copies,
        w_copies,
        bounds,
        codes,
        process,
        FaultRecord::RefusedContext,
        now,
        FaultPoint::NONE,
    )
}

/// `kill(caller, process, now)`: one execution of the kill of the process of the handle,
/// which it looks up with CONTROL: the halt for the root; the end with the reason Killed of
/// an alive process, and then [`Step::Again`], or no return for that of the current thread;
/// one step of the destruction of a dying one, as [`destroy_step`] makes it; and for a dead
/// one [`Step::Done`] without a write. An error leaves every state as it was.
pub(crate) fn kill(
    root: &mut KernelRoot<'_>,
    ledger: &mut Ledger,
    queues: &mut RunQueues,
    buffers: &mut Buffers,
    copies: &mut IpcCopies,
    w_copies: &mut WaitCopies,
    bounds: &Bounds,
    codes: &Codes,
    segments: Segments<'_>,
    caller: Party,
    process: Handle,
    now: u64,
) -> Result<Step, LifecycleError> {
    leaving::kill(
        &mut root.objects,
        &mut root.capabilities,
        root.slots,
        root.calls,
        ledger,
        queues,
        buffers,
        copies,
        w_copies,
        bounds,
        codes,
        &mut root.asids,
        &mut root.pool,
        segments,
        caller.process,
        process,
        now,
        FaultPoint::NONE,
    )
}

/// `destroy_step(target, now)`: one step of the destruction of the process, on the working
/// process: `target` or, while that destroys its children, one of its descendants. It gives
/// a plan, [`Step::Again`], the end once `target` is dead, or no return when it has ended
/// the process of the current thread. It checks the reference, that the process is dying
/// and that no plan is in flight (`InvalidState`). An error leaves every state as it was.
// Only the host tests and the proof target `lifecycle` call it: `kill` makes the same step
// through the function that the two share, which takes the parts of the root.
#[allow(dead_code)]
pub(crate) fn destroy_step(
    root: &mut KernelRoot<'_>,
    ledger: &mut Ledger,
    queues: &mut RunQueues,
    buffers: &mut Buffers,
    copies: &mut IpcCopies,
    w_copies: &mut WaitCopies,
    bounds: &Bounds,
    codes: &Codes,
    segments: Segments<'_>,
    target: ObjectRef,
    now: u64,
) -> Result<Step, LifecycleError> {
    destruction::destroy_step(
        &mut root.objects,
        &mut root.capabilities,
        root.slots,
        root.calls,
        ledger,
        queues,
        buffers,
        copies,
        w_copies,
        bounds,
        codes,
        &mut root.asids,
        &mut root.pool,
        segments,
        target,
        now,
        FaultPoint::NONE,
    )
}

/// `acknowledge(target)`: takes the plan in flight of the working process below `target` as
/// executed and gives what follows it: the next zero plan, or [`Step::Again`]. It checks the
/// reference, that the process is dying and that a plan is in flight (`InvalidState`).
pub(crate) fn acknowledge(
    root: &mut KernelRoot<'_>,
    buffers: &mut Buffers,
    segments: Segments<'_>,
    target: ObjectRef,
) -> Result<Step, LifecycleError> {
    destruction::acknowledge(
        &mut root.objects,
        root.slots,
        buffers,
        &mut root.pool,
        root.rows,
        root.vm_regions,
        root.tables,
        segments,
        target,
    )
}

/// `reap(caller, process, now)`: frees the slots of the dead process of the handle and of
/// its thread, and returns its limits and the holdings of its thread to its owner. It looks
/// the process up with CONTROL and then checks that the caller's process is the owner
/// (`NotOwner`) and that it is dead (`InvalidState`). An error leaves every state as it was.
pub(crate) fn reap(
    root: &mut KernelRoot<'_>,
    ledger: &mut Ledger,
    queues: &mut RunQueues,
    buffers: &mut Buffers,
    copies: &mut IpcCopies,
    w_copies: &mut WaitCopies,
    bounds: &Bounds,
    codes: &Codes,
    caller: Party,
    process: Handle,
    now: u64,
) -> Result<(), LifecycleError> {
    reaping::reap(
        &mut root.objects,
        &mut root.capabilities,
        root.slots,
        root.calls,
        ledger,
        queues,
        buffers,
        copies,
        w_copies,
        bounds,
        codes,
        caller.process,
        process,
        now,
        FaultPoint::NONE,
    )
}

/// `query(caller, process, selector)`: what the process of the handle is, by the
/// selector: 0 gives its state, its exit reason and code and the CPU time of its thread,
/// and 1 its fault record. It checks the selector (`InvalidSelector`) and then looks the
/// process up with OBSERVE. It writes nothing.
pub(crate) fn query(
    root: &mut KernelRoot<'_>,
    ledger: &Ledger,
    caller: Party,
    process: Handle,
    selector: u64,
) -> Result<Status, LifecycleError> {
    observing::query(
        &mut root.objects,
        &root.capabilities,
        root.slots,
        ledger,
        caller.process,
        process,
        selector,
    )
}

/// `watch(caller, process, notification, bits, now)`: registers the bits of the
/// notification for the death notification of the process, or signals them at once when
/// the process has left Alive. It checks the bits (`InvalidBits`), then looks the process
/// up with OBSERVE and the notification with SIGNAL, where of two errors that of the
/// earlier place decides, and for an alive process that a position is free or holds the
/// notification (`WatchCapacity`). Position 0 is for the owner of the process alone.
pub(crate) fn watch(
    root: &mut KernelRoot<'_>,
    ledger: &mut Ledger,
    queues: &mut RunQueues,
    buffers: &mut Buffers,
    copies: &mut IpcCopies,
    w_copies: &mut WaitCopies,
    bounds: &Bounds,
    codes: &Codes,
    caller: Party,
    process: Handle,
    notification: Handle,
    bits: u64,
    now: u64,
) -> Result<(), LifecycleError> {
    observing::watch(
        &mut root.objects,
        &mut root.capabilities,
        root.slots,
        root.calls,
        ledger,
        queues,
        buffers,
        copies,
        w_copies,
        bounds,
        codes,
        caller.process,
        process,
        notification,
        bits,
        now,
        FaultPoint::NONE,
    )
}
