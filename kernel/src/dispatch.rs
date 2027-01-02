//! The dispatch of system calls: the decoding of a call from EL0 into the
//! operation that it names with the values of its arguments, or its refusal
//! with a status; the status of each error of an operation; and the
//! composition of a transition, from an exception taken from EL0, a pending
//! interrupt or a wake to the return to EL0, the wait of the CPU or the halt.
//!
//! Feature: krepi.kernel.dispatch
//!
//! The rules are those of the dispatch component's contract,
//! `docs/domains/runtime-sdk/dispatch/contract.md`, in its sections Operation
//! numbers and versions, Rejection, Errors, Results and Composition of a
//! transition. The module is in layer 9 of the module order of the core and
//! keeps no state. [`syscall`] writes nothing, so a call that it refuses changes
//! only the registers of its result.
//!
//! The dispatch table is the `match` of [`syscall`], written from the inventory
//! of the operations, `kernel/abi/inventory.toml`, with an arm for each row. An
//! arm takes the values of the argument registers of its row, the first ones
//! from `x0`, and ends with a call of `accept`, which makes the checks that
//! follow the table. The table has no diagnostic number, in no image.
//!
//! [`entry()`] makes a transition. It settles the waits whose deadline has
//! passed, then handles its event, for a system call with the operation and its
//! result, for the call that begins a revocation with the settlement of the waits
//! that it ends, and for a user fault with the end of the process of its thread, and
//! ends with [`compose_return`], which gives the thread that runs.
//! [`start`] gives the root its first dispatch before any transition. The core
//! gives its result as a value, a [`Transition`], and the board executes it. For a
//! commit of a child, for a `commit`, a `decommit`, an `mprotect` and a `release` of
//! private memory, and for a step of a `kill`, that is one plan after another: the
//! board executes each and calls [`resume`] with its [`Pending`] value, and the last
//! call ends the transition.
//! Between two transitions a test image reads the current thread with
//! [`running`], and the use of the pools, of the pages, of the capability tables and
//! of the ASIDs with [`counts`].
//!
//! Each settlement, the operation, the stop of a dispatch and the choice of the
//! next is a transaction of its own. Every one that this module composes ends
//! exactly once, with `finish`, which writes the buffer and the copies back or
//! discards them all, on each path, also after the first entry that fails; so
//! each begins with an empty buffer and empty copies. The entries of `creation`
//! that write a staging record, those of a commit among them, and those of `vm`
//! and of `lifecycle` end their own, and `ipc::receive` that of each call whose
//! delivery it refuses.
//!
//! State: [`Working`], the copies of the modules `ipc` and `waits`, is per-CPU,
//! as `creation::Buffers` is: only the CPU that it belongs to uses it, and it is
//! empty between two transactions.
//!
//! The module follows the provable Rust subset
//! (`docs/conventions/provable-subset.md`) in the code shapes of the
//! component's proof path (`docs/domains/runtime-sdk/dispatch/proof.md`). No
//! arm of the table returns early and no statement follows the `match`, since
//! the pinned tools translate what follows a `match` that has a `return` in an
//! arm once for each arm. The kernel root goes whole only to the entries that
//! compose several components, [`entry()`] and [`resume`] with their bodies,
//! [`compose_return`], [`start`], those of `creation` and those of `lifecycle`; every
//! other function takes the parts that it uses.

// The code shapes of the proof path write a `match` where Clippy suggests a
// combinator. The functions take the parts of the root and the arguments of
// their rules one by one. A result holds its plan itself, since the core has no
// heap for it.
#![allow(
    clippy::large_enum_variant,
    clippy::manual_filter,
    clippy::manual_map,
    clippy::match_like_matches_macro,
    clippy::question_mark,
    clippy::redundant_pattern_matching,
    clippy::single_match,
    clippy::too_many_arguments
)]

mod call;
mod entry;
mod messages;
mod operations;
mod returns;
mod revocation;
mod status;

#[cfg(test)]
mod tests;

pub(crate) use call::Call;
pub(crate) use status::Status;

use returns::Chosen;
use status::of_outcome;

use crate::address_space::{EL0_END, EL0_START, ReleasePlan, Space};
use crate::capabilities::{EntryRef, Tables};
use crate::context::{Bounds, Context, ContextError};
use crate::creation::{Buffers, Images, Process, Segments};
use crate::ipc::{Codes, IpcCopies, IpcError};
use crate::ledger::Ledger;
use crate::objects::{FaultPoint, ObjectRef, ObjectTable, Pool};
use crate::page_tables::{ClonePlan, KERNEL_TABLES, WritePlan};
use crate::scheduler::{self, RunQueues, SchedulerError};
use crate::vm::FramePlan;
use crate::waits::{DeliveryError, NO_POSITION, Outcome, VALUES, WaitCopies};
use crate::{AmbiguousIfClone, CallTables, KernelRoot, PROCESSES, THREADS};

/// The major version of the ABI that the kernel serves.
pub(crate) const VERSION: u64 = 1;

/// The number of the argument registers, `x0` to `x5`.
const ARGUMENTS: usize = 6;

/// The codes of the outcomes of a wait, which its completion writes in `x0`, and
/// the dispatch for a call that ends at once: those of the inventory, the statuses
/// of the same names, and for a refused delivery those of the errors of the module
/// `ipc`.
const CODES: Codes = Codes {
    success: of_outcome(Outcome::Success([0; VALUES])).code(),
    timeout: of_outcome(Outcome::Timeout).code(),
    peer_closed: of_outcome(Outcome::PeerClosed).code(),
    revoked: of_outcome(Outcome::Revoked(EntryRef::NONE, NO_POSITION)).code(),
    stale_reference: of_outcome(Outcome::Refused(DeliveryError::StaleReference)).code(),
    loan_depth: of_outcome(Outcome::Refused(DeliveryError::LoanDepth)).code(),
};

/// The copies of the modules `ipc` and `waits` for the write set in progress of
/// one CPU. Its fields are private.
pub struct Working {
    /// The copies of the module `ipc`.
    ipc: IpcCopies,
    /// The copies of the module `waits`.
    waits: WaitCopies,
}

impl Working {
    /// `Working::empty()`: copies that hold nothing. They are not all zero,
    /// since the reply record of a new thread has the generation 1, so zeroed
    /// storage does not hold them. An image initializes a static with the value,
    /// whose 61,072 bytes are most of a boot stack.
    pub const fn empty() -> Working {
        Working {
            ipc: IpcCopies::new(),
            waits: WaitCopies::new(),
        }
    }
}

/// The state of the executing CPU, which the board lends for one entry, with
/// interrupts masked.
pub struct Cpu<'a> {
    /// The logical number of the CPU.
    pub number: u32,
    /// Its budget ledger.
    pub ledger: &'a mut Ledger,
    /// Its scheduler record.
    pub queues: &'a mut RunQueues,
    /// Its write-set buffer and its audit counters.
    pub buffers: &'a mut Buffers,
    /// Its copies of the modules `ipc` and `waits`.
    pub working: &'a mut Working,
}

/// What the board lends for one entry beside the state of the CPU: what neither
/// the kernel root nor the CPU holds.
pub struct Lent<'s> {
    /// The storage of the lower tables, for the plans of a child, those of private
    /// memory and those of a process that ends.
    pub segments: Segments<'s>,
    /// The boot bundle, for the image of a child.
    pub images: Images<'s>,
}

/// What starts a transition. An interrupt is the number that the board has
/// acknowledged, or none for a special one, which is not acknowledged; no rule
/// of the core reads it yet.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Event {
    /// An exception taken from EL0.
    Exception {
        /// The number of the vector.
        vector: u64,
        /// `ESR_EL1`.
        esr: u64,
        /// `FAR_EL1`, for the record of a user fault.
        far: u64,
        /// For an IRQ, the interrupt.
        interrupt: Option<u32>,
    },
    /// An interrupt that the board found pending before a return, for the thread
    /// of that return, whose saved context is complete.
    Pending {
        /// The interrupt.
        interrupt: Option<u32>,
    },
    /// The wake of an idle CPU.
    Wake {
        /// The interrupt that woke it.
        interrupt: Option<u32>,
    },
}

/// The result of a transition, which the board executes. A return borrows the
/// kernel root, for `'r`. A plan borrows only what was lent for the call, for `'s`,
/// so the board executes it when it has given the root back.
pub enum Transition<'r, 's> {
    /// The return of a thread to EL0.
    Return(ReturnPlan<'r>),
    /// The CPU has no thread to run and waits for an interrupt.
    Wait {
        /// The time at which it wakes at the latest, or none.
        deadline: Option<u64>,
    },
    /// A plan of the lower tables in the segment of the process slot, with the
    /// value for [`resume`].
    Write(TablePlan<'s>, u32, Pending),
    /// The release plan of the ASID of a process that has ended, with the value for
    /// [`resume`].
    Release(ReleasePlan, Pending),
    /// A plan of a frame of the page pool, with the value for [`resume`].
    Frame(FramePlan, Pending),
    /// The halt of the system: the end of the root, by its `exit`, by a `kill`, by a
    /// user fault or by a refused context. The others are broken premises of the
    /// core, which no normal build meets: an exception at another vector than those
    /// of EL0, or with no dispatch; a thread that runs or is chosen without a
    /// process, an address space or a segment of the table pool, and one that keeps
    /// its dispatch after the end of its process; constants of the EL0 window that
    /// give no bounds; a transaction that belongs to no call and fails, the
    /// settlement of a wait that has expired or that a revocation ends, the stop of
    /// a dispatch, the choice of the next or one of the end of a process by a fault;
    /// more refused contexts in one return than there are threads; a commit of a
    /// child, an operation of the module `vm`, an `exit` or a step of a `kill`, that
    /// fails after its first write-back, a death notification, a drain and a release
    /// among them; an operation of the module `vm` for a process without a VM head,
    /// region rows or lower tables; and a [`Pending`] value of another thread than
    /// the current one, or without a plan in flight.
    Halt,
}

/// A write plan of the page tables, for a segment of the table pool.
pub enum TablePlan<'s> {
    /// The copy of the lower kernel set.
    Clone(ClonePlan<'s, KERNEL_TABLES, false>),
    /// The mapping or the unmapping of one page.
    Page(WritePlan),
    /// The reset of the lower tables of a process that has ended.
    Reset(WritePlan),
}

/// The component that gives a plan and acknowledges it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Giver {
    /// The module `creation`, whose cursor is in the staging record of the process.
    Creation,
    /// The module `vm`, whose cursor is in the VM head of the process.
    Memory,
    /// The module `lifecycle`, whose cursor is in the process slot of the process
    /// that the destruction of the process has reached.
    Lifecycle,
}

/// What [`entry()`] and [`resume`] give with a plan, and what [`resume`] takes back
/// once the board has executed the plan: the component that gave the plan, the
/// thread that made the call, the process for the acknowledgement, and the time of
/// the transition. Its fields are private, so only this module makes one.
pub struct Pending {
    /// The thread that made the call, which has to be the current one at [`resume`].
    thread: ObjectRef,
    /// The process that the acknowledgement takes: that of the thread, or the target
    /// of a `kill`.
    process: ObjectRef,
    /// The time, which the board read once at the start of the transition.
    now: u64,
    /// The component that gave the plan, whose acknowledgement comes next.
    giver: Giver,
}

// A pending value is neither `Clone` nor `Copy`: given back twice, it would
// acknowledge a plan that no one has executed.
const _: () = <Pending as AmbiguousIfClone<_>>::CHECK;

/// The return of a thread to EL0.
pub struct ReturnPlan<'r> {
    /// The saved context of the thread, which `Context::validate` accepted.
    pub context: &'r mut Context,
    /// The value of `TTBR0_EL1` for the address space of its process, whose CPU
    /// record holds the CPU.
    pub ttbr0: u64,
    /// The deadline of its dispatch, for which the timer is armed.
    pub deadline: u64,
}

/// The current thread of a CPU, as [`running`] gives it.
pub struct Current<'r> {
    /// The process of the thread.
    pub process: Process,
    /// The number of its thread slot.
    pub thread: u32,
    /// Its saved context, which holds the registers of the call that it made and
    /// takes the results that a test image gives.
    pub context: &'r mut Context,
}

/// `entry(root, cpu, lent, event, now)`: one transition at the time `now`, which
/// the board read once at its start. It settles every wait whose deadline is not
/// later than `now`; it handles the event, for a system call with its operation
/// and the result in the saved context of its caller, and for a user fault with the
/// end of the process of the thread; and it composes the return. An error of the call
/// or of its write set is the status of the call.
/// After the write-backs of an operation that gives plans it gives the first of them
/// instead, and [`resume`] makes the rest of the transition.
/// It gives [`Transition::Halt`] for the events and the failures named there,
/// and then takes no further step.
pub fn entry<'r, 's>(
    root: &'r mut KernelRoot<'_>,
    cpu: &mut Cpu<'_>,
    lent: Lent<'s>,
    event: Event,
    now: u64,
) -> Transition<'r, 's> {
    entry::transition(root, cpu, lent, event, now, FaultPoint::NONE)
}

/// `resume(root, cpu, lent, pending)`: the rest of the transition whose plan came
/// with `pending`, once the board has executed that plan. It gives the next plan of
/// the operation, with a new value; or, after the last, it writes the result of the
/// call, for a commit of a child the two handles, or, after a step of a `release` or
/// of a `kill` that is not its last, leaves the call to be made again, and composes
/// the return at the time of `pending`. It reads no other time and handles no event.
/// It gives [`Transition::Halt`] and changes nothing for a value without a plan in
/// flight: the current thread is not the one that made the call, or the process of
/// the value is no longer live or has no plan in flight in that component; and for
/// any other error of the acknowledgement.
pub fn resume<'r, 's>(
    root: &'r mut KernelRoot<'_>,
    cpu: &mut Cpu<'_>,
    lent: Lent<'s>,
    pending: Pending,
) -> Transition<'r, 's> {
    entry::resume(root, cpu, lent.segments, pending)
}

/// `running(root, cpu)`: the current thread of the CPU, that of its scheduler
/// dispatch, with its process and its saved context, or none without a dispatch
/// or for a thread without a process. It writes nothing. A test image finds with
/// it the thread that made a diagnostic call, before it enters the core.
pub fn running<'r>(root: &'r mut KernelRoot<'_>, cpu: &Cpu<'_>) -> Option<Current<'r>> {
    let slots = &mut *root.slots;
    match entry::current(cpu.queues, &slots.processes) {
        Some(party) => Some(Current {
            process: Process {
                reference: party.process,
            },
            thread: party.thread.slot,
            context: &mut slots.contexts[party.thread.slot as usize],
        }),
        None => None,
    }
}

/// `counts(root)`: the numbers of the allocated slots of the pools of processes,
/// of threads, of endpoints and of notifications, then of the pages of the page
/// pool, of the capabilities and of the ASIDs in use, in this order. It writes
/// nothing.
pub fn counts(root: &KernelRoot<'_>) -> [u64; 7] {
    let (objects, pool) = (&root.objects, &root.pool);
    let (_, frames) = pool.range();
    [
        objects.counts(Pool::Process).allocated,
        objects.counts(Pool::Thread).allocated,
        objects.counts(Pool::Endpoint).allocated,
        objects.counts(Pool::Notification).allocated,
        frames as u64 - pool.free(),
        root.capabilities.filled(objects),
        held(&root.slots.spaces),
    ]
}

/// The number of the process slots with an address space, each of which holds an
/// ASID.
fn held(spaces: &[Option<Space>; PROCESSES]) -> u64 {
    let mut count = 0;
    let mut index = 0;
    while index < PROCESSES {
        match spaces[index] {
            Some(_) => count += 1,
            None => {}
        }
        index += 1;
    }
    count
}

/// `compose_return(root, cpu, now)`: the end of a transition. It stops the
/// dispatch whose deadline is not later than `now` or whose reschedule flag is
/// set; without a dispatch it chooses the next thread, each in a write set of
/// its own; and it gives the return of the thread that runs, which has joined
/// the CPU to its address space, or the wait of a CPU without one, or the halt. A
/// context that `Context::validate` refuses ends its process, and the return starts
/// again, at most once for each thread; that of the root gives the halt.
pub(crate) fn compose_return<'r>(
    root: &'r mut KernelRoot<'_>,
    cpu: &mut Cpu<'_>,
    now: u64,
) -> Transition<'r, 'static> {
    let bounds = match window() {
        Ok(bounds) => bounds,
        Err(_) => return Transition::Halt,
    };
    let chosen = returns::settled(
        &mut root.objects,
        &mut root.capabilities,
        root.slots,
        root.calls,
        cpu,
        &bounds,
        now,
    );
    match chosen {
        Chosen::Runs(running) => returns::plan(root.tables, root.slots, running, cpu.number),
        Chosen::Idle => Transition::Wait {
            deadline: scheduler::timer(cpu.queues),
        },
        Chosen::Halts => Transition::Halt,
    }
}

/// `start(root, cpu, now)`: the first dispatch of the CPU, which the boot wiring
/// asks for once, after the boot of the root and before its first return. It is
/// `scheduler::choose` in a write set of its own and gives the deadline of the
/// dispatch. It gives the error of `choose`, `InvalidState` for a CPU with a
/// dispatch among them, and `InvalidState` as well when no thread is ready. After
/// an error the boot wiring halts.
pub fn start(
    root: &mut KernelRoot<'_>,
    cpu: &mut Cpu<'_>,
    now: u64,
) -> Result<u64, SchedulerError> {
    let bounds = match window() {
        Ok(bounds) => bounds,
        Err(_) => return Err(SchedulerError::InvalidState),
    };
    returns::choose(
        &mut root.objects,
        &mut root.capabilities,
        &mut root.slots.contexts,
        root.calls,
        cpu,
        &bounds,
        now,
    )?;
    match scheduler::running(cpu.queues) {
        Some(running) => Ok(running.deadline),
        None => Err(SchedulerError::InvalidState),
    }
}

/// The bounds of every saved context, the EL0 window for the code and for the
/// stack. `Bounds::new` accepts these constants, as a host test checks, so no
/// caller meets the error.
fn window() -> Result<Bounds, ContextError> {
    let length = EL0_END - EL0_START;
    Bounds::new(EL0_START, length, EL0_START, length)
}

/// Whether an entry passed.
fn succeeded<T, E>(result: &Result<T, E>) -> bool {
    match result {
        Ok(_) => true,
        Err(_) => false,
    }
}

/// The end of the write set in progress, which every transaction of this module
/// makes exactly once: when its entries passed, the write-back at the
/// fault-injection point `point`, and otherwise the discard. After an error,
/// that of the write-back, it is discarded too, so the buffer and the copies
/// are empty in each case.
fn finish(
    objects: &mut ObjectTable<'_>,
    tables: &mut Tables,
    contexts: &mut [Context; THREADS],
    calls: &mut CallTables,
    cpu: &mut Cpu<'_>,
    bounds: &Bounds,
    passed: bool,
    point: FaultPoint,
) -> Result<(), IpcError> {
    cpu.working.ipc.finish(
        &mut calls.ipc,
        &mut calls.waits,
        &mut cpu.working.waits,
        tables,
        cpu.queues,
        cpu.ledger,
        objects,
        &mut cpu.buffers.buffer,
        &mut cpu.buffers.audit,
        contexts,
        bounds,
        &CODES,
        passed,
        point,
    )
}

/// `syscall(immediate, registers)`: the operation of the system call with the
/// immediate of its `SVC` and the registers `x0` to `x8`, or the status of the
/// first check that fails: the immediate is 0 (`UnsupportedOperation`); `x7` is
/// [`VERSION`] (`UnsupportedVersion`); the table has a row for the version and
/// `x8` (`UnsupportedOperation`); `x6` is 0, and then each argument register
/// that the operation does not use (`InvalidArgument`). The arms compare all 64
/// bits of `x8`, so the number 0 and a value above 16 bits have no row.
pub(crate) fn syscall(immediate: u16, registers: &[u64; 9]) -> Result<Call, Status> {
    if immediate != 0 {
        return Err(Status::UnsupportedOperation);
    }
    if registers[7] != VERSION {
        return Err(Status::UnsupportedVersion);
    }
    match (registers[7], registers[8]) {
        (1, 0x0001) => accept(registers, 0, Call::Yield),
        (1, 0x0002) => {
            let deadline = registers[0];
            accept(registers, 1, Call::Sleep { deadline })
        }
        (1, 0x0010) => {
            let source = registers[0];
            let slot = registers[1];
            accept(registers, 2, Call::Copy { source, slot })
        }
        (1, 0x0011) => {
            let source = registers[0];
            let rights = registers[1];
            let slot = registers[2];
            let badge = registers[3];
            let call = Call::Derive {
                source,
                rights,
                slot,
                badge,
            };
            accept(registers, 4, call)
        }
        (1, 0x0012) => {
            let handle = registers[0];
            accept(registers, 1, Call::Close { handle })
        }
        (1, 0x0013) => {
            let handle = registers[0];
            accept(registers, 1, Call::Revoke { handle })
        }
        (1, 0x0020) => {
            let create = registers[0];
            let thread = registers[1];
            let slot = registers[2];
            let call = Call::CreateEndpoint {
                create,
                thread,
                slot,
            };
            accept(registers, 3, call)
        }
        (1, 0x0021) => {
            let create = registers[0];
            let slot = registers[1];
            accept(registers, 2, Call::CreateNotification { create, slot })
        }
        (1, 0x0022) => {
            let create = registers[0];
            let slots_and_masks = registers[1];
            let page_shares = registers[2];
            let object_shares = registers[3];
            let image = registers[4];
            let call = Call::SpawnBegin {
                create,
                slots_and_masks,
                page_shares,
                object_shares,
                image,
            };
            accept(registers, 5, call)
        }
        (1, 0x0023) => {
            let offset = registers[0];
            let file_bytes = registers[1];
            let address = registers[2];
            let memory_bytes = registers[3];
            let flags = registers[4];
            let call = Call::SpawnSegment {
                offset,
                file_bytes,
                address,
                memory_bytes,
                flags,
            };
            accept(registers, 5, call)
        }
        (1, 0x0024) => {
            let source = registers[0];
            let rights = registers[1];
            let slot = registers[2];
            let call = Call::SpawnGrant {
                source,
                rights,
                slot,
            };
            accept(registers, 3, call)
        }
        (1, 0x0025) => {
            let create = registers[0];
            let entry = registers[1];
            let class_and_ceiling = registers[2];
            let amount_control = registers[3];
            let amount_interactive = registers[4];
            let amount_background = registers[5];
            let call = Call::SpawnCommit {
                create,
                entry,
                class_and_ceiling,
                amount_control,
                amount_interactive,
                amount_background,
            };
            accept(registers, 6, call)
        }
        (1, 0x0026) => accept(registers, 0, Call::SpawnAbort),
        (1, 0x0030) => {
            let endpoint = registers[0];
            let word0 = registers[1];
            let word1 = registers[2];
            let deadline = registers[3];
            let source = registers[4];
            let rights_and_mode = registers[5];
            let call = Call::Call {
                endpoint,
                word0,
                word1,
                deadline,
                source,
                rights_and_mode,
            };
            accept(registers, 6, call)
        }
        (1, 0x0031) => {
            let endpoint = registers[0];
            let deadline = registers[1];
            let reply_slot = registers[2];
            let transfer_slot = registers[3];
            let call = Call::Receive {
                endpoint,
                deadline,
                reply_slot,
                transfer_slot,
            };
            accept(registers, 4, call)
        }
        (1, 0x0032) => {
            let reply = registers[0];
            let word0 = registers[1];
            let word1 = registers[2];
            let call = Call::Reply {
                reply,
                word0,
                word1,
            };
            accept(registers, 3, call)
        }
        (1, 0x0040) => {
            let notification = registers[0];
            let bits = registers[1];
            accept(registers, 2, Call::Signal { notification, bits })
        }
        (1, 0x0041) => {
            let notification = registers[0];
            let deadline = registers[1];
            let call = Call::Wait {
                notification,
                deadline,
            };
            accept(registers, 2, call)
        }
        (1, 0x0042) => {
            let position = registers[0];
            let source = registers[1];
            accept(registers, 2, Call::WaitSetAdd { position, source })
        }
        (1, 0x0043) => {
            let position = registers[0];
            accept(registers, 1, Call::WaitSetRemove { position })
        }
        (1, 0x0044) => {
            let deadline = registers[0];
            accept(registers, 1, Call::WaitSetWait { deadline })
        }
        (1, 0x0050) => {
            let address = registers[0];
            let pages = registers[1];
            accept(registers, 2, Call::Reserve { address, pages })
        }
        (1, 0x0051) => {
            let address = registers[0];
            let pages = registers[1];
            accept(registers, 2, Call::Commit { address, pages })
        }
        (1, 0x0052) => {
            let address = registers[0];
            let pages = registers[1];
            accept(registers, 2, Call::Decommit { address, pages })
        }
        (1, 0x0053) => {
            let address = registers[0];
            let pages = registers[1];
            let protection = registers[2];
            let call = Call::Mprotect {
                address,
                pages,
                protection,
            };
            accept(registers, 3, call)
        }
        (1, 0x0054) => {
            let address = registers[0];
            accept(registers, 1, Call::Release { address })
        }
        (1, 0x0060) => {
            let code = registers[0];
            accept(registers, 1, Call::Exit { code })
        }
        (1, 0x0061) => {
            let process = registers[0];
            accept(registers, 1, Call::Kill { process })
        }
        (1, 0x0062) => {
            let process = registers[0];
            let selector = registers[1];
            accept(registers, 2, Call::Query { process, selector })
        }
        (1, 0x0063) => {
            let process = registers[0];
            accept(registers, 1, Call::Reap { process })
        }
        (1, 0x0064) => {
            let process = registers[0];
            let notification = registers[1];
            let bits = registers[2];
            let call = Call::Watch {
                process,
                notification,
                bits,
            };
            accept(registers, 3, call)
        }
        _ => Err(Status::UnsupportedOperation),
    }
}

/// The call of a row that uses the first `used` argument registers, unless `x6`
/// or one of the others is not 0.
fn accept(registers: &[u64; 9], used: usize, call: Call) -> Result<Call, Status> {
    if registers[6] != 0 {
        return Err(Status::InvalidArgument);
    }
    if !are_zero(registers, used) {
        return Err(Status::InvalidArgument);
    }
    Ok(call)
}

/// Whether the argument registers from the number `first` on are 0.
fn are_zero(registers: &[u64; 9], first: usize) -> bool {
    let mut index = first;
    while index < ARGUMENTS {
        if registers[index] != 0 {
            return false;
        }
        index += 1;
    }
    true
}
