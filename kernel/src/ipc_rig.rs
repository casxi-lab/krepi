//! The test composition of the calls between processes and of the waits: the
//! state of the components `ipc` and `waits` with three saved contexts, and nine
//! functions that compose the entries of the core for a test image of QEMU virt:
//! two processes with an endpoint for two threads, the receive, the call and the
//! reply; and a notification for the two threads, the wait on it, its signal,
//! the wait on a wait set and the expiry of a deadline. Each ends its write sets
//! with their write-back or their discard.
//!
//! Feature: krepi.kernel.ipc
//! Feature: krepi.kernel.waits
//!
//! Only the test image `budget-schedule` calls the module, while no operation
//! of the core composes these entries; no production code calls it, and it is
//! removed once the modules `creation` and `dispatch` compose them. The module
//! is in layer 7 of the core: it refers to `ipc` and to the modules below it.
//! It is outside the roles of the provable Rust subset, and it keeps the
//! mechanical checks of the subset, as every listed file does; its functions
//! are rows of the ipc contract's entry points and open obligations. Its value
//! types are its own and an error is that of the component that gives it, so
//! no `pub(crate)` type of another module leaves the core.
//!
//! The image holds [`State`] in a static, which [`State::empty`] initializes
//! at compile time, and [`Buffers`] in a zeroed static, and lends both in a
//! [`Cpu`] to one function at a time. No other function takes or returns one
//! of them by value, so neither is ever on the boot stack, which is smaller
//! than the state. Every write set ends with `IpcCopies::finish`: it is
//! written back when all its entries pass, and otherwise the buffer and the
//! copies of every component are discarded, so all of them are empty between
//! two calls. The module does not publish the audit counters, since one CPU
//! has no reader of them.
//!
//! [`create`] is not the composition of the creation contract. The threads
//! exist and are admitted before their processes, as `scheduling_rig::spawn`
//! leaves them, so a process has no address space, no thread of its own and no
//! capability to itself. The kernel domain owns the two processes and the
//! endpoint, so no quota counts them, and it grants the client its capability
//! to send. The free slot of a process is chosen in the table and not on the
//! copies, so each process takes a write set of its own; the endpoint with the
//! binding of its thread and every capability is the third. The rights and the
//! state of a creator are not checked, since there is none, and the server gets
//! RECEIVE alone. A refused `create` leaves the processes that it has occupied.
//!
//! [`receive`], [`call`] and [`reply`] are not the operations of the dispatch
//! contract. The image passes the thread by its [`Pair`]; that it is the
//! running thread is a premise, which `scheduling_rig::choose` establishes,
//! since the scheduler blocks the current dispatch whatever thread the entry
//! names. No function first ends the waits whose deadline has passed, and none
//! of the three has a deadline or a transfer. The endpoint counts as served,
//! since nothing destroys the process of its server. The results of a
//! completed wait go to saved contexts of the module, which no thread enters,
//! with codes of the module, since the inventory of the ABI is planned; those of
//! an operation that does not block, and its error, are only returned. The
//! caller of the module, and not an operation, chooses the next thread.
//!
//! The same holds for [`wait`], [`signal`] and [`wait_set`], whose thread the
//! image passes by its [`Holder`], but that a wait may have a deadline.
//! [`create_notification`] is no more the composition of the creation contract
//! than [`create`]: it checks no creator, the kernel domain owns the
//! notification, so no quota counts it, and each of the two threads gets SIGNAL
//! and WAIT alone, in a slot that the module fixes. [`wait_set`] joins two
//! operations of the dispatch contract, the registration of a source and the
//! wait, in one write set, so a refused wait leaves no registration; it registers
//! no endpoint, so it asks for no bound thread and no queued call. [`expire`] is
//! one step of the expiry with which each transition starts in the dispatch
//! contract: the image calls it, and again until it gives none, where that
//! contract has it before each operation. It ends no sleep, call or receive with
//! a deadline, since no function begins one.

#[cfg(test)]
mod tests;

use crate::capabilities::{CapabilityError, Rights, Tables};
use crate::context::{Bounds, Context, DEFAULT_FPCR, DEFAULT_FPSR, USER_PSTATE};
use crate::ipc::{self, Codes, Ipc, IpcCopies, IpcError, MESSAGE_WORDS, Party, Returned};
use crate::ledger::{self, Ledger};
use crate::objects::{
    AllocClass, Audit, FaultPoint, ObjectError, ObjectKind, ObjectOwner, ObjectRef, ObjectTable,
    Pool, WriteKey, WriteSet,
};
use crate::scheduler::{self, RunQueues, SchedulerError};
use crate::waits::{
    self, Outcome, SignalTarget, WAIT_SET_SOURCES, WaitCopies, WaitReturn, Waits, WaitsError,
};

/// The code of success in the first register of the results.
pub const SUCCESS: u64 = 1;

/// The code of a wait whose deadline has passed.
pub const TIMEOUT: u64 = 2;

/// The threads whose results the module keeps: those of the first slots of
/// the thread pool.
pub const THREADS: usize = 3;

/// The result registers `x0` to `x5` of a wait.
pub type Registers = [u64; 6];

/// The codes of the outcomes, distinct values of the module.
const CODES: Codes = Codes {
    success: SUCCESS,
    timeout: TIMEOUT,
    peer_closed: 3,
    revoked: 4,
    stale_reference: 5,
    loan_depth: 6,
};

/// The start of the code range of the saved contexts, their entry point.
const CODE: u64 = 0x10_0000;
/// The start of their stack range.
const STACK: u64 = 0x20_0000;
/// The length of each of the two ranges.
const LENGTH: u64 = 0x1000;

/// The saved context of a thread before its first result: the initial context
/// of the context component at the entry point and the top of the stack.
const CONTEXT: Context = Context {
    x: [0; 31],
    sp: STACK + LENGTH,
    elr: CODE,
    spsr: USER_PSTATE,
    tpidr: 0,
    tpidrro: 0,
    q: [0; 32],
    fpcr: DEFAULT_FPCR,
    fpsr: DEFAULT_FPSR,
};

/// The slot of the capability of each process to the endpoint.
const ENDPOINT_SLOT: u64 = 0;
/// The slot of the source of the capability of the client.
const SOURCE_SLOT: u64 = 1;
/// The slots that take the reply capability of a delivery and the capability
/// of a transfer, which no call makes.
const RECEIVE_SLOTS: [u64; 2] = [2, 3];
/// The slot of the capability of each process to the notification.
const NOTIFICATION_SLOT: u64 = 4;
/// No deadline.
const NO_DEADLINE: u64 = 0;

/// The state of the components `ipc` and `waits` with the copies of the write
/// set in progress and the saved contexts. Its fields are private.
pub struct State {
    /// The endpoint records and the reply records.
    ipc: Ipc,
    /// Their copies.
    copies: IpcCopies,
    /// The wait records, the wait sets, the notifications and the deadlines.
    waits: Waits,
    /// Their copies.
    wait_copies: WaitCopies,
    /// The saved context of each thread, by the number of its slot.
    contexts: [Context; THREADS],
}

/// The write-set buffer and the audit counters of the CPU. Its fields are
/// private, and the layout is that of C: zeroed storage holds an empty buffer,
/// as the objects component states for its buffer, and audit counters of 0,
/// which hold integers alone.
#[repr(C)]
pub struct Buffers {
    /// The write-set buffer.
    buffer: WriteSet,
    /// The audit counters.
    audit: Audit,
}

/// The state of the CPU, which the test image lends to one function at a time.
pub struct Cpu<'a, 't> {
    /// The state of the components `ipc` and `waits`.
    pub state: &'a mut State,
    /// The capability tables.
    pub tables: &'a mut Tables,
    /// The scheduler record.
    pub queues: &'a mut RunQueues,
    /// The budget ledger.
    pub ledger: &'a mut Ledger,
    /// The object table.
    pub table: &'a mut ObjectTable<'t>,
    /// The write-set buffer and the audit counters.
    pub buffers: &'a mut Buffers,
}

/// The reference of a thread.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Thread {
    /// The number of the thread pool.
    pub pool: u64,
    /// The number of the slot.
    pub slot: u32,
    /// The generation.
    pub generation: u64,
}

/// A server and a client with the endpoint between them. Its fields are
/// private, so only [`create`] makes one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Pair {
    /// The thread and the process of the server.
    server: Party,
    /// Those of the client.
    client: Party,
    /// The endpoint, bound to the thread of the server.
    endpoint: ObjectRef,
    /// The handle of the server, with RECEIVE.
    receive: u64,
    /// The handle of the client, with SEND and the badge.
    send: u64,
}

/// A thread of a [`Pair`] with its capability to a notification. Its fields are
/// private, so only [`create_notification`] makes one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Holder {
    /// The thread and its process.
    caller: waits::Party,
    /// The handle, with SIGNAL and WAIT.
    handle: u64,
}

/// A thread whose wait has ended, now ready, with the registers `x0` to `x5` of
/// its saved context.
pub type Woken = (Thread, Registers);

/// The loan between the threads of a pair, as `ledger::available` shows it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Loan {
    /// The loans between the server and the owner of the context on which it
    /// runs, as far as that owner tells: 0 when it is the server, 1 when it is
    /// the client and 2 when it is another thread. For a delivered call that is
    /// two loans or more, since the client holds the context of that thread; a
    /// server that serves a third thread while the call is queued also gives 2.
    pub depth: u64,
    /// The dispatch credit of the server.
    pub server: u64,
    /// The dispatch credit of the client.
    pub client: u64,
}

/// The error of a function of this module: that of the component whose rule
/// refused, as that component names it, or a rule of the ipc or of the waits
/// component by its name in the error table of its contract.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RigError {
    /// An error of the object table.
    Objects(ObjectError),
    /// An error of the capability tables.
    Capability(CapabilityError),
    /// An error of the scheduler.
    Scheduler(SchedulerError),
    /// A thread without a saved context: its slot is not below [`THREADS`].
    NoContext,
    /// A receive by a thread that serves a call.
    ReplyPending,
    /// A call whose caller is the bound thread.
    SelfCall,
    /// A call that would close a cycle.
    Cycle,
    /// A signal with the bits 0.
    InvalidBits,
    /// A position beyond the wait set.
    InvalidPosition,
    /// A notification that another position of the wait set registers.
    DuplicateSource,
    /// A position of the wait set that holds a registration.
    PositionOccupied,
    /// Any other error, each of which the arguments that the module gives the
    /// entries, the checks of [`create`] and the numbers of threads and of
    /// waits exclude.
    Excluded,
}

impl State {
    /// The state after boot: no endpoint, no call, no wait and no copy, and
    /// every saved context an initial one.
    pub const fn empty() -> State {
        State {
            ipc: Ipc::new(),
            copies: IpcCopies::new(),
            waits: Waits::new(),
            wait_copies: WaitCopies::new(),
            contexts: [CONTEXT; THREADS],
        }
    }
}

/// `create(server, client, badge)`: a process for each of the two threads,
/// and an endpoint bound to the thread of the server. The table of the server
/// gets a capability to the endpoint with RECEIVE. That of the client gets one
/// with SEND and GRANT and its child with SEND and `badge`, through which it
/// calls. The process and the endpoint pools are the neighbours of the thread
/// pool. It checks first that each thread is live (`WrongPool` or
/// `StaleReference` of the objects component) and has a saved context
/// (`NoContext`), and otherwise gives the first error of its three write sets,
/// such as `PoolExhausted`.
pub fn create(
    cpu: &mut Cpu<'_, '_>,
    server: Thread,
    client: Thread,
    badge: u64,
) -> Result<Pair, RigError> {
    let threads = [server, client].map(|thread| ObjectRef {
        pool: thread.pool,
        slot: thread.slot,
        generation: thread.generation,
    });
    for thread in threads {
        let live = cpu.table.resolve(thread, ObjectKind::Thread);
        live.map_err(RigError::Objects)?;
        if thread.slot as usize >= THREADS {
            return Err(RigError::NoContext);
        }
    }
    let bounds = bounds()?;
    let mut party = |thread| {
        let process = occupy(cpu, Pool::Process, server.pool - 1);
        let process = finish(cpu, &bounds, process)?;
        Ok(Party { thread, process })
    };
    let (server, client) = (party(threads[0])?, party(threads[1])?);
    let connected = connect(cpu, server, client, badge);
    finish(cpu, &bounds, connected)
}

/// `receive(pair, now)`: a receive by the thread of the server, which runs. It
/// gives the results of a call that was queued, as the registers `x0` to `x5`
/// would hold them, or none when the server waits for a call.
pub fn receive(
    cpu: &mut Cpu<'_, '_>,
    pair: &Pair,
    now: u64,
) -> Result<Option<Registers>, RigError> {
    let bounds = bounds()?;
    let (state, buffers) = (&mut *cpu.state, &mut *cpu.buffers);
    let (ipc, copies, waits) = (&mut state.ipc, &mut state.copies, &mut state.waits);
    let (w_copies, contexts) = (&mut state.wait_copies, &mut state.contexts);
    let (tables, queues, ledger) = (&mut *cpu.tables, &mut *cpu.queues, &mut *cpu.ledger);
    let (table, buffer, audit) = (&mut *cpu.table, &mut buffers.buffer, &mut buffers.audit);
    let (server, handle, none) = (pair.server, pair.receive, NO_DEADLINE);
    let [reply, transfer] = RECEIVE_SLOTS;
    let received = ipc::receive(
        ipc, copies, waits, w_copies, tables, queues, ledger, table, buffer, audit, contexts,
        &bounds, &CODES, server, handle, none, reply, transfer, true, now,
    );
    // Without a deadline and on a served endpoint, the only results that a
    // receive gives at once are those of a delivery.
    Ok(match finish(cpu, &bounds, received.map_err(refusal))? {
        Returned::Results(Outcome::Success([a, b, c, d, e])) => Some([SUCCESS, a, b, c, d, e]),
        _ => None,
    })
}

/// `call(pair, message, now)`: a call by the thread of the client, which runs,
/// with the two words, without a deadline and a transfer; the client waits for
/// the reply. It gives the registers `x0` to `x5` of the saved context of the
/// server when the server waited and got the call at once, or none when the
/// call is queued, and the loan at `now`.
pub fn call(
    cpu: &mut Cpu<'_, '_>,
    pair: &Pair,
    message: [u64; MESSAGE_WORDS],
    now: u64,
) -> Result<(Option<Registers>, Loan), RigError> {
    let bounds = bounds()?;
    let (state, buffer) = (&mut *cpu.state, &mut cpu.buffers.buffer);
    let (ipc, copies, waits) = (&state.ipc, &mut state.copies, &state.waits);
    let (w_copies, tables, queues) = (&mut state.wait_copies, &mut *cpu.tables, &mut *cpu.queues);
    let (ledger, table) = (&mut *cpu.ledger, &mut *cpu.table);
    let (client, handle, none) = (pair.client, pair.send, NO_DEADLINE);
    let called = ipc::call(
        ipc, copies, waits, w_copies, tables, queues, ledger, table, buffer, client, handle,
        message, none, None, true, now,
    );
    finish(cpu, &bounds, called.map_err(refusal))?;
    let queued = ipc::has_call(&cpu.state.ipc, &cpu.state.copies, cpu.table, pair.endpoint);
    let delivered = !queued.map_err(refusal)?;
    let results = delivered.then(|| registers(cpu.state, pair.server.thread));
    Ok((results, loan(cpu, pair, now)?))
}

/// `reply(pair, handle, message, now)`: the reply of the thread of the server,
/// which runs, through the reply capability `handle` of its table, with the
/// two words. It gives the registers `x0` to `x5` of the saved context of the
/// client, whose call has ended, and the loan at `now`; or the error, such as
/// `NoCapability` of the capabilities component for the handle of a reply that
/// has been sent.
pub fn reply(
    cpu: &mut Cpu<'_, '_>,
    pair: &Pair,
    handle: u64,
    message: [u64; MESSAGE_WORDS],
    now: u64,
) -> Result<(Registers, Loan), RigError> {
    let bounds = bounds()?;
    let (state, buffer) = (&mut *cpu.state, &mut cpu.buffers.buffer);
    let (ipc, copies, waits) = (&state.ipc, &mut state.copies, &state.waits);
    let (w_copies, tables, queues) = (&mut state.wait_copies, &mut *cpu.tables, &mut *cpu.queues);
    let (ledger, table, server) = (&mut *cpu.ledger, &mut *cpu.table, pair.server);
    let replied = ipc::reply(
        ipc, copies, waits, w_copies, tables, queues, ledger, table, buffer, server, handle,
        message, now,
    );
    finish(cpu, &bounds, replied.map_err(refusal))?;
    let results = registers(cpu.state, pair.client.thread);
    Ok((results, loan(cpu, pair, now)?))
}

/// `create_notification(pair)`: a notification, to which the table of the server
/// and that of the client each get a capability with SIGNAL and WAIT, in this
/// order. The notification pool is the second after the thread pool. It gives
/// the first error of its write set, such as `PoolExhausted`, or `SlotOccupied`
/// for a second notification of the pair.
pub fn create_notification(cpu: &mut Cpu<'_, '_>, pair: &Pair) -> Result<[Holder; 2], RigError> {
    let bounds = bounds()?;
    let granted = grant(cpu, pair);
    finish(cpu, &bounds, granted)
}

/// `wait(holder, deadline, now)`: a wait on the notification by the thread of
/// the holder, which runs, until `deadline`, or without one when it is 0. It
/// gives none when the thread waits, and otherwise the results as the registers
/// `x0` to `x5` would hold them: the bits that were pending, which it takes, or
/// [`TIMEOUT`] when the deadline has passed.
pub fn wait(
    cpu: &mut Cpu<'_, '_>,
    holder: &Holder,
    deadline: u64,
    now: u64,
) -> Result<Option<Registers>, RigError> {
    let bounds = bounds()?;
    let (waits, copies) = (&cpu.state.waits, &mut cpu.state.wait_copies);
    let (tables, table, buffer) = (&*cpu.tables, &mut *cpu.table, &mut cpu.buffers.buffer);
    let (caller, handle) = (holder.caller, holder.handle);
    let waited = waits::wait(
        waits, copies, tables, table, buffer, caller, handle, deadline, now,
    );
    block(cpu, &bounds, waited, now)
}

/// `signal(holder, bits, now)`: a signal of the notification with the bits by the
/// thread of the holder, which runs. It gives the thread whose wait it ends: one
/// that waits on the notification itself, whose results are all the pending bits,
/// or one that waits on its wait set, whose results are the set of its ready
/// positions and that of the removed ones; or none, and the bits stay pending.
pub fn signal(
    cpu: &mut Cpu<'_, '_>,
    holder: &Holder,
    bits: u64,
    now: u64,
) -> Result<Option<Woken>, RigError> {
    let bounds = bounds()?;
    let (waits, copies) = (&cpu.state.waits, &mut cpu.state.wait_copies);
    let (tables, table, buffer) = (&*cpu.tables, &mut *cpu.table, &mut cpu.buffers.buffer);
    let target = SignalTarget::Handle(holder.caller, holder.handle);
    let given = waits::signal(waits, copies, tables, table, buffer, target, bits);
    wake(cpu, &bounds, given, now)
}

/// `wait_set(holder, position, deadline, now)`: the registration of the
/// notification at the position of the wait set of the thread of the holder,
/// which runs, and the wait of that thread on its wait set until `deadline`, or
/// without one when it is 0. It gives none when the thread waits, and otherwise
/// the results as the registers `x0` to `x5` would hold them: the sets of the
/// ready and of the removed positions, whose bit $i$ is the position $i$, or
/// [`TIMEOUT`] when the deadline has passed. The registration stays after the
/// wait.
pub fn wait_set(
    cpu: &mut Cpu<'_, '_>,
    holder: &Holder,
    position: u64,
    deadline: u64,
    now: u64,
) -> Result<Option<Registers>, RigError> {
    let bounds = bounds()?;
    let (waits, copies) = (&cpu.state.waits, &mut cpu.state.wait_copies);
    let (tables, table, buffer) = (&*cpu.tables, &mut *cpu.table, &mut cpu.buffers.buffer);
    let (caller, no_call) = (holder.caller, [false; WAIT_SET_SOURCES]);
    let source = waits::check_source(tables, table, caller, position, holder.handle);
    let waited = source.and_then(|source| {
        waits::wait_set_add(waits, copies, table, buffer, caller, position, source)?;
        waits::wait_set_wait(
            waits, copies, tables, table, buffer, caller, deadline, no_call, now,
        )
    });
    block(cpu, &bounds, waited, now)
}

/// `expire(now)`: the end of the first wait of the deadline table with
/// [`TIMEOUT`], when its deadline is not later than `now`. It gives the thread,
/// or none when no deadline has passed.
pub fn expire(cpu: &mut Cpu<'_, '_>, now: u64) -> Result<Option<Woken>, RigError> {
    let bounds = bounds()?;
    let (waits, copies) = (&cpu.state.waits, &mut cpu.state.wait_copies);
    let (table, buffer) = (&mut *cpu.table, &mut cpu.buffers.buffer);
    let given = match waits::first_deadline(waits, copies) {
        Some(first) if first.deadline <= now => {
            let (thread, generation) = (first.thread, first.generation);
            let timeout = Outcome::Timeout;
            waits::complete(waits, copies, table, buffer, thread, generation, timeout)
        }
        _ => Ok(None),
    };
    wake(cpu, &bounds, given, now)
}

/// The bounds of the saved contexts, whose ranges keep the rules of the
/// context component.
fn bounds() -> Result<Bounds, RigError> {
    Bounds::new(CODE, LENGTH, STACK, LENGTH).map_err(|_| RigError::Excluded)
}

/// The lowest free slot of the ordinary range of the pool of the number,
/// occupied for the kernel domain on the copies of the buffer.
fn occupy(cpu: &mut Cpu<'_, '_>, pool: Pool, number: u64) -> Result<ObjectRef, RigError> {
    let (table, buffer) = (&*cpu.table, &mut cpu.buffers.buffer);
    let slot = table.choose(number, AllocClass::Ordinary);
    let slot = slot.map_err(RigError::Objects)?;
    for key in [WriteKey::Slot(pool, slot), WriteKey::Counts(pool)] {
        buffer.stage(table, key).map_err(RigError::Objects)?;
    }
    let occupied = table.occupy(buffer, number, slot, ObjectOwner::Kernel);
    occupied.map_err(RigError::Objects)
}

/// The third write set of [`create`], on the copies: the endpoint, its binding
/// and the capabilities of the two processes.
fn connect(
    cpu: &mut Cpu<'_, '_>,
    server: Party,
    client: Party,
    badge: u64,
) -> Result<Pair, RigError> {
    let endpoint = occupy(cpu, Pool::Endpoint, server.thread.pool + 1)?;
    let (copies, buffer) = (&mut cpu.state.copies, &mut cpu.buffers.buffer);
    let bound = ipc::init_endpoint(copies, cpu.table, buffer, endpoint, server.thread);
    bound.map_err(refusal)?;
    let (tables, table, kind) = (&mut *cpu.tables, &*cpu.table, ObjectKind::Endpoint);
    let mut install = |process, slot, rights: u8| {
        let rights = rights as u64;
        let installed = tables.install(table, buffer, process, slot, kind, endpoint, rights, 0);
        installed.map_err(RigError::Capability)
    };
    let receive = install(server.process, ENDPOINT_SLOT, Rights::RECEIVE.0)?;
    let rights = Rights::SEND.0 | Rights::GRANT.0;
    let source = install(client.process, SOURCE_SLOT, rights)?;
    let (process, rights, slot) = (client.process, Rights::SEND.0 as u64, ENDPOINT_SLOT);
    let send = tables.derive(table, buffer, process, source, rights, slot, badge);
    Ok(Pair {
        server,
        client,
        endpoint,
        receive: receive.0,
        send: send.map_err(RigError::Capability)?.0,
    })
}

/// The write set of [`create_notification`], on the copies: the notification and
/// the capabilities of the two processes.
fn grant(cpu: &mut Cpu<'_, '_>, pair: &Pair) -> Result<[Holder; 2], RigError> {
    let object = occupy(cpu, Pool::Notification, pair.server.thread.pool + 2)?;
    let (tables, table, buffer) = (&mut *cpu.tables, &*cpu.table, &mut cpu.buffers.buffer);
    let (slot, kind) = (NOTIFICATION_SLOT, ObjectKind::Notification);
    let rights = (Rights::SIGNAL.0 | Rights::WAIT.0) as u64;
    let mut holder = |Party { thread, process }| {
        let installed = tables.install(table, buffer, process, slot, kind, object, rights, 0);
        let handle = installed.map_err(RigError::Capability)?.0;
        let caller = waits::Party { thread, process };
        Ok(Holder { caller, handle })
    };
    Ok([holder(pair.server)?, holder(pair.client)?])
}

/// The end of the write set of a wait by the running thread: its results, or
/// none after the block of the thread when it waits.
fn block(
    cpu: &mut Cpu<'_, '_>,
    bounds: &Bounds,
    waited: Result<WaitReturn, WaitsError>,
    now: u64,
) -> Result<Option<Registers>, RigError> {
    let (queues, ledger) = (&mut *cpu.queues, &mut *cpu.ledger);
    let (table, buffer) = (&*cpu.table, &mut cpu.buffers.buffer);
    let ended = match waited {
        Ok(WaitReturn::Blocked) => {
            let blocked = scheduler::block(queues, ledger, table, buffer, now);
            blocked.map(|()| None).map_err(RigError::Scheduler)
        }
        Ok(WaitReturn::Results(Outcome::Success([a, b, c, d, e]))) => {
            Ok(Some([SUCCESS, a, b, c, d, e]))
        }
        // The only other outcome of a wait that does not block.
        Ok(WaitReturn::Results(_)) => Ok(Some([TIMEOUT, 0, 0, 0, 0, 0])),
        Err(error) => Err(refusal(IpcError::Waits(error))),
    };
    finish(cpu, bounds, ended)
}

/// The end of the write set of an event with the thread whose wait it ends, if
/// any: that thread is ready, and has its results after the write-back.
fn wake(
    cpu: &mut Cpu<'_, '_>,
    bounds: &Bounds,
    given: Result<Option<ObjectRef>, WaitsError>,
    now: u64,
) -> Result<Option<Woken>, RigError> {
    let (queues, ledger) = (&mut *cpu.queues, &*cpu.ledger);
    let (table, buffer) = (&*cpu.table, &mut cpu.buffers.buffer);
    let ready = match given {
        Ok(Some(thread)) => {
            let enqueued = scheduler::enqueue(queues, ledger, table, buffer, thread, now);
            enqueued.map(|()| Some(thread)).map_err(RigError::Scheduler)
        }
        Ok(None) => Ok(None),
        Err(error) => Err(refusal(IpcError::Waits(error))),
    };
    let woken = finish(cpu, bounds, ready)?;
    Ok(woken.map(|reference| {
        let thread = Thread {
            pool: reference.pool,
            slot: reference.slot,
            generation: reference.generation,
        };
        (thread, registers(cpu.state, reference))
    }))
}

/// The end of a write set with `IpcCopies::finish`: when its entries passed,
/// the write-back of the buffer and of every copy, and their result;
/// otherwise their error, after the discard of all of them.
fn finish<T>(
    cpu: &mut Cpu<'_, '_>,
    bounds: &Bounds,
    result: Result<T, RigError>,
) -> Result<T, RigError> {
    let (state, buffers) = (&mut *cpu.state, &mut *cpu.buffers);
    let (ipc, waits, contexts) = (&mut state.ipc, &mut state.waits, &mut state.contexts);
    let (w_copies, tables, queues) = (&mut state.wait_copies, &mut *cpu.tables, &mut *cpu.queues);
    let (ledger, table, point) = (&mut *cpu.ledger, &mut *cpu.table, FaultPoint::NONE);
    let (buffer, audit, passed) = (&mut buffers.buffer, &mut buffers.audit, result.is_ok());
    let ended = state.copies.finish(
        ipc, waits, w_copies, tables, queues, ledger, table, buffer, audit, contexts, bounds,
        &CODES, passed, point,
    );
    let value = result?;
    ended.map_err(refusal)?;
    Ok(value)
}

/// The registers `x0` to `x5` of the saved context of a thread of a [`Pair`],
/// whose slot is below [`THREADS`].
fn registers(state: &State, thread: ObjectRef) -> Registers {
    let x = &state.contexts[thread.slot as usize].x;
    [x[0], x[1], x[2], x[3], x[4], x[5]]
}

/// The loan of the pair at `now`.
fn loan(cpu: &Cpu<'_, '_>, pair: &Pair, now: u64) -> Result<Loan, RigError> {
    let (server, client) = (pair.server.thread, pair.client.thread);
    let (ledger, table) = (&*cpu.ledger, &*cpu.table);
    let used = ledger::available(ledger, table, server, now).map_err(|_| RigError::Excluded)?;
    let lent = ledger::available(ledger, table, client, now).map_err(|_| RigError::Excluded)?;
    let depth = match used.owner {
        owner if owner == server => 0,
        owner if owner == client => 1,
        _ => 2,
    };
    Ok(Loan {
        depth,
        server: used.credit,
        client: lent.credit,
    })
}

/// An error of the ipc component, or of the waits component as that carries it,
/// as this module gives it.
fn refusal(error: IpcError) -> RigError {
    match error {
        IpcError::InvalidSlot => RigError::Capability(CapabilityError::InvalidSlot),
        IpcError::InvalidHandle => RigError::Capability(CapabilityError::InvalidHandle),
        IpcError::NoCapability => RigError::Capability(CapabilityError::NoCapability),
        IpcError::StaleHandle => RigError::Capability(CapabilityError::StaleHandle),
        IpcError::WrongType => RigError::Capability(CapabilityError::WrongType),
        IpcError::ReplyPending => RigError::ReplyPending,
        IpcError::SelfCall => RigError::SelfCall,
        IpcError::Cycle => RigError::Cycle,
        IpcError::Waits(WaitsError::InvalidBits) => RigError::InvalidBits,
        IpcError::Waits(WaitsError::InvalidPosition) => RigError::InvalidPosition,
        IpcError::Waits(WaitsError::DuplicateSource) => RigError::DuplicateSource,
        IpcError::Waits(WaitsError::PositionOccupied) => RigError::PositionOccupied,
        IpcError::Scheduler(error) => RigError::Scheduler(error),
        _ => RigError::Excluded,
    }
}
