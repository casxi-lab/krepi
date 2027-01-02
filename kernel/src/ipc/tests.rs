//! The host tests of the module `ipc`, and what they share: a bench with
//! processes of one thread each, the endpoints and capabilities that a test
//! gives them, and the state of the CPU, which calls the entries as their
//! composers do.
//!
//! Feature: krepi.kernel.ipc
//!
//! The expected values come from the contract and from independent models,
//! never from an earlier run. Every test passes its times; none reads a
//! counter. An entry is staged in the write-set buffer, and its write set is
//! then ended with `IpcCopies::finish`: written back when the entry passed and
//! discarded when it failed. The occupation of a slot and the installation of
//! a capability are composed as the creation component does, and the steps of a
//! destruction as the lifecycle component does. The storage of each table is
//! leaked, so that the table lives as long as the test.

extern crate std;

use super::*;
use crate::capabilities::{Found, REVOKE_BATCH, RevokeResult, TeardownResult};
use crate::context::USER_PSTATE;
use crate::ledger::{self, Admitter, Amounts, Class};
use crate::objects::{
    AllocClass, AuditCounts, CapabilityEntry, Counts, FaultPoint, Limits, ObjectOwner, ObjectSlot,
    Pool, ProcessSlot, QuotaItem, QuotaRecord, Slot, SlotState, Storage, WriteKey,
    validate_capacities,
};
use crate::scheduler::{self, Selection};
use crate::waits;
use core::fmt::Debug;
use std::boxed::Box;
use std::string::String;
use std::vec::Vec;

mod calls;
mod compositions;
mod cycles;
mod endings;
mod errors;
mod examples;
mod model;
mod releases;
mod replies;
mod results;
mod revocations;
mod sources;
mod transfers;
mod transitions;
mod waits_results;
mod winners;
mod writes;

/// The capacity of the process, the thread, the endpoint and the notification
/// pools. The root's thread holds one of the thread slots.
const PARTIES: usize = 17;

/// The slots of a capability table.
const SLOTS: usize = 16;

/// The period of the budgets.
const PERIOD: u64 = 1_000_000;

/// The caps of the classes control, interactive and background.
const CAPS: [u64; 3] = [10_000, 850_000, 40_000];

/// The number of the process pool; the thread, the endpoint and the
/// notification pool take the numbers after it.
const FIRST: u64 = 1;

/// The entry point of the threads of the tests, the start of their code range.
const CODE: u64 = 0x10_0000;

/// The top of the stacks of the threads, the end of their stack range.
const STACK: u64 = 0x20_0000;

/// The value of every result register before a result is written.
const UNTOUCHED: u64 = 0x5a5a;

/// The result registers of a thread that has got no result.
const NO_RESULT: [u64; 6] = [UNTOUCHED; 6];

/// The right of the capability of a server to its endpoint.
const RECEIVE: Rights = Rights::RECEIVE;

/// The right of the capability of a client to an endpoint.
const SEND: Rights = Rights::SEND;

/// The rights of a capability to a notification that a call can transfer.
const GIVEN: Rights = Rights(Rights::SIGNAL.0 | Rights::GRANT.0);

/// What a call, a receive or a reply gives.
type Operated = Result<Returned, IpcError>;

/// What `settle` and `reply_deleted` give.
type Settled = Result<SettleResult, IpcError>;

/// What a call or a receive that waits gives.
const BLOCKED: Operated = Ok(Returned::Blocked);

/// The end of a wait whose deadline has passed.
const TIMEOUT: SettleOutcome = SettleOutcome::Timeout;

/// What `settle` and `reply_deleted` give when they end a wait.
const SETTLED: Settled = Ok(SettleResult::Settled);

/// The names of the components that differ between two equal states.
const NOTHING: &str = "";

/// The error of a write set that meets an armed fault-injection point.
const FAULT: Result<(), IpcError> = Err(IpcError::Object(ObjectError::InjectedFault));

/// A thread with the handle through which it calls or receives.
type Holder = (Party, u64);

/// An end of a wait through the entry of a capability: the argument of
/// `settle`, or none for a step of the drain of its endpoint.
type End = fn(EntryRef) -> Option<SettleOutcome>;

/// The ends of a wait but a reply and a refused delivery, each with the result
/// registers that it leaves in the saved context of the thread and whether it
/// makes the thread ready.
const ENDS: [(End, [u64; 6], bool); 4] = [
    (|_| Some(TIMEOUT), code(CODES.timeout), true),
    (|_| Some(SettleOutcome::Cancelled), NO_RESULT, false),
    (
        |entry| Some(SettleOutcome::Revoked(entry)),
        code(CODES.revoked),
        false,
    ),
    (|_| None, code(CODES.peer_closed), true),
];

/// Codes of the outcomes, distinct values of the tests alone.
const CODES: Codes = Codes {
    success: 100,
    timeout: 101,
    peer_closed: 102,
    revoked: 103,
    stale_reference: 104,
    loan_depth: 105,
};

/// What a test chooses of its bench.
struct Setup {
    /// The slots of a capability table.
    slots: usize,
    /// The period and the caps of the budget ledger, in ticks.
    budgets: ledger::Parameters,
    /// The time slice.
    slice: u64,
    /// The ceiling of the threads that the root admits.
    ceiling: Class,
    /// The saved context of every thread at the start.
    context: Context,
}

impl Setup {
    /// A period of 1,000,000 ticks, a time slice of 100,000, the ceiling
    /// interactive and a context that `validate` accepts.
    fn standard() -> Setup {
        let budgets = ledger::Parameters {
            replenish_period: PERIOD,
            control_cap: CAPS[0],
            interactive_cap: CAPS[1],
            background_cap: CAPS[2],
            kernel_margin: 100_000,
        };
        let mut context = Context::new(CODE, STACK);
        context.x = [UNTOUCHED; 31];
        assert_eq!(context.spsr, USER_PSTATE);
        Setup {
            slots: SLOTS,
            budgets,
            slice: 100_000,
            ceiling: Class::Interactive,
            context,
        }
    }
}

/// The state of the kernel that the entries act on, with the copies, the
/// write-set buffer and the audit counters of the CPU.
struct Bench {
    /// The state of the component.
    ipc: Box<Ipc>,
    /// Its copies.
    copies: Box<IpcCopies>,
    /// The wait records.
    waits: Box<Waits>,
    /// Their copies.
    w_copies: Box<WaitCopies>,
    /// The capability tables.
    tables: Box<Tables>,
    /// The scheduler record.
    queues: Box<RunQueues>,
    /// The budget ledger.
    ledger: Box<Ledger>,
    /// The object table.
    table: ObjectTable<'static>,
    /// The write-set buffer.
    buffer: Box<WriteSet>,
    /// The audit counters.
    audit: Audit,
    /// The saved context of each thread, by its slot.
    contexts: Vec<Context>,
    /// The bounds of the EL0 window.
    bounds: Bounds,
    /// The root's thread, which holds every budget and runs only as the party
    /// that `root_party` gives.
    root: ObjectRef,
    /// The current thread.
    current: Option<ObjectRef>,
    /// Whether the composer passes the endpoints as served.
    served: bool,
    /// The ceiling of the threads that the root admits.
    ceiling: Class,
}

impl IpcCopies {
    /// Whether the copies are empty, as between two write sets, for the tests of
    /// the module `dispatch`. Only this test module defines it.
    pub(crate) fn settled(&self) -> bool {
        (self.endpoint_places.len, self.reply_places.len) == (0, 0)
    }
}

impl Ipc {
    /// Every endpoint record and every reply record, for the tests of the module
    /// `dispatch`. Only this test module defines it.
    pub(crate) fn snapshot(&self) -> impl PartialEq + use<> {
        let endpoints: Vec<Endpoint> = self.endpoints.iter().map(|r| r.fields).collect();
        let replies: Vec<Reply> = self.replies.iter().map(|r| r.fields).collect();
        (endpoints, replies)
    }

    /// Whether no thread waits on the endpoint, neither in a receive nor in a
    /// queued call, for the same tests. Only this test module defines it.
    pub(crate) fn is_quiet(&self, endpoint: ObjectRef) -> bool {
        let fields = self.endpoints[endpoint.slot as usize].fields;
        (fields.first, fields.last, fields.receiver) == (None, None, None)
    }
}

/// A leaked slice of `len` copies of `value`.
fn leaked<T: Clone>(value: T, len: usize) -> &'static mut [T] {
    Box::leak(std::vec![value; len].into_boxed_slice())
}

impl Bench {
    /// The state after boot at the epoch 0 of the standard setup.
    fn new() -> Bench {
        Bench::of(Setup::standard())
    }

    /// The same state with `slots` slots in each capability table.
    fn with_slots(slots: usize) -> Bench {
        Bench::of(Setup {
            slots,
            ..Setup::standard()
        })
    }

    /// The state after boot at the epoch 0 of the setup.
    fn of(setup: Setup) -> Bench {
        let (n, m, slots) = (PARTIES as u32, setup.slots as u32, setup.slots);
        let fields: [u32; 12] = [n, n, n, n, 1, m, 1, 0, 0, 0, 0, 0];
        let bytes: Vec<u8> = fields.iter().flat_map(|f| f.to_le_bytes()).collect();
        let capacities = validate_capacities(&bytes, u64::MAX, 1, 1, 0).expect("the record");
        let entries = CapabilityEntry { words: [0; 92] };
        let entries = leaked(entries, PARTIES * slots);
        let tables = Tables::new(capacities, entries).expect("the tables");
        let storage = Storage {
            processes: leaked(ProcessSlot::UNWRITTEN, PARTIES),
            threads: leaked(ObjectSlot::UNWRITTEN, PARTIES),
            endpoints: leaked(ObjectSlot::UNWRITTEN, PARTIES),
            notifications: leaked(ObjectSlot::UNWRITTEN, PARTIES),
            device_grants: leaked(ObjectSlot::UNWRITTEN, 1),
            capability_tables: entries,
        };
        let none = AuditCounts {
            occupied: 0,
            released: 0,
        };
        let ledger = Ledger::new(setup.budgets, 1_000_000, 0).expect("the ledger");
        let mut bench = Bench {
            ipc: Box::new(Ipc::new()),
            copies: Box::new(IpcCopies::new()),
            waits: Box::new(Waits::new()),
            w_copies: Box::new(WaitCopies::new()),
            tables: Box::new(tables),
            queues: Box::new(RunQueues::new(setup.slice)),
            ledger: Box::new(ledger),
            table: ObjectTable::new(capacities, FIRST, storage).expect("the table"),
            buffer: Box::new(WriteSet::empty()),
            audit: Audit { pools: [none; 6] },
            contexts: std::vec![setup.context; PARTIES],
            bounds: Bounds::new(CODE, 0x1000, STACK - 0x1000, 0x1000).expect("the bounds"),
            root: ObjectRef {
                pool: 0,
                slot: 0,
                generation: 0,
            },
            current: None,
            served: true,
            ceiling: setup.ceiling,
        };
        bench.root = bench.occupy(Pool::Thread, ObjectOwner::Kernel);
        bench.end(true);
        let (class, root) = (Class::Control, bench.root);
        let amounts = amounts(class, 0);
        let (ledger, table, buffer) = (&mut bench.ledger, &bench.table, &mut bench.buffer);
        let kernel = Admitter::Kernel;
        ledger::admit(
            ledger, table, buffer, kernel, root, class, amounts, class, 0,
        )
        .expect("the admission of the root");
        bench.end(true);
        bench
    }

    /// Ends the write set in progress at the point.
    fn finish(&mut self, passed: bool, point: FaultPoint) -> Result<(), IpcError> {
        self.copies.finish(
            &mut self.ipc,
            &mut self.waits,
            &mut self.w_copies,
            &mut self.tables,
            &mut self.queues,
            &mut self.ledger,
            &mut self.table,
            &mut self.buffer,
            &mut self.audit,
            &mut self.contexts,
            &self.bounds,
            &CODES,
            passed,
            point,
        )
    }

    /// Ends the write set in progress without a fault.
    fn end(&mut self, passed: bool) {
        assert_eq!(self.finish(passed, FaultPoint::NONE), Ok(()));
    }

    /// Stages items that the bench changes itself.
    fn stage(&mut self, keys: &[WriteKey]) {
        for &key in keys {
            self.buffer.stage(&self.table, key).expect("room");
        }
    }

    /// The lowest free slot of the pool occupied, on the copies.
    fn occupy(&mut self, pool: Pool, owner: ObjectOwner) -> ObjectRef {
        let number = FIRST + pool as u64;
        let slot = self.table.choose(number, AllocClass::Ordinary);
        let slot = slot.expect("a free slot");
        self.stage(&[WriteKey::Slot(pool, slot), WriteKey::Counts(pool)]);
        let object = (self.table).occupy(&mut self.buffer, number, slot, owner);
        object.expect("an occupation")
    }

    /// A process, on the copies.
    fn process(&mut self) -> ObjectRef {
        let process = self.occupy(Pool::Process, ObjectOwner::Kernel);
        let key = WriteKey::Slot(Pool::Process, process.slot);
        let mut record = self.buffer.record(key).expect("a copy");
        let limits = Limits {
            child_processes: 0,
            endpoints: PARTIES as u64,
            notifications: PARTIES as u64,
            committed_pages: 0,
            loaded_pages: 0,
        };
        record.start_root(limits).expect("a new process");
        self.buffer.set_record(key, record).expect("a copy");
        process
    }

    /// A process with its thread, admitted by the root in the class
    /// interactive with a budget of 50,000 ticks, in the run queue.
    fn party(&mut self) -> Party {
        self.party_of(Class::Interactive, 50_000)
    }

    /// A process with its thread, admitted by the root in the class with the
    /// budget and the ceiling of the bench, in the run queue.
    fn party_of(&mut self, class: Class, budget: u64) -> Party {
        let process = self.process();
        let thread = self.occupy(Pool::Thread, ObjectOwner::Kernel);
        self.end(true);
        let (creator, ceiling) = (Admitter::Creator(self.root), self.ceiling);
        let (ledger, table, buffer) = (&mut self.ledger, &self.table, &mut self.buffer);
        let budget = amounts(class, budget);
        ledger::admit(
            ledger, table, buffer, creator, thread, class, budget, ceiling, 0,
        )
        .expect("a budget");
        let queues = &mut self.queues;
        scheduler::admit(
            queues, ledger, table, buffer, creator, thread, class, ceiling, 0,
        )
        .expect("an admission");
        self.end(true);
        Party { thread, process }
    }

    /// The root's thread with a process, in the run queue of the class
    /// control, so that it runs before every other thread that is ready.
    fn root_party(&mut self) -> Party {
        let (process, thread) = (self.process(), self.root);
        let (kernel, class) = (Admitter::Kernel, Class::Control);
        let (queues, ledger) = (&mut self.queues, &self.ledger);
        let (table, buffer) = (&self.table, &mut self.buffer);
        scheduler::admit(
            queues, ledger, table, buffer, kernel, thread, class, class, 0,
        )
        .expect("an admission");
        self.end(true);
        Party { thread, process }
    }

    /// A server: a party with an endpoint of its process and its handle with
    /// RECEIVE, in the slot 0 of its table.
    fn server(&mut self) -> (Holder, ObjectRef) {
        let server = self.party();
        let endpoint = self.endpoint(server);
        let receive = self.grant(server, 0, ObjectKind::Endpoint, endpoint, RECEIVE);
        ((server, receive), endpoint)
    }

    /// A client of the endpoint: a party with a handle with SEND and the badge,
    /// in the slot 1 of its table.
    fn client(&mut self, endpoint: ObjectRef, badge: u64) -> Holder {
        let client = self.party();
        (client, self.badged(client, 1, endpoint, badge))
    }

    /// `N` processes.
    fn parties<const N: usize>(&mut self) -> [Party; N] {
        [(); N].map(|()| self.party())
    }

    /// An endpoint or a notification of the owner, charged to it, on the
    /// copies.
    fn object(&mut self, owner: Party, pool: Pool, item: QuotaItem) -> ObjectRef {
        let object = self.occupy(pool, ObjectOwner::Process(owner.process));
        let key = WriteKey::Slot(Pool::Process, owner.process.slot);
        self.stage(&[key]);
        let mut record = self.buffer.record(key).expect("a copy");
        let charged = record.charge(item, 1, AllocClass::Ordinary);
        charged.expect("the quota of the owner");
        self.buffer.set_record(key, record).expect("a copy");
        object
    }

    /// An endpoint of the process of `bound`, bound to its thread.
    fn endpoint(&mut self, bound: Party) -> ObjectRef {
        self.endpoint_of(bound, bound)
    }

    /// An endpoint of the process of `owner`, bound to the thread of `bound`.
    fn endpoint_of(&mut self, owner: Party, bound: Party) -> ObjectRef {
        let endpoint = self.object(owner, Pool::Endpoint, QuotaItem::Endpoints);
        let (copies, table) = (&mut self.copies, &mut self.table);
        let created = init_endpoint(copies, table, &mut self.buffer, endpoint, bound.thread);
        assert_eq!(created, Ok(()));
        self.end(true);
        endpoint
    }

    /// A notification of the owner.
    fn notification(&mut self, owner: Party) -> ObjectRef {
        let object = self.object(owner, Pool::Notification, QuotaItem::Notifications);
        self.end(true);
        object
    }

    /// A notification of `party` with a capability with SIGNAL and GRANT in the
    /// slot of its table, and its handle.
    fn signal(&mut self, party: Party, slot: u64) -> (ObjectRef, u64) {
        let signal = self.notification(party);
        let handle = self.grant(party, slot, ObjectKind::Notification, signal, GIVEN);
        (signal, handle)
    }

    /// The release of the object, also while capabilities name it, credited to
    /// the process that owns it.
    fn release(&mut self, object: ObjectRef, kind: ObjectKind) {
        let (pool, item) = match kind {
            ObjectKind::Endpoint => (Pool::Endpoint, QuotaItem::Endpoints),
            ObjectKind::Notification => (Pool::Notification, QuotaItem::Notifications),
            ObjectKind::Thread => (Pool::Thread, QuotaItem::ChildProcesses),
            _ => (Pool::Process, QuotaItem::ChildProcesses),
        };
        self.stage(&[WriteKey::Slot(pool, object.slot), WriteKey::Counts(pool)]);
        let slot = self.buffer.slot(pool, object.slot).expect("a slot");
        let released = (self.table).release(&mut self.buffer, object, kind);
        released.expect("a release");
        if let SlotState::Allocated(ObjectOwner::Process(owner)) = slot.state {
            let key = WriteKey::Slot(Pool::Process, owner.slot);
            self.stage(&[key]);
            let mut record = self.buffer.record(key).expect("a copy");
            let credited = record.credit(item, 1, AllocClass::Ordinary);
            credited.expect("the usage of the owner");
            self.buffer.set_record(key, record).expect("a copy");
        }
        self.end(true);
    }

    /// A reservation of the capability of `from` in the slot of the table of
    /// `to`, with the rights and the mode.
    fn reserve(
        &mut self,
        from: Holder,
        to: Party,
        slot: u64,
        rights: Rights,
        mode: TransferMode,
    ) -> EntryRef {
        let (table, buffer, source) = (&self.table, &mut self.buffer, Handle(from.1));
        let (sender, receiver, rights) = (from.0.process, to.process, rights.0 as u64);
        let reserved =
            (self.tables).reserve(table, buffer, sender, source, rights, mode, receiver, slot);
        self.end(true);
        reserved.expect("a reservation")
    }

    /// The first call of a revocation of the descendants of a capability of
    /// `party`, which marks it.
    fn mark(&mut self, party: Party, capability: u64) {
        let (table, buffer, process) = (&self.table, &mut self.buffer, party.process);
        let revoked = (self.tables).revoke(table, buffer, process, Handle(capability));
        assert_eq!(revoked, Ok(RevokeResult::Again));
        self.end(true);
    }

    /// Changes the words of an entry of the table of `party` as no entry of the
    /// capabilities component does.
    fn forge(&mut self, party: Party, slot: u64, change: impl FnOnce(&mut [u64; 92])) {
        let (process, slot) = (party.process.slot, slot as u32);
        self.stage(&[WriteKey::Entry(process, slot)]);
        let mut entry = self.buffer.entry(process, slot).expect("a copy");
        change(&mut entry.words);
        let forged = self.buffer.set_entry(process, slot, entry);
        forged.expect("a copy");
        self.end(true);
    }

    /// Gives the reply record of `thread` the generation, as no entry does.
    fn set_replies(&mut self, thread: ObjectRef, generation: u64) {
        let fields = &mut self.ipc.replies[thread.slot as usize].fields;
        (fields.thread, fields.generation) = (thread, generation);
    }

    /// The first part of the destruction of `party`: in one write set, its wait
    /// ends with the kill, and its thread leaves the scheduler.
    fn kill(&mut self, party: Party, now: u64) -> Settled {
        let settled = self.stage_settle(party.thread, SettleOutcome::Cancelled, now);
        let (queues, ledger) = (&mut self.queues, &mut self.ledger);
        let (table, buffer) = (&self.table, &mut self.buffer);
        let removed = scheduler::remove(queues, ledger, table, buffer, party.thread, now);
        removed.expect("a thread of the scheduler");
        self.end(true);
        if self.current == Some(party.thread) {
            self.current = None;
        }
        settled
    }

    /// The deletion of a reply capability of `party` by `close`, with
    /// `reply_deleted` in the same write set.
    fn close_reply(&mut self, party: Party, reply: u64, now: u64) -> SettleResult {
        let (caller, generation) = self.answers(party, reply);
        let (table, buffer, process) = (&self.table, &mut self.buffer, party.process);
        let closed = (self.tables).close(table, buffer, process, Handle(reply));
        assert_eq!(closed, Ok(()));
        let ended = self.stage_deleted(caller, generation, now);
        self.end(true);
        ended.expect("a wait")
    }

    /// The teardown of the table of `party`, each step with `reply_deleted` for
    /// each reply capability that it deletes. It gives what those gave.
    fn teardown(&mut self, party: Party, now: u64) -> Vec<SettleResult> {
        let (mut ends, mut next) = (Vec::new(), Some(0));
        while let Some(slot) = next {
            let (given, after) = self.teardown_step(party, slot, now);
            ends.extend(given);
            next = after;
        }
        ends
    }

    /// One step of that teardown from the slot on, with what each
    /// `reply_deleted` gave and the slot of the next step, or none.
    fn teardown_step(
        &mut self,
        party: Party,
        next: u64,
        now: u64,
    ) -> (Vec<SettleResult>, Option<u64>) {
        let step = self.stage_teardown(party, next, now);
        self.end(true);
        step
    }

    /// The same, on the copies. A step of a revocation ends the pauses at the
    /// capabilities that it removes instead.
    fn stage_teardown(
        &mut self,
        party: Party,
        next: u64,
        now: u64,
    ) -> (Vec<SettleResult>, Option<u64>) {
        let (table, buffer, process) = (&self.table, &mut self.buffer, party.process);
        let removals = (self.tables).teardown_removals(table, buffer, process, next);
        let step = (self.tables).teardown_step(table, buffer, process, next);
        let mut ends = Vec::new();
        for removal in removals.places.into_iter().flatten() {
            if removals.target.generation != 0 {
                let (waits, copies) = (&self.waits, &mut self.w_copies);
                // The root has a thread without a process, so the slots differ.
                let mut threads = (0..PARTIES as u32)
                    .filter_map(|slot| Some(self.table.occupant(Pool::Thread, slot)?.reference));
                let paused = |thread: &_| waits.limits(copies, *thread).1 == Some(removal.entry);
                let Some(thread) = threads.find(paused) else {
                    continue;
                };
                let (table, buffer) = (&mut self.table, &mut self.buffer);
                let given = waits::unpause(waits, copies, table, buffer, thread, removal.entry);
                self.wake(given.expect("a live thread"), now);
            } else if removal.kind == ObjectKind::Reply {
                let ended = self.stage_deleted(removal.object, removal.badge, now);
                ends.push(ended.expect("a wait"));
            }
        }
        match step.expect("a step") {
            TeardownResult::Next(slot) => (ends, Some(slot)),
            TeardownResult::Complete => (ends, None),
        }
    }

    /// The last part of the destruction of `party`, whose table is empty: its
    /// budget returns to the root, and its two slots are released.
    fn reap(&mut self, party: Party, now: u64) {
        let (ledger, table, buffer) = (&mut self.ledger, &self.table, &mut self.buffer);
        let released = ledger::release(ledger, table, buffer, self.root, party.thread, now);
        assert_eq!(released, Ok(()));
        self.end(true);
        self.release(party.thread, ObjectKind::Thread);
        self.release(party.process, ObjectKind::Process);
    }

    /// The handle of a capability of the kind without a source in the slot of
    /// the table of `party`.
    fn grant(
        &mut self,
        party: Party,
        slot: u64,
        kind: ObjectKind,
        object: ObjectRef,
        rights: Rights,
    ) -> u64 {
        let (table, buffer, process) = (&self.table, &mut self.buffer, party.process);
        let rights = rights.0 as u64;
        let handle = (self.tables).install(table, buffer, process, slot, kind, object, rights, 0);
        self.end(true);
        handle.expect("a capability").0
    }

    /// The handle of a capability of `party` to the endpoint, with SEND and the
    /// badge, in the slot of its table: a child of one in the slot before it.
    fn badged(&mut self, party: Party, slot: u64, endpoint: ObjectRef, badge: u64) -> u64 {
        let rights = Rights(SEND.0 | Rights::GRANT.0);
        let source = self.grant(party, slot - 1, ObjectKind::Endpoint, endpoint, rights);
        self.derive((party, source), slot, SEND, badge)
    }

    /// The handle of a child, with the rights and the badge, of the capability
    /// of `source` in the slot of the same table.
    fn derive(&mut self, source: Holder, slot: u64, rights: Rights, badge: u64) -> u64 {
        let (table, buffer, process) = (&self.table, &mut self.buffer, source.0.process);
        let (source, rights) = (Handle(source.1), rights.0 as u64);
        let child = (self.tables).derive(table, buffer, process, source, rights, slot, badge);
        self.end(true);
        child.expect("a derivation").0
    }

    /// The thread that the CPU runs next at `now`, after a yield of the current
    /// one, or none when it is idle.
    fn next(&mut self, now: u64) -> Option<ObjectRef> {
        let (queues, ledger) = (&mut self.queues, &mut self.ledger);
        let (table, buffer) = (&self.table, &mut self.buffer);
        if self.current.is_some() {
            scheduler::yield_now(queues, ledger, table, buffer, now).expect("a dispatch");
        }
        let chosen = scheduler::choose(queues, ledger, table, buffer, now, None);
        self.current = match chosen.expect("no dispatch") {
            Selection::Thread(thread, _) => Some(thread),
            Selection::Idle(_) => None,
        };
        self.end(true);
        self.current
    }

    /// Makes the thread of `party` the current one at `now`: a thread that is
    /// not ready never runs, and the test fails.
    fn run(&mut self, party: Party, now: u64) {
        let mut threads = 0;
        while self.current != Some(party.thread) {
            assert!(threads <= PARTIES, "{party:?} is not ready");
            self.next(now);
            threads += 1;
        }
    }

    /// Whether the thread of `party` is ready or runs: only such a thread is
    /// requeued.
    fn is_ready(&mut self, party: Party) -> bool {
        let (queues, ledger) = (&mut self.queues, &mut self.ledger);
        let (table, buffer) = (&self.table, &mut self.buffer);
        let requeued = scheduler::requeue(queues, ledger, table, buffer, party.thread, 0);
        self.end(false);
        requeued.is_ok()
    }

    /// Ends the write set of an operation of the current thread, and notes that
    /// the thread blocks when the operation does.
    fn returned(&mut self, result: Operated) -> Operated {
        self.end(result.is_ok());
        if result == BLOCKED {
            self.current = None;
        }
        result
    }

    /// `call` by the thread of `caller` through its handle, on the copies. The
    /// thread runs first, as in every operation of a thread.
    fn stage_call(
        &mut self,
        caller: Holder,
        message: [u64; 2],
        deadline: u64,
        transfer: Option<Transfer>,
        now: u64,
    ) -> Operated {
        self.run(caller.0, now);
        let (caller, endpoint, served) = (caller.0, caller.1, self.served);
        let (ipc, copies, waits) = (&self.ipc, &mut self.copies, &self.waits);
        let (w_copies, tables) = (&mut self.w_copies, &mut self.tables);
        let (queues, ledger) = (&mut self.queues, &mut self.ledger);
        let (table, buffer) = (&mut self.table, &mut self.buffer);
        call(
            ipc, copies, waits, w_copies, tables, queues, ledger, table, buffer, caller, endpoint,
            message, deadline, transfer, served, now,
        )
    }

    /// `call` by the thread of `caller` in a write set of its own.
    fn call(
        &mut self,
        caller: Holder,
        message: [u64; 2],
        deadline: u64,
        transfer: Option<Transfer>,
        now: u64,
    ) -> Operated {
        let result = self.stage_call(caller, message, deadline, transfer, now);
        self.returned(result)
    }

    /// `receive` by the thread of `server` through its handle with the reply
    /// slot and the transfer slot: its last write set is on the copies.
    fn stage_receive(
        &mut self,
        server: Holder,
        deadline: u64,
        [reply, transfer]: [u64; 2],
        now: u64,
    ) -> Operated {
        self.run(server.0, now);
        let (receiver, endpoint, served) = (server.0, server.1, self.served);
        let (ipc, copies, waits) = (&mut self.ipc, &mut self.copies, &mut self.waits);
        let (w_copies, tables) = (&mut self.w_copies, &mut self.tables);
        let (queues, ledger) = (&mut self.queues, &mut self.ledger);
        let (table, buffer) = (&mut self.table, &mut self.buffer);
        let (audit, contexts, bounds) = (&mut self.audit, &mut self.contexts, &self.bounds);
        receive(
            ipc, copies, waits, w_copies, tables, queues, ledger, table, buffer, audit, contexts,
            bounds, &CODES, receiver, endpoint, deadline, reply, transfer, served, now,
        )
    }

    /// `receive` by the thread of `server`, written back.
    fn receive(&mut self, server: Holder, deadline: u64, slots: [u64; 2], now: u64) -> Operated {
        let result = self.stage_receive(server, deadline, slots, now);
        self.returned(result)
    }

    /// `reply` by the thread of `server` with a handle of its table, on the
    /// copies.
    fn stage_reply(&mut self, server: Party, handle: u64, message: [u64; 2], now: u64) -> Operated {
        self.run(server, now);
        let (ipc, copies, waits) = (&self.ipc, &mut self.copies, &self.waits);
        let (w_copies, tables) = (&mut self.w_copies, &mut self.tables);
        let (queues, ledger) = (&mut self.queues, &mut self.ledger);
        let (table, buffer) = (&mut self.table, &mut self.buffer);
        reply(
            ipc, copies, waits, w_copies, tables, queues, ledger, table, buffer, server, handle,
            message, now,
        )
    }

    /// `reply` by the thread of `server` in a write set of its own.
    fn reply(&mut self, server: Party, handle: u64, message: [u64; 2], now: u64) -> Operated {
        let result = self.stage_reply(server, handle, message, now);
        self.returned(result)
    }

    /// `settle`, on the copies.
    fn stage_settle(&mut self, thread: ObjectRef, outcome: SettleOutcome, now: u64) -> Settled {
        let (ipc, copies, waits) = (&self.ipc, &mut self.copies, &self.waits);
        let (w_copies, queues) = (&mut self.w_copies, &mut self.queues);
        let (ledger, table, buffer) = (&mut self.ledger, &mut self.table, &mut self.buffer);
        settle(
            ipc, copies, waits, w_copies, queues, ledger, table, buffer, thread, outcome, now,
        )
    }

    /// `settle` in a write set of its own.
    fn settle(&mut self, thread: ObjectRef, outcome: SettleOutcome, now: u64) -> Settled {
        let result = self.stage_settle(thread, outcome, now);
        self.end(result.is_ok());
        result
    }

    /// `reply_deleted`, on the copies.
    fn stage_deleted(&mut self, caller: ObjectRef, generation: u64, now: u64) -> Settled {
        let (ipc, copies, waits) = (&self.ipc, &mut self.copies, &self.waits);
        let (w_copies, queues) = (&mut self.w_copies, &mut self.queues);
        let (ledger, table, buffer) = (&mut self.ledger, &mut self.table, &mut self.buffer);
        reply_deleted(
            ipc, copies, waits, w_copies, queues, ledger, table, buffer, caller, generation, now,
        )
    }

    /// `reply_deleted` in a write set of its own.
    fn reply_deleted(&mut self, caller: ObjectRef, generation: u64, now: u64) -> Settled {
        let result = self.stage_deleted(caller, generation, now);
        self.end(result.is_ok());
        result
    }

    /// `drain_step`, on the copies.
    fn stage_drain(&mut self, endpoint: ObjectRef, now: u64) -> Result<DrainResult, IpcError> {
        let (ipc, copies, waits) = (&self.ipc, &mut self.copies, &self.waits);
        let (w_copies, queues) = (&mut self.w_copies, &mut self.queues);
        let (ledger, table, buffer) = (&mut self.ledger, &mut self.table, &mut self.buffer);
        drain_step(
            ipc, copies, waits, w_copies, queues, ledger, table, buffer, endpoint, now,
        )
    }

    /// `drain_step` in a write set of its own.
    fn drain_step(&mut self, endpoint: ObjectRef, now: u64) -> Result<DrainResult, IpcError> {
        let result = self.stage_drain(endpoint, now);
        self.end(result.is_ok());
        result
    }

    /// The end of the wait of `holder`, through its capability with the rights
    /// to an endpoint on which no wait comes before it in a drain.
    fn end_wait(&mut self, end: End, holder: Holder, rights: Rights, now: u64) {
        let found = self.found(holder, rights);
        match end(found.entry) {
            Some(outcome) => assert_eq!(self.settle(holder.0.thread, outcome, now), SETTLED),
            None => assert_eq!(self.drain_step(found.object, now), Ok(DrainResult::More)),
        }
    }

    /// `has_call`.
    fn has_call(&self, endpoint: ObjectRef) -> Result<bool, IpcError> {
        has_call(&self.ipc, &self.copies, &self.table, endpoint)
    }

    /// `check_receiver`.
    fn check_receiver(&self, endpoint: ObjectRef, thread: ObjectRef) -> Result<(), IpcError> {
        check_receiver(&self.ipc, &self.copies, &self.table, endpoint, thread)
    }

    /// The lookup of the handle of `holder`.
    fn lookup(
        &self,
        holder: Holder,
        kind: ObjectKind,
        rights: Rights,
    ) -> Result<Found, CapabilityError> {
        let (process, handle) = (holder.0.process, Handle(holder.1));
        (self.tables).lookup(&self.table, process, handle, kind, rights)
    }

    /// The capability of `holder` to an endpoint, with the rights.
    fn found(&self, holder: Holder, rights: Rights) -> Found {
        let found = self.lookup(holder, ObjectKind::Endpoint, rights);
        found.expect("an endpoint capability")
    }

    /// The caller and the generation of a reply capability of `party`.
    fn answers(&self, party: Party, reply: u64) -> (ObjectRef, u64) {
        let found = self.lookup((party, reply), ObjectKind::Reply, Rights::REPLY);
        let found = found.expect("a reply capability");
        (found.object, found.badge)
    }

    /// The owner of the context on which the thread of `party` runs.
    fn context_owner(&self, party: Party) -> ObjectRef {
        let available = ledger::available(&self.ledger, &self.table, party.thread, 0);
        available.expect("a live thread").owner
    }

    /// The generation of the reply record of `party` when nothing else of a
    /// call, a receive or a served call is left in it, and none otherwise.
    fn idle(&self, party: Party) -> Option<u64> {
        let record = copies::reply_of(&self.ipc, &self.copies, party.thread);
        let generation = record.generation;
        let idle = Reply {
            thread: party.thread,
            generation,
            call: CallState::None,
            badge: 0,
            message: [0; MESSAGE_WORDS],
            transfer: None,
            receive: None,
            serving: None,
        };
        (record == idle).then_some(generation)
    }

    /// The result registers of the saved context of the thread of `party`.
    fn registers(&self, party: Party) -> [u64; 6] {
        let context = &self.contexts[party.thread.slot as usize];
        assert!(context.x[6..].iter().all(|x| *x == UNTOUCHED));
        core::array::from_fn(|x| context.x[x])
    }

    /// The delivery of a call of `caller` to `server` with the words and the
    /// transfer, into the two slots: taken from the queue when `queued`, and
    /// at once to the receiver that waits otherwise. It gives the results of
    /// the receive.
    fn deliver(
        &mut self,
        queued: bool,
        caller: Holder,
        server: Holder,
        message: [u64; 2],
        transfer: Option<Transfer>,
        slots: [u64; 2],
        now: u64,
    ) -> [u64; 6] {
        if !queued {
            assert_eq!(self.receive(server, 0, slots, now), BLOCKED);
        }
        assert_eq!(self.call(caller, message, 0, transfer, now), BLOCKED);
        if !queued {
            return self.registers(server.0);
        }
        match self.receive(server, 0, slots, now) {
            Ok(Returned::Results(Outcome::Success(v))) => {
                [CODES.success, v[0], v[1], v[2], v[3], v[4]]
            }
            other => panic!("{other:?}"),
        }
    }

    /// The threads of `loans` delivered calls, each made by the thread that
    /// serves the one before it: the last runs on the context of the first, and
    /// each has its handle with SEND in the slot 1 and its reply capability in
    /// the slot 2. The first call has the deadline.
    fn chain(&mut self, loans: usize, deadline: u64, now: u64) -> Vec<Party> {
        let mut threads = std::vec![self.party()];
        for at in 0..loans {
            let (server, _) = self.server();
            let deadline = if at == 0 { deadline } else { 0 };
            self.lend_to(threads[at], server, deadline, now);
            threads.push(server.0);
        }
        threads
    }

    /// A call of `caller` until the deadline that is delivered at once to
    /// `server`, through a new handle in the slot 1.
    fn lend_to(&mut self, caller: Party, server: Holder, deadline: u64, now: u64) {
        let endpoint = self.found(server, RECEIVE).object;
        let send = self.grant(caller, 1, ObjectKind::Endpoint, endpoint, SEND);
        assert_eq!(self.receive(server, 0, [2, 3], now), BLOCKED);
        let called = self.call((caller, send), [0, 0], deadline, None, now);
        assert_eq!(called, BLOCKED);
        assert_eq!(self.registers(server.0)[0], CODES.success);
    }

    /// Everything that the kernel keeps and everything that the copies hold.
    fn state(
        &self,
    ) -> State<impl PartialEq + use<>, impl PartialEq + use<>, impl PartialEq + use<>> {
        let mut buffer = Box::new(WriteSet::empty());
        let (mut slots, mut counts, mut named) = (Vec::new(), Vec::new(), Vec::new());
        for pool in [
            Pool::Process,
            Pool::Thread,
            Pool::Endpoint,
            Pool::Notification,
        ] {
            counts.push(self.table.counts(pool));
            for slot in 0..PARTIES as u32 {
                let staged = buffer.stage(&self.table, WriteKey::Slot(pool, slot));
                staged.expect("room");
                slots.push(buffer.slot(pool, slot));
                named.push(self.table.capability_count(pool, slot));
            }
            buffer.discard();
        }
        let staged = buffer.stage(&self.table, WriteKey::Kernel);
        staged.expect("room");
        let (ipc, copies) = (&self.ipc, &self.copies);
        let ends = |records: &[EndpointRecord]| records.iter().map(|r| r.fields).collect();
        let calls = |records: &[ReplyRecord]| records.iter().map(|r| r.fields).collect();
        let place = |places: &Places| (places.index.to_vec(), places.slots[..places.len].to_vec());
        let (endpoints, replies) = (&copies.endpoint_places, &copies.reply_places);
        State {
            objects: (slots, counts, buffer.record(WriteKey::Kernel), self.audit),
            entries: self.table.entries().to_vec(),
            counts: named,
            ipc: (ends(&ipc.endpoints), calls(&ipc.replies)),
            copies: (
                ends(&copies.endpoints[..endpoints.len]),
                calls(&copies.replies[..replies.len]),
            ),
            places: [place(endpoints), place(replies)],
            waits: self.waits.snapshot(&self.w_copies),
            ledger: self.ledger.snapshot(),
            scheduler: self.queues.snapshot(),
            contexts: self.contexts.iter().map(saved).collect(),
        }
    }

    /// Checks that `entry` gives `expected` and changes nothing: every field is
    /// as before when it returns, and also after a write-back, so it has left
    /// nothing in the buffer.
    fn keeps<T: Debug + PartialEq>(
        &mut self,
        expected: Result<T, IpcError>,
        entry: impl FnOnce(&mut Bench) -> Result<T, IpcError>,
    ) {
        let before = self.state();
        let given = entry(self);
        assert_eq!(self.state().changed(&before), NOTHING, "{given:?}");
        self.end(true);
        assert_eq!(self.state().changed(&before), NOTHING, "{given:?}");
        assert_eq!(given, expected);
    }

    /// The items of the write set in progress, which it discards.
    fn items(&mut self) -> usize {
        let mut room = 0;
        while (self.buffer.stage(&self.table, WriteKey::Other(room))).is_ok() {
            room += 1;
        }
        self.end(false);
        STAGE - room as usize
    }
}

/// The records of endpoints and of threads that a table of the component or
/// its copies hold.
type Records = (Vec<Endpoint>, Vec<Reply>);

/// The registers of a saved context: `x`; `sp`, `elr`, `spsr`, `tpidr` and
/// `tpidrro`; `q`; `fpcr` and `fpsr`.
type Registers = ([u64; 31], [u64; 5], [u128; 32], [u64; 2]);

/// The registers of a saved context.
fn saved(context: &Context) -> Registers {
    let c = context;
    let system = [c.sp, c.elr, c.spsr, c.tpidr, c.tpidrro];
    (c.x, system, c.q, [c.fpcr, c.fpsr])
}

/// Every field of the state of the kernel and of the copies, by component,
/// which tests compare.
struct State<W, L, Q> {
    /// The object slots with the quota records, the counts of the pools, the
    /// record of the kernel domain and the audit counters.
    objects: (Vec<Option<Slot>>, Vec<Counts>, Option<QuotaRecord>, Audit),
    /// The entries of the capability tables.
    entries: Vec<CapabilityEntry>,
    /// The counts of the capabilities of each object slot.
    counts: Vec<Option<u64>>,
    /// The records of this component.
    ipc: Records,
    /// Their copies.
    copies: Records,
    /// The index and the slot numbers of the copies.
    places: [(Vec<u8>, Vec<u32>); 2],
    /// The wait records and their copies.
    waits: W,
    /// The budget ledger and its copies.
    ledger: L,
    /// The scheduler record and its copies.
    scheduler: Q,
    /// The saved contexts.
    contexts: Vec<Registers>,
}

impl<W: PartialEq, L: PartialEq, Q: PartialEq> State<W, L, Q> {
    /// The names of the components in which the state differs from `before`.
    fn changed(&self, before: &State<W, L, Q>) -> String {
        let copies = self.copies == before.copies && self.places == before.places;
        let same = [
            ("objects", self.objects == before.objects),
            ("entries", self.entries == before.entries),
            ("counts", self.counts == before.counts),
            ("ipc", self.ipc == before.ipc),
            ("copies", copies),
            ("waits", self.waits == before.waits),
            ("ledger", self.ledger == before.ledger),
            ("scheduler", self.scheduler == before.scheduler),
            ("contexts", self.contexts == before.contexts),
        ];
        let changed = same.iter().filter(|part| !part.1).map(|part| part.0);
        changed.collect::<Vec<_>>().join(" ")
    }
}

/// A client with the badge 5 and a server with its endpoint.
fn pair() -> (Bench, Holder, Holder, ObjectRef) {
    let mut bench = Bench::new();
    let (server, endpoint) = bench.server();
    let client = bench.client(endpoint, 5);
    (bench, client, server, endpoint)
}

/// The transfer of the source with the right SIGNAL alone.
fn signal(source: u64, mode: TransferMode) -> Option<Transfer> {
    let rights = Rights::SIGNAL.0 as u64;
    Some(Transfer {
        source,
        rights,
        mode,
    })
}

/// The result registers of an outcome without values.
const fn code(code: u64) -> [u64; 6] {
    [code, 0, 0, 0, 0, 0]
}

/// The amount of one class.
fn amounts(class: Class, amount: u64) -> Amounts {
    let of = |other| if other == class { amount } else { 0 };
    Amounts {
        control: of(Class::Control),
        interactive: of(Class::Interactive),
        background: of(Class::Background),
    }
}

/// The handle of a slot at a generation.
const fn handle(slot: u64, generation: u64) -> u64 {
    (generation << 16) | slot
}
