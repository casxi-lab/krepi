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
//! a capability are composed as the creation component does. The storage of
//! each table is leaked, so that the table lives as long as the test.

extern crate std;

use super::*;
use crate::capabilities::Found;
use crate::context::USER_PSTATE;
use crate::ledger::{self, Admitter, Amounts, Class};
use crate::objects::{
    AllocClass, AuditCounts, CapabilityEntry, FaultPoint, Limits, ObjectOwner, ObjectSlot, Pool,
    ProcessSlot, QuotaItem, Storage, WriteKey, validate_capacities,
};
use crate::scheduler::{self, Selection};
use std::boxed::Box;
use std::vec::Vec;

mod entries;

/// The processes of the table of the tests, each with one thread, and its
/// endpoints and notifications.
const PARTIES: usize = 16;

/// The slots of a capability table.
const SLOTS: usize = 16;

/// The number of the process pool; the thread, the endpoint and the
/// notification pool take the numbers after it.
const FIRST: u64 = 1;

/// The entry point of the threads of the tests, the start of their code range.
const CODE: u64 = 0x10_0000;

/// The top of the stacks of the threads, the end of their stack range.
const STACK: u64 = 0x20_0000;

/// The value of every result register before a result is written.
const UNTOUCHED: u64 = 0x5a5a;

/// Codes of the outcomes, distinct values of the tests alone.
const CODES: Codes = Codes {
    success: 100,
    timeout: 101,
    peer_closed: 102,
    revoked: 103,
    stale_reference: 104,
    loan_depth: 105,
};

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
    /// The root's thread, which holds every budget and never runs.
    root: ObjectRef,
    /// The current thread.
    current: Option<ObjectRef>,
    /// Whether the composer passes the endpoints as served.
    served: bool,
}

/// A leaked slice of `len` copies of `value`.
fn leaked<T: Clone>(value: T, len: usize) -> &'static mut [T] {
    Box::leak(std::vec![value; len].into_boxed_slice())
}

impl Bench {
    /// The state after boot at the epoch 0, with a period of 1,000,000 ticks
    /// and a time slice of 100,000.
    fn new() -> Bench {
        let (n, threads, slots) = (PARTIES as u32, PARTIES as u32 + 1, SLOTS as u32);
        let fields: [u32; 12] = [n, threads, n, n, 1, slots, 1, 0, 0, 0, 0, 0];
        let bytes: Vec<u8> = fields.iter().flat_map(|f| f.to_le_bytes()).collect();
        let capacities = validate_capacities(&bytes, u64::MAX, 1, 1, 0).expect("the record");
        let entries = CapabilityEntry { words: [0; 92] };
        let entries = leaked(entries, PARTIES * SLOTS);
        let tables = Tables::new(capacities, entries).expect("the tables");
        let storage = Storage {
            processes: leaked(ProcessSlot::UNWRITTEN, PARTIES),
            threads: leaked(ObjectSlot::UNWRITTEN, PARTIES + 1),
            endpoints: leaked(ObjectSlot::UNWRITTEN, PARTIES),
            notifications: leaked(ObjectSlot::UNWRITTEN, PARTIES),
            device_grants: leaked(ObjectSlot::UNWRITTEN, 1),
            capability_tables: entries,
        };
        let budgets = ledger::Parameters {
            replenish_period: 1_000_000,
            control_cap: 0,
            interactive_cap: 900_000,
            background_cap: 0,
            kernel_margin: 100_000,
        };
        let none = AuditCounts {
            occupied: 0,
            released: 0,
        };
        let mut context = Context::new(CODE, STACK);
        context.x = [UNTOUCHED; 31];
        assert_eq!(context.spsr, USER_PSTATE);
        let mut bench = Bench {
            ipc: Box::new(Ipc::new()),
            copies: Box::new(IpcCopies::new()),
            waits: Box::new(Waits::new()),
            w_copies: Box::new(WaitCopies::new()),
            tables: Box::new(tables),
            queues: Box::new(RunQueues::new(100_000)),
            ledger: Box::new(Ledger::new(budgets, 1_000_000, 0).expect("the ledger")),
            table: ObjectTable::new(capacities, FIRST, storage).expect("the table"),
            buffer: Box::new(WriteSet::empty()),
            audit: Audit { pools: [none; 6] },
            contexts: std::vec![context; PARTIES + 1],
            bounds: Bounds::new(CODE, 0x1000, STACK - 0x1000, 0x1000).expect("the bounds"),
            root: ObjectRef {
                pool: 0,
                slot: 0,
                generation: 0,
            },
            current: None,
            served: true,
        };
        bench.root = bench.occupy(Pool::Thread, ObjectOwner::Kernel);
        bench.end(true);
        let (class, root) = (Class::Control, bench.root);
        let amounts = interactive(0);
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

    /// A process with its thread, admitted by the root in the class
    /// interactive with a budget of 50,000 ticks, in the run queue.
    fn party(&mut self) -> Party {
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
        let thread = self.occupy(Pool::Thread, ObjectOwner::Kernel);
        self.end(true);
        let (creator, class) = (Admitter::Creator(self.root), Class::Interactive);
        let (ledger, table, buffer) = (&mut self.ledger, &self.table, &mut self.buffer);
        let budget = interactive(50_000);
        ledger::admit(
            ledger, table, buffer, creator, thread, class, budget, class, 0,
        )
        .expect("a budget");
        let queues = &mut self.queues;
        scheduler::admit(
            queues, ledger, table, buffer, creator, thread, class, class, 0,
        )
        .expect("an admission");
        self.end(true);
        Party { thread, process }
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
        let endpoint = self.object(bound, Pool::Endpoint, QuotaItem::Endpoints);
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

    /// The release of a notification while capabilities name it.
    fn release(&mut self, notification: ObjectRef) {
        let slot = WriteKey::Slot(Pool::Notification, notification.slot);
        self.stage(&[slot, WriteKey::Counts(Pool::Notification)]);
        let kind = ObjectKind::Notification;
        let released = (self.table).release(&mut self.buffer, notification, kind);
        released.expect("a release");
        self.end(true);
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
        let rights = Rights(Rights::SEND.0 | Rights::GRANT.0);
        let source = self.grant(party, slot - 1, ObjectKind::Endpoint, endpoint, rights);
        let (table, buffer, process) = (&self.table, &mut self.buffer, party.process);
        let send = Rights::SEND.0 as u64;
        let source = Handle(source);
        let handle = (self.tables).derive(table, buffer, process, source, send, slot, badge);
        self.end(true);
        handle.expect("a derivation").0
    }

    /// Makes the thread of `party` the current one at `now`: a thread that is
    /// not ready never runs, and the test fails.
    fn run(&mut self, party: Party, now: u64) {
        for _ in 0..=PARTIES {
            if self.current == Some(party.thread) {
                return;
            }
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
        }
        panic!("{party:?} is not ready");
    }

    /// Notes that the current thread blocks when the operation does.
    fn returned(&mut self, result: Result<Returned, IpcError>) -> Result<Returned, IpcError> {
        self.end(result.is_ok());
        if result == Ok(Returned::Blocked) {
            self.current = None;
        }
        result
    }

    /// `call` by the thread of `caller`, which runs, on the copies.
    fn stage_call(
        &mut self,
        caller: Party,
        endpoint: u64,
        message: [u64; 2],
        deadline: u64,
        transfer: Option<Transfer>,
        now: u64,
    ) -> Result<Returned, IpcError> {
        self.run(caller, now);
        call(
            &self.ipc,
            &mut self.copies,
            &self.waits,
            &mut self.w_copies,
            &mut self.tables,
            &mut self.queues,
            &mut self.ledger,
            &mut self.table,
            &mut self.buffer,
            caller,
            endpoint,
            message,
            deadline,
            transfer,
            self.served,
            now,
        )
    }

    /// `call` by the thread of `caller` in a write set of its own.
    fn call(
        &mut self,
        caller: Party,
        endpoint: u64,
        message: [u64; 2],
        deadline: u64,
        transfer: Option<Transfer>,
        now: u64,
    ) -> Result<Returned, IpcError> {
        let result = self.stage_call(caller, endpoint, message, deadline, transfer, now);
        self.returned(result)
    }

    /// `receive` by the thread of `receiver` with the reply slot and the
    /// transfer slot of `slots`.
    fn receive(
        &mut self,
        receiver: Party,
        endpoint: u64,
        deadline: u64,
        slots: [u64; 2],
        now: u64,
    ) -> Result<Returned, IpcError> {
        self.run(receiver, now);
        let result = receive(
            &mut self.ipc,
            &mut self.copies,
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
            receiver,
            endpoint,
            deadline,
            slots[0],
            slots[1],
            self.served,
            now,
        );
        self.returned(result)
    }

    /// `reply` by the thread of `replier`, which runs, in a write set of its
    /// own.
    fn reply(
        &mut self,
        replier: Party,
        handle: u64,
        message: [u64; 2],
        now: u64,
    ) -> Result<Returned, IpcError> {
        self.run(replier, now);
        let result = reply(
            &self.ipc,
            &mut self.copies,
            &self.waits,
            &mut self.w_copies,
            &mut self.tables,
            &mut self.queues,
            &mut self.ledger,
            &mut self.table,
            &mut self.buffer,
            replier,
            handle,
            message,
            now,
        );
        self.returned(result)
    }

    /// `settle` in a write set of its own.
    fn settle(
        &mut self,
        thread: ObjectRef,
        outcome: SettleOutcome,
        now: u64,
    ) -> Result<SettleResult, IpcError> {
        let result = settle(
            &self.ipc,
            &mut self.copies,
            &self.waits,
            &mut self.w_copies,
            &mut self.queues,
            &mut self.ledger,
            &mut self.table,
            &mut self.buffer,
            thread,
            outcome,
            now,
        );
        self.end(result.is_ok());
        result
    }

    /// `reply_deleted` in a write set of its own.
    fn reply_deleted(
        &mut self,
        caller: ObjectRef,
        generation: u64,
        now: u64,
    ) -> Result<SettleResult, IpcError> {
        let result = reply_deleted(
            &self.ipc,
            &mut self.copies,
            &self.waits,
            &mut self.w_copies,
            &mut self.queues,
            &mut self.ledger,
            &mut self.table,
            &mut self.buffer,
            caller,
            generation,
            now,
        );
        self.end(result.is_ok());
        result
    }

    /// `drain_step` in a write set of its own.
    fn drain_step(&mut self, endpoint: ObjectRef, now: u64) -> Result<DrainResult, IpcError> {
        let result = drain_step(
            &self.ipc,
            &mut self.copies,
            &self.waits,
            &mut self.w_copies,
            &mut self.queues,
            &mut self.ledger,
            &mut self.table,
            &mut self.buffer,
            endpoint,
            now,
        );
        self.end(result.is_ok());
        result
    }

    /// `has_call`.
    fn has_call(&self, endpoint: ObjectRef) -> Result<bool, IpcError> {
        has_call(&self.ipc, &self.copies, &self.table, endpoint)
    }

    /// `check_receiver`.
    fn check_receiver(&self, endpoint: ObjectRef, thread: ObjectRef) -> Result<(), IpcError> {
        check_receiver(&self.ipc, &self.copies, &self.table, endpoint, thread)
    }

    /// The lookup of the handle in the table of `party`.
    fn lookup(
        &self,
        party: Party,
        handle: u64,
        kind: ObjectKind,
        rights: Rights,
    ) -> Result<Found, CapabilityError> {
        let (table, process) = (&self.table, party.process);
        (self.tables).lookup(table, process, Handle(handle), kind, rights)
    }

    /// The owner of the context on which the thread of `party` runs.
    fn context_owner(&self, party: Party) -> ObjectRef {
        let available = ledger::available(&self.ledger, &self.table, party.thread, 0);
        available.expect("a live thread").owner
    }

    /// The result registers of the saved context of the thread of `party`.
    fn registers(&self, party: Party) -> [u64; 6] {
        let context = &self.contexts[party.thread.slot as usize];
        assert!(context.x[6..].iter().all(|x| *x == UNTOUCHED));
        core::array::from_fn(|x| context.x[x])
    }
}

/// An amount of the class interactive.
fn interactive(interactive: u64) -> Amounts {
    Amounts {
        control: 0,
        interactive,
        background: 0,
    }
}

/// The handle of a slot at a generation.
fn handle(slot: u64, generation: u64) -> u64 {
    (generation << 16) | slot
}
