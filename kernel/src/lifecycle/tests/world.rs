//! The state of the tests of a process that leaves Alive: the root and the processes
//! that it spawns. Their calls enter through the dispatch as those of programs do, and
//! each plan is executed. The entries of the components make, in write sets of their own,
//! the capabilities that programs pass in messages and the states that no operation gives.
//!
//! Feature: krepi.kernel.process-lifecycle
//!
//! The root has the process slot 11 and the thread slot 12. A thread of the kernel domain
//! has the thread slot 0, so the thread slot of a child is its process slot plus 1, and
//! one taken for the other reaches another process. Every thread but one of a test of the
//! module `notices` has the class control, of which a period of 100 ticks gives 20; a time
//! slice has 10.

use super::*;
use crate::address_space::{EL0_END, EL0_START};
use crate::capabilities::{EntryRef, TransferMode};
use crate::creation::tests::items;
use crate::creation::tests::round_trip::{Memory, execute};
use crate::dispatch::{Cpu, Event, Lent, TablePlan, Transition, Working, entry, resume};
use crate::ledger::Class;
use crate::lifecycle::{leaving, observing};
use crate::objects::{Pool, WriteKey};
use crate::page_tables::ENTRIES;
use crate::scheduler;
use std::boxed::Box;
use std::fmt::Debug;
use std::vec::Vec;

/// The capacities, among them 12 processes, 13 threads, 8 endpoints, 8 notifications and
/// 32 capability slots, and the VM part of the record, with 128 frames.
const RECORD: [u32; 12] = [12, 13, 8, 8, 1, 32, 3, 1, 1, 0, 0, 0];
const VM_PART: [u32; 4] = [256, 80, 128, 0];

/// The numbers of the operations.
pub(super) const YIELD: u64 = 0x0001;
pub(super) const SLEEP: u64 = 0x0002;
pub(super) const CLOSE: u64 = 0x0012;
pub(super) const REVOKE: u64 = 0x0013;
pub(super) const CREATE_ENDPOINT: u64 = 0x0020;
pub(super) const CREATE_NOTIFICATION: u64 = 0x0021;
pub(super) const SPAWN_BEGIN: u64 = 0x0022;
pub(super) const SPAWN_SEGMENT: u64 = 0x0023;
pub(super) const SPAWN_COMMIT: u64 = 0x0025;
pub(super) const CALL: u64 = 0x0030;
pub(super) const RECEIVE: u64 = 0x0031;
pub(super) const REPLY: u64 = 0x0032;
pub(super) const SIGNAL: u64 = 0x0040;
pub(super) const WAIT: u64 = 0x0041;
pub(super) const WAIT_SET_ADD: u64 = 0x0042;
pub(super) const WAIT_SET_WAIT: u64 = 0x0044;
pub(super) const RESERVE: u64 = 0x0050;
pub(super) const COMMIT_PAGES: u64 = 0x0051;

/// The codes of the outcomes of a wait, those of the statuses of the same names.
const CODES: Codes = Codes {
    success: 0,
    timeout: 11,
    peer_closed: 13,
    revoked: 15,
    stale_reference: 8,
    loan_depth: 6,
};

/// The address of the page of code of a child, and its entry.
const TEXT: u64 = 0x40_2000_0000;

/// What an entry gives.
pub(super) type Made<T> = Result<T, LifecycleError>;

/// The handle of the first capability of a slot.
pub(super) const fn handle(slot: u64) -> u64 {
    1 << 16 | slot
}

/// The object of the capability in the slot of the table of the process slot.
pub(super) fn object(fixture: &Fixture, process: u32, slot: u64) -> ObjectRef {
    let entry = fixture.root.objects.entry(process, slot as u32);
    let words = entry.expect("a slot of the table").words;
    ObjectRef {
        pool: words[4],
        slot: words[5] as u32,
        generation: words[6],
    }
}

/// Calls the entry with the state of the world, or its body when the fault-injection
/// point is armed. Each has its own first argument after the parts of the state.
macro_rules! enter {
    ($world:ident, $entry:path, $caller:expr, $body:path, $process:expr, $($argument:expr),+) => {{
        let (now, f) = ($world.now, &mut *$world.fixture);
        let (root, ledger, queues) = (&mut f.root, &mut f.ledger, &mut f.queues);
        let (buffers, copies, waits) = (&mut f.buffers, &mut *f.copies, &mut *f.waits);
        let length = EL0_END - EL0_START;
        let window = Bounds::new(EL0_START, length, EL0_START, length);
        let bounds = &window.expect("the window");
        if $world.armed {
            let (objects, tables) = (&mut root.objects, &mut root.capabilities);
            let (slots, calls, point) = (&mut *root.slots, &mut *root.calls, FaultPoint::armed());
            $body(
                objects, tables, slots, calls, ledger, queues, buffers, copies, waits, bounds,
                &CODES, $process, $($argument),+, now, point,
            )
        } else {
            $entry(
                root, ledger, queues, buffers, copies, waits, bounds, &CODES, $caller,
                $($argument),+, now,
            )
        }
    }};
}

/// The state of the kernel and of its CPU.
pub(super) struct World {
    pub(super) fixture: Box<Fixture>,
    /// The copies of the dispatch.
    working: Box<Working>,
    /// The lower tables of each process slot, as the executed plans leave them.
    memory: Vec<Box<Memory>>,
    /// The time of every call. The thread that runs is charged for its changes.
    pub(super) now: u64,
    /// Whether the fault-injection point of the entries is armed.
    pub(super) armed: bool,
    pub(super) root: Party,
}

impl World {
    /// The state in which the root runs beside `N` processes that it has spawned, at most 8,
    /// ready in the order of their slots. Each has an equal part of the ticks and the shares
    /// of an endpoint, a notification and 4 pages. The root has the capabilities to the child
    /// `n` and to its thread in the slots `2n + 2` and `2n + 3`.
    pub(super) fn new<const N: usize>() -> (World, [Party; N]) {
        let mut fixture = Box::new(Fixture::with(RECORD, VM_PART).ended());
        // No stack, so that a child has no private page and its commit no plan of a frame.
        fixture.root.limits.image_stack_pages = 0;
        fixture.object(Pool::Thread, ObjectOwner::Kernel);
        let [process, thread] = [0, 1].map(|slot| object(&fixture, 11, slot));
        let empty = |_| -> Box<Memory> { Box::new([[0; ENTRIES]; _]) };
        let mut world = World {
            fixture,
            working: Box::new(Working::empty()),
            memory: (0..RECORD[0]).map(empty).collect(),
            now: 250,
            armed: false,
            root: Party { thread, process },
        };
        assert_eq!(world.returns(), Some(12));
        let (root, ticks) = (world.root, 20 / (N as u64 + 1));
        let child = |n| world.spawn(root, 2 * n as u64 + 2, [0, 1, 1, 4, 0, ticks, 0]);
        let children = core::array::from_fn(child);
        (world, children)
    }

    /// A child of the process with a page of code, for the slot of its table and the next one.
    /// The shares are child processes, endpoints, notifications, committed and loaded pages, and
    /// the ticks of the classes control and interactive. The child has the first of these classes
    /// of which it has ticks.
    pub(super) fn spawn(&mut self, who: Party, slot: u64, shares: [u64; 7]) -> Party {
        let [children, endpoints, notifications, committed, loaded, ..] = shares;
        let [.., control, interactive] = shares;
        let slots_and_masks = slot | (slot + 1) << 16 | 31 << 32 | 15 << 37;
        let objects = children | endpoints << 21 | notifications << 42;
        let pages = loaded << 32 | committed;
        let begin = [handle(0), slots_and_masks, pages, objects, 1];
        self.ok(who, SPAWN_BEGIN, &begin);
        self.ok(who, SPAWN_SEGMENT, &[0, 0x1000, TEXT, 0x1000, 5]);
        let class = if control != 0 { 2 } else { 1 };
        let commit = [handle(0), TEXT, class << 8 | class, control, interactive, 0];
        self.ok(who, SPAWN_COMMIT, &commit);
        let made = |slot| object(&self.fixture, who.process.slot, slot);
        let [process, thread] = [slot, slot + 1].map(made);
        Party { thread, process }
    }

    /// A new notification of the process, with a capability of every right in the slot.
    pub(super) fn notification(&mut self, who: Party, slot: u64) -> ObjectRef {
        self.ok(who, CREATE_NOTIFICATION, &[handle(0), slot]);
        object(&self.fixture, who.process.slot, slot)
    }

    /// Gives the receiver, in the slot, a child of the capability of the sender with the
    /// rights, as the transfer of a call does.
    pub(super) fn give(&mut self, parties: [Party; 2], source: u64, rights: u64, slot: u64) -> u64 {
        let kept = self.reserve(parties, source, rights, slot, TransferMode::Copy);
        let made = self.write(|f| {
            let (objects, buffer) = (&f.root.objects, &mut f.buffers.buffer);
            f.root.capabilities.commit(objects, buffer, kept)
        });
        made.0
    }

    /// The first half of such a transfer, after which a move stays pending.
    pub(super) fn reserve(
        &mut self,
        [sender, receiver]: [Party; 2],
        source: u64,
        rights: u64,
        slot: u64,
        mode: TransferMode,
    ) -> EntryRef {
        let (sender, receiver, source) = (sender.process, receiver.process, Handle(source));
        self.write(|f| {
            let (objects, buffer) = (&f.root.objects, &mut f.buffers.buffer);
            let tables = &mut f.root.capabilities;
            tables.reserve(
                objects, buffer, sender, source, rights, mode, receiver, slot,
            )
        })
    }

    /// Makes the capability in the slot one to the object before that of its object slot, as
    /// the release of an object leaves it.
    pub(super) fn stale(&mut self, who: Party, slot: u32) {
        let process = who.process.slot;
        self.write(|f| {
            let buffer = &mut f.buffers.buffer;
            buffer.stage(&f.root.objects, WriteKey::Entry(process, slot))?;
            let mut entry = buffer.entry(process, slot).expect("a copy");
            entry.words[6] -= 1;
            buffer.set_entry(process, slot, entry)
        });
    }

    /// Makes the entries of the components in a write set of their own.
    pub(super) fn write<T, E: Debug>(
        &mut self,
        by: impl FnOnce(&mut Fixture) -> Result<T, E>,
    ) -> T {
        let made = by(&mut self.fixture).expect("entries that pass");
        assert_eq!(self.fixture.finish(true, FaultPoint::NONE), Ok(()));
        made
    }

    /// What the staging half of a transaction gives, and the number of its items. It writes
    /// nothing back, and its write set is discarded.
    pub(super) fn counts<T>(&mut self, stage: impl FnOnce(&mut Fixture) -> T) -> (T, usize) {
        self.unchanged(|world| {
            let f = &mut *world.fixture;
            let given = stage(f);
            let count = items(&f.root.objects, &mut f.buffers.buffer);
            assert_eq!(f.finish(false, FaultPoint::NONE), Ok(()));
            (given, count)
        })
    }

    /// Enters the event as the board does, which executes each plan and then gives its
    /// pending value back: the slot of the thread that returns to EL0, or none when the CPU
    /// waits. No call of these tests gives the plan of a frame.
    fn enter(&mut self, event: Event) -> Option<u32> {
        let mut pending = None;
        loop {
            let images = self.fixture.images();
            let (root, (ledger, queues, buffers), segments) = self.fixture.parts();
            let mut cpu = Cpu {
                number: 0,
                ledger,
                queues,
                buffers,
                working: &mut self.working,
            };
            let lent = Lent { segments, images };
            let transition = match pending.take() {
                None => entry(root, &mut cpu, lent, event, self.now),
                Some(value) => resume(root, &mut cpu, lent, value),
            };
            let (steps, slot, value): (Vec<_>, _, _) = match transition {
                Transition::Write(TablePlan::Clone(mut plan), slot, value) => {
                    (std::iter::from_fn(|| plan.next()).collect(), slot, value)
                }
                Transition::Write(TablePlan::Page(plan), slot, value) => {
                    (plan.steps[..plan.len].to_vec(), slot, value)
                }
                Transition::Return(_) | Transition::Wait { .. } => break,
                Transition::Frame(..) | Transition::Halt => panic!("{event:?}"),
            };
            pending = Some(value);
            let memory = &mut self.memory[slot as usize];
            execute(memory, &steps);
            self.fixture.store(slot, memory);
        }
        self.fixture.settled();
        scheduler::running(&self.fixture.queues).map(|running| running.thread.slot)
    }

    /// An interrupt: the waits that have expired end, and the thread returns that
    /// runs or is the first of the ready ones.
    pub(super) fn returns(&mut self) -> Option<u32> {
        self.enter(Event::Pending { interrupt: None })
    }

    /// Makes the system call of the current thread, that of the slot.
    fn svc(&mut self, slot: u32, number: u64, arguments: &[u64]) -> Option<u32> {
        let x = &mut self.fixture.root.slots.contexts[slot as usize].x;
        x[..9].copy_from_slice(&[0, 0, 0, 0, 0, 0, 0, 1, number]);
        x[..arguments.len()].copy_from_slice(arguments);
        self.enter(Event::Exception {
            vector: 8,
            esr: 0x15 << 26 | 1 << 25,
            far: 0,
            interrupt: None,
        })
    }

    /// Lets each thread yield, which writes its registers, until that of the process runs.
    pub(super) fn run(&mut self, who: Party) {
        let mut current = self.returns();
        for _ in 0..RECORD[1] {
            match current {
                Some(slot) if slot == who.thread.slot => return,
                Some(slot) => current = self.svc(slot, YIELD, &[]),
                None => break,
            }
        }
        panic!("a thread that is not ready");
    }

    /// The registers `x0` to `x5` of the process after its call.
    pub(super) fn call(&mut self, who: Party, number: u64, arguments: &[u64]) -> [u64; 6] {
        self.run(who);
        self.svc(who.thread.slot, number, arguments);
        self.registers(who)
    }

    /// The result `x1` of a call that passes.
    pub(super) fn ok(&mut self, who: Party, number: u64, arguments: &[u64]) -> u64 {
        let [status, result, ..] = self.call(who, number, arguments);
        assert_eq!(status, 0, "{number:#x} {arguments:x?}");
        result
    }

    /// Makes a call that has no result yet: it blocks or is to be made again.
    pub(super) fn starts(&mut self, who: Party, number: u64, arguments: &[u64]) {
        let registers = self.call(who, number, arguments);
        assert_eq!(registers[..arguments.len()], *arguments, "{number:#x}");
    }

    /// The registers `x0` to `x5` of the process.
    pub(super) fn registers(&self, who: Party) -> [u64; 6] {
        let context = &self.fixture.root.slots.contexts[who.thread.slot as usize];
        core::array::from_fn(|register| context.x[register])
    }

    /// Checks that `call` leaves no write set in progress and, when it gives what `refused`
    /// accepts, that it changes no field of the state.
    fn keeps<T>(&mut self, refused: impl Fn(&T) -> bool, call: impl FnOnce(&mut World) -> T) -> T {
        let (state, records) = (self.fixture.state(), self.fixture.records());
        let given = call(self);
        self.fixture.settled();
        if refused(&given) {
            assert_eq!(self.fixture.state(), state);
            assert!(self.fixture.records() == records, "a record has changed");
        }
        given
    }

    /// Checks that `call` changes no field of the state.
    pub(super) fn unchanged<T>(&mut self, call: impl FnOnce(&mut World) -> T) -> T {
        self.keeps(|_| true, call)
    }

    /// Calls `exit`, which changes nothing when it refuses or halts.
    pub(super) fn exit(&mut self, who: Party, code: u64) -> Made<Step> {
        let refused = |given: &Made<Step>| matches!(given, Err(_) | Ok(Step::Halt));
        let own = who.process;
        self.keeps(refused, |w| enter!(w, exit, who, leaving::exit, own, code))
    }

    /// Calls `fault`, which changes nothing when it halts or fails at the armed point.
    pub(super) fn fault(&mut self, process: ObjectRef, record: FaultRecord) -> Step {
        let failed = Step::Failed(LifecycleError::InjectedFault);
        let refused = |given: &Step| [Step::Halt, failed].contains(given);
        self.keeps(refused, |w| {
            enter!(w, fault, process, leaving::fault, process, record)
        })
    }

    /// Calls `query`, which changes nothing.
    pub(super) fn query(&mut self, who: Party, process: u64, selector: u64) -> Made<Status> {
        self.unchanged(|w| {
            let (root, ledger) = (&mut w.fixture.root, &w.fixture.ledger);
            query(root, ledger, who, Handle(process), selector)
        })
    }

    /// Calls `watch` with the handles of the process and of the notification, which changes
    /// nothing when it refuses.
    pub(super) fn watch(&mut self, who: Party, handles: [u64; 2], bits: u64) -> Made<()> {
        let (own, [p, n]) = (who.process, handles.map(Handle));
        let refused = |given: &Made<()>| given.is_err();
        self.keeps(refused, |w| {
            enter!(w, watch, who, observing::watch, own, p, n, bits)
        })
    }

    /// The word of the notification, and the thread slots of its waiters and of those that
    /// wait on it alone, each from the first.
    pub(super) fn notified(&self, notification: ObjectRef) -> (u64, [Vec<u32>; 2]) {
        let waits = &self.fixture.root.calls.waits;
        waits.notified(self.fixture.waits, notification)
    }

    /// The thread slots in the run queue, from the first.
    pub(super) fn ready(&self) -> Vec<u32> {
        self.fixture.queues.ready(Class::Control).0
    }
}
