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
use crate::address_space::{EL0_END, EL0_START, ReleasePlan, Space};
use crate::capabilities::{EntryRef, TransferMode};
use crate::context::Context;
use crate::creation::tests::round_trip::{Memory, execute};
use crate::creation::tests::{BITS, items};
use crate::dispatch::{
    Cpu, Event, Lent, Pending, TablePlan, Transition, Working, counts, entry, resume,
};
use crate::ledger::Class;
use crate::lifecycle::{destruction, leaving, observing, reaping};
use crate::objects::{Pool, WriteKey};
use crate::page_tables::{ENTRIES, Step as Write, WritePlan};
use crate::scheduler;
use crate::vm::FramePlan;
use std::boxed::Box;
use std::collections::VecDeque;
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
pub(super) const EXIT: u64 = 0x0060;
pub(super) const KILL: u64 = 0x0061;
pub(super) const QUERY: u64 = 0x0062;
pub(super) const REAP: u64 = 0x0063;
pub(super) const WATCH: u64 = 0x0064;

/// The codes of the outcomes of a wait, those of the statuses of the same names.
pub(super) const CODES: Codes = Codes {
    success: 0,
    timeout: 11,
    peer_closed: 13,
    revoked: 15,
    stale_reference: 8,
    loan_depth: 6,
};

/// The address of the page of code of a child, and its entry.
const TEXT: u64 = 0x40_2000_0000;

/// The exception from EL0 with the class `class` of its syndrome and the low bits of it.
pub(super) const fn synchronous(class: u64, syndrome: u64, far: u64) -> Event {
    Event::Exception {
        vector: 8,
        esr: class << 26 | 1 << 25 | syndrome,
        far,
        interrupt: None,
    }
}

/// The exception of a system call.
pub(super) const SVC: Event = synchronous(0x15, 0, 0);

/// A plan of a destruction that the dispatch gave: its name, the process slot or the frame that
/// it is for, and the processes, the pages and the ASIDs in use at its execution.
pub(super) type Ran = (&'static str, u64, [u64; 3]);

/// What an entry gives.
pub(super) type Made<T> = Result<T, LifecycleError>;

/// The handle of the first capability of a slot.
pub(super) const fn handle(slot: u64) -> u64 {
    1 << 16 | slot
}

/// The object of the capability in the slot of the table of the process slot.
pub(crate) fn object(fixture: &Fixture, process: u32, slot: u64) -> ObjectRef {
    let entry = fixture.root.objects.entry(process, slot as u32);
    let words = entry.expect("a slot of the table").words;
    ObjectRef {
        pool: words[4],
        slot: words[5] as u32,
        generation: words[6],
    }
}

/// Calls the entry with the state of the world, or its body when the fault-injection
/// point is armed. Each has its own arguments between the parts of the state and the
/// time. An entry that works on address spaces takes the segments too, by the name last,
/// and its body the ASIDs and the page pool before them.
macro_rules! enter {
    (
        $world:ident, $entry:ident($($given:expr),+), $($body:ident)::+($($taken:expr),+)
        $(, $segments:ident)?
    ) => {{
        let (now, f) = ($world.now, &mut *$world.fixture);
        let (root, ledger, queues) = (&mut f.root, &mut f.ledger, &mut f.queues);
        let (buffers, copies, waits) = (&mut f.buffers, &mut *f.copies, &mut *f.waits);
        let length = EL0_END - EL0_START;
        let window = Bounds::new(EL0_START, length, EL0_START, length);
        let bounds = &window.expect("the window");
        $(
            let lent = &mut f.segments[..f.lent];
            let $segments = Segments::new(lent, &f.kernel, f.kernel_base, BITS);
        )?
        if $world.armed {
            let (objects, tables) = (&mut root.objects, &mut root.capabilities);
            let (slots, calls, point) = (&mut *root.slots, &mut *root.calls, FaultPoint::armed());
            $($body)::+(
                objects, tables, slots, calls, ledger, queues, buffers, copies, waits, bounds,
                &CODES,
                $(&mut root.asids, &mut root.pool, $segments,)?
                $($taken,)+ now, point,
            )
        } else {
            $entry(
                root, ledger, queues, buffers, copies, waits, bounds, &CODES,
                $($segments,)? $($given,)+ now,
            )
        }
    }};
}

/// The state of the kernel and of its CPU.
pub(crate) struct World {
    pub(crate) fixture: Box<Fixture>,
    /// The copies of the dispatch.
    working: Box<Working>,
    /// The lower tables of each process slot, as the executed plans leave them.
    memory: Vec<Box<Memory>>,
    /// A number for the bytes of each frame of the page pool, 0 for zeros.
    pub(super) frames: Vec<u8>,
    /// The plan that the last call of the destruction gave, until the next one that passes.
    pub(super) held: Option<Step>,
    /// The plans of the kills through the dispatch, in the order of their execution.
    pub(super) ran: Vec<Ran>,
    /// The time of every call. The thread that runs is charged for its changes.
    pub(super) now: u64,
    /// Whether the fault-injection point of the entries is armed.
    pub(super) armed: bool,
    pub(crate) root: Party,
}

impl World {
    /// The state in which the root runs beside `N` processes that it has spawned, at most 8,
    /// ready in the order of their slots. Each has an equal part of the ticks and the shares
    /// of an endpoint, a notification and 4 pages. The root has the capabilities to the child
    /// `n` and to its thread in the slots `2n + 2` and `2n + 3`.
    pub(super) fn new<const N: usize>() -> (World, [Party; N]) {
        World::with(RECORD)
    }

    /// The same state on the tables of the record, whose last process and thread slots are those
    /// of the root.
    pub(super) fn with<const N: usize>(record: [u32; 12]) -> (World, [Party; N]) {
        let mut fixture = Box::new(Fixture::with(record, VM_PART).ended());
        // No stack, so that a child has no private page and its commit no plan of a frame.
        fixture.root.limits.image_stack_pages = 0;
        fixture.object(Pool::Thread, ObjectOwner::Kernel);
        let [process, thread] = [0, 1].map(|slot| object(&fixture, record[0] - 1, slot));
        let mut world = World::of(fixture, Party { thread, process }, 250);
        assert_eq!(world.returns(), Some(record[1] - 1));
        let (root, ticks) = (world.root, 20 / (N as u64 + 1));
        let child = |n| world.spawn(root, 2 * n as u64 + 2, [0, 1, 1, 4, 0, ticks, 0]);
        let children = core::array::from_fn(child);
        (world, children)
    }

    /// The state of the fixture, whose process slots have empty lower tables and whose frames
    /// hold zeros, at the time. Nothing has been dispatched.
    pub(crate) fn of(fixture: Box<Fixture>, root: Party, now: u64) -> World {
        let empty = |_| -> Box<Memory> { Box::new([[0; ENTRIES]; _]) };
        let (processes, frames) = (fixture.segments.len(), fixture.root.pool.snapshot().1[0]);
        World {
            fixture,
            working: Box::new(Working::empty()),
            memory: (0..processes).map(empty).collect(),
            frames: std::vec![0; frames as usize],
            held: None,
            ran: Vec::new(),
            now,
            armed: false,
            root,
        }
    }

    /// A child of the process with a page of code, for the slot of its table and the next one.
    /// The shares are child processes, endpoints, notifications, committed and loaded pages, and
    /// the ticks of the classes control and interactive. The child has the first of these classes
    /// of which it has ticks.
    pub(super) fn spawn(&mut self, who: Party, slot: u64, shares: [u64; 7]) -> Party {
        let [.., control, _] = shares;
        let class = [Class::Interactive, Class::Control][(control != 0) as usize];
        self.spawn_in(who, slot, shares, 0, class)
    }

    /// The same child in the class, with the ticks of the class background as well. Its own
    /// children may have any class.
    pub(super) fn spawn_in(
        &mut self,
        who: Party,
        slot: u64,
        shares: [u64; 7],
        background: u64,
        class: Class,
    ) -> Party {
        let [children, endpoints, notifications, committed, loaded, ..] = shares;
        let [.., control, interactive] = shares;
        let slots_and_masks = slot | (slot + 1) << 16 | 31 << 32 | 15 << 37;
        let objects = children | endpoints << 21 | notifications << 42;
        let pages = loaded << 32 | committed;
        let begin = [handle(0), slots_and_masks, pages, objects, 1];
        self.ok(who, SPAWN_BEGIN, &begin);
        self.ok(who, SPAWN_SEGMENT, &[0, 0x1000, TEXT, 0x1000, 5]);
        // The ceiling control and the class.
        let class = 2 << 8 | (2 - class as u64);
        let commit = [handle(0), TEXT, class, control, interactive, background];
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

    /// What the event gives, or what follows the plan of the pending value.
    fn transition(&mut self, event: Event, pending: Option<Pending>) -> Transition<'_, '_> {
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
        match pending {
            None => entry(root, &mut cpu, lent, event, self.now),
            Some(value) => resume(root, &mut cpu, lent, value),
        }
    }

    /// Enters the event as the board does, which executes each plan and then gives its
    /// pending value back: the slot of the thread that returns to EL0, or none when the CPU
    /// waits.
    pub(super) fn enter(&mut self, event: Event) -> Option<u32> {
        let mut pending = None;
        loop {
            pending = Some(match self.transition(event, pending) {
                Transition::Write(TablePlan::Clone(mut plan), slot, value) => {
                    let steps: Vec<_> = std::iter::from_fn(|| plan.next()).collect();
                    self.stores(slot, &steps);
                    value
                }
                Transition::Write(TablePlan::Page(plan), slot, value) => {
                    self.stores(slot, &plan.steps[..plan.len]);
                    value
                }
                Transition::Write(TablePlan::Reset(plan), slot, value) => {
                    self.did("reset", slot as u64);
                    self.resets(plan, slot);
                    value
                }
                Transition::Release(plan, value) => {
                    let slot = self.holder(plan);
                    self.did("release", slot as u64);
                    value
                }
                Transition::Frame(plan, value) => {
                    if let FramePlan::Zero { frame } = plan {
                        self.did("zero", frame);
                    }
                    self.writes(plan);
                    value
                }
                Transition::Return(_) | Transition::Wait { .. } => break,
                Transition::Halt => panic!("{event:?}"),
            });
        }
        self.fixture.settled();
        scheduler::running(&self.fixture.queues).map(|running| running.thread.slot)
    }

    /// Whether the event gives the halt.
    pub(super) fn halts(&mut self, event: Event) -> bool {
        let halts = matches!(self.transition(event, None), Transition::Halt);
        self.fixture.settled();
        halts
    }

    /// The processes, the pages and the ASIDs in use.
    pub(super) fn uses(&self) -> [u64; 3] {
        let [processes, _, _, _, pages, _, asids] = counts(&self.fixture.root);
        [processes, pages, asids]
    }

    /// Notes the plan that the board executes next.
    fn did(&mut self, name: &'static str, of: u64) {
        let uses = self.uses();
        self.ran.push((name, of, uses));
    }

    /// The process slot that holds the ASID of the release plan, with the CPUs of the plan.
    fn holder(&self, plan: ReleasePlan) -> usize {
        let root = &self.fixture.root;
        let gives = |space: Space| root.asids.release_plan(&space) == Ok(plan);
        let holder = |space: &Option<Space>| space.is_some_and(gives);
        let slot = root.slots.spaces.iter().position(holder);
        slot.expect("a held ASID")
    }

    /// An interrupt: the waits that have expired end, and the thread returns that
    /// runs or is the first of the ready ones.
    pub(super) fn returns(&mut self) -> Option<u32> {
        self.enter(Event::Pending { interrupt: None })
    }

    /// The saved context of the thread of the slot.
    pub(super) fn context(&mut self, slot: u32) -> &mut Context {
        &mut self.fixture.root.slots.contexts[slot as usize]
    }

    /// Makes the system call of the current thread, that of the slot.
    pub(super) fn svc(&mut self, slot: u32, number: u64, arguments: &[u64]) -> Option<u32> {
        self.load(slot, number, arguments);
        self.enter(SVC)
    }

    /// Writes the registers of that call.
    pub(super) fn load(&mut self, slot: u32, number: u64, arguments: &[u64]) {
        let x = &mut self.context(slot).x;
        x[..9].copy_from_slice(&[0, 0, 0, 0, 0, 0, 0, 1, number]);
        x[..arguments.len()].copy_from_slice(arguments);
    }

    /// Lets each thread yield, which writes its registers, until that of the process runs.
    pub(super) fn run(&mut self, who: Party) {
        let mut current = self.returns();
        for _ in 0..THREADS {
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
        let plans = (self.frames.clone(), self.held);
        let given = call(self);
        self.fixture.settled();
        if refused(&given) {
            assert_eq!(self.fixture.state(), state);
            assert!(self.fixture.records() == records, "a record has changed");
            assert!((&self.frames, self.held) == (&plans.0, plans.1), "a plan");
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
        self.keeps(refused, |w| {
            enter!(w, exit(who, code), leaving::exit(own, code))
        })
    }

    /// Calls `fault`, which changes nothing when it halts or fails at the armed point.
    pub(super) fn fault(&mut self, process: ObjectRef, record: FaultRecord) -> Step {
        let failed = Step::Failed(LifecycleError::InjectedFault);
        let refused = |given: &Step| [Step::Halt, failed].contains(given);
        self.keeps(refused, |w| {
            enter!(w, fault(process, record), leaving::fault(process, record))
        })
    }

    /// Calls `query`, which changes nothing.
    pub(crate) fn query(&mut self, who: Party, process: u64, selector: u64) -> Made<Status> {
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
            enter!(w, watch(who, p, n, bits), observing::watch(own, p, n, bits))
        })
    }

    /// Calls `kill` with the handle of the process, which changes nothing when it refuses or
    /// halts.
    pub(crate) fn kill(&mut self, who: Party, process: u64) -> Made<Step> {
        let (own, p) = (who.process, Handle(process));
        self.holds(|w| enter!(w, kill(who, p), leaving::kill(own, p), segments))
    }

    /// Calls `destroy_step`, which changes nothing when it refuses.
    pub(super) fn destroy(&mut self, target: ObjectRef) -> Made<Step> {
        use destruction::destroy_step as body;
        self.holds(|w| enter!(w, destroy_step(target), body(target), segments))
    }

    /// Calls `acknowledge`, which changes nothing when it refuses.
    pub(super) fn acknowledge(&mut self, target: ObjectRef) -> Made<Step> {
        self.holds(|w| {
            let f = &mut *w.fixture;
            let lent = &mut f.segments[..f.lent];
            let segments = Segments::new(lent, &f.kernel, f.kernel_base, BITS);
            acknowledge(&mut f.root, &mut f.buffers, segments, target)
        })
    }

    /// Calls `reap` with the handle of the process, which changes nothing when it refuses.
    pub(crate) fn reap(&mut self, who: Party, process: u64) -> Made<()> {
        let (own, p) = (who.process, Handle(process));
        let refused = |given: &Made<()>| given.is_err();
        self.keeps(refused, |w| enter!(w, reap(who, p), reaping::reap(own, p)))
    }

    /// Makes a call of the destruction and holds the plan that it gives.
    fn holds(&mut self, call: impl FnOnce(&mut World) -> Made<Step>) -> Made<Step> {
        let refused = |given: &Made<Step>| matches!(given, Err(_) | Ok(Step::Halt));
        let given = self.keeps(refused, call);
        if let Ok(step) = given {
            let plan = matches!(step, Step::Release(_) | Step::Reset(..) | Step::Zero(_));
            self.held = plan.then_some(step);
        }
        given
    }

    /// Executes the held plan as the board does. It stays in flight until its
    /// acknowledgement. That of an ASID writes nothing.
    pub(super) fn execute(&mut self) {
        match self.held.expect("a plan") {
            Step::Reset(plan, slot) => self.resets(plan, slot),
            Step::Zero(plan) => self.writes(plan),
            _ => {}
        }
    }

    /// Executes the steps on the lower tables of the process slot.
    fn stores(&mut self, slot: u32, steps: &[Write]) {
        let memory = &mut self.memory[slot as usize];
        execute(memory, steps);
        self.fixture.store(slot, memory);
    }

    /// Executes the reset of the lower tables of the process slot, which leaves no entry.
    fn resets(&mut self, plan: WritePlan, slot: u32) {
        self.memory[slot as usize][..plan.zero_tables].fill([0; ENTRIES]);
        self.stores(slot, &plan.steps[..plan.len]);
        let empty = |table: &[u64; ENTRIES]| *table == [0; ENTRIES];
        assert!(self.memory[slot as usize].iter().all(empty), "an entry");
    }

    /// Executes the plan of a frame.
    fn writes(&mut self, plan: FramePlan) {
        let (frame, byte) = match plan {
            FramePlan::Zero { frame } => (frame, 0),
            FramePlan::Copy { frame, .. } => (frame, 1),
        };
        assert_eq!(frame % 0x1000, 0, "{frame:#x}");
        let frame = (frame - self.fixture.root.pool.range().0) / 0x1000;
        self.frames[frame as usize] = byte;
    }

    /// Executes and acknowledges the held plan, if there is one, and each that follows it, and
    /// gives their number. The last acknowledgement gives `Again`.
    pub(super) fn follows(&mut self, target: ObjectRef) -> usize {
        let mut plans = 0;
        while self.held.is_some() {
            self.execute();
            let given = self.acknowledge(target).expect("a plan in flight");
            assert!(self.held.is_some() || given == Step::Again, "{given:?}");
            plans += 1;
            assert!(plans <= 64, "a step with too many plans");
        }
        plans
    }

    /// Makes one execution of the kill of the target by its handle, with the plans, and gives
    /// its end.
    pub(super) fn step(&mut self, who: Party, process: u64, target: ObjectRef) -> Step {
        let given = self.kill(who, process).expect("a step");
        assert!(!matches!(given, Step::Failed(_)), "{given:?}");
        let plans = self.follows(target);
        for slot in 0..self.memory.len() as u32 {
            self.chain(slot);
        }
        if plans == 0 { given } else { Step::Again }
    }

    /// Kills the target by its handle until it is dead, and gives the number of the kills.
    pub(crate) fn kills(&mut self, who: Party, process: u64, target: ObjectRef) -> usize {
        let mut dead = |_: &usize| self.step(who, process, target) == Step::Done;
        (1..1000).find(&mut dead).expect("an end")
    }

    /// Kills the child of the root by its handle until it is dead, and reaps it.
    pub(super) fn removes(&mut self, process: u64) {
        let root = self.root;
        let target = object(&self.fixture, root.process.slot, process & 0xffff);
        self.run(root);
        self.kills(root, process, target);
        assert_eq!(self.reap(root, process), Ok(()));
    }

    /// The phase of the destruction of the process, none unless it is dying.
    pub(super) fn phase(&self, process: ObjectRef) -> Phase {
        let record = &self.fixture.root.slots.records[process.slot as usize];
        record.progress.phase
    }

    /// The process slots of the children of the process slot, from the first. Each of them
    /// links its two neighbours.
    pub(super) fn chain(&self, process: u32) -> Vec<u32> {
        let records = &self.fixture.root.slots.records;
        let walk = |first: Option<u32>, link: usize| -> Vec<u32> {
            let next = |slot: &u32| links(records, *slot)[link];
            let walk = std::iter::successors(first, next);
            walk.take(self.memory.len()).collect()
        };
        let [first, last, ..] = links(records, process);
        let (children, mut back) = (walk(first, 3), walk(last, 2));
        back.reverse();
        assert_eq!(children, back);
        assert!(children.len() < self.memory.len(), "a ring");
        children
    }

    /// The free frames, from the next one that is taken.
    pub(super) fn free(&self) -> VecDeque<u64> {
        self.listed(self.fixture.root.pool.snapshot().1[2])
    }

    /// The frames of the process slot, in the order in which a kill returns them.
    pub(super) fn frames_of(&self, process: u32) -> VecDeque<u64> {
        let (_, [frames, ..], words) = self.fixture.root.pool.snapshot();
        self.listed(words[(4 * frames + 2 * process) as usize])
    }

    /// The frames of a list of the page pool from its first on.
    fn listed(&self, first: u32) -> VecDeque<u64> {
        let (base, _, words) = self.fixture.root.pool.snapshot();
        let number = |word: u32| (word != u32::MAX).then_some(word);
        let next = |frame: &u32| number(words[4 * *frame as usize]);
        let list = std::iter::successors(number(first), next).take(words.len() / 4);
        list.map(|frame| base + 0x1000 * frame as u64).collect()
    }

    /// Whether the slot of the table of the process slot is empty.
    pub(super) fn is_empty(&self, process: u32, slot: u64) -> bool {
        let entry = self.fixture.root.objects.entry(process, slot as u32);
        entry.expect("a slot of the table").words[0] == 0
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
