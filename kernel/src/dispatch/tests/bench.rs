//! The state of the tests of a transition: the kernel of the tests of the
//! module `creation` after the boot of the root, with the copies of this module,
//! further threads of the root, which another process may take, objects and
//! capabilities of these processes, and the events that enter it.
//!
//! Feature: krepi.kernel.dispatch
//!
//! The root and its thread have the slots 3 and 7. A period has 100 ticks and a
//! time slice 10; the root holds 20 ticks of the class control, 50 of the class
//! interactive and 25 of the class background. After every entry the bench checks
//! that no write set is in progress, whatever the entry gave.

use super::results::CREATE_NOTIFICATION;
use super::*;
use crate::address_space::Space;
use crate::capabilities::{Handle, TransferMode};
use crate::context::USER_PSTATE;
use crate::creation::tests::{Fixture, ROOT, SEGMENTS, THREAD};
use crate::ledger::{self, Admitter, Amounts, Class};
use crate::lifecycle::states;
use crate::objects::{AllocClass, ObjectKind, ObjectOwner, ObjectRef, Pool, WriteKey};
use crate::waits::Waiting;
use crate::{ipc, waits};
use std::boxed::Box;
use std::vec::Vec;

/// The time of the boot of the root, in the third period.
pub(super) const NOW: u64 = 250;

/// The address of the `SVC` of every thread, the entry of the root.
pub(super) const SVC: u64 = 0x40_0000_1000;

/// The handle of the first capability of a slot.
pub(super) const fn handle(slot: u64) -> u64 {
    1 << 16 | slot
}

/// The exception at vector 8 with the class `class` and the low bits `syndrome`.
pub(super) fn synchronous(class: u64, syndrome: u64) -> Event {
    Event::Exception {
        vector: 8,
        esr: class << 26 | 1 << 25 | syndrome,
        far: 0,
        interrupt: None,
    }
}

/// The exception of an `SVC` with the immediate.
pub(super) fn svc(immediate: u16) -> Event {
    synchronous(0x15, immediate as u64)
}

/// The timer interrupt, taken from EL0, before a return or at a wake.
pub(super) const IRQ: Event = Event::Exception {
    vector: 9,
    esr: 0,
    far: 0,
    interrupt: Some(27),
};
pub(super) const PENDING: Event = Event::Pending {
    interrupt: Some(27),
};
pub(super) const WAKE: Event = Event::Wake {
    interrupt: Some(27),
};

/// The value of `TTBR0_EL1` for the process of the slot, its ASID above the base
/// of its segment. Each process has the lowest free ASID: the root, in the slot
/// 3, the first, and those that a bench makes after it the next ones, from the
/// slot 0 on.
fn ttbr0(process: ObjectRef) -> u64 {
    let slot = process.slot as u64;
    let asid = [2, 3, 4, 1][process.slot as usize];
    asid << 48 | (SEGMENTS + slot * 0x2_1000)
}

/// What a transition gives.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Given {
    /// The return of the thread of the slot, with the deadline.
    Returns(u32, u64),
    /// The wait of the CPU.
    Waits(Option<u64>),
    /// A plan, which the test does not execute.
    Plans,
    /// The halt.
    Halts,
}

/// The state of the kernel and of its CPU. Each part is boxed by a function of
/// its own, since the stack of a test thread has no room for both beside the
/// tables of the kernel that its fixture builds.
pub(super) struct Bench {
    /// The kernel of the tests of the module `creation`.
    pub(super) fixture: Box<Fixture>,
    /// The copies of this module.
    working: Box<Working>,
    /// The time of [`Bench::makes`] and [`Bench::refuses`], [`NOW`] unless a test
    /// changes it.
    pub(super) now: u64,
}

impl Bench {
    /// The state of a kernel without a dispatch.
    pub(super) fn of(fixture: impl FnOnce() -> Fixture) -> Bench {
        let working = Bench::copies();
        let fixture = Bench::kernel(fixture);
        Bench {
            fixture,
            working,
            now: NOW,
        }
    }

    /// Copies that hold nothing.
    fn copies() -> Box<Working> {
        Box::new(Working::empty())
    }

    /// The kernel of the fixture.
    fn kernel(fixture: impl FnOnce() -> Fixture) -> Box<Fixture> {
        Box::new(fixture())
    }

    /// The state after the boot of the root, which has staged an image, before
    /// its first dispatch.
    pub(super) fn booted() -> Bench {
        Bench::filled(Fixture::staged)
    }

    /// The state of a kernel after the boot of the root, before its first dispatch.
    /// Every field of its saved context has a value of its own, and its `elr` is the
    /// address after its `SVC`.
    pub(super) fn filled(fixture: impl FnOnce() -> Fixture) -> Bench {
        let mut bench = Bench::of(fixture);
        bench.fill(THREAD);
        bench
    }

    /// The same state with the first dispatch of the root.
    pub(super) fn started() -> Bench {
        let mut bench = Bench::booted();
        assert_eq!(bench.start(NOW), Ok(260));
        bench
    }

    /// The state in which the root runs beside `N` processes that are alive, each
    /// with one thread. All are ready, of the class control, and the process and the
    /// thread of each have the same slot, from 0 on.
    pub(super) fn parties<const N: usize>() -> (Bench, [ObjectRef; N]) {
        let mut bench = Bench::booted();
        let threads = [(); N].map(|()| bench.party());
        assert_eq!(bench.start(NOW), Ok(260));
        (bench, threads)
    }

    /// A process of these with its thread, which it gives.
    pub(super) fn party(&mut self) -> ObjectRef {
        let thread = self.thread(Class::Control, 2);
        self.process(thread);
        thread
    }

    /// What the state of the fixture does not hold: every field of the ledger, of
    /// the scheduler record, of the waits and of the records of the module `ipc`.
    pub(super) fn records(&self) -> impl PartialEq + use<> {
        let (kernel, calls) = (&self.fixture, &self.fixture.root.calls);
        let cpu = (kernel.ledger.snapshot(), kernel.queues.snapshot());
        let waits = calls.waits.snapshot(&self.working.waits);
        (cpu, waits, calls.ipc.snapshot())
    }

    /// Lends the state to an entry of this module or of a component, and checks
    /// that it leaves no write set in progress.
    pub(super) fn on<T>(
        &mut self,
        entry: impl FnOnce(&mut KernelRoot<'_>, &mut Cpu<'_>) -> T,
    ) -> T {
        self.lend(|root, cpu, _| entry(root, cpu))
    }

    /// The same with what the board lends for one entry.
    pub(super) fn lend<T>(
        &mut self,
        entry: impl FnOnce(&mut KernelRoot<'_>, &mut Cpu<'_>, Lent<'_>) -> T,
    ) -> T {
        let images = self.fixture.images();
        let (root, (ledger, queues, buffers), segments) = self.fixture.parts();
        let mut cpu = Cpu {
            number: 0,
            ledger,
            queues,
            buffers,
            working: &mut self.working,
        };
        let given = entry(root, &mut cpu, Lent { segments, images });
        self.fixture.settled();
        assert!(self.working.ipc.settled(), "the copies of the module ipc");
        assert!(self.working.waits.settled(), "the copies of the waits");
        given
    }

    /// Entries of the components in one write set, which it writes back.
    pub(super) fn write<T>(
        &mut self,
        entries: impl FnOnce(&mut KernelRoot<'_>, &mut Cpu<'_>) -> T,
    ) -> T {
        self.on(|root, cpu| {
            let given = entries(root, cpu);
            let (objects, tables) = (&mut root.objects, &mut root.capabilities);
            let (contexts, calls) = (&mut root.slots.contexts, &mut *root.calls);
            let (bounds, point) = (window().expect("the window"), FaultPoint::NONE);
            let written = finish(objects, tables, contexts, calls, cpu, &bounds, true, point);
            assert_eq!(written, Ok(()));
            given
        })
    }

    /// Calls `start`.
    pub(super) fn start(&mut self, now: u64) -> Result<u64, SchedulerError> {
        self.on(|root, cpu| start(root, cpu, now))
    }

    /// Calls `entry` and checks the address space of a return, that of the process
    /// of its thread.
    pub(super) fn enter(&mut self, event: Event, now: u64) -> Given {
        self.lend(|root, cpu, lent| {
            let places = places(root);
            given(entry(root, cpu, lent, event, now), &places)
        })
    }

    /// The same with the fault-injection point of the operation armed.
    pub(super) fn enter_at_fault(&mut self, event: Event, now: u64) -> Given {
        self.lend(|root, cpu, lent| {
            let (places, point) = (places(root), FaultPoint::armed());
            given(
                entry::transition(root, cpu, lent, event, now, point),
                &places,
            )
        })
    }

    /// The system call of the number with these arguments and 0 in the unused
    /// registers by the current thread, that of the slot.
    pub(super) fn call(&mut self, slot: u32, number: u64, arguments: &[u64], now: u64) -> Given {
        self.load(slot, number, arguments);
        self.enter(svc(0), now)
    }

    /// The same call at the time of the bench, after which the thread of the slot
    /// `next` runs; the registers `x0` to `x5` of the caller.
    pub(super) fn makes(&mut self, slot: u32, number: u64, values: &[u64], next: u32) -> [u64; 6] {
        let caller = scheduler::running(&self.fixture.queues).expect("a dispatch");
        assert_eq!(caller.thread.slot, slot, "{number:#x}");
        let given = self.call(slot, number, values, self.now);
        let runs = matches!(given, Given::Returns(runs, _) if runs == next);
        assert!(runs, "{number:#x}: {given:?}");
        self.results(slot)
    }

    /// The same call, which gives the status and changes nothing else.
    pub(super) fn refuses(&mut self, slot: u32, number: u64, arguments: &[u64], status: u64) {
        self.load(slot, number, arguments);
        self.keeps(slot, status, |bench| bench.enter(svc(0), bench.now));
    }

    /// Checks that the loaded call of the thread of the slot gives the status without a
    /// result and changes nothing else: no other field of its context, and no field of
    /// the state of the kernel or of its records.
    pub(super) fn keeps(&mut self, slot: u32, status: u64, by: impl FnOnce(&mut Bench) -> Given) {
        let (mut expected, records) = (self.fixture.state(), self.records());
        let results = &mut expected.contexts[slot as usize].0;
        let call = std::format!("{:x?}", &results[..9]);
        results[..6].copy_from_slice(&[status, 0, 0, 0, 0, 0]);
        let caller = scheduler::running(&self.fixture.queues).expect("a dispatch");
        let goes_on = Given::Returns(slot, caller.deadline);
        assert_eq!(by(self), goes_on, "{call}");
        assert_eq!(self.fixture.state(), expected, "{call}");
        assert!(self.records() == records, "{call}");
    }

    /// Writes the registers of that call.
    pub(super) fn load(&mut self, slot: u32, number: u64, arguments: &[u64]) {
        let x = &mut self.context(slot).x;
        x[..9].copy_from_slice(&[0, 0, 0, 0, 0, 0, 0, 1, number]);
        x[..arguments.len()].copy_from_slice(arguments);
    }

    /// The saved context of the thread slot.
    pub(super) fn context(&mut self, slot: u32) -> &mut Context {
        &mut self.fixture.root.slots.contexts[slot as usize]
    }

    /// The registers `x0` to `x5` of the thread slot.
    pub(super) fn results(&mut self, slot: u32) -> [u64; 6] {
        self.context(slot).x[..6].try_into().expect("six registers")
    }

    /// Gives every field of the saved context of the thread a value of its own.
    fn fill(&mut self, thread: ObjectRef) {
        let of = |field: u64| (thread.slot as u64) << 16 | field;
        *self.context(thread.slot) = Context {
            x: core::array::from_fn(|index| of(index as u64)),
            sp: 0x40_0020_0000,
            elr: SVC + 4,
            spsr: USER_PSTATE | 1 << 30,
            tpidr: of(0x101),
            tpidrro: of(0x102),
            q: core::array::from_fn(|index| (of(0x200 + index as u64) as u128) << 70),
            fpcr: of(0x103),
            fpsr: of(0x104),
        };
    }

    /// A new object of the pool, in its lowest free slot.
    pub(super) fn object(&mut self, pool: Pool) -> ObjectRef {
        self.owned(pool, ObjectOwner::Kernel)
    }

    /// The same object of the owner.
    fn owned(&mut self, pool: Pool, owner: ObjectOwner) -> ObjectRef {
        self.write(|root, cpu| {
            let (objects, buffer) = (&root.objects, &mut cpu.buffers.buffer);
            let number = root.first_pool + pool as u64;
            let slot = objects.choose(number, AllocClass::Ordinary);
            let slot = slot.expect("a free slot");
            for key in [WriteKey::Slot(pool, slot), WriteKey::Counts(pool)] {
                buffer.stage(objects, key).expect("room");
            }
            let made = objects.occupy(buffer, number, slot, owner);
            made.expect("an object")
        })
    }

    /// A new endpoint of the root, bound to the thread, with a capability of every
    /// right in the slot of the root. Unlike `create_endpoint` it takes any thread.
    pub(super) fn endpoint(&mut self, slot: u64, bound: ObjectRef) -> ObjectRef {
        let endpoint = self.owned(Pool::Endpoint, ObjectOwner::Process(ROOT));
        self.write(|root, cpu| {
            let (copies, buffer) = (&mut cpu.working.ipc, &mut cpu.buffers.buffer);
            let made = ipc::init_endpoint(copies, &mut root.objects, buffer, endpoint, bound);
            assert_eq!(made, Ok(()));
        });
        self.install(slot, ObjectKind::Endpoint, endpoint);
        endpoint
    }

    /// Gives the root, in the slot, a first capability to the object with the four
    /// rights that each kind but a process has.
    pub(super) fn install(&mut self, slot: u64, kind: ObjectKind, object: ObjectRef) {
        self.write(|root, cpu| {
            let (tables, buffer) = (&mut root.capabilities, &mut cpu.buffers.buffer);
            let made = tables.install(&root.objects, buffer, ROOT, slot, kind, object, 15, 0);
            assert_eq!(made, Ok(Handle(handle(slot))));
        });
    }

    /// A new notification, which the root makes with a capability of every right in
    /// the slot.
    pub(super) fn notification(&mut self, slot: u64) -> ObjectRef {
        let made = self.makes(7, CREATE_NOTIFICATION, &[handle(0), slot], 7);
        assert_eq!(made, [0, handle(slot), 0, 0, 0, 0]);
        let words = self.entry(3, slot);
        ObjectRef {
            pool: words[4],
            slot: words[5] as u32,
            generation: words[6],
        }
    }

    /// Gives the process of the slot, in the slot `to` of its table, a child of the
    /// first capability in the slot `from` of the root, with the rights.
    pub(super) fn grant(&mut self, from: u64, rights: u64, process: u32, to: u64) {
        let reference = self.fixture.root.slots.processes[process as usize];
        let (receiver, mode) = (reference.expect("a process"), TransferMode::Copy);
        self.write(|root, cpu| {
            let (tables, objects) = (&mut root.capabilities, &root.objects);
            let (buffer, source) = (&mut cpu.buffers.buffer, Handle(handle(from)));
            let kept = tables.reserve(objects, buffer, ROOT, source, rights, mode, receiver, to);
            let made = tables.commit(objects, buffer, kept.expect("a grant"));
            assert_eq!(made, Ok(Handle(handle(to))));
        });
    }

    /// The words of the entry in the slot of the table of the process slot.
    fn entry(&self, process: u32, slot: u64) -> [u64; 92] {
        let entry = self.fixture.root.objects.entry(process, slot as u32);
        entry.expect("a slot of the table").words
    }

    /// The rights of the capability in that slot, or none for an empty one.
    pub(super) fn rights(&self, process: u32, slot: u64) -> Option<u64> {
        let words = self.entry(process, slot);
        (words[0] == 1).then_some(words[3] >> 8 & 0xff)
    }

    /// Changes the words of that entry, as no operation does.
    pub(super) fn edit(&mut self, process: u32, slot: u64, change: impl FnOnce(&mut [u64; 92])) {
        self.write(|root, cpu| {
            let (buffer, slot) = (&mut cpu.buffers.buffer, slot as u32);
            let staged = buffer.stage(&root.objects, WriteKey::Entry(process, slot));
            staged.expect("room");
            let mut entry = buffer.entry(process, slot).expect("a copy");
            change(&mut entry.words);
            buffer.set_entry(process, slot, entry).expect("the copy");
        });
    }

    /// Makes the calls, each with its thread slot and the slot of the next thread.
    pub(super) fn all(&mut self, calls: &[(u32, u64, &[u64], u32)]) {
        for (slot, number, values, next) in calls {
            self.makes(*slot, *number, values, *next);
        }
    }

    /// The thread slots in the run queue of the class control, from the first.
    pub(super) fn ready(&self) -> Vec<u32> {
        self.fixture.queues.ready(Class::Control).0
    }

    /// The wait of the thread, with its deadline and its pause.
    pub(super) fn wait(&self, thread: ObjectRef) -> (Waiting, (u64, Option<EntryRef>)) {
        let (waits, copies) = (&self.fixture.root.calls.waits, &self.working.waits);
        (waits.waiting(copies, thread), waits.limits(copies, thread))
    }

    /// The word of the notification, and the thread slots of its waiter queue and of
    /// its direct queue.
    pub(super) fn notified(&self, notification: ObjectRef) -> (u64, [Vec<u32>; 2]) {
        let waits = &self.fixture.root.calls.waits;
        waits.notified(&self.working.waits, notification)
    }

    /// The context that the thread of the root borrows: its owner, by its thread slot,
    /// and the depth of the loan.
    pub(super) fn borrowed(&self) -> Option<(u32, u8)> {
        let source = self.fixture.ledger.account(THREAD).source;
        source.map(|(owner, depth)| (owner.slot, depth))
    }

    /// The first deadline of a wait.
    pub(super) fn first_deadline(&self) -> Option<u64> {
        let waits = &self.fixture.root.calls.waits;
        waits::first_deadline(waits, &self.working.waits).map(|expiry| expiry.deadline)
    }

    /// Releases the thread, which leaves every other component with a reference
    /// that is no longer live, as no composition does.
    pub(super) fn release(&mut self, thread: ObjectRef) {
        self.write(|root, cpu| {
            let (objects, buffer) = (&root.objects, &mut cpu.buffers.buffer);
            let slot = WriteKey::Slot(Pool::Thread, thread.slot);
            for key in [slot, WriteKey::Counts(Pool::Thread)] {
                buffer.stage(objects, key).expect("room");
            }
            let released = objects.release(buffer, thread, ObjectKind::Thread);
            released.expect("a release");
        });
    }

    /// A new thread of the root in the run queue of the class, with `budget`
    /// ticks that the thread of the root gives it.
    pub(super) fn thread(&mut self, class: Class, budget: u64) -> ObjectRef {
        let thread = self.object(Pool::Thread);
        let of = |other| if class == other { budget } else { 0 };
        let amounts = Amounts {
            control: of(Class::Control),
            interactive: of(Class::Interactive),
            background: of(Class::Background),
        };
        let creator = Admitter::Creator(THREAD);
        self.write(|root, cpu| {
            let (objects, buffer) = (&root.objects, &mut cpu.buffers.buffer);
            let (ledger, queues) = (&mut *cpu.ledger, &mut *cpu.queues);
            ledger::admit(
                ledger, objects, buffer, creator, thread, class, amounts, class, NOW,
            )
            .expect("a budget");
            scheduler::admit(
                queues, ledger, objects, buffer, creator, thread, class, class, NOW,
            )
            .expect("an admission");
        });
        self.fixture.root.slots.processes[thread.slot as usize] = Some(ROOT);
        self.fill(thread);
        thread
    }

    /// A new process of the root, which takes the thread and is alive, with an empty table
    /// and an address space of its own.
    pub(super) fn process(&mut self, thread: ObjectRef) -> ObjectRef {
        let process = self.owned(Pool::Process, ObjectOwner::Process(ROOT));
        let root = &mut self.fixture.root;
        let asid = root.asids.choose().expect("a free ASID");
        let space = Space::new(root.asids.take(asid));
        root.slots.spaces[process.slot as usize] = Some(space);
        root.slots.processes[thread.slot as usize] = Some(process);
        states::set_alive(&mut root.slots.records, process.slot);
        process
    }
}

/// The address of the first saved context, and the process of each thread.
pub(super) type Places = (usize, [Option<ObjectRef>; THREADS]);

/// Those of the root, which a transition borrows.
pub(super) fn places(root: &KernelRoot<'_>) -> Places {
    (root.slots.contexts.as_ptr().addr(), root.slots.processes)
}

/// What a transition gave.
pub(super) fn given(transition: Transition<'_, '_>, (first, processes): &Places) -> Given {
    match transition {
        Transition::Return(plan) => {
            let place = (&raw const *plan.context).addr() - first;
            assert_eq!(place % size_of::<Context>(), 0);
            let thread = place / size_of::<Context>();
            assert_eq!(plan.ttbr0, ttbr0(processes[thread].expect("a process")));
            Given::Returns(thread as u32, plan.deadline)
        }
        Transition::Wait { deadline } => Given::Waits(deadline),
        Transition::Write(..) | Transition::Release(..) | Transition::Frame(..) => Given::Plans,
        Transition::Halt => Given::Halts,
    }
}
