//! The frozen vectors of the component, `lifecycle.vectors` below
//! `verification/vectors/objects-capabilities/`. Each input is read in the vector notation of
//! the specification, its steps are made on its fixture, and the output is compared with the
//! expected output of the line. Every one of the 244 lines is here.
//!
//! Feature: krepi.kernel.process-lifecycle
//!
//! The entries of this module, the begin of a creation and `derive` are called as such, since a
//! vector names the error and not its status. Every other operation goes through the dispatch,
//! as does each change of the thread that runs. The state of a case is that of the vectors of the
//! module `dispatch` for system calls as well, which have the fixture `abi`.

use super::*;
use crate::capabilities::{CapabilityError, Rights};
use crate::creation::tests::results::{handle_name, initial_context, replays, shown, start, value};
use crate::creation::tests::{BITS, State};
use crate::objects::{Pool, SlotState};
use crate::scheduler;
use crate::vm::VM_START;
use crate::waits::WaitKind;
use std::boxed::Box;
use std::string::String;
use std::vec::Vec;

/// The time of the boot, 0 in the notation.
const BOOT: u64 = 1000;

/// The ticks of a tick of the notation: twenty periods of the ledger. A case has calls of a
/// process beside a ready one of a higher class without a time between them, and within a
/// period each process runs, since those above it run out of budget.
const TICK: u64 = 2000;

/// The numbers of the two operations of a creation that no other test of the module makes, and
/// the address of the page of instructions of a child.
const SPAWN_GRANT: u64 = 0x0024;
const TEXT: u64 = 0x40_2000_0000;

/// What a creation of the notation leaves open: the rights of the child to itself and to its
/// thread, its notifications, its amounts of interactive and background, and its grants, each
/// the source, the rights and the slot.
struct Newborn {
    masks: [u64; 2],
    notifications: u64,
    amounts: [u64; 2],
    grants: &'static [[u64; 3]],
}

/// A child with every right to itself and to its thread, and without a grant.
const fn newborn(notifications: u64, amounts: [u64; 2]) -> Newborn {
    Newborn {
        masks: [31, 15],
        notifications,
        amounts,
        grants: &[],
    }
}

/// The child P.
const P: Newborn = newborn(0, [20, 10]);

/// A wait that has blocked: its thread, the two registers of its call, and what its end has
/// written.
struct Waited {
    thread: ObjectRef,
    call: [u64; 2],
    result: Option<String>,
}

/// The state of a case.
pub(crate) struct Replay {
    pub(crate) world: World,
    /// The last time of the notation.
    time: u64,
    /// The processes and the notifications by their names.
    names: Vec<(String, ObjectRef)>,
    /// The waits that have blocked, from the first.
    waits: Vec<Waited>,
    /// Whether an entry is to be followed by a comparison of the state with that before it, and
    /// whether the last one left it.
    compares: bool,
    left: Option<bool>,
    /// The output of the first round, and that of the first round with another.
    first_round: Option<String>,
    other_round: Option<String>,
}

impl Replay {
    /// The fixture of the name.
    pub(crate) fn of(name: &str) -> Option<Replay> {
        let (processes, slots) = match name {
            "single" => (2, 16),
            "crowd" => (8, 16),
            "abi" => (4, 8),
            "root" | "child" | "notified" | "peer" => (4, 16),
            _ => return None,
        };
        let record = [processes, 8, 8, 8, 1, slots, 1, 1, 1, 0, 0, 0];
        let fixture = Box::new(start(record).ended());
        let [process, thread] = [0, 1].map(|slot| object(&fixture, processes - 1, slot));
        let root = Party { thread, process };
        let mut replay = Replay {
            world: World::of(fixture, root, BOOT),
            time: 0,
            names: std::vec![("R".into(), process)],
            waits: Vec::new(),
            compares: false,
            left: None,
            first_round: None,
            other_round: None,
        };
        if name == "abi" {
            let empty = |masks, amounts, grants| Newborn {
                masks,
                grants,
                ..newborn(0, amounts)
            };
            replay.child("P", 2, empty([1, 0], [20, 10], &[]));
            const GRANTS: [[u64; 3]; 2] = [[handle(2), 31, 2], [handle(3), 15, 3]];
            replay.child("C", 4, empty([0; 2], [5, 2], &GRANTS));
            replay.child("O", 6, empty([0; 2], [5, 2], &[]));
            return Some(replay);
        }
        if name != "root" {
            replay.child("P", 2, P);
        }
        if name != "child" && name != "single" {
            replay.notification("N", root, 4);
        }
        if name == "peer" {
            replay.child("Q", 5, newborn(1, [10, 5]));
            replay.notification("M", replay.party("Q")?, 2);
        }
        if name == "crowd" {
            for n in 1..=4 {
                let who = format!("Q{n}");
                replay.child(&who, 2 * n + 3, newborn(1, [5, 2]));
                let observer = replay.party(&who)?;
                replay.notification(&format!("M{n}"), observer, 2);
                replay.world.give([root, observer], handle(2), 1, 3);
            }
        }
        replay.brings(root);
        Some(replay)
    }

    /// Makes a child of the root for the slot and the next one, with a name.
    fn child(&mut self, name: &str, slot: u64, child: Newborn) {
        let made = self.spawns(slot, child);
        assert!(made.is_ok(), "{name}: {made:?}");
        self.named(name, slot);
    }

    /// Makes a notification of the process for the slot, with a name.
    fn notification(&mut self, name: &str, who: Party, slot: u64) {
        let [status, ..] = self.calls(who, CREATE_NOTIFICATION, &[handle(0), slot]);
        assert_eq!(status, 0, "{name}");
        let made = object(&self.world.fixture, who.process.slot, slot);
        self.names.push((name.into(), made));
    }

    /// Names the process of the slot of the root, in the place of an earlier one.
    fn named(&mut self, name: &str, slot: u64) {
        let made = object(&self.world.fixture, self.world.root.process.slot, slot);
        self.names.retain(|(named, _)| named != name);
        self.names.push((name.into(), made));
    }

    /// The reference of the name, or of `<pool>:<slot>:<generation>`.
    fn reference(&self, name: &str) -> Option<ObjectRef> {
        if let Some((_, named)) = self.names.iter().find(|(named, _)| named == name) {
            return Some(*named);
        }
        let parts: Option<Vec<u64>> = name.split(':').map(|part| part.parse().ok()).collect();
        let [pool, slot, generation] = parts?.try_into().ok()?;
        Some(ObjectRef {
            pool,
            slot: slot as u32,
            generation,
        })
    }

    /// The name of the object, or its reference.
    fn name(&self, object: ObjectRef) -> String {
        let named = self.names.iter().find(|(_, named)| *named == object);
        named.map_or_else(
            || format!("{}:{}:{}", object.pool, object.slot, object.generation),
            |(name, _)| name.clone(),
        )
    }

    /// The process of the name with its thread, unless it has been reaped.
    pub(crate) fn party(&self, name: &str) -> Option<Party> {
        let process = self.reference(name)?;
        let root = &self.world.fixture.root;
        root.objects.resolve(process, ObjectKind::Process).ok()?;
        let thread = root
            .slots
            .processes
            .iter()
            .position(|of| *of == Some(process))?;
        let thread = root.objects.occupant(Pool::Thread, thread as u32)?;
        Some(Party {
            thread: thread.reference,
            process,
        })
    }

    /// Lets the time pass until the thread of the process runs: each dispatch before its own
    /// lasts to its deadline. It ends within the tick of the notation.
    pub(crate) fn brings(&mut self, who: Party) {
        while self.world.returns() != Some(who.thread.slot) {
            let next = scheduler::timer(&self.world.fixture.queues).expect("a deadline");
            assert!(
                next < BOOT + (self.time + 1) * TICK,
                "a thread that does not run"
            );
            self.world.now = next;
        }
    }

    /// The time of the notation from here on. Up to it each thread runs to the deadline of its
    /// dispatch, at which the timer interrupts it, so that none is charged beyond its budget.
    fn at(&mut self, time: u64) {
        assert!(time >= self.time, "a time before the last one");
        self.time = time;
        let time = BOOT + time * TICK;
        while self.world.now < time {
            self.world.returns();
            let next = scheduler::timer(&self.world.fixture.queues);
            self.world.now = next.map_or(time, |next| next.min(time));
        }
    }

    /// Makes the system call of the process with the nine registers, again until its result,
    /// and gives its registers. Each execution that is to be followed by another one moves `elr`
    /// back to the `SVC`. A call that blocks leaves them as they are.
    pub(crate) fn enters(&mut self, who: Party, registers: [u64; 9]) -> [u64; 6] {
        self.brings(who);
        let slot = who.thread.slot;
        let elr = self.world.context(slot).elr;
        self.world.context(slot).x[..9].copy_from_slice(&registers);
        for _ in 0..1000 {
            self.world.enter(SVC);
            let context = self.world.context(slot);
            if context.elr == elr {
                return self.world.registers(who);
            }
            assert_eq!((context.elr, &context.x[..9]), (elr - 4, &registers[..]));
            context.elr = elr;
            self.brings(who);
        }
        panic!("a call without an end");
    }

    /// The same for the call of the number with these arguments.
    fn calls(&mut self, who: Party, number: u64, arguments: &[u64]) -> [u64; 6] {
        let mut registers = [0, 0, 0, 0, 0, 0, 0, 1, number];
        registers[..arguments.len()].copy_from_slice(arguments);
        self.enters(who, registers)
    }

    /// A creation by the root with the image, the class and the other shares of the notation,
    /// for the slot and the next one: its two handles, or the output of its refusal.
    fn spawns(&mut self, slot: u64, child: Newborn) -> Result<[u64; 2], String> {
        let (root, [process, thread]) = (self.world.root, child.masks);
        self.brings(root);
        let slots_and_masks = slot | (slot + 1) << 16 | process << 32 | thread << 37;
        let shares = [2 << 32 | 16, child.notifications << 42];
        let begun = [handle(0), slots_and_masks, shares[0], shares[1], 1];
        if let Err(error) = self.world.fixture.begins(begun) {
            return Err(shown(Err(error)));
        }
        let [interactive, background] = child.amounts;
        let grants = child.grants.iter().map(|grant| (SPAWN_GRANT, &grant[..]));
        let segments: [(u64, &[u64]); 2] = [
            (SPAWN_SEGMENT, &[0, 0x1000, TEXT, 0x1000, 5]),
            (SPAWN_SEGMENT, &[0x1000, 100, TEXT + 0x1000, 0x1000, 6]),
        ];
        for (number, arguments) in grants.chain(segments) {
            let given = self.calls(root, number, arguments);
            assert_eq!(given, [0; 6], "{number:#x} {arguments:x?}");
        }
        let commit = [handle(0), TEXT, 0x101, 0, interactive, background];
        let [status, process, thread, ..] = self.calls(root, SPAWN_COMMIT, &commit);
        assert_eq!(status, 0, "a commit");
        Ok([process, thread])
    }

    /// Calls the entry and, when the state is to be compared, notes whether it left every field.
    fn leaves<T>(&mut self, entry: impl FnOnce(&mut World) -> T) -> T {
        if !self.compares {
            return entry(&mut self.world);
        }
        let before = (self.world.fixture.state(), self.world.fixture.records());
        let given = entry(&mut self.world);
        let after = (self.world.fixture.state(), self.world.fixture.records());
        self.left = Some(after == before);
        given
    }

    /// The output of the step, an entry or a read, or none for one that the notation does not
    /// allow.
    pub(crate) fn step(&mut self, step: &str) -> Option<String> {
        let (name, inner) = step.strip_suffix(')')?.split_once('(')?;
        let arguments: Vec<&str> = inner.split(',').filter(|part| !part.is_empty()).collect();
        let output = match (name, &arguments[..]) {
            ("expire", [time]) => self.expires(value(time)?),
            ("round", []) => self.round()?,
            ("rounds", [rounds]) => {
                for _ in 0..value(rounds)? {
                    self.round()?;
                }
                "ok".into()
            }
            _ => match self.read(name, &arguments) {
                Some(read) => return Some(read),
                None => self.call(name, &arguments)?,
            },
        };
        self.settles();
        Some(output)
    }

    /// Notes what the waits that have ended since the last step wrote. One that ended without a
    /// result has left the registers of its call.
    fn settles(&mut self) {
        let (world, mut waits) = (&self.world, core::mem::take(&mut self.waits));
        let root = &world.fixture.root;
        waits.retain(|wait| {
            root.objects
                .resolve(wait.thread, ObjectKind::Thread)
                .is_ok()
        });
        for wait in waits.iter_mut().filter(|wait| wait.result.is_none()) {
            let (thread, process) = (wait.thread, self.world.root.process);
            let given = world.registers(Party { thread, process });
            if !self.waiting(thread) && given[..2] != wait.call {
                wait.result = Some(ended(given));
            }
        }
        self.waits = waits;
    }

    /// Whether the thread is in a wait.
    fn waiting(&self, thread: ObjectRef) -> bool {
        let (calls, copies) = (&self.world.fixture.root.calls, &*self.world.fixture.waits);
        calls.waits.waiting(copies, thread).kind != WaitKind::None
    }

    /// The end of the waits whose deadline has passed at the time: the processes whose wait has
    /// ended.
    fn expires(&mut self, time: u64) -> String {
        self.at(time);
        let pending = |replay: &Replay| -> Vec<ObjectRef> {
            let pending = replay.waits.iter().filter(|wait| wait.result.is_none());
            pending.map(|wait| wait.thread).collect()
        };
        let before = pending(self);
        self.world.returns();
        self.settles();
        let after = pending(self);
        let processes = &self.world.fixture.root.slots.processes;
        let settled = before.iter().filter(|thread| !after.contains(thread));
        let names = settled.filter_map(|thread| processes[thread.slot as usize]);
        format!(
            "settled={}",
            listed(names.map(|process| self.name(process)))
        )
    }

    /// The output of a call by the process that the first argument names. A call with a time has
    /// it last. The thread of the process is dispatched first, unless the process has ended or the
    /// step is what the test itself does.
    fn call(&mut self, name: &str, arguments: &[&str]) -> Option<String> {
        let (who, mut arguments) = arguments.split_first()?;
        let who = self.party(who)?;
        let timed = "exit fault kill kill_first kill_held reap watch wait signal sleep";
        if timed.split(' ').any(|timed| timed == name) {
            let (time, others) = arguments.split_last()?;
            self.at(value(time)?);
            arguments = others;
        }
        let root = &mut self.world.fixture.root;
        let alive = is_alive(&mut root.objects, &root.slots.records, who.process);
        if alive && !matches!(name, "acknowledge" | "fill" | "send") {
            self.brings(who);
        }
        if (name, arguments) == ("fault", &["DataTranslation"]) {
            let record = FaultRecord::DataTranslation(0x1000);
            return Some(ends(self.leaves(|w| w.fault(who.process, record))));
        }
        if let ("send", [source, rights, to, slot]) = (name, arguments) {
            let parties = [who, self.party(to)?];
            let given = [source, rights, slot].map(|text| value(text));
            let [source, rights, slot] = given;
            self.world.give(parties, source?, rights?, slot?);
            return Some("ok".into());
        }
        let values: Option<Vec<u64>> = arguments.iter().map(|text| value(text)).collect();
        let values = values?;
        Some(match (name, &values[..]) {
            ("exit", &[code]) => shown_step(self.leaves(|w| w.exit(who, code))),
            ("kill" | "kill_first" | "kill_held", &[process]) => self.kills(name, who, process),
            ("acknowledge", &[process]) => {
                let target = object(&self.world.fixture, who.process.slot, process & 0xffff);
                self.world.execute();
                shown_step(self.world.acknowledge(target))
            }
            ("reap", &[process]) => shown(self.leaves(|w| w.reap(who, process)).map(|()| 0)),
            ("query", &[process, selector]) => {
                match self.leaves(|w| w.query(who, process, selector)) {
                    Ok(status) => shown_status(status),
                    Err(error) => shown(Err(error)),
                }
            }
            ("watch", &[process, notification, bits]) => {
                let handles = [process, notification];
                shown(self.leaves(|w| w.watch(who, handles, bits)).map(|()| 0))
            }
            ("spawn", &[slot, next]) if next == slot + 1 && who == self.world.root => {
                match self.spawns(slot, newborn(0, [10, 5])) {
                    Ok(made) => format!("ok {}", made.map(handle_name).join(" ")),
                    Err(refused) => refused,
                }
            }
            ("derive", &[source, rights, slot]) => shown(self.derives(who, source, rights, slot)),
            ("create_notification", &[_, _]) => {
                result(self.calls(who, CREATE_NOTIFICATION, &values))
            }
            ("close", &[_]) => result(self.calls(who, CLOSE, &values)),
            ("revoke", &[_]) => result(self.calls(who, REVOKE, &values)),
            ("signal", &[_, _]) => result(self.calls(who, SIGNAL, &values)),
            ("wait", &[notification, deadline]) => self.waits(who, notification, deadline),
            ("sleep", &[deadline]) => {
                let call = [BOOT + deadline * TICK];
                assert_eq!(self.calls(who, SLEEP, &call)[..1], call);
                "ok".into()
            }
            ("pages", &[pages]) => {
                let [status, start, ..] = self.calls(who, RESERVE, &[0, pages]);
                assert_eq!((status, start), (0, VM_START));
                result(self.calls(who, COMMIT_PAGES, &[start, pages]))
            }
            ("fill", &[pages, byte]) => {
                for page in 0..pages {
                    let frame = self.frame(who, page)?;
                    self.world.frames[frame] = byte as u8;
                }
                "ok".into()
            }
            _ => return None,
        })
    }

    /// A kill by the handle: the output of its first execution, of its first plan, which the
    /// test holds, or of its result, for which each plan is executed.
    fn kills(&mut self, name: &str, who: Party, process: u64) -> String {
        let target = object(&self.world.fixture, who.process.slot, process & 0xffff);
        for _ in 0..1000 {
            let given = self.leaves(|w| w.kill(who, process));
            let plan = self.world.held.is_some() && given.is_ok();
            let goes_on = match name {
                "kill" => plan || given == Ok(Step::Again),
                "kill_held" => given == Ok(Step::Again),
                _ => false,
            };
            if !goes_on {
                return shown_step(given);
            }
            self.world.follows(target);
            self.brings(who);
        }
        panic!("a kill without an end");
    }

    /// `derive` without a badge, in a write set of its own.
    fn derives(
        &mut self,
        who: Party,
        source: u64,
        rights: u64,
        slot: u64,
    ) -> Result<u64, CapabilityError> {
        let f = &mut *self.world.fixture;
        let (objects, buffer, source) = (&f.root.objects, &mut f.buffers.buffer, Handle(source));
        let tables = &mut f.root.capabilities;
        let made = tables.derive(objects, buffer, who.process, source, rights, slot, 0);
        assert_eq!(f.finish(made.is_ok(), FaultPoint::NONE), Ok(()));
        made.map(|made| made.0)
    }

    /// A wait on the notification, with a deadline unless it is 0: that it blocks, or its result.
    fn waits(&mut self, who: Party, notification: u64, deadline: u64) -> String {
        let deadline = match deadline {
            0 => u64::MAX,
            _ => BOOT + deadline * TICK,
        };
        let call = [notification, deadline];
        let given = self.calls(who, WAIT, &call);
        let blocks = self.waiting(who.thread);
        let output = ended(given);
        self.waits.retain(|wait| wait.thread != who.thread);
        self.waits.push(Waited {
            thread: who.thread,
            call,
            result: (!blocks).then(|| output.clone()),
        });
        if blocks { "blocks".into() } else { output }
    }

    /// A round of `joins-14` and its output, or the first output of another kind than that of
    /// the first round.
    fn round(&mut self) -> Option<String> {
        let (time, made) = (self.time, self.spawns(2, P).ok()?);
        self.named("P", 2);
        let [process, thread] = made.map(handle_name);
        let mut output = String::new();
        for step in [
            format!("watch(R,{process},4@1,1,{time})"),
            format!("wait(R,4@1,0,{time})"),
            format!("exit(P,0,{})", time + 1),
            format!("kill(R,{process},{})", time + 2),
            format!("reap(R,{process},{})", time + 2),
            format!("close(R,{process})"),
            format!("close(R,{thread})"),
        ] {
            let given = self.step(&step)?;
            if given.starts_with("err=") && output.is_empty() {
                output = given;
            }
        }
        if output.is_empty() {
            let result = self.read("result", &["R"])?;
            output = format!("{result} {}", self.resources(true));
        }
        let first = self.first_round.get_or_insert_with(|| output.clone());
        if *first != output {
            self.other_round.get_or_insert(output.clone());
        }
        Some(self.other_round.clone().unwrap_or(output))
    }

    /// The usages of the process slot by item, those that a share limits.
    fn usages(&self, state: &State, process: u32) -> String {
        let [children, endpoints, notifications, _, committed, loaded, _] = state.slots[0]
            [process as usize]
            .2
            .map(|item| item.ordinary + item.control);
        format!(
            "child_processes={children} endpoints={endpoints} notifications={notifications} \
             committed_pages={committed} loaded_pages={loaded}"
        )
    }

    /// The usages of the root, with its page tables when `tables`, and what is free.
    fn resources(&self, tables: bool) -> String {
        let (state, root) = (self.world.fixture.state(), self.world.root.process.slot);
        let items = state.slots[0][root as usize].2;
        let usages = self.usages(&state, root);
        let tables = tables.then(|| format!(" page_tables={}", items[6].ordinary));
        let [processes, threads, endpoints, notifications, ..] = state.counts.map(|pool| pool.free);
        format!(
            "{usages} capability_slots={}{} free_processes={processes} free_threads={threads} \
             free_endpoints={endpoints} free_notifications={notifications} {} {}",
            items[3].ordinary,
            tables.unwrap_or_default(),
            self.free_frames(),
            self.free_asids(),
        )
    }

    /// The free frames of the page pool.
    fn free_frames(&self) -> String {
        format!("free_frames={}", self.world.fixture.root.pool.free())
    }

    /// The ASIDs that no space holds, of as many as there are process slots.
    fn free_asids(&self) -> String {
        let asids = format!("{:?}", self.world.fixture.root.asids);
        let held = asids.matches("held: true").count();
        format!("free_asids={}", self.world.fixture.segments.len() - held)
    }

    /// The frame that the page of the VM window of the process maps, by its number.
    fn frame(&self, who: Party, page: u64) -> Option<usize> {
        let (fixture, slot) = (&self.world.fixture, who.process.slot);
        let base = fixture.root.tables.segment(slot)?;
        let tables = &fixture.segments[slot as usize].tables;
        let leaf = tables
            .lookup_page(VM_START + 0x1000 * page, base, BITS)
            .ok()?;
        let address = leaf & 0xffff_ffff_f000;
        Some(((address - fixture.root.pool.range().0) / 0x1000) as usize)
    }

    /// The segment whose tables, at its own base, map the instructions of the image of a child
    /// into the address space of the process.
    fn segment(&self, who: Party) -> Option<u32> {
        let (fixture, slot) = (&self.world.fixture, who.process.slot);
        let base = fixture.root.tables.segment(slot)?;
        let tables = &fixture.segments[slot as usize].tables;
        tables.lookup_page(TEXT, base, BITS).ok()?;
        Some(slot)
    }

    /// Where the thread stands with the scheduler. One that is neither in a queue nor the current
    /// one is blocked when the scheduler would take it back.
    fn scheduled(&mut self, thread: ObjectRef) -> &'static str {
        let (now, f) = (self.world.now, &mut *self.world.fixture);
        if scheduler::running(&f.queues).is_some_and(|running| running.thread == thread) {
            return "running";
        }
        let (threads, _) = f.queues.admitted();
        if threads
            .iter()
            .any(|(of, ready, ..)| *of == thread && *ready)
        {
            return "ready";
        }
        let (objects, buffer) = (&f.root.objects, &mut f.buffers.buffer);
        let blocked = scheduler::enqueue(&mut f.queues, &f.ledger, objects, buffer, thread, now);
        assert_eq!(f.finish(false, FaultPoint::NONE), Ok(()));
        ["removed", "blocked"][blocked.is_ok() as usize]
    }

    /// The output of a read, or none for a step that is no read.
    fn read(&mut self, name: &str, arguments: &[&str]) -> Option<String> {
        match (name, arguments) {
            ("unchanged", []) => return Some(["changed", "unchanged"][self.left? as usize].into()),
            ("resources", []) => return Some(self.resources(false)),
            ("free_frames", []) => return Some(self.free_frames()),
            ("free_asids", []) => return Some(self.free_asids()),
            ("object", [pool, slot]) => {
                let pools = ["process", "thread", "endpoint", "notification"];
                let pool = pools.iter().position(|named| named == pool)?;
                let state = self.world.fixture.state();
                let (standing, generation, ..) = state.slots[pool].get(value(slot)? as usize)?;
                let (standing, owner) = match standing {
                    SlotState::Free => ("free", String::new()),
                    SlotState::Allocated(ObjectOwner::Process(owner)) => {
                        ("allocated", format!(" owner={}", self.name(*owner)))
                    }
                    SlotState::Allocated(_) => ("allocated", " owner=kernel".into()),
                    _ => ("retired", String::new()),
                };
                return Some(format!("state={standing} generation={generation}{owner}"));
            }
            ("word", [notification]) => {
                let notification = self.reference(notification)?;
                let objects = &self.world.fixture.root.objects;
                objects
                    .resolve(notification, ObjectKind::Notification)
                    .ok()?;
                return Some(format!("word={}", self.world.notified(notification).0));
            }
            _ => {}
        }
        let (who, arguments) = arguments.split_first()?;
        let who = self.party(who)?;
        let (slot, root) = (who.process.slot, &self.world.fixture.root);
        Some(match (name, arguments) {
            ("usages", []) => self.usages(&self.world.fixture.state(), slot),
            ("scheduled", []) => self.scheduled(who.thread).into(),
            ("result", []) => {
                let wait = self.waits.iter().find(|wait| wait.thread == who.thread);
                let result = wait.and_then(|wait| wait.result.clone());
                result.unwrap_or("none".into())
            }
            ("context", []) => {
                initial_context(&self.world.fixture, who.thread).unwrap_or("other".into())
            }
            ("progress", []) => {
                let (phase, given) = match self.world.phase(who.process) {
                    Phase::None => return None,
                    Phase::Devices => ("1", false),
                    Phase::Endpoints(_) => ("2", false),
                    Phase::Bindings(_) => ("3", false),
                    Phase::Notifications(_) => ("4", false),
                    Phase::Table(_) => ("5", false),
                    Phase::Asid(given) => ("6a", given),
                    Phase::Tables(given) => ("6b", given),
                    Phase::Frames => ("6c", self.world.held.is_some()),
                    Phase::Release => ("6d", false),
                    Phase::Children => ("7", false),
                };
                format!("phase={phase} plan={}", ["none", "given"][given as usize])
            }
            ("space", []) => {
                let space = root.slots.spaces[slot as usize]?;
                let plan = root.asids.release_plan(&space).ok()?;
                format!("asid={} segment={}", plan.asid(), self.segment(who)?)
            }
            ("bytes", [pages]) => {
                let frames: Option<Vec<usize>> = (0..value(pages)?)
                    .map(|page| self.frame(who, page))
                    .collect();
                let bytes = frames?.into_iter().map(|frame| self.world.frames[frame]);
                format!("bytes={}", listed(bytes.map(|byte| format!("{byte:#x}"))))
            }
            ("watches", []) => {
                let held = records::watches(&root.slots.records, slot);
                let held = held.iter().enumerate().filter(|(_, held)| held.bits != 0);
                let held = held.map(|(position, held)| {
                    format!("{position}:{}({})", self.name(held.notification), held.bits)
                });
                format!("watches={}", listed(held))
            }
            ("lookup", [handle, "thread", rights]) => {
                let (handle, rights) = (Handle(value(handle)?), Rights(value(rights)? as u8));
                let (tables, kind) = (&root.capabilities, ObjectKind::Thread);
                match tables.lookup(&root.objects, who.process, handle, kind, rights) {
                    Ok(found) => format!("ok {}", self.name(found.object)),
                    Err(error) => shown(Err(error)),
                }
            }
            _ => return None,
        })
    }
}

/// The parts joined by commas, or `-` without one.
fn listed(parts: impl Iterator<Item = String>) -> String {
    let parts: Vec<String> = parts.collect();
    if parts.is_empty() {
        return "-".into();
    }
    parts.join(",")
}

/// What an entry gives that ends a process.
fn ends(step: Step) -> String {
    match step {
        Step::NoReturn => "ends".into(),
        Step::Halt => "halt".into(),
        Step::Again => "again".into(),
        Step::Done => "ok".into(),
        Step::Release(_) => "plan=release".into(),
        Step::Reset(..) => "plan=reset".into(),
        Step::Zero(_) => "plan=zero".into(),
        Step::Failed(error) => format!("failed={error:?}"),
    }
}

/// The same, or the error of a refusal.
fn shown_step(given: Made<Step>) -> String {
    match given {
        Ok(step) => ends(step),
        Err(error) => shown(Err(error)),
    }
}

/// The results of a query. The reason and the code are left out when both are 0.
fn shown_status(status: Status) -> String {
    match status {
        Status::State {
            state,
            reason,
            code,
            ..
        } => {
            let state = ["Alive", "Dying", "Dead"][state as usize];
            let named = ["none", "Exited", "Killed", "Faulted"][reason as usize];
            match (reason, code) {
                (0, 0) => format!("ok state={state}"),
                _ => format!("ok state={state} reason={named} code={code}"),
            }
        }
        Status::Fault {
            cause,
            flags,
            ec,
            address,
        } => format!("ok cause={cause} flags={flags} ec={ec:#x} address={address:#x}"),
    }
}

/// The registers of a call through the dispatch: `ok`, with the handle in `x1` when it is not 0,
/// or the number of the status, which no line has as its output.
fn result(given: [u64; 6]) -> String {
    match given {
        [0, 0, 0, 0, 0, 0] => "ok".into(),
        [0, made, 0, 0, 0, 0] => format!("ok {}", handle_name(made)),
        _ => format!("status={given:?}"),
    }
}

/// The registers of a wait that has ended.
fn ended(given: [u64; 6]) -> String {
    match given {
        [0, bits, 0, 0, 0, 0] => format!("ok bits={bits}"),
        [11, 0, 0, 0, 0, 0] => "timeout".into(),
        [13, 0, 0, 0, 0, 0] => "peer-closed".into(),
        [15, 0, 0, 0, 0, 0] => "revoked".into(),
        _ => format!("status={given:?}"),
    }
}

/// The output of a case, or none for an input that the notation does not allow.
fn case(input: &str) -> Option<String> {
    let (fixture, rest) = input.strip_prefix("fixture=")?.split_once(" do=")?;
    let (steps, call) = rest.split_once(" call=")?;
    let mut replay = Replay::of(fixture)?;
    let steps: Vec<&str> = steps.split(';').filter(|step| *step != "-").collect();
    for (index, step) in steps.iter().enumerate() {
        replay.compares = call == "unchanged()" && index + 1 == steps.len();
        replay.step(step)?;
    }
    replay.step(call)
}

/// Every line of the file gives its expected output.
#[test]
fn the_vectors_of_the_lifecycle_give_their_expected_outputs() {
    replays("objects-capabilities/lifecycle", 244, |_, input| {
        case(input)
    });
}
