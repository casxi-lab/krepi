//! The frozen vectors of the component, `creation.vectors` below
//! `verification/vectors/objects-capabilities/`. Each input is read in the vector notation
//! of the specification, its steps are made on its fixture, and the output is compared with
//! the expected output of the line. The fixtures, the values and the outputs that the
//! vectors of the module `lifecycle` have as well are shared with them, and so is the walk
//! through a vector file, which writes the outputs to a result file.
//!
//! Feature: krepi.kernel.creation
//! Feature: krepi.kernel.root
//!
//! All 170 lines of the file are here. The kill and the reap of a process are the entries of
//! the module `lifecycle`, called without a dispatch, with every plan executed.

use super::commit::Call;
use super::*;
use crate::capabilities::Rights;
use crate::ipc::{self, Returned};
use crate::lifecycle::tests::world::{World, object};
use crate::waits::{Outcome, Party};

/// The steps that make the fixture `child` from `start`: the boot of the root and the
/// creation of P with its thread S.
const CHILD: [&str; 5] = [
    "boot_root()",
    "spawn_begin(0@1,0x1ff00030002,0x200000010,0x0,1)",
    "spawn_segment(0,4096,0x4020000000,4096,5)",
    "spawn_segment(4096,100,0x4020001000,4096,6)",
    "spawn_commit(0@1,0x4020000000,0x101,0,20,10)",
];

/// The segments of the root of the notation: a page of instructions, and three
/// pages for writing after it with the bytes of one.
const SEGMENTS_OF_START: [[u64; 5]; 2] = [
    [1, 1, 0x1000, 0x1000, ENTRY],
    [3, 2, 0x1000, 0x3000, ENTRY + 0x1000],
];

/// The state of a case.
struct Replay {
    world: World,
}

/// The fixture `start`, on the tables of the record: the state before the boot, with the
/// budgets, the limits, the bundle of 9 pages and the time that the notation fixes, and
/// with segments of as many tables as a set has.
pub(crate) fn start(record: [u32; 12]) -> Fixture {
    let capacities = capacities_of(record, KERNEL_TABLES as u64);
    let mut fixture = Fixture::sized(record, VM_PART, capacities);
    let parameters = Parameters {
        replenish_period: 100,
        control_cap: 20,
        interactive_cap: 50,
        background_cap: 20,
        kernel_margin: 10,
    };
    fixture.ledger = Ledger::new(parameters, 1_000_000, 1000).expect("the ledger");
    fixture.plan = plan(&SEGMENTS_OF_START, 9);
    fixture.committed = 128;
    fixture.root.limits = loader::Limits {
        image_segments: 4,
        image_private_pages: 8,
        image_stack_pages: 1,
        root_private_pages: 64,
        ..LIMITS
    };
    fixture.now = 1000;
    set_free(&mut fixture, 32);
    fixture
}

/// Gives the root a page pool of `pages` frames, each free.
fn set_free(fixture: &mut Fixture, pages: u32) {
    let processes = fixture.segments.len() as u32;
    let words = std::vec![0; (4 * pages + 2 * processes) as usize].leak();
    fixture.root.pool = vm::Pool::new(FRAMES, pages, words, processes);
}

/// An argument: a number, in decimal or in hexadecimal after `0x`; a handle,
/// `<slot>@<generation>`; or rights, whose names are joined by `+`.
pub(crate) fn value(text: &str) -> Option<u64> {
    if let Some((slot, generation)) = text.split_once('@') {
        return Some(value(generation)? << 16 | value(slot)?);
    }
    if let Some(digits) = text.strip_prefix("0x") {
        return u64::from_str_radix(digits, 16).ok();
    }
    if let Ok(number) = text.parse() {
        return Some(number);
    }
    text.split('+').try_fold(0, |mask, name| {
        let bit = match name {
            "observe" | "send" | "signal" => 1,
            "control" | "receive" | "wait" => 2,
            "grant" => 4,
            "revoke" => 8,
            "create" => 16,
            _ => return None,
        };
        Some(mask | bit)
    })
}

/// The kind of the name, with its pool, of those that the cases name.
fn kind(text: &str) -> Option<(ObjectKind, Pool)> {
    match text {
        "process" => Some((ObjectKind::Process, Pool::Process)),
        "thread" => Some((ObjectKind::Thread, Pool::Thread)),
        "endpoint" => Some((ObjectKind::Endpoint, Pool::Endpoint)),
        "notification" => Some((ObjectKind::Notification, Pool::Notification)),
        _ => None,
    }
}

/// The references that the cases write, by their names, the thread of the root by
/// its numbers.
const NAMES: [(&str, ObjectRef); 6] = [
    ("R", ROOT),
    ("P", first(1)),
    ("2:7:1", THREAD),
    ("S", first(2)),
    ("E", first(3)),
    ("N", first(4)),
];

/// The first object of the lowest slot of the pool.
const fn first(pool: u64) -> ObjectRef {
    ObjectRef {
        pool,
        slot: 0,
        generation: 1,
    }
}

/// The reference of the name.
fn reference(text: &str) -> Option<ObjectRef> {
    let named = NAMES.iter().find(|(name, _)| *name == text)?;
    Some(named.1)
}

/// The name of the reference.
fn name(object: ObjectRef) -> Option<&'static str> {
    let named = NAMES.iter().find(|(_, named)| *named == object)?;
    Some(named.0)
}

/// `ok`, with the handle after it when it is not 0, or the innermost name of the
/// error.
pub(crate) fn shown<E: core::fmt::Debug>(result: Result<u64, E>) -> String {
    match result {
        Ok(0) => "ok".into(),
        Ok(handle) => format!("ok {}", handle_name(handle)),
        Err(error) => {
            let text = format!("{error:?}");
            let innermost = text.rsplit('(').next().expect("a name");
            format!("err={}", innermost.trim_end_matches(')'))
        }
    }
}

/// The handle in the notation.
pub(crate) fn handle_name(handle: u64) -> String {
    format!("{}@{}", handle & 0xffff, handle >> 16)
}

impl Replay {
    /// The fixture of the name.
    fn of(fixture: &str) -> Option<Replay> {
        let root = Party {
            thread: THREAD,
            process: ROOT,
        };
        let world = World::of(Box::new(start(RECORD)), root, 1000);
        let mut replay = Replay { world };
        if fixture == "child" {
            for step in CHILD {
                assert!(replay.step(step)?.starts_with("ok"), "{step}");
            }
        }
        (fixture == "child" || fixture == "start").then_some(replay)
    }

    /// The output of the step, a call or a read, or none for one that the notation
    /// does not allow or that no case above has.
    fn step(&mut self, step: &str) -> Option<String> {
        let (name, inner) = step.strip_suffix(')')?.split_once('(')?;
        let arguments: Vec<&str> = inner.split(',').collect();
        match (name, &arguments[..]) {
            ("object" | "endpoint" | "notification" | "slot" | "count" | "usage" | "counts", _) => {
                self.read(name, &arguments)
            }
            ("context", [thread]) => initial_context(&self.world.fixture, reference(thread)?),
            ("leave_alive", ["P"]) => {
                states::set_dying(&mut self.world.fixture.root.slots.records, first(1).slot);
                Some("ok".into())
            }
            ("set_generations", [named, generation]) => {
                let objects = &mut self.world.fixture.root.objects;
                objects.set_generations(kind(named)?.1, value(generation)?);
                Some("ok".into())
            }
            ("set_free", [pages]) => {
                set_free(&mut self.world.fixture, value(pages)? as u32);
                Some("ok".into())
            }
            ("call", ["R", endpoint]) => self.call(value(endpoint)?),
            ("kill", [process]) => {
                let (root, process) = (self.world.root, value(process)?);
                let target = object(&self.world.fixture, ROOT.slot, process & 0xffff);
                self.world.kills(root, process, target);
                Some("ok".into())
            }
            ("reap", [process]) => {
                let reaped = self.world.reap(self.world.root, value(process)?);
                Some(shown(reaped.map(|()| 0)))
            }
            ("drain", [endpoint]) => {
                let bound = self.world.fixture.bound(reference(endpoint)?)?;
                Some(format!("drained bound={}", self::name(bound)?))
            }
            ("lookup", [handle, named, mask]) => {
                let (tables, objects) = (
                    &self.world.fixture.root.capabilities,
                    &self.world.fixture.root.objects,
                );
                let (handle, mask) = (Handle(value(handle)?), Rights(value(mask)? as u8));
                let found = tables.lookup(objects, ROOT, handle, kind(named)?.0, mask);
                Some(shown(found.map(|_| 0)))
            }
            ("boot_root", [""]) => {
                let booted = self.world.fixture.boots();
                if booted.is_ok() {
                    self.world.fixture.complete();
                }
                Some(shown(booted.map(|_| 0)))
            }
            _ => self.operation(
                name,
                arguments.into_iter().map(value).collect::<Option<_>>()?,
            ),
        }
    }

    /// The output of a call of an operation by the root.
    fn operation(&mut self, name: &str, values: Vec<u64>) -> Option<String> {
        let state = &mut self.world.fixture;
        Some(match (name, &values[..]) {
            ("create_endpoint", &[create, thread, slot]) => {
                let made = state.creates(Pool::Endpoint, [create, thread, slot]);
                shown(made.map(|made| made.0))
            }
            ("create_notification", &[create, slot]) => {
                let made = state.creates(Pool::Notification, [create, 0, slot]);
                shown(made.map(|made| made.0))
            }
            ("spawn_begin", _) => shown(state.begins(values.try_into().ok()?).map(|()| 0)),
            ("spawn_segment", _) => shown(state.spawn_segment(values.try_into().ok()?).map(|()| 0)),
            ("spawn_commit", &[create, entry, classes, control, interactive, background]) => {
                let call = Call {
                    creator: THREAD,
                    create,
                    entry,
                    classes,
                    amounts: [control, interactive, background],
                };
                match state.commits(call) {
                    Ok(None) => format!("ok {}", state.completes().map(handle_name).join(" ")),
                    Ok(Some(error)) | Err(error) => shown(Err(error)),
                }
            }
            ("derive", &[source, mask, slot]) => {
                shown(state.try_derive(source, mask, slot).map(|made| made.0))
            }
            ("close", &[handle]) => shown(state.close(handle).map(|()| 0)),
            _ => return None,
        })
    }

    /// The outcome of `ipc::call` of the root with the words 0, whose endpoint is
    /// served when P is alive, when the call ends at once with `PeerClosed`.
    fn call(&mut self, endpoint: u64) -> Option<String> {
        let state = &mut self.world.fixture;
        let root = &mut state.root;
        let calls = &*root.calls;
        let served = lifecycle::is_alive(&mut root.objects, &root.slots.records, first(1));
        let caller = ipc::Party {
            thread: THREAD,
            process: ROOT,
        };
        let called = ipc::call(
            &calls.ipc,
            state.copies,
            &calls.waits,
            state.waits,
            &mut root.capabilities,
            &mut state.queues,
            &mut state.ledger,
            &mut root.objects,
            &mut state.buffers.buffer,
            caller,
            endpoint,
            [0; 2],
            0,
            None,
            served,
            state.now,
        );
        assert_eq!(state.finish(called.is_ok(), FaultPoint::NONE), Ok(()));
        match called {
            Ok(Returned::Results(Outcome::PeerClosed)) => Some("PeerClosed".into()),
            _ => None,
        }
    }

    /// The output of a read.
    fn read(&mut self, name: &str, arguments: &[&str]) -> Option<String> {
        let state = self.world.fixture.state();
        let root = &state.slots[0][ROOT.slot as usize];
        let slot_of = |text: &str| text.parse::<usize>().ok();
        Some(match (name, arguments) {
            ("object", [named, slot]) => {
                let pool = kind(named)?.1 as usize;
                let (standing, generation, _, _) = state.slots[pool].get(slot_of(slot)?)?;
                match standing {
                    SlotState::Free => format!("state=free generation={generation}"),
                    SlotState::Allocated(ObjectOwner::Process(owner)) => {
                        let owner = self::name(*owner)?;
                        format!("state=allocated generation={generation} owner={owner}")
                    }
                    _ => return None,
                }
            }
            ("endpoint", ["0"]) => {
                let endpoint = reference("E")?;
                let quiet = self.world.fixture.root.calls.ipc.is_quiet(endpoint);
                let bound = self::name(self.world.fixture.bound(endpoint)?)?;
                quiet.then(|| format!("bound={bound} queue=empty receiver=none"))?
            }
            ("notification", ["0"]) => {
                let (calls, copies) = (&self.world.fixture.root.calls, &self.world.fixture.waits);
                let (word, queues) = calls.waits.notified(copies, reference("N")?);
                let empty = queues.iter().all(Vec::is_empty);
                empty.then(|| format!("word={word} waiters=empty direct=empty"))?
            }
            ("slot", ["R", slot]) => {
                let slots = state.entries.len() / 4;
                let words = state.entries[ROOT.slot as usize * slots + slot_of(slot)?].words;
                let object = ObjectRef {
                    pool: words[4],
                    slot: words[5] as u32,
                    generation: words[6],
                };
                let named = match self::name(object)? {
                    "E" => ["send", "receive", "grant", "revoke"],
                    _ => ["signal", "wait", "grant", "revoke"],
                };
                let held = (0..4).filter(|bit| words[3] >> (8 + bit) & 1 == 1);
                let held: Vec<&str> = held.map(|bit| named[bit]).collect();
                let (object, held) = (self::name(object)?, held.join("+"));
                (words[0] == 1).then(|| format!("object={object} rights={held}"))?
            }
            ("count", [object]) => {
                let root = &self.world.fixture.root;
                let count = root.capabilities.count(&root.objects, reference(object)?);
                format!("count={}", count.ok()?)
            }
            ("usage", ["R", "endpoints"]) => format!("usage={}", root.2[1].ordinary),
            ("usage", ["R", "notifications"]) => format!("usage={}", root.2[2].ordinary),
            ("counts", [named]) => {
                let counts = state.counts[kind(named)?.1 as usize];
                let (free, allocated) = (counts.free, counts.allocated);
                let retired = counts.retired;
                format!("free={free} allocated={allocated} retired={retired}")
            }
            _ => return None,
        })
    }
}

/// The initial context of the live thread, when its context is one.
pub(crate) fn initial_context(fixture: &Fixture, thread: ObjectRef) -> Option<String> {
    let root = &fixture.root;
    let live = root.objects.resolve(thread, ObjectKind::Thread);
    live.ok()?;
    let context = &root.slots.contexts[thread.slot as usize];
    let (entry, top) = (context.elr, context.sp);
    let initial = registers(&Context::new(entry, top));
    (registers(context) == initial).then(|| format!("Context::new({entry:#x},{top:#x})"))
}

/// The output of a case, or none for an input that the notation does not allow.
/// `unchanged()` compares the whole state with that before the last of the earlier
/// steps, and `unchanged(S)` the slot of S with that of the fixture.
fn case(input: &str) -> Option<String> {
    let (fixture, rest) = input.strip_prefix("fixture=")?.split_once(" do=")?;
    let (steps, call) = rest.split_once(" call=")?;
    let mut replay = Replay::of(fixture)?;
    let created = replay.world.fixture.state();
    let mut before = (replay.world.fixture.state(), replay.world.fixture.records());
    for step in steps.split(';').filter(|step| *step != "-") {
        before = (replay.world.fixture.state(), replay.world.fixture.records());
        replay.step(step)?;
    }
    let unchanged = match call {
        "unchanged()" => (replay.world.fixture.state(), replay.world.fixture.records()) == before,
        "unchanged(S)" => replay.world.fixture.state().slots[1][0] == created.slots[1][0],
        _ => return replay.step(call),
    };
    Some(if unchanged { "unchanged" } else { "changed" }.into())
}

/// Compares the output of each case of the vector file `<name>.vectors`, which has `lines`
/// of them, with the expected one; the case gets its id and its input. When
/// `KREPI_VECTOR_RESULTS` names a directory, the outputs are written to `<name>.results`
/// below it, in the order of the file.
pub(crate) fn replays(
    name: &str,
    lines: usize,
    mut case: impl FnMut(&str, &str) -> Option<String>,
) {
    let vectors = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../verification/vectors");
    let file = std::fs::read_to_string(vectors.join(format!("{name}.vectors")));
    let file = file.expect("the vector file");
    let (mut results, mut failed) = (String::new(), Vec::new());
    for line in file.lines().filter(|line| !line.starts_with('#')) {
        let fields: Vec<&str> = line.split('\t').collect();
        let &[id, input, expected] = &fields[..] else {
            panic!("the form of {line}");
        };
        let output = case(id, input).unwrap_or_else(|| "malformed".into());
        if output != expected {
            failed.push(format!("{id}: {output}, and not {expected}"));
        }
        results.push_str(&format!("{id}\t{output}\n"));
    }
    assert!(failed.is_empty(), "{failed:#?}");
    assert_eq!(results.lines().count(), lines);
    if let Some(directory) = std::env::var_os("KREPI_VECTOR_RESULTS") {
        let path = std::path::Path::new(&directory).join(format!("{name}.results"));
        std::fs::create_dir_all(path.parent().expect("a directory")).expect("the directory");
        std::fs::write(&path, results).expect("the result file");
    }
}

/// Every line of the file gives its expected output.
#[test]
fn the_vectors_of_the_entries_give_their_expected_outputs() {
    replays("objects-capabilities/creation", 170, |_, input| case(input));
}
