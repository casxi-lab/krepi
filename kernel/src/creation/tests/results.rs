//! The frozen vectors of the component that its entries reach, of
//! `verification/vectors/objects-capabilities/creation.vectors`. Each input is
//! read in the vector notation of the specification, its steps are made on its
//! fixture, and the output is compared with the expected output of the line. When
//! `KREPI_VECTOR_RESULTS` names a directory, the outputs are written to
//! `objects-capabilities/creation.results` below it.
//!
//! Feature: krepi.kernel.creation
//! Feature: krepi.kernel.root
//!
//! 153 of the 170 lines of the file are here; the 17 others, which need the end of a
//! process, follow (planned). Until every line is replayed, the contract names no
//! replay, and nothing compares the results.

use super::commit::Call;
use super::*;
use crate::capabilities::Rights;
use crate::ipc::{self, Party, Returned};
use crate::waits::Outcome;
use std::string::ToString;

/// The vector file of the component, below the repository root.
const VECTORS: &str = "verification/vectors/objects-capabilities/creation.vectors";

/// The cases that the entries give, by their vector, from the first to the last,
/// in the order of the file.
const CASES: [(&str, usize, usize); 17] = [
    ("endpoints-admission-1", 1, 7),
    ("endpoints-admission-2", 1, 5),
    ("endpoints-admission-3", 1, 34),
    ("endpoints-admission-4", 1, 6),
    ("endpoints-admission-6", 3, 7),
    ("endpoints-lifetime-1", 1, 11),
    ("endpoints-lifetime-2", 1, 5),
    ("notifications-admission-1", 1, 6),
    ("notifications-admission-2", 1, 1),
    ("notifications-admission-3", 1, 33),
    ("notifications-admission-4", 1, 6),
    ("notifications-admission-6", 1, 4),
    ("notifications-lifetime-1", 1, 11),
    ("notifications-lifetime-2", 1, 3),
    ("as-12", 1, 4),
    ("as-16", 1, 8),
    ("cx-12", 1, 4),
];

/// The steps that make the fixture `child` from `start`: the boot of the root and the
/// creation of P with its thread S.
const CHILD: [&str; 5] = [
    "boot_root()",
    "spawn_begin(0@1,0x1ff00030002,0x200000010,0x0,1)",
    "spawn_segment(0,4096,0x4020000000,4096,5)",
    "spawn_segment(4096,100,0x4020001000,4096,6)",
    "spawn_commit(0@1,0x4020000000,0x101,0,20,10)",
];

/// The result file below the directory of `KREPI_VECTOR_RESULTS`.
const RESULTS: &str = "objects-capabilities/creation.results";

/// The segments of the root of the notation: a page of instructions, and three
/// pages for writing after it with the bytes of one.
const SEGMENTS_OF_START: [[u64; 5]; 2] = [
    [1, 1, 0x1000, 0x1000, ENTRY],
    [3, 2, 0x1000, 0x3000, ENTRY + 0x1000],
];

/// The state of a case.
struct Replay {
    fixture: Fixture,
}

/// The fixture `start`: the state before the boot, with the budgets, the
/// limits, the bundle of 9 pages and the time that the notation fixes.
fn start() -> Fixture {
    let mut fixture = Fixture::new();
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
    let words = std::vec![0; 4 * pages as usize + 2 * 4].leak();
    fixture.root.pool = vm::Pool::new(FRAMES, pages, words, 4);
}

/// An argument: a number, in decimal or in hexadecimal after `0x`; a handle,
/// `<slot>@<generation>`; or rights, whose names are joined by `+`.
fn value(text: &str) -> Option<u64> {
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
fn shown<E: core::fmt::Debug>(result: Result<u64, E>) -> String {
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
fn handle_name(handle: u64) -> String {
    format!("{}@{}", handle & 0xffff, handle >> 16)
}

impl Replay {
    /// The fixture of the name.
    fn of(fixture: &str) -> Option<Replay> {
        let mut replay = Replay { fixture: start() };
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
            ("context", [thread]) => self.context(reference(thread)?),
            ("leave_alive", ["P"]) => {
                states::set_dying(&mut self.fixture.root.slots.records, first(1).slot);
                Some("ok".into())
            }
            ("set_generations", [named, generation]) => {
                let objects = &mut self.fixture.root.objects;
                objects.set_generations(kind(named)?.1, value(generation)?);
                Some("ok".into())
            }
            ("set_free", [pages]) => {
                set_free(&mut self.fixture, value(pages)? as u32);
                Some("ok".into())
            }
            ("call", ["R", endpoint]) => self.call(value(endpoint)?),
            ("drain", [endpoint]) => {
                let bound = self.fixture.bound(reference(endpoint)?)?;
                Some(format!("drained bound={}", self::name(bound)?))
            }
            ("lookup", [handle, named, mask]) => {
                let (tables, objects) =
                    (&self.fixture.root.capabilities, &self.fixture.root.objects);
                let (handle, mask) = (Handle(value(handle)?), Rights(value(mask)? as u8));
                let found = tables.lookup(objects, ROOT, handle, kind(named)?.0, mask);
                Some(shown(found.map(|_| 0)))
            }
            ("boot_root", [""]) => {
                let booted = self.fixture.boots();
                if booted.is_ok() {
                    self.fixture.complete();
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
        let state = &mut self.fixture;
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
        let state = &mut self.fixture;
        let root = &mut state.root;
        let calls = &*root.calls;
        let caller = Party {
            thread: THREAD,
            process: ROOT,
        };
        let served = lifecycle::is_alive(&mut root.objects, &root.slots.records, first(1));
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
        let state = self.fixture.state();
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
                let quiet = self.fixture.root.calls.ipc.is_quiet(endpoint);
                let bound = self::name(self.fixture.bound(endpoint)?)?;
                quiet.then(|| format!("bound={bound} queue=empty receiver=none"))?
            }
            ("notification", ["0"]) => {
                let (calls, copies) = (&self.fixture.root.calls, &self.fixture.waits);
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
                let root = &self.fixture.root;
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

    /// The initial context of the live thread, when its context is one.
    fn context(&mut self, thread: ObjectRef) -> Option<String> {
        let root = &self.fixture.root;
        let live = root.objects.resolve(thread, ObjectKind::Thread);
        live.ok()?;
        let context = &root.slots.contexts[thread.slot as usize];
        let (entry, top) = (context.elr, context.sp);
        let initial = registers(&Context::new(entry, top));
        (registers(context) == initial).then(|| format!("Context::new({entry:#x},{top:#x})"))
    }
}

/// The output of a case, or none for an input that the notation does not allow.
/// `unchanged()` compares the whole state with that before the last of the earlier
/// steps, and `unchanged(S)` the slot of S with that of the fixture.
fn case(input: &str) -> Option<String> {
    let (fixture, rest) = input.strip_prefix("fixture=")?.split_once(" do=")?;
    let (steps, call) = rest.split_once(" call=")?;
    let mut replay = Replay::of(fixture)?;
    let created = replay.fixture.state();
    let mut before = (replay.fixture.state(), replay.fixture.records());
    for step in steps.split(';').filter(|step| *step != "-") {
        before = (replay.fixture.state(), replay.fixture.records());
        replay.step(step)?;
    }
    let unchanged = match call {
        "unchanged()" => (replay.fixture.state(), replay.fixture.records()) == before,
        "unchanged(S)" => replay.fixture.state().slots[1][0] == created.slots[1][0],
        _ => return replay.step(call),
    };
    Some(if unchanged { "unchanged" } else { "changed" }.into())
}

/// Every named case is in the file, and gives its expected output.
#[test]
fn the_vectors_of_the_entries_give_their_expected_outputs() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let file = std::fs::read_to_string(root.join(VECTORS)).expect("the vector file");
    let mut lines = file.lines().filter(|line| !line.starts_with('#'));
    let mut results = String::new();
    for (vector, first, last) in CASES {
        for number in first..=last {
            let id = format!("{vector}.{number}");
            // The search goes on from the line before, so the order is that of the
            // file.
            let line = lines.find(|line| line.split('\t').next() == Some(&id));
            let fields: Vec<&str> = line.expect("the case").split('\t').collect();
            let &[_, input, expected] = &fields[..] else {
                panic!("the form of {id}");
            };
            let output = case(input).unwrap_or_else(|| "malformed".to_string());
            assert_eq!(output, expected, "{id}");
            results.push_str(&format!("{id}\t{output}\n"));
        }
    }
    assert_eq!(results.lines().count(), 153);
    if let Some(directory) = std::env::var_os("KREPI_VECTOR_RESULTS") {
        let path = std::path::Path::new(&directory).join(RESULTS);
        std::fs::create_dir_all(path.parent().expect("a directory")).expect("the directory");
        std::fs::write(&path, results).expect("the result file");
    }
}
