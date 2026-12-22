//! The frozen vectors of the component: every line of
//! `verification/vectors/objects-capabilities/capabilities.vectors` is read
//! in the vector notation of the specification, its calls are made on the
//! code, and the output is written in the notation of the contract and
//! compared with the expected output of the line. Each vector has a test of
//! its own; when `KREPI_VECTOR_RESULTS` names a directory, the outputs are
//! written to `objects-capabilities/capabilities.results` below it, one line
//! for each case in the order of the vector file, for the comparison with the
//! replay of the specification.
//!
//! Feature: krepi.kernel.capabilities
//!
//! The expected outputs are the literals of the vector file; nothing here
//! computes them. An input that the notation does not allow gives
//! `malformed`, which no expected output is. Each line holds the whole test
//! up to its case, so each is run from a new fixture.
//!
//! Two vectors leave a part of their prototype test out, which the contract
//! gives another place or none. For `caps-endpoint-admission-3`, the
//! installations from endpoint handles restricted to OBSERVE or CONTROL do
//! not exist, since a reference carries no rights, and the notation has no
//! reference of another table; the tests of an installation refuse one with
//! `WrongPool`. For `objects-7`, the creation of a thread, the termination of
//! a process and of a thread, the beginning of a wait and the retention of a
//! resource are entries of other components; its cases are the rights that
//! refuse them.

use super::*;
use std::format;
use std::string::{String, ToString};

/// The vector file of the component, below the repository root.
const VECTORS: &str = "verification/vectors/objects-capabilities/capabilities.vectors";

/// The result file below the directory of `KREPI_VECTOR_RESULTS`.
const RESULTS: &str = "objects-capabilities/capabilities.results";

/// The fields of the capacity record by the names of the objects contract,
/// in their order.
const FIELDS: [&str; 12] = [
    "processes",
    "threads",
    "endpoints",
    "notifications",
    "device_grants",
    "capability_slots",
    "vm_regions",
    "reserved_processes",
    "reserved_threads",
    "reserved_endpoints",
    "reserved_notifications",
    "reserved_device_grants",
];

/// A number in decimal digits below `2^bits`.
fn number(text: &str, bits: u32) -> Option<u64> {
    if text.is_empty() || !text.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    let value: u128 = text.parse().ok()?;
    (value < 1u128 << bits).then_some(value as u64)
}

/// A reference `<pool>:<slot>:<generation>`.
fn object(text: &str) -> Option<ObjectRef> {
    let parts: Vec<&str> = text.split(':').collect();
    let [pool, slot, generation] = parts[..] else {
        return None;
    };
    Some(ObjectRef {
        pool: number(pool, 64)?,
        slot: number(slot, 32)? as u32,
        generation: number(generation, 64)?,
    })
}

/// A process: A to D, those of the process slots 0 to 3 at generation 1, or
/// a reference.
fn process(text: &str) -> Option<ObjectRef> {
    let slot = match text {
        "A" => 0,
        "B" => 1,
        "C" => 2,
        "D" => 3,
        _ => return object(text),
    };
    Some(ObjectRef {
        pool: 1,
        slot,
        generation: 1,
    })
}

/// A handle `<slot>@<generation>`.
fn named(text: &str) -> Option<Handle> {
    let (slot, generation) = text.split_once('@')?;
    Some(handle(number(slot, 16)?, number(generation, 48)?))
}

/// A kind by its name.
fn kind(name: &str) -> Option<ObjectKind> {
    Some(match name {
        "process" => ObjectKind::Process,
        "thread" => ObjectKind::Thread,
        "endpoint" => ObjectKind::Endpoint,
        "reply" => ObjectKind::Reply,
        "notification" => ObjectKind::Notification,
        "device_directory" => ObjectKind::DeviceDirectory,
        "device_grant" => ObjectKind::DeviceGrant,
        "vm_region" => ObjectKind::VmRegion,
        _ => return None,
    })
}

/// A right by its name.
fn right(name: &str) -> Option<u64> {
    Some(match name {
        "observe" | "send" | "reply" | "signal" | "map" => 1,
        "control" | "receive" | "wait" | "issue" | "interrupt" => 2,
        "grant" => 4,
        "revoke" => 8,
        "create" => 16,
        _ => return None,
    })
}

/// A mask for an entry of the kind: `all`, a decimal value or names of
/// rights joined by `+`.
fn rights(kind: ObjectKind, text: &str) -> Option<u64> {
    if text == "all" {
        let all = KINDS.into_iter().find(|(named, _)| *named == kind);
        return all.map(|(_, rights)| rights);
    }
    number(text, 64).or_else(|| {
        let names = text.split('+').map(right);
        names.reduce(|mask, bit| Some(mask? | bit?))?
    })
}

/// The fields of a record from `<name>=<value>` items; the others are the
/// capacities 1 and the reserves 0 of the notation.
fn record_of<'t>(items: impl Iterator<Item = &'t str>) -> Option<[u32; 12]> {
    let mut record = [1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0];
    for item in items {
        let (name, value) = item.split_once('=')?;
        let index = FIELDS.iter().position(|field| *field == name)?;
        record[index] = number(value, 32)? as u32;
    }
    Some(record)
}

/// An output: `ok` with its fields, or `err=<error>`.
fn shown<T>(result: Result<T, CapabilityError>, fields: impl FnOnce(T) -> String) -> String {
    match result {
        Ok(value) => fields(value),
        Err(error) => format!("err={error:?}"),
    }
}

/// A reference in the notation.
fn show(object: ObjectRef) -> String {
    format!("{}:{}:{}", object.pool, object.slot, object.generation)
}

/// A handle in the notation.
fn show_handle(handle: Handle) -> String {
    format!("{}@{}", handle.0 % 65_536, handle.0 / 65_536)
}

/// The output of an entry that gives the handle of a new capability.
fn new_handle(result: Result<Handle, CapabilityError>) -> String {
    shown(result, |handle| {
        format!("ok handle={}", show_handle(handle))
    })
}

/// The output of a commit, which gives the handle of the received
/// capability.
fn received(result: Result<Handle, CapabilityError>) -> String {
    shown(result, |handle| {
        format!("ok received={}", show_handle(handle))
    })
}

/// A reservation `<slot>@<generation>` in the table of the process.
fn reserved(process: ObjectRef, text: &str) -> Option<EntryRef> {
    named(text).map(|handle| reference(process, handle))
}

/// The entry of a slot as the process sees it.
fn seen(bench: &Bench<'_>, process: ObjectRef, slot: u64) -> Option<Entry> {
    let slot = u32::try_from(slot).ok()?;
    let entry = entry::decode(&bench.table.entry(process.slot, slot)?);
    if entry.epoch == process.generation {
        return Some(entry);
    }
    Some(blank(EntryState::Empty, 1, process.generation))
}

/// The rights of an argument for the entry that is the source of a
/// derivation.
fn of_source(bench: &Bench<'_>, process: ObjectRef, source: Handle, text: &str) -> Option<u64> {
    let entry = seen(bench, process, source.0 % 65_536);
    rights(entry.map_or(ObjectKind::Process, |entry| entry.kind), text)
}

/// The name of the state of a slot of a table.
fn state(entry: EntryState) -> &'static str {
    match entry {
        EntryState::Empty => "empty",
        EntryState::Usable => "usable",
        EntryState::ReservedCopy => "reserved_copy",
        EntryState::ReservedMove => "reserved_move",
        EntryState::Retired => "retired",
    }
}

/// A call on the bench; none for a malformed one.
fn on_bench(bench: &mut Bench<'_>, name: &str, arguments: &[&str]) -> Option<String> {
    let ok = "ok".to_string();
    Some(match (name, arguments) {
        ("install", [x, slot, reference, k, mask, record @ ..]) => {
            let (x, slot, reference) = (process(x)?, number(slot, 64)?, object(reference)?);
            let kind = kind(k)?;
            let mask = rights(kind, mask)?;
            let record = match record {
                [] => 0,
                [record] => number(record, 64)?,
                _ => return None,
            };
            new_handle(bench.write(|t| t.installs(x, slot, kind, reference, (mask, record))))
        }
        ("derive", [x, source, mask, slot, badge @ ..]) => {
            let (x, source) = (process(x)?, named(source)?);
            let (mask, slot) = (of_source(bench, x, source, mask)?, number(slot, 64)?);
            let badge = match badge {
                [] => 0,
                [badge] => number(badge, 64)?,
                _ => return None,
            };
            new_handle(bench.write(|t| t.derive(x, source, mask, slot, badge)))
        }
        ("copy", [x, source, slot]) => {
            let (x, source, slot) = (process(x)?, named(source)?, number(slot, 64)?);
            new_handle(bench.write(|t| t.copy(x, source, slot)))
        }
        ("close", [x, handle]) => {
            let (x, handle) = (process(x)?, named(handle)?);
            shown(bench.write(|t| t.close(x, handle)), |()| ok)
        }
        ("revoke", [x, handle]) => {
            let (x, handle) = (process(x)?, named(handle)?);
            shown(bench.revokes(x, handle), |_| ok)
        }
        ("reserve", [x, source, mask, mode, y, slot]) => {
            let (x, source) = (process(x)?, named(source)?);
            let mask = of_source(bench, x, source, mask)?;
            let mode = match *mode {
                "copy" => TransferMode::Copy,
                "move" => TransferMode::Move,
                _ => return None,
            };
            let to = (process(y)?, number(slot, 64)?);
            let made = bench.write(|t| t.reserve(x, source, mask, mode, to));
            shown(made, |made| {
                format!("ok reservation={}@{}", made.slot, made.generation)
            })
        }
        ("commit", [y, reservation]) => {
            let reservation = reserved(process(y)?, reservation)?;
            received(bench.write(|t| t.receive(reservation)))
        }
        ("abort", [y, reservation]) => {
            let reservation = reserved(process(y)?, reservation)?;
            shown(bench.write(|t| t.abort(reservation)), |end| {
                let end = match end {
                    AbortResult::Aborted => "aborted",
                    AbortResult::Gone => "gone",
                };
                end.to_string()
            })
        }
        // A reservation and its commit, in one write set.
        ("send" | "move", [x, source, mask, y, slot]) => {
            let (x, source) = (process(x)?, named(source)?);
            let mask = of_source(bench, x, source, mask)?;
            let mode = match name {
                "send" => TransferMode::Copy,
                _ => TransferMode::Move,
            };
            let to = (process(y)?, number(slot, 64)?);
            received(bench.write(|t| {
                let reservation = t.reserve(x, source, mask, mode, to)?;
                t.receive(reservation)
            }))
        }
        ("teardown_step", [x, next]) => {
            let (x, next) = (process(x)?, number(next, 64)?);
            shown(bench.write(|t| t.teardown_step(x, next)), |end| match end {
                TeardownResult::Next(next) => format!("ok next={next}"),
                TeardownResult::Complete => "ok complete".to_string(),
            })
        }
        ("teardown", [x]) => {
            bench.tears(process(x)?);
            ok
        }
        ("lookup", [x, handle, k, mask]) => {
            let (x, handle, kind) = (process(x)?, named(handle)?, kind(k)?);
            let mask = Rights(u8::try_from(rights(kind, mask)?).ok()?);
            shown(bench.lookup(x, handle, kind, mask), |found| {
                format!("ok object={} badge={}", show(found.object), found.badge)
            })
        }
        ("count", [reference]) => shown(bench.count(object(reference)?), |count| {
            format!("ok count={count}")
        }),
        ("usage", [x]) => {
            let usage = bench.usage(process(x)?, QuotaItem::CapabilitySlots);
            format!("ok usage={}", usage.ordinary + usage.control)
        }
        ("slot", [x, slot]) => {
            let entry = seen(bench, process(x)?, number(slot, 16)?)?;
            let generation = entry.generation;
            format!("ok state={} generation={generation}", state(entry.state))
        }
        ("object", [pool, slot]) => {
            let kind = kind(pool)?;
            let (pool, _) = POOLS.into_iter().find(|(_, named)| *named == kind)?;
            let index = number(slot, 32)? as u32;
            let slot = bench.slot(pool, index)?;
            let state = match slot.state {
                SlotState::Free => "free",
                SlotState::Allocated(_) => "allocated",
                SlotState::Retired => "retired",
            };
            let count = bench.table.capability_count(pool, index)?;
            format!(
                "ok state={state} generation={} count={count}",
                slot.generation
            )
        }
        ("validate", items) => {
            let record = record_of(items.iter().copied())?;
            let bytes: Vec<u8> = record
                .iter()
                .flat_map(|field| field.to_le_bytes())
                .collect();
            let checked = validate_capacities(&bytes, u64::MAX, 32, 1, 0);
            checked.map_or_else(|error| format!("err={error:?}"), |_| ok)
        }
        ("create", [x, k]) => {
            let kind = kind(k)?;
            if ![ObjectKind::Endpoint, ObjectKind::Notification].contains(&kind) {
                return None;
            }
            format!("ok object={}", show(bench.create(process(x)?, kind)?))
        }
        ("release", [reference]) => {
            bench.release(&[object(reference)?]).ok()?;
            ok
        }
        ("release_pair", [p, t]) => {
            bench.release(&[object(p)?, object(t)?]).ok()?;
            ok
        }
        ("pair", []) => {
            let (process, thread) = bench.pair(AllocClass::Ordinary)?;
            format!("ok process={} thread={}", show(process), show(thread))
        }
        ("set_generation", [x, slot, generation]) => {
            let (x, generation) = (process(x)?, number(generation, 48)?);
            let slot = number(slot, 16)? as u32;
            let fresh = blank(EntryState::Empty, generation, x.generation);
            bench.put(x.slot, slot, |entry| *entry = fresh);
            ok
        }
        _ => return None,
    })
}

/// A call `<name>(<arguments>)`, with the field of its output that `.<field>`
/// after it selects.
fn run(bench: &mut Bench<'_>, call: &str) -> Option<String> {
    let (name, rest) = call.split_once('(')?;
    let (inner, field) = rest.split_once(')')?;
    let arguments: Vec<&str> = match inner {
        "" => Vec::new(),
        _ => inner.split(',').collect(),
    };
    let output = on_bench(bench, name, &arguments)?;
    if field.is_empty() {
        return Some(output);
    }
    let prefix = format!("{}=", field.strip_prefix('.')?);
    let selected = output.split(' ').find(|part| part.starts_with(&prefix));
    selected.map(str::to_string)
}

/// The output of a case, or none for a malformed input: the fixture of its
/// record, with the root's pair in the reserved tails and A to D in the
/// process and thread slots 0 to 3 as far as the pools hold them, the
/// earlier calls and the call.
fn case(input: &str) -> Option<String> {
    let mut parts = input.split(' ');
    let mut field = |key: &str| parts.next()?.strip_prefix(key)?.strip_prefix('=');
    let (record, before, call) = (field("table")?, field("do")?, field("call")?);
    let record = match record {
        "-" => record_of(core::iter::empty())?,
        items => record_of(items.split(','))?,
    };
    let mut store = Store::new(record);
    let mut bench = Bench::new(&mut store, record);
    bench.pair(AllocClass::Control)?;
    for _ in 0..4 {
        bench.pair(AllocClass::Ordinary);
    }
    if before != "-" {
        for call in before.split(';') {
            run(&mut bench, call)?;
        }
    }
    run(&mut bench, call)
}

/// The output of an input, `malformed` when it is so.
fn output(input: &str) -> String {
    case(input).unwrap_or_else(|| "malformed".to_string())
}

/// The lines of the vector file: the id, the input and the expected output
/// of each.
fn lines() -> Vec<(String, String, String)> {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let text = std::fs::read_to_string(root.join(VECTORS)).expect("the vector file");
    let lines = text.lines().filter(|line| !line.starts_with('#'));
    let lines = lines.map(|line| {
        let parts: Vec<&str> = line.split('\t').collect();
        let [id, input, expected] = parts[..] else {
            panic!("a malformed vector line: {line}");
        };
        (id.to_string(), input.to_string(), expected.to_string())
    });
    lines.collect()
}

/// The vector of the id of a case, `<vector>.<n>`.
fn vector_of(id: &str) -> &str {
    id.rsplit_once('.').map_or(id, |(vector, _)| vector)
}

/// Replays the cases of one vector and checks their number.
fn replay(vector: &str, cases: usize) {
    let lines = lines()
        .into_iter()
        .filter(|(id, _, _)| vector_of(id) == vector);
    let mut seen = 0;
    for (id, input, expected) in lines {
        assert_eq!(output(&input), expected, "{id}");
        seen += 1;
    }
    assert_eq!(seen, cases, "{vector}");
}

/// A test for each vector of the file, with its number of cases.
macro_rules! vectors {
    ($($test:ident: $vector:literal, $cases:literal;)*) => {
        $(
            #[test]
            fn $test() {
                replay($vector, $cases);
            }
        )*

        /// The vectors of the file in their order, with their numbers of
        /// cases.
        const FILE: &[(&str, usize)] = &[$(($vector, $cases)),*];
    };
}

vectors! {
    caps_admission_1: "caps-admission-1", 39;
    caps_admission_2: "caps-admission-2", 6;
    caps_admission_3: "caps-admission-3", 3;
    caps_admission_4: "caps-admission-4", 7;
    caps_admission_5: "caps-admission-5", 6;
    caps_admission_6: "caps-admission-6", 8;
    caps_admission_7: "caps-admission-7", 5;
    caps_admission_8: "caps-admission-8", 1;
    caps_endpoint_admission_1: "caps-endpoint-admission-1", 14;
    caps_endpoint_admission_2: "caps-endpoint-admission-2", 10;
    caps_endpoint_admission_3: "caps-endpoint-admission-3", 2;
    caps_endpoint_admission_4: "caps-endpoint-admission-4", 6;
    caps_endpoint_admission_5: "caps-endpoint-admission-5", 7;
    caps_endpoint_lifetime_1: "caps-endpoint-lifetime-1", 12;
    caps_endpoint_lifetime_2: "caps-endpoint-lifetime-2", 4;
    caps_endpoint_lifetime_3: "caps-endpoint-lifetime-3", 6;
    caps_endpoint_lifetime_4: "caps-endpoint-lifetime-4", 7;
    caps_endpoint_lifetime_5: "caps-endpoint-lifetime-5", 10;
    caps_lifetime_1: "caps-lifetime-1", 12;
    caps_lifetime_2: "caps-lifetime-2", 5;
    caps_lifetime_3: "caps-lifetime-3", 3;
    caps_lifetime_4: "caps-lifetime-4", 7;
    caps_lifetime_5: "caps-lifetime-5", 5;
    caps_lifetime_6: "caps-lifetime-6", 13;
    caps_lifetime_7: "caps-lifetime-7", 8;
    caps_lifetime_8: "caps-lifetime-8", 6;
    caps_lifetime_9: "caps-lifetime-9", 8;
    caps_quota_1: "caps-quota-1", 13;
    caps_quota_2: "caps-quota-2", 22;
    caps_quota_3: "caps-quota-3", 22;
    caps_quota_4: "caps-quota-4", 9;
    caps_transfer_1: "caps-transfer-1", 13;
    caps_transfer_2: "caps-transfer-2", 12;
    caps_transfer_3: "caps-transfer-3", 7;
    caps_transfer_4: "caps-transfer-4", 11;
    caps_transfer_5: "caps-transfer-5", 12;
    caps_transfer_6: "caps-transfer-6", 14;
    caps_transfer_7: "caps-transfer-7", 26;
    objects_7: "objects-7", 8;
}

/// Every case of the vector file gives its expected output, in the order of
/// the file, and the outputs are written to the result file
/// when `KREPI_VECTOR_RESULTS` names a directory.
#[test]
fn results_of_the_frozen_vectors() {
    let mut results = String::new();
    let mut vectors: Vec<(String, usize)> = Vec::new();
    for (id, input, expected) in lines() {
        let output = output(&input);
        assert_eq!(output, expected, "{id}");
        results.push_str(&format!("{id}\t{output}\n"));
        match vectors.last_mut() {
            Some((vector, cases)) if vector == vector_of(&id) => *cases += 1,
            _ => vectors.push((vector_of(&id).to_string(), 1)),
        }
    }
    let vectors: Vec<(&str, usize)> = vectors.iter().map(|(v, n)| (v.as_str(), *n)).collect();
    assert_eq!(vectors, FILE);
    if let Some(directory) = std::env::var_os("KREPI_VECTOR_RESULTS") {
        let path = std::path::Path::new(&directory).join(RESULTS);
        std::fs::create_dir_all(path.parent().expect("a directory")).expect("the directory");
        std::fs::write(&path, results).expect("the result file");
    }
}

/// An input that the notation does not allow gives `malformed`, and a field
/// of an output can be selected.
#[test]
fn malformed_inputs_give_no_output() {
    let table = "table=processes=8,threads=16,reserved_processes=1,reserved_threads=1";
    let run = |calls: &str| output(&format!("{table} {calls}"));
    let install = "do=install(A,0,2:2:1,thread,observe+grant)";
    let copied = format!("{install} call=copy(A,0@1,0)");
    assert_eq!(run(&copied), "err=SlotOccupied");
    let badge = format!("{install} call=lookup(A,0@1,thread,grant).badge");
    assert_eq!(run(&badge), "badge=0");
    for calls in [
        "do=- call=install(E,0,2:2:1,thread,all)",
        "do=- call=install(A,0,2:2,thread,all)",
        "do=- call=install(A,0,2:2:1,fiber,all)",
        "do=- call=install(A,0,2:2:1,thread,see)",
        "do=- call=install(A,0,2:2:1,thread,all,0,0)",
        "do=- call=lookup(A,65536@1,thread,observe)",
        "do=- call=lookup(A,0@281474976710656,thread,observe)",
        "do=- call=close(A,0)",
        "do=- call=object(vm_region,0)",
        "do=- call=object(thread,16)",
        "do=- call=slot(A,1)",
        "do=- call=usage(A).count",
        "do=- call=usage(A",
        "do=- call=revoke(A,0)",
        "do=- call=reserve(A,0@1,all,lend,B,0)",
        "do=- call=commit(B,0)",
        "do=- call=abort(E,0@1)",
        "do=- call=send(A,0@1,all,B)",
        "do=- call=teardown_step(A)",
        "do=- call=teardown(A,0)",
        "do=usage(A);none() call=usage(A)",
        "call=usage(A)",
    ] {
        assert_eq!(run(calls), "malformed", "{calls}");
    }
}
