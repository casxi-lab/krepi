//! The frozen vectors of the component: every line of
//! `verification/vectors/objects-capabilities/objects.vectors` is read in
//! the vector notation of the specification, its calls are made on the
//! code, and the output is written in the notation of the contract and
//! compared with the expected output of the line. Each of the 27 vectors of
//! the file has a test of its own; when `KREPI_VECTOR_RESULTS` names a
//! directory, the outputs of all lines are written to
//! `objects-capabilities/objects.results` below it, one line for each case
//! in the order of the vector file, for the comparison with the replay of
//! the specification.
//!
//! Feature: krepi.kernel.object-table
//!
//! The expected outputs are the literals of the vector file; nothing here
//! computes them. An input that the notation does not allow gives
//! `malformed`, which no expected output is. Each line holds the whole test
//! up to its case, so each is run from a new table.

use super::*;
use std::format;
use std::string::{String, ToString};

/// The vector file of the component, below the repository root.
const VECTORS: &str = "verification/vectors/objects-capabilities/objects.vectors";

/// The cases of the vector file.
const LINES: usize = 224;

/// The result file below the directory of `KREPI_VECTOR_RESULTS`.
const RESULTS: &str = "objects-capabilities/objects.results";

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
    let mut parts = text.split(':');
    let pool = number(parts.next()?, 64)?;
    let slot = number(parts.next()?, 32)? as u32;
    let generation = number(parts.next()?, 64)?;
    parts
        .next()
        .is_none()
        .then_some(reference(pool, slot, generation))
}

/// A pool by its name.
fn pool(name: &str) -> Option<Pool> {
    Some(match name {
        "process" => Pool::Process,
        "thread" => Pool::Thread,
        "endpoint" => Pool::Endpoint,
        "notification" => Pool::Notification,
        "device_directory" => Pool::DeviceDirectory,
        "device_grant" => Pool::DeviceGrant,
        _ => return None,
    })
}

/// A kind by its name: the kinds of the pools, a reply and a VM region.
fn kind(name: &str) -> Option<ObjectKind> {
    Some(match name {
        "process" => ObjectKind::Process,
        "thread" => ObjectKind::Thread,
        "endpoint" => ObjectKind::Endpoint,
        "notification" => ObjectKind::Notification,
        "device_directory" => ObjectKind::DeviceDirectory,
        "device_grant" => ObjectKind::DeviceGrant,
        "reply" => ObjectKind::Reply,
        "vm_region" => ObjectKind::VmRegion,
        _ => return None,
    })
}

/// An allocation class by its name.
fn class(name: &str) -> Option<AllocClass> {
    match name {
        "ordinary" => Some(AllocClass::Ordinary),
        "control" => Some(AllocClass::Control),
        _ => None,
    }
}

/// A quota item by its name.
fn item(name: &str) -> Option<QuotaItem> {
    Some(match name {
        "child_processes" => QuotaItem::ChildProcesses,
        "endpoints" => QuotaItem::Endpoints,
        "notifications" => QuotaItem::Notifications,
        "capability_slots" => QuotaItem::CapabilitySlots,
        "committed_pages" => QuotaItem::CommittedPages,
        "loaded_pages" => QuotaItem::LoadedPages,
        "page_table_pages" => QuotaItem::PageTables,
        _ => return None,
    })
}

/// The fields of a record from `<name>=<value>` items, the others those of
/// the notation.
fn record_of<'t>(items: impl Iterator<Item = &'t str>) -> Option<[u32; 12]> {
    let mut record = fields(&[]);
    for item in items {
        let (name, value) = item.split_once('=')?;
        let index = FIELDS.iter().position(|field| *field == name)?;
        record[index] = number(value, 32)? as u32;
    }
    Some(record)
}

/// A call `<entry>(<arguments>)` with an optional `.<field>`.
fn parse(call: &str) -> Option<(&str, Vec<&str>, Option<&str>)> {
    let (name, rest) = call.split_once('(')?;
    let (inner, after) = rest.split_once(')')?;
    let arguments = if inner.is_empty() {
        Vec::new()
    } else {
        inner.split(',').collect()
    };
    let field = match after {
        "" => None,
        _ => Some(after.strip_prefix('.')?),
    };
    Some((name, arguments, field))
}

/// An output: `ok` with its fields, or `err=<error>`.
fn shown<T>(result: Result<T, ObjectError>, fields: impl FnOnce(T) -> String) -> String {
    match result {
        Ok(value) => fields(value),
        Err(error) => format!("err={error:?}"),
    }
}

/// A reference in the notation.
fn show(object: ObjectRef) -> String {
    format!("{}:{}:{}", object.pool, object.slot, object.generation)
}

/// The state of a case: the record and first pool number of its table, the
/// table, the buffer, the audit counters and the process reference of the
/// last round.
struct Env<'a> {
    /// The fields of the record of the table.
    record: [u32; 12],
    /// The first pool number.
    first: u64,
    /// The table, none when `ObjectTable::new` refused it.
    table: Option<ObjectTable<'a>>,
    /// The buffer.
    set: WriteSet,
    /// The audit counters.
    audit: Audit,
    /// The process reference of the last round.
    last: Option<ObjectRef>,
}

/// The capacities of the fields of a record without its checks, with the
/// table pool of the tests and one CPU, as the specification's tests build
/// them; `ObjectTable::new` checks them.
fn unchecked(record: [u32; 12]) -> Capacities {
    super::super::capacities::decode(&super::record(record), TABLE_POOL, 1)
}

/// The storage of a record, each carved pool of its capacity.
fn store_of(record: [u32; 12]) -> Store {
    Store::sized([0, 1, 2, 3, 4].map(|index| record[index] as usize))
}

/// The creation of a process and its thread of a test, owned by the kernel
/// domain: `choose` of both slots, `stage` of both and of the counts of
/// their pools, `occupy` of both and `commit` at the point.
fn pair(
    table: &mut ObjectTable<'_>,
    set: &mut WriteSet,
    audit: &mut Audit,
    class: AllocClass,
    point: FaultPoint,
) -> Result<(ObjectRef, ObjectRef), ObjectError> {
    let (processes, threads) = (table.first, table.first + 1);
    let process = table.choose(processes, class)?;
    let thread = table.choose(threads, class)?;
    let prepared = (|| -> Result<(ObjectRef, ObjectRef), ObjectError> {
        set.stage(table, WriteKey::Slot(Pool::Process, process))?;
        set.stage(table, WriteKey::Counts(Pool::Process))?;
        set.stage(table, WriteKey::Slot(Pool::Thread, thread))?;
        set.stage(table, WriteKey::Counts(Pool::Thread))?;
        let process = table.occupy(set, processes, process, ObjectOwner::Kernel)?;
        let thread = table.occupy(set, threads, thread, ObjectOwner::Kernel)?;
        Ok((process, thread))
    })();
    super::kernel::finish(table, set, audit, prepared, point)
}

/// The release of a process and its thread of a test: `stage` of both
/// slots and the counts of their pools, `release` of both and `commit`.
fn release_pair(
    table: &mut ObjectTable<'_>,
    set: &mut WriteSet,
    audit: &mut Audit,
    process: ObjectRef,
    thread: ObjectRef,
) -> Result<(), ObjectError> {
    let prepared = (|| -> Result<(), ObjectError> {
        set.stage(table, WriteKey::Slot(Pool::Process, process.slot))?;
        set.stage(table, WriteKey::Counts(Pool::Process))?;
        set.stage(table, WriteKey::Slot(Pool::Thread, thread.slot))?;
        set.stage(table, WriteKey::Counts(Pool::Thread))?;
        table.release(set, process, ObjectKind::Process)?;
        table.release(set, thread, ObjectKind::Thread)
    })();
    super::kernel::finish(table, set, audit, prepared, FaultPoint::NONE)
}

/// One round of `objects-10`: an ordinary pair, the process reference of
/// the round before resolved, and the release of the pair.
fn round(env: &mut Env<'_>) -> Option<String> {
    let table = env.table.as_mut()?;
    let made = pair(
        table,
        &mut env.set,
        &mut env.audit,
        AllocClass::Ordinary,
        FaultPoint::NONE,
    );
    let (process, thread) = match made {
        Ok(pair) => pair,
        Err(error) => return Some(format!("err={error:?}")),
    };
    let stale = match env.last {
        None => "-".to_string(),
        Some(last) => shown(table.resolve(last, ObjectKind::Process), |_| {
            "ok".to_string()
        }),
    };
    if let Err(error) = release_pair(table, &mut env.set, &mut env.audit, process, thread) {
        return Some(format!("err={error:?}"));
    }
    env.last = Some(process);
    Some(format!(
        "process={} thread={} stale={stale}",
        show(process),
        show(thread)
    ))
}

impl ObjectTable<'_> {
    /// Writes the generation of every slot of the pool, as no operation does, also
    /// for the tests of the modules above. Only this test module defines it.
    pub(crate) fn set_generations(&mut self, pool: Pool, generation: u64) {
        let slots = match pool {
            Pool::Process => self.processes.len(),
            other => objects_of(self, other).len(),
        };
        for index in 0..slots {
            set_generation(self, pool, index, generation);
        }
    }
}

/// Sets the generation of slot `index` of a carved pool, when it has one.
fn set_generation(table: &mut ObjectTable<'_>, pool: Pool, index: usize, generation: u64) {
    match pool {
        Pool::Process => {
            if let Some(slot) = table.processes.get_mut(index) {
                slot.generation = generation;
            }
        }
        Pool::DeviceDirectory => {
            if index == 0 {
                table.directory.generation = generation;
            }
        }
        _ => {
            if let Some(slot) = objects_of(table, pool).get_mut(index) {
                slot.generation = generation;
            }
        }
    }
}

/// The slots of a carved pool other than the process pool.
fn objects_of<'s>(table: &'s mut ObjectTable<'_>, pool: Pool) -> &'s mut [ObjectSlot] {
    match pool {
        Pool::Thread => &mut *table.threads,
        Pool::Endpoint => &mut *table.endpoints,
        Pool::Notification => &mut *table.notifications,
        Pool::DeviceGrant => &mut *table.device_grants,
        _ => &mut [],
    }
}

/// A call on the table of the state; none for a malformed call.
fn on_table(env: &mut Env<'_>, name: &str, arguments: &[&str]) -> Option<String> {
    match (name, arguments) {
        ("round", []) => return round(env),
        ("rounds", [n]) => {
            for _ in 0..number(n, 64)? {
                round(env)?;
            }
            return Some("ok".to_string());
        }
        _ => {}
    }
    let table = env.table.as_mut()?;
    let (set, audit) = (&mut env.set, &mut env.audit);
    Some(match (name, arguments) {
        ("pair", [c, rest @ ..]) => {
            let class = class(c)?;
            let point = match rest {
                [] => FaultPoint::NONE,
                ["fault"] => FaultPoint::armed(),
                _ => return None,
            };
            shown(pair(table, set, audit, class, point), |(p, t)| {
                format!("ok process={} thread={}", show(p), show(t))
            })
        }
        ("release_pair", [p, t]) => {
            let (process, thread) = (object(p)?, object(t)?);
            shown(release_pair(table, set, audit, process, thread), |()| {
                "ok".to_string()
            })
        }
        ("choose", [p, c]) => {
            let number = table.first + pool_index(pool(p)?) as u64;
            shown(table.choose(number, class(c)?), |slot| {
                format!("ok slot={slot}")
            })
        }
        ("resolve", [r, k]) => shown(table.resolve(object(r)?, kind(k)?), |_| "ok".to_string()),
        ("counts", [p]) => {
            let c = table.counts(pool(p)?);
            format!(
                "ok free={} allocated={} retired={}",
                c.free, c.allocated, c.retired
            )
        }
        ("check", ["kernel", i, n]) => {
            let checked = table.kernel.check(item(i)?, number(n, 64)?);
            shown(checked, |()| "ok".to_string())
        }
        ("audit", [p]) => {
            let a = audit.pools[pool_index(pool(p)?)];
            format!("occupied={} released={}", a.occupied, a.released)
        }
        ("set_generation", [p, i, g]) => {
            let (index, generation) = (number(i, 64)? as usize, number(g, 64)?);
            set_generation(table, pool(p)?, index, generation);
            "ok".to_string()
        }
        ("set_generations", [g]) => {
            let generation = number(g, 64)?;
            for pool in [
                Pool::Process,
                Pool::Thread,
                Pool::Endpoint,
                Pool::Notification,
                Pool::DeviceGrant,
            ] {
                table.set_generations(pool, generation);
            }
            "ok".to_string()
        }
        ("set_free", [p, i]) => {
            let index = number(i, 64)? as usize;
            match pool(p)? {
                Pool::Process => {
                    if let Some(slot) = table.processes.get_mut(index) {
                        slot.state = SlotState::Free;
                    }
                }
                other => {
                    if let Some(slot) = objects_of(table, other).get_mut(index) {
                        slot.state = SlotState::Free;
                    }
                }
            }
            "ok".to_string()
        }
        ("set_capacity", [p, n]) => {
            let n = number(n, 32)? as u32;
            let which = pool(p)?;
            let length = n as usize;
            match which {
                Pool::Process => {
                    table.capacities.processes = n;
                    let slots = core::mem::take(&mut table.processes);
                    let length = length.min(slots.len());
                    table.processes = &mut slots[..length];
                }
                Pool::DeviceDirectory => {}
                other => {
                    match other {
                        Pool::Thread => table.capacities.threads = n,
                        Pool::Endpoint => table.capacities.endpoints = n,
                        Pool::Notification => table.capacities.notifications = n,
                        _ => table.capacities.device_grants = n,
                    }
                    let place = match other {
                        Pool::Thread => &mut table.threads,
                        Pool::Endpoint => &mut table.endpoints,
                        Pool::Notification => &mut table.notifications,
                        _ => &mut table.device_grants,
                    };
                    let slots = core::mem::take(place);
                    let length = length.min(slots.len());
                    *place = &mut slots[..length];
                }
            }
            table.counts[pool_index(which)] = Counts {
                free: n as u64,
                allocated: 0,
                retired: 0,
            };
            "ok".to_string()
        }
        _ => return None,
    })
}

/// A call: `validate` and `new`, which need no table, or a call on the
/// table, with the field that the call selects.
fn run(env: &mut Env<'_>, call: &str) -> Option<String> {
    let (name, arguments, field) = parse(call)?;
    let output = match (name, arguments.as_slice()) {
        ("validate", items) => {
            let bytes = record(record_of(items.iter().copied())?);
            let checked = validate_capacities(&bytes, u64::MAX, TABLE_POOL, 1, 0);
            shown(checked, |_| "ok".to_string())
        }
        ("new", []) => {
            let mut store = store_of(env.record);
            let built = ObjectTable::new(unchecked(env.record), env.first, store.storage());
            shown(built, |_| "ok".to_string())
        }
        (name, arguments) => on_table(env, name, arguments)?,
    };
    match field {
        None => Some(output),
        Some(field) => {
            let prefix = format!("{field}=");
            output
                .split(' ')
                .find(|part| part.starts_with(&prefix))
                .map(str::to_string)
        }
    }
}

/// The output of a case, or none for a malformed input.
fn case(input: &str) -> Option<String> {
    let mut parts = std::collections::BTreeMap::new();
    for part in input.split(' ') {
        let (key, value) = part.split_once('=')?;
        parts.insert(key, value);
    }
    let record = match *parts.get("table")? {
        "-" => fields(&[]),
        items => record_of(items.split(','))?,
    };
    let first = number(parts.get("first")?, 64)?;
    let mut store = store_of(record);
    let table = ObjectTable::new(unchecked(record), first, store.storage()).ok();
    let mut env = Env {
        record,
        first,
        table,
        set: buffer(),
        audit: audit(),
        last: None,
    };
    match *parts.get("do")? {
        "-" => {}
        calls => {
            for call in calls.split(';') {
                run(&mut env, call)?;
            }
        }
    }
    run(&mut env, parts.get("call")?)
}

/// The lines of the vector file without its comments: the id, the input and
/// the expected output of each.
fn lines() -> Vec<(String, String, String)> {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let text = std::fs::read_to_string(root.join(VECTORS)).expect("the vector file");
    let lines = text.lines().filter(|line| !line.starts_with('#'));
    lines
        .map(|line| {
            let parts: Vec<&str> = line.split('\t').collect();
            let [id, input, expected] = parts[..] else {
                panic!("a malformed vector line: {line}");
            };
            (id.to_string(), input.to_string(), expected.to_string())
        })
        .collect()
}

/// The vector of the id of a case, `<vector>.<n>`.
fn vector_of(id: &str) -> &str {
    id.rsplit_once('.').map_or(id, |(vector, _)| vector)
}

/// Replays the cases of one vector and checks their number.
fn replay(vector: &str, cases: usize) {
    let mut seen = 0;
    for (id, input, expected) in lines() {
        if vector_of(&id) == vector {
            let output = case(&input).unwrap_or_else(|| "malformed".to_string());
            assert_eq!(output, expected, "{id}");
            seen += 1;
        }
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

        /// The vectors of the file with their numbers of cases.
        const FILE: &[(&str, usize)] = &[$(($vector, $cases)),*];
    };
}

vectors! {
    objects_1: "objects-1", 20;
    objects_2: "objects-2", 5;
    objects_3: "objects-3", 26;
    objects_4: "objects-4", 4;
    objects_5: "objects-5", 5;
    objects_6: "objects-6", 3;
    objects_8: "objects-8", 2;
    objects_10: "objects-10", 129;
    objects_11: "objects-11", 10;
    activation_legacy_1: "activation-legacy-1", 1;
    activation_legacy_2: "activation-legacy-2", 2;
    activation_legacy_3: "activation-legacy-3", 1;
    activation_legacy_4: "activation-legacy-4", 1;
    activation_legacy_5: "activation-legacy-5", 1;
    activation_legacy_6: "activation-legacy-6", 1;
    activation_legacy_8: "activation-legacy-8", 1;
    activation_legacy_9: "activation-legacy-9", 1;
    activation_legacy_10: "activation-legacy-10", 1;
    activation_parallel_1: "activation-parallel-1", 1;
    activation_parallel_2: "activation-parallel-2", 2;
    activation_parallel_3: "activation-parallel-3", 1;
    activation_parallel_4: "activation-parallel-4", 1;
    activation_parallel_5: "activation-parallel-5", 1;
    activation_parallel_6: "activation-parallel-6", 1;
    activation_parallel_8: "activation-parallel-8", 1;
    activation_parallel_9: "activation-parallel-9", 1;
    activation_parallel_10: "activation-parallel-10", 1;
}

/// Every case of the vector file gives its expected output, every vector of
/// the file has its test, and the outputs are written to the result file
/// when `KREPI_VECTOR_RESULTS` names a directory.
#[test]
fn results_of_the_frozen_vectors() {
    let lines = lines();
    assert_eq!(lines.len(), LINES);
    assert_eq!(FILE.iter().map(|(_, n)| n).sum::<usize>(), LINES);
    let mut results = String::new();
    let mut vectors = Vec::new();
    for (id, input, expected) in &lines {
        let output = case(input).unwrap_or_else(|| "malformed".to_string());
        assert_eq!(&output, expected, "{id}");
        results.push_str(&format!("{id}\t{output}\n"));
        if vectors.last() != Some(&vector_of(id)) {
            vectors.push(vector_of(id));
        }
    }
    let named: Vec<&str> = FILE.iter().map(|(vector, _)| *vector).collect();
    assert_eq!(vectors, named);
    if let Some(directory) = std::env::var_os("KREPI_VECTOR_RESULTS") {
        let path = std::path::Path::new(&directory).join(RESULTS);
        std::fs::create_dir_all(path.parent().expect("a directory")).expect("the directory");
        std::fs::write(&path, results).expect("the result file");
    }
}
