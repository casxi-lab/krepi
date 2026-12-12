//! The host side of the differential random tests of the object table
//! (`docs/formal-verification.md`, Differential random tests): it answers
//! the requests that `cargo xtask formal drt` writes, through the entries of
//! the code, in the line format that `std` reads and writes, and gives the
//! canonical text of the world after each, which the comparison holds against
//! the response of the driver of the specification to the same request.
//!
//! Feature: krepi.kernel.object-table
//!
//! The ignored test `answers_the_requests` reads the requests from the file
//! that `KREPI_DRT_INPUT` names and writes the responses to the file that
//! `KREPI_DRT_OUTPUT` names, one process for many sequences. A sequence
//! starts with `seq <seed>` from the empty world; each further request is
//! `op <operation> <key>=<value>...`, with exactly the keys of the
//! operation. Each request gets one line `ok <key>=<value>...`,
//! `err <error>` or `bad <reason>`, then one line `state <canonical text>`,
//! flushed after each, so a run that stops leaves the responses before the
//! request that stopped it. A request that cannot run is `bad`, with the
//! reasons of the driver of the specification, and changes nothing: `line`,
//! `op`, `args`, `table` or `handle`.
//!
//! The storage of a successful `ObjectTable::new` is owned by the stack
//! frame that answers the rest of its sequence, so no table outlives its
//! sequence. The quota entries take the records of the handles, copied and
//! written back whatever their result, so a change on an error shows in the
//! canonical text. The sizes and owner identities of a request must be the
//! constants of the core; `start_record` answers with a record of the value
//! that `occupy` writes, as the starting state of the code is private to
//! its table.

use super::*;
use core::iter::Peekable;
use core::str::Lines;
use std::format;
use std::io::{self, BufWriter, Write};
use std::string::{String, ToString};

mod cases;
mod text;

/// The variable that names the file of the requests.
const INPUT: &str = "KREPI_DRT_INPUT";

/// The variable that names the file of the responses.
const OUTPUT: &str = "KREPI_DRT_OUTPUT";

/// The slots of a carved pool that a request may give as storage: a bound of
/// this test, so that no request makes it allocate beyond its memory.
const STORAGE: u64 = 1 << 16;

/// The operations with their keys: the 19 entries of the entry table, then
/// the operations of the driver `seq`, `record` and `start_record`.
const OPS: [(&str, &[&str]); 22] = [
    (
        "objects::validate_capacities",
        &["bytes", "free", "table_pool", "cpus", "others", "sizes"],
    ),
    (
        "Capacities::allocations",
        &["capacities", "sizes", "owners"],
    ),
    (
        "Capacities::root_limits",
        &["capacities", "committed", "loaded"],
    ),
    ("ObjectTable::new", &["capacities", "first", "storage"]),
    ("ObjectTable::resolve", &["reference", "kind"]),
    ("ObjectTable::choose", &["pool", "class"]),
    ("ObjectTable::occupy", &["pool", "slot", "owner"]),
    ("ObjectTable::release", &["reference", "kind"]),
    ("QuotaRecord::check", &["record", "item", "n"]),
    ("QuotaRecord::charge", &["record", "item", "n", "class"]),
    ("QuotaRecord::credit", &["record", "item", "n", "class"]),
    ("QuotaRecord::split", &["parent", "child", "item", "share"]),
    ("QuotaRecord::merge", &["parent", "child"]),
    ("QuotaRecord::start_root", &["record", "limits"]),
    ("WriteSet::stage", &["key"]),
    ("WriteSet::commit", &["point"]),
    ("WriteSet::discard", &[]),
    ("ObjectTable::counts", &["pool"]),
    ("QuotaRecord::usage", &["record", "item"]),
    ("seq", &["seed"]),
    ("record", &[]),
    ("start_record", &["capability_slots", "table_pool"]),
];

/// The sizes of the eight allocations and of a page that a request gives,
/// in the order of the driver: they must be the constants of the core.
const SIZES: [u64; 9] = [
    PROCESS_SLOT_BYTES,
    THREAD_SLOT_BYTES,
    ENDPOINT_SLOT_BYTES,
    NOTIFICATION_SLOT_BYTES,
    DEVICE_GRANT_SLOT_BYTES,
    CAPABILITY_ENTRY_BYTES,
    REGION_ROW_BYTES,
    WRITE_SET_BYTES,
    PAGE_SIZE,
];

/// The owner identities of the eight allocations that a request gives.
const OWNERS: [u64; 8] = [
    OWNER_PROCESSES,
    OWNER_THREADS,
    OWNER_ENDPOINTS,
    OWNER_NOTIFICATIONS,
    OWNER_DEVICE_GRANTS,
    OWNER_CAPABILITY_TABLES,
    OWNER_REGION_TABLES,
    OWNER_WRITE_SETS,
];

/// The value of a handle: a reference that `occupy` returned, or a free
/// quota record.
#[derive(Clone, Copy)]
enum Held {
    Ref(ObjectRef),
    Record(QuotaRecord),
}

/// The world of a sequence besides its table: the buffer and the audit
/// counters of the one CPU, and the values of the handles by number.
struct World {
    /// The write-set buffer.
    buffer: WriteSet,
    /// The audit counters.
    audit: Audit,
    /// The values of the handles `h0`, `h1`, ...
    held: Vec<Held>,
}

/// What a request gives: the fields of the result, the error of the entry,
/// or the reason why it was not run.
enum Answer {
    Ok(Vec<(&'static str, String)>),
    Err(ObjectError),
    Bad(&'static str),
}

/// The arguments of a request, `<key>=<value>`, with exactly the keys of its
/// operation.
struct Args<'a>(Vec<(&'a str, &'a str)>);

impl<'a> Args<'a> {
    /// The value of `key`, which the operation has.
    fn get(&self, key: &str) -> &'a str {
        let found = self.0.iter().find(|(name, _)| *name == key);
        found.map_or("", |(_, value)| value)
    }
}

/// Answers the requests of the file of [`INPUT`] into the file of
/// [`OUTPUT`].
#[test]
#[ignore = "reads the requests of the differential random tests from KREPI_DRT_INPUT"]
fn answers_the_requests() {
    let path = |name: &str| std::env::var_os(name).unwrap_or_else(|| panic!("{name} is not set"));
    let input = std::fs::read_to_string(path(INPUT)).expect("the requests");
    let output = std::fs::File::create(path(OUTPUT)).expect("the file of the responses");
    answer_all(&input, &mut BufWriter::new(output)).expect("the responses are written");
}

/// Answers each sequence of `input` from the empty world on `out`.
fn answer_all(input: &str, out: &mut impl Write) -> io::Result<()> {
    let mut lines = input.lines().peekable();
    while lines.peek().is_some() {
        sequence(&mut lines, out)?;
    }
    Ok(())
}

/// Whether `line` starts a sequence.
fn starts(line: &str) -> bool {
    line == "seq" || line.starts_with("seq ")
}

/// The next line of the sequence: its first line, or one that starts none.
fn next<'a>(lines: &mut Peekable<Lines<'a>>, first: &mut bool) -> Option<&'a str> {
    let first = core::mem::replace(first, false);
    lines.next_if(|line| first || !starts(line))
}

/// Answers one sequence until the first successful `ObjectTable::new`, whose
/// storage this frame owns while [`with_table`] answers the rest.
fn sequence(lines: &mut Peekable<Lines<'_>>, out: &mut impl Write) -> io::Result<()> {
    let mut world = World {
        buffer: buffer(),
        audit: audit(),
        held: Vec::new(),
    };
    let mut first = true;
    while let Some(line) = next(lines, &mut first) {
        let built = match request(line) {
            Ok(("ObjectTable::new", args)) => new_args(&args),
            Ok((op, args)) => {
                let answer = run(&mut world, None, op, &args).unwrap_or_else(Answer::Bad);
                respond(out, &answer, None, &world)?;
                continue;
            }
            Err(reason) => Err(reason),
        };
        let (capacities, number, lengths) = match built {
            Ok(built) => built,
            Err(reason) => {
                respond(out, &Answer::Bad(reason), None, &world)?;
                continue;
            }
        };
        let mut store = Store::sized(lengths);
        match ObjectTable::new(capacities, number, store.storage()) {
            Ok(mut table) => {
                respond(out, &Answer::Ok(Vec::new()), Some(&table), &world)?;
                return with_table(lines, out, &mut world, &mut table);
            }
            Err(error) => respond(out, &Answer::Err(error), None, &world)?,
        }
    }
    Ok(())
}

/// Answers the rest of a sequence with its table.
fn with_table(
    lines: &mut Peekable<Lines<'_>>,
    out: &mut impl Write,
    world: &mut World,
    table: &mut ObjectTable<'_>,
) -> io::Result<()> {
    let mut first = false;
    while let Some(line) = next(lines, &mut first) {
        let answer = request(line).and_then(|(op, args)| run(world, Some(&mut *table), op, &args));
        respond(
            out,
            &answer.unwrap_or_else(Answer::Bad),
            Some(&*table),
            world,
        )?;
    }
    Ok(())
}

/// Writes the line of `answer` and the canonical text of the world after it,
/// and flushes them.
fn respond(
    out: &mut impl Write,
    answer: &Answer,
    table: Option<&ObjectTable<'_>>,
    world: &World,
) -> io::Result<()> {
    let line = match answer {
        Answer::Ok(fields) => {
            let fields = fields.iter().map(|(key, value)| format!(" {key}={value}"));
            format!("ok{}", fields.collect::<String>())
        }
        Answer::Err(error) => format!("err {error:?}"),
        Answer::Bad(reason) => format!("bad {reason}"),
    };
    writeln!(out, "{line}\nstate {}", text::canonical(table, world))?;
    out.flush()
}

/// The operation and the arguments of a request line: `seq <seed>` is the
/// operation `seq` with the argument `seed`.
fn request(line: &str) -> Result<(&str, Args<'_>), &'static str> {
    let words: Vec<&str> = line.split(' ').collect();
    let (op, pairs) = match words[..] {
        ["seq", seed] => ("seq", Vec::from([("seed", seed)])),
        ["op", op, ref rest @ ..] => {
            let pairs: Option<Vec<(&str, &str)>> = rest.iter().map(|w| w.split_once('=')).collect();
            (op, pairs.ok_or("line")?)
        }
        _ => return Err("line"),
    };
    let keys = text::named(&OPS, op).ok_or("op")?;
    let each = |key: &&str| pairs.iter().filter(|(name, _)| name == key).count() == 1;
    if pairs.len() != keys.len() || !keys.iter().all(each) {
        return Err("args");
    }
    Ok((op, Args(pairs)))
}

/// The capacities, the first pool number and the storage of
/// `ObjectTable::new`.
fn new_args(a: &Args<'_>) -> Result<(Capacities, u64, [usize; 5]), &'static str> {
    let capacities = text::capacities(a.get("capacities")).ok_or("args")?;
    let first = text::number(a.get("first"), 64).ok_or("args")?;
    let lengths = text::fields(a.get("storage"), 5).ok_or("args")?;
    if lengths.iter().any(|length| *length >= STORAGE) {
        return Err("args");
    }
    let length = |at: usize| lengths[at] as usize;
    Ok((capacities, first, [0, 1, 2, 3, 4].map(length)))
}

/// Requires the numbers of `text` to be `expected`.
fn constants(text: &str, expected: &[u64]) -> Result<(), &'static str> {
    let given = text::fields(text, expected.len());
    (given.as_deref() == Some(expected))
        .then_some(())
        .ok_or("args")
}

/// The reference of `text`: the handle of a reference, or a literal one.
fn reference_of(world: &World, text: &str) -> Result<ObjectRef, &'static str> {
    match text.strip_prefix('h') {
        Some(n) => match world.held.get(text::number(n, 64).ok_or("args")? as usize) {
            Some(Held::Ref(r)) => Ok(*r),
            _ => Err("handle"),
        },
        None => text::literal(text).ok_or("args"),
    }
}

/// The number and the record of the handle of a free record `text`.
fn record_of(world: &World, text: &str) -> Result<(usize, QuotaRecord), &'static str> {
    let n = text.strip_prefix('h').ok_or("args")?;
    let n = text::number(n, 64).ok_or("args")? as usize;
    match world.held.get(n) {
        Some(Held::Record(record)) => Ok((n, *record)),
        _ => Err("handle"),
    }
}

/// The starting state of the record of a process, of the value that
/// `occupy` writes (contract, Metadata quotas): every limit and usage 0 but
/// the limit of the capability slots, `capability_slots`, and the limit and
/// the ordinary usage of the page-table pages, `table_pool`.
fn start_record(capability_slots: u64, table_pool: u64) -> QuotaRecord {
    let mut record = NO_USAGE;
    record.items[ITEM_CAPABILITY_SLOTS].limit = capability_slots;
    record.items[ITEM_PAGE_TABLES] = ItemQuota {
        limit: table_pool,
        ordinary: table_pool,
        control: 0,
    };
    record
}

/// A new handle for `held`, and its name.
fn hold(world: &mut World, held: Held) -> String {
    world.held.push(held);
    format!("h{}", world.held.len() - 1)
}

/// The answer of the result of an entry: its fields on success.
fn answer<T>(result: Result<T, ObjectError>, fields: impl FnOnce(T) -> Answer) -> Answer {
    result.map_or_else(Answer::Err, fields)
}

/// No fields.
fn none<T>(_: T) -> Answer {
    Answer::Ok(Vec::new())
}

/// Runs the operation `op` with the arguments `a` on the world and the
/// table, if there is one. [`sequence`] runs the first `ObjectTable::new` of
/// a sequence, so here there is a table, and a new one that would be built
/// is not run (`table`), as in the driver of the specification.
fn run(
    world: &mut World,
    table: Option<&mut ObjectTable<'_>>,
    op: &str,
    a: &Args<'_>,
) -> Result<Answer, &'static str> {
    let num = |key: &str, bits: u32| text::number(a.get(key), bits).ok_or("args");
    let item = || text::named(&text::ITEM_NAMES, a.get("item")).ok_or("args");
    let class = || text::named(&text::CLASS_NAMES, a.get("class")).ok_or("args");
    let kind = || text::named(&text::KIND_NAMES, a.get("kind")).ok_or("args");
    let caps = || text::capacities(a.get("capacities")).ok_or("args");
    let one = |key: &'static str, value: String| Answer::Ok(Vec::from([(key, value)]));
    let table = table.ok_or("table");
    Ok(match op {
        "objects::validate_capacities" => {
            let bytes = text::hex(a.get("bytes")).ok_or("args")?;
            constants(a.get("sizes"), &SIZES)?;
            let (free, pool, cpus) = (num("free", 64)?, num("table_pool", 64)?, num("cpus", 64)?);
            let result = validate_capacities(&bytes, free, pool, cpus, num("others", 64)?);
            answer(result, |c| one("capacities", text::capacities_text(&c)))
        }
        "Capacities::allocations" => {
            let capacities = caps()?;
            constants(a.get("sizes"), &SIZES)?;
            constants(a.get("owners"), &OWNERS)?;
            one(
                "allocations",
                text::allocations_text(&capacities.allocations()),
            )
        }
        "Capacities::root_limits" => {
            let limits = caps()?.root_limits(num("committed", 64)?, num("loaded", 64)?);
            one("limits", text::limits_text(&limits))
        }
        "ObjectTable::new" => {
            let (capacities, first, lengths) = new_args(a)?;
            let mut store = Store::sized(lengths);
            match ObjectTable::new(capacities, first, store.storage()) {
                Ok(_) => return Err("table"),
                Err(error) => Answer::Err(error),
            }
        }
        "ObjectTable::resolve" => {
            let table = table?;
            let result = table.resolve(reference_of(world, a.get("reference"))?, kind()?);
            answer(result, |s| {
                one("slot", text::slot_text(s.state, s.generation, &s.record))
            })
        }
        "ObjectTable::choose" => {
            let result = table?.choose(num("pool", 64)?, class()?);
            answer(result, |slot| one("slot", slot.to_string()))
        }
        "ObjectTable::occupy" => {
            let table = table?;
            let (pool, slot) = (num("pool", 64)?, num("slot", 32)? as u32);
            let owner = match a.get("owner") {
                "kernel" => ObjectOwner::Kernel,
                owner => ObjectOwner::Process(reference_of(world, owner)?),
            };
            let result = table.occupy(&mut world.buffer, pool, slot, owner);
            answer(result, |r| {
                let handle = hold(world, Held::Ref(r));
                Answer::Ok(Vec::from([
                    ("handle", handle),
                    ("reference", text::reference_text(r)),
                ]))
            })
        }
        "ObjectTable::release" => {
            let table = table?;
            let reference = reference_of(world, a.get("reference"))?;
            answer(table.release(&mut world.buffer, reference, kind()?), none)
        }
        "QuotaRecord::check" => {
            let (_, record) = record_of(world, a.get("record"))?;
            answer(record.check(item()?, num("n", 64)?), none)
        }
        "QuotaRecord::charge" | "QuotaRecord::credit" => {
            let (n, mut record) = record_of(world, a.get("record"))?;
            let (item, amount, class) = (item()?, num("n", 64)?, class()?);
            let result = match op {
                "QuotaRecord::charge" => record.charge(item, amount, class),
                _ => record.credit(item, amount, class),
            };
            world.held[n] = Held::Record(record);
            answer(result, none)
        }
        "QuotaRecord::split" | "QuotaRecord::merge" => {
            let (p, mut parent) = record_of(world, a.get("parent"))?;
            let (c, mut child) = record_of(world, a.get("child"))?;
            if p == c {
                return Err("handle");
            }
            let result = match op {
                "QuotaRecord::split" => {
                    let item = text::named(&text::SPLIT_NAMES, a.get("item")).ok_or("args")?;
                    parent.split(&mut child, item, num("share", 64)?)
                }
                _ => parent.merge(&mut child),
            };
            world.held[p] = Held::Record(parent);
            world.held[c] = Held::Record(child);
            answer(result, none)
        }
        "QuotaRecord::start_root" => {
            let (n, mut record) = record_of(world, a.get("record"))?;
            let limits = text::limits(a.get("limits")).ok_or("args")?;
            let result = record.start_root(limits);
            world.held[n] = Held::Record(record);
            answer(result, none)
        }
        "WriteSet::stage" => {
            let table = table?;
            let key = text::key(a.get("key")).ok_or("args")?;
            answer(world.buffer.stage(table, key), none)
        }
        "WriteSet::commit" => {
            let table = table?;
            let point = match a.get("point") {
                "none" => FaultPoint::NONE,
                "armed" => FaultPoint::armed(),
                _ => return Err("args"),
            };
            answer(world.buffer.commit(table, &mut world.audit, point), none)
        }
        "WriteSet::discard" => {
            world.buffer.discard();
            none(())
        }
        "ObjectTable::counts" => {
            let table = table?;
            let pool = text::named(&text::POOL_NAMES, a.get("pool")).ok_or("args")?;
            one("counts", text::counts_text(table.counts(pool)))
        }
        "QuotaRecord::usage" => {
            let (_, record) = record_of(world, a.get("record"))?;
            let usage = record.usage(item()?);
            let (l, o, c) = (usage.limit, usage.ordinary, usage.control);
            one("usage", format!("{l}.{o}.{c}"))
        }
        "seq" => {
            num("seed", 64)?;
            none(())
        }
        "record" => one("handle", hold(world, Held::Record(NO_USAGE))),
        "start_record" => {
            let slots = num("capability_slots", 64)?;
            let record = start_record(slots, num("table_pool", 64)?);
            one("handle", hold(world, Held::Record(record)))
        }
        _ => return Err("op"),
    })
}
