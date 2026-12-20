//! The text of the host side of the differential random tests: the names of
//! the values, the values of the arguments of a request, and the values of
//! a response with the canonical text of a world, in the forms of
//! `docs/formal-verification.md` (Requests and responses, Canonical text),
//! which the driver of the specification writes in the same way.
//!
//! Feature: krepi.kernel.object-table
//!
//! The canonical text is the projection of the representation of the
//! specification, `Krepi.Statements.Objects.Representation`: the slots of the
//! pools with their states and generations, the record of a process slot and
//! the record 0 of every other slot, the counts, the record of the kernel
//! domain, the first `len` keys and copies of the buffer, the audit counters
//! and the free records of the handles. It never reads the capabilities of a
//! slot, which the representation leaves out.

use super::super::*;
use super::{Held, World};
use std::format;
use std::string::{String, ToString};
use std::vec::Vec;

/// The pools by their names, in the order of the pool numbers.
pub(super) const POOL_NAMES: [(&str, Pool); 6] = [
    ("process", Pool::Process),
    ("thread", Pool::Thread),
    ("endpoint", Pool::Endpoint),
    ("notification", Pool::Notification),
    ("device_directory", Pool::DeviceDirectory),
    ("device_grant", Pool::DeviceGrant),
];

/// The kinds by their names: the kinds of the pools, a reply and a VM region.
pub(super) const KIND_NAMES: [(&str, ObjectKind); 8] = [
    ("process", ObjectKind::Process),
    ("thread", ObjectKind::Thread),
    ("endpoint", ObjectKind::Endpoint),
    ("reply", ObjectKind::Reply),
    ("notification", ObjectKind::Notification),
    ("vm_region", ObjectKind::VmRegion),
    ("device_directory", ObjectKind::DeviceDirectory),
    ("device_grant", ObjectKind::DeviceGrant),
];

/// The allocation classes by their names.
pub(super) const CLASS_NAMES: [(&str, AllocClass); 2] = [
    ("ordinary", AllocClass::Ordinary),
    ("control", AllocClass::Control),
];

/// The quota items by their names, in the order of a record.
pub(super) const ITEM_NAMES: [(&str, QuotaItem); 7] = [
    ("child_processes", QuotaItem::ChildProcesses),
    ("endpoints", QuotaItem::Endpoints),
    ("notifications", QuotaItem::Notifications),
    ("capability_slots", QuotaItem::CapabilitySlots),
    ("committed_pages", QuotaItem::CommittedPages),
    ("loaded_pages", QuotaItem::LoadedPages),
    ("page_table_pages", QuotaItem::PageTables),
];

/// The five split items by their names.
pub(super) const SPLIT_NAMES: [(&str, SplitItem); 5] = [
    ("child_processes", SplitItem::ChildProcesses),
    ("endpoints", SplitItem::Endpoints),
    ("notifications", SplitItem::Notifications),
    ("committed_pages", SplitItem::CommittedPages),
    ("loaded_pages", SplitItem::LoadedPages),
];

/// The value of `name` in the table `names`.
pub(super) fn named<T: Copy>(names: &[(&str, T)], name: &str) -> Option<T> {
    names
        .iter()
        .find(|(text, _)| *text == name)
        .map(|(_, value)| *value)
}

/// The name of a pool.
fn pool_name(pool: Pool) -> &'static str {
    POOL_NAMES[pool_index(pool)].0
}

/// A number in decimal digits below `2^bits`.
pub(super) fn number(text: &str, bits: u32) -> Option<u64> {
    if text.is_empty() || !text.bytes().all(|byte| byte.is_ascii_digit()) {
        return None;
    }
    let value: u128 = text.parse().ok()?;
    (value < 1u128 << bits).then_some(value as u64)
}

/// `n` numbers below `2^64` joined by `/`.
pub(super) fn fields(text: &str, n: usize) -> Option<Vec<u64>> {
    let values: Option<Vec<u64>> = text.split('/').map(|part| number(part, 64)).collect();
    values.filter(|values| values.len() == n)
}

/// Bytes written as two lowercase hexadecimal digits each.
pub(super) fn hex(text: &str) -> Option<Vec<u8>> {
    let digit = |byte: u8| match byte {
        b'0'..=b'9' => Some(byte - b'0'),
        b'a'..=b'f' => Some(byte - b'a' + 10),
        _ => None,
    };
    let bytes = text.as_bytes();
    if bytes.len() % 2 != 0 {
        return None;
    }
    let pairs = bytes
        .chunks(2)
        .map(|pair| Some(digit(pair[0])? * 16 + digit(pair[1])?));
    pairs.collect()
}

/// Capacities: the twelve fields of the record, each below `2^32`, the pages
/// of a table pool and the CPUs. A test builds any capacities, as the
/// specification's driver takes any.
pub(super) fn capacities(text: &str) -> Option<Capacities> {
    let v = fields(text, 14)?;
    if v[..12].iter().any(|field| *field >= 1 << 32) {
        return None;
    }
    let f = |at: usize| v[at] as u32;
    Some(Capacities {
        processes: f(0),
        threads: f(1),
        endpoints: f(2),
        notifications: f(3),
        device_grants: f(4),
        capability_slots: f(5),
        vm_regions: f(6),
        reserved_processes: f(7),
        reserved_threads: f(8),
        reserved_endpoints: f(9),
        reserved_notifications: f(10),
        reserved_device_grants: f(11),
        table_pool: v[12],
        cpus: v[13],
    })
}

/// The limits of the five split items.
pub(super) fn limits(text: &str) -> Option<Limits> {
    let v = fields(text, 5)?;
    Some(Limits {
        child_processes: v[0],
        endpoints: v[1],
        notifications: v[2],
        committed_pages: v[3],
        loaded_pages: v[4],
    })
}

/// A literal reference `r<pool>:<slot>:<generation>`.
pub(super) fn literal(text: &str) -> Option<ObjectRef> {
    let mut parts = text.strip_prefix('r')?.split(':');
    let pool = number(parts.next()?, 64)?;
    let slot = number(parts.next()?, 32)? as u32;
    let generation = number(parts.next()?, 64)?;
    parts
        .next()
        .is_none()
        .then_some(reference(pool, slot, generation))
}

/// A key of a buffer.
pub(super) fn key(text: &str) -> Option<WriteKey> {
    let parts: Vec<&str> = text.split(':').collect();
    match parts[..] {
        ["slot", pool, slot] => Some(WriteKey::Slot(
            named(&POOL_NAMES, pool)?,
            number(slot, 32)? as u32,
        )),
        ["counts", pool] => Some(WriteKey::Counts(named(&POOL_NAMES, pool)?)),
        ["kernel"] => Some(WriteKey::Kernel),
        ["other", n] => Some(WriteKey::Other(number(n, 64)?)),
        _ => None,
    }
}

/// A reference, `r<pool number>:<slot number>:<generation>`.
pub(super) fn reference_text(r: ObjectRef) -> String {
    format!("r{}:{}:{}", r.pool, r.slot, r.generation)
}

/// A record: its seven items `<limit>.<ordinary>.<control>` joined by `,`.
pub(super) fn record_text(record: &QuotaRecord) -> String {
    let items = record.items.iter();
    let items = items.map(|item| format!("{}.{}.{}", item.limit, item.ordinary, item.control));
    items.collect::<Vec<_>>().join(",")
}

/// A slot: `<state>/<generation>/<record>`, the state `free`, `retired` or
/// the owner of an allocated slot.
pub(super) fn slot_text(state: SlotState, generation: u64, record: &QuotaRecord) -> String {
    let state = match state {
        SlotState::Free => "free".to_string(),
        SlotState::Retired => "retired".to_string(),
        SlotState::Allocated(ObjectOwner::Kernel) => "kernel".to_string(),
        SlotState::Allocated(ObjectOwner::Process(owner)) => reference_text(owner),
    };
    format!("{state}/{generation}/{}", record_text(record))
}

/// Counts, `<free>/<allocated>/<retired>`.
pub(super) fn counts_text(counts: Counts) -> String {
    format!("{}/{}/{}", counts.free, counts.allocated, counts.retired)
}

/// Capacities: the twelve fields and the table pool and CPUs, joined by `/`.
pub(super) fn capacities_text(c: &Capacities) -> String {
    let fields = [
        c.processes,
        c.threads,
        c.endpoints,
        c.notifications,
        c.device_grants,
        c.capability_slots,
        c.vm_regions,
        c.reserved_processes,
        c.reserved_threads,
        c.reserved_endpoints,
        c.reserved_notifications,
        c.reserved_device_grants,
    ];
    let mut text: Vec<String> = fields.iter().map(|field| field.to_string()).collect();
    text.extend([c.table_pool.to_string(), c.cpus.to_string()]);
    text.join("/")
}

/// The limits of the five split items joined by `/`.
pub(super) fn limits_text(l: &Limits) -> String {
    let (c, e, n, m, o) = (
        l.child_processes,
        l.endpoints,
        l.notifications,
        l.committed_pages,
        l.loaded_pages,
    );
    format!("{c}/{e}/{n}/{m}/{o}")
}

/// The allocations, `<pages>/<owner>` each joined by `,`.
pub(super) fn allocations_text(allocations: &[Allocation]) -> String {
    let each = allocations
        .iter()
        .map(|a| format!("{}/{}", a.pages, a.owner));
    each.collect::<Vec<_>>().join(",")
}

/// A key: `slot:<pool name>:<slot>`, `counts:<pool name>`, `kernel`,
/// `other:<n>` or `entry:<process>:<slot>`.
fn key_text(key: WriteKey) -> String {
    match key {
        WriteKey::Slot(pool, slot) => format!("slot:{}:{slot}", pool_name(pool)),
        WriteKey::Counts(pool) => format!("counts:{}", pool_name(pool)),
        WriteKey::Kernel => "kernel".to_string(),
        WriteKey::Other(n) => format!("other:{n}"),
        WriteKey::Entry(process, slot) => format!("entry:{process}:{slot}"),
    }
}

/// A copy: a slot, counts, a record, `none` or `entry`.
fn copy_text(copy: WriteCopy) -> String {
    match copy {
        WriteCopy::Slot(slot) => slot_text(slot.state, slot.generation, &slot.record),
        WriteCopy::Counts(counts) => counts_text(counts),
        WriteCopy::Record(record) => record_text(&record),
        WriteCopy::None => "none".to_string(),
        WriteCopy::Entry(_) => "entry".to_string(),
    }
}

/// The slots of the other carved pools and of the device directory, each
/// with the record 0.
fn objects_text(slots: &[ObjectSlot]) -> String {
    let each = slots
        .iter()
        .map(|s| slot_text(s.state, s.generation, &NO_USAGE));
    each.collect::<Vec<_>>().join(";")
}

/// The canonical text of a world with the table `table`, if there is one:
/// the pool segments, `counts=` and `kernel=` with a table, then `ws=`,
/// `audit=` and `records=`.
pub(super) fn canonical(table: Option<&ObjectTable<'_>>, world: &World) -> String {
    let mut segments = Vec::new();
    if let Some(t) = table {
        let processes = t.processes.iter();
        let processes = processes.map(|s| slot_text(s.state, s.generation, &s.record));
        let pools = [
            processes.collect::<Vec<_>>().join(";"),
            objects_text(&t.threads[..]),
            objects_text(&t.endpoints[..]),
            objects_text(&t.notifications[..]),
            objects_text(core::slice::from_ref(&t.directory)),
            objects_text(&t.device_grants[..]),
        ];
        for (at, slots) in pools.iter().enumerate() {
            segments.push(format!("pool={}:{slots}", t.first + at as u64));
        }
        let counts: Vec<String> = t.counts.iter().map(|c| counts_text(*c)).collect();
        segments.push(format!("counts={}", counts.join(";")));
        segments.push(format!("kernel={}", record_text(&t.kernel)));
    }
    let buffer = &world.buffer;
    let entries = (0..buffer.len).map(|at| {
        format!(
            "{}>{}",
            key_text(buffer.keys[at]),
            copy_text(buffer.copies[at])
        )
    });
    segments.push(format!("ws={}", entries.collect::<Vec<_>>().join(";")));
    let audit = world
        .audit
        .pools
        .iter()
        .map(|a| format!("{}/{}", a.occupied, a.released));
    segments.push(format!("audit={}", audit.collect::<Vec<_>>().join(";")));
    let records = world
        .held
        .iter()
        .enumerate()
        .filter_map(|(n, held)| match held {
            Held::Record(record) => Some(format!("h{n}:{}", record_text(record))),
            Held::Ref(_) => None,
        });
    segments.push(format!("records={}", records.collect::<Vec<_>>().join(";")));
    segments.join(" ")
}
