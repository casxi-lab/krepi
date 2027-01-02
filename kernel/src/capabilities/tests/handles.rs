//! The tables and the handles: `Tables::new` on storage of its exact size,
//! the forged, the out-of-range and the stale handles of a lookup, the order
//! of its checks, a slot that retires, a process slot whose next process
//! finds its table empty, and the number of the filled entries.
//!
//! Feature: krepi.kernel.capabilities

use super::*;

/// The kind of the capabilities of these tests.
const KIND: ObjectKind = ObjectKind::Thread;

#[test]
fn new_takes_exactly_the_entries_of_every_process() {
    let default = [64, 256, 256, 256, 32, 256, 64, 1, 1, 0, 0, 0];
    let mut records = [RECORD, RECORD, default];
    (records[0][5], records[1][5]) = (1, 8);
    for record in records {
        let capacities = capacities(record);
        let (processes, slots) = (record[0] as usize, record[5] as usize);
        for entries in [processes * slots - 1, processes * slots + 1, 0] {
            let mut storage = std::vec![UNWRITTEN; entries];
            let refused = Tables::new(capacities, &mut storage);
            let error = CapabilityError::InvalidConfiguration;
            assert_eq!(refused.err(), Some(error), "{entries} of {slots}");
            assert!(storage.iter().all(|entry| *entry == UNWRITTEN));
        }
        let mut storage = std::vec![UNWRITTEN; processes * slots];
        let tables = Tables::new(capacities, &mut storage).expect("the tables");
        assert_eq!(tables.slots, capacities.capability_slots());
        assert_eq!(tables.slots as usize * processes, storage.len());
        let fresh = blank(EntryState::Empty, 1, 0);
        assert!(storage.iter().all(|entry| entry::decode(entry) == fresh));
    }
}

#[test]
fn every_slot_of_a_table_takes_a_capability_and_no_slot_beyond_it() {
    for slots in [1, 8, 256] {
        let mut record = RECORD;
        record[5] = slots;
        let mut store = Store::new(record);
        let mut bench = Bench::new(&mut store, record);
        let (last, thread) = (0..4).map(|_| bench.process()).last().expect("4 processes");
        for slot in 0..slots as u64 {
            let filled = bench.root(last, slot, KIND, thread, ALL);
            assert_eq!(filled, handle(slot, 1));
        }
        assert_eq!(bench.used(last), slots as u64);
        for slot in [slots as u64, 65_535, 65_536, 1 << 32, u64::MAX] {
            bench.refuses(CapabilityError::InvalidSlot, |b| {
                b.install(last, slot, KIND, thread, ALL)
            });
        }
    }
}

#[test]
fn forged_out_of_range_and_stale_handles_are_refused() {
    let mut store = Store::new(RECORD);
    let mut bench = Bench::new(&mut store, RECORD);
    let ((a, thread), (b, _)) = (bench.process(), bench.process());
    // The first slot of the next table: a slot number of `capability_slots`
    // reaches no entry of another process.
    for process in [a, b] {
        let root = bench.root(process, 0, KIND, thread, ALL);
        assert_eq!(root, handle(0, 1));
    }
    let look = |handle| move |t: &mut Bench<'_>| t.lookup(a, handle, KIND, Rights::OBSERVE);
    // Forged: a slot in range that is empty, and one of another generation.
    for slot in 1..20 {
        for generation in [0, 1, 2, LAST_GENERATION] {
            let empty = CapabilityError::NoCapability;
            bench.refuses(empty, look(handle(slot, generation)));
        }
    }
    for generation in [0, 2, 3, 1 << 32, LAST_GENERATION] {
        let other = CapabilityError::StaleHandle;
        bench.refuses(other, look(handle(0, generation)));
    }
    // Out of range: every slot number from `capability_slots` on.
    for slot in [20, 65_535] {
        bench.refuses(CapabilityError::InvalidHandle, look(handle(slot, 1)));
    }
    let before = bench.state();
    for slot in 20..=65_535 {
        let found = bench.lookup(a, handle(slot, 1), KIND, Rights::OBSERVE);
        assert_eq!(found, Err(CapabilityError::InvalidHandle), "{slot}");
    }
    assert_eq!(bench.state(), before);
    // Stale: the slot is empty after the close, and then filled again.
    bench.drop(a, handle(0, 1));
    bench.refuses(CapabilityError::NoCapability, look(handle(0, 1)));
    let again = bench.root(a, 0, KIND, thread, ALL);
    assert_eq!(again, handle(0, 2));
    bench.refuses(CapabilityError::StaleHandle, look(handle(0, 1)));
    // The same handle in the other table names its own entry.
    let found = bench.lookup(b, handle(0, 1), KIND, Rights::OBSERVE);
    let expected = Found {
        entry: reference(b, handle(0, 1)),
        object: thread,
        badge: 0,
    };
    assert_eq!(found, Ok(expected));
}

/// The errors of the checks of a lookup in their order.
const ORDER: [CapabilityError; 8] = [
    CapabilityError::InvalidHandle,
    CapabilityError::NoCapability,
    CapabilityError::StaleHandle,
    CapabilityError::WrongType,
    CapabilityError::StaleReference,
    CapabilityError::PermissionDenied,
    CapabilityError::RevocationPending,
    CapabilityError::TransferPending,
];

/// Every set of broken checks gives the error of the first of them, so each
/// pair of consecutive checks does: the checks of an entry in every state
/// that holds no usable capability, and a mark on the entry or on an
/// ancestor.
#[test]
fn a_lookup_gives_the_error_of_its_first_broken_check() {
    let mut store = Store::new(RECORD);
    let mut bench = Bench::new(&mut store, RECORD);
    let ((a, thread), (b, _)) = (bench.process(), bench.process());
    let root = bench.root(a, 0, KIND, thread, ALL);
    let source = bench.child(a, root, ALL, 1, 0);
    let base = (bench.entry(0, 0), bench.entry(0, 1));
    let unusable = [
        EntryState::Empty,
        EntryState::ReservedCopy,
        EntryState::ReservedMove,
        EntryState::Retired,
    ];
    for broken in 0..256_u32 {
        let breaks = |check: u32| broken & 1 << check != 0;
        for (index, state) in unusable.into_iter().enumerate() {
            bench.put(0, 0, |entry| {
                *entry = base.0;
                if breaks(6) && index % 2 == 0 {
                    entry.revocation = RevocationMark::Removing;
                }
            });
            bench.put(0, 1, |entry| {
                *entry = base.1;
                if breaks(1) {
                    entry.state = state;
                }
                if breaks(4) {
                    entry.object.generation += 1;
                }
                if breaks(6) && index % 2 == 1 {
                    entry.revocation = RevocationMark::Removing;
                }
                if breaks(7) {
                    entry.moving = reference(b, handle(5, 1));
                }
            });
            let slot = if breaks(0) { 20 } else { 1 };
            let named = handle(slot, if breaks(2) { 2 } else { 1 });
            let kind = [KIND, ObjectKind::Endpoint][breaks(3) as usize];
            let right = [Rights::CONTROL, Rights::CREATE][breaks(5) as usize];
            let found = bench.lookup(a, named, kind, right);
            let expected = match (0..8).find(|check| breaks(*check)) {
                Some(first) => Err(ORDER[first as usize]),
                None => Ok(Found {
                    entry: reference(a, source),
                    object: thread,
                    badge: 0,
                }),
            };
            assert_eq!(found, expected, "{broken:#010b} {state:?}");
        }
    }
}

/// A mark on a live ancestor refuses the entries below it, in whatever table
/// it lies, and a mark on the entry of a stale reference of the path does
/// not.
#[test]
fn only_the_marks_of_live_ancestors_refuse_a_lookup() {
    let mut store = Store::new(RECORD);
    let mut bench = Bench::new(&mut store, RECORD);
    let ((a, thread), (b, _)) = (bench.process(), bench.process());
    let mut last = bench.root(a, 0, KIND, thread, ALL);
    for slot in 1..=16 {
        last = bench.child(a, last, ALL, slot, 0);
    }
    // The end of the chain, with its path of 16 references, in table 1.
    let end = bench.entry(0, 16);
    bench.put(1, 3, |entry| *entry = Entry { epoch: 1, ..end });
    let look = |t: &mut Bench<'_>| t.lookup(b, handle(3, 1), KIND, Rights::OBSERVE);
    for slot in 0..16 {
        bench.put(0, slot, |entry| entry.revocation = RevocationMark::Removing);
        bench.refuses(CapabilityError::RevocationPending, look);
        // The entry of the reference is not live: another generation of the
        // slot, another process, or no capability.
        for change in 0..3 {
            let entry = bench.entry(0, slot);
            bench.put(0, slot, |entry| match change {
                0 => entry.generation += 1,
                1 => entry.epoch += 1,
                _ => entry.state = EntryState::Empty,
            });
            assert!(look(&mut bench).is_ok(), "{slot} {change}");
            bench.put(0, slot, |changed| *changed = entry);
        }
        bench.put(0, slot, |entry| entry.revocation = RevocationMark::Clear);
        assert!(look(&mut bench).is_ok());
    }
}

/// The generation before the last leaves the slot empty at the last one,
/// which is given once, and the slot stays retired until another process
/// takes the process slot. That process finds every slot empty at generation
/// 1, and a reference to an entry of the earlier process names no entry of
/// the new one.
#[test]
fn a_slot_retires_and_the_next_process_starts_anew() {
    let mut store = Store::new(RECORD);
    let mut bench = Bench::new(&mut store, RECORD);
    let ((b, _), (a, own)) = (bench.process(), bench.process());
    let (_, thread) = bench.process();
    let old = blank(EntryState::Empty, LAST_GENERATION - 1, 1);
    bench.put(1, 0, |entry| *entry = old);
    let last = handle(0, LAST_GENERATION);
    let install = |slot| move |t: &mut Bench<'_>| t.install(a, slot, KIND, thread, ALL);
    let before = handle(0, LAST_GENERATION - 1);
    assert_eq!(bench.write(install(0)), Ok(before));
    bench.drop(a, before);
    let next = blank(EntryState::Empty, LAST_GENERATION, 1);
    assert_eq!(bench.entry(1, 0), next);
    assert_eq!(bench.write(install(0)), Ok(last));
    for slot in 1..20 {
        assert_eq!(bench.write(install(slot)), Ok(handle(slot, 1)));
    }
    // A child in another table, whose path names slot 1 of the earlier
    // process.
    let parent = reference(a, handle(1, 1));
    let child = bench.entry(1, 1);
    bench.put(0, 0, |entry| {
        *entry = Entry { epoch: 1, ..child };
        entry.path[0] = parent;
    });
    for slot in 1..20 {
        bench.drop(a, handle(slot, 1));
    }
    bench.drop(a, last);
    let retired = blank(EntryState::Retired, LAST_GENERATION, 1);
    assert_eq!(bench.entry(1, 0), retired);
    bench.refuses(CapabilityError::GenerationExhausted, install(0));
    bench.refuses(CapabilityError::NoCapability, |t| {
        t.lookup(a, last, KIND, Rights::OBSERVE)
    });

    assert_eq!(bench.release(&[a, own]), Ok(()));
    let (next, _) = bench.process();
    assert_eq!((next.slot, next.generation), (a.slot, a.generation + 1));
    for slot in 0..20 {
        let look = |t: &mut Bench<'_>| t.lookup(next, handle(slot, 1), KIND, Rights::OBSERVE);
        bench.refuses(CapabilityError::NoCapability, look);
        let filled = bench.root(next, slot, KIND, thread, ALL);
        assert_eq!(filled, handle(slot, 1));
        assert_eq!(bench.entry(1, slot as u32).epoch, 2);
    }
    // Slot 1 is filled at generation 1 again, for the new process.
    bench.put(1, 1, |entry| entry.revocation = RevocationMark::Removing);
    assert!(bench.lookup(b, handle(0, 1), KIND, Rights::OBSERVE).is_ok());
    bench.put(0, 0, |entry| entry.path[0].epoch = 2);
    let found = bench.lookup(b, handle(0, 1), KIND, Rights::OBSERVE);
    assert_eq!(found, Err(CapabilityError::RevocationPending));
}

/// A filled entry counts once, usable or reserved, and an empty or a retired one does
/// not. The number is that of the entries: one that stays counts also when its process no
/// longer has the charge, and in the table of a process slot without a process.
#[test]
fn the_filled_entries_are_counted_without_their_charges() {
    let mut store = Store::new(RECORD);
    let mut bench = Bench::new(&mut store, RECORD);
    let ((a, _), (b, thread)) = (bench.process(), bench.process());
    let filled = |t: &Bench<'_>| t.tables.filled(&t.table);
    assert_eq!(filled(&bench), 0);
    for slot in 0..20 {
        bench.root(a, slot, KIND, thread, ALL);
    }
    assert_eq!(filled(&bench), 20);
    bench.reservation(a, handle(0, 1), 1, TransferMode::Copy, (b, 0));
    bench.reservation(a, handle(1, 1), 1, TransferMode::Move, (b, 1));
    assert_eq!(filled(&bench), 22);
    bench.drop(a, handle(2, 1));
    let retired = blank(EntryState::Retired, LAST_GENERATION, 1);
    bench.put(b.slot, 2, |entry| *entry = retired);
    let charged = |t: &Bench<'_>| t.used(a) + t.used(b);
    assert_eq!((filled(&bench), charged(&bench)), (21, 21));

    let (item, ordinary) = (QuotaItem::CapabilitySlots, AllocClass::Ordinary);
    bench.change_record(a, |record| record.credit(item, 1, ordinary));
    bench.commit(FaultPoint::NONE).expect("a commit");
    assert_eq!((filled(&bench), charged(&bench)), (21, 20));
    let left = bench.entry(a.slot, 3);
    bench.put(3, 0, |entry| *entry = left);
    assert_eq!((filled(&bench), charged(&bench)), (22, 20));
}
