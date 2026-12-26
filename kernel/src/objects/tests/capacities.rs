//! The capacity record: each of checks 2 to 5 at its limit and one beyond,
//! the order of checks 4 and 5, the eight allocations of the default record
//! and of a record at the limits, the root's starting limits and the checks
//! of `ObjectTable::new`.
//!
//! Feature: krepi.kernel.object-table
//!
//! The pages are computed here independently, in 128-bit arithmetic, from
//! the formula of the contract: items times the bytes of an item, rounded
//! up to whole pages of 4,096 bytes.

use super::*;

/// The pages of `items` items of `bytes` bytes, rounded up to whole pages.
fn pages(items: u128, bytes: u64) -> u128 {
    (items * bytes as u128).div_ceil(4096)
}

/// The pages of the eight allocations of a record for `cpus` CPUs, in the
/// order of the allocation table.
fn model(fields: [u32; 12], cpus: u64) -> [u128; 8] {
    let processes = fields[0] as u128;
    [
        pages(processes, PROCESS_SLOT_BYTES),
        pages(fields[1] as u128, THREAD_SLOT_BYTES),
        pages(fields[2] as u128, ENDPOINT_SLOT_BYTES),
        pages(fields[3] as u128, NOTIFICATION_SLOT_BYTES),
        pages(fields[4] as u128, DEVICE_GRANT_SLOT_BYTES),
        pages(processes * fields[5] as u128, CAPABILITY_ENTRY_BYTES),
        pages(processes * fields[6] as u128, REGION_ROW_BYTES),
        pages(cpus as u128, WRITE_SET_BYTES),
    ]
}

/// The pages of check 5: the eight allocations, a segment of the table pool
/// for each slot of the process pool and the pages for other holders.
fn required(fields: [u32; 12], table_pool: u64, cpus: u64, others: u64) -> u128 {
    let allocations: u128 = model(fields, cpus).iter().sum();
    allocations + table_pool as u128 * fields[0] as u128 + others as u128
}

/// `validate_capacities` of a record with every page free.
fn check(fields: [u32; 12]) -> Result<Capacities, ObjectError> {
    validate_capacities(&record(fields), u64::MAX, TABLE_POOL, 1, 0)
}

/// A record that passes checks 2 to 4 with different values in every field.
const VARIED: [u32; 12] = [2, 3, 4, 5, 6, 100, 10, 1, 1, 2, 3, 4];

#[test]
fn each_field_is_accepted_at_one_and_refused_at_zero() {
    for field in 0..7 {
        let mut ones = fields(&[]);
        assert!(check(ones).is_ok(), "{}", FIELDS[field]);
        ones[field] = 0;
        assert_eq!(
            check(ones),
            Err(ObjectError::InvalidConfiguration),
            "{}",
            FIELDS[field]
        );
    }
}

#[test]
fn widths_of_capability_slots_and_regions_are_checked() {
    let at = fields(&[("capability_slots", 65_536), ("vm_regions", 256)]);
    assert!(check(at).is_ok());
    let slots = fields(&[("capability_slots", 65_537)]);
    assert_eq!(check(slots), Err(ObjectError::InvalidConfiguration));
    let regions = fields(&[("vm_regions", 257)]);
    assert_eq!(check(regions), Err(ObjectError::InvalidConfiguration));
}

#[test]
fn threads_are_at_least_processes() {
    assert!(check(fields(&[("processes", 7), ("threads", 7)])).is_ok());
    let fewer = fields(&[("processes", 7), ("threads", 6)]);
    assert_eq!(check(fewer), Err(ObjectError::InvalidConfiguration));
}

#[test]
fn a_reserve_is_at_most_its_pool() {
    for reserve in 7..12 {
        let mut at = [5; 12];
        at[reserve] = 5;
        for (field, value) in at.iter_mut().enumerate().skip(7) {
            if field != reserve {
                *value = 0;
            }
        }
        assert!(check(at).is_ok(), "{}", FIELDS[reserve]);
        at[reserve] = 6;
        assert_eq!(
            check(at),
            Err(ObjectError::InvalidConfiguration),
            "{}",
            FIELDS[reserve]
        );
    }
}

#[test]
fn a_record_of_47_bytes_is_refused_and_one_of_64_read_to_48() {
    let bytes = record(VARIED);
    let short = validate_capacities(&bytes[..47], u64::MAX, TABLE_POOL, 1, 0);
    assert_eq!(short, Err(ObjectError::InvalidConfiguration));
    let mut long = [0xff; 64];
    long[..48].copy_from_slice(&bytes);
    let read = validate_capacities(&long, u64::MAX, TABLE_POOL, 1, 0);
    assert_eq!(read, check(VARIED));
}

#[test]
fn check_five_is_met_exactly_and_missed_by_one_page() {
    for others in [0, 10] {
        for cpus in [1, 4] {
            let pages = required(VARIED, TABLE_POOL, cpus, others) as u64;
            let bytes = record(VARIED);
            let exact = validate_capacities(&bytes, pages, TABLE_POOL, cpus, others);
            assert!(exact.is_ok(), "{others} {cpus}");
            let short = validate_capacities(&bytes, pages - 1, TABLE_POOL, cpus, others);
            assert_eq!(
                short,
                Err(ObjectError::InsufficientMemory),
                "{others} {cpus}"
            );
        }
    }
}

#[test]
fn pages_beyond_64_bits_are_insufficient_memory() {
    let bytes = record(VARIED);
    let pool = validate_capacities(&bytes, u64::MAX, u64::MAX, 1, 0);
    assert_eq!(pool, Err(ObjectError::InsufficientMemory));
    let others = validate_capacities(&bytes, u64::MAX, TABLE_POOL, 1, u64::MAX);
    assert_eq!(others, Err(ObjectError::InsufficientMemory));
    let cpus = validate_capacities(&bytes, u64::MAX, TABLE_POOL, u64::MAX, 0);
    assert_eq!(cpus, Err(ObjectError::InsufficientMemory));
}

#[test]
fn check_four_comes_before_check_five() {
    let mut both = VARIED;
    both[7] = both[0] + 1;
    let result = validate_capacities(&record(both), 0, TABLE_POOL, 1, 0);
    assert_eq!(result, Err(ObjectError::InvalidConfiguration));
}

#[test]
fn the_default_record_of_qemu_virt_passes_the_checks() {
    assert!(QEMU_VIRT_DEFAULTS[0] >= 64 && QEMU_VIRT_DEFAULTS[1] >= 256);
    // 4 + 4 + 4 + 4 + 1 + 2944 + 64 + 12 pages and 64 segments of 32.
    let pages = 3037 + 64 * 32;
    assert_eq!(required(QEMU_VIRT_DEFAULTS, TABLE_POOL, 1, 0), pages);
    let bytes = record(QEMU_VIRT_DEFAULTS);
    let exact = validate_capacities(&bytes, pages as u64, TABLE_POOL, 1, 0);
    assert!(exact.is_ok());
    let short = validate_capacities(&bytes, pages as u64 - 1, TABLE_POOL, 1, 0);
    assert_eq!(short, Err(ObjectError::InsufficientMemory));
}

#[test]
fn allocations_give_their_pages_and_distinct_owners() {
    let owners = [
        OWNER_PROCESSES,
        OWNER_THREADS,
        OWNER_ENDPOINTS,
        OWNER_NOTIFICATIONS,
        OWNER_DEVICE_GRANTS,
        OWNER_CAPABILITY_TABLES,
        OWNER_REGION_TABLES,
        OWNER_WRITE_SETS,
    ];
    for (index, owner) in owners.iter().enumerate() {
        assert_ne!(*owner, 0);
        assert!(!owners[..index].contains(owner));
    }
    let defaults = caps(QEMU_VIRT_DEFAULTS).allocations();
    let literal = [4, 4, 4, 4, 1, 2944, 64, 12];
    for (index, allocation) in defaults.iter().enumerate() {
        assert_eq!(allocation.pages, literal[index]);
        assert_eq!(allocation.owner, owners[index]);
    }
    let max = u32::MAX;
    let limits = [
        max, max, max, max, max, 65_536, 256, max, max, max, max, max,
    ];
    for cpus in [1, 4, 256] {
        let capacities = validate_capacities(&record(limits), u64::MAX, TABLE_POOL, cpus, 0);
        let allocations = capacities.expect("the record at the limits").allocations();
        let expected = model(limits, cpus);
        for (index, allocation) in allocations.iter().enumerate() {
            assert_eq!(allocation.pages as u128, expected[index]);
            assert_eq!(allocation.owner, owners[index]);
        }
    }
}

#[test]
fn root_limits_follow_the_ordinary_capacities() {
    let none = caps([4, 6, 5, 3, 1, 1, 1, 0, 0, 0, 0, 0]).root_limits(8, 9);
    let expected = Limits {
        child_processes: 4,
        endpoints: 5,
        notifications: 3,
        committed_pages: 8,
        loaded_pages: 9,
    };
    assert_eq!(none, expected);
    let full = caps([4, 6, 5, 3, 1, 1, 1, 4, 6, 5, 3, 1]).root_limits(0, 0);
    let zero = Limits {
        child_processes: 0,
        endpoints: 0,
        notifications: 0,
        committed_pages: 0,
        loaded_pages: 0,
    };
    assert_eq!(full, zero);
    let threads = caps([4, 5, 5, 3, 1, 1, 1, 1, 3, 2, 1, 0]).root_limits(1, 2);
    let below = Limits {
        child_processes: 2,
        endpoints: 3,
        notifications: 2,
        committed_pages: 1,
        loaded_pages: 2,
    };
    assert_eq!(threads, below);
}

#[test]
fn new_checks_its_storage_and_first_pool_number() {
    let capacities = caps(fields(&[
        ("processes", 2),
        ("threads", 3),
        ("endpoints", 4),
        ("notifications", 5),
        ("device_grants", 6),
    ]));
    let lengths = [2, 3, 4, 5, 6];
    for short in 0..5 {
        for change in [-1, 1] {
            let mut sized = lengths;
            sized[short] = (sized[short] as i64 + change) as usize;
            let mut store = Store::sized(sized);
            let result = ObjectTable::new(capacities, 1, store.storage()).err();
            assert_eq!(result, Some(ObjectError::InvalidConfiguration));
            assert!(untouched(&store));
        }
    }
    let last = u64::MAX - 5;
    for (first, accepted) in [(0, false), (1, true), (last, true), (last + 1, false)] {
        let mut store = Store::of(&capacities);
        let result = ObjectTable::new(capacities, first, store.storage()).err();
        let expected = if accepted {
            None
        } else {
            Some(ObjectError::InvalidConfiguration)
        };
        assert_eq!(result, expected, "{first}");
        assert!(accepted || untouched(&store), "{first}");
    }
    let mut invalid = capacities;
    invalid.threads = 1;
    let mut store = Store::of(&invalid);
    let result = ObjectTable::new(invalid, 1, store.storage()).err();
    assert_eq!(result, Some(ObjectError::InvalidConfiguration));
    assert!(untouched(&store));
}

/// Whether every slot of the five carved pools of the storage still holds
/// what unwritten storage holds in these tests, as after a rejected `new`.
fn untouched(store: &Store) -> bool {
    store.processes.iter().all(|slot| *slot == STALE_PROCESS)
        && store.threads.iter().all(|slot| *slot == STALE_OBJECT)
        && store.endpoints.iter().all(|slot| *slot == STALE_OBJECT)
        && store.notifications.iter().all(|slot| *slot == STALE_OBJECT)
        && store.grants.iter().all(|slot| *slot == STALE_OBJECT)
}

#[test]
fn new_writes_every_slot_the_counts_and_the_kernel_record() {
    let capacities = caps(fields(&[
        ("processes", 2),
        ("threads", 3),
        ("endpoints", 4),
        ("notifications", 5),
        ("device_grants", 6),
    ]));
    let mut store = Store::of(&capacities);
    let table = store.table(capacities, 9);
    let fresh = snapshot(&table);
    assert!(fresh.processes.iter().all(|slot| *slot == FRESH_PROCESS));
    for pool in &fresh.objects {
        assert!(pool.iter().all(|slot| *slot == FRESH_OBJECT));
    }
    let free = |n| Counts {
        free: n,
        allocated: 0,
        retired: 0,
    };
    let directory = Counts {
        free: 0,
        allocated: 1,
        retired: 0,
    };
    let counts = [free(2), free(3), free(4), free(5), directory, free(6)];
    assert_eq!(fresh.counts, counts);
    assert_eq!(
        fresh.directory.state,
        SlotState::Allocated(ObjectOwner::Kernel)
    );
    assert_eq!(fresh.directory.generation, 1);
    assert_eq!(fresh.kernel, NO_USAGE);
    assert_eq!(fresh.first, 9);
}
