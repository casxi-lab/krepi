//! The capacity record: the decoding of its object part, checks 2 to 4, the
//! pages of check 5, the eight allocations of the storage carved at boot and
//! the root's starting limits.
//!
//! Feature: krepi.kernel.object-table
//!
//! The pages of an allocation are its items times the bytes of an item,
//! rounded up to whole pages, computed exactly: the items are split into
//! whole pages of items and a rest of fewer than 4,096 items, so no product
//! leaves 64 bits unless the pages themselves do.

use super::{
    Allocation, CAPABILITY_ENTRY_BYTES, Capacities, DEVICE_GRANT_SLOT_BYTES, ENDPOINT_SLOT_BYTES,
    Limits, MAX_CAPABILITY_SLOTS, MAX_REGIONS, NOTIFICATION_SLOT_BYTES, OWNER_CAPABILITY_TABLES,
    OWNER_DEVICE_GRANTS, OWNER_ENDPOINTS, OWNER_NOTIFICATIONS, OWNER_PROCESSES,
    OWNER_REGION_TABLES, OWNER_THREADS, OWNER_WRITE_SETS, PAGE_SIZE, PROCESS_SLOT_BYTES,
    REGION_ROW_BYTES, THREAD_SLOT_BYTES, WRITE_SET_BYTES,
};

impl Capacities {
    /// The eight allocations of the storage carved at boot, in the order of
    /// their table: the five pools, a capability table of `capability_slots`
    /// entries and a VM region table of `vm_regions` rows for every slot of
    /// the process pool, and a write-set buffer for every CPU; each with its
    /// pages and its owner identity. On capacities that check 5 admitted, the
    /// pages of each fit 64 bits. It writes nothing. The boot wiring calls it
    /// once, before it carves the storage.
    pub fn allocations(&self) -> [Allocation; 8] {
        let processes = self.processes as u64;
        [
            Allocation {
                pages: pages_or_all(processes, PROCESS_SLOT_BYTES),
                owner: OWNER_PROCESSES,
            },
            Allocation {
                pages: pages_or_all(self.threads as u64, THREAD_SLOT_BYTES),
                owner: OWNER_THREADS,
            },
            Allocation {
                pages: pages_or_all(self.endpoints as u64, ENDPOINT_SLOT_BYTES),
                owner: OWNER_ENDPOINTS,
            },
            Allocation {
                pages: pages_or_all(self.notifications as u64, NOTIFICATION_SLOT_BYTES),
                owner: OWNER_NOTIFICATIONS,
            },
            Allocation {
                pages: pages_or_all(self.device_grants as u64, DEVICE_GRANT_SLOT_BYTES),
                owner: OWNER_DEVICE_GRANTS,
            },
            Allocation {
                pages: pages_or_all(
                    processes * self.capability_slots as u64,
                    CAPABILITY_ENTRY_BYTES,
                ),
                owner: OWNER_CAPABILITY_TABLES,
            },
            Allocation {
                pages: pages_or_all(processes * self.vm_regions as u64, REGION_ROW_BYTES),
                owner: OWNER_REGION_TABLES,
            },
            Allocation {
                pages: pages_or_all(self.cpus, WRITE_SET_BYTES),
                owner: OWNER_WRITE_SETS,
            },
        ]
    }

    /// `root_limits(committed, loaded)`: the root's starting limits of the
    /// five split items: for child processes, the smaller of the ordinary
    /// capacities of the process and the thread pool; for endpoints and
    /// notifications, the ordinary capacity of their pool; for committed VM
    /// pages and private pages of loaded images, the two values of the VM and
    /// loading part of the record that the caller passes. The ordinary
    /// capacity of a pool is its capacity less its control reserve. It writes
    /// nothing.
    // Called by the boot of the root, which is planned.
    #[allow(dead_code)]
    pub(crate) fn root_limits(&self, committed: u64, loaded: u64) -> Limits {
        let processes = ordinary(self.processes, self.reserved_processes);
        let threads = ordinary(self.threads, self.reserved_threads);
        let pairs = if processes <= threads {
            processes
        } else {
            threads
        };
        Limits {
            child_processes: pairs as u64,
            endpoints: ordinary(self.endpoints, self.reserved_endpoints) as u64,
            notifications: ordinary(self.notifications, self.reserved_notifications) as u64,
            committed_pages: committed,
            loaded_pages: loaded,
        }
    }

    /// `processes()`: the capacity of the process pool, which is the number
    /// of the capability tables. It writes nothing.
    pub(crate) fn processes(&self) -> u32 {
        self.processes
    }

    /// `capability_slots()`: the slots of the capability table of each
    /// process. It writes nothing.
    // Called by the module capabilities, which is planned.
    #[allow(dead_code)]
    pub(crate) fn capability_slots(&self) -> u32 {
        self.capability_slots
    }

    /// Checks 2 to 4 of the record: each of the seven fields from
    /// `processes` to `vm_regions` at least 1, `capability_slots` at most
    /// 65,536 and `vm_regions` at most the VM component's `MAX_REGIONS`; at
    /// least as many threads as processes; each control reserve at most the
    /// capacity of its pool.
    pub(super) fn valid(&self) -> bool {
        self.processes >= 1
            && self.threads >= 1
            && self.endpoints >= 1
            && self.notifications >= 1
            && self.device_grants >= 1
            && self.capability_slots >= 1
            && self.vm_regions >= 1
            && self.capability_slots <= MAX_CAPABILITY_SLOTS
            && self.vm_regions <= MAX_REGIONS
            && self.processes <= self.threads
            && self.reserved_processes <= self.processes
            && self.reserved_threads <= self.threads
            && self.reserved_endpoints <= self.endpoints
            && self.reserved_notifications <= self.notifications
            && self.reserved_device_grants <= self.device_grants
    }

    /// The pages of check 5: those of the eight allocations, of a table pool
    /// for each slot of the process pool and `others` for other holders,
    /// together; none when the sum does not fit 64 bits, which then exceeds
    /// every count of free pages.
    pub(super) fn required_pages(&self, others: u64) -> Option<u64> {
        let processes = self.processes as u64;
        let total = add(pages_of(processes, PROCESS_SLOT_BYTES), others);
        let total = add_pages(total, pages_of(self.threads as u64, THREAD_SLOT_BYTES));
        let total = add_pages(total, pages_of(self.endpoints as u64, ENDPOINT_SLOT_BYTES));
        let total = add_pages(
            total,
            pages_of(self.notifications as u64, NOTIFICATION_SLOT_BYTES),
        );
        let total = add_pages(
            total,
            pages_of(self.device_grants as u64, DEVICE_GRANT_SLOT_BYTES),
        );
        let total = add_pages(
            total,
            pages_of(
                processes * self.capability_slots as u64,
                CAPABILITY_ENTRY_BYTES,
            ),
        );
        let total = add_pages(
            total,
            pages_of(processes * self.vm_regions as u64, REGION_ROW_BYTES),
        );
        let total = add_pages(total, pages_of(self.cpus, WRITE_SET_BYTES));
        add_pages(total, self.table_pool.checked_mul(processes))
    }
}

/// The capacities of the object part of a record of at least 48 bytes, the
/// twelve unsigned 32-bit little-endian fields in the order of the field
/// table, with the pages of one table pool and the number of CPUs.
pub(super) fn decode(bytes: &[u8], table_pool: u64, cpus: u64) -> Capacities {
    Capacities {
        processes: le32(bytes, 0),
        threads: le32(bytes, 4),
        endpoints: le32(bytes, 8),
        notifications: le32(bytes, 12),
        device_grants: le32(bytes, 16),
        capability_slots: le32(bytes, 20),
        vm_regions: le32(bytes, 24),
        reserved_processes: le32(bytes, 28),
        reserved_threads: le32(bytes, 32),
        reserved_endpoints: le32(bytes, 36),
        reserved_notifications: le32(bytes, 40),
        reserved_device_grants: le32(bytes, 44),
        table_pool,
        cpus,
    }
}

/// The unsigned 32-bit little-endian value of the four bytes at `at`, which
/// the caller has checked lie in `bytes`.
fn le32(bytes: &[u8], at: usize) -> u32 {
    (bytes[at] as u32)
        | ((bytes[at + 1] as u32) << 8)
        | ((bytes[at + 2] as u32) << 16)
        | ((bytes[at + 3] as u32) << 24)
}

/// The ordinary capacity of a pool of `capacity` slots with the control
/// reserve `reserve`: its capacity less its reserve, or 0 below it.
fn ordinary(capacity: u32, reserve: u32) -> u32 {
    if reserve <= capacity {
        capacity - reserve
    } else {
        0
    }
}

/// `items` items of `bytes` bytes each, rounded up to whole pages, or none
/// when that does not fit 64 bits. `bytes` is one of the item sizes of the
/// module, below `2^16`, so the bytes of the rest fit.
fn pages_of(items: u64, bytes: u64) -> Option<u64> {
    let rest = (items % PAGE_SIZE) * bytes;
    let rest_pages = rest / PAGE_SIZE + if rest % PAGE_SIZE == 0 { 0 } else { 1 };
    match (items / PAGE_SIZE).checked_mul(bytes) {
        Some(whole) => whole.checked_add(rest_pages),
        None => None,
    }
}

/// The pages of `items` items of `bytes` bytes, as [`pages_of`] gives them,
/// or all pages, `2^64 - 1`, when they do not fit 64 bits, which check 5
/// refuses.
fn pages_or_all(items: u64, bytes: u64) -> u64 {
    match pages_of(items, bytes) {
        Some(pages) => pages,
        None => u64::MAX,
    }
}

/// `pages` plus `more`, or none when `pages` is none or the sum does not
/// fit 64 bits.
fn add(pages: Option<u64>, more: u64) -> Option<u64> {
    match pages {
        Some(pages) => pages.checked_add(more),
        None => None,
    }
}

/// `total` plus `pages`, or none when either is none or the sum does not
/// fit 64 bits.
fn add_pages(total: Option<u64>, pages: Option<u64>) -> Option<u64> {
    match pages {
        Some(pages) => add(total, pages),
        None => None,
    }
}
