//! The object table: its construction on the carved storage, the resolution
//! of references, the choice of free slots, the occupation and the release
//! of slots on the copies of a write set, the counts, the slots and entries
//! that the buffer stages and writes back, and the counts of capabilities.
//!
//! Feature: krepi.kernel.object-table
//!
//! The pool numbers are the first pool number and the five after it, in the
//! order of [`Pool`], so a number names at most one pool. A slot number is
//! compared with the capacity of its pool and with the length of the slice
//! of the pool before the slot is read, so every representable reference
//! gives a result or an error.

use super::{
    AllocClass, Audit, CapabilityEntry, Capacities, Counts, FRESH_OBJECT, FRESH_PROCESS,
    ITEM_CAPABILITY_SLOTS, ITEM_CHILD_PROCESSES, ITEM_COMMITTED_PAGES, ITEM_ENDPOINTS,
    ITEM_LOADED_PAGES, ITEM_NOTIFICATIONS, ItemQuota, NO_ITEM_USAGE, NO_USAGE, ObjectError,
    ObjectKind, ObjectOwner, ObjectRef, ObjectSlot, ObjectTable, Occupant, POOLS, Pool,
    ProcessSlot, QuotaRecord, Slot, SlotState, Storage, WriteCopy, WriteKey, WriteSet,
    is_allocated, is_free, kind_pool, pool_index, same_pool,
};

impl<'a> ObjectTable<'a> {
    /// `ObjectTable::new(capacities, first, storage)`: the table of the
    /// capacities on the storage of the five carved pools, whose pools take
    /// the pool number `first` and the five after it. It checks, in this
    /// order, each with `InvalidConfiguration`: the capacities pass checks 2
    /// to 4; each slice of the five pools holds exactly the capacity of its
    /// pool; `first` is not 0 and its five successors fit 64 bits. Then it
    /// writes every slot of the five pools free at generation 1, their counts,
    /// the slot of the device directory allocated at generation 1 for the
    /// kernel domain and the record of the kernel domain with every limit and
    /// usage 0. The boot wiring calls it once, for the kernel root. It writes
    /// no entry of the capability tables, whatever their number.
    pub fn new(
        capacities: Capacities,
        first: u64,
        storage: Storage<'a>,
    ) -> Result<ObjectTable<'a>, ObjectError> {
        if !capacities.valid() {
            return Err(ObjectError::InvalidConfiguration);
        }
        let lengths = [
            storage.processes.len(),
            storage.threads.len(),
            storage.endpoints.len(),
            storage.notifications.len(),
            storage.device_grants.len(),
        ];
        if !fits(&capacities, lengths) {
            return Err(ObjectError::InvalidConfiguration);
        }
        if first == 0 {
            return Err(ObjectError::InvalidConfiguration);
        }
        match first.checked_add(POOLS as u64 - 1) {
            Some(_) => {}
            None => return Err(ObjectError::InvalidConfiguration),
        }
        // The capabilities component checks the number of the entries and
        // writes them; the result of this entry depends on the five carved
        // pools alone, as its specification states.
        fresh_processes(storage.processes);
        fresh_objects(storage.threads);
        fresh_objects(storage.endpoints);
        fresh_objects(storage.notifications);
        fresh_objects(storage.device_grants);
        Ok(ObjectTable {
            capacities,
            first,
            processes: storage.processes,
            threads: storage.threads,
            endpoints: storage.endpoints,
            notifications: storage.notifications,
            device_grants: storage.device_grants,
            capability_tables: storage.capability_tables,
            directory: ObjectSlot {
                state: SlotState::Allocated(ObjectOwner::Kernel),
                generation: 1,
                capabilities: 0,
            },
            counts: [
                all_free(capacities.processes),
                all_free(capacities.threads),
                all_free(capacities.endpoints),
                all_free(capacities.notifications),
                Counts {
                    free: 0,
                    allocated: 1,
                    retired: 0,
                },
                all_free(capacities.device_grants),
            ],
            kernel: NO_USAGE,
        })
    }

    /// `resolve(reference, kind)`: the slot of a live reference to an object
    /// of the kind. It checks in this order: the pool number of the reference
    /// is the number of the pool of the kind, and a reply or a VM region has
    /// no pool (`WrongPool`); the slot number is below the capacity of the
    /// pool, the slot is allocated and its generation equals that of the
    /// reference (`StaleReference`). It writes nothing.
    pub(crate) fn resolve(
        &self,
        reference: ObjectRef,
        kind: ObjectKind,
    ) -> Result<Slot, ObjectError> {
        resolve_in(self.view(), reference, kind)
    }

    /// `occupant(pool, slot)`: the object that slot `slot` of the pool holds, or
    /// none for a free, a retired and a missing slot. It writes nothing.
    pub(crate) fn occupant(&self, pool: Pool, slot: u32) -> Option<Occupant> {
        occupant_in(self.view(), pool, slot)
    }

    /// `choose(pool, class)`: the lowest free slot of the range of the class
    /// in the pool of the number. The ordinary range of a pool of capacity
    /// `N` and control reserve `r` is the slots 0 to `N - r - 1`, the
    /// reserved tail the slots `N - r` to `N - 1`; an ordinary allocation
    /// takes the lowest free slot of the ordinary range, a control allocation
    /// that of the reserved tail and, when the tail has none, that of the
    /// ordinary range. A retired slot is not free. It checks the pool number
    /// (`WrongPool`) and then that the range has a free slot
    /// (`PoolExhausted`). It writes nothing.
    pub(crate) fn choose(&self, pool: u64, class: AllocClass) -> Result<u32, ObjectError> {
        choose_in(self.view(), pool, class)
    }

    /// `occupy(pool, slot, owner)`, on the copies of `buffer`: the copy of
    /// the free slot `slot` of the pool of the number made allocated with the
    /// owner at its generation, for a process slot with the starting state of
    /// its quota record, one slot moved from free to allocated on the copy of
    /// the counts of the pool, and the reference of the new object. It checks
    /// the pool number (`WrongPool`), then that the buffer holds the copies of
    /// the slot and of the counts of its pool, that the slot number is below
    /// the capacity and that the slot is free (`InvalidState`).
    pub(crate) fn occupy(
        &self,
        buffer: &mut WriteSet,
        pool: u64,
        slot: u32,
        owner: ObjectOwner,
    ) -> Result<ObjectRef, ObjectError> {
        occupy_copies(self.capacities, self.first, buffer, pool, slot, owner)
    }

    /// `release(reference, kind)`, on the copies of `buffer`: the copy of the
    /// slot of a live reference made free at the next generation, or retired
    /// when its generation is `2^64 - 1`, with its owner and its record
    /// cleared, and one slot moved from allocated to free or to retired on
    /// the copy of the counts of its pool. It checks in this order: the pool
    /// number of the kind (`WrongPool`); the slot number below the capacity
    /// (`StaleReference`); the copies of the slot and of the counts in the
    /// buffer (`InvalidState`); on the copy, the slot allocated at the
    /// generation of the reference (`StaleReference`); and that the slot is
    /// neither that of the device directory nor a process slot whose record
    /// counts a usage other than its page-table pages (`InvalidState`).
    pub(crate) fn release(
        &self,
        buffer: &mut WriteSet,
        reference: ObjectRef,
        kind: ObjectKind,
    ) -> Result<(), ObjectError> {
        release_copies(self.capacities, self.first, buffer, reference, kind)
    }

    /// `counts(pool)`: the free, allocated and retired slots of the pool. It
    /// writes nothing.
    pub(crate) fn counts(&self, pool: Pool) -> Counts {
        self.counts[pool_index(pool)]
    }

    /// `entry(process, slot)`: entry `slot` of the capability table of
    /// process slot `process`, or none beyond the capacities or the storage
    /// of the tables. It writes nothing.
    // Called by the tests; the module capabilities reads the slice of
    // `entries`.
    #[allow(dead_code)]
    pub(crate) fn entry(&self, process: u32, slot: u32) -> Option<CapabilityEntry> {
        entry_in(self.view(), process, slot)
    }

    /// `entries()`: the entries of the capability tables, `capability_slots`
    /// for each process slot in their order, as the storage of the table
    /// holds them. It writes nothing.
    pub(crate) fn entries(&self) -> &[CapabilityEntry] {
        self.capability_tables
    }

    /// `capability_count(pool, slot)`: the count of capabilities of slot
    /// `slot` of the pool, or none beyond the slots of the pool. It writes
    /// nothing.
    pub(crate) fn capability_count(&self, pool: Pool, slot: u32) -> Option<u64> {
        count_in(self.view(), pool, slot)
    }

    /// `set_capability_count(pool, slot, count)`: writes `count` in place as
    /// the count of capabilities of slot `slot` of the pool, and nothing else;
    /// nothing beyond the slots of the pool.
    pub(crate) fn set_capability_count(&mut self, pool: Pool, slot: u32, count: u64) {
        let index = slot as usize;
        match pool {
            Pool::Process => set_process_count(self.processes, index, count),
            Pool::Thread => set_object_count(self.threads, index, count),
            Pool::Endpoint => set_object_count(self.endpoints, index, count),
            Pool::Notification => set_object_count(self.notifications, index, count),
            Pool::DeviceDirectory => {
                if index == 0 {
                    self.directory.capabilities = count;
                }
            }
            Pool::DeviceGrant => set_object_count(self.device_grants, index, count),
        }
    }

    /// The view of the table that the private functions behind its entries
    /// read: copies of its fields and its six slices reborrowed shared. An
    /// entry that takes the table by `&` and reads its slots passes the view
    /// to such a function and holds no branch itself.
    pub(super) fn view(&self) -> TableView<'_> {
        TableView {
            capacities: self.capacities,
            first: self.first,
            processes: self.processes,
            threads: self.threads,
            endpoints: self.endpoints,
            notifications: self.notifications,
            device_grants: self.device_grants,
            capability_tables: self.capability_tables,
            directory: self.directory,
            counts: self.counts,
            kernel: self.kernel,
        }
    }

    /// Writes back the copy of `key`, as `WriteSet::commit` does, and
    /// increases the counts of `audit` of the pool of a slot for an
    /// allocated copy of a free slot or a free or retired copy of an
    /// allocated one. A key of another component, a copy of another kind than
    /// its key, a slot beyond its pool and an entry beyond the tables write
    /// nothing, and the copy of an entry no count of capabilities.
    // The source mutants change the condition of an `if`, not a guard.
    #[allow(clippy::collapsible_match)]
    pub(super) fn store(&mut self, audit: &mut Audit, key: WriteKey, copy: WriteCopy) {
        match key {
            WriteKey::Slot(pool, slot) => match copy {
                WriteCopy::Slot(new) => self.store_slot(audit, pool, slot, new),
                _ => {}
            },
            WriteKey::Counts(pool) => match copy {
                WriteCopy::Counts(counts) => self.counts[pool_index(pool)] = counts,
                _ => {}
            },
            WriteKey::Kernel => match copy {
                WriteCopy::Record(record) => self.kernel = record,
                _ => {}
            },
            WriteKey::Other(_) => {}
            WriteKey::Entry(process, slot) => match copy {
                WriteCopy::Entry(entry) => {
                    if process < self.capacities.processes
                        && slot < self.capacities.capability_slots
                    {
                        let index = process as usize * self.capacities.capability_slots as usize
                            + slot as usize;
                        if index < self.capability_tables.len() {
                            self.capability_tables[index] = entry;
                        }
                    }
                }
                _ => {}
            },
        }
    }

    /// Writes back the copy `new` of slot `slot` of the pool and counts it in
    /// `audit`; nothing beyond the pool.
    fn store_slot(&mut self, audit: &mut Audit, pool: Pool, slot: u32, new: Slot) {
        match slot_in(self.view(), pool, slot) {
            Some(old) => {
                count(audit, pool, old.state, new.state);
                self.set_slot(pool, slot as usize, new);
            }
            None => {}
        }
    }

    /// Writes `new` into slot `index` of the pool, which is below its
    /// capacity; a slot of a pool other than the process pool holds no
    /// record.
    fn set_slot(&mut self, pool: Pool, index: usize, new: Slot) {
        match pool {
            Pool::Process => set_process(self.processes, index, new),
            Pool::Thread => set_object(self.threads, index, new),
            Pool::Endpoint => set_object(self.endpoints, index, new),
            Pool::Notification => set_object(self.notifications, index, new),
            Pool::DeviceDirectory => {
                self.directory.state = new.state;
                self.directory.generation = new.generation;
            }
            Pool::DeviceGrant => set_object(self.device_grants, index, new),
        }
    }
}

/// The table as the private functions behind its entries read it, which
/// [`ObjectTable::view`] gives: copies of the capacities, the first pool
/// number, the slot of the device directory, the counts and the record of
/// the kernel domain, and the six slices of its storage reborrowed
/// shared. The pinned Aeneas rejects a branch in a function that holds a
/// shared reference to the table, which holds mutable slices, and
/// translates the branches of a function that takes the view.
#[derive(Clone, Copy)]
pub(super) struct TableView<'b> {
    /// The capacities.
    capacities: Capacities,
    /// The number of the process pool.
    first: u64,
    /// The process pool.
    processes: &'b [ProcessSlot],
    /// The thread pool.
    threads: &'b [ObjectSlot],
    /// The endpoint pool.
    endpoints: &'b [ObjectSlot],
    /// The notification pool.
    notifications: &'b [ObjectSlot],
    /// The device-grant pool.
    device_grants: &'b [ObjectSlot],
    /// The entries of the capability tables.
    capability_tables: &'b [CapabilityEntry],
    /// The slot of the device directory.
    directory: ObjectSlot,
    /// The counts of the six pools, in the order of [`Pool`].
    counts: [Counts; POOLS],
    /// The quota record of the kernel domain.
    kernel: QuotaRecord,
}

/// The body of `ObjectTable::resolve` on the view of the table, which holds
/// its checks.
fn resolve_in(
    view: TableView<'_>,
    reference: ObjectRef,
    kind: ObjectKind,
) -> Result<Slot, ObjectError> {
    let pool = match kind_pool(kind) {
        Some(pool) => pool,
        None => return Err(ObjectError::WrongPool),
    };
    if !numbers(view.first, pool, reference.pool) {
        return Err(ObjectError::WrongPool);
    }
    match slot_in(view, pool, reference.slot) {
        Some(slot) => {
            if live_at(slot, reference.generation) {
                Ok(slot)
            } else {
                Err(ObjectError::StaleReference)
            }
        }
        None => Err(ObjectError::StaleReference),
    }
}

/// The body of `ObjectTable::choose` on the view of the table, which holds
/// its checks and its search.
fn choose_in(view: TableView<'_>, pool: u64, class: AllocClass) -> Result<u32, ObjectError> {
    let pool = match pool_of(view.first, pool) {
        Some(pool) => pool,
        None => return Err(ObjectError::WrongPool),
    };
    let capacity = capacity(&view.capacities, pool);
    let ordinary = ordinary_range(capacity, reserve(&view.capacities, pool));
    let found = match class {
        AllocClass::Ordinary => lowest_free(view, pool, 0, ordinary),
        AllocClass::Control => match lowest_free(view, pool, ordinary, capacity) {
            Some(slot) => Some(slot),
            None => lowest_free(view, pool, 0, ordinary),
        },
    };
    match found {
        Some(slot) => Ok(slot),
        None => Err(ObjectError::PoolExhausted),
    }
}

/// The copy of the item of `key` in the table of the view, as
/// `WriteSet::stage` copies it: the slot, none for a slot beyond its pool;
/// the counts of a pool; the record of the kernel domain; none for a key of
/// another component; the entry, none for an entry beyond the tables.
pub(super) fn item(view: TableView<'_>, key: WriteKey) -> WriteCopy {
    match key {
        WriteKey::Slot(pool, slot) => match slot_in(view, pool, slot) {
            Some(slot) => WriteCopy::Slot(slot),
            None => WriteCopy::None,
        },
        WriteKey::Counts(pool) => WriteCopy::Counts(view.counts[pool_index(pool)]),
        WriteKey::Kernel => WriteCopy::Record(view.kernel),
        WriteKey::Other(_) => WriteCopy::None,
        WriteKey::Entry(process, slot) => {
            if process < view.capacities.processes && slot < view.capacities.capability_slots {
                let index =
                    process as usize * view.capacities.capability_slots as usize + slot as usize;
                if index < view.capability_tables.len() {
                    WriteCopy::Entry(view.capability_tables[index])
                } else {
                    WriteCopy::None
                }
            } else {
                WriteCopy::None
            }
        }
    }
}

/// Slot `slot` of the pool in the table of the view, or none at or beyond
/// its capacity.
fn slot_in(view: TableView<'_>, pool: Pool, slot: u32) -> Option<Slot> {
    if slot >= capacity(&view.capacities, pool) {
        return None;
    }
    let index = slot as usize;
    match pool {
        Pool::Process => process_slot(view.processes, index),
        Pool::Thread => object_slot(view.threads, index),
        Pool::Endpoint => object_slot(view.endpoints, index),
        Pool::Notification => object_slot(view.notifications, index),
        Pool::DeviceDirectory => Some(object_copy(view.directory)),
        Pool::DeviceGrant => object_slot(view.device_grants, index),
    }
}

/// The body of `ObjectTable::occupant` on the view of the table.
fn occupant_in(view: TableView<'_>, pool: Pool, slot: u32) -> Option<Occupant> {
    let found = match slot_in(view, pool, slot) {
        Some(found) => found,
        None => return None,
    };
    let reference = ObjectRef {
        pool: view.first + pool_index(pool) as u64,
        slot,
        generation: found.generation,
    };
    match found.state {
        SlotState::Allocated(owner) => Some(Occupant { reference, owner }),
        _ => None,
    }
}

/// Entry `slot` of the capability table of process slot `process` in the
/// table of the view, or none beyond the tables.
fn entry_in(view: TableView<'_>, process: u32, slot: u32) -> Option<CapabilityEntry> {
    if process < view.capacities.processes && slot < view.capacities.capability_slots {
        let index = process as usize * view.capacities.capability_slots as usize + slot as usize;
        if index < view.capability_tables.len() {
            Some(view.capability_tables[index])
        } else {
            None
        }
    } else {
        None
    }
}

/// The count of capabilities of slot `slot` of the pool in the table of the
/// view, or none beyond the slots of the pool.
fn count_in(view: TableView<'_>, pool: Pool, slot: u32) -> Option<u64> {
    let index = slot as usize;
    match pool {
        Pool::Process => {
            if index < view.processes.len() {
                Some(view.processes[index].capabilities)
            } else {
                None
            }
        }
        Pool::Thread => object_count(view.threads, index),
        Pool::Endpoint => object_count(view.endpoints, index),
        Pool::Notification => object_count(view.notifications, index),
        Pool::DeviceDirectory => {
            if index == 0 {
                Some(view.directory.capabilities)
            } else {
                None
            }
        }
        Pool::DeviceGrant => object_count(view.device_grants, index),
    }
}

/// The lowest free slot from `lo` below `hi` of the pool in the table of
/// the view.
fn lowest_free(view: TableView<'_>, pool: Pool, lo: u32, hi: u32) -> Option<u32> {
    match pool {
        Pool::Process => lowest_free_process(view.processes, lo, hi),
        Pool::Thread => lowest_free_object(view.threads, lo, hi),
        Pool::Endpoint => lowest_free_object(view.endpoints, lo, hi),
        Pool::Notification => lowest_free_object(view.notifications, lo, hi),
        Pool::DeviceDirectory => {
            if lo == 0 && hi >= 1 && is_free(view.directory.state) {
                Some(0)
            } else {
                None
            }
        }
        Pool::DeviceGrant => lowest_free_object(view.device_grants, lo, hi),
    }
}

/// The body of `ObjectTable::occupy` on the capacities and the first pool
/// number of the table, which it copies, so that no shared reference to
/// the table reaches the joins of its checks.
fn occupy_copies(
    capacities: Capacities,
    first: u64,
    buffer: &mut WriteSet,
    pool: u64,
    slot: u32,
    owner: ObjectOwner,
) -> Result<ObjectRef, ObjectError> {
    let number = pool;
    let pool = match pool_of(first, number) {
        Some(which) => which,
        None => return Err(ObjectError::WrongPool),
    };
    let slot_at = match buffer.position(WriteKey::Slot(pool, slot)) {
        Some(at) => at,
        None => return Err(ObjectError::InvalidState),
    };
    let counts_at = match buffer.position(WriteKey::Counts(pool)) {
        Some(at) => at,
        None => return Err(ObjectError::InvalidState),
    };
    let copy = match slot_copy(buffer.copies[slot_at]) {
        Some(copy) => copy,
        None => return Err(ObjectError::InvalidState),
    };
    let counts = match counts_copy(buffer.copies[counts_at]) {
        Some(counts) => counts,
        None => return Err(ObjectError::InvalidState),
    };
    if slot >= capacity(&capacities, pool) {
        return Err(ObjectError::InvalidState);
    }
    if !is_free(copy.state) {
        return Err(ObjectError::InvalidState);
    }
    let record = if same_pool(pool, Pool::Process) {
        start(capacities.capability_slots as u64, capacities.table_pool)
    } else {
        copy.record
    };
    buffer.copies[slot_at] = WriteCopy::Slot(Slot {
        state: SlotState::Allocated(owner),
        generation: copy.generation,
        record,
    });
    buffer.copies[counts_at] = WriteCopy::Counts(Counts {
        free: less_one(counts.free),
        allocated: counts.allocated + 1,
        retired: counts.retired,
    });
    Ok(ObjectRef {
        pool: number,
        slot,
        generation: copy.generation,
    })
}

/// The body of `ObjectTable::release` on the capacities and the first pool
/// number of the table, which it copies, as for [`occupy_copies`].
fn release_copies(
    capacities: Capacities,
    first: u64,
    buffer: &mut WriteSet,
    reference: ObjectRef,
    kind: ObjectKind,
) -> Result<(), ObjectError> {
    let pool = match kind_pool(kind) {
        Some(pool) => pool,
        None => return Err(ObjectError::WrongPool),
    };
    if !numbers(first, pool, reference.pool) {
        return Err(ObjectError::WrongPool);
    }
    if reference.slot >= capacity(&capacities, pool) {
        return Err(ObjectError::StaleReference);
    }
    let slot_at = match buffer.position(WriteKey::Slot(pool, reference.slot)) {
        Some(at) => at,
        None => return Err(ObjectError::InvalidState),
    };
    let counts_at = match buffer.position(WriteKey::Counts(pool)) {
        Some(at) => at,
        None => return Err(ObjectError::InvalidState),
    };
    let copy = match slot_copy(buffer.copies[slot_at]) {
        Some(copy) => copy,
        None => return Err(ObjectError::InvalidState),
    };
    let counts = match counts_copy(buffer.copies[counts_at]) {
        Some(counts) => counts,
        None => return Err(ObjectError::InvalidState),
    };
    if !live_at(copy, reference.generation) {
        return Err(ObjectError::StaleReference);
    }
    if same_pool(pool, Pool::DeviceDirectory) {
        return Err(ObjectError::InvalidState);
    }
    if same_pool(pool, Pool::Process) && !only_tables(copy.record) {
        return Err(ObjectError::InvalidState);
    }
    let (slot, counts) = match copy.generation.checked_add(1) {
        Some(next) => (
            Slot {
                state: SlotState::Free,
                generation: next,
                record: NO_USAGE,
            },
            Counts {
                free: counts.free + 1,
                allocated: less_one(counts.allocated),
                retired: counts.retired,
            },
        ),
        None => (
            Slot {
                state: SlotState::Retired,
                generation: copy.generation,
                record: NO_USAGE,
            },
            Counts {
                free: counts.free,
                allocated: less_one(counts.allocated),
                retired: counts.retired + 1,
            },
        ),
    };
    buffer.copies[slot_at] = WriteCopy::Slot(slot);
    buffer.copies[counts_at] = WriteCopy::Counts(counts);
    Ok(())
}

/// Whether the lengths of the slices of the storage, in the order of the
/// carved pools, are exactly the capacities of their pools.
fn fits(capacities: &Capacities, lengths: [usize; 5]) -> bool {
    lengths[0] as u64 == capacities.processes as u64
        && lengths[1] as u64 == capacities.threads as u64
        && lengths[2] as u64 == capacities.endpoints as u64
        && lengths[3] as u64 == capacities.notifications as u64
        && lengths[4] as u64 == capacities.device_grants as u64
}

/// The counts of a carved pool of `capacity` free slots.
fn all_free(capacity: u32) -> Counts {
    Counts {
        free: capacity as u64,
        allocated: 0,
        retired: 0,
    }
}

/// Writes the fresh slot into every slot of the process pool.
fn fresh_processes(slots: &mut [ProcessSlot]) {
    let mut index = 0;
    while index < slots.len() {
        slots[index] = FRESH_PROCESS;
        index += 1;
    }
}

/// Writes the fresh slot into every slot of another carved pool.
fn fresh_objects(slots: &mut [ObjectSlot]) {
    let mut index = 0;
    while index < slots.len() {
        slots[index] = FRESH_OBJECT;
        index += 1;
    }
}

/// The capacity of a pool: the field of the record for a carved pool, and 1
/// for the device directory.
fn capacity(capacities: &Capacities, pool: Pool) -> u32 {
    match pool {
        Pool::Process => capacities.processes,
        Pool::Thread => capacities.threads,
        Pool::Endpoint => capacities.endpoints,
        Pool::Notification => capacities.notifications,
        Pool::DeviceDirectory => 1,
        Pool::DeviceGrant => capacities.device_grants,
    }
}

/// The control reserve of a pool: the field of the record for a carved pool,
/// and 0 for the device directory.
fn reserve(capacities: &Capacities, pool: Pool) -> u32 {
    match pool {
        Pool::Process => capacities.reserved_processes,
        Pool::Thread => capacities.reserved_threads,
        Pool::Endpoint => capacities.reserved_endpoints,
        Pool::Notification => capacities.reserved_notifications,
        Pool::DeviceDirectory => 0,
        Pool::DeviceGrant => capacities.reserved_device_grants,
    }
}

/// The end of the ordinary range of a pool of `capacity` slots with the
/// control reserve `reserve`, 0 when the reserve is larger.
fn ordinary_range(capacity: u32, reserve: u32) -> u32 {
    if reserve <= capacity {
        capacity - reserve
    } else {
        0
    }
}

/// The pool of the table whose number is `number`, for the first pool
/// number `first`, or none.
fn pool_of(first: u64, number: u64) -> Option<Pool> {
    if number < first {
        return None;
    }
    match number - first {
        0 => Some(Pool::Process),
        1 => Some(Pool::Thread),
        2 => Some(Pool::Endpoint),
        3 => Some(Pool::Notification),
        4 => Some(Pool::DeviceDirectory),
        5 => Some(Pool::DeviceGrant),
        _ => None,
    }
}

/// Whether `number` is the pool number of the pool, the first pool number
/// `first` plus its place, compared exactly.
fn numbers(first: u64, pool: Pool, number: u64) -> bool {
    match first.checked_add(pool_index(pool) as u64) {
        Some(own) => own == number,
        None => false,
    }
}

/// Whether the slot is allocated at the generation.
fn live_at(slot: Slot, generation: u64) -> bool {
    is_allocated(slot.state) && slot.generation == generation
}

/// Slot `index` of the process pool, or none beyond its slice.
fn process_slot(slots: &[ProcessSlot], index: usize) -> Option<Slot> {
    if index < slots.len() {
        Some(Slot {
            state: slots[index].state,
            generation: slots[index].generation,
            record: slots[index].record,
        })
    } else {
        None
    }
}

/// Slot `index` of another carved pool, or none beyond its slice.
fn object_slot(slots: &[ObjectSlot], index: usize) -> Option<Slot> {
    if index < slots.len() {
        Some(object_copy(slots[index]))
    } else {
        None
    }
}

/// A slot of a pool other than the process pool, with the record of 0.
fn object_copy(slot: ObjectSlot) -> Slot {
    Slot {
        state: slot.state,
        generation: slot.generation,
        record: NO_USAGE,
    }
}

/// Writes `new` into slot `index` of the process pool, and clears the count
/// of capabilities of the slot when `new` is not allocated, as a release
/// clears every field of the object; nothing beyond its slice.
fn set_process(slots: &mut [ProcessSlot], index: usize, new: Slot) {
    if index < slots.len() {
        slots[index].state = new.state;
        slots[index].generation = new.generation;
        slots[index].record = new.record;
        if !is_allocated(new.state) {
            slots[index].capabilities = 0;
        }
    }
}

/// Writes the state and the generation of `new` into slot `index` of
/// another carved pool, and clears the count of capabilities of the slot
/// when `new` is not allocated; nothing beyond its slice.
fn set_object(slots: &mut [ObjectSlot], index: usize, new: Slot) {
    if index < slots.len() {
        slots[index].state = new.state;
        slots[index].generation = new.generation;
        if !is_allocated(new.state) {
            slots[index].capabilities = 0;
        }
    }
}

/// The count of capabilities of slot `index` of a carved pool other than
/// the process pool, or none beyond its slice.
fn object_count(slots: &[ObjectSlot], index: usize) -> Option<u64> {
    if index < slots.len() {
        Some(slots[index].capabilities)
    } else {
        None
    }
}

/// Writes `count` as the count of capabilities of slot `index` of the
/// process pool; nothing beyond its slice.
fn set_process_count(slots: &mut [ProcessSlot], index: usize, count: u64) {
    if index < slots.len() {
        slots[index].capabilities = count;
    }
}

/// Writes `count` as the count of capabilities of slot `index` of another
/// carved pool; nothing beyond its slice.
fn set_object_count(slots: &mut [ObjectSlot], index: usize, count: u64) {
    if index < slots.len() {
        slots[index].capabilities = count;
    }
}

/// The lowest free slot from `lo` below `hi` of the process pool.
fn lowest_free_process(slots: &[ProcessSlot], lo: u32, hi: u32) -> Option<u32> {
    let mut index = lo as usize;
    while index < hi as usize && index < slots.len() {
        if is_free(slots[index].state) {
            return Some(index as u32);
        }
        index += 1;
    }
    None
}

/// The lowest free slot from `lo` below `hi` of another carved pool.
fn lowest_free_object(slots: &[ObjectSlot], lo: u32, hi: u32) -> Option<u32> {
    let mut index = lo as usize;
    while index < hi as usize && index < slots.len() {
        if is_free(slots[index].state) {
            return Some(index as u32);
        }
        index += 1;
    }
    None
}

/// The slot of a copy of a slot, or none for another copy.
pub(super) fn slot_copy(copy: WriteCopy) -> Option<Slot> {
    match copy {
        WriteCopy::Slot(slot) => Some(slot),
        _ => None,
    }
}

/// The counts of a copy of counts, or none for another copy.
fn counts_copy(copy: WriteCopy) -> Option<Counts> {
    match copy {
        WriteCopy::Counts(counts) => Some(counts),
        _ => None,
    }
}

/// `count` less one, or 0 at 0.
fn less_one(count: u64) -> u64 {
    if count == 0 { 0 } else { count - 1 }
}

/// Increases the counts of `audit` of the pool: one occupied slot for an
/// allocated copy of a free slot, one released slot for a free or retired
/// copy of an allocated one.
fn count(audit: &mut Audit, pool: Pool, old: SlotState, new: SlotState) {
    let index = pool_index(pool);
    if is_free(old) && is_allocated(new) {
        audit.pools[index].occupied = audit.pools[index].occupied.wrapping_add(1);
    } else if is_allocated(old) && !is_allocated(new) {
        audit.pools[index].released = audit.pools[index].released.wrapping_add(1);
    }
}

/// The starting state of the record of a process, which `occupy` of its
/// process slot writes: every limit and usage 0, except the capability
/// slots, whose limit is `capability_slots`, and the page-table pages, whose
/// limit and ordinary usage are the pages of one segment of the table pool.
/// The items are in the order of their indices.
fn start(capability_slots: u64, table_pool: u64) -> QuotaRecord {
    QuotaRecord {
        items: [
            NO_ITEM_USAGE,
            NO_ITEM_USAGE,
            NO_ITEM_USAGE,
            ItemQuota {
                limit: capability_slots,
                ordinary: 0,
                control: 0,
            },
            NO_ITEM_USAGE,
            NO_ITEM_USAGE,
            ItemQuota {
                limit: table_pool,
                ordinary: table_pool,
                control: 0,
            },
        ],
    }
}

/// Whether a record counts no usage, ordinary or control, of an item other
/// than the page-table pages: the condition of the release of a process
/// slot.
fn only_tables(record: QuotaRecord) -> bool {
    unused(record.items[ITEM_CHILD_PROCESSES])
        && unused(record.items[ITEM_ENDPOINTS])
        && unused(record.items[ITEM_NOTIFICATIONS])
        && unused(record.items[ITEM_CAPABILITY_SLOTS])
        && unused(record.items[ITEM_COMMITTED_PAGES])
        && unused(record.items[ITEM_LOADED_PAGES])
}

/// Whether an item counts no usage, ordinary or control.
fn unused(item: ItemQuota) -> bool {
    item.ordinary == 0 && item.control == 0
}
