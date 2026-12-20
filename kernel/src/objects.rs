//! The object table: the kinds of kernel objects with their pools, the
//! identities and generations of the slots of the pools, the object part of
//! the capacity record with its checks and the storage that the boot carves
//! for it, the root's starting limits, the metadata quota records of the
//! calling domains, and the write-set buffer through which the entries of
//! the core change the table, and the entries of the capability tables.
//!
//! Feature: krepi.kernel.object-table
//!
//! The rules are those of the component's contract,
//! `docs/domains/objects-capabilities/objects/contract.md`. Every entry makes
//! all its checks before its first write and returns one error of
//! [`ObjectError`], the first of its order, and nothing else; a failed entry
//! changes nothing, and no counter of failures exists. The write entries
//! change the copies in a write-set buffer, and only `WriteSet::commit`
//! writes the copies back into the table.
//!
//! The module follows the provable Rust subset
//! (`docs/conventions/provable-subset.md`) in the code shapes of the
//! component's proof path (`docs/domains/objects-capabilities/objects/proof.md`).
//! Every type and function that a root of its proof target names is defined
//! in this file or in an `impl` block of a submodule for a type of this
//! file, and the submodules hold the behaviour. The types whose values keep
//! an invariant have private fields, and the table and the buffer are
//! neither `Clone` nor `Copy`. The record is decoded with shifts and `|`, a
//! sum that may pass 64 bits is checked, a function holds at most one loop,
//! every loop walks the slots of one pool or the items of one buffer by
//! index, an enumeration field of an element is passed by value to the
//! function that matches on it, and keys and references are compared field
//! by field.
//!
//! The entries that take the table by `&` hold no branch themselves: the
//! pinned Aeneas rejects a branch in a function that holds a shared
//! reference to the table, which holds mutable slices.
//! `ObjectTable::resolve`, `ObjectTable::choose` and `WriteSet::stage` pass
//! a view of the table, its fields copied and its slices reborrowed shared,
//! and `ObjectTable::occupy` and `ObjectTable::release` copies of the fields
//! that they need, to a private function that holds their checks.

// The code shapes of the proof path write a `match` where Clippy suggests a
// combinator, the `?` of an `Option`, `unwrap_or`, `if let` or `matches!`,
// `%` where it suggests `is_multiple_of`, and a comparison where it suggests
// `saturating_sub`: each of those would reach a library function without a
// model or a shape that the pinned tools reject; and a nested `if` where it
// suggests a let chain. The copies of a capability entry and of a slot in the
// buffer are larger than the other copies, by design.
#![allow(
    clippy::collapsible_if,
    clippy::implicit_saturating_sub,
    clippy::large_enum_variant,
    clippy::manual_is_multiple_of,
    clippy::manual_map,
    clippy::manual_unwrap_or,
    clippy::match_like_matches_macro,
    clippy::question_mark,
    clippy::single_match
)]

mod capacities;
mod quota;
mod table;
mod write_set;

#[cfg(test)]
mod tests;

/// The owner identity of the allocation of the process pool in the page
/// ownership table. The eight owner identities of the module hold the ASCII
/// bytes of `OBJECT` above the number of their allocation, so they are
/// nonzero and distinct.
pub const OWNER_PROCESSES: u64 = 0x4f42_4a45_4354_0001;

/// The owner identity of the allocation of the thread pool.
pub const OWNER_THREADS: u64 = 0x4f42_4a45_4354_0002;

/// The owner identity of the allocation of the endpoint pool.
pub const OWNER_ENDPOINTS: u64 = 0x4f42_4a45_4354_0003;

/// The owner identity of the allocation of the notification pool.
pub const OWNER_NOTIFICATIONS: u64 = 0x4f42_4a45_4354_0004;

/// The owner identity of the allocation of the device-grant pool.
pub const OWNER_DEVICE_GRANTS: u64 = 0x4f42_4a45_4354_0005;

/// The owner identity of the allocation of the capability tables.
pub const OWNER_CAPABILITY_TABLES: u64 = 0x4f42_4a45_4354_0006;

/// The owner identity of the allocation of the VM region tables.
pub const OWNER_REGION_TABLES: u64 = 0x4f42_4a45_4354_0007;

/// The owner identity of the allocation of the write-set buffers.
pub const OWNER_WRITE_SETS: u64 = 0x4f42_4a45_4354_0008;

/// $W$, the items that a write-set buffer holds: the largest write set of an
/// entry of the core.
pub(crate) const WRITE_SET_CAPACITY: usize = 64;

/// The bytes of the object part of a capacity record.
const RECORD_BYTES: usize = 48;

/// The largest `capability_slots` of check 2: the slots that the 16-bit slot
/// number of a handle names.
const MAX_CAPABILITY_SLOTS: u32 = 65_536;

/// The largest `vm_regions` of check 2: the rows that a region number of the
/// VM component names, the value of that component's `MAX_REGIONS`, which
/// this module does not import.
const MAX_REGIONS: u32 = 256;

/// A page of the page ownership table, 4 KiB.
const PAGE_SIZE: u64 = 0x1000;

/// The bytes of a slot of the process pool, [`ProcessSlot`].
const PROCESS_SLOT_BYTES: u64 = 224;

/// The bytes of a slot of the thread pool, [`ObjectSlot`].
const THREAD_SLOT_BYTES: u64 = 56;

/// The bytes of a slot of the endpoint pool, [`ObjectSlot`].
const ENDPOINT_SLOT_BYTES: u64 = 56;

/// The bytes of a slot of the notification pool, [`ObjectSlot`].
const NOTIFICATION_SLOT_BYTES: u64 = 56;

/// The bytes of a slot of the device-grant pool, [`ObjectSlot`].
const DEVICE_GRANT_SLOT_BYTES: u64 = 56;

/// The bytes of an entry of a capability table, [`CapabilityEntry`]: the
/// fields of an entry of the capabilities contract in their order and in the
/// layout of C, each the smallest unsigned integer of its width.
const CAPABILITY_ENTRY_BYTES: u64 = 736;

/// The 64-bit words of a [`CapabilityEntry`].
const ENTRY_WORDS: usize = 92;

/// The bytes of a row of a VM region table. The rows are the VM
/// component's, which gives their type with its code; until then the size
/// is that of the specification's tests.
const REGION_ROW_BYTES: u64 = 64;

/// The bytes of the write-set buffer of one CPU, [`WriteSet`]: $W$ keys of
/// 16 bytes, $W$ copies of 744 bytes, the size of the copy of a capability
/// entry, and the number of items.
const WRITE_SET_BYTES: u64 = 48_648;

/// The six pools of the table.
const POOLS: usize = 6;

/// The seven quota items of a record.
const ITEMS: usize = 7;

/// The index of the item of child processes in a record.
const ITEM_CHILD_PROCESSES: usize = 0;

/// The index of the item of endpoints.
const ITEM_ENDPOINTS: usize = 1;

/// The index of the item of notifications.
const ITEM_NOTIFICATIONS: usize = 2;

/// The index of the item of capability slots.
const ITEM_CAPABILITY_SLOTS: usize = 3;

/// The index of the item of committed VM pages.
const ITEM_COMMITTED_PAGES: usize = 4;

/// The index of the item of private pages of loaded images.
const ITEM_LOADED_PAGES: usize = 5;

/// The index of the item of page-table pages.
const ITEM_PAGE_TABLES: usize = 6;

/// An error of the object table: the rule that the input breaks, as the
/// error table of the contract names it, in the order of that table.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ObjectError {
    /// A capacity record shorter than its object part, a capacity, a
    /// capability-slot count or a VM region count of 0 or beyond its width,
    /// fewer threads than processes, or a control reserve larger than its
    /// pool; for `ObjectTable::new`, storage of another size than the
    /// capacities give, or a first pool number of 0 or whose five successors
    /// do not fit 64 bits.
    InvalidConfiguration,
    /// The pages of the eight allocations, of the table pools and for other
    /// holders do not fit the free pages.
    InsufficientMemory,
    /// A reference or a pool number that is not that of the pool of the kind
    /// that the entry needs.
    WrongPool,
    /// A reference whose slot number is not below the capacity of its pool,
    /// or whose slot is free, retired or of another generation.
    StaleReference,
    /// An ordinary charge or check beyond the limit, a share beyond the limit
    /// less the ordinary usage, or a control usage or a child's limit that
    /// would not fit 64 bits.
    QuotaExceeded,
    /// No free slot in the range of the allocation class.
    PoolExhausted,
    /// The state of an item that a write entry needs: a slot that is not
    /// free or beyond the capacity, a copy that the buffer does not hold, the
    /// slot of the device directory, a process slot whose record counts a
    /// usage, a credit beyond the usage, a merge or a `start_root` on a
    /// record that the rule refuses.
    InvalidState,
    /// A new key staged into a full buffer.
    WriteSetFull,
    /// A fault-injection point of a test build.
    InjectedFault,
}

/// The eight kinds of object.
// The variants are given by the modules of the core that follow a reference,
// which are planned.
#[allow(dead_code)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ObjectKind {
    /// A process.
    Process,
    /// A thread.
    Thread,
    /// An endpoint.
    Endpoint,
    /// A reply, embedded in the slot of the calling thread; it has no pool.
    Reply,
    /// A notification.
    Notification,
    /// A VM region, a row of the VM region table of its process; it has no
    /// pool.
    VmRegion,
    /// The device directory.
    DeviceDirectory,
    /// A device grant.
    DeviceGrant,
}

/// The six pools of the table, in the order of their pool numbers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub(crate) enum Pool {
    /// The process pool.
    Process,
    /// The thread pool.
    Thread,
    /// The endpoint pool.
    Endpoint,
    /// The notification pool.
    Notification,
    /// The device directory, a pool of one slot held in the table.
    DeviceDirectory,
    /// The device-grant pool.
    DeviceGrant,
}

/// The allocation class of an occupation.
// The variants are given by the module creation and the boot of the root, which
// are planned.
#[allow(dead_code)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum AllocClass {
    /// An allocation of the ordinary range, which the limits bound.
    Ordinary,
    /// An allocation of the kernel's own entries, which takes the reserved
    /// tail of its pool first and which no limit bounds.
    Control,
}

/// The seven quota items of a record.
// The variants are given by the modules that charge and credit the records,
// which are planned.
#[allow(dead_code)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum QuotaItem {
    /// The allocated process slots, each with the thread slot of its thread.
    ChildProcesses,
    /// The allocated endpoint slots.
    Endpoints,
    /// The allocated notification slots.
    Notifications,
    /// The filled entries of the capability table of a process.
    CapabilitySlots,
    /// The pages committed in the VM regions of a process.
    CommittedPages,
    /// The private pages of the images loaded into a process.
    LoadedPages,
    /// The tables of the table pool of the address space of a process.
    PageTables,
}

/// The five quota items whose limits a creator splits to its child.
// The variants are given by the modules creation and lifecycle, which are
// planned.
#[allow(dead_code)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum SplitItem {
    /// Child processes.
    ChildProcesses,
    /// Endpoints.
    Endpoints,
    /// Notifications.
    Notifications,
    /// Committed VM pages.
    CommittedPages,
    /// Private pages of loaded images.
    LoadedPages,
}

/// A reference: a pool number, a slot number and a generation. Any three
/// values form one; the entries check every reference.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub(crate) struct ObjectRef {
    /// The number of the pool.
    pub(crate) pool: u64,
    /// The number of the slot in the pool.
    pub(crate) slot: u32,
    /// The generation of the object.
    pub(crate) generation: u64,
}

/// The owner of an allocated slot: the kernel domain, or the reference of a
/// process.
// The variants are given by the module creation, which is planned.
#[allow(dead_code)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub(crate) enum ObjectOwner {
    /// The kernel domain.
    Kernel,
    /// The process of the reference.
    Process(ObjectRef),
}

/// The state of a slot: free, allocated with its owner, or retired, which
/// it stays until the next boot.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub(crate) enum SlotState {
    /// No object holds the slot.
    Free,
    /// The object of the owner holds the slot.
    Allocated(ObjectOwner),
    /// The slot was released at the largest generation.
    Retired,
}

/// The limit, the ordinary usage and the control usage of one quota item.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub(crate) struct ItemQuota {
    /// The limit of the ordinary usage.
    pub(crate) limit: u64,
    /// The usage of the ordinary allocations.
    pub(crate) ordinary: u64,
    /// The usage of the control allocations.
    pub(crate) control: u64,
}

/// The quota record of a calling domain: the limit and the two usages of
/// each of the seven items, in the order of [`QuotaItem`]. Its fields are
/// private, so only the table and `ObjectTable::occupy` build one, and only
/// the quota entries change one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub(crate) struct QuotaRecord {
    /// The items.
    items: [ItemQuota; ITEMS],
}

/// A limit for each of the five split items: the root's starting limits
/// and the shares of a creation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Limits {
    /// Child processes.
    pub(crate) child_processes: u64,
    /// Endpoints.
    pub(crate) endpoints: u64,
    /// Notifications.
    pub(crate) notifications: u64,
    /// Committed VM pages.
    pub(crate) committed_pages: u64,
    /// Private pages of loaded images.
    pub(crate) loaded_pages: u64,
}

/// A slot of the process pool: its state, its generation, the quota record
/// of its process, and the count of capabilities of its object. The fields
/// are private, so only the entries of the table change them. The layout is
/// that of C, so zeroed storage holds a free slot of generation 0, which
/// `ObjectTable::new` then writes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct ProcessSlot {
    /// The state.
    state: SlotState,
    /// The generation.
    generation: u64,
    /// The quota record of the process; every limit and usage is 0 while
    /// the slot holds no process.
    record: QuotaRecord,
    /// The count of capabilities of the object, a field of the capabilities
    /// component, which `ObjectTable::new` and the write-back of a release
    /// clear.
    capabilities: u64,
}

/// A slot of the thread, endpoint, notification or device-grant pool, and
/// the slot of the device directory: its state, its generation and the count
/// of capabilities of its object. The fields are private, and the layout is
/// that of C, as for [`ProcessSlot`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct ObjectSlot {
    /// The state.
    state: SlotState,
    /// The generation.
    generation: u64,
    /// The count of capabilities of the object, a field of the capabilities
    /// component, which `ObjectTable::new` and the write-back of a release
    /// clear.
    capabilities: u64,
}

/// A slot as the entries give it and as the buffer copies it: its state, its
/// generation and the quota record of its process, which is the record of 0
/// in a slot of another pool.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub(crate) struct Slot {
    /// The state.
    pub(crate) state: SlotState,
    /// The generation.
    pub(crate) generation: u64,
    /// The quota record of the process.
    pub(crate) record: QuotaRecord,
}

/// The counts of a pool: its free, allocated and retired slots.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub(crate) struct Counts {
    /// The free slots.
    pub(crate) free: u64,
    /// The allocated slots.
    pub(crate) allocated: u64,
    /// The retired slots.
    pub(crate) retired: u64,
}

/// The object part of a capacity record once it has passed checks 2 to 4,
/// with the pages of the table pool of one address space and the number of
/// CPUs, which the boot wiring passes. Its fields are private, so only
/// [`validate_capacities`] builds one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Capacities {
    /// The capacity of the process pool.
    processes: u32,
    /// The capacity of the thread pool.
    threads: u32,
    /// The capacity of the endpoint pool.
    endpoints: u32,
    /// The capacity of the notification pool.
    notifications: u32,
    /// The capacity of the device-grant pool.
    device_grants: u32,
    /// The slots of the capability table of each process.
    capability_slots: u32,
    /// The rows of the VM region table of each process.
    vm_regions: u32,
    /// The control reserve of the process pool.
    reserved_processes: u32,
    /// The control reserve of the thread pool.
    reserved_threads: u32,
    /// The control reserve of the endpoint pool.
    reserved_endpoints: u32,
    /// The control reserve of the notification pool.
    reserved_notifications: u32,
    /// The control reserve of the device-grant pool.
    reserved_device_grants: u32,
    /// The pages of the table pool of one address space.
    table_pool: u64,
    /// The number of CPUs.
    cpus: u64,
}

/// An allocation of the storage carved at boot: its pages and the owner
/// identity under which the page ownership table holds them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Allocation {
    /// The pages.
    pub pages: u64,
    /// The owner identity.
    pub owner: u64,
}

/// An entry of a capability table as the tables and the copies of a write
/// set hold it, whose fields the capabilities component gives; this module
/// reads none of its words. Any words form an entry, zero words included.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct CapabilityEntry {
    /// The words of the entry.
    // Read and written by the capabilities component, which is planned.
    #[allow(dead_code)]
    pub(crate) words: [u64; ENTRY_WORDS],
}

/// The storage of the five carved pools and of the capability tables that
/// the boot wiring hands to `ObjectTable::new`: the slices that it forms on
/// the zeroed pages of their allocations, each pool of its capacity.
pub struct Storage<'a> {
    /// The slots of the process pool.
    pub processes: &'a mut [ProcessSlot],
    /// The slots of the thread pool.
    pub threads: &'a mut [ObjectSlot],
    /// The slots of the endpoint pool.
    pub endpoints: &'a mut [ObjectSlot],
    /// The slots of the notification pool.
    pub notifications: &'a mut [ObjectSlot],
    /// The slots of the device-grant pool.
    pub device_grants: &'a mut [ObjectSlot],
    /// The entries of the capability tables, `capability_slots` for each
    /// process slot in their order, which `ObjectTable::new` takes as they
    /// are.
    pub capability_tables: &'a mut [CapabilityEntry],
}

/// The object table: its capacities, the number of its first pool, the five
/// carved pools and the capability tables on the storage that the boot
/// carves, the slot of the device directory, the counts of the six pools and
/// the quota record of the kernel domain. Its fields are private, so only
/// `ObjectTable::new` builds one and only `WriteSet::commit` changes one,
/// but for the counts of capabilities, which
/// `ObjectTable::set_capability_count` writes in place; it is neither `Clone`
/// nor `Copy`.
pub struct ObjectTable<'a> {
    /// The capacities.
    capacities: Capacities,
    /// The number of the process pool; the other pools take the five numbers
    /// after it, in the order of [`Pool`].
    first: u64,
    /// The process pool.
    processes: &'a mut [ProcessSlot],
    /// The thread pool.
    threads: &'a mut [ObjectSlot],
    /// The endpoint pool.
    endpoints: &'a mut [ObjectSlot],
    /// The notification pool.
    notifications: &'a mut [ObjectSlot],
    /// The device-grant pool.
    device_grants: &'a mut [ObjectSlot],
    /// The entries of the capability tables, as [`Storage`] gives them.
    capability_tables: &'a mut [CapabilityEntry],
    /// The slot of the device directory.
    directory: ObjectSlot,
    /// The counts of the six pools, in the order of [`Pool`].
    counts: [Counts; POOLS],
    /// The quota record of the kernel domain.
    kernel: QuotaRecord,
}

/// The key of an item of a write set: a slot by its pool and slot number,
/// the counts of a pool, the record of the kernel domain, a capability entry
/// by the process slot of its table and its slot in that table, or an item
/// of another component by a number that that component gives.
// The variants are given by the entries of the core that change more than one
// item, which are planned.
#[allow(dead_code)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub(crate) enum WriteKey {
    /// A slot of a pool; for a process slot, also the record that it holds.
    Slot(Pool, u32),
    /// The counts of a pool.
    Counts(Pool),
    /// The record of the kernel domain.
    Kernel,
    /// An item of another component, which takes room in the buffer and
    /// holds no copy here.
    Other(u64),
    /// An entry of a capability table: the process slot of the table and the
    /// slot of the entry in it.
    Entry(u32, u32),
}

/// The copy of an item of a write set: a slot, the counts of a pool, the
/// record of the kernel domain, a capability entry, or none, for a key of
/// another component, a slot beyond its pool or an entry beyond the tables.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub(crate) enum WriteCopy {
    /// The copy of a slot.
    Slot(Slot),
    /// The copy of the counts of a pool.
    Counts(Counts),
    /// The copy of the record of the kernel domain.
    Record(QuotaRecord),
    /// No copy.
    None,
    /// The copy of a capability entry.
    Entry(CapabilityEntry),
}

/// The write-set buffer of one CPU: the first `len` keys with their copies,
/// in the order in which they were staged, each key once. Its fields are
/// private, so another module changes it only through its entries; it is
/// neither `Clone` nor `Copy`, and its layout is that of C, so zeroed
/// storage holds an empty buffer.
#[repr(C)]
pub(crate) struct WriteSet {
    /// The keys.
    keys: [WriteKey; WRITE_SET_CAPACITY],
    /// The copies, of the keys of the same index.
    copies: [WriteCopy; WRITE_SET_CAPACITY],
    /// The number of items.
    len: usize,
}

/// The audit counts of one pool: the slots occupied and the slots released
/// by committed write sets.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct AuditCounts {
    /// The slots occupied.
    pub(crate) occupied: u64,
    /// The slots released, a release that retires a slot included.
    pub(crate) released: u64,
}

/// The audit counters of one CPU, a set for each pool in the order of
/// [`Pool`], which `WriteSet::commit` increases on the CPU that commits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Audit {
    /// The counts of the six pools.
    pub(crate) pools: [AuditCounts; POOLS],
}

/// The fault-injection point that `WriteSet::commit` takes. Its field is
/// private and [`FaultPoint::NONE`] is the only point that code outside the
/// test module of this module can name, so a production build has no
/// injection point.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct FaultPoint {
    /// Whether the point is armed.
    armed: bool,
}

impl FaultPoint {
    /// No fault-injection point.
    // Passed by the entries of the core that commit, which are planned.
    #[allow(dead_code)]
    pub(crate) const NONE: FaultPoint = FaultPoint { armed: false };
}

/// `validate_capacities(bytes, free, table_pool, cpus, others)`: checks 2 to
/// 5 of the capacity record, in this order, on its bytes, with the free pages
/// of the page ownership table, the pages of the table pool of one address
/// space, the number of CPUs and the pages that the boot wiring carves for
/// other holders before the root. It gives the capacities or the error of the
/// first check that fails: `InvalidConfiguration` for a record shorter than
/// 48 bytes and for checks 2 to 4, `InsufficientMemory` for check 5. It
/// writes nothing. The boot wiring calls it once, before it carves the
/// storage.
pub fn validate_capacities(
    bytes: &[u8],
    free: u64,
    table_pool: u64,
    cpus: u64,
    others: u64,
) -> Result<Capacities, ObjectError> {
    if bytes.len() < RECORD_BYTES {
        return Err(ObjectError::InvalidConfiguration);
    }
    let capacities = capacities::decode(bytes, table_pool, cpus);
    if !capacities.valid() {
        return Err(ObjectError::InvalidConfiguration);
    }
    match capacities.required_pages(others) {
        Some(pages) => {
            if pages <= free {
                Ok(capacities)
            } else {
                Err(ObjectError::InsufficientMemory)
            }
        }
        None => Err(ObjectError::InsufficientMemory),
    }
}

/// The trait of the assertions of rule 6: `CHECK` is ambiguous for a type
/// that implements `Clone`, so such an assertion does not compile.
trait AmbiguousIfClone<A> {
    const CHECK: () = ();
}

impl<T: ?Sized> AmbiguousIfClone<()> for T {}

impl<T: Clone> AmbiguousIfClone<u8> for T {}

// The table is neither `Clone` nor `Copy`: no operation copies the whole
// kernel state, and a copy would let two write-backs diverge.
const _: () = <ObjectTable<'static> as AmbiguousIfClone<_>>::CHECK;

// A buffer is neither `Clone` nor `Copy`: the buffer of a CPU has a single
// owner, which lends it by `&mut`.
const _: () = <WriteSet as AmbiguousIfClone<_>>::CHECK;

/// The slot as `ObjectTable::new` writes it in the process pool: free at
/// generation 1, with the record of 0.
const FRESH_PROCESS: ProcessSlot = ProcessSlot {
    state: SlotState::Free,
    generation: 1,
    record: NO_USAGE,
    capabilities: 0,
};

/// The slot as `ObjectTable::new` writes it in another carved pool: free at
/// generation 1.
const FRESH_OBJECT: ObjectSlot = ObjectSlot {
    state: SlotState::Free,
    generation: 1,
    capabilities: 0,
};

/// An item with every limit and usage 0.
const NO_ITEM_USAGE: ItemQuota = ItemQuota {
    limit: 0,
    ordinary: 0,
    control: 0,
};

/// The record with every limit and usage 0: the record of the kernel domain
/// that `ObjectTable::new` writes, and the record of a slot that holds no
/// process.
const NO_USAGE: QuotaRecord = QuotaRecord {
    items: [NO_ITEM_USAGE; ITEMS],
};

/// The index of a pool in the order of [`Pool`], which is also the offset of
/// its pool number from the first pool number.
fn pool_index(pool: Pool) -> usize {
    match pool {
        Pool::Process => 0,
        Pool::Thread => 1,
        Pool::Endpoint => 2,
        Pool::Notification => 3,
        Pool::DeviceDirectory => 4,
        Pool::DeviceGrant => 5,
    }
}

/// The pool of the objects of a kind; a reply and a VM region have none.
fn kind_pool(kind: ObjectKind) -> Option<Pool> {
    match kind {
        ObjectKind::Process => Some(Pool::Process),
        ObjectKind::Thread => Some(Pool::Thread),
        ObjectKind::Endpoint => Some(Pool::Endpoint),
        ObjectKind::Reply => None,
        ObjectKind::Notification => Some(Pool::Notification),
        ObjectKind::VmRegion => None,
        ObjectKind::DeviceDirectory => Some(Pool::DeviceDirectory),
        ObjectKind::DeviceGrant => Some(Pool::DeviceGrant),
    }
}

/// The index of an item in a record.
fn item_index(item: QuotaItem) -> usize {
    match item {
        QuotaItem::ChildProcesses => ITEM_CHILD_PROCESSES,
        QuotaItem::Endpoints => ITEM_ENDPOINTS,
        QuotaItem::Notifications => ITEM_NOTIFICATIONS,
        QuotaItem::CapabilitySlots => ITEM_CAPABILITY_SLOTS,
        QuotaItem::CommittedPages => ITEM_COMMITTED_PAGES,
        QuotaItem::LoadedPages => ITEM_LOADED_PAGES,
        QuotaItem::PageTables => ITEM_PAGE_TABLES,
    }
}

/// The index of a split item in a record.
fn split_index(item: SplitItem) -> usize {
    match item {
        SplitItem::ChildProcesses => ITEM_CHILD_PROCESSES,
        SplitItem::Endpoints => ITEM_ENDPOINTS,
        SplitItem::Notifications => ITEM_NOTIFICATIONS,
        SplitItem::CommittedPages => ITEM_COMMITTED_PAGES,
        SplitItem::LoadedPages => ITEM_LOADED_PAGES,
    }
}

/// Whether a slot of the state is free; a retired slot is not.
fn is_free(state: SlotState) -> bool {
    match state {
        SlotState::Free => true,
        _ => false,
    }
}

/// Whether a slot of the state is allocated.
fn is_allocated(state: SlotState) -> bool {
    match state {
        SlotState::Allocated(_) => true,
        _ => false,
    }
}

/// Whether the two pools are the same, compared by their index.
fn same_pool(a: Pool, b: Pool) -> bool {
    pool_index(a) == pool_index(b)
}
