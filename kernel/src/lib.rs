//! The provable core of the krepi kernel.
//!
//! The core holds the logic of the kernel components that the proofs cover,
//! one module per component, in the provable Rust subset. The architecture
//! crate and the board crates call its `pub` entries, the rows of the entry
//! tables of the component contracts, and build the kernel root; everything
//! else is `pub(crate)`. The core defines no callback for a hardware action:
//! an entry that changes hardware state returns a plan, which the architecture
//! crate carries out.
//!
//! Feature: krepi.kernel.root
//!
//! This file holds the kernel root, [`KernelRoot`]: the state that the
//! entries of the core share, with the rows of the VM region tables and the two
//! groups of tables that it borrows, [`SlotTables`] and [`CallTables`]. An entry
//! that composes the entries of several components receives the root by `&mut`;
//! every other entry takes parts of it by reference. Its fields are `pub(crate)`:
//! a board crate builds the root and passes it on, and of its parts gets only
//! what [`KernelRoot::first_return`] gives for the first return of the root to
//! EL0, the saved context of a thread and a value of `TTBR0_EL1`, and what
//! [`dispatch::running`] and [`dispatch::counts`] give a test image.
//!
//! Beside the root it holds what an entry takes that is no part of the root and that
//! several components use: the [`Buffers`] of a CPU, and the [`Segments`], the storage
//! of the lower tables that a caller lends for one call; and what one process has of
//! the root and of that storage for the module `vm`.
//!
//! The core depends on no crate, forbids `unsafe` code and is `no_std`
//! without a condition, so the same code builds for the host, where its
//! tests run, and for the bare-metal target of the images.

#![no_std]

pub mod address_space;
pub mod capabilities;
pub mod context;
pub mod creation;
pub mod dispatch;
pub mod fdt;
pub mod ipc;
pub mod ledger;
pub mod lifecycle;
pub mod loader;
pub mod objects;
pub mod page_tables;
pub mod scheduler;
pub mod vm;
pub mod waits;

#[cfg(test)]
mod tests;

use address_space::{Asids, MAX_ASIDS, SEGMENT_PAGES, Space, TABLES_PER_SPACE, TablePool};
use context::Context;
use creation::{Process, Staging};
use ipc::Ipc;
use ledger::MAX_THREADS;
use objects::{
    Audit, Capacities, Counts, ObjectError, ObjectKind, ObjectRef, ObjectTable, Pool, WriteSet,
};
use page_tables::KERNEL_TABLES;
use waits::Waits;

/// The thread slots for which the tables of the root have a row.
pub(crate) const THREADS: usize = MAX_THREADS;

/// The process slots for which the tables of the root have a row: a process
/// has an ASID, and there are no more of them.
pub(crate) const PROCESSES: usize = MAX_ASIDS;

/// A page, 4 KiB.
const PAGE_SIZE: u64 = 0x1000;

/// The endpoint slots for which the tables of `ipc` have a record.
const ENDPOINTS: usize = ipc::RECORDS;

/// The notification slots for which the tables of `waits` have a record.
const NOTIFICATIONS: usize = waits::NOTIFICATIONS;

/// The kernel root: the state that the entries of the core share, without that
/// of one CPU, such as its ledger. It is neither `Clone` nor `Copy`.
pub struct KernelRoot<'a> {
    /// The capacities of the object table.
    // Before `objects`: in the extracted structure the name of a field hides
    // the module of that name from the types of the fields after it.
    pub(crate) capacities: Capacities,
    /// The object table.
    pub(crate) objects: ObjectTable<'a>,
    /// The number of the first pool of the object table, the process pool.
    pub(crate) first_pool: u64,
    /// The capability tables.
    pub(crate) capabilities: capabilities::Tables,
    /// The ASIDs.
    pub(crate) asids: Asids,
    /// The table pool, which gives the base of the segment of each process.
    pub(crate) tables: TablePool,
    /// The limits of loading that the boot accepted.
    pub(crate) limits: loader::Limits,
    /// The page pool, whose frames the boot carves.
    pub(crate) pool: vm::Pool<'a>,
    /// The rows of the region tables of all processes, `vm_regions` for each
    /// process slot, in the order of the slots.
    pub(crate) rows: &'a mut [vm::Row],
    /// The rows of the region table of one process.
    pub(crate) vm_regions: u32,
    /// The most committed pages of one process.
    pub(crate) vm_page_cap: u32,
    /// The records of the slots that no component keeps itself.
    pub(crate) slots: &'a mut SlotTables,
    /// The records of the waits and of the calls.
    pub(crate) calls: &'a mut CallTables,
}

/// The records of the process slots and of the thread slots that no component
/// keeps itself, each table by slot number. It is neither `Clone` nor `Copy`.
pub struct SlotTables {
    /// The saved context of each thread.
    pub(crate) contexts: [Context; THREADS],
    /// The address space of each process, or none.
    pub(crate) spaces: [Option<Space>; PROCESSES],
    /// The process of each thread, or none.
    pub(crate) processes: [Option<ObjectRef>; THREADS],
    /// The staging record of each process.
    pub(crate) staging: [Staging; PROCESSES],
    /// The VM head of each process: which of its region rows are in use, and the
    /// cursor of its operation.
    pub(crate) regions: [vm::Regions; PROCESSES],
    /// The lifecycle record of each process: its state, what has ended it and its
    /// links in the chains of children.
    pub(crate) records: [lifecycle::Record; PROCESSES],
}

// The bytes that the tables take in the zeroed storage of an image.
const _: () = assert!(size_of::<SlotTables>() == 596_528);

/// The records of `ipc` and of `waits`. It is neither `Clone` nor `Copy`.
pub struct CallTables {
    /// The endpoint records and the reply records.
    pub(crate) ipc: Ipc,
    /// The wait records, the wait sets, the notifications and the deadlines.
    pub(crate) waits: Waits,
}

/// The write-set buffer and the audit counters of one CPU, which the entries of
/// the modules `creation` and `lifecycle` and the compositions of the module
/// `dispatch` write. The layout is that of C, so zeroed storage holds an empty
/// buffer and counters of 0.
#[repr(C)]
pub struct Buffers {
    /// The write-set buffer.
    pub(crate) buffer: WriteSet,
    /// The audit counters.
    pub(crate) audit: Audit,
}

/// The segment of one process slot in the table pool: a set of lower tables
/// at the alignment of a page, which fills its [`SEGMENT_PAGES`] pages.
/// Zeroed storage holds a set without a table in use, which only the copy of
/// the lower kernel set fills.
#[repr(C, align(4096))]
pub struct Segment {
    /// The lower tables.
    tables: page_tables::Tables<KERNEL_TABLES, false>,
}

const _: () = assert!(KERNEL_TABLES as u64 == TABLES_PER_SPACE);
const _: () = assert!(size_of::<page_tables::Tables<KERNEL_TABLES, false>>() == 131_080);
const _: () = assert!(size_of::<Segment>() as u64 == SEGMENT_PAGES * PAGE_SIZE);
const _: () = assert!(align_of::<Segment>() as u64 == PAGE_SIZE);

/// The storage of the lower tables that a caller lends for one call: the
/// segments of the table pool by process slot, and the lower kernel set with
/// the physical base of its pool and the physical width of both.
pub struct Segments<'s> {
    /// The segments, that of process slot `i` at `i`.
    segments: &'s mut [Segment],
    /// The lower kernel set.
    kernel: &'s page_tables::Tables<KERNEL_TABLES, false>,
    /// The physical base of the pool of the lower kernel set.
    kernel_base: u64,
    /// The physical width.
    bits: u8,
}

impl<'s> Segments<'s> {
    /// `Segments::new(segments, kernel, kernel_base, bits)`: the storage for
    /// one call. It checks nothing: the entry checks that the slice holds the
    /// segment that it needs, and the page tables check the base and the
    /// width.
    pub fn new(
        segments: &'s mut [Segment],
        kernel: &'s page_tables::Tables<KERNEL_TABLES, false>,
        kernel_base: u64,
        bits: u8,
    ) -> Segments<'s> {
        Segments {
            segments,
            kernel,
            kernel_base,
            bits,
        }
    }

    /// `into_tables(slot)`: the lower tables of the process slot, or none for a slot beyond
    /// the segments, for as long as the storage was lent. The caller gives the storage up.
    pub(crate) fn into_tables(
        self,
        slot: u32,
    ) -> Option<&'s mut page_tables::Tables<KERNEL_TABLES, false>> {
        let index = slot as usize;
        if index >= self.segments.len() {
            return None;
        }
        Some(&mut self.segments[index].tables)
    }

    /// `bits()`: the physical width. It writes nothing.
    pub(crate) fn bits(&self) -> u8 {
        self.bits
    }

    /// `len()`: the number of the segments. It writes nothing.
    pub(crate) fn len(&self) -> usize {
        self.segments.len()
    }

    /// `kernel()`: the lower kernel set with the physical base of its pool. It
    /// writes nothing.
    pub(crate) fn kernel(&self) -> (&'s page_tables::Tables<KERNEL_TABLES, false>, u64) {
        (self.kernel, self.kernel_base)
    }
}

/// The parts of one process that the module `vm` takes.
pub(crate) struct Memory<'m> {
    /// Its VM head.
    pub(crate) regions: &'m mut vm::Regions,
    /// Its region rows alone.
    pub(crate) rows: &'m mut [vm::Row],
    /// Its lower tables.
    pub(crate) tables: &'m mut page_tables::Tables<KERNEL_TABLES, false>,
    /// The physical base of the pool of these tables.
    pub(crate) base: u64,
    /// The physical width.
    pub(crate) bits: u8,
}

/// What [`KernelRoot::first_return`] gives for the first return of a process.
pub struct FirstReturn<'r> {
    /// The value of `TTBR0_EL1` for the address space of the process.
    pub ttbr0: u64,
    /// The saved context of the thread of the process.
    pub context: &'r mut Context,
}

/// The trait of the assertions of rule 6: `CHECK` is ambiguous for a type
/// that implements `Clone`, so such an assertion does not compile.
trait AmbiguousIfClone<A> {
    const CHECK: () = ();
}

impl<T: ?Sized> AmbiguousIfClone<()> for T {}

impl<T: Clone> AmbiguousIfClone<u8> for T {}

// The root and its tables are neither `Clone` nor `Copy`: a copy would let two
// parts of the kernel hold two states of one slot.
const _: () = <KernelRoot<'_> as AmbiguousIfClone<_>>::CHECK;
const _: () = <SlotTables as AmbiguousIfClone<_>>::CHECK;
const _: () = <CallTables as AmbiguousIfClone<_>>::CHECK;

/// The context of a thread slot before the first thread in it: every field 0.
const NO_CONTEXT: Context = Context {
    x: [0; 31],
    sp: 0,
    elr: 0,
    spsr: 0,
    tpidr: 0,
    tpidrro: 0,
    q: [0; 32],
    fpcr: 0,
    fpsr: 0,
};

/// The address space of a process slot without a process.
const NO_SPACE: Option<Space> = None;

/// The process of a thread slot without a thread.
const NO_PROCESS: Option<ObjectRef> = None;

/// The VM head of a process slot without a process.
const NO_REGIONS: vm::Regions = vm::Regions::new();

impl SlotTables {
    /// `SlotTables::empty()`: the tables before the boot of the root, without
    /// a process or a thread. Every field is 0, so that a static of them lies
    /// in zeroed storage. An image initializes a static with the value, which
    /// is larger than a boot stack.
    pub const fn empty() -> SlotTables {
        SlotTables {
            contexts: [NO_CONTEXT; THREADS],
            spaces: [NO_SPACE; PROCESSES],
            processes: [NO_PROCESS; THREADS],
            staging: [Staging::EMPTY; PROCESSES],
            regions: [NO_REGIONS; PROCESSES],
            records: [lifecycle::Record::EMPTY; PROCESSES],
        }
    }

    /// `clear(process, thread)`: empties the staging record of the slot of a process that
    /// has been reaped, and the process and the saved context of the slot of its thread. A
    /// slot beyond the tables changes nothing.
    pub(crate) fn clear(&mut self, process: u32, thread: u32) {
        let (process, thread) = (process as usize, thread as usize);
        if process < PROCESSES {
            self.staging[process] = Staging::EMPTY;
        }
        if thread < THREADS {
            self.processes[thread] = NO_PROCESS;
            self.contexts[thread] = NO_CONTEXT;
        }
    }
}

impl CallTables {
    /// `CallTables::empty()`: the tables before the boot of the root, as `ipc`
    /// and `waits` start. An image initializes a static with the value, which
    /// is larger than a boot stack.
    pub const fn empty() -> CallTables {
        CallTables {
            ipc: Ipc::new(),
            waits: Waits::new(),
        }
    }
}

/// The capacity of a pool: its free, allocated and retired slots together.
fn capacity(counts: Counts) -> u64 {
    counts.free + counts.allocated + counts.retired
}

impl<'a> KernelRoot<'a> {
    /// `KernelRoot::new(…)`: the root of the parts that the boot wiring has
    /// built. It refuses, with `InvalidConfiguration`, an object table with
    /// more processes, threads, endpoints or notifications than the tables of
    /// the root have rows, capacities or a page pool with another number of
    /// processes than the object table, a number of region rows that is not its
    /// processes times the `vm_regions` given, and a `first_pool` that is not the
    /// number of its first pool. That the threads and the reserves of
    /// `capacities` are those of the object table rests on the wiring, which
    /// builds both from one value, and so does that `limits` are those that
    /// the step `Limits` of `loader::validate` accepted, and that `vm_regions` and
    /// `vm_page_cap` are those of the capacity record that the boot has checked. It
    /// writes nothing.
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        objects: ObjectTable<'a>,
        capacities: Capacities,
        first_pool: u64,
        capabilities: capabilities::Tables,
        asids: Asids,
        tables: TablePool,
        limits: loader::Limits,
        pool: vm::Pool<'a>,
        rows: &'a mut [vm::Row],
        vm_regions: u32,
        vm_page_cap: u32,
        slots: &'a mut SlotTables,
        calls: &'a mut CallTables,
    ) -> Result<KernelRoot<'a>, ObjectError> {
        let processes = capacity(objects.counts(Pool::Process));
        if processes > PROCESSES as u64
            || capacity(objects.counts(Pool::Thread)) > THREADS as u64
            || capacity(objects.counts(Pool::Endpoint)) > ENDPOINTS as u64
            || capacity(objects.counts(Pool::Notification)) > NOTIFICATIONS as u64
            || processes != capacities.processes() as u64
            // A take writes the head of the chain of a process slot.
            || processes != pool.processes() as u64
            // The dispatch lends a process the rows of its slot.
            || rows.len() as u64 != processes * vm_regions as u64
        {
            return Err(ObjectError::InvalidConfiguration);
        }
        let first = ObjectRef {
            pool: first_pool,
            slot: 0,
            generation: 0,
        };
        if let Err(ObjectError::WrongPool) = objects.resolve(first, ObjectKind::Process) {
            return Err(ObjectError::InvalidConfiguration);
        }
        Ok(KernelRoot {
            objects,
            capacities,
            first_pool,
            capabilities,
            asids,
            tables,
            limits,
            pool,
            rows,
            vm_regions,
            vm_page_cap,
            slots,
            calls,
        })
    }

    /// `first_return(process, cpu)`: adds the CPU `cpu`, which executes the
    /// call, to the CPU record of the address space of the process, and gives
    /// the value of `TTBR0_EL1` for that address space with the saved context
    /// of the thread of the process, which has one thread; of several it would
    /// be the one in the lowest slot. It gives none and changes nothing for a
    /// reference that does not resolve, for a process without an address space,
    /// a thread or a segment of the table pool, as before the boot of the root,
    /// and for one whose staging record holds a cursor, as that of the root before
    /// its result. A child has its cursor in the record of its creator, so it is not
    /// refused in the middle of its commit. The boot wiring
    /// composes the first return of the root with it, and the test images that
    /// the core dispatches check the root with it; it is no entry of a component,
    /// and it gives no other part of the root.
    pub fn first_return(&mut self, process: Process, cpu: u32) -> Option<FirstReturn<'_>> {
        let (pool, slot, generation) = process.parts();
        let process = ObjectRef {
            pool,
            slot,
            generation,
        };
        first_return(&mut self.objects, self.tables, self.slots, process, cpu)
    }
}

/// The body of [`KernelRoot::first_return`] on the parts of the root. Every
/// check comes before the one write.
fn first_return<'r>(
    objects: &mut ObjectTable<'_>,
    tables: TablePool,
    slots: &'r mut SlotTables,
    process: ObjectRef,
    cpu: u32,
) -> Option<FirstReturn<'r>> {
    match objects.resolve(process, ObjectKind::Process) {
        Ok(_) => {}
        Err(_) => return None,
    }
    let index = process.slot as usize;
    let thread = thread_of(&slots.processes, process);
    if index >= PROCESSES || thread >= THREADS || slots.staging[index].in_progress() {
        return None;
    }
    let space = slots.spaces[index];
    match (space, tables.segment(process.slot)) {
        (Some(space), Some(base)) => {
            let mut joined = space;
            joined.join(cpu);
            slots.spaces[index] = Some(joined);
            Some(FirstReturn {
                ttbr0: joined.ttbr0(base),
                context: &mut slots.contexts[thread],
            })
        }
        _ => None,
    }
}

/// The parts of the process in the slot `slot` that the module `vm` takes, or none
/// when one is missing: its VM head; its rows, of which `rows` holds `count` for each
/// slot; and the lower tables in its segment, whose physical base `pool` gives. An
/// operation, the acknowledgement of its plans and that of the frames of a destruction
/// get them here, so they work on the same parts.
// The code shapes of the proof path write a `match` in the place of `?`.
#[allow(clippy::question_mark)]
pub(crate) fn memory_of<'m>(
    slots: &'m mut SlotTables,
    rows: &'m mut [vm::Row],
    count: u32,
    segments: Segments<'m>,
    pool: TablePool,
    slot: u32,
) -> Option<Memory<'m>> {
    let (index, count) = (slot as usize, count as usize);
    let first = index * count;
    if index >= PROCESSES || first + count > rows.len() {
        return None;
    }
    let base = match pool.segment(slot) {
        Some(base) => base,
        None => return None,
    };
    let bits = segments.bits();
    match segments.into_tables(slot) {
        Some(tables) => Some(Memory {
            regions: &mut slots.regions[index],
            rows: &mut rows[first..first + count],
            tables,
            base,
            bits,
        }),
        None => None,
    }
}

/// The lowest thread slot whose thread is one of the process, or [`THREADS`]
/// for a process without a thread.
fn thread_of(processes: &[Option<ObjectRef>; THREADS], process: ObjectRef) -> usize {
    let mut found = THREADS;
    let mut index = THREADS;
    while index > 0 {
        index -= 1;
        if names(processes[index], process) {
            found = index;
        }
    }
    found
}

/// The process of the thread, as the row of its slot gives it, or none.
fn process_of(processes: &[Option<ObjectRef>; THREADS], thread: ObjectRef) -> Option<ObjectRef> {
    let slot = thread.slot as usize;
    if slot < THREADS {
        processes[slot]
    } else {
        None
    }
}

/// Whether the process of a thread slot is the process.
fn names(row: Option<ObjectRef>, process: ObjectRef) -> bool {
    match row {
        Some(row) => {
            row.pool == process.pool
                && row.slot == process.slot
                && row.generation == process.generation
        }
        None => false,
    }
}
