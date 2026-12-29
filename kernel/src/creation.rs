//! The creation of processes: the boot of the root, the round trip of the
//! plans that fill the lower tables of a new process, and the staging of a
//! segment of an image.
//!
//! Feature: krepi.kernel.root
//!
//! [`boot_root`] creates the root process with its thread and gives the first
//! plan of its lower tables; the caller executes each plan and calls
//! [`acknowledge`], which gives the next one and, after the last, the result.
//! At any error of either the caller stops the boot and calls neither again.
//! Between two calls the staging record of the process holds the cursor, the
//! page whose plan comes next. [`spawn_segment`] adds a segment to the plan
//! that the staging record of its caller holds. The other operations of the
//! contract, which create a child, an endpoint or a notification, are planned.
//!
//! The module composes the entries of the components below it, so its entries
//! take the kernel root by `&mut`; the ledger, the run queues and the
//! [`Buffers`] of the executing CPU are arguments beside it, and so are the
//! [`Segments`], the storage of the lower tables, which the caller lends for
//! one call. An entry does no more with the root than lend its parts, once
//! and in one call; every other function takes the parts that it uses, never
//! the root. The checks of an entry come before its first write. Each write
//! set is written back by this module, the buffer first and then the counts of
//! the capability tables, the copies of the ledger and of the scheduler and
//! the tables of the root, or discarded with every copy. The plan of a staging
//! record is no part of a write set: `spawn_segment` writes it after the
//! write-back.
//!
//! State:
//!
//! - [`Staging`], the staging record of each process slot, is per-process: a
//!   row of the tables that the kernel root borrows, whose owner is the token
//!   of the process slot; with one CPU the executing CPU holds it. The release
//!   of the token after the write-back is its linearization point and
//!   publishes it.
//! - [`Buffers`] are per-CPU: only the CPU that they belong to uses them, and
//!   they are empty between two calls.
//!
//! The module follows the provable Rust subset
//! (`docs/conventions/provable-subset.md`) in the code shapes of the
//! component's proof path
//! (`docs/domains/objects-capabilities/creation/proof.md`). The root has three
//! fields that borrow for one lifetime, so in the translation of a function
//! that lends the whole root again and again, what gives the borrows back
//! grows threefold with each call; that is why the entries alone take it. A
//! function that branches takes the object table by `&mut` also where it only
//! lends it by `&`, since the pinned tools reject a branch in a function that
//! takes it by `&`, and changes nothing in it but by a write-back. A function
//! without a branch takes it by `&`: it makes its calls, the later ones also
//! after one that failed, and gives their results to a function that takes no
//! table and gives the first error. The entries are defined in this file at
//! the paths of the roots of the target; the submodules hold their bodies.

// The code shapes of the proof path write a `match` where Clippy suggests a
// combinator, `is_some`, the `?` of an `Option` or `if let`, a comparison
// where it suggests `saturating_sub` and a remainder where it suggests
// `is_multiple_of`: each of those would reach a library function without a
// model or a shape that the pinned tools reject. The functions take the parts
// of the root and the arguments of their rules one by one.
#![allow(
    clippy::implicit_saturating_sub,
    clippy::manual_is_multiple_of,
    clippy::manual_map,
    clippy::match_like_matches_macro,
    clippy::question_mark,
    clippy::redundant_pattern_matching,
    clippy::single_match,
    clippy::too_many_arguments
)]

mod plans;
mod root;
mod segments;
mod staging;

#[cfg(test)]
pub(crate) mod tests;

pub(crate) use staging::Staging;

use crate::KernelRoot;
use crate::address_space::{
    AddressSpaceError, PageSource, RootMapping, RootPlan, SEGMENT_PAGES, TABLES_PER_SPACE,
};
use crate::capabilities::CapabilityError;
use crate::ledger::{Ledger, LedgerError};
use crate::loader;
use crate::objects::{Audit, FaultPoint, ObjectError, ObjectRef, WriteSet};
use crate::page_tables::{ClonePlan, KERNEL_TABLES, TableError, Tables, WritePlan};
use crate::scheduler::{RunQueues, SchedulerError};

/// `PROCESS_SLOT`, slot 0: the slot of the table of a new process that holds
/// its capability to itself.
pub const PROCESS_SLOT: u64 = 0;

/// `THREAD_SLOT`, slot 1: the slot of the table of a new process that holds
/// its capability to its thread.
pub const THREAD_SLOT: u64 = 1;

/// A page, 4 KiB.
const PAGE_SIZE: u64 = 0x1000;

/// An error of an entry of the module: a rule of its own, or the error of the
/// component below that has the rule.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CreationError {
    /// A capability table with fewer slots than the root has fixed ones.
    RootSlots,
    /// An `acknowledge` whose process has no cursor, or storage of the lower
    /// tables without the segment of the process. `spawn_segment` gives it only
    /// for a result that the step of a segment does not have, so no call gets
    /// it there.
    InvalidState,
    /// An error of the objects component.
    Object(ObjectError),
    /// An error of the capabilities component.
    Capability(CapabilityError),
    /// An error of the address-space component.
    AddressSpace(AddressSpaceError),
    /// An error of the budget-ledger component.
    Ledger(LedgerError),
    /// An error of the scheduler.
    Scheduler(SchedulerError),
    /// An error of the page-tables component.
    Table(TableError),
    /// An error of the loading component.
    Loader(loader::Error),
}

/// The write-set buffer and the audit counters of one CPU, which the entries of
/// this module and the compositions of the module `dispatch` write. The layout
/// is that of C, so zeroed storage holds an empty buffer and counters of 0.
#[repr(C)]
pub struct Buffers {
    /// The write-set buffer.
    pub(crate) buffer: WriteSet,
    /// The audit counters.
    pub(crate) audit: Audit,
}

/// A process that an entry has created: its reference, which the caller gives
/// back to [`acknowledge`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Process {
    /// The reference.
    reference: ObjectRef,
}

impl Process {
    /// `parts()`: the pool number, the slot number and the generation of the
    /// reference.
    pub fn parts(&self) -> (u64, u32, u64) {
        let reference = self.reference;
        (reference.pool, reference.slot, reference.generation)
    }
}

/// The segment of one process slot in the table pool: a set of lower tables
/// at the alignment of a page, which fills its [`SEGMENT_PAGES`] pages.
/// Zeroed storage holds a set without a table in use, which only the copy of
/// the lower kernel set fills.
#[repr(C, align(4096))]
pub struct Segment {
    /// The lower tables.
    tables: Tables<KERNEL_TABLES, false>,
}

const _: () = assert!(KERNEL_TABLES as u64 == TABLES_PER_SPACE);
const _: () = assert!(size_of::<Tables<KERNEL_TABLES, false>>() == 131_080);
const _: () = assert!(size_of::<Segment>() as u64 == SEGMENT_PAGES * PAGE_SIZE);
const _: () = assert!(align_of::<Segment>() as u64 == PAGE_SIZE);

/// The storage of the lower tables that a caller lends for one call: the
/// segments of the table pool by process slot, and the lower kernel set with
/// the physical base of its pool and the physical width of both.
pub struct Segments<'s> {
    /// The segments, that of process slot `i` at `i`.
    segments: &'s mut [Segment],
    /// The lower kernel set.
    kernel: &'s Tables<KERNEL_TABLES, false>,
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
        kernel: &'s Tables<KERNEL_TABLES, false>,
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
}

/// The arguments of the boot of the root that the boot wiring gives: the plan
/// of the root, the physical bases of its private allocation and of the boot
/// bundle, the limit of the root that the kernel root does not hold, and the
/// time.
pub struct RootBoot {
    /// The root plan.
    plan: RootPlan,
    /// The physical base of the private allocation.
    private_base: u64,
    /// The physical base of the boot bundle.
    bundle_base: u64,
    /// The limit of the root on committed VM pages.
    committed: u64,
    /// The time of the boot of the root.
    now: u64,
}

impl RootBoot {
    /// `RootBoot::new(plan, private_base, bundle_base, committed, now)`: the
    /// arguments, or none for a base off a page boundary or one with which the
    /// address of a page of the plan does not fit 64 bits.
    pub fn new(
        plan: RootPlan,
        private_base: u64,
        bundle_base: u64,
        committed: u64,
        now: u64,
    ) -> Option<RootBoot> {
        if !pages_fit(plan.mappings(), private_base, bundle_base) {
            return None;
        }
        Some(RootBoot {
            plan,
            private_base,
            bundle_base,
            committed,
            now,
        })
    }
}

/// Whether both bases are page aligned and the address of every page of the
/// mappings fits 64 bits.
fn pages_fit(mappings: &[RootMapping], private_base: u64, bundle_base: u64) -> bool {
    let mut fit = private_base % PAGE_SIZE == 0 && bundle_base % PAGE_SIZE == 0;
    let mut index = 0;
    while index < mappings.len() {
        if !last_page_fits(mappings[index], private_base, bundle_base) {
            fit = false;
        }
        index += 1;
    }
    fit
}

/// Whether the address of the last page of the mapping fits 64 bits.
fn last_page_fits(mapping: RootMapping, private_base: u64, bundle_base: u64) -> bool {
    let (base, first) = match mapping.source {
        PageSource::Bundle(offset) => (bundle_base, Some(offset)),
        PageSource::Private(page) => (private_base, page.checked_mul(PAGE_SIZE)),
    };
    let others = if mapping.pages == 0 {
        0
    } else {
        mapping.pages - 1
    };
    let start = match first {
        Some(offset) => base.checked_add(offset),
        None => None,
    };
    match (start, others.checked_mul(PAGE_SIZE)) {
        (Some(start), Some(bytes)) => match start.checked_add(bytes) {
            Some(_) => true,
            None => false,
        },
        _ => false,
    }
}

/// What an entry gives: a plan, which the caller executes before it calls
/// [`acknowledge`], or the end of the boot of the root.
pub enum Step<'s> {
    /// The copy of the lower kernel set into the segment of the process.
    CloneKernel(ClonePlan<'s, KERNEL_TABLES, false>),
    /// The mapping of one page of the process.
    MapPage(WritePlan),
    /// The boot of the root is complete: every page is mapped and the thread
    /// has its initial context.
    Complete,
}

/// `boot_root(boot)`: creates the root process and its thread, once, and gives
/// the process with the first plan of its lower tables. It checks in this
/// order, before its first write: a capability table has a slot for each fixed
/// slot of the root (`RootSlots`); no root has been admitted
/// (`AdmissionRejected` of the ledger); an ASID is free; the private pages of
/// loaded images of the plan do not exceed `root_private_pages` of the limits
/// of loading that the kernel root holds (`QuotaExceeded`); the process pool
/// and then the thread pool have a free slot; and the storage has the segment
/// of the chosen process slot (`InvalidState`). After these checks no step
/// fails for the storage and the plan that the boot wiring gives; an error
/// that comes all the same is given as it is, and the write set in progress is
/// discarded, while those that have been written back before it stay.
pub fn boot_root<'s>(
    root: &mut KernelRoot<'_>,
    ledger: &mut Ledger,
    run_queues: &mut RunQueues,
    buffers: &mut Buffers,
    segments: Segments<'s>,
    boot: RootBoot,
) -> Result<(Process, Step<'s>), CreationError> {
    root::boot(
        &mut root.objects,
        root.capacities,
        root.first_pool,
        &mut root.capabilities,
        &mut root.asids,
        root.tables,
        root.limits,
        root.slots,
        ledger,
        run_queues,
        buffers,
        segments,
        boot,
        FaultPoint::NONE,
    )
}

/// `acknowledge(process)`: after the caller has executed the plan in flight of
/// the process, gives the plan of the next page of its mappings and moves the
/// cursor on; or, after the last, writes the initial context of the thread,
/// empties the staging record and gives the end. It checks, before its first
/// write and for the end as for a page, that the process is live and has a
/// cursor and that the storage has its segment (`InvalidState`). A mapping that
/// the page tables refuse (`Table`) leaves the cursor and the tables as they
/// were. It has no fault-injection point.
pub fn acknowledge<'s>(
    root: &mut KernelRoot<'_>,
    buffers: &mut Buffers,
    segments: Segments<'s>,
    process: Process,
) -> Result<Step<'s>, CreationError> {
    plans::acknowledge(
        &mut root.objects,
        &mut root.capabilities,
        root.tables,
        root.slots,
        buffers,
        segments,
        process.reference,
    )
}

/// `spawn_segment(offset, file_bytes, address, memory_bytes, flags)`: adds the
/// segment of these five arguments to the plan that the process `caller` has
/// staged. The checks are those of the step of a segment of
/// [`loader::validate`], whose errors it gives as they are (`Loader`), with
/// `NotStaged` for a caller whose staging record is empty or holds a cursor.
/// The entry does not resolve `caller`: the dispatch passes the process of the
/// running thread, and the record is that of the slot, none for a slot
/// beyond the table. It ends its write set itself, and after any error the
/// plan is as it was.
pub(crate) fn spawn_segment(
    root: &mut KernelRoot<'_>,
    buffers: &mut Buffers,
    caller: ObjectRef,
    offset: u64,
    file_bytes: u64,
    address: u64,
    memory_bytes: u64,
    flags: u64,
) -> Result<(), CreationError> {
    let segment = loader::Segment {
        offset,
        file_bytes,
        address,
        memory_bytes,
        flags,
    };
    segments::spawn_segment(
        &mut root.objects,
        root.limits,
        root.slots,
        buffers,
        caller,
        segment,
        FaultPoint::NONE,
    )
}
