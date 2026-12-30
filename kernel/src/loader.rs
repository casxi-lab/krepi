//! The validation of a request to load an image into a child: the plan of
//! the image with its segments, the checks of a segment and of a commit, and
//! the checks of the limits of loading, which the boot makes once.
//!
//! Feature: krepi.kernel.dispatch
//!
//! The rules are those of the dispatch component's contract,
//! `docs/domains/runtime-sdk/dispatch/contract.md`, in its sections Load
//! validation and Loading configuration. The module is in layer 1 of the
//! module order of the core and refers to no other module of the core.
//!
//! [`validate`] has three steps, each with its checks in the order of the
//! contract, in `segment.rs`, `commit.rs` and `limits.rs`; the first check
//! that fails gives its error. It writes nothing: a refused step gives no
//! plan, so its caller keeps the plan that it had. The module keeps no state.
//!
//! The module follows the provable Rust subset
//! (`docs/conventions/provable-subset.md`) in the code shapes of the
//! component's proof path (`docs/domains/runtime-sdk/dispatch/proof.md`). A
//! plan keeps its fields private, so each one comes from `Plan::new` and from
//! segment steps, and holds at most `MAX_SEGMENTS` segments, each with ends
//! below $2^{64}$. The loops walk the segments of a plan by index, each in a
//! function of its own.

// The code shapes of the proof path write `%` where Clippy suggests
// `is_multiple_of` and two comparisons where it suggests `contains`: each of
// those would reach a library function without a model. A plan is a fixed
// array, since the core allocates nothing, so one variant of `Accepted` is
// larger than the others.
#![allow(
    clippy::large_enum_variant,
    clippy::manual_is_multiple_of,
    clippy::manual_range_contains
)]

mod commit;
mod limits;
mod segment;

#[cfg(test)]
pub(crate) mod tests;

/// The start of the image window of every child, the start of the second half
/// of the first 1 GiB slot of the EL0 window, just after the bundle window.
pub(crate) const IMAGE_BASE: u64 = 0x40_2000_0000;

/// The end of the largest image window, the start of the VM window.
pub(crate) const IMAGE_END: u64 = 0x40_4000_0000;

/// The pages from `IMAGE_BASE` to `IMAGE_END`: the hard limit of the pages of
/// a window, of the private pages of an image and of an initial stack.
pub(crate) const MAX_WINDOW_PAGES: u32 = 131_072;

/// The hard limit of the segments of a plan.
pub(crate) const MAX_SEGMENTS: usize = 8;

/// The hard limit of the pages of the boot bundle and of the entries of its
/// directory: the pages of the bundle window, since every entry holds a page
/// of its own.
pub(crate) const MAX_BUNDLE_PAGES: u32 = 130_560;

/// A page, 4 KiB.
const PAGE_SIZE: u64 = 0x1000;

/// The flags of an R segment. The flags of the three accesses are those of an
/// ELF program header: X is bit 0, W bit 1 and R bit 2.
const READ: u64 = 4;

/// The flags of an RX segment.
const READ_EXECUTE: u64 = 5;

/// The flags of an RW segment.
const READ_WRITE: u64 = 6;

const _: () = assert!(IMAGE_BASE + MAX_WINDOW_PAGES as u64 * PAGE_SIZE == IMAGE_END);

/// The errors of [`validate`], in the order of the error table of the
/// contract.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// A size in memory of 0 or below the bytes of the file; an R or RX
    /// segment whose two sizes differ; a range outside the segment range of
    /// the image window.
    Bounds,
    /// An address, an offset or a size in memory that is not a multiple of a
    /// page.
    Alignment,
    /// An end in memory or in the image that does not fit 64 bits.
    Overflow,
    /// Flags other than those of R, RX and RW.
    Permissions,
    /// An entry that is not a multiple of 4 or that lies in no RX segment.
    Entry,
    /// A plan of none: the caller has no creation staged.
    NotStaged,
    /// Bytes of the file beyond the entry of the image, rounded up to a page.
    Truncated,
    /// A segment that shares a page with one of the plan.
    Overlap,
    /// A segment for a plan that holds as many as it may; a commit of a plan
    /// without a segment.
    Capacity,
    /// More private pages than an image may have: those of its RW segments at
    /// a segment, with those of the stack at a commit.
    PrivatePages,
    /// A record without its whole loading part; a field of 0 or above its hard
    /// limit; a stack that leaves no page of the window to the segments or
    /// exceeds the private pages of an image.
    InvalidConfiguration,
    /// An image window that needs more tables than the table pool of a process
    /// leaves to EL0.
    WindowTables,
    /// A limit of the root below its private pages.
    RootPrivatePages,
    /// A boot bundle with more pages or more entries than its limits.
    BundleLimits,
}

/// A segment of an image: the five arguments of `spawn_segment`, which the
/// segment step checks.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Segment {
    /// The start of the bytes of the segment in its image.
    pub offset: u64,
    /// The number of those bytes.
    pub file_bytes: u64,
    /// The virtual address of the segment.
    pub address: u64,
    /// The size of the segment in memory, in bytes.
    pub memory_bytes: u64,
    /// The access of the segment: 4 for R, 5 for RX and 6 for RW.
    pub flags: u64,
}

/// The segment at the places of a plan that no step has filled.
const NO_SEGMENT: Segment = Segment {
    offset: 0,
    file_bytes: 0,
    address: 0,
    memory_bytes: 0,
    flags: 0,
};

/// The plan of an image: the image with the segments that [`validate`] has
/// accepted for it, in the order of their steps. The fields are private, so
/// every plan comes from `Plan::new` and from segment steps.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Plan {
    /// The index of the image in the directory of the boot bundle.
    image: u64,
    /// The offset of the entry of the image in the boot bundle.
    offset: u64,
    /// The bytes of that entry.
    file_bytes: u64,
    /// The segments, the first `count` used.
    segments: [Segment; MAX_SEGMENTS],
    /// The number of segments, at most `MAX_SEGMENTS`.
    count: usize,
}

impl Plan {
    /// `Plan::new(image, offset, file_bytes)`: the plan of the image at the
    /// index `image`, whose entry in the boot bundle has `file_bytes` bytes at
    /// `offset`, without a segment.
    pub(crate) const fn new(image: u64, offset: u64, file_bytes: u64) -> Plan {
        Plan {
            image,
            offset,
            file_bytes,
            segments: [NO_SEGMENT; MAX_SEGMENTS],
            count: 0,
        }
    }

    /// The offset of the entry of the image in the boot bundle.
    pub(crate) fn offset(&self) -> u64 {
        self.offset
    }

    /// The segment at the place, in the order of the steps from 0 on, or none
    /// beyond the last.
    pub(crate) fn segment(&self, place: usize) -> Option<Segment> {
        if place < self.count && place < MAX_SEGMENTS {
            Some(self.segments[place])
        } else {
            None
        }
    }
}

/// The limits of loading: the seven fields of the loading part of the capacity
/// record, in their order. The step [`Step::Limits`] checks them once, at
/// boot.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Limits {
    /// The pages of the image window of every child.
    pub image_window_pages: u32,
    /// The segments of the plan of an image at most.
    pub image_segments: u32,
    /// The private pages of an image at most, those of its RW segments and of
    /// its stack.
    pub image_private_pages: u32,
    /// The pages of the initial stack of every child.
    pub image_stack_pages: u32,
    /// The limit of the root on private pages of loaded images.
    pub root_private_pages: u32,
    /// The pages of the boot bundle at most.
    pub bundle_pages: u32,
    /// The entries of the directory of the boot bundle at most.
    pub bundle_entries: u32,
}

/// The facts of the boot with which the step [`Step::Limits`] checks the
/// limits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Boot {
    /// The length of the capacity record in bytes.
    pub record_bytes: u64,
    /// The tables of the table pool of a process that the copy of the lower
    /// kernel set leaves to EL0.
    pub tables: u64,
    /// The private pages of the root: those of the memory of its RW segments
    /// and of its stack.
    pub root_private_pages: u64,
    /// The pages of the boot bundle.
    pub bundle_pages: u64,
    /// The entries of the directory of the boot bundle.
    pub bundle_entries: u64,
}

/// A step of [`validate`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Step {
    /// The segment that is added to the plan.
    Segment(Segment),
    /// The commit of the plan, with the virtual address of the first
    /// instruction of the child.
    Commit(u64),
    /// The check of the limits at boot.
    Limits(Boot),
}

/// What [`validate`] accepts, by its step.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Accepted {
    /// The plan with the segment after those that it held.
    Segment(Plan),
    /// The private pages of the image: those of its RW segments and of its
    /// initial stack.
    Commit(u64),
    /// The limits that the step has checked.
    Limits(Limits),
}

/// `validate(plan, step, limits)`: makes the checks of the step in the order
/// of the contract and gives what it accepts, or the error of the first check
/// that fails. `plan` is the plan of an image, or none when no creation is
/// staged; the step [`Step::Limits`] does not read it. It writes nothing.
pub fn validate(plan: Option<Plan>, step: Step, limits: Limits) -> Result<Accepted, Error> {
    match step {
        Step::Segment(segment) => Ok(Accepted::Segment(segment::add(plan, segment, limits)?)),
        Step::Commit(entry) => Ok(Accepted::Commit(commit::check(plan, entry, limits)?)),
        Step::Limits(boot) => Ok(Accepted::Limits(limits::check(boot, limits)?)),
    }
}

/// The pages of the memory of the RW segments of the plan. Each segment has
/// fewer than $2^{52}$ pages, so the sum of at most `MAX_SEGMENTS` fits.
fn writable_pages(plan: &Plan) -> u64 {
    let mut pages = 0;
    let mut index = 0;
    while index < plan.count {
        let segment = plan.segments[index];
        if segment.flags == READ_WRITE {
            pages += segment.memory_bytes / PAGE_SIZE;
        }
        index += 1;
    }
    pages
}

/// The number of units of `unit` that hold `value`, rounded up. It adds
/// nothing to `value`, so it fits for every value.
fn units(value: u64, unit: u64) -> u64 {
    if value % unit == 0 {
        value / unit
    } else {
        value / unit + 1
    }
}
