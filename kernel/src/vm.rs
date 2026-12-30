//! The VM part of the capacity record with its check, the page pool from
//! which the private pages of loaded images come, with the metadata of its
//! frames, and the plan of a copy into a frame.
//!
//! Feature: krepi.kernel.kernel-memory
//!
//! The rules are those of the component's contract,
//! `docs/domains/memory/vm/contract.md`, in its sections Configuration and
//! the page pool and Acknowledgement and reclamation. The window with its
//! regions, the five operations on them, the return of a frame to the pool
//! and the revocation at the end of a process are planned. The module is in
//! layer 5 of the module order of the core and refers to `objects`, for the
//! references and their resolution and for the pages of an allocation.
//!
//! [`check_config`] checks the bytes of the record and writes nothing.
//! [`Pool::new`] writes the metadata of every frame and of every process
//! slot. `Pool::take` makes all its checks before its first write and gives
//! the first error of its order; a refused one changes nothing. No function
//! reads or writes a byte of a frame: a [`FramePlan`] is what the
//! architecture crate executes.
//!
//! State, as the state fields of the contract classify it; with one CPU the
//! executing CPU holds every token:
//!
//! - The base and the frames of the pool, its free stack with its count and
//!   the metadata of its free frames are shared, under the token of the page
//!   pool. The end of the write of a frame is their linearization point, and
//!   the release of the token publishes them.
//! - The metadata of a frame that a process holds and the head of its chain
//!   are per-process, under the token of the process, to which a frame passes
//!   from the pool token when it is taken.
//! - The [`Config`] is shared and read-only: the boot CPU checks it, publishes
//!   it once, before the secondary CPUs start, and never changes it. So far only
//!   the boot reads it.
//!
//! The metadata is one slice of 32-bit words on the storage that the boot
//! carves. Each frame has four, in the order of the frames: its link away
//! from the head of its chain, its link towards the head, its kind and a word
//! that is 0. After them each process slot has two: the frame at the head of
//! its chain and a word that is 0. A link and a head are the number of a
//! frame, or `NONE`. The free stack takes the first of the two links, and the
//! kind tells a free frame from one that a process holds.
//!
//! The module follows the provable Rust subset
//! (`docs/conventions/provable-subset.md`) in the code shapes of the
//! component's proof path (`docs/domains/memory/vm/proof.md`). Every entry is
//! defined in this file or in an `impl` block of `pool.rs` for a type of this
//! file. The fields of [`Config`] and [`Pool`] are private. The fields of the
//! record are read byte by byte after the check of its length, a function
//! holds at most one loop, which walks the frames or the process slots by
//! index, and a function that branches takes the pool and the object table by
//! `&mut` or gets the slice of the metadata and copies of the other fields.

// The code shapes of the proof path write `%` where Clippy suggests
// `is_multiple_of`, which would reach a library function without a model.
#![allow(clippy::manual_is_multiple_of)]

mod pool;

#[cfg(test)]
mod tests;

use crate::objects::Allocation;

/// The frames of a page pool at most: the pages that the page ownership table
/// manages at most, 16 GiB.
pub const MAX_POOL_PAGES: u32 = 4_194_304;

/// The owner identity of the page pool in the page ownership table. The two
/// owner identities of the module hold the ASCII bytes of `VMPOOL` above
/// their number, so they are nonzero and differ from each other and from
/// those of the objects and address-space components.
pub const OWNER_PAGE_POOL: u64 = 0x564d_504f_4f4c_0001;

/// The owner identity of the frame metadata in the page ownership table.
pub const OWNER_PAGE_FRAMES: u64 = 0x564d_504f_4f4c_0002;

/// The bytes of a capacity record up to the end of its VM part.
const RECORD_END: usize = 64;

/// A page, 4 KiB.
const PAGE_SIZE: u64 = 0x1000;

/// The words of the metadata of a frame.
const FRAME_WORDS: usize = 4;

/// The words of the metadata of a process slot.
const HEAD_WORDS: usize = 2;

/// The bytes of a word of the metadata.
const WORD_BYTES: u64 = 4;

/// An error of an entry of the module: the rule that the input breaks, as the
/// error table of the contract names it, in the order of that table.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// A record shorter than the end of its VM part; a `root_vm_pages`, a
    /// `vm_page_cap` or a `pool_pages` of 0, or a `pool_pages` above
    /// [`MAX_POOL_PAGES`]; a `vm_reserved` other than 0.
    InvalidConfiguration,
    /// A reference of another pool than the process pool.
    WrongPool,
    /// A reference whose slot is not one of the process pool, is not
    /// allocated or has another generation.
    StaleReference,
    /// No free frame.
    OutOfPages,
}

/// The VM part of a capacity record that [`check_config`] accepted, with the
/// pages of the frame metadata. Its fields are private, so only
/// `check_config` builds one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Config {
    /// The root's starting limit of committed VM pages.
    root_vm_pages: u32,
    /// The cap of the committed VM pages of each process.
    vm_page_cap: u32,
    /// The frames of the page pool.
    pool_pages: u32,
    /// The pages of the metadata of the frames and of the process slots.
    metadata_pages: u64,
}

impl Config {
    /// `root_vm_pages()`: the root's starting limit of committed VM pages. It
    /// writes nothing.
    pub fn root_vm_pages(&self) -> u32 {
        self.root_vm_pages
    }

    /// `vm_page_cap()`: the cap of the committed VM pages of each process, the
    /// root included. Read by the commit of pages, which is planned. It writes
    /// nothing.
    pub fn vm_page_cap(&self) -> u32 {
        self.vm_page_cap
    }

    /// `pool_pages()`: the frames of the page pool. It writes nothing.
    pub fn pool_pages(&self) -> u32 {
        self.pool_pages
    }

    /// The two allocations that the boot wiring carves, in their order: the
    /// page pool and the frame metadata, each with its pages and its owner
    /// identity. It writes nothing.
    pub fn allocations(&self) -> [Allocation; 2] {
        [
            Allocation {
                pages: self.pool_pages as u64,
                owner: OWNER_PAGE_POOL,
            },
            Allocation {
                pages: self.metadata_pages,
                owner: OWNER_PAGE_FRAMES,
            },
        ]
    }
}

/// `check_config(record, processes)`: the checks of the VM part of the
/// capacity record on its bytes, and the [`Config`] for the process capacity
/// `processes`, which the boot wiring reads from the record before the objects
/// component has checked it. In this order, each with `InvalidConfiguration`:
/// the record holds its 64 bytes up to the end of the part; the three counts
/// of pages are each at least 1, and `pool_pages` is at most
/// [`MAX_POOL_PAGES`]; the reserved field is 0. It writes nothing.
pub fn check_config(record: &[u8], processes: u32) -> Result<Config, Error> {
    if record.len() < RECORD_END {
        return Err(Error::InvalidConfiguration);
    }
    let root_vm_pages = le32(record, 48);
    let vm_page_cap = le32(record, 52);
    let pool_pages = le32(record, 56);
    if root_vm_pages == 0 || vm_page_cap == 0 || pool_pages == 0 || pool_pages > MAX_POOL_PAGES {
        return Err(Error::InvalidConfiguration);
    }
    if le32(record, 60) != 0 {
        return Err(Error::InvalidConfiguration);
    }
    Ok(Config {
        root_vm_pages,
        vm_page_cap,
        pool_pages,
        metadata_pages: metadata_pages(pool_pages, processes),
    })
}

/// The unsigned 32-bit little-endian value of the four bytes from `index`,
/// which the caller has checked lie in `bytes`.
fn le32(bytes: &[u8], index: usize) -> u32 {
    (bytes[index] as u32)
        | ((bytes[index + 1] as u32) << 8)
        | ((bytes[index + 2] as u32) << 16)
        | ((bytes[index + 3] as u32) << 24)
}

/// The pages of the metadata of `frames` frames and `processes` process
/// slots, rounded up. The bytes of any two counts of 32 bits fit 64 bits.
fn metadata_pages(frames: u32, processes: u32) -> u64 {
    let words = frames as u64 * FRAME_WORDS as u64 + processes as u64 * HEAD_WORDS as u64;
    let bytes = words * WORD_BYTES;
    if bytes % PAGE_SIZE == 0 {
        bytes / PAGE_SIZE
    } else {
        bytes / PAGE_SIZE + 1
    }
}

/// What the architecture crate does to one frame of the page pool, which never
/// fails. The plan that zeroes a frame is planned.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FramePlan {
    /// Copies bytes of the boot bundle to the start of a frame and leaves the
    /// rest of the frame as it is.
    Copy {
        /// The offset of the first byte in the boot bundle.
        source: u64,
        /// The physical address of the frame.
        frame: u64,
        /// The number of the bytes, at most 4096.
        bytes: u64,
    },
}

/// The page pool: the frames of one range of RAM, the stack of the free ones
/// and, for each process slot, the chain of the frames that its process holds.
/// Its fields are private, so only [`Pool::new`] builds one and only the
/// entries of the module link a frame; it is neither `Clone` nor `Copy`.
pub struct Pool<'a> {
    /// The physical address of frame 0.
    base: u64,
    /// The number of frames.
    frames: u32,
    /// The frame on top of the free stack while `count` is not 0.
    top: u32,
    /// The number of free frames.
    count: u32,
    /// The number of process slots, each with a chain.
    processes: u32,
    /// The words of the frames and then those of the process slots.
    metadata: &'a mut [u32],
}

/// The trait of the assertions of rule 6: `CHECK` is ambiguous for a type
/// that implements `Clone`, so such an assertion does not compile.
trait AmbiguousIfClone<A> {
    const CHECK: () = ();
}

impl<T: ?Sized> AmbiguousIfClone<()> for T {}

impl<T: Clone> AmbiguousIfClone<u8> for T {}

// A pool is neither `Clone` nor `Copy`: a copy would give a frame twice.
const _: () = <Pool<'static> as AmbiguousIfClone<_>>::CHECK;
