//! The page pool: its construction on the carved storage, the number of its
//! free frames, the take of a frame for a process and the walk along the
//! chain of a process.
//!
//! Feature: krepi.kernel.kernel-memory
//!
//! A frame is its number in the pool, from 0 at the base, and has a physical
//! address only in the results and the argument of the entries. The two links
//! of a chain let a frame leave it at any place in a fixed number of steps,
//! without a walk.

use super::{Error, FRAME_WORDS, HEAD_WORDS, PAGE_SIZE, Pool};
use crate::objects::{ObjectError, ObjectKind, ObjectRef, ObjectTable};

/// The word of a frame that holds the frame after it: below it on the free
/// stack, or away from the head on a chain.
const NEXT: usize = 0;

/// The word of a frame that holds the frame before it on a chain, towards the
/// head. A take writes it, so it has no meaning in a free frame.
const PREVIOUS: usize = 1;

/// The word of a frame that holds its kind.
const KIND: usize = 2;

/// The word of a frame that is 0.
const UNUSED: usize = 3;

/// The link of no frame. It is above the number of every frame, since a pool
/// has at most `MAX_POOL_PAGES`.
pub(super) const NONE: u32 = u32::MAX;

/// The kind of a free frame.
pub(super) const FREE: u32 = 0;

/// The kind of a loaded frame, a private page of an image that is loaded into
/// a process. The kind 1 is for a committed frame, which a commit of pages
/// takes (planned).
pub(super) const LOADED: u32 = 2;

impl<'a> Pool<'a> {
    /// `Pool::new(base, pages, metadata, processes)`: the pool of the `pages`
    /// frames from `base`, every frame free, the lowest on top of the free
    /// stack, and the chain of each of the `processes` process slots empty. It
    /// writes the words of each frame and of each process slot once and no
    /// other word of `metadata`. The boot wiring calls it once, after it has
    /// carved the range of the frames and their metadata. It makes no check:
    /// that the frames are the carved and zeroed range of the pool and that the
    /// metadata has room for the words rest on the wiring, and `KernelRoot::new`
    /// checks that `processes` is the capacity of the process pool. It panics
    /// on metadata that is too short.
    pub fn new(base: u64, pages: u32, metadata: &'a mut [u32], processes: u32) -> Pool<'a> {
        free_frames(metadata, pages);
        empty_chains(metadata, pages, processes);
        Pool {
            base,
            frames: pages,
            top: 0,
            count: pages,
            processes,
            metadata,
        }
    }

    /// The number of process slots with a chain. It writes nothing.
    pub(crate) fn processes(&self) -> u32 {
        self.processes
    }

    /// `free()`: the number of free frames. It writes nothing.
    // Called by the commit of a child in the module creation, which is planned.
    #[allow(dead_code)]
    pub(crate) fn free(&self) -> u64 {
        self.count as u64
    }

    /// `take(process)`: takes the frame on top of the free stack as a loaded
    /// frame of the process, links it at the head of the chain of the process
    /// and gives its physical address. It checks in this order: the reference
    /// resolves (`WrongPool`, `StaleReference`); a frame is free
    /// (`OutOfPages`). It writes nothing in the object table and no byte of a
    /// frame.
    // Called by the commit of a child in the module creation, which is planned.
    #[allow(dead_code)]
    pub(crate) fn take(
        &mut self,
        objects: &mut ObjectTable<'_>,
        process: ObjectRef,
    ) -> Result<u64, Error> {
        // For the kind process `resolve` gives no other error than these two.
        match objects.resolve(process, ObjectKind::Process) {
            Ok(_) => {}
            Err(ObjectError::WrongPool) => return Err(Error::WrongPool),
            Err(_) => return Err(Error::StaleReference),
        }
        if self.count == 0 {
            return Err(Error::OutOfPages);
        }
        Ok(self.hold(process.slot, LOADED))
    }

    /// `next(frame)`: the physical address of the frame after the frame at the
    /// address `frame` on the chain that holds it, away from the head. It gives
    /// none at the end of the chain, for a free frame and for an address that
    /// is not that of a frame of the pool. It writes nothing.
    // Called by the acknowledgement of a plan in the module creation, once it
    // continues the commit of a child, which is planned.
    #[allow(dead_code)]
    pub(crate) fn next(&self, frame: u64) -> Option<u64> {
        next_in(self.metadata, self.base, self.frames, frame)
    }

    /// Moves the frame on top of the free stack, which is not empty, to the
    /// head of the chain of the process slot with the kind, and gives its
    /// physical address. No write of it fails.
    fn hold(&mut self, slot: u32, kind: u32) -> u64 {
        let frame = self.top;
        let words = words_of(frame);
        let head = head_of(self.frames, slot);
        let first = self.metadata[head];
        let below = self.metadata[words + NEXT];
        set_previous(self.metadata, first, frame);
        self.metadata[words + NEXT] = first;
        self.metadata[words + PREVIOUS] = NONE;
        self.metadata[words + KIND] = kind;
        self.metadata[head] = frame;
        self.top = below;
        self.count -= 1;
        address_of(self.base, frame)
    }
}

/// Writes the words of every frame: free, each frame above the next one on the
/// free stack.
fn free_frames(metadata: &mut [u32], frames: u32) {
    let mut frame = 0;
    while frame < frames {
        let words = words_of(frame);
        let below = frame + 1;
        metadata[words + NEXT] = if below < frames { below } else { NONE };
        metadata[words + PREVIOUS] = NONE;
        metadata[words + KIND] = FREE;
        metadata[words + UNUSED] = 0;
        frame = below;
    }
}

/// Writes the words of every process slot, whose chain is empty.
fn empty_chains(metadata: &mut [u32], frames: u32, processes: u32) {
    let mut slot = 0;
    while slot < processes {
        let head = head_of(frames, slot);
        metadata[head] = NONE;
        metadata[head + 1] = 0;
        slot += 1;
    }
}

/// Writes the link of a frame towards the head of its chain, nothing for no
/// frame.
fn set_previous(metadata: &mut [u32], frame: u32, previous: u32) {
    if frame != NONE {
        metadata[words_of(frame) + PREVIOUS] = previous;
    }
}

/// The body of [`Pool::next`] on the words of the metadata.
fn next_in(metadata: &[u32], base: u64, frames: u32, address: u64) -> Option<u64> {
    let frame = frame_at(base, frames, address);
    if frame == NONE || metadata[words_of(frame) + KIND] == FREE {
        return None;
    }
    let next = metadata[words_of(frame) + NEXT];
    if next == NONE {
        return None;
    }
    Some(address_of(base, next))
}

/// The number of the frame at the physical address, or `NONE` for an address
/// that is not that of a frame of the pool.
fn frame_at(base: u64, frames: u32, address: u64) -> u32 {
    if address < base {
        return NONE;
    }
    let offset = address - base;
    if offset & (PAGE_SIZE - 1) != 0 || offset / PAGE_SIZE >= frames as u64 {
        return NONE;
    }
    (offset / PAGE_SIZE) as u32
}

/// The physical address of the frame. The range of the frames ends within the
/// physical addresses, so the sum fits.
fn address_of(base: u64, frame: u32) -> u64 {
    base + frame as u64 * PAGE_SIZE
}

/// The index of the first word of the frame.
fn words_of(frame: u32) -> usize {
    frame as usize * FRAME_WORDS
}

/// The index of the word that holds the head of the chain of the process slot,
/// after the words of the frames.
fn head_of(frames: u32, slot: u32) -> usize {
    words_of(frames) + slot as usize * HEAD_WORDS
}
