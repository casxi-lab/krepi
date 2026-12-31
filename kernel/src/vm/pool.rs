//! The page pool: its construction on the carved storage, the number of its
//! free frames, the take of a frame for a process, its return, and the walk along
//! the chain of a process in both directions.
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
/// head. A take writes it, so it has no meaning in a free frame. The return of a
/// frame and `Pool::previous` read it.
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

/// The kind of a committed frame, a page that a process has committed.
pub(super) const COMMITTED: u32 = 1;

/// The kind of a loaded frame, a private page of an image that is loaded into
/// a process.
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

    /// The physical address of frame 0 and the number of frames, for the board that
    /// carved them. It writes nothing.
    pub fn range(&self) -> (u64, u32) {
        (self.base, self.frames)
    }

    /// `free()`: the number of free frames. It writes nothing.
    pub(crate) fn free(&self) -> u64 {
        self.count as u64
    }

    /// `take(process)`: takes the frame on top of the free stack as a loaded
    /// frame of the process, links it at the head of the chain of the process
    /// and gives its physical address. It checks in this order: the reference
    /// resolves (`WrongPool`, `StaleReference`); a frame is free
    /// (`OutOfPages`). It writes nothing in the object table and no byte of a
    /// frame.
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
    pub(crate) fn next(&self, frame: u64) -> Option<u64> {
        linked(self.metadata, self.base, self.frames, frame, NEXT)
    }

    /// The frame before the frame at the address `frame` on its chain, towards the
    /// head, as [`Pool::next`] gives the one after it.
    pub(super) fn previous(&self, frame: u64) -> Option<u64> {
        linked(self.metadata, self.base, self.frames, frame, PREVIOUS)
    }

    /// The physical address of the frame at the head of the chain of the process slot,
    /// or none for an empty chain.
    pub(super) fn head(&self, slot: u32) -> Option<u64> {
        let first = self.metadata[head_of(self.frames, slot)];
        address_or_none(self.base, first)
    }

    /// The kind of the frame at the address `frame`, that of a free frame for an address
    /// that is not that of a frame of the pool.
    pub(super) fn kind(&self, frame: u64) -> u32 {
        kind_in(self.metadata, self.base, self.frames, frame)
    }

    /// The physical address of the frame on top of the free stack, which is not empty.
    pub(super) fn top_frame(&self) -> u64 {
        address_of(self.base, self.top)
    }

    /// Takes `pages` frames, of which there are as many free, as committed frames of the
    /// process slot, one after the other to the head of its chain.
    pub(super) fn take_committed(&mut self, slot: u32, pages: u64) {
        let mut taken = 0;
        while taken < pages {
            self.hold(slot, COMMITTED);
            taken += 1;
        }
    }

    /// Moves the frame at the address `frame` from its place on the chain of the process
    /// slot, which holds it, to the top of the free stack. No write of it fails.
    pub(super) fn give_back(&mut self, slot: u32, frame: u64) {
        let frame = frame_at(self.base, self.frames, frame);
        let words = words_of(frame);
        let next = self.metadata[words + NEXT];
        let previous = self.metadata[words + PREVIOUS];
        let link = if previous == NONE {
            head_of(self.frames, slot)
        } else {
            words_of(previous) + NEXT
        };
        self.metadata[link] = next;
        set_previous(self.metadata, next, previous);
        self.metadata[words + NEXT] = self.top;
        self.metadata[words + PREVIOUS] = NONE;
        self.metadata[words + KIND] = FREE;
        self.top = frame;
        self.count += 1;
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

/// The body of [`Pool::next`] and of [`Pool::previous`] on the words of the metadata,
/// which reads the word `link` of the frame.
fn linked(metadata: &[u32], base: u64, frames: u32, address: u64, link: usize) -> Option<u64> {
    if kind_in(metadata, base, frames, address) == FREE {
        return None;
    }
    let frame = frame_at(base, frames, address);
    address_or_none(base, metadata[words_of(frame) + link])
}

/// The body of [`Pool::kind`] on the words of the metadata.
fn kind_in(metadata: &[u32], base: u64, frames: u32, address: u64) -> u32 {
    let frame = frame_at(base, frames, address);
    if frame == NONE {
        FREE
    } else {
        metadata[words_of(frame) + KIND]
    }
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

/// The physical address of the frame of a link, or none for `NONE`.
fn address_or_none(base: u64, frame: u32) -> Option<u64> {
    if frame == NONE {
        None
    } else {
        Some(address_of(base, frame))
    }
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
