//! The host tests of the module `address_space`: the ASID allocator with its
//! generations, tokens and release plans, the CPU record and the value of
//! `TTBR0_EL1`; the EL0 layout with its boot ranges and the range check of
//! user buffers; the table pool carved from the page ownership table of the
//! 8 GB Raspberry Pi 5; the classes of the exceptions from EL0 and of user
//! faults; the checks of the boot-bundle directory, the plan of the root and
//! the boot information; the frozen vectors of the contract; and the
//! examples of the feature document.
//!
//! Feature: krepi.kernel.user-execution
//!
//! The expected values come from the contract and its frozen vectors, never
//! from an earlier run. This module is the only code that writes the
//! generation of an ASID slot, as the vector of the prototype that sets one
//! does.

extern crate std;

use super::*;
use std::vec::Vec;

mod asids;
mod classes;
mod directory;
mod examples;
mod layout;
mod plan;
mod pool;
mod results;

/// The kind of a root's segment in a directory entry.
const ROOT_SEGMENT: u32 = 1;

/// The kind of a capacity record.
const CAPACITY_RECORD: u32 = 2;

/// The kind of a service manifest.
const SERVICE_MANIFEST: u32 = 3;

/// The kind of an image.
const IMAGE: u32 = 4;

/// The access of an RX segment.
const RX: u32 = 1;

/// The access of an RO segment.
const RO: u32 = 2;

/// The access of an RW segment.
const RW: u32 = 3;

/// The address of the bundle in the tests, on a page boundary.
const START: u64 = 0x4020_0000;

/// A page in bytes, as the tests count them.
const PAGE: u64 = 0x1000;

/// The token of `asid` at `generation`.
fn token(asid: u16, generation: u64) -> AsidToken {
    AsidToken { asid, generation }
}

/// An allocation as the prototype made it: `choose`, then `take`.
fn allocate(asids: &mut Asids) -> Result<AsidToken, AddressSpaceError> {
    let choice = asids.choose()?;
    Ok(asids.take(choice))
}

/// A release as the prototype made it with an invalidation that succeeds:
/// the plan of the address space of `token`, with no CPU in its record, and
/// `release`.
fn release(asids: &mut Asids, token: AsidToken) -> Result<(), AddressSpaceError> {
    let plan = asids.release_plan(&Space::new(token))?;
    asids.release(plan)
}

/// An entry of a directory as a test writes it.
#[derive(Clone, Copy, Debug)]
struct Raw {
    kind: u32,
    access: u32,
    offset: u64,
    file_bytes: u64,
    memory_bytes: u64,
    address: u64,
    reserved: u64,
}

impl Raw {
    /// A root's segment of `access` with `file_bytes` bytes at `offset` of
    /// the bundle and `memory_bytes` bytes in memory at `address`.
    fn segment(access: u32, offset: u64, file_bytes: u64, memory_bytes: u64, address: u64) -> Raw {
        Raw {
            kind: ROOT_SEGMENT,
            access,
            offset,
            file_bytes,
            memory_bytes,
            address,
            reserved: 0,
        }
    }

    /// An entry of another `kind` with `file_bytes` bytes at `offset`.
    fn plain(kind: u32, offset: u64, file_bytes: u64) -> Raw {
        Raw {
            kind,
            access: 0,
            offset,
            file_bytes,
            memory_bytes: file_bytes,
            address: 0,
            reserved: 0,
        }
    }
}

/// A bundle as a test writes it: its header fields and its entries. `new`
/// derives the header from the entries and the length, and a test changes
/// a field to break a check.
#[derive(Clone, Debug)]
struct Bundle {
    length: u64,
    magic: u64,
    version: u32,
    entry_count: u32,
    directory_bytes: u64,
    bundle_bytes: u64,
    root_entry: u64,
    reserved: [u64; 3],
    entries: Vec<Raw>,
}

impl Bundle {
    /// A bundle of `pages` pages with `entries`, whose root entry is the
    /// start of the root image range.
    fn new(pages: u64, entries: &[Raw]) -> Bundle {
        Bundle {
            length: pages * PAGE,
            magic: u64::from_le_bytes(*b"KREPIBB1"),
            version: 1,
            entry_count: entries.len() as u32,
            directory_bytes: 64 + 48 * entries.len() as u64,
            bundle_bytes: pages * PAGE,
            root_entry: ROOT_IMAGE_START,
            reserved: [0; 3],
            entries: entries.to_vec(),
        }
    }

    /// The bytes of the bundle: the header, the entries from byte 64 and
    /// zeros elsewhere, the entries cut at the end of the bundle.
    fn bytes(&self) -> Vec<u8> {
        let mut bytes = std::vec![0; self.length as usize];
        let mut put = |at: usize, value: &[u8]| {
            for (index, byte) in value.iter().enumerate() {
                if let Some(slot) = bytes.get_mut(at + index) {
                    *slot = *byte;
                }
            }
        };
        put(0, &self.magic.to_le_bytes());
        put(8, &self.version.to_le_bytes());
        put(12, &self.entry_count.to_le_bytes());
        put(16, &self.directory_bytes.to_le_bytes());
        put(24, &self.bundle_bytes.to_le_bytes());
        put(32, &self.root_entry.to_le_bytes());
        for (index, word) in self.reserved.iter().enumerate() {
            put(40 + 8 * index, &word.to_le_bytes());
        }
        for (index, entry) in self.entries.iter().enumerate() {
            let at = 64 + 48 * index;
            put(at, &entry.kind.to_le_bytes());
            put(at + 4, &entry.access.to_le_bytes());
            put(at + 8, &entry.offset.to_le_bytes());
            put(at + 16, &entry.file_bytes.to_le_bytes());
            put(at + 24, &entry.memory_bytes.to_le_bytes());
            put(at + 32, &entry.address.to_le_bytes());
            put(at + 40, &entry.reserved.to_le_bytes());
        }
        bytes
    }

    /// The result of `Directory::parse` on the bytes of the bundle at
    /// `START`, without the directory.
    fn outcome(&self) -> Result<(), AddressSpaceError> {
        Directory::parse(&self.bytes(), START).map(|_| ())
    }
}

/// The bundle of the tests, of eight pages: an RX segment of `0x1800`
/// bytes at the start of the root image range, an RO segment of `0x800`
/// bytes in the page after it, an RW segment of `0x100` bytes in the bundle
/// and `0x2100` in memory, a capacity record of 64 bytes, a service manifest
/// of 16 bytes and an image of one page that ends the bundle, each entry in
/// the page after the end of the one before it.
fn standard() -> Bundle {
    Bundle::new(
        8,
        &[
            Raw::segment(RX, 0x1000, 0x1800, 0x1800, ROOT_IMAGE_START),
            Raw::segment(RO, 0x3000, 0x800, 0x800, ROOT_IMAGE_START + 0x2000),
            Raw::segment(RW, 0x4000, 0x100, 0x2100, ROOT_IMAGE_START + 0x3000),
            Raw::plain(CAPACITY_RECORD, 0x5000, 0x40),
            Raw::plain(SERVICE_MANIFEST, 0x6000, 0x10),
            Raw::plain(IMAGE, 0x7000, 0x1000),
        ],
    )
}
