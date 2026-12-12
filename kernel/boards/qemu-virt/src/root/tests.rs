//! The tests of the boot of the root on QEMU virt: the pairing of the RW
//! segments with their private pages in the order of the directory, the
//! kinds of the mappings, the physical page of each page of a mapping and
//! the stop of the boot.
//!
//! Feature: krepi.kernel.user-execution

use super::*;

/// The start of the bundles of the tests, a page after the end of an image.
const START: u64 = 0x4029_0000;

/// A bundle of a root with an RX segment, an RW segment of two pages of
/// memory, an RO segment and an RW segment of one page, in this order, each
/// in its page of the bundle after the directory.
fn bundle() -> Vec<u8> {
    let segments: [(u32, u64, u64, u64); 4] = [
        (1, 0x100, 0x100, 0x40_0000_1000),
        (3, 0x10, 0x1800, 0x40_0000_2000),
        (2, 0x20, 0x20, 0x40_0000_4000),
        (3, 0x8, 0x8, 0x40_0000_5000),
    ];
    let length = 0x1000 * (segments.len() as u64 + 1);
    let mut bytes = vec![0; length as usize];
    let mut put = |at: usize, value: &[u8]| bytes[at..at + value.len()].copy_from_slice(value);
    put(0, b"KREPIBB1");
    put(8, &1u32.to_le_bytes());
    put(12, &(segments.len() as u32).to_le_bytes());
    put(16, &(64 + 48 * segments.len() as u64).to_le_bytes());
    put(24, &length.to_le_bytes());
    put(32, &0x40_0000_1000u64.to_le_bytes());
    for (index, (access, file, memory, address)) in segments.into_iter().enumerate() {
        let at = 64 + 48 * index;
        put(at, &1u32.to_le_bytes());
        put(at + 4, &access.to_le_bytes());
        put(at + 8, &(0x1000 * (index as u64 + 1)).to_le_bytes());
        put(at + 16, &file.to_le_bytes());
        put(at + 24, &memory.to_le_bytes());
        put(at + 32, &address.to_le_bytes());
    }
    bytes
}

/// The RW segments pair with the private pages of their mappings in the
/// order of the directory: the boot information takes private page 0, the
/// first RW segment pages 1 and 2, the second page 3; the RX and RO
/// segments copy nothing. Each page of a mapping is the page of its source
/// at the same offset, in the bundle or in the private allocation, and the
/// access gives the user kind of the page tables.
#[test]
fn the_rw_segments_pair_with_their_private_pages_and_each_page_with_its_source() {
    let bytes = bundle();
    let directory = Directory::parse(&bytes, START).unwrap();
    let plan = directory.root_plan(8).unwrap();
    let mut out = [SegmentCopy::default(); MAX_ROOT_SEGMENTS];
    assert_eq!(segment_copies(&directory, &plan, &mut out), Ok(2));
    assert_eq!(
        out[..2],
        [
            SegmentCopy {
                offset: 0x2000,
                file_bytes: 0x10,
                private_page: 1,
            },
            SegmentCopy {
                offset: 0x4000,
                file_bytes: 0x8,
                private_page: 3,
            },
        ]
    );
    assert_eq!(plan.private_pages(), 1 + 3 + 16);
    let mappings = plan.mappings();
    let private = 0x4100_0000;
    assert_eq!(physical_page(&mappings[0], 0, START, private), private);
    assert_eq!(
        physical_page(&mappings[1], 0, START, private),
        START + 0x1000
    );
    assert_eq!(
        physical_page(&mappings[2], 1, START, private),
        private + 2 * 0x1000
    );
    let window = mappings.last().unwrap();
    assert_eq!(physical_page(window, 4, START, private), START + 4 * 0x1000);
    assert_eq!(kind(Access::ReadExecute), Kind::UserReadExecute);
    assert_eq!(kind(Access::ReadOnly), Kind::UserReadOnly);
    assert_eq!(kind(Access::ReadWrite), Kind::UserReadWrite);
}

/// A stop of the boot names the component and its error.
#[test]
#[should_panic(expected = "address-space: RootTables")]
fn a_stop_names_the_address_space_component_and_its_error() {
    stop(AddressSpaceError::RootTables)
}

/// A stop for the page ownership table names the page-tables component and
/// its error.
#[test]
#[should_panic(expected = "page-tables: OutOfMemory")]
fn a_stop_of_the_page_ownership_table_names_its_error() {
    stop_ownership(OwnershipError::OutOfMemory)
}
