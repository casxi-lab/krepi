//! The checks of `check_config` at their limits and one beyond, the pages of
//! the frame metadata, and the constants of the module.
//!
//! Feature: krepi.kernel.kernel-memory

use super::*;
use crate::address_space::{OWNER_ROOT_PAGES, OWNER_TABLE_POOL};

/// A record with the VM part of the four fields. The 48 bytes of the object
/// part, which `check_config` does not read, are 0xff.
fn record(fields: [u32; 4]) -> Vec<u8> {
    let part = fields.iter().flat_map(|field| field.to_le_bytes());
    [0xff; 48].into_iter().chain(part).collect()
}

/// Whether `check_config` accepts the four fields; every refusal is
/// `InvalidConfiguration`.
fn accepts(fields: [u32; 4]) -> bool {
    match check_config(&record(fields), 1) {
        Ok(_) => true,
        Err(error) => {
            assert_eq!(error, Error::InvalidConfiguration);
            false
        }
    }
}

/// The pages of the frame metadata of `pool_pages` frames for `processes`
/// process slots.
fn metadata(pool_pages: u32, processes: u32) -> u64 {
    let config = check_config(&record([1, 1, pool_pages, 0]), processes);
    config.expect("a valid record").allocations()[1].pages
}

/// Each field is read from its own four bytes, little-endian, and the
/// allocations are those of the page pool and of the frame metadata, in this
/// order, with their owners.
#[test]
fn the_config_holds_the_fields_and_the_allocations() {
    let fields = [0x0403_0201, 0x0807_0605, 0x0030_2010, 0];
    let config = check_config(&record(fields), 3).expect("a valid record");
    assert_eq!(config.root_vm_pages(), 0x0403_0201);
    assert_eq!(config.vm_page_cap(), 0x0807_0605);
    assert_eq!(config.pool_pages(), 0x0030_2010);
    // 0x302010 frames of 16 bytes, 0x3020100, and 24 bytes for three slots.
    let [pool, metadata] = config.allocations();
    assert_eq!((pool.pages, pool.owner), (0x30_2010, OWNER_PAGE_POOL));
    assert_eq!(
        (metadata.pages, metadata.owner),
        (0x3021, OWNER_PAGE_FRAMES)
    );
}

/// A record needs its 64 bytes and may have more, which are not read.
#[test]
fn a_record_needs_the_64_bytes_up_to_the_end_of_the_part() {
    let mut bytes = record([1, 1, 1, 0]);
    let config = check_config(&bytes, 1);
    assert!(config.is_ok());
    for length in [0, 3, 48, 60, 63] {
        let cut = check_config(&bytes[..length], 1);
        assert_eq!(cut, Err(Error::InvalidConfiguration), "{length}");
    }
    bytes.extend([0xff; 28]);
    assert_eq!(check_config(&bytes, 1), config);
}

/// Each of the three counts of pages is at least 1, those of the root and of
/// the cap have no upper limit, and the pool has at most 4,194,304 frames. The
/// reserved field is 0 in each of its bytes.
#[test]
fn the_fields_are_checked_at_their_limits() {
    assert!(accepts([1, 1, 1, 0]));
    assert!(!accepts([0, 1, 1, 0]));
    assert!(!accepts([1, 0, 1, 0]));
    assert!(!accepts([1, 1, 0, 0]));
    assert!(accepts([u32::MAX, u32::MAX, 4_194_304, 0]));
    assert!(!accepts([1, 1, 4_194_305, 0]));
    assert!(!accepts([1, 1, u32::MAX, 0]));
    for reserved in [1, 0x100, 0x1_0000, 0x100_0000, u32::MAX] {
        assert!(!accepts([1, 1, 1, reserved]), "{reserved:#x}");
    }
}

/// 16 bytes for each frame and 8 for each process slot, rounded up to pages.
/// The first four are those of the witnesses of the specification: one frame
/// and 510 heads fill a page, the largest pool with one head takes 8 bytes
/// more than 16,384 pages, and the largest count of processes with one frame 8
/// bytes more than 8,388,608.
#[test]
fn the_metadata_has_16_bytes_for_a_frame_and_8_for_a_process() {
    assert_eq!(metadata(1, 1), 1);
    assert_eq!(metadata(1, 510), 1);
    assert_eq!(metadata(4_194_304, 1), 16_385);
    assert_eq!(metadata(1, u32::MAX), 8_388_609);
    assert_eq!(metadata(1, 511), 2);
    assert_eq!(metadata(256, 0), 1);
    assert_eq!(metadata(256, 1), 2);
    assert_eq!(metadata(4_096, 64), 17);
}

/// The largest pool is the 16 GiB of the page ownership table, and the two
/// owner identities are nonzero, distinct and none of the ten of the objects
/// and address-space components.
#[test]
fn the_constants_are_those_of_the_contract() {
    assert_eq!(MAX_POOL_PAGES as u64 * PAGE, 16 << 30);
    let mut owners = capacities().allocations().map(|other| other.owner).to_vec();
    owners.extend([OWNER_TABLE_POOL, OWNER_ROOT_PAGES]);
    owners.extend([OWNER_PAGE_POOL, OWNER_PAGE_FRAMES]);
    for (index, owner) in owners.iter().enumerate() {
        assert_ne!(*owner, 0);
        assert!(!owners[..index].contains(owner), "{owner:#x}");
    }
}
