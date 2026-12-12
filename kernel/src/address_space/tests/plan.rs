//! The plan of the root, with the tables that the root needs, and the boot
//! information.
//!
//! Feature: krepi.kernel.user-execution

use super::*;

/// The root plan of `bundle` for `kernel_tables` tables of the copy of the
/// lower kernel set.
fn plan(bundle: &Bundle, kernel_tables: u64) -> Result<RootPlan, AddressSpaceError> {
    let bytes = bundle.bytes();
    Directory::parse(&bytes, START)
        .unwrap()
        .root_plan(kernel_tables)
}

/// A mapping of the plan.
fn mapping(address: u64, pages: u64, source: PageSource, access: Access) -> RootMapping {
    RootMapping {
        address,
        pages,
        source,
        access,
    }
}

/// The bundle of the tests needs $2 + 1$ tables: it passes with 29 tables
/// of the copy, exactly the tables left, and fails with 30, with 32 and
/// with more than the pool.
#[test]
fn root_plan_takes_exactly_the_tables_left() {
    let bundle = standard();
    assert!(plan(&bundle, 29).is_ok());
    assert!(plan(&bundle, 7).is_ok());
    for kernel_tables in [30, 32, 33, u64::MAX] {
        assert_eq!(
            plan(&bundle, kernel_tables),
            Err(AddressSpaceError::RootTables)
        );
    }
}

/// A bundle of exactly one 2 MiB block needs one table for the bundle
/// window and one of a page more needs two: with 29 tables of the copy the
/// first passes and the second fails. The largest bundle of the contract's
/// table, 23 MiB, needs 14 tables and passes with the 18 of its copy.
#[test]
fn the_tables_of_the_bundle_window_count_its_2_mib_blocks() {
    let entries = standard().entries;
    let block = Bundle::new(512, &entries);
    assert!(plan(&block, 29).is_ok());
    let more = Bundle::new(513, &entries);
    assert_eq!(plan(&more, 29), Err(AddressSpaceError::RootTables));
    assert!(plan(&more, 28).is_ok());
    let largest = Bundle::new(23 * 256, &entries);
    assert!(plan(&largest, 18).is_ok());
    assert_eq!(plan(&largest, 19), Err(AddressSpaceError::RootTables));
}

/// The mappings of the root in their order: the boot information, the
/// root's segments of the directory, the stack and the bundle; RX and RO
/// segments map the pages of the bundle that hold them, RW segments and
/// the stack private pages, counted from the page after the boot
/// information.
#[test]
fn the_plan_maps_the_boot_information_the_segments_the_stack_and_the_bundle() {
    let plan = plan(&standard(), 7).unwrap();
    let expected = [
        mapping(BOOT_INFO, 1, PageSource::Private(0), Access::ReadOnly),
        mapping(
            ROOT_IMAGE_START,
            2,
            PageSource::Bundle(0x1000),
            Access::ReadExecute,
        ),
        mapping(
            ROOT_IMAGE_START + 0x2000,
            1,
            PageSource::Bundle(0x3000),
            Access::ReadOnly,
        ),
        mapping(
            ROOT_IMAGE_START + 0x3000,
            3,
            PageSource::Private(1),
            Access::ReadWrite,
        ),
        mapping(
            0x40_001f_0000,
            16,
            PageSource::Private(4),
            Access::ReadWrite,
        ),
        mapping(BUNDLE_WINDOW, 8, PageSource::Bundle(0), Access::ReadOnly),
    ];
    assert_eq!(plan.mappings(), &expected[..]);
    assert_eq!(plan.private_pages(), 20);
    assert_eq!(plan.entry(), ROOT_IMAGE_START);
}

/// Eight root's segments fill the mappings of a plan, and the private pages
/// of RW segments follow each other in the order of the directory.
#[test]
fn eight_segments_fill_the_plan() {
    let mut entries = standard().entries;
    entries.truncate(2);
    for index in 0..6 {
        let address = ROOT_IMAGE_START + (3 + 2 * index) * PAGE;
        entries.push(Raw::segment(
            RW,
            (4 + index) * PAGE,
            0x10,
            PAGE + 1,
            address,
        ));
    }
    let plan = plan(&Bundle::new(10, &entries), 7).unwrap();
    assert_eq!(plan.mappings().len(), ROOT_MAPPINGS);
    let sources: Vec<PageSource> = plan.mappings().iter().map(|m| m.source).collect();
    let expected = [
        PageSource::Private(0),
        PageSource::Bundle(0x1000),
        PageSource::Bundle(0x3000),
        PageSource::Private(1),
        PageSource::Private(3),
        PageSource::Private(5),
        PageSource::Private(7),
        PageSource::Private(9),
        PageSource::Private(11),
        PageSource::Private(13),
        PageSource::Bundle(0),
    ];
    assert_eq!(sources, expected);
    assert_eq!(plan.private_pages(), 29);
}

/// The boot information: its header, its capability table and zeros
/// elsewhere, little-endian.
#[test]
fn the_boot_information_has_the_layout_of_the_contract() {
    let bytes = standard().bytes();
    let directory = Directory::parse(&bytes, START).unwrap();
    let capabilities = [
        BootCapability {
            kind: 7,
            handle: 0x0102_0304_0506_0708,
        },
        BootCapability {
            kind: u32::MAX,
            handle: u64::MAX,
        },
    ];
    let info = BootInfo::new(&directory, &capabilities).bytes;
    assert_eq!(&info[0..8], b"KREPIBI1");
    assert_eq!(info[8..12], 1u32.to_le_bytes());
    assert_eq!(info[12..16], 2u32.to_le_bytes());
    assert_eq!(info[16..24], 96u64.to_le_bytes());
    assert_eq!(info[24..32], BUNDLE_WINDOW.to_le_bytes());
    assert_eq!(info[32..40], 0x8000u64.to_le_bytes());
    assert_eq!(info[40..44], 6u32.to_le_bytes());
    assert_eq!(info[44..48], 64u32.to_le_bytes());
    assert_eq!(info[48..64], [0; 16]);
    assert_eq!(info[64..68], 7u32.to_le_bytes());
    assert_eq!(info[68..72], [0; 4]);
    assert_eq!(info[72..80], 0x0102_0304_0506_0708u64.to_le_bytes());
    assert_eq!(info[80..84], u32::MAX.to_le_bytes());
    assert_eq!(info[84..88], [0; 4]);
    assert_eq!(info[88..96], u64::MAX.to_le_bytes());
    assert!(info[96..].iter().all(|byte| *byte == 0));
}

/// No capability gives a header alone; more than `MAX_BOOT_CAPABILITIES`
/// are cut to the first 16.
#[test]
fn the_capability_table_holds_at_most_16_entries() {
    let bytes = standard().bytes();
    let directory = Directory::parse(&bytes, START).unwrap();
    let none = BootInfo::new(&directory, &[]).bytes;
    assert_eq!(none[12..16], 0u32.to_le_bytes());
    assert_eq!(none[16..24], 64u64.to_le_bytes());
    assert!(none[64..].iter().all(|byte| *byte == 0));
    let many: Vec<BootCapability> = (0..17)
        .map(|index| BootCapability {
            kind: index + 1,
            handle: 0x100 + index as u64,
        })
        .collect();
    let info = BootInfo::new(&directory, &many).bytes;
    assert_eq!(info[12..16], 16u32.to_le_bytes());
    assert_eq!(info[16..24], 320u64.to_le_bytes());
    assert_eq!(BOOT_INFO_BYTES, 320);
    let last = 64 + 16 * 15;
    assert_eq!(info[last..last + 4], 16u32.to_le_bytes());
    assert_eq!(info[last + 8..last + 16], 0x10fu64.to_le_bytes());
}
