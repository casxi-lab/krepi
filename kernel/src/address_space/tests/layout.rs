//! The EL0 window and its boot ranges, the check of the kernel layout and
//! the range check of user buffers.
//!
//! Feature: krepi.kernel.user-execution

use super::*;

/// The 2 MiB block in which an address lies.
fn block(address: u64) -> u64 {
    address >> 21
}

/// The 1 GiB slot in which an address lies.
fn slot(address: u64) -> u64 {
    address >> 30
}

/// The window is $[2^{38}, 2^{39})$, its 1 GiB slots 256 to 511, and the
/// boot ranges have the values of the table of the contract.
#[test]
fn the_window_and_the_boot_ranges_have_their_values() {
    assert_eq!(EL0_START, 1 << 38);
    assert_eq!(EL0_END, 1 << 39);
    assert_eq!((slot(EL0_START), slot(EL0_END - 1)), (256, 511));
    assert_eq!(BOOT_INFO, 0x40_0000_0000);
    assert_eq!(ROOT_IMAGE_START, BOOT_INFO + PAGE);
    assert_eq!(ROOT_IMAGE_END - ROOT_IMAGE_START, 0x1e_e000);
    let guard = ROOT_IMAGE_END;
    assert_eq!(guard, 0x40_001e_f000);
    let stack = ROOT_STACK_TOP - ROOT_STACK_PAGES * PAGE;
    assert_eq!((stack, ROOT_STACK_PAGES * PAGE), (0x40_001f_0000, 0x1_0000));
    assert_eq!(guard + PAGE, stack);
    assert_eq!(BUNDLE_WINDOW, 0x40_0020_0000);
    assert_eq!(BUNDLE_WINDOW_END - BUNDLE_WINDOW, 0x1fe0_0000);
    assert_eq!((TABLES_PER_SPACE, SEGMENT_PAGES), (32, 33));
    assert_eq!(MAX_ROOT_SEGMENTS, 8);
    assert_eq!(MAX_BOOT_CAPABILITIES, 16);
}

/// The first four boot ranges lie in the root block, the first 2 MiB block
/// of the window; the bundle window starts at the block after it; all five
/// lie in the first 1 GiB slot of the window.
#[test]
fn the_boot_ranges_lie_in_the_root_block_and_the_first_slot() {
    let root = block(EL0_START);
    for address in [
        BOOT_INFO,
        ROOT_IMAGE_START,
        ROOT_IMAGE_END,
        ROOT_STACK_TOP - 1,
    ] {
        assert_eq!(block(address), root);
    }
    assert_eq!(block(BUNDLE_WINDOW), root + 1);
    assert_eq!(BUNDLE_WINDOW % (1 << 21), 0);
    for address in [
        BOOT_INFO,
        ROOT_STACK_TOP - 1,
        BUNDLE_WINDOW,
        BUNDLE_WINDOW_END - 1,
    ] {
        assert_eq!(slot(address), slot(EL0_START));
    }
    const { assert!(BUNDLE_WINDOW_END <= EL0_START + (1 << 30)) };
}

/// The owner identities of the module are nonzero and distinct from each
/// other and from those of the objects component.
#[test]
fn the_owner_identities_are_nonzero_and_distinct() {
    let ours = [OWNER_TABLE_POOL, OWNER_ROOT_PAGES];
    assert!(ours.iter().all(|owner| *owner != 0));
    assert_ne!(OWNER_TABLE_POOL, OWNER_ROOT_PAGES);
    use crate::objects as o;
    let objects = [
        o::OWNER_PROCESSES,
        o::OWNER_THREADS,
        o::OWNER_ENDPOINTS,
        o::OWNER_NOTIFICATIONS,
        o::OWNER_DEVICE_GRANTS,
        o::OWNER_CAPABILITY_TABLES,
        o::OWNER_REGION_TABLES,
        o::OWNER_WRITE_SETS,
    ];
    for owner in objects {
        assert!(!ours.contains(&owner));
    }
}

/// A range that ends at `EL0_START` passes and one that ends a page beyond
/// it is refused, wherever it is in the layout.
#[test]
fn check_kernel_ranges_refuses_a_range_that_ends_above_the_window() {
    let image = Range {
        start: 0x4000_0000,
        end: 0x4800_0000,
    };
    let last = Range {
        start: EL0_START - 0x20_0000,
        end: EL0_START,
    };
    assert_eq!(check_kernel_ranges(&[]), Ok(()));
    assert_eq!(check_kernel_ranges(&[image, last]), Ok(()));
    let beyond = Range {
        start: EL0_START - 0x20_0000,
        end: EL0_START + PAGE,
    };
    let refused = Err(AddressSpaceError::KernelLayout);
    assert_eq!(check_kernel_ranges(&[beyond]), refused);
    assert_eq!(check_kernel_ranges(&[image, beyond, last]), refused);
    assert_eq!(check_kernel_ranges(&[image, last, beyond]), refused);
}

/// The layouts of the two boards end below `EL0_START`: the GIC, the PL011
/// and the RAM of QEMU virt; the image, the tree, UART10 and the GIC-400 of
/// the Raspberry Pi 5.
#[test]
fn the_layouts_of_the_boards_pass() {
    let range = |start: u64, size: u64| Range {
        start,
        end: start + size,
    };
    let qemu = [
        range(0x0800_0000, 0x2_0000),
        range(0x0900_0000, 0x1000),
        range(0x4000_0000, 0x800_0000),
    ];
    let pi5 = [
        range(0x8_0000, 0x80_0000),
        range(0x1000_0000, 0x1_4000),
        range(0x10_7d00_1000, 0x1000),
        range(0x10_7fff_9000, 0x7000),
    ];
    assert_eq!(check_kernel_ranges(&qemu), Ok(()));
    assert_eq!(check_kernel_ranges(&pi5), Ok(()));
}

/// The rules of `check_range` in their order: the limit first, then the
/// empty buffer, then the sum and the window.
#[test]
fn check_range_checks_the_length_first() {
    let (lower, upper) = (EL0_START, EL0_END);
    let at = |start: u64, length: u64| {
        Ok(Some(Range {
            start,
            end: start + length,
        }))
    };
    assert_eq!(
        check_range(lower, PAGE, lower, upper, PAGE),
        at(lower, PAGE)
    );
    let too_long = Err(AddressSpaceError::TooLong);
    assert_eq!(check_range(lower, PAGE + 1, lower, upper, PAGE), too_long);
    assert_eq!(
        check_range(u64::MAX, PAGE + 1, upper, lower, PAGE),
        too_long
    );
    assert_eq!(check_range(u64::MAX, 0, upper, lower, 0), Ok(None));
    let address = Err(AddressSpaceError::Address);
    assert_eq!(check_range(lower - 1, 1, lower, upper, PAGE), address);
    assert_eq!(
        check_range(upper - 1, 1, lower, upper, PAGE),
        at(upper - 1, 1)
    );
    assert_eq!(check_range(upper - 1, 2, lower, upper, PAGE), address);
    assert_eq!(check_range(u64::MAX, 1, 0, u64::MAX, 1), address);
    assert_eq!(check_range(lower, 1, lower, lower, PAGE), address);
}
