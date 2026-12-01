//! The host tests of the hand-over: its profile against the values of the
//! fdt contract's vectors, and the floor of the search for free memory on
//! the boot memory of the 8 GB model.
//!
//! Feature: krepi.platform.pi5-boot

extern crate std;

use super::*;
use crate::resources::tests::kernel::kernel_tree;
use crate::resources::tests::{DTB, IMAGE};
use krepi_kernel::fdt::Fdt;

/// The hand-over profile of the Pi 5 of the fdt component's own tests,
/// `PI5_HAND_OVER` of `kernel/src/fdt/tests/profiles.rs`, which the
/// `discover_pi5_boot_memory` of its vectors names: its three values,
/// copied.
const CONTRACT: HandOverProfile<'static> = HandOverProfile {
    max_blob_size: 0x2_0000,
    alignment_log2: 3,
    compatible: b"raspberrypi,5-model-b\0brcm,bcm2712\0",
};

/// The production profile is the one that the vectors of the fdt contract
/// freeze, and gives the same boot memory, field by field, on the trees of
/// the kernel resources.
#[test]
fn the_hand_over_profile_is_that_of_the_frozen_vectors() {
    assert_eq!(HAND_OVER, CONTRACT);
    for change in [
        "",
        "disabled-bus",
        "missing-uart",
        "wrong-uart",
        "wrong-window",
        "disabled-uart",
    ] {
        let bytes = kernel_tree(change);
        let tree = Fdt::parse(&bytes).unwrap();
        for (dtb, image) in [
            (DTB, IMAGE),
            (DTB + 8, IMAGE),
            (DTB, Span::new(0x80000, 0xf80001).unwrap()),
            (DTB, Span::new(0x81000, 0x20000).unwrap()),
            (
                DTB,
                Span {
                    start: 0x80000,
                    size: 0,
                },
            ),
        ] {
            let ours = tree.discover_boot_memory(HAND_OVER, dtb, image);
            let theirs = tree.discover_boot_memory(CONTRACT, dtb, image);
            match (ours, theirs) {
                (Ok(ours), Ok(theirs)) => {
                    assert_eq!(ours.ram(), theirs.ram(), "{change}");
                    assert_eq!(ours.reserved(), theirs.reserved(), "{change}");
                    assert_eq!(ours.dynamic(), theirs.dynamic(), "{change}");
                    assert_eq!(ours.dtb(), theirs.dtb(), "{change}");
                    assert_eq!(ours.image(), theirs.image(), "{change}");
                    assert_eq!(ours.ram_bytes(), theirs.ram_bytes(), "{change}");
                }
                (ours, theirs) => assert_eq!(ours.err(), theirs.err(), "{change}"),
            }
        }
    }
}

/// On the boot memory of the 8 GB model, with the tree at the address of
/// `config.txt`, a search from below the windows of the image and of the
/// tree finds its span at the end of the window of the tree, outside
/// `[0x8_0000, 0x1020_0000)`, where the boot memory alone, which knows only
/// the image as linked and the tree, would give a span inside it.
#[test]
fn a_search_never_returns_memory_of_the_image_or_tree_windows() {
    let bytes = kernel_tree("");
    let tree = Fdt::parse(&bytes).unwrap();
    let memory = tree
        .discover_boot_memory(HAND_OVER, 0x1000_0000, IMAGE)
        .unwrap();
    let windows = Span::new(IMAGE_WINDOW.start, SEARCH_FLOOR - IMAGE_WINDOW.start).unwrap();
    let touches = |span: Span| {
        span.start < windows.start + windows.size && windows.start < span.start + span.size
    };
    let unbounded = memory.find_available(0x8000, 0x1000, 0, 1 << 39).unwrap();
    assert!(touches(unbounded.unwrap()), "{unbounded:?}");
    for minimum in [0, 0x40_0000, IMAGE_WINDOW.end, SEARCH_FLOOR] {
        let found = find_available(&memory, 0x8000, 0x1000, minimum, 1 << 39).unwrap();
        assert_eq!(
            found,
            Some(Span::new(SEARCH_FLOOR, 0x8000).unwrap()),
            "{minimum:#x}"
        );
        assert!(!touches(found.unwrap()));
    }
    let high = find_available(&memory, 0x1000, 0x1000, 0x1_0000_0000, 1 << 39).unwrap();
    assert_eq!(high, Some(Span::new(0x1_0000_0000, 0x1000).unwrap()));
    assert_eq!(
        find_available(&memory, 0x1000, 0x1000, 0, SEARCH_FLOOR),
        Err(Error::EmptyRegion)
    );
}

#[test]
fn ex3_a_search_starts_above_the_windows_of_the_image_and_the_tree() {
    let bytes = kernel_tree("");
    let tree = Fdt::parse(&bytes).unwrap();
    let memory = tree
        .discover_boot_memory(HAND_OVER, 0x1000_0000, IMAGE)
        .unwrap();
    assert_eq!(
        find_available(&memory, 0x8000, 0x1000, 0, 1 << 39),
        Ok(Some(Span::new(0x1020_0000, 0x8000).unwrap()))
    );
}
