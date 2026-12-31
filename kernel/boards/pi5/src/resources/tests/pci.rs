//! The windows of a PCI host bridge on `ranges` values that each test
//! writes: the vectors `fdt-pci-1` to `-5` of the fdt contract, one test
//! each.
//!
//! Feature: krepi.platform.pi5-pcie

use super::*;
use crate::resources::pci::{MAX_RANGES, PciSpan, Ranges, Space};

/// The bytes of the cells `values`.
pub(super) fn cells(values: &[u32]) -> Vec<u8> {
    values
        .iter()
        .flat_map(|value| value.to_be_bytes())
        .collect()
}

/// The `size` bytes of PCI memory from `start` with the tag `tag`.
fn request(tag: u32, start: u64, size: u64) -> Result<PciSpan, FdtError> {
    PciSpan::decode(&cells(&[tag, (start >> 32) as u32, start as u32]), size)
}

fn span(start: u64, size: u64) -> Span {
    Span { start, size }
}

/// The vector `fdt-pci-1`.
#[test]
fn full_width_cpu_translation_preserves_pci_tags() {
    let bytes = cells(&[
        0x02000000, 0, 0, 0x1f, 0, 0, 0xfffffffc, 0x43000000, 4, 0, 0x1c, 0, 3, 0,
    ]);
    let ranges = Ranges::new(Some(&bytes)).unwrap();
    for (tag, start, size, expected) in [
        (0x02000000, 0xd0000, 0xc000, Ok(span(0x1f000d0000, 0xc000))),
        (0x43000000, 0x400001234, 16, Ok(span(0x1c00001234, 16))),
        (0x03000000, 0xd0000, 4, Err(FdtError::Unmapped)),
        (0x42000000, 0xd0000, 4, Err(FdtError::Unmapped)),
        (0x43000000, 0xd0000, 4, Err(FdtError::Unmapped)),
        (0x02000000, 0xfffffff8, 8, Err(FdtError::Unmapped)),
    ] {
        assert_eq!(
            ranges.to_parent(request(tag, start, size).unwrap()),
            expected,
            "{tag:#x} {start:#x}"
        );
    }
    // A request that no one decoded is checked as well.
    for (span, error) in [
        (span(0xd0000, 0), FdtError::EmptyRegion),
        (span(1 << 32, 4), FdtError::Overflow),
    ] {
        let request = PciSpan {
            space: Space::Memory32,
            prefetchable: false,
            span,
        };
        assert_eq!(ranges.to_parent(request), Err(error));
    }
}

/// The vector `fdt-pci-2`, and the last span of 32-bit memory, which ends
/// at 4 GiB.
#[test]
fn tags_and_width_fail_before_any_translation() {
    for tag in [
        0, 0x01000000, 0x82000000, 0x22000000, 0x02000800, 0x04000000,
    ] {
        assert_eq!(request(tag, 0, 4), Err(FdtError::BadProperty), "{tag:#x}");
    }
    assert_eq!(
        request(0x02000000, 0x1_0000_0000, 1),
        Err(FdtError::Overflow)
    );
    assert_eq!(request(0x03000000, u64::MAX, 1), Err(FdtError::Overflow));
    assert_eq!(request(0x02000000, 0, 0), Err(FdtError::EmptyRegion));
    assert_eq!(PciSpan::decode(&[0; 11], 1), Err(FdtError::BadProperty));
    assert!(request(0x02000000, 0xffff_fff0, 0x10).is_ok());
}

/// The vector `fdt-pci-3`, and a bridge of as many windows as the limit.
#[test]
fn absent_empty_truncated_overflow_and_capacity_ranges_are_rejected() {
    let refused = |bytes: Option<&[u8]>| Ranges::new(bytes).err();
    assert_eq!(refused(None), Some(FdtError::Unmapped));
    assert_eq!(refused(Some(&[])), Some(FdtError::Unmapped));
    assert_eq!(refused(Some(&[0; 27])), Some(FdtError::BadProperty));
    let overflow = cells(&[0x03000000, 0, 0, u32::MAX, u32::MAX, 0, 1]);
    assert_eq!(refused(Some(&overflow)), Some(FdtError::Overflow));
    let many = |count: usize| -> Vec<u8> {
        (0..count as u32)
            .flat_map(|index| cells(&[0x03000000, index, 0, index, 0, 0, 0x1000]))
            .collect()
    };
    assert_eq!(refused(Some(&many(MAX_RANGES))), None);
    assert_eq!(
        refused(Some(&many(MAX_RANGES + 1))),
        Some(FdtError::LimitExceeded)
    );
}

/// The vector `fdt-pci-4`.
#[test]
fn overlapping_parent_or_child_windows_are_never_ambiguous() {
    let first = [0x02000000, 0, 0, 0x1f, 0, 0, 0x1000];
    for second in [
        [0x43000000, 0, 0, 0x20, 0, 0, 0x1000],
        [0x03000000, 1, 0, 0x1f, 0, 0, 0x1000],
    ] {
        let bytes = cells(&[first, second].concat());
        assert_eq!(Ranges::new(Some(&bytes)).err(), Some(FdtError::Overlap));
    }
    let adjacent = [0x02000000, 0, 0x1000, 0x1f, 0x1000, 0, 0x1000];
    let bytes = cells(&[first, adjacent].concat());
    let ranges = Ranges::new(Some(&bytes)).unwrap();
    assert_eq!(
        ranges.to_parent(request(0x02000000, 0xfff, 2).unwrap()),
        Err(FdtError::Unmapped)
    );
    assert_eq!(
        ranges.to_parent(request(0x02000000, 0x1000, 4).unwrap()),
        Ok(span(0x1f00001000, 4))
    );
}

/// The vector `fdt-pci-5`.
#[test]
fn high_parent_and_child_add_only_the_relative_offset() {
    let bytes = cells(&[0x03000000, 0xffff0000, 0, 0xffff1000, 0, 0, 0x1000]);
    let ranges = Ranges::new(Some(&bytes)).unwrap();
    assert_eq!(
        ranges.to_parent(request(0x03000000, 0xffff_0000_0000_0008, 4).unwrap()),
        Ok(span(0xffff_1000_0000_0008, 4))
    );
}
