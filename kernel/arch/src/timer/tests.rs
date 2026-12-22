//! The host tests of the conversion of a timer deadline in the virtual
//! count into the compare value of the physical timer, from the rule of the
//! scheduler contract: the timer fires once the virtual count has reached
//! the deadline, never before.
//!
//! Feature: krepi.kernel.scheduling

use super::*;

/// The compare value moves the deadline by the difference of the two
/// counts, the offset of the virtual count, either way.
#[test]
fn the_compare_value_moves_the_deadline_by_the_offset() {
    assert_eq!(physical_compare(1_000, 500, 500), 1_000);
    assert_eq!(physical_compare(1_000, 500, 800), 1_300);
    assert_eq!(physical_compare(1_000, 800, 500), 700);
    // The difference wraps: a physical count past 2^64 is ahead by 10.
    assert_eq!(physical_compare(1_000, u64::MAX - 5, 4), 1_010);
    assert_eq!(physical_compare(1_000, 4, u64::MAX - 5), 990);
}

/// A compare value above 2^64 - 1 is 2^64 - 1, and one below 0 is 0, which
/// fires at once.
#[test]
fn the_compare_value_saturates_at_both_ends() {
    assert_eq!(physical_compare(u64::MAX - 1, 0, 2), u64::MAX);
    assert_eq!(physical_compare(u64::MAX, 0, 1 << 62), u64::MAX);
    assert_eq!(physical_compare(3, 10, 2), 0);
    assert_eq!(physical_compare(0, 1 << 62, 0), 0);
}

/// With the physical count read `gap` ticks after the virtual count, the
/// physical timer reaches the compare value when the virtual count is the
/// deadline plus `gap`: never before the deadline, and at most the gap
/// after it, for offsets of either sign that leave the compare value in
/// range.
#[test]
fn the_timer_fires_at_the_deadline_or_at_most_the_gap_after_it() {
    let deadline = 1 << 40;
    for offset in [0_i64, 1, -1, 54_000_000, -62_500_000, 1 << 50, -(1 << 39)] {
        for gap in [0, 1, 7, 1_000] {
            let virtual_count = (1_u64 << 39) + 3;
            let physical_at_read = virtual_count.wrapping_add_signed(offset);
            let compare = physical_compare(deadline, virtual_count, physical_at_read + gap);
            // The virtual count at which the physical count reaches it.
            let fires = compare.wrapping_add_signed(-offset);
            assert_eq!(fires, deadline + gap, "offset {offset}, gap {gap}");
        }
    }
}
