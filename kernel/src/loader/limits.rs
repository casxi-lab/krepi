//! The step of the limits of `validate`: the six checks of the loading part of
//! the capacity record with the facts of the boot.
//!
//! Feature: krepi.kernel.dispatch

use super::{Boot, Error, Limits, MAX_BUNDLE_PAGES, MAX_SEGMENTS, MAX_WINDOW_PAGES, units};

/// The end of the loading part, bytes 64 to 91 of the capacity record.
const LOADING_PART_END: u64 = 92;

/// The pages that one level 3 table maps, 2 MiB.
const PAGES_PER_TABLE: u64 = 512;

/// The level 2 tables of a child: those of the 1 GiB slots of the image window
/// and of the VM window.
const SLOT_TABLES: u64 = 2;

/// The level 3 tables of the VM window that every child has room for.
const VM_WINDOW_TABLES: u64 = 1;

/// The limits, when every check passes, or the error of the first that fails.
pub(super) fn check(boot: Boot, limits: Limits) -> Result<Limits, Error> {
    // 1. The record holds its loading part.
    if boot.record_bytes < LOADING_PART_END {
        return Err(Error::InvalidConfiguration);
    }
    // 2. Each field is at least 1 and at most its hard limit.
    if !in_range(limits) {
        return Err(Error::InvalidConfiguration);
    }
    // 3. The stack and its guard leave a page of the window to the segments,
    // and the stack is within the private pages of an image.
    if limits.image_stack_pages as u64 + 1 >= limits.image_window_pages as u64
        || limits.image_stack_pages > limits.image_private_pages
    {
        return Err(Error::InvalidConfiguration);
    }
    // 4. The tables of a child fit those that its table pool leaves to EL0.
    if child_tables(limits) > boot.tables {
        return Err(Error::WindowTables);
    }
    // 5. The limit of the root admits its private pages.
    if boot.root_private_pages > limits.root_private_pages as u64 {
        return Err(Error::RootPrivatePages);
    }
    // 6. The boot bundle is within its limits.
    if boot.bundle_pages > limits.bundle_pages as u64
        || boot.bundle_entries > limits.bundle_entries as u64
    {
        return Err(Error::BundleLimits);
    }
    Ok(limits)
}

/// Whether each field is at least 1 and at most its hard limit; the limit of
/// the root has none.
fn in_range(limits: Limits) -> bool {
    within(limits.image_window_pages, MAX_WINDOW_PAGES)
        && within(limits.image_segments, MAX_SEGMENTS as u32)
        && within(limits.image_private_pages, MAX_WINDOW_PAGES)
        && within(limits.image_stack_pages, MAX_WINDOW_PAGES)
        && limits.root_private_pages >= 1
        && within(limits.bundle_pages, MAX_BUNDLE_PAGES)
        && within(limits.bundle_entries, MAX_BUNDLE_PAGES)
}

/// Whether `value` is at least 1 and at most `most`.
fn within(value: u32, most: u32) -> bool {
    1 <= value && value <= most
}

/// The tables of a child that check 4 counts: the two level 2 tables, a level
/// 3 table for each 2 MiB of the image window, and one of the VM window.
fn child_tables(limits: Limits) -> u64 {
    SLOT_TABLES + units(limits.image_window_pages as u64, PAGES_PER_TABLE) + VM_WINDOW_TABLES
}
