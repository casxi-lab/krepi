//! The commit step of `validate`: the four checks of a plan as a whole, with
//! the entry of the child.
//!
//! Feature: krepi.kernel.dispatch
//!
//! Each segment was checked when it was added, so a commit checks only the
//! entry, that there is a segment, and the private pages with the stack.

use super::{Error, Limits, Plan, READ_EXECUTE, writable_pages};

/// The private pages of the image, those of its RW segments and of its initial
/// stack, or the error of the first check that fails.
pub(super) fn check(plan: Option<Plan>, entry: u64, limits: Limits) -> Result<u64, Error> {
    // 1. The entry is a multiple of 4.
    if entry % 4 != 0 {
        return Err(Error::Entry);
    }
    // 2. A creation is staged, and its plan holds a segment.
    let plan = match plan {
        Some(plan) => plan,
        None => return Err(Error::NotStaged),
    };
    if plan.count == 0 {
        return Err(Error::Capacity);
    }
    // 3. The entry lies in an RX segment of the plan.
    if !executable(&plan, entry) {
        return Err(Error::Entry);
    }
    // 4. The private pages are within the limit.
    let pages = writable_pages(&plan) + limits.image_stack_pages as u64;
    if pages > limits.image_private_pages as u64 {
        return Err(Error::PrivatePages);
    }
    Ok(pages)
}

/// Whether `entry` lies in an RX segment of the plan.
fn executable(plan: &Plan, entry: u64) -> bool {
    let mut index = 0;
    while index < plan.count {
        let segment = plan.segments[index];
        let segment_stop = segment.address + segment.memory_bytes;
        if segment.flags == READ_EXECUTE && segment.address <= entry && entry < segment_stop {
            return true;
        }
        index += 1;
    }
    false
}
