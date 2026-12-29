//! The segment step of `validate`: the eleven checks of a segment before the
//! plan takes it.
//!
//! Feature: krepi.kernel.dispatch
//!
//! The checks of the form of the arguments come first, then those of the
//! object state, then those of the quota of the caller, each in the order of
//! the contract. The limits of the segment range are computed in 64 bits from
//! fields of 32, so nothing wraps for any limits.

use super::{
    Error, IMAGE_BASE, Limits, MAX_SEGMENTS, PAGE_SIZE, Plan, READ, READ_EXECUTE, READ_WRITE,
    Segment, units, writable_pages,
};

/// The plan with the segment after those that it holds, or the error of the
/// first check that fails.
pub(super) fn add(plan: Option<Plan>, segment: Segment, limits: Limits) -> Result<Plan, Error> {
    // 1. The segment is not empty and has no more bytes of the file than of
    // memory.
    if segment.memory_bytes == 0 || segment.file_bytes > segment.memory_bytes {
        return Err(Error::Bounds);
    }
    // 2. The address, the offset and the size are multiples of a page.
    if segment.address % PAGE_SIZE != 0
        || segment.offset % PAGE_SIZE != 0
        || segment.memory_bytes % PAGE_SIZE != 0
    {
        return Err(Error::Alignment);
    }
    // 3. Both ends fit 64 bits.
    let memory_stop = match segment.address.checked_add(segment.memory_bytes) {
        Some(stop) => stop,
        None => return Err(Error::Overflow),
    };
    let file_stop = match segment.offset.checked_add(segment.file_bytes) {
        Some(stop) => stop,
        None => return Err(Error::Overflow),
    };
    // 4. The access is R, RX or RW.
    if segment.flags != READ && segment.flags != READ_EXECUTE && segment.flags != READ_WRITE {
        return Err(Error::Permissions);
    }
    // 5. An R or RX segment has as many bytes of the file as of memory.
    if segment.flags != READ_WRITE && segment.file_bytes != segment.memory_bytes {
        return Err(Error::Bounds);
    }
    // 6. The segment lies in the segment range of the image window.
    if !in_segment_range(segment.address, memory_stop, limits) {
        return Err(Error::Bounds);
    }
    // 7. A creation is staged.
    let plan = match plan {
        Some(plan) => plan,
        None => return Err(Error::NotStaged),
    };
    // 8. The bytes of the file lie in the pages of the entry of the image.
    if units(file_stop, PAGE_SIZE) > units(plan.file_bytes, PAGE_SIZE) {
        return Err(Error::Truncated);
    }
    // 9. The segment shares no page with a segment of the plan.
    if overlaps(&plan, segment.address, memory_stop) {
        return Err(Error::Overlap);
    }
    // 10. The plan has room for a segment.
    if plan.count >= limits.image_segments as usize || plan.count >= MAX_SEGMENTS {
        return Err(Error::Capacity);
    }
    // 11. The pages of the RW segments, with this one, are within the limit.
    let next = added(plan, segment);
    if writable_pages(&next) > limits.image_private_pages as u64 {
        return Err(Error::PrivatePages);
    }
    Ok(next)
}

/// Whether `[start, stop)`, which is not empty, lies in the segment range:
/// from `IMAGE_BASE` to the guard, the page below the initial stack at the top
/// of the image window. The guard and the stack are compared with the window
/// before they are taken from it.
fn in_segment_range(start: u64, stop: u64, limits: Limits) -> bool {
    let window = limits.image_window_pages as u64;
    let reserved = limits.image_stack_pages as u64 + 1;
    if window < reserved {
        return false;
    }
    IMAGE_BASE <= start && stop <= IMAGE_BASE + (window - reserved) * PAGE_SIZE
}

/// Whether `[start, stop)` meets the range of a segment of the plan. Every
/// address and size of both is a multiple of a page, so they share a page
/// exactly when their ranges meet.
fn overlaps(plan: &Plan, start: u64, stop: u64) -> bool {
    let mut index = 0;
    while index < plan.count {
        let segment = plan.segments[index];
        let segment_stop = segment.address + segment.memory_bytes;
        if start < segment_stop && segment.address < stop {
            return true;
        }
        index += 1;
    }
    false
}

/// The plan, which has room for it, with the segment after those that it
/// holds.
fn added(plan: Plan, segment: Segment) -> Plan {
    let mut next = plan;
    next.segments[plan.count] = segment;
    next.count = plan.count + 1;
    next
}
