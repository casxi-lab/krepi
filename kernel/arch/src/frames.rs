//! The adapter of frame plans: it copies bytes of the boot bundle into a frame
//! of the page pool, through the direct map.
//!
//! Feature: krepi.kernel.kernel-memory
//!
//! The rules are those of the contract of the VM component,
//! `docs/domains/memory/vm/contract.md`, in its section Acknowledgement and
//! reclamation. The core gives each change of the bytes of a frame as a plan,
//! and [`apply`] executes one plan, whole, on the CPU that calls it. The plan
//! that zeroes a frame is planned. The module is compiled only for the
//! bare-metal target.

use core::ptr;

use krepi_kernel::page_tables::{PhysRange, direct_address};
use krepi_kernel::vm::FramePlan;

/// A frame, 4 KiB.
const PAGE_SIZE: u64 = 0x1000;

/// Executes `plan`: copies its bytes from the boot bundle `bundle` to the start
/// of its frame, through the address of the frame in the direct map. It writes
/// no other byte, of the frame or of another.
///
/// # Panics
///
/// Panics with `frame unmapped` when the frame has no address in the direct
/// map, and when `bundle` does not hold the bytes of the plan.
///
/// # Safety
///
/// The MMU is on with the direct map in `TTBR1_EL1`, which maps the frame of
/// `plan`, a page of RAM, `ReadWrite`. Nothing else uses the frame during the
/// call: no Rust reference reaches its bytes, and no mapping of EL0 names it.
/// The plan has at most 4096 bytes.
pub unsafe fn apply(plan: FramePlan, bundle: &[u8]) {
    let FramePlan::Copy {
        source,
        frame,
        bytes,
    } = plan;
    let (start, count) = (source as usize, bytes as usize);
    let bytes = &bundle[start..start + count];
    let page = PhysRange::new(frame, PAGE_SIZE).ok();
    let Some(target) = page.and_then(direct_address) else {
        panic!("frame unmapped")
    };
    // SAFETY: `target` is the address of the frame in the direct map, which maps
    // the page `ReadWrite`, and the bytes, at most a page, stay in it, as the
    // caller vouches. The source is the slice `bytes` of as many bytes. It
    // shares none with the frame, to which no reference exists. A byte needs no
    // alignment. The frame belongs to no allocation of the Rust program, so the
    // pointer needs the provenance of none.
    unsafe {
        ptr::copy_nonoverlapping(
            bytes.as_ptr(),
            ptr::with_exposed_provenance_mut::<u8>(target as usize),
            count,
        )
    };
}
