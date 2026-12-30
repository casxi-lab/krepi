//! The adapter of frame plans: it copies bytes of the boot bundle into a frame
//! of the page pool, through the direct map.
//!
//! Feature: krepi.kernel.kernel-memory
//!
//! The rules are those of the contract of the VM component,
//! `docs/domains/memory/vm/contract.md`, in its section Acknowledgement and
//! reclamation. The core gives each change of the bytes of a frame as a plan,
//! and `apply` executes one plan, whole, on the CPU that calls it. The plan
//! that zeroes a frame is planned. The checks that `apply` makes before it
//! writes are plain code, which the host tests run; `apply` is compiled only
//! for the bare-metal target.

#[cfg(all(target_arch = "aarch64", target_os = "none"))]
use core::ptr;

use krepi_kernel::page_tables::{PhysRange, direct_address};
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
use krepi_kernel::vm::FramePlan;

/// A frame, 4 KiB.
const PAGE_SIZE: u64 = 0x1000;

/// Executes `plan`: copies its bytes from the boot bundle `bundle` to the start
/// of its frame, through the address of the frame in the direct map. It writes
/// no other byte, of the frame or of another.
///
/// # Panics
///
/// Panics before the first byte is written: with `frame copy over a page` when
/// the plan has more than 4096 bytes, with `frame misaligned` when its frame is
/// not aligned to a page, with `frame unmapped` when the frame has no address in
/// the direct map, and with `frame copy outside the bundle` when `bundle` does
/// not hold the bytes of the plan.
///
/// # Safety
///
/// The MMU is on with the direct map in `TTBR1_EL1`, which maps the frame of
/// `plan`, a page of RAM, `ReadWrite`. Nothing else uses the frame during the
/// call: no Rust reference reaches its bytes, and no mapping of EL0 names it.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
pub unsafe fn apply(plan: FramePlan, bundle: &[u8]) {
    let FramePlan::Copy {
        source,
        frame,
        bytes,
    } = plan;
    let (bytes, target) = copy_parts(bundle, source, frame, bytes);
    // SAFETY: `target` is the address of the frame in the direct map, which maps
    // the page `ReadWrite`, as the caller vouches. `copy_parts` has checked that
    // the frame is aligned to a page and that the bytes are at most a page, so
    // they stay in it. The source is the slice `bytes` of as many bytes. It
    // shares none with the frame, to which no reference exists. A byte needs no
    // alignment. The frame belongs to no allocation of the Rust program, so the
    // pointer needs the provenance of none.
    unsafe {
        ptr::copy_nonoverlapping(
            bytes.as_ptr(),
            ptr::with_exposed_provenance_mut::<u8>(target as usize),
            bytes.len(),
        )
    };
}

/// The bytes that a copy of `bytes` bytes from the offset `source` of `bundle`
/// reads, and the address of `frame` in the direct map, where it writes them.
/// Panics as `apply` states.
fn copy_parts(bundle: &[u8], source: u64, frame: u64, bytes: u64) -> (&[u8], u64) {
    assert!(bytes <= PAGE_SIZE, "frame copy over a page");
    assert!(frame.is_multiple_of(PAGE_SIZE), "frame misaligned");
    let page = PhysRange::new(frame, PAGE_SIZE).ok();
    let Some(target) = page.and_then(direct_address) else {
        panic!("frame unmapped")
    };
    let rest = bundle.get(source as usize..);
    let Some(bytes) = rest.and_then(|rest| rest.get(..bytes as usize)) else {
        panic!("frame copy outside the bundle")
    };
    (bytes, target)
}

#[cfg(test)]
mod tests {
    use super::{PAGE_SIZE, copy_parts};
    use std::panic::catch_unwind;
    use std::ptr;

    const BUNDLE: &[u8] = &[0; 0x1800];

    #[test]
    fn a_copy_reads_its_bytes_of_the_bundle_and_writes_through_the_direct_map() {
        for (source, frame, bytes) in [
            (0, 0x4000_0000, PAGE_SIZE),
            (0x800, 0x1000, PAGE_SIZE),
            (0x801, (1 << 39) - PAGE_SIZE, 0xfff),
            (0x1800, 0x1000, 0),
        ] {
            let (read, target) = copy_parts(BUNDLE, source, frame, bytes);
            let expected = &BUNDLE[source as usize..(source + bytes) as usize];
            assert!(ptr::eq(read, expected), "{source:#x}");
            assert_eq!(target, 0xffff_ff80_0000_0000 | frame);
        }
    }

    /// Each copy breaks one rule alone, by the least that breaks it.
    #[test]
    fn a_copy_that_leaves_its_frame_or_the_bundle_stops_with_a_static_message() {
        for (source, frame, bytes, message) in [
            (0, 0x1000, PAGE_SIZE + 1, "frame copy over a page"),
            (0, 0x1001, 1, "frame misaligned"),
            (0, 0x1800, 1, "frame misaligned"),
            (0, 1 << 39, 1, "frame unmapped"),
            (0, !0xfff, 1, "frame unmapped"),
            (0x801, 0x1000, PAGE_SIZE, "frame copy outside the bundle"),
            (0x1801, 0x1000, 0, "frame copy outside the bundle"),
            (u64::MAX, 0x1000, 1, "frame copy outside the bundle"),
        ] {
            let stopped = catch_unwind(|| copy_parts(BUNDLE, source, frame, bytes));
            let stopped = stopped.unwrap_err().downcast::<&str>();
            assert_eq!(*stopped.expect("a static message"), message);
        }
    }
}
