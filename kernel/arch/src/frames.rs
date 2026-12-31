//! The adapter of frame plans: it copies bytes of the boot bundle into a frame
//! of the page pool, or zeroes one, through the direct map.
//!
//! Feature: krepi.kernel.kernel-memory
//! Feature: krepi.kernel.private-memory
//!
//! The rules are those of the contract of the VM component,
//! `docs/domains/memory/vm/contract.md`, in its section Acknowledgement and
//! reclamation. The core gives each change of the bytes of a frame as a plan,
//! and `apply` executes one plan, whole, on the CPU that calls it. The checks
//! that it makes before it writes and the choice of the write are plain code, which
//! the host tests run; `apply` is compiled only for the bare-metal target.

#[cfg(all(target_arch = "aarch64", target_os = "none"))]
use crate::mmu;
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
use core::ptr;

use krepi_kernel::page_tables::{PhysRange, direct_address};
use krepi_kernel::vm::FramePlan;

/// A frame, 4 KiB.
const PAGE_SIZE: u64 = 0x1000;

/// Executes `plan` through the address of its frame in the direct map: copies its
/// bytes from the boot bundle `bundle` to the start of the frame, or zeroes the
/// whole frame. It writes no other byte, of the frame or of another.
///
/// # Panics
///
/// Panics before the first byte is written: with `frame misaligned` when the frame
/// of the plan is not aligned to a page and with `frame unmapped` when it has no
/// address in the direct map; and for a copy, with `frame copy over a page` when
/// the plan has more than 4096 bytes and with `frame copy outside the bundle` when
/// `bundle` does not hold the bytes of the plan.
///
/// # Safety
///
/// The MMU is on with the direct map in `TTBR1_EL1`, which maps the frame of
/// `plan`, a page of RAM, `ReadWrite`. The caller holds the frame in the page
/// ownership table or, at boot, nothing else uses it, so it belongs to no
/// allocation of the Rust program. Nothing else uses it during the call: no Rust
/// reference reaches its bytes, and no mapping of EL0 names it. Any earlier mapping
/// of EL0 is gone, and its translations are invalidated.
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
pub unsafe fn apply(plan: FramePlan, bundle: &[u8]) {
    let copy = |bytes: &[u8], target: u64| {
        // SAFETY: `apply_with` gives what `copy_parts` gave: `target` is the address of
        // the frame in the direct map, which maps the page `ReadWrite`, as the caller
        // vouches; the frame is aligned to a page and the bytes are at most a page, so
        // they stay in it. The source is the slice `bytes` of as many bytes. It shares
        // none with the frame, to which no reference exists. A byte needs no alignment.
        // The frame belongs to no allocation of the Rust program, as the caller vouches,
        // so the pointer needs the provenance of none.
        unsafe {
            ptr::copy_nonoverlapping(
                bytes.as_ptr(),
                ptr::with_exposed_provenance_mut::<u8>(target as usize),
                bytes.len(),
            )
        };
    };
    let zero = |page| {
        // SAFETY: `apply_with` gives the page of `page_parts`: the whole frame and nothing
        // else, aligned to a page and with an address in the direct map, without which
        // `zero_frames` would write nothing and report nothing. The caller vouches for
        // the rest: the direct map maps it `ReadWrite`, the caller holds it, and no
        // reference and no mapping of EL0 reaches its bytes.
        unsafe { mmu::zero_frames(page) };
    };
    apply_with(plan, bundle, copy, zero)
}

/// [`apply`] with its two writes: `copy`, of the bytes to the address of the frame in
/// the direct map, and `zero`, of the page. It calls one of them, once, after the
/// checks of the plan, and panics as `apply` states.
fn apply_with(
    plan: FramePlan,
    bundle: &[u8],
    copy: impl FnOnce(&[u8], u64),
    zero: impl FnOnce(PhysRange),
) {
    match plan {
        FramePlan::Copy {
            source,
            frame,
            bytes,
        } => {
            let (bytes, target) = copy_parts(bundle, source, frame, bytes);
            copy(bytes, target)
        }
        FramePlan::Zero { frame } => zero(page_parts(frame).0),
    }
}

/// The bytes that a copy of `bytes` bytes from the offset `source` of `bundle`
/// reads, and the address of `frame` in the direct map, where it writes them.
/// Panics as `apply` states.
fn copy_parts(bundle: &[u8], source: u64, frame: u64, bytes: u64) -> (&[u8], u64) {
    assert!(bytes <= PAGE_SIZE, "frame copy over a page");
    let (_, target) = page_parts(frame);
    let rest = bundle.get(source as usize..);
    let Some(bytes) = rest.and_then(|rest| rest.get(..bytes as usize)) else {
        panic!("frame copy outside the bundle")
    };
    (bytes, target)
}

/// The page of the frame at the physical address `frame`, whole, and its address in
/// the direct map. Panics as `apply` states for every plan.
fn page_parts(frame: u64) -> (PhysRange, u64) {
    assert!(frame.is_multiple_of(PAGE_SIZE), "frame misaligned");
    if let Ok(page) = PhysRange::new(frame, PAGE_SIZE)
        && let Some(target) = direct_address(page)
    {
        return (page, target);
    }
    panic!("frame unmapped")
}

#[cfg(test)]
mod tests {
    use super::{FramePlan, PAGE_SIZE, apply_with};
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
            let expected = &BUNDLE[source as usize..(source + bytes) as usize];
            let mut copied = false;
            let copy = |read: &[u8], target| {
                assert!(ptr::eq(read, expected), "{source:#x}");
                assert_eq!(target, 0xffff_ff80_0000_0000 | frame);
                copied = true;
            };
            let plan = FramePlan::Copy {
                source,
                frame,
                bytes,
            };
            apply_with(plan, BUNDLE, copy, |_| panic!("a zeroing"));
            assert!(copied, "{source:#x}");
        }
    }

    /// Each copy breaks one rule alone, by the least that breaks it. The message is that
    /// of the check, so it stops before either write.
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
            let (copy, zero) = (|_: &[u8], _| panic!("a copy"), |_| panic!("a zeroing"));
            let plan = FramePlan::Copy {
                source,
                frame,
                bytes,
            };
            let stopped = catch_unwind(|| apply_with(plan, BUNDLE, copy, zero)).unwrap_err();
            let stopped = stopped.downcast::<&str>();
            assert_eq!(*stopped.expect("a static message"), message);
        }
    }

    /// The range to zero is the 4096 bytes of the frame, also of the first and of the
    /// last one that the direct map has, and nothing is copied.
    #[test]
    fn a_zero_plan_covers_its_frame_and_nothing_else() {
        for frame in [0, 0x4000_0000, (1 << 39) - 0x1000] {
            let (mut zeroed, copy) = (None, |_: &[u8], _| panic!("a copy"));
            apply_with(FramePlan::Zero { frame }, &[], copy, |page| {
                zeroed = Some((page.start(), page.size()));
            });
            assert_eq!(zeroed, Some((frame, 4096)));
        }
    }

    /// The message is that of the check, so it stops before either write.
    #[test]
    fn a_zero_plan_of_no_frame_stops_with_a_static_message() {
        for (frame, message) in [
            (0x1001, "frame misaligned"),
            (0x1800, "frame misaligned"),
            (1 << 39, "frame unmapped"),
            (!0xfff, "frame unmapped"),
        ] {
            let (copy, zero) = (|_: &[u8], _| panic!("a copy"), |_| panic!("a zeroing"));
            let plan = FramePlan::Zero { frame };
            let stopped = catch_unwind(|| apply_with(plan, &[], copy, zero)).unwrap_err();
            let stopped = stopped.downcast::<&str>();
            assert_eq!(*stopped.expect("a static message"), message);
        }
    }
}
