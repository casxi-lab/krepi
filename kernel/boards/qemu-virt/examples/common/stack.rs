//! What the test images that check the depth of their stack share: the
//! bytes of the stack that the image used, which the self-check
//! `stack-depth` bounds.
//!
//! Feature: krepi.platform.qemu-virt-boot
//!
//! The cold entry clears the whole stack, so the lowest word that is not
//! zero marks the deepest point that the image used. Only those test images
//! declare this module, from this file, so its function has a caller in
//! each image that compiles it.

use core::arch::asm;

/// The bytes of the boot stack `[__stack_bottom, __stack_top)` that the
/// image used: from the lowest word that is not zero to the top, or 0 when
/// every word is zero.
pub fn stack_depth() -> u64 {
    // The link script defines these symbols; only their addresses are read.
    unsafe extern "C" {
        static __stack_bottom: u8;
        static __stack_top: u8;
    }
    let top = (&raw const __stack_top).addr() as u64;
    let mut word = (&raw const __stack_bottom).addr() as u64;
    while word < top {
        let value: u64;
        // SAFETY: `word` is an aligned word of the boot stack between the
        // link symbols `__stack_bottom` and `__stack_top`, which the link
        // script aligns to pages and the lower kernel set maps `ReadWrite`
        // at its address; the load reads it without a Rust reference and
        // changes nothing, and the CPU takes no exception here.
        unsafe {
            asm!(
                "ldr {value}, [{word}]",
                value = out(reg) value,
                word = in(reg) word,
                options(nostack, readonly, preserves_flags)
            )
        };
        if value != 0 {
            return top - word;
        }
        word += 8;
    }
    0
}
