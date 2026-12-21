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

/// The bytes of the stack `[bottom, top)` that the image used: from the
/// lowest word that is not zero to the top, or 0 when every word is zero.
pub fn stack_depth(bottom: u64, top: u64) -> u64 {
    let mut word = bottom;
    while word < top {
        let value: u64;
        // SAFETY: `word` is an aligned word of the stack of the image,
        // which the lower kernel set maps `ReadWrite` at its address; the
        // load reads it without a Rust reference and changes nothing, and
        // the CPU takes no exception here.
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
