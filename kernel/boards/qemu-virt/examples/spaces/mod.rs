//! What the test images that end processes share: the release of the
//! address space of a process and the reading of `TTBR0_EL1`.
//!
//! Feature: krepi.kernel.user-execution
//!
//! [`release`] takes the steps of the release of the address-space
//! contract in their order: the boot CPU loads the lower kernel set, the
//! allocator gives the release plan, the ASID of the plan is invalidated on
//! the CPU of the plan with `TLBI ASIDE1` and `DSB NSH`, the allocator
//! releases it, and the lower tables of the process are reset, so that a
//! later process can take the ASID and the tables.

use core::arch::asm;

use krepi_arch::el0;
use krepi_arch::mmu::{self, Pool, WriteSteps};
use krepi_kernel::address_space::{AddressSpaceError, Space};
use krepi_kernel::page_tables::KERNEL_TABLES;
use krepi_qemu_virt::root;

use crate::el0::{Boot, CPU, Lower};

/// The diagnostic operation of the test images that ends the process.
pub const EXIT: u64 = 0x800a;

/// The value of `TTBR0_EL1`.
pub fn ttbr0_el1() -> u64 {
    let value: u64;
    // SAFETY: EL1 reads `TTBR0_EL1`; the read touches no memory, the stack
    // or the flags.
    unsafe { asm!("mrs {}, ttbr0_el1", out(reg) value, options(nomem, nostack, preserves_flags)) };
    value
}

/// Releases `space`, whose lower tables are `tables`, as the module states:
/// whether `TTBR0_EL1` holds the root of the lower kernel set with ASID 0
/// after the load, the plan names the ASID of the space and the boot CPU
/// alone, the release succeeds, and the allocator refuses the token of the
/// space afterwards.
///
/// # Panics
///
/// Panics as `root::stop` does when the allocator gives no plan.
///
/// # Safety
///
/// Every exception is masked; the boot CPU is the only CPU that joined the
/// space, and nothing uses its tables after the call but a later creation.
pub unsafe fn release<const N: usize>(
    boot: &mut Boot<N>,
    space: Space,
    tables: *mut Lower,
) -> [bool; 4] {
    // SAFETY: every exception is masked, as the caller states; the root is
    // that of the lower kernel set, whose plans the boot executed, and which
    // maps the code, the data and the stack of the boot CPU.
    unsafe { el0::load_kernel_tables(boot.wired.kernel_base) };
    let unloaded = ttbr0_el1() == boot.wired.kernel_base;
    let plan = boot
        .asids
        .release_plan(&space)
        .unwrap_or_else(|error| root::stop(error));
    let planned = plan.cpus() == 1 << CPU && u64::from(plan.asid()) == space.ttbr0(0) >> 48;
    // SAFETY: every exception is masked, and no CPU holds the root of the
    // space: the boot CPU, the only one that joined it, loaded the lower
    // kernel set above.
    unsafe { el0::invalidate_asid(plan.asid()) };
    let released = boot.asids.release(plan).is_ok();
    let refused = boot.asids.release_plan(&space) == Err(AddressSpaceError::InvalidToken);
    let base = tables.expose_provenance() as u64;
    // SAFETY: no CPU holds the tables and no translation of their ASID is
    // cached any more; their pool is the first field of the static at
    // offset 0, as for their creation, and the reference to them is not used
    // after `apply` executes the plan of the reset.
    let mut pool = unsafe { Pool::<KERNEL_TABLES>::new(base) };
    // SAFETY: as above.
    let reset = unsafe { (*tables).0.reset() };
    mmu::apply(&mut pool, WriteSteps::new(reset));
    [unloaded, planned, released, refused]
}
