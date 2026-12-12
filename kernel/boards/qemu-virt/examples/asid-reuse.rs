//! The test image of the reuse of ASIDs on QEMU virt: it creates and ends a
//! process of the program `asid-reuse` of the EL0 test harness 256 times,
//! more than the 255 ASIDs of the address-space contract, with the same
//! lower tables and two private allocations in turn, and compares the
//! rounds in the image.
//!
//! Feature: krepi.kernel.user-execution
//!
//! The image boots with two private allocations, as the module `el0`
//! states, publishes the code of the RX segment and creates the process of
//! round 0. The process of round `r` finds the token `r + 1` in `x0`, reads
//! the value of its file at its data, writes its own and reads it back,
//! reports the self-check `round`, which the image takes without a record,
//! and ends with `EXIT`. The image then releases its address space in the
//! order of the contract and creates the process of the next round, which
//! takes the ASID again with a new token, from the other private
//! allocation. After the last round it writes
//! `CASXI_ROUNDS rounds=<n> asid=<n>`, with the rounds and the ASID of the
//! first, and its checks: `release-order`, the result of each step of each
//! release, which `spaces::release` takes in the order of the contract, and
//! the ASID taken again by the next process with a new token;
//! `fresh-mapping`, each process reported its round and read the value of
//! the file and not that of the process before it; `own-value`, each read
//! back its own value with `TTBR0_EL1` its own at the call; `same-rounds`,
//! each round gave the record of round 0. Then `CASXI_RESUMED`. Every
//! other entry is reported as an exception record from the saved context,
//! with `CASXI_HALTED`. On the host the image is an empty program.

#![cfg_attr(all(target_arch = "aarch64", target_os = "none"), no_std, no_main)]

#[cfg(all(target_arch = "aarch64", target_os = "none"))]
mod common;
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
mod el0;
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
mod memory;
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
mod spaces;

#[cfg(all(target_arch = "aarch64", target_os = "none"))]
mod image {
    use core::arch::global_asm;

    use crate::el0::{self, Aligned, Boot, Call, EMPTY, Lower};
    use crate::{common, spaces};
    use krepi_arch::el0::__el0_return;
    use krepi_arch::exception::Frame;
    use krepi_kernel::address_space::Space;
    use krepi_kernel::context::Context;
    use krepi_qemu_virt::{root, uart};

    /// The rounds of the image.
    const ROUNDS: u64 = 256;

    /// The checks of the image, in the order of their records.
    const CHECKS: [&str; 4] = ["release-order", "fresh-mapping", "own-value", "same-rounds"];
    const RELEASE_ORDER: usize = 0;
    const FRESH_MAPPING: usize = 1;
    const OWN_VALUE: usize = 2;
    const SAME_ROUNDS: usize = 3;

    /// The boot bundle that the build gives the image, that of the program
    /// `asid-reuse` of the harness.
    const BUNDLE_BYTES: &[u8] = include_bytes!(concat!(env!("OUT_DIR"), "/asid-reuse.bundle"));

    /// The boot bundle, in the section `.boot_bundle`, which the link script
    /// puts after the end of the image.
    #[unsafe(link_section = ".boot_bundle")]
    #[used]
    static BUNDLE: Aligned<[u8; BUNDLE_BYTES.len()]> = Aligned(*include_bytes!(concat!(
        env!("OUT_DIR"),
        "/asid-reuse.bundle"
    )));

    /// The lower tables of the process.
    static mut TABLES: Lower = el0::lower();

    /// The saved context of the process.
    static mut CONTEXT: Context = EMPTY;

    /// The state of the image after its boot.
    static mut WORLD: Option<World> = None;

    /// What a round gives: its ASID, the steps of its release and the mask
    /// of its self-check.
    #[derive(Clone, Copy, PartialEq, Eq)]
    struct Record {
        asid: u64,
        steps: [bool; 4],
        mask: u64,
    }

    /// What the image holds between its entries from EL0.
    struct World {
        boot: Boot<2>,
        space: Space,
        ttbr0: u64,
        round: u64,
        mask: u64,
        first: Option<Record>,
        failures: [u64; 4],
    }

    /// The state of the image.
    fn state() -> *mut Option<World> {
        &raw mut WORLD
    }

    /// The saved context of the process.
    fn context() -> *mut Context {
        &raw mut CONTEXT
    }

    // The entry of the image, the cold entry.
    global_asm!(
        r#"
        .section .text.krepi_test, "ax"
        .global krepi_test_entry
        .type krepi_test_entry, %function
    krepi_test_entry:
        b _start
        .size krepi_test_entry, . - krepi_test_entry
        "#
    );

    /// Creates the process of `round` from the private allocation of its
    /// parity.
    fn create<const N: usize>(boot: &mut Boot<N>, round: u64) -> (Space, u64) {
        let private = (round % 2) as usize;
        el0::create(boot, &raw mut TABLES, private, context(), round + 1)
    }

    /// The Rust entry of the image, which `_start` calls once on CPU 0.
    #[unsafe(no_mangle)]
    extern "C" fn kernel_main() -> ! {
        let mut boot = el0::boot::<2>("asid-reuse", &BUNDLE.0);
        let (space, ttbr0) = create(&mut boot, 0);
        root::publish_code(&boot.plan, boot.wired.bundle.start, |_, _| {});
        let world = World {
            boot,
            space,
            ttbr0,
            round: 0,
            mask: u64::MAX,
            first: None,
            failures: [0; 4],
        };
        // SAFETY: only the boot CPU runs, and no reference to the static
        // exists before the first entry from EL0.
        unsafe { *state() = Some(world) };
        // SAFETY: as above.
        let Some(world) = (unsafe { (*state()).as_mut() }) else {
            panic!("no world")
        };
        world.resume()
    }

    /// The Rust entry of an exception from EL0, which `__el0_entry` calls
    /// after it saved the registers of the process into its context.
    #[unsafe(no_mangle)]
    extern "C" fn el0_dispatch(vector: u64, esr: u64, far: u64) -> ! {
        // SAFETY: the boot set the world before its first return to EL0, and
        // only this entry, with every exception masked, uses it; the
        // reference is not used after the entry returns to EL0.
        let Some(world) = (unsafe { (*state()).as_mut() }) else {
            panic!("no world")
        };
        // SAFETY: the entry wrote the context, and no reference to it exists
        // while the CPU runs at EL1.
        let x = unsafe { (*context()).x };
        let mut bytes = [0; 16];
        match el0::call(vector, esr, &x, &mut bytes) {
            Some(Call::Check("round", mask)) => {
                world.mask = mask;
                let own = spaces::ttbr0_el1() == world.ttbr0;
                world.hold(FRESH_MAPPING, mask & 1 == 0);
                world.hold(OWN_VALUE, mask & 2 == 0 && own);
                world.resume()
            }
            Some(Call::Other) if x[8] == spaces::EXIT => world.next(),
            // SAFETY: as above.
            _ => unsafe { el0::fatal(context(), vector, esr, far) },
        }
    }

    impl World {
        /// Records a failure of `check` in the current round unless `held`.
        fn hold(&mut self, check: usize, held: bool) {
            if !held {
                self.failures[check] |= 1 << (self.round % 64);
            }
        }

        /// Ends the process of the round and creates that of the next, or
        /// writes the records of the image after the last.
        fn next(&mut self) -> ! {
            let asid = self.ttbr0 >> 48;
            // SAFETY: every exception is masked since the entry; the boot CPU
            // is the only CPU, and only the next creation uses the tables.
            let steps = unsafe { spaces::release(&mut self.boot, self.space, &raw mut TABLES) };
            let record = Record {
                asid,
                steps,
                mask: self.mask,
            };
            let first = *self.first.get_or_insert(record);
            self.hold(SAME_ROUNDS, record == first);
            self.hold(RELEASE_ORDER, steps == [true; 4]);
            self.hold(FRESH_MAPPING, self.mask != u64::MAX);
            self.round += 1;
            if self.round == ROUNDS {
                uart::print(format_args!(
                    "CASXI_ROUNDS rounds={} asid={}\n",
                    self.round, first.asid
                ));
                for (check, name) in CHECKS.iter().enumerate() {
                    el0::report(name, self.failures[check]);
                }
                common::finish()
            }
            let (space, ttbr0) = create(&mut self.boot, self.round);
            self.hold(RELEASE_ORDER, ttbr0 >> 48 == asid && space != self.space);
            (self.space, self.ttbr0, self.mask) = (space, ttbr0, u64::MAX);
            self.resume()
        }

        /// Returns to the process of the round.
        fn resume(&mut self) -> ! {
            // SAFETY: every exception is masked; the context is a static of
            // the image, aligned to 16 bytes, which the lower kernel set and
            // so the tables of the process map for reads and writes at EL1,
            // and no reference to it is used after the call; `ttbr0` is the
            // value of the address space of the process, whose tables copy
            // the lower kernel set and which the boot CPU joined; the stack
            // top is that of the boot CPU, whose frames the call abandons.
            unsafe { __el0_return(context(), self.ttbr0, el0::stack_top()) }
        }
    }

    /// The exception dispatch of the image: every exception at EL1 is
    /// reported and halts, as in the default image, and fails the case.
    #[unsafe(no_mangle)]
    extern "C" fn exception_dispatch(frame: &mut Frame) {
        uart::report_fatal(frame)
    }
}

#[cfg(not(all(target_arch = "aarch64", target_os = "none")))]
fn main() {}
