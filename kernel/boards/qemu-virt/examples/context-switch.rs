//! The test image of the context switch on QEMU virt: it runs two processes
//! of the program `context-switch` of the EL0 test harness, each with lower
//! tables, a private allocation and a saved context of its own, switches
//! between them at the call `YIELD` and at the timer interrupt for 64
//! rounds of each, and then executes an FP/SIMD instruction in its Rust
//! code after an entry from EL0, which traps.
//!
//! Feature: krepi.kernel.context
//!
//! The image boots with two private allocations, as the module `el0`
//! states, and creates both processes with `Context::new` and `x0` 0, so
//! that every register of their first return comes from the initial
//! context. It publishes the code of the RX segment, sets the interrupts up
//! with the timer stopped and enters process 0; process 1 runs first when
//! process 0 yields, with the registers of process 0 on the CPU. `NUMBER`
//! writes the number of the process with `set_return_registers` and a value
//! of no round into the `tpidrro` of its saved context, so that process 1
//! finds at its first instruction whether its restore loaded `TPIDRRO_EL0`.
//! A round of a process ends with `YIELD` when it is even and with the
//! timer interrupt when it is odd: `SPIN` gives in `x0` the address of a
//! branch to itself, in which the process then waits, and arms the timer
//! for one period of [`TIMER_RATE`]; an interrupt at that address moves the
//! saved `elr` past the branch and ends the round, and an interrupt
//! elsewhere arms the timer again. At the end of round `r` of process `p`
//! the image writes the `tpidrro` of the saved context with the value of
//! the formula of the harness for `p` and `r`, which the process compares
//! after the switch back, and lets the other process run if it has not
//! ended. Each return to EL0 is composed as the module `el0` states,
//! through `Context::validate`. The image takes the self-checks
//! `first-clear`, `first-defaults` and `round-compare` of both processes
//! without a record, each process's mask in a byte of its own, and `EXIT`
//! ends the calling process. At every entry from EL0 it checks that
//! `CPACR_EL1.FPEN` is `0b00` and that the entry is not an FP/SIMD trap,
//! exception class `0x07`. After the second process ends, or at such a
//! trap, it writes the three self-checks of the processes and its own,
//! `rounds` and `eager-fp`, and executes `FMOV D0, XZR` at
//! `krepi_test_fp_site`, which traps with the exception class `0x07` and
//! which the exception dispatch reports, with `CASXI_HALTED`. Every other
//! entry is reported as an exception record from the saved context, with
//! `CASXI_HALTED`. On the host the image is an empty program.

#![cfg_attr(all(target_arch = "aarch64", target_os = "none"), no_std, no_main)]

#[cfg(all(target_arch = "aarch64", target_os = "none"))]
mod common;
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
mod el0;
#[cfg(all(target_arch = "aarch64", target_os = "none"))]
mod memory;

#[cfg(all(target_arch = "aarch64", target_os = "none"))]
mod image {
    use core::arch::global_asm;

    use crate::common;
    use crate::el0::{self, Aligned, Call, EMPTY, Lower};
    use krepi_arch::exception::Frame;
    use krepi_arch::{cpu, timer};
    use krepi_kernel::address_space::{Exception, classify};
    use krepi_kernel::context::Context;
    use krepi_qemu_virt::irq::{self, Interrupt};
    use krepi_qemu_virt::{TIMER_RATE, root, uart};

    /// The diagnostic operations of the harness that the image serves
    /// besides the check.
    const YIELD: u64 = 0x8004;
    const SPIN: u64 = 0x8006;
    const EXIT: u64 = 0x800a;
    const NUMBER: u64 = 0x800c;
    /// The rounds of each process.
    const ROUNDS: u64 = 64;
    /// The word of `TPIDRRO_EL0` in the record of a round of the harness.
    const TPIDRRO_WORD: u64 = 34;
    /// The vector of a synchronous exception from EL0.
    const SYNCHRONOUS: u64 = 8;
    /// The exception class of an FP/SIMD access that `CPACR_EL1.FPEN`
    /// traps.
    const FP_TRAP: u64 = 0x07;

    /// The self-checks of the processes, which the image writes for both.
    const PROCESS_CHECKS: [&str; 3] = ["first-clear", "first-defaults", "round-compare"];
    /// The bit of a process's byte of a self-check of the processes that
    /// is set when the process did not report it or reported a mask that
    /// does not fit the byte.
    const UNREPORTED: u64 = 0x80;
    /// The checks of the image, in the order of their records after those
    /// of the processes.
    const CHECKS: [&str; 2] = ["rounds", "eager-fp"];
    const ROUNDS_CHECK: usize = 0;
    const EAGER_FP: usize = 1;

    /// The boot bundle that the build gives the image, that of the program
    /// `context-switch` of the harness.
    const BUNDLE_BYTES: &[u8] = include_bytes!(concat!(env!("OUT_DIR"), "/context-switch.bundle"));

    /// The boot bundle, in the section `.boot_bundle`, which the link script
    /// puts after the end of the image.
    #[unsafe(link_section = ".boot_bundle")]
    #[used]
    static BUNDLE: Aligned<[u8; BUNDLE_BYTES.len()]> = Aligned(*include_bytes!(concat!(
        env!("OUT_DIR"),
        "/context-switch.bundle"
    )));

    /// The lower tables of the two processes.
    static mut TABLES: [Lower; 2] = [el0::lower(), el0::lower()];

    /// The saved contexts of the two processes.
    static mut CONTEXTS: [Context; 2] = [EMPTY, EMPTY];

    /// The state of the image after its boot.
    static mut WORLD: Option<World> = None;

    /// The state of the image.
    fn state() -> *mut Option<World> {
        &raw mut WORLD
    }

    /// The lower tables of process `process`.
    fn tables(process: usize) -> *mut Lower {
        (&raw mut TABLES).cast::<Lower>().wrapping_add(process)
    }

    /// The saved context of process `process`.
    fn context(process: usize) -> *mut Context {
        (&raw mut CONTEXTS).cast::<Context>().wrapping_add(process)
    }

    /// The value of word `item` of round `round` of process `process`, by
    /// the formula of the harness, `round_word` of `krepi-harness`.
    const fn round_word(process: u64, round: u64, item: u64) -> u64 {
        let mixed = (item ^ round << 7 ^ process << 13).wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 28;
        0x5c00_0000_0000_0000
            | (process & 0xf) << 52
            | (round & 0xff) << 44
            | (item & 0xff) << 36
            | mixed
    }

    /// What the image holds between its entries from EL0.
    struct World {
        ttbr0: [u64; 2],
        current: usize,
        ended: [bool; 2],
        /// The process for which the timer is armed, from its `SPIN` to the
        /// interrupt.
        armed: Option<usize>,
        /// The address of the branch to itself in which each process waits
        /// in an odd round, which its `SPIN` gives in `x0`.
        waits: [u64; 2],
        /// The rounds that each process ended, and of them those that ended
        /// with `YIELD` and with the timer interrupt.
        rounds: [u64; 2],
        yields: [u64; 2],
        interrupts: [u64; 2],
        /// The masks of [`PROCESS_CHECKS`], a byte for each process, and
        /// whether each process reported each.
        reported: [[bool; 2]; 3],
        process_failures: [u64; 3],
        /// The mask of the failed checks of each of [`CHECKS`].
        failures: [u64; 2],
    }

    unsafe extern "C" {
        /// Executes `FMOV D0, XZR` at `krepi_test_fp_site` and returns if it
        /// does not trap.
        fn krepi_test_fp();
    }

    // The entry of the image, the cold entry, and the FP/SIMD instruction,
    // written as its encoding because the kernel target has no FP/SIMD
    // registers.
    global_asm!(
        r#"
        .section .text.krepi_test, "ax"
        .global krepi_test_entry
        .type krepi_test_entry, %function
    krepi_test_entry:
        b _start
        .size krepi_test_entry, . - krepi_test_entry

        .global krepi_test_fp
        .type krepi_test_fp, %function
    krepi_test_fp:
        .global krepi_test_fp_site
    krepi_test_fp_site:
        .inst 0x9e6703e0
        ret
        .size krepi_test_fp, . - krepi_test_fp
        "#
    );

    /// The Rust entry of the image, which `_start` calls once on CPU 0.
    #[unsafe(no_mangle)]
    extern "C" fn kernel_main() -> ! {
        let mut boot = el0::boot::<2>("context-switch", &BUNDLE.0);
        let mut ttbr0 = [0; 2];
        for (process, value) in ttbr0.iter_mut().enumerate() {
            let (_, created) =
                el0::create(&mut boot, tables(process), process, context(process), 0);
            *value = created;
        }
        root::publish_code(&boot.plan, boot.wired.bundle.start, |_, _| {});
        irq::init();
        timer::stop_virtual();
        let world = World {
            ttbr0,
            current: 0,
            ended: [false; 2],
            armed: None,
            waits: [0; 2],
            rounds: [0; 2],
            yields: [0; 2],
            interrupts: [0; 2],
            reported: [[false; 2]; 3],
            process_failures: [0; 3],
            failures: [0; 2],
        };
        // SAFETY: only the boot CPU runs, and no reference to the static
        // exists before the first entry from EL0.
        unsafe { *state() = Some(world) };
        // SAFETY: as above.
        let Some(world) = (unsafe { (*state()).as_mut() }) else {
            panic!("no world")
        };
        world.resume(0)
    }

    /// The Rust entry of an exception from EL0, which `__el0_entry` calls
    /// after it saved the registers of the current process into its
    /// context, the FP/SIMD and TLS registers among them.
    #[unsafe(no_mangle)]
    extern "C" fn el0_dispatch(vector: u64, esr: u64, far: u64) -> ! {
        // SAFETY: the boot set the world before its first return to EL0, and
        // only this entry, with every exception masked, uses it; the
        // reference is not used after the entry returns to EL0.
        let Some(world) = (unsafe { (*state()).as_mut() }) else {
            panic!("no world")
        };
        world.entry(vector, esr, far)
    }

    impl World {
        /// Records a failure of bit `bit` of check `check` unless `held`.
        fn hold(&mut self, check: usize, bit: u64, held: bool) {
            if !held {
                self.failures[check] |= 1 << bit;
            }
        }

        /// Serves an entry from the current process.
        fn entry(&mut self, vector: u64, esr: u64, far: u64) -> ! {
            let slot = self.current;
            let trapped = vector == SYNCHRONOUS && esr >> 26 & 0x3f == FP_TRAP;
            self.hold(EAGER_FP, 0, !trapped);
            self.hold(EAGER_FP, 1, cpu::cpacr() >> 20 & 0b11 == 0);
            if trapped {
                self.end()
            }
            // SAFETY: the entry wrote the context, and no reference to it
            // exists while the CPU runs at EL1.
            let x = unsafe { (*context(slot)).x };
            let mut bytes = [0; 16];
            match el0::call(vector, esr, &x, &mut bytes) {
                Some(Call::Check(name, mask)) => {
                    self.take(slot, name, mask);
                    self.resume(slot)
                }
                Some(Call::Other) => self.operation(slot, x[8], x[0], vector, esr, far),
                Some(Call::Finish) => self.fatal(vector, esr, far),
                None => match classify(vector, esr) {
                    Some((Exception::Irq, None)) if self.armed == Some(slot) => {
                        self.interrupt(slot)
                    }
                    _ => self.fatal(vector, esr, far),
                },
            }
        }

        /// Takes the self-check `name` of the process of `slot` with
        /// `mask`, as the module states; writes the record of any other
        /// self-check, which fails the case.
        fn take(&mut self, slot: usize, name: &str, mask: u64) {
            match PROCESS_CHECKS.iter().position(|check| *check == name) {
                Some(check) if !self.reported[check][slot] => {
                    self.reported[check][slot] = true;
                    let byte = if mask < UNREPORTED { mask } else { UNREPORTED };
                    self.process_failures[check] |= byte << (8 * slot);
                }
                _ => el0::report(name, mask),
            }
        }

        /// Serves a diagnostic operation of the process of `slot`, whose
        /// `x0` is `argument`.
        fn operation(
            &mut self,
            slot: usize,
            operation: u64,
            argument: u64,
            vector: u64,
            esr: u64,
            far: u64,
        ) -> ! {
            match operation {
                NUMBER => {
                    let values = [slot as u64, 0, 0, 0, 0, 0];
                    // SAFETY: no reference to the context exists while the
                    // CPU runs at EL1.
                    let written =
                        unsafe { (*context(slot)).set_return_registers(&el0::bounds(), values) };
                    if let Err(error) = written {
                        el0::refused(error)
                    }
                    // A value of no round, so that the first instruction of
                    // the other process tells a restore that leaves it in
                    // `TPIDRRO_EL0`.
                    let value = round_word(slot as u64, ROUNDS, TPIDRRO_WORD);
                    // SAFETY: as above.
                    unsafe { (*context(slot)).tpidrro = value };
                    self.resume(slot)
                }
                YIELD => {
                    self.end_round(slot, false);
                    self.switch(slot)
                }
                SPIN => {
                    let base = 8 * slot as u64;
                    let odd = !self.rounds[slot].is_multiple_of(2) && self.rounds[slot] < ROUNDS;
                    self.hold(ROUNDS_CHECK, base + 2, odd && self.armed.is_none());
                    self.waits[slot] = argument;
                    self.arm(slot);
                    self.resume(slot)
                }
                EXIT => {
                    self.ended[slot] = true;
                    self.switch(slot)
                }
                _ => self.fatal(vector, esr, far),
            }
        }

        /// Arms the timer for one period of [`TIMER_RATE`] for the process
        /// of `slot`.
        fn arm(&mut self, slot: usize) {
            let period = cpu::counter_frequency().div_ceil(TIMER_RATE).max(1);
            timer::arm_virtual(cpu::virtual_counter().wrapping_add(period));
            self.armed = Some(slot);
        }

        /// Serves the timer interrupt of the process of `slot`: at the branch
        /// in which it waits, moves its saved `elr` past the branch and ends
        /// its odd round; anywhere else, before the process reached the
        /// branch, arms the timer again and lets the process go on.
        fn interrupt(&mut self, slot: usize) -> ! {
            let taken = irq::handle();
            timer::stop_virtual();
            self.hold(ROUNDS_CHECK, 8 * slot as u64 + 3, taken == Interrupt::Timer);
            // SAFETY: no reference to the context exists while the CPU runs
            // at EL1.
            let elr = unsafe { (*context(slot)).elr };
            if elr != self.waits[slot] {
                self.arm(slot);
                self.resume(slot)
            }
            // SAFETY: as above; the next instruction lies in the code of the
            // program, so the return still passes `validate`.
            unsafe { (*context(slot)).elr = elr + 4 };
            self.armed = None;
            self.end_round(slot, true);
            self.switch(slot)
        }

        /// Ends the current round of the process of `slot`, by the timer
        /// interrupt or by `YIELD`: writes the `tpidrro` of its saved
        /// context with the value of the formula for the process and the
        /// round.
        fn end_round(&mut self, slot: usize, interrupted: bool) {
            let round = self.rounds[slot];
            let parity = !round.is_multiple_of(2) == interrupted;
            self.hold(ROUNDS_CHECK, 8 * slot as u64 + 2, parity && round < ROUNDS);
            let value = round_word(slot as u64, round, TPIDRRO_WORD);
            // SAFETY: no reference to the context exists while the CPU runs
            // at EL1.
            unsafe { (*context(slot)).tpidrro = value };
            self.rounds[slot] += 1;
            if interrupted {
                self.interrupts[slot] += 1;
            } else {
                self.yields[slot] += 1;
            }
        }

        /// Lets the other process run unless it has ended, else the process
        /// of `slot`; after both have ended, ends the case.
        fn switch(&mut self, slot: usize) -> ! {
            match (self.ended[1 - slot], self.ended[slot]) {
                (false, _) => self.resume(1 - slot),
                (_, false) => self.resume(slot),
                _ => self.end(),
            }
        }

        /// Returns to the process of `slot`, as the module `el0` composes a
        /// return.
        fn resume(&mut self, slot: usize) -> ! {
            self.current = slot;
            // SAFETY: every exception is masked; the context of `slot` is a
            // static of the image, aligned to 16 bytes, which the lower
            // kernel set and so the tables of each process map for reads and
            // writes at EL1, and no reference to it is used after the call;
            // `ttbr0` is the value of the address space of the process,
            // whose tables copy the lower kernel set and which the boot CPU
            // joined.
            el0::refused(unsafe { el0::enter(context(slot), self.ttbr0[slot]) })
        }

        /// Writes the self-checks of the processes and of the image, then
        /// executes the FP/SIMD instruction in the Rust code of this entry
        /// from EL0, whose trap ends the case.
        fn end(&mut self) -> ! {
            for slot in 0..2 {
                let base = 8 * slot as u64;
                self.hold(ROUNDS_CHECK, base, self.yields[slot] == ROUNDS / 2);
                self.hold(ROUNDS_CHECK, base + 1, self.interrupts[slot] == ROUNDS / 2);
                self.hold(ROUNDS_CHECK, base + 4, self.ended[slot]);
                for (check, reported) in self.reported.iter().enumerate() {
                    if !reported[slot] {
                        self.process_failures[check] |= UNREPORTED << base;
                    }
                }
            }
            for (check, name) in PROCESS_CHECKS.iter().enumerate() {
                el0::report(name, self.process_failures[check]);
            }
            for (check, name) in CHECKS.iter().enumerate() {
                el0::report(name, self.failures[check]);
            }
            // SAFETY: when it does not trap, `krepi_test_fp` writes only
            // `d0`, which no code of the image uses, and returns.
            unsafe { krepi_test_fp() };
            common::check("el1-fp-trap", &[false]);
            common::finish()
        }

        /// Reports an entry that the image does not serve and halts.
        fn fatal(&mut self, vector: u64, esr: u64, far: u64) -> ! {
            // SAFETY: the entry wrote the context, and no other reference to
            // it exists.
            unsafe { el0::fatal(context(self.current), vector, esr, far) }
        }
    }

    /// The exception dispatch of the image: every exception at EL1, the
    /// trap of the FP/SIMD instruction among them, is reported and halts,
    /// as in the default image.
    #[unsafe(no_mangle)]
    extern "C" fn exception_dispatch(frame: &mut Frame) {
        uart::report_fatal(frame)
    }
}

#[cfg(not(all(target_arch = "aarch64", target_os = "none")))]
fn main() {}
