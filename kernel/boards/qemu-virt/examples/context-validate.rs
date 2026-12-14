//! The test image of the refused contexts on QEMU virt: it runs a
//! supervisor of the program `context-validate` of the EL0 test harness
//! and, in turn, three processes of the program whose saved contexts it
//! changes so that `Context::validate` refuses each at the return, by its
//! program counter, its stack pointer and its PSTATE, and ends their
//! processes by a user fault, then a fourth, the control, whose context it
//! leaves, which runs on.
//!
//! Feature: krepi.kernel.context
//!
//! The image boots with two private allocations, as the module `el0`
//! states, creates the supervisor, role 0 with ASID 1, in the first slot,
//! publishes the code of the RX segment and enters it. Each return to EL0
//! is composed as the composer of the return of the address-space contract
//! composes it, through `Context::validate`: when `validate` refuses the
//! saved context of the thread that is to run, the thread does not return
//! to EL0, and the image ends its process by a user fault of the cause
//! `Other`, whose fault record holds no exception class and no address: it
//! releases the address space of the process in the order of the contract,
//! empties its slot, writes the record into `x0` to `x2` of the supervisor
//! with `set_return_registers`, the cause value 9 and `NONE` for the
//! exception class and the address, and lets the supervisor run. `RUN`
//! creates a process of the role in `x0` in the second slot, the case of
//! that role, and blocks the supervisor until that process ends. At
//! `REFUSE` of the process of a case, the image checks that its saved
//! context passes `validate` and changes one field of it, as `change`
//! states, but leaves the context of the control, then returns to the
//! process. An entry from EL0 from a process after its `REFUSE`, which only
//! a return that restored its context can give, is counted against its
//! case, `EXIT`, which the program makes after `REFUSE`, apart from any
//! other, and ends the process with no fault record, the cause value 0 in
//! `x0` of the supervisor: the control ends so at its `EXIT`. At `FINISH`
//! of the supervisor the image writes the checks of the three refused
//! cases, `refused-pc`, `refused-sp` and `refused-pstate`, and that of the
//! control, `control-exit`, then `CASXI_RESUMED`. A refused context of the
//! supervisor halts the image with a panic. Every other entry is reported
//! as an exception record from the saved context, with `CASXI_HALTED`. On
//! the host the image is an empty program.
//!
//! The check of a refused case holds that the saved context passed
//! `validate` before the change (bit 0); that the return refused it with
//! the error of the case, so that `__el0_return`, which does not return,
//! was not called (bit 1); that the end of the process released its address
//! space with each step of the contract (bit 2); and that after the change
//! the process did not reach `EXIT` (bit 3) and no other entry from EL0 came
//! from it (bit 4), so that it executed no instruction at EL0. The check of
//! the control holds that its saved context passed `validate` at `REFUSE`
//! (bit 0) and the return did not refuse it (bit 1); that the process then
//! reached `EXIT` (bit 2), the trace that bit 3 of the refused cases finds
//! absent, through the same path of the image, and no other entry came from
//! it (bit 3); and that the end released its address space with each step
//! (bit 4).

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
    use krepi_arch::exception::Frame;
    use krepi_kernel::address_space::{EL0_START, Space};
    use krepi_kernel::context::{Context, ContextError};
    use krepi_qemu_virt::{root, uart};

    /// The diagnostic operations of the harness that the image serves
    /// besides the check and the end.
    const RUN: u64 = 0x8009;
    const REFUSE: u64 = 0x800d;
    /// The cause value of `Other` in the table of user faults of the
    /// address-space contract.
    const OTHER: u64 = 9;
    /// What the image returns for a field of a fault record that the record
    /// does not hold.
    const NONE: u64 = u64::MAX;
    /// M[3:0] of PSTATE, and its value for EL1 with `SP_EL1`, EL1h.
    const MODE: u64 = 0xf;
    const EL1H: u64 = 0b0101;

    /// The checks of the refused cases, in the order of the roles 1 to 3,
    /// with the error that `validate` gives for the context that each
    /// changes.
    const CASES: [(&str, ContextError); 3] = [
        ("refused-pc", ContextError::ProgramCounter),
        ("refused-sp", ContextError::StackPointer),
        ("refused-pstate", ContextError::Pstate),
    ];
    /// The case of the control, role 4, whose context the image leaves.
    const CONTROL: usize = 3;

    /// The boot bundle that the build gives the image, that of the program
    /// `context-validate` of the harness.
    const BUNDLE_BYTES: &[u8] =
        include_bytes!(concat!(env!("OUT_DIR"), "/context-validate.bundle"));

    /// The boot bundle, in the section `.boot_bundle`, which the link script
    /// puts after the end of the image.
    #[unsafe(link_section = ".boot_bundle")]
    #[used]
    static BUNDLE: Aligned<[u8; BUNDLE_BYTES.len()]> = Aligned(*include_bytes!(concat!(
        env!("OUT_DIR"),
        "/context-validate.bundle"
    )));

    /// The lower tables of the two slots.
    static mut TABLES: [Lower; 2] = [el0::lower(), el0::lower()];

    /// The saved contexts of the two slots.
    static mut CONTEXTS: [Context; 2] = [EMPTY, EMPTY];

    /// The state of the image after its boot.
    static mut WORLD: Option<World> = None;

    /// The state of the image.
    fn state() -> *mut Option<World> {
        &raw mut WORLD
    }

    /// The lower tables of `slot`.
    fn tables(slot: usize) -> *mut Lower {
        (&raw mut TABLES).cast::<Lower>().wrapping_add(slot)
    }

    /// The saved context of `slot`.
    fn context(slot: usize) -> *mut Context {
        (&raw mut CONTEXTS).cast::<Context>().wrapping_add(slot)
    }

    /// What the image holds between its entries from EL0.
    struct World {
        boot: Boot<2>,
        spaces: [Option<Space>; 2],
        ttbr0: [u64; 2],
        current: usize,
        /// The case of the process of the second slot, from its `RUN` to
        /// its end.
        case: Option<usize>,
        /// Whether the image served the `REFUSE` of that process.
        served: bool,
        /// For each case, the control last: whether the context passed
        /// `validate` at `REFUSE`, the error of its refusal, whether the end
        /// of its process released the address space with each step, and
        /// whether an entry from EL0 came from the process after `REFUSE`,
        /// `EXIT` and any other.
        passed: [bool; 4],
        errors: [Option<ContextError>; 4],
        released: [bool; 4],
        traces: [[bool; 2]; 4],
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

    /// The Rust entry of the image, which `_start` calls once on CPU 0.
    #[unsafe(no_mangle)]
    extern "C" fn kernel_main() -> ! {
        let mut boot = el0::boot::<2>("context-validate", &BUNDLE.0);
        let (space, ttbr0) = el0::create(&mut boot, tables(0), 0, context(0), 0);
        root::publish_code(&boot.plan, boot.wired.bundle.start, |_, _| {});
        let world = World {
            boot,
            spaces: [Some(space), None],
            ttbr0: [ttbr0, 0],
            current: 0,
            case: None,
            served: false,
            passed: [false; 4],
            errors: [None; 4],
            released: [false; 4],
            traces: [[false; 2]; 4],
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
    /// context.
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
        /// Serves an entry from the current process.
        fn entry(&mut self, vector: u64, esr: u64, far: u64) -> ! {
            let slot = self.current;
            // SAFETY: the entry wrote the context, and no reference to it
            // exists while the CPU runs at EL1.
            let x = unsafe { (*context(slot)).x };
            let mut bytes = [0; 16];
            let call = el0::call(vector, esr, &x, &mut bytes);
            if let (1, Some(case), true) = (slot, self.case, self.served) {
                // Only a return that restored the context after `REFUSE` lets
                // the process enter the kernel again: at `EXIT`, the call
                // after `REFUSE`, or at another entry, such as a fault of the
                // changed return address.
                let exited = matches!(call, Some(Call::Other)) && x[8] == spaces::EXIT;
                self.traces[case][usize::from(!exited)] = true;
                self.end(0)
            }
            match (slot, call) {
                (0, Some(Call::Check(name, mask))) => {
                    el0::report(name, mask);
                    self.resume(0)
                }
                (0, Some(Call::Finish)) => self.finish(),
                (0, Some(Call::Other)) if x[8] == RUN => self.run(x[0]),
                (1, Some(Call::Other)) if x[8] == REFUSE => self.change(),
                _ => self.fatal(vector, esr, far),
            }
        }

        /// Creates a process of `role`, the case `role - 1`, in the second
        /// slot and lets it run.
        fn run(&mut self, role: u64) -> ! {
            let case = role.wrapping_sub(1) as usize;
            if case > CONTROL || self.spaces[1].is_some() {
                panic!("no case for the role")
            }
            let (space, ttbr0) = el0::create(&mut self.boot, tables(1), 1, context(1), role);
            (self.spaces[1], self.ttbr0[1]) = (Some(space), ttbr0);
            (self.case, self.served) = (Some(case), false);
            self.resume(1)
        }

        /// Checks that the saved context of the process of the second slot
        /// passes `validate` and changes one field of it by its case: `elr`
        /// to `EL0_START - 4`, a multiple of 4 below the code range; `sp` to
        /// 8 below its value, not a multiple of 16; or M[3:0] of `spsr` to
        /// EL1h; and none for the control. Then returns to the process.
        fn change(&mut self) -> ! {
            let Some(case) = self.case else {
                panic!("no case")
            };
            let saved = context(1);
            // SAFETY: the entry wrote the context, and no reference to it
            // exists while the CPU runs at EL1.
            unsafe {
                self.passed[case] = (*saved).validate(&el0::bounds()).is_ok();
                match case {
                    0 => (*saved).elr = EL0_START - 4,
                    1 => (*saved).sp = (*saved).sp.wrapping_sub(8),
                    2 => (*saved).spsr = ((*saved).spsr & !MODE) | EL1H,
                    _ => {}
                }
            }
            self.served = true;
            self.resume(1)
        }

        /// Returns to the process of `slot` as the module `el0` composes a
        /// return. When `validate` refuses its saved context, which the
        /// return then does not restore, the process of the second slot
        /// ends by a user fault, as [`end`](Self::end) states, and a refused
        /// context of the supervisor halts the image.
        fn resume(&mut self, slot: usize) -> ! {
            self.current = slot;
            // SAFETY: every exception is masked; the context of `slot` is a
            // static of the image, aligned to 16 bytes, which the lower
            // kernel set and so the tables of each process map for reads and
            // writes at EL1, and no reference to it is used after the call;
            // `ttbr0` is the value of the address space of the process,
            // whose tables copy the lower kernel set and which the boot CPU
            // joined.
            let error = unsafe { el0::enter(context(slot), self.ttbr0[slot]) };
            match (slot, self.case) {
                (1, Some(case)) => {
                    self.errors[case] = Some(error);
                    self.end(OTHER)
                }
                _ => el0::refused(error),
            }
        }

        /// Ends the process of the second slot, by a user fault of the cause
        /// `Other` when `cause` is its value, or with no fault record when
        /// it is 0: releases its address space, empties the slot, writes
        /// `cause` and `NONE` for the exception class and the address into
        /// `x0` to `x2` of the supervisor, with `x3` to `x5` 0, and lets the
        /// supervisor run.
        fn end(&mut self, cause: u64) -> ! {
            let (Some(case), Some(space)) = (self.case.take(), self.spaces[1].take()) else {
                panic!("no process to end")
            };
            // SAFETY: every exception is masked since the entry; the boot CPU
            // is the only CPU, and only a later `RUN` uses the tables.
            let steps = unsafe { spaces::release(&mut self.boot, space, tables(1)) };
            self.released[case] = steps == [true; 4];
            self.served = false;
            let record = [cause, NONE, NONE, 0, 0, 0];
            // SAFETY: no reference to the context exists while the CPU runs
            // at EL1.
            let written = unsafe { (*context(0)).set_return_registers(&el0::bounds(), record) };
            if let Err(error) = written {
                el0::refused(error)
            }
            self.resume(0)
        }

        /// Writes the checks of the cases and ends the case.
        fn finish(&mut self) -> ! {
            for (case, (name, error)) in CASES.into_iter().enumerate() {
                let held = [
                    self.passed[case],
                    self.errors[case] == Some(error),
                    self.released[case],
                    !self.traces[case][0],
                    !self.traces[case][1],
                ];
                common::check(name, &held);
            }
            let held = [
                self.passed[CONTROL],
                self.errors[CONTROL].is_none(),
                self.traces[CONTROL][0],
                !self.traces[CONTROL][1],
                self.released[CONTROL],
            ];
            common::check("control-exit", &held);
            common::finish()
        }

        /// Reports an entry that the image does not serve and halts.
        fn fatal(&mut self, vector: u64, esr: u64, far: u64) -> ! {
            // SAFETY: the entry wrote the context, and no other reference to
            // it exists.
            unsafe { el0::fatal(context(self.current), vector, esr, far) }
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
