//! The test image of processes at EL0 on QEMU virt: it runs processes of
//! the program `el0-processes` of the EL0 test harness in two slots, each
//! with lower tables, a private allocation and a context of its own,
//! switches between them at calls and at the timer interrupt, and reports
//! each entry from EL0 that its case judges and its own checks of the
//! entries and returns.
//!
//! Feature: krepi.kernel.user-execution
//!
//! The image boots with two private allocations, as the module `el0`
//! states, and creates the supervisor, role 0 with ASID 1, and its partner,
//! role 1 with ASID 2, writing `CASXI_PAGE asid=<n> va=0x<16> pa=0x<16>`
//! for the first page of the RW segment of each. It publishes the code of
//! the RX segment, sets the interrupts up with the timer stopped and enters
//! the supervisor. A call of the harness lets the other process run, if it
//! can, at `REGISTERS`, `YIELD`, `BLOCK` and `RUN`; the timer, which `SPIN`
//! arms, preempts the supervisor for its partner. `COMPLETE` writes `x0`
//! and `x1` of the saved context of the blocked supervisor, and `RUN`
//! creates a process of the role in `x0` in the second slot. For role 11
//! the image unlocks the OS Lock and sets `MDSCR_EL1.SS` before the first
//! return to the process, whose `SPSR` has SS clear, so that the process
//! takes a software step exception before its first instruction, which
//! only a test image can cause; the next entry from EL0 writes back the
//! value of `MDSCR_EL1` that the EL0 controls gave. Each return to EL0 is
//! composed as the module `el0` states, through `Context::validate`, and
//! `set_return_values` writes the results that the image gives a call. The
//! image writes `CASXI_ENTRY vector=<n> ESR=0x<16> ELR=0x<16> FAR=0x<16>
//! class=<class>` for `RECORD`, an `SVC` that is not a call and the timer
//! interrupt, and for a user fault with ` cause=<n> ec=0x<2>
//! address=0x<16>` or ` address=none` added; it ends the faulting process,
//! which never runs again, and returns its record to the supervisor in
//! `x0`, the cause value and the class shifted by 8, and `x1`, the address
//! or 0. `EXIT` ends the calling process. A process ends with the release
//! of its address space in the order of the contract. At `FINISH` the image
//! writes its checks `kernel-stack`, `entry-saved`, `entry-mask`,
//! `return-ttbr0`, `entry-sites`, `preemption`, `faults-ended` and
//! `sentinel`, then `CASXI_RESUMED`. Every other entry is reported as an
//! exception record from the saved context, with `CASXI_HALTED`. On the
//! host the image is an empty program.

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
    use core::arch::{asm, global_asm};

    use crate::el0::{self, Aligned, Boot, Call, EMPTY, Lower};
    use crate::{common, spaces};
    use krepi_arch::exception::Frame;
    use krepi_arch::{cpu, timer};
    use krepi_kernel::address_space::{Access, Cause, Exception, Space, classify};
    use krepi_kernel::context::{Context, USER_PSTATE};
    use krepi_qemu_virt::irq::{self, Interrupt};
    use krepi_qemu_virt::{TIMER_RATE, root, uart};

    /// The diagnostic operations of the harness that the image serves
    /// besides the check and the end, in the order of their numbers from
    /// `0x8003`, `EXIT` being that of the module `spaces`.
    const REGISTERS: u64 = 0x8003;
    const YIELD: u64 = 0x8004;
    const RECORD: u64 = 0x8005;
    const SPIN: u64 = 0x8006;
    const BLOCK: u64 = 0x8007;
    const COMPLETE: u64 = 0x8008;
    const RUN: u64 = 0x8009;
    const SENTINEL: u64 = 0x800b;
    /// What an `SVC` that is not a call gets in `x0`; no status of the ABI.
    const UNSUPPORTED_OPERATION: u64 = u64::MAX;
    /// The first and the last role of a faulting process.
    const FAULTING: [u64; 2] = [2, 14];
    /// The role whose fault is a software step before its first
    /// instruction.
    const STEP_ROLE: u64 = 11;
    /// `DAIF` with every exception masked.
    const MASKED: u64 = 0x3c0;
    /// The value of the kernel sentinel.
    const SENTINEL_VALUE: u64 = 0x5345_4e54_494e_454c;
    /// The registers that the calls of the harness do not set to the
    /// pattern, as bits: `x7` to `x10` at `REGISTERS`, and up to `x13` at
    /// `SPIN` and `x14` at the timer interrupt in the spin.
    const SKIP: [u64; 3] = [0x780, 0x3f80, 0x7f80];

    /// The checks of the image, in the order of their records.
    const CHECKS: [&str; 8] = [
        "kernel-stack",
        "entry-saved",
        "entry-mask",
        "return-ttbr0",
        "entry-sites",
        "preemption",
        "faults-ended",
        "sentinel",
    ];
    const KERNEL_STACK: usize = 0;
    const ENTRY_SAVED: usize = 1;
    const ENTRY_MASK: usize = 2;
    const RETURN_TTBR0: usize = 3;
    const ENTRY_SITES: usize = 4;
    const PREEMPTION: usize = 5;
    const FAULTS_ENDED: usize = 6;
    const SENTINEL_HELD: usize = 7;

    /// The boot bundle that the build gives the image, that of the program
    /// `el0-processes` of the harness.
    const BUNDLE_BYTES: &[u8] = include_bytes!(concat!(env!("OUT_DIR"), "/el0-processes.bundle"));

    /// The boot bundle, in the section `.boot_bundle`, which the link script
    /// puts after the end of the image.
    #[unsafe(link_section = ".boot_bundle")]
    #[used]
    static BUNDLE: Aligned<[u8; BUNDLE_BYTES.len()]> = Aligned(*include_bytes!(concat!(
        env!("OUT_DIR"),
        "/el0-processes.bundle"
    )));

    /// The lower tables of the two slots.
    static mut TABLES: [Lower; 2] = [el0::lower(), el0::lower()];

    /// The saved contexts of the two slots.
    static mut CONTEXTS: [Context; 2] = [EMPTY, EMPTY];

    /// The kernel sentinel, which the lower kernel set maps for EL1 alone.
    #[unsafe(export_name = "krepi_test_sentinel")]
    static mut SENTINEL_WORD: u64 = SENTINEL_VALUE;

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

    /// The value of the kernel sentinel.
    fn sentinel() -> u64 {
        // SAFETY: the sentinel is a static of the image, which EL0 cannot
        // write and the image does not.
        unsafe { (&raw const SENTINEL_WORD).read_volatile() }
    }

    /// The value of the system register `DAIF` or `ISR_EL1`.
    macro_rules! system {
        ($register:literal) => {{
            let value: u64;
            // SAFETY: EL1 reads the register; the read touches no memory,
            // the stack or the flags.
            unsafe {
                asm!(concat!("mrs {}, ", $register), out(reg) value,
                    options(nomem, nostack, preserves_flags))
            };
            value
        }};
    }

    /// The value of `x<register>` of a process of `role` at the calls whose
    /// registers the image checks, as the harness sets it.
    fn pattern(role: u64, register: u64) -> u64 {
        0x5a00_0000_0000_0000 | role << 40 | register << 32 | (0xa500 + register)
    }

    /// The flags `NZCV` of a process of `role` at those calls.
    fn flags(role: u64) -> u64 {
        if role.is_multiple_of(2) {
            0xa000_0000
        } else {
            0x5000_0000
        }
    }

    /// The state of a slot.
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum State {
        /// No process.
        Empty,
        /// A process that can run, or runs.
        Ready,
        /// A process whose call waits for the other process.
        Blocked,
    }

    /// What the image holds between its entries from EL0.
    struct World {
        boot: Boot<2>,
        spaces: [Option<Space>; 2],
        ttbr0: [u64; 2],
        roles: [u64; 2],
        states: [State; 2],
        current: usize,
        /// `x9` to `x13` of the supervisor at `SPIN`, while the timer is
        /// armed.
        spin: Option<[u64; 5]>,
        /// The `ELR` of the timer interrupt, until the preempted process
        /// runs again.
        preempted: Option<u64>,
        interrupts: u64,
        /// The role of the next faulting process.
        next: u64,
        /// The value of `MDSCR_EL1` before the software step of
        /// [`STEP_ROLE`] was armed, until the next entry from EL0.
        stepping: Option<u64>,
        /// The mask of the failed checks of each of [`CHECKS`].
        failures: [u64; 8],
    }

    // The entry from EL0 of the image: `el0_dispatch` with the stack
    // pointer at its entry as a fourth argument.
    global_asm!(
        r#"
        .section .text.el0_dispatch, "ax"
        .global el0_dispatch
        .type el0_dispatch, %function
    el0_dispatch:
        mov x3, sp
        b processes_dispatch
        .size el0_dispatch, . - el0_dispatch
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
        let mut boot = el0::boot::<2>("el0-processes", &BUNDLE.0);
        let mut spaces = [None, None];
        let mut ttbr0 = [0; 2];
        for slot in 0..2 {
            let created = el0::create(&mut boot, tables(slot), slot, context(slot), slot as u64);
            let data = boot
                .plan
                .mappings()
                .iter()
                .find(|m| m.access == Access::ReadWrite);
            let Some(data) = data else {
                panic!("no RW segment")
            };
            let physical =
                root::physical_page(data, 0, boot.wired.bundle.start, boot.private[slot].start());
            uart::print(format_args!(
                "CASXI_PAGE asid={} va={:#018x} pa={physical:#018x}\n",
                created.1 >> 48,
                data.address
            ));
            (spaces[slot], ttbr0[slot]) = (Some(created.0), created.1);
        }
        root::publish_code(&boot.plan, boot.wired.bundle.start, |_, _| {});
        irq::init();
        timer::stop_virtual();
        let world = World {
            boot,
            spaces,
            ttbr0,
            roles: [0, 1],
            states: [State::Ready; 2],
            current: 0,
            spin: None,
            preempted: None,
            interrupts: 0,
            next: FAULTING[0],
            stepping: None,
            failures: [0; 8],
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

    /// The Rust entry of an exception from EL0, which `el0_dispatch` calls
    /// after `__el0_entry` saved the registers of the current process.
    #[unsafe(no_mangle)]
    extern "C" fn processes_dispatch(vector: u64, esr: u64, far: u64, sp: u64) -> ! {
        // SAFETY: the boot set the world before its first return to EL0, and
        // only this entry, with every exception masked, uses it; the
        // reference is not used after the entry returns to EL0.
        let Some(world) = (unsafe { (*state()).as_mut() }) else {
            panic!("no world")
        };
        world.entry(vector, esr, far, sp)
    }

    impl World {
        /// Records a failure of bit `bit` of check `check` unless `held`.
        fn hold(&mut self, check: usize, bit: u64, held: bool) {
            if !held {
                self.failures[check] |= 1 << bit;
            }
        }

        /// Serves an entry from the current process.
        fn entry(&mut self, vector: u64, esr: u64, far: u64, sp: u64) -> ! {
            if let Some(controls) = self.stepping.take() {
                disarm_step(controls);
            }
            let slot = self.current;
            // SAFETY: the entry wrote the context, and no reference to it
            // exists while the CPU runs at EL1.
            let (x, elr) = unsafe { ((*context(slot)).x, (*context(slot)).elr) };
            self.hold(KERNEL_STACK, 0, sp == el0::stack_top());
            self.hold(ENTRY_MASK, 0, system!("daif") == MASKED);
            self.hold(RETURN_TTBR0, 0, spaces::ttbr0_el1() == self.ttbr0[slot]);
            let plan = self.spaces[slot].map(|space| self.boot.asids.release_plan(&space));
            let joined = matches!(plan, Some(Ok(plan)) if plan.cpus() & 1 << el0::CPU != 0);
            self.hold(RETURN_TTBR0, 1, joined);
            self.hold(FAULTS_ENDED, 0, self.states[slot] == State::Ready);
            let role = self.roles[slot];
            let mut bytes = [0; 16];
            match el0::call(vector, esr, &x, &mut bytes) {
                Some(Call::Check(name, mask)) => {
                    el0::report(name, mask);
                    self.resume(slot)
                }
                Some(Call::Finish) => self.finish(),
                Some(Call::Other) => self.operation(slot, x, vector, esr, far),
                None => match classify(vector, esr) {
                    Some((Exception::Svc, None)) => {
                        record(vector, esr, elr, far, None);
                        self.hold(ENTRY_SITES, 1, elr == x[9]);
                        self.set(slot, UNSUPPORTED_OPERATION, x[1]);
                        self.resume(slot)
                    }
                    Some((Exception::Irq, None)) if self.spin.is_some() && slot == 0 => {
                        self.interrupt(x, vector, esr, far)
                    }
                    Some((_, Some(cause))) if role >= FAULTING[0] => {
                        self.fault(slot, x, cause, vector, esr, far)
                    }
                    _ => self.fatal(vector, esr, far),
                },
            }
        }

        /// Serves a diagnostic operation of the process of `slot`.
        fn operation(&mut self, slot: usize, x: [u64; 31], vector: u64, esr: u64, far: u64) -> ! {
            let other = 1 - slot;
            match x[8] {
                REGISTERS => {
                    self.saved(slot, &x, SKIP[0], 0);
                    self.switch(slot)
                }
                YIELD => self.switch(slot),
                RECORD => {
                    // SAFETY: as in `entry`.
                    let elr = unsafe { (*context(slot)).elr };
                    record(vector, esr, elr, far, None);
                    self.hold(ENTRY_SITES, 0, elr == x[9]);
                    self.set(slot, 0, x[1]);
                    self.resume(slot)
                }
                SPIN => {
                    self.saved(slot, &x, SKIP[1], 1);
                    self.spin = Some([x[9], x[10], x[11], x[12], x[13]]);
                    let period = cpu::counter_frequency().div_ceil(TIMER_RATE);
                    timer::arm_virtual(cpu::virtual_counter().wrapping_add(period));
                    self.resume(slot)
                }
                BLOCK => {
                    self.states[slot] = State::Blocked;
                    self.switch(slot)
                }
                COMPLETE => {
                    self.hold(ENTRY_SAVED, 8, self.states[other] == State::Blocked);
                    self.set(other, x[0], x[1]);
                    self.states[other] = State::Ready;
                    self.set(slot, 0, x[1]);
                    self.resume(slot)
                }
                RUN => {
                    let role = x[0];
                    let empty = self.states[1] == State::Empty;
                    self.hold(FAULTS_ENDED, 1, slot == 0 && role == self.next && empty);
                    self.next += 1;
                    self.states[0] = State::Blocked;
                    let (space, ttbr0) =
                        el0::create(&mut self.boot, tables(1), 1, context(1), role);
                    self.hold(FAULTS_ENDED, 4, ttbr0 >> 48 == 2);
                    (self.spaces[1], self.ttbr0[1], self.roles[1]) = (Some(space), ttbr0, role);
                    self.states[1] = State::Ready;
                    if role == STEP_ROLE {
                        self.stepping = Some(arm_step());
                    }
                    self.resume(1)
                }
                spaces::EXIT => {
                    self.end(slot);
                    self.switch(slot)
                }
                SENTINEL => {
                    let address = (&raw const SENTINEL_WORD).addr() as u64;
                    self.set(slot, address, x[1]);
                    self.resume(slot)
                }
                _ => self.fatal(vector, esr, far),
            }
        }

        /// Checks the registers `x` that the entry saved for the process of
        /// `slot` at a call against the pattern of its role, but those of
        /// `skip`, its stack pointer in `x10`, its return address in `x9`
        /// and its flags; the general registers are bit `bit` of
        /// `entry-saved`.
        fn saved(&mut self, slot: usize, x: &[u64; 31], skip: u64, bit: u64) {
            let role = self.roles[slot];
            // SAFETY: as in `entry`.
            let (sp, elr, spsr) = unsafe {
                let saved = context(slot);
                ((*saved).sp, (*saved).elr, (*saved).spsr)
            };
            let mut patterned = (0..31).filter(|n| skip & 1 << n == 0);
            let general = patterned.all(|n| x[n as usize] == pattern(role, n));
            self.hold(ENTRY_SAVED, bit, general && x[7] == 1);
            self.hold(ENTRY_SAVED, 3, sp == x[10]);
            self.hold(ENTRY_SAVED, 4, elr == x[9]);
            self.hold(ENTRY_SAVED, 5, spsr == USER_PSTATE | flags(role));
        }

        /// Serves the timer interrupt that preempts the spinning
        /// supervisor: the partner runs next.
        fn interrupt(&mut self, x: [u64; 31], vector: u64, esr: u64, far: u64) -> ! {
            let taken = irq::handle();
            timer::stop_virtual();
            self.interrupts += 1;
            let spin = self.spin.take().unwrap_or_default();
            // SAFETY: as in `entry`.
            let (sp, elr, spsr) = unsafe {
                let saved = context(0);
                ((*saved).sp, (*saved).elr, (*saved).spsr)
            };
            record(vector, esr, elr, far, None);
            let mut patterned = (0..31).filter(|n| SKIP[2] & 1 << n == 0);
            let general = patterned.all(|n| x[n as usize] == pattern(0, n));
            self.hold(ENTRY_SAVED, 2, general && x[7] == 1 && x[8] == SPIN);
            self.hold(ENTRY_SAVED, 6, x[9..14] == spin[..] && sp == spin[1]);
            self.hold(ENTRY_SAVED, 7, spsr & 0x3ff == USER_PSTATE);
            self.hold(PREEMPTION, 0, taken == Interrupt::Timer);
            self.hold(PREEMPTION, 1, (spin[2]..spin[3]).contains(&elr));
            self.hold(PREEMPTION, 2, self.states[1] == State::Ready);
            self.preempted = Some(elr);
            self.resume(1)
        }

        /// Serves a user fault of `cause` of the faulting process of `slot`:
        /// writes its record, ends the process and returns the record to
        /// the supervisor.
        fn fault(
            &mut self,
            slot: usize,
            x: [u64; 31],
            cause: Cause,
            vector: u64,
            esr: u64,
            far: u64,
        ) -> ! {
            // SAFETY: as in `entry`.
            let elr = unsafe { (*context(slot)).elr };
            let class = esr >> 26 & 0x3f;
            let address = match cause {
                Cause::DataTranslation
                | Cause::DataPermission
                | Cause::InstructionTranslation
                | Cause::InstructionPermission => Some(far),
                Cause::Alignment if class == 0x24 || class == 0x22 => Some(far),
                _ => None,
            };
            record(vector, esr, elr, far, Some((cause, address)));
            let index = self.roles[slot] - FAULTING[0];
            // The process of the step executed no instruction, so its
            // return address is the entry of the program.
            let expected = match self.roles[slot] {
                STEP_ROLE => self.boot.plan.entry(),
                _ => x[9],
            };
            let site = elr == expected && address.is_none_or(|address| address == x[10]);
            self.hold(ENTRY_SITES, 2 + index, site);
            self.hold(SENTINEL_HELD, 0, sentinel() == SENTINEL_VALUE);
            self.end(slot);
            self.set(0, value(cause) | class << 8, address.unwrap_or(0));
            self.states[0] = State::Ready;
            self.resume(0)
        }

        /// Ends the process of `slot`: releases its address space and
        /// empties the slot.
        fn end(&mut self, slot: usize) {
            let Some(space) = self.spaces[slot].take() else {
                panic!("no space")
            };
            // SAFETY: every exception is masked since the entry; the boot CPU
            // is the only CPU, and only a later `RUN` uses the tables.
            let steps = unsafe { spaces::release(&mut self.boot, space, tables(slot)) };
            self.hold(FAULTS_ENDED, 2, steps == [true; 4]);
            self.states[slot] = State::Empty;
        }

        /// Writes `x0` and `x1` of the saved context of `slot` with
        /// `set_return_values`.
        fn set(&mut self, slot: usize, x0: u64, x1: u64) {
            // SAFETY: no reference to the context exists while the CPU runs
            // at EL1.
            let written = unsafe { (*context(slot)).set_return_values(&el0::bounds(), x0, x1) };
            if let Err(error) = written {
                el0::refused(error)
            }
        }

        /// Lets the other process run if it can, else the process of
        /// `slot`.
        fn switch(&mut self, slot: usize) -> ! {
            match (self.states[1 - slot], self.states[slot]) {
                (State::Ready, _) => self.resume(1 - slot),
                (_, State::Ready) => self.resume(slot),
                _ => panic!("no process can run"),
            }
        }

        /// Returns to the process of `slot`. An IRQ pending outside the
        /// spin is taken at EL1 first, and the timer stopped.
        fn resume(&mut self, slot: usize) -> ! {
            if slot == 0
                && let Some(elr) = self.preempted.take()
            {
                // SAFETY: as in `entry`.
                let resumed = unsafe { (*context(0)).elr };
                self.hold(PREEMPTION, 3, resumed == elr);
            }
            if self.spin.is_none() && system!("isr_el1") & 1 << 7 != 0 {
                irq::handle();
                timer::stop_virtual();
            }
            self.hold(ENTRY_MASK, 1, system!("daif") == MASKED);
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

        /// Writes the checks of the image and ends the case.
        fn finish(&mut self) -> ! {
            self.hold(SENTINEL_HELD, 1, sentinel() == SENTINEL_VALUE);
            let preempted = self.interrupts == 1 && self.preempted.is_none();
            self.hold(PREEMPTION, 4, preempted);
            self.hold(FAULTS_ENDED, 3, self.next == FAULTING[1] + 1);
            for (check, name) in CHECKS.iter().enumerate() {
                el0::report(name, self.failures[check]);
            }
            common::finish()
        }

        /// Reports an entry that the image does not serve and halts.
        fn fatal(&mut self, vector: u64, esr: u64, far: u64) -> ! {
            // SAFETY: as in `entry`.
            unsafe { el0::fatal(context(self.current), vector, esr, far) }
        }
    }

    /// Arms a software step of EL0 for the next return to EL0: unlocks the
    /// OS Lock and sets `SS`, bit 0, of `MDSCR_EL1`. The value of
    /// `MDSCR_EL1` before.
    fn arm_step() -> u64 {
        let controls: u64;
        // SAFETY: with the OS Lock unlocked and `MDSCR_EL1.SS` set, a return
        // to EL0 with `SPSR.SS` clear takes a software step exception to
        // EL1 before the first instruction at EL0; `KDE` stays clear, so no
        // debug exception is taken at EL1. `ISB` makes the writes take
        // effect before the return. The asm touches no memory, the stack or
        // the flags.
        unsafe {
            asm!(
                "mrs {controls}, mdscr_el1",
                "orr {armed}, {controls}, #1",
                "msr oslar_el1, xzr",
                "msr mdscr_el1, {armed}",
                "isb",
                controls = out(reg) controls,
                armed = out(reg) _,
                options(nomem, nostack, preserves_flags)
            )
        };
        controls
    }

    /// Writes `controls`, the value before [`arm_step`], back into
    /// `MDSCR_EL1`. The OS Lock stays unlocked, which, with `SS`, `MDE` and
    /// `KDE` clear, enables no debug exception.
    fn disarm_step(controls: u64) {
        // SAFETY: the value is the one that the EL0 controls wrote, with no
        // software step, breakpoint or watchpoint; `ISB` makes it take
        // effect before the next return to EL0. The asm touches no memory,
        // the stack or the flags.
        unsafe {
            asm!(
                "msr mdscr_el1, {}",
                "isb",
                in(reg) controls,
                options(nomem, nostack, preserves_flags)
            )
        };
    }

    /// Writes the record of an entry from EL0, with the cause and the
    /// address of `fault`.
    fn record(vector: u64, esr: u64, elr: u64, far: u64, fault: Option<(Cause, Option<u64>)>) {
        let class = match classify(vector, esr) {
            Some((Exception::Svc, _)) => "svc",
            Some((Exception::DataAbort, _)) => "data-abort",
            Some((Exception::InstructionAbort, _)) => "instruction-abort",
            Some((Exception::PcAlignment, _)) => "pc-alignment",
            Some((Exception::SpAlignment, _)) => "sp-alignment",
            Some((Exception::TrappedAccess, _)) => "trapped-access",
            Some((Exception::Breakpoint, _)) => "breakpoint",
            Some((Exception::Unknown, _)) => "unknown",
            Some((Exception::Other, _)) => "other",
            Some((Exception::Irq, _)) => "irq",
            None => "none",
        };
        uart::print(format_args!(
            "CASXI_ENTRY vector={vector} ESR={esr:#018x} ELR={elr:#018x} FAR={far:#018x} \
             class={class}"
        ));
        if let Some((cause, address)) = fault {
            let ec = esr >> 26 & 0x3f;
            uart::print(format_args!(" cause={} ec={ec:#04x}", value(cause)));
            match address {
                Some(address) => uart::print(format_args!(" address={address:#018x}")),
                None => uart::print(format_args!(" address=none")),
            }
        }
        uart::print(format_args!("\n"));
    }

    /// The value of a cause in the user-fault table of the contract.
    fn value(cause: Cause) -> u64 {
        match cause {
            Cause::DataTranslation => 1,
            Cause::DataPermission => 2,
            Cause::InstructionTranslation => 3,
            Cause::InstructionPermission => 4,
            Cause::Alignment => 5,
            Cause::Undefined => 6,
            Cause::TrappedAccess => 7,
            Cause::Breakpoint => 8,
            Cause::Other => 9,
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
