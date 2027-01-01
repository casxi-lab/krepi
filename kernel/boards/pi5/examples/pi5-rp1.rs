//! The Raspberry Pi 5 test build of an interrupt of RP1: it takes over from
//! the firmware as the default image does, with the PCIe link to RP1, and
//! takes one interrupt of a pin on the line that all sources of RP1 share.
//!
//! Feature: krepi.platform.pi5-pcie
//!
//! It needs the wire of the bench between GPIO17 and GPIO27, with a resistor
//! in it, and uses no other pin. After the boot record of the default image
//! with its own build-id and `CASXI_TEST image=pi5-rp1`, it runs the
//! hand-over, which brings the link up and maps the windows of the link, of
//! the pins and of the interrupt registers of RP1, and takes one timer
//! interrupt. It opens the window on RP1, takes its interrupts and the pins,
//! and drives GPIO17 high once. The edge of GPIO27 raises source 0 and with
//! it the shared line. The dispatch disables the line at the GIC-400, finds
//! the source by its enable bit, clears the edge, acknowledges the source and
//! ends the interrupt. `CASXI_RP1_IRQ` holds what it found or, when it did
//! not look, the registers as they are after the wait, such as with the count
//! 0 when no interrupt came. The source is stopped, the pins are put back,
//! `CASXI_CHECK name=rp1-sources` says that no source is enabled, the link
//! goes back to its baseline and `CASXI_RESUMED` ends the run. Every failure
//! panics; one while the window is open first writes the failure record of the
//! link, leaves the outputs of both pins off and contains the link, with a
//! record of its own. On the host the build is an empty program.

#![cfg_attr(all(target_arch = "aarch64", target_os = "none"), no_std, no_main)]

#[cfg(all(target_arch = "aarch64", target_os = "none"))]
mod loopback;

#[cfg(all(target_arch = "aarch64", target_os = "none"))]
mod image {
    use core::panic::PanicInfo;
    use core::slice;

    use krepi_arch::console::{PanicLocation, window_ticks};
    use krepi_arch::cpu;
    use krepi_arch::exception::{Frame, IRQ};
    use krepi_kernel::fdt::Span;
    use krepi_pi5::interrupts::{self, GIC};
    use krepi_pi5::pcie::device::{self, Registers};
    use krepi_pi5::pcie::{self, Error, Failure, Opened, Stage};
    use krepi_pi5::resources::{Inta, Rp1};
    use krepi_pi5::rp1_interrupts::{Interrupts, demultiplex};
    use krepi_pi5::self_check::BuildId;
    use krepi_pi5::{BOARD, INTERRUPT_WAIT_MS, SHARED_PRIORITY, TIMER_INTID, handover, uart10};

    use crate::loopback::{self, Loopback};

    /// The bits of `SCTLR_EL1` that must be clear at entry: the MMU (M, bit
    /// 0), the data cache (C, bit 2), the instruction cache (I, bit 12) and
    /// big-endian data accesses at EL1 (EE, bit 25).
    const CLEAR_AT_ENTRY: u64 = (1 << 0) | (1 << 2) | (1 << 12) | (1 << 25);

    /// The interrupt source of the pins 0 to 27.
    const SOURCE: u32 = 0;

    /// The raw status words of the sources, and the pins that interrupt with
    /// the levels of the pins.
    type Found = [[u32; 2]; 2];

    /// The owner of RP1 while its interrupt is expected.
    struct Test {
        intid: u32,
        rp1: Opened<'static, Registers>,
        interrupts: Interrupts,
        /// The IRQs that the dispatch took, also those that were gone when it
        /// acknowledged them.
        irqs: u32,
        /// What [`Test::serve`] found, once the dispatch called it.
        found: Option<Found>,
        /// The result of [`Test::serve`]. The dispatch does not call it for a
        /// line that does not read back disabled.
        served: Result<(), Error>,
    }

    /// The registers, which [`use_rp1`] writes once.
    static mut REGISTERS: Option<Registers> = None;

    /// The test, which [`use_rp1`] uses with IRQs masked and the dispatch
    /// while `interrupts::wait_shared` has them unmasked.
    static mut TEST: Option<Test> = None;

    /// The Rust entry of the build, which `_start` calls once on CPU 0 with
    /// the `x0` of the firmware in `dtb`.
    #[unsafe(no_mangle)]
    extern "C" fn kernel_main(dtb: u64, _level: u64, _control: u64, _start: u64) -> ! {
        uart10::init();
        assert!(cpu::exception_level() == 1, "kernel requires EL1");
        let control = cpu::system_control();
        assert!(control & CLEAR_AT_ENTRY == 0, "MMU/cache must be off");
        uart10::print(format_args!(
            "CASXI_BOOT kernel=krepi board={BOARD} el=1 build={}\n",
            build_id()
        ));
        uart10::print(format_args!("CASXI_TEST image=pi5-rp1\n"));
        let mut link = None;
        // SAFETY: `kernel_main` runs once, on CPU 0 at EL1, with every
        // exception masked and the MMU and the caches off, as checked above,
        // after the cold entry cleared BSS and the stack. `dtb` is the `x0`
        // of the firmware, which its boot protocol sets to the address of the
        // tree that it loaded into RAM, and the firmware wrote the image and
        // the tree to the point of coherency and left no dirty line of them.
        // The firmware writes only the regions that the tree reserves for it,
        // never the image, and `device::start` runs once, with the MMU off,
        // and gives RP1 no way to memory at any time.
        unsafe {
            handover::wire(dtb, |resources, tree| {
                let Some(rp1) = device::start(resources, tree) else {
                    panic!("RP1 link not up")
                };
                let inta = resources.add_inta(tree);
                let Ok(inta) = inta.inspect_err(|error| handover::report("inta", error)) else {
                    panic!("Pi 5 resources rejected")
                };
                link = Some((rp1, inta));
                // UART10 and the GIC-400 come first, which `wire` maps itself.
                let windows = &resources.devices.regions()[3..];
                <[Span; handover::DEVICE_WINDOWS]>::try_from(windows).expect("the windows of RP1")
            })
        };
        // The timer interrupt goes first, so that only the shared line is left.
        assert!(interrupts::init().is_ok(), "interrupt active at GIC setup");
        let timer = interrupts::wait(deadline()).intid;
        assert!(timer == Some(TIMER_INTID), "no timer interrupt");
        let (rp1, inta) = link.expect("the link of the hand-over");
        if use_rp1(rp1, inta).is_err() {
            panic!("RP1 interrupt not delivered")
        }
        uart10::print(format_args!("CASXI_RESUMED\n"));
        cpu::halt()
    }

    /// The count at which a wait for an interrupt ends.
    fn deadline() -> u64 {
        let wait = window_ticks(cpu::counter_frequency(), INTERRUPT_WAIT_MS);
        cpu::physical_counter().wrapping_add(wait)
    }

    /// Takes one interrupt of the pins of RP1 and leaves the link at its
    /// baseline.
    fn use_rp1(link: Rp1, inta: Inta) -> Result<(), Failure> {
        let (intid, slot) = (inta.intid, &raw mut REGISTERS);
        // SAFETY: `link` and `inta` are those that the hand-over found in the
        // tree, whose windows it mapped as Device memory at their addresses,
        // with the caches on. This function runs once, so nothing else refers
        // to `REGISTERS` or uses the registers, but for the one write of
        // `loopback::raise` below, and only with IRQs masked: `Test::serve`
        // runs in the dispatch.
        let registers = unsafe { (*slot).insert(Registers::new(link, inta)) };
        let mut rp1 = pcie::open(registers)?;
        let (interrupts, pins) = match prepare(&mut rp1, intid) {
            Ok(prepared) => prepared,
            Err(error) => return Err(rp1.fail(error, loopback::give_up)),
        };
        let test = Test {
            intid,
            rp1,
            interrupts,
            irqs: 0,
            found: None,
            served: Err(Error::InterruptController),
        };
        // SAFETY: IRQs are masked, and nothing refers to `TEST`.
        unsafe { TEST = Some(test) };
        // GPIO17 goes high with IRQs unmasked, as no source says that the line
        // stays up until it is served.
        // SAFETY: the window is that of the RIO, which the hand-over mapped,
        // `rp1` opened the window of the link, which `prepare` last read up,
        // and only this call drives the pin while the dispatch uses `TEST`.
        let start = || unsafe { loopback::raise(inta.gpio[1]) };
        let count = interrupts::wait_shared(deadline(), start);
        // SAFETY: IRQs are masked again, so the dispatch does not use `TEST`.
        let mut test = unsafe { (&raw mut TEST).replace(None) }.expect("the test");
        match test.finish(count, &pins) {
            Ok(()) => test.rp1.close(),
            Err(error) => Err(test.rp1.fail(error, loopback::give_up)),
        }
    }

    /// Takes the interrupts and the pins of RP1 and enables the source of the
    /// pins and the shared line `intid`.
    fn prepare(
        rp1: &mut Opened<'static, Registers>,
        intid: u32,
    ) -> Result<(Interrupts, Loopback), Error> {
        let refused = |_| Error::InterruptController;
        rp1.enter(Stage::Interrupts)?;
        let mut interrupts = Interrupts::take(rp1)?;
        GIC.configure_spi(intid, SHARED_PRIORITY).map_err(refused)?;
        let pins = Loopback::new(rp1)?;
        pins.listen(rp1)?;
        interrupts.enable(rp1, SOURCE)?;
        GIC.enable_spi(intid).map_err(refused)?;
        Ok((interrupts, pins))
    }

    impl Test {
        /// Keeps what the registers show, finds the source of the interrupt,
        /// clears the edge of the pin and acknowledges the source, in the
        /// dispatch.
        fn serve(&mut self) -> Result<(), Error> {
            let raw = self.interrupts.raw(&mut self.rp1)?;
            let pins = loopback::observe(&mut self.rp1)?;
            self.found = Some([raw, pins]);
            if demultiplex(raw, self.interrupts.enabled()) != 1 << SOURCE {
                return Err(Error::Source);
            }
            loopback::serve(&mut self.rp1, pins)?;
            self.interrupts.acknowledge(&mut self.rp1, SOURCE)
        }

        /// Writes the record of `count` interrupts, stops the source and puts
        /// the pins back.
        fn finish(&mut self, count: u32, pins: &Loopback) -> Result<(), Error> {
            let rp1 = &mut self.rp1;
            // Read again only when the dispatch did not look, so that its
            // failure keeps the register that it read last.
            let [raw, [raised, levels]] = match self.found {
                Some(found) => found,
                None => [self.interrupts.raw(rp1)?, loopback::observe(rp1)?],
            };
            let enabled = self.interrupts.enabled();
            let ([low, high], sources) = (raw, demultiplex(raw, enabled));
            uart10::print(format_args!(
                "CASXI_RP1_IRQ intid={} irqs={} count={count} raw={low:#010x},{high:#010x} \
                 enabled={enabled:#018x} sources={sources:#018x} raised={raised:#010x} \
                 levels={levels:#010x}\n",
                self.intid, self.irqs
            ));
            if count != 1 {
                return Err(Error::Source);
            }
            self.served?;
            pins.ignore(rp1)?;
            self.interrupts.disable(rp1, SOURCE)?;
            pins.restore(rp1)?;
            let drained = GIC.drain_spi(self.intid);
            drained.map_err(|_| Error::InterruptController)?;
            uart10::print(format_args!(
                "CASXI_CHECK name=rp1-sources failures={:#018x}\n",
                self.interrupts.enabled()
            ));
            Ok(())
        }
    }

    /// The GNU build-id of the build, from the note at `__build_id_start`.
    fn build_id() -> BuildId {
        // The link script defines the symbol; only its address is read.
        unsafe extern "C" {
            static __build_id_start: u8;
        }
        // SAFETY: the link script places the 36 bytes of the build-id note at
        // `__build_id_start` in the read-only data of the build, which
        // nothing writes; a byte slice needs no alignment.
        let note = unsafe { slice::from_raw_parts(&raw const __build_id_start, 36) };
        let Some(id) = BuildId::from_note(note) else {
            panic!("build-id note malformed")
        };
        id
    }

    /// The exception dispatch, which the vectors call with every exception
    /// masked: an IRQ is acknowledged and ended, the shared line after
    /// [`Test::serve`]; any other exception is reported and halts.
    #[unsafe(no_mangle)]
    extern "C" fn exception_dispatch(frame: &mut Frame) {
        if frame.vector != IRQ {
            uart10::report_fatal(frame)
        }
        let slot = &raw mut TEST;
        // SAFETY: an IRQ arrives only while `interrupts::wait` or
        // `interrupts::wait_shared` has IRQs unmasked, when `kernel_main` holds
        // no reference to `TEST`, and none nests.
        let test = unsafe { (*slot).as_mut() };
        match test {
            None => interrupts::handle(),
            Some(test) => {
                test.irqs += 1;
                interrupts::handle_shared(test.intid, || test.served = test.serve())
            }
        };
    }

    /// Writes the panic record and halts. Only a static message is written:
    /// the formatting of a dynamic message could run arbitrary code on a
    /// fatal path.
    #[panic_handler]
    fn panic(info: &PanicInfo<'_>) -> ! {
        let location = info.location().map(|location| PanicLocation {
            file: location.file(),
            line: location.line(),
            column: location.column(),
        });
        uart10::report_panic(info.message().as_str(), location);
        cpu::halt()
    }
}

#[cfg(not(all(target_arch = "aarch64", target_os = "none")))]
fn main() {}
