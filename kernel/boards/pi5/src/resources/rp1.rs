//! RP1 and the PCIe root complex in front of it in the device tree that the
//! firmware hands over: their binding, the register windows that the
//! bring-up of the link needs, and the shared interrupt line of the link
//! with the windows of a test build that takes an interrupt of a pin.
//!
//! Feature: krepi.platform.pi5-pcie
//!
//! The bindings follow the Linux `brcm,stb-pcie.yaml` and the
//! `bcm2712.dtsi` and `rp1.dtsi` in `arch/arm64/boot/dts/broadcom` of the
//! Raspberry Pi Linux tree. The BCM2712 has several root complexes of one
//! `compatible`, so the module finds RP1 first, through its GPIO
//! controller, and takes the root complex above it. It supports that one,
//! with four lanes, as the board wires it, and refuses every other
//! description: the bring-up writes registers at these addresses. It reads
//! the tree alone; a binding says nothing of the state of the link and is
//! not the authority to access a device.

use krepi_kernel::fdt::{self, Fdt, Node, Span};

use super::binding::{
    cells, expect_bytes, expect_word, expect_words, node_handle, physical_reg, required, resolve,
};
use super::controller::{
    self, enabled_path, flag, has_compatible, phandle, unique_compatible, word,
};
use super::pci::{
    PciSpan, Ranges,
    Space::{Memory32, Memory64},
};
use super::{Error, Resources};

/// The size of a page, 4 KiB.
const PAGE_SIZE: u64 = 0x1000;

/// The properties of a root complex that name a clock, a power domain, a
/// PHY, a supply or a reset delay. The bring-up serves none of them, so it
/// must not start on a root complex that needs one.
const UNSERVED: [&str; 12] = [
    "clocks",
    "clock-names",
    "assigned-clocks",
    "assigned-clock-parents",
    "assigned-clock-rates",
    "power-domains",
    "phys",
    "phy-names",
    "vpcie3v3-supply",
    "vpcie3v3aux-supply",
    "vpcie12v-supply",
    "brcm,tperst-clk-ms",
];

/// RP1 and its root complex in a checked tree: the spans that the tree
/// gives, at their CPU addresses and not rounded to pages. The bring-up of
/// the link uses the root complex, its two resets and the peripherals; the
/// other fields complete the profile that the fdt contract states.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Rp1 {
    /// The registers of the root complex.
    pub controller: Span,
    /// The registers of the resistor calibration of the PCIe PHYs.
    pub rescal: Span,
    /// The registers of the reset controller that holds the bridge reset of
    /// the root complex.
    pub bridge_reset: Span,
    /// The index of the bridge reset in that controller.
    pub bridge_reset_index: u32,
    /// The interrupt IDs of the root complex: its own and that of its MSI
    /// controller.
    pub controller_intids: [u32; 2],
    /// The peripherals of RP1, which answer only once the link is up.
    pub peripheral: Span,
    /// The IO, RIO and PADS windows of the GPIO controller, in the order of
    /// the binding.
    pub gpio: [Span; 3],
    /// The registers of the clocks of RP1.
    pub clocks: Span,
    /// The frequency of the oscillator of RP1 in Hz.
    pub oscillator_hz: u32,
}

impl Resources {
    /// Adds the windows of the PCIe link to RP1 to the devices, in this
    /// order: the registers of the root complex, the page of the resistor
    /// calibration, the page of the bridge reset and the first page of the
    /// peripherals of RP1, its `SYSINFO` registers. `tree` is the tree of
    /// the resources. A tree without the binding of the link, `Rp1`; a
    /// window that the list refuses, `Device`; a failure leaves the devices
    /// unchanged.
    pub fn add_rp1(&mut self, tree: Fdt<'_>) -> Result<Rp1, Error> {
        let (rp1, _) = discover(tree).map_err(Error::Rp1)?;
        let sysinfo = Span {
            size: PAGE_SIZE,
            ..rp1.peripheral
        };
        let mut devices = self.devices;
        for span in [rp1.controller, rp1.rescal, rp1.bridge_reset, sysinfo] {
            devices
                .add(pages(span), &self.memory)
                .map_err(Error::Device)?;
        }
        self.devices = devices;
        Ok(rp1)
    }
}

/// The interrupt line that carries INTA of the link, and the windows of RP1
/// that taking an interrupt of a pin needs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Inta {
    /// The interrupt ID of the line at the GIC-400.
    pub intid: u32,
    /// The parts of the IO, RIO and PADS windows of the GPIO controller that
    /// hold the first bank with its aliases for setting and clearing bits.
    pub gpio: [Span; 3],
    /// The page of the interrupt registers of RP1.
    pub interrupts: Span,
}

impl Resources {
    /// Adds the windows of [`Inta`] to the devices, in the order of its
    /// fields, for the RP1 that [`Resources::add_rp1`] finds in the same
    /// `tree`. A root complex that does not route INTA to INTD to the
    /// shared peripheral interrupts 229 to 232, level high, `Rp1`; a window
    /// that the list refuses, `Device`; a failure leaves the devices
    /// unchanged.
    pub fn add_inta(&mut self, tree: Fdt<'_>) -> Result<Inta, Error> {
        let (rp1, intid) = discover_inta(tree).map_err(Error::Rp1)?;
        let window = |offset, size| Span {
            start: rp1.peripheral.start + offset,
            size,
        };
        let inta = Inta {
            intid,
            gpio: [
                window(0xd_0000, 0x4000),
                window(0xe_0000, 0x4000),
                window(0xf_0000, PAGE_SIZE),
            ],
            interrupts: window(0x10_8000, PAGE_SIZE),
        };
        let mut devices = self.devices;
        for span in inta.gpio.into_iter().chain([inta.interrupts]) {
            devices.add(span, &self.memory).map_err(Error::Device)?;
        }
        self.devices = devices;
        Ok(inta)
    }
}

/// RP1 and the interrupt ID of INTA of the link in `tree`, whose
/// `interrupt-map` must give the four lines of the link to the GIC-400 as the
/// board wires them: the errors of [`discover`], and `UnsupportedCells`,
/// `BadProperty` or `MissingProperty` for another map.
pub(super) fn discover_inta(tree: Fdt<'_>) -> Result<(Rp1, u32), fdt::Error> {
    let (rp1, host) = discover(tree)?;
    let gic = node_handle(tree, unique_compatible(tree, "arm,gic-400")?)?;
    expect_word(host, "#interrupt-cells", 1)?;
    expect_words(required(host, "interrupt-map-mask")?, &[0, 0, 0, 7])?;
    let map = required(host, "interrupt-map")?;
    let (entries, rest) = map.as_chunks::<32>();
    if entries.len() != 4 || !rest.is_empty() {
        return Err(fdt::Error::BadProperty);
    }
    for (entry, line) in entries.iter().zip(0..) {
        expect_words(entry, &[0, 0, 0, line + 1, gic, 0, 229 + line, 4])?;
    }
    Ok((rp1, 32 + 229))
}

/// The pages that `span`, whose end fits in 64 bits, touches.
fn pages(span: Span) -> Span {
    let start = span.start & !(PAGE_SIZE - 1);
    let end = (span.start + span.size).next_multiple_of(PAGE_SIZE);
    Span {
        start,
        size: end - start,
    }
}

/// The binding of the link in `tree`, as [`bind`] gives it: its errors, and a
/// root complex with a property of [`UNSERVED`], `BadProperty`.
pub(super) fn discover(tree: Fdt<'_>) -> Result<(Rp1, Node<'_>), fdt::Error> {
    let (rp1, host) = bind(tree)?;
    if UNSERVED.iter().any(|name| host.property(name).is_some()) {
        return Err(fdt::Error::BadProperty);
    }
    Ok((rp1, host))
}

/// RP1 and the node of its root complex in `tree`, or the error of the
/// first rule that it breaks: those of [`controller::discover`]; one GPIO
/// controller of RP1, enabled with every ancestor; its parent, RP1, and the
/// parent of that, the root complex, with their `compatible`, cells, lanes,
/// domain, link speed, buses and address; and those of [`peripherals`],
/// [`check_interrupts`], [`check_clocks`] and [`resets`]. A missing node or
/// property is `MissingProperty`, a second node `AmbiguousMapping`, other
/// cells `UnsupportedCells`, and another value or a disabled node
/// `BadProperty`.
pub(super) fn bind(tree: Fdt<'_>) -> Result<(Rp1, Node<'_>), fdt::Error> {
    controller::discover(tree)?;
    let gpio = unique_compatible(tree, "raspberrypi,rp1-gpio")?;
    enabled_path(gpio)?;
    let rp1 = gpio.parent().ok_or(fdt::Error::BadTree)?;
    let host = rp1.parent().ok_or(fdt::Error::BadTree)?;
    if !has_compatible(rp1, "simple-bus")?
        || !has_compatible(host, "brcm,bcm2712-pcie")?
        || host.string_property("device_type")? != Some(b"pci")
    {
        return Err(fdt::Error::BadProperty);
    }
    cells(host, 3, 2)?;
    cells(host.parent().ok_or(fdt::Error::BadTree)?, 2, 2)?;
    cells(rp1, 2, 2)?;
    expect_word(host, "num-lanes", 4)?;
    expect_word(host, "linux,pci-domain", 2)?;
    expect_word(host, "max-link-speed", 2)?;
    if let Some(buses) = host.property("bus-range") {
        expect_words(buses, &[0, 255])?;
    }
    let controller = physical_reg(host, 0x10_0012_0000, 0x9310)?;
    let peripheral = peripherals(rp1, host)?;
    // Each window of RP1 lies in its peripherals at the offset that its
    // `reg`, checked below, has from 0xc0_4000_0000.
    let window = |offset, size| Span::new(peripheral.start + offset, size);
    expect_words(
        required(gpio, "reg")?,
        &[
            0xc0, 0x400d0000, 0, 0xc000, 0xc0, 0x400e0000, 0, 0xc000, 0xc0, 0x400f0000, 0, 0xc000,
        ],
    )?;
    let rp1_handle = check_interrupts(tree, gpio, rp1, host)?;
    check_clocks(tree, rp1_handle)?;
    let [rescal, bridge_reset] = resets(tree, host)?;
    let found = Rp1 {
        controller,
        rescal,
        bridge_reset,
        bridge_reset_index: 44,
        // Shared peripheral interrupt n has the interrupt ID 32 + n.
        controller_intids: [32 + 233, 32 + 234],
        peripheral,
        gpio: [
            window(0xd_0000, 0xc000)?,
            window(0xe_0000, 0xc000)?,
            window(0xf_0000, 0xc000)?,
        ],
        clocks: window(0x1_8000, 0x1_0038)?,
        oscillator_hz: 50_000_000,
    };
    Ok((found, host))
}

/// The peripherals of `rp1` as the CPU reaches them through its root
/// complex `host`: the errors of [`Ranges::new`]; windows of the root
/// complex other than 32-bit memory from PCI address 0 at `0x1f_0000_0000`
/// and prefetchable 64-bit memory at `0x1c_0000_0000`; and a `ranges` of
/// RP1 that does not put its `0xc0_4000_0000+0x41_0000` at PCI address 0.
fn peripherals(rp1: Node<'_>, host: Node<'_>) -> Result<Span, fdt::Error> {
    let ranges = Ranges::new(host.property("ranges"))?;
    let mut windows = ranges.windows();
    for (space, start, cpu, size) in [
        (Memory32, 0, 0x1f_0000_0000, 0xffff_fffc),
        (Memory64, 0x4_0000_0000, 0x1c_0000_0000, 0x3_0000_0000),
    ] {
        let window = windows.next().ok_or(fdt::Error::MissingProperty)??;
        let expected = PciSpan {
            space,
            prefetchable: space == Memory64,
            span: Span::new(start, size)?,
        };
        if window.pci != expected || host.translate_reg(window.parent)? != Span::new(cpu, size)? {
            return Err(fdt::Error::BadProperty);
        }
    }
    if windows.next().is_some() {
        return Err(fdt::Error::BadProperty);
    }
    expect_words(
        required(rp1, "ranges")?,
        &[0xc0, 0x4000_0000, 0x0200_0000, 0, 0, 0, 0x41_0000],
    )?;
    let registers = PciSpan {
        space: Memory32,
        prefetchable: false,
        span: Span::new(0, 0x41_0000)?,
    };
    host.translate_reg(ranges.to_parent(registers)?)
}

/// The interrupts of the binding: RP1 is the interrupt controller of its
/// peripherals and the parent of its GPIO controller, whose three banks
/// raise its interrupts 0 to 2, level high; the root complex raises the
/// shared peripheral interrupts 233 and 234 of the GIC-400, level high. An
/// `interrupts-extended`, which would take the place of these, is refused.
/// The result is the `phandle` of RP1, which names no other node.
fn check_interrupts(
    tree: Fdt<'_>,
    gpio: Node<'_>,
    rp1: Node<'_>,
    host: Node<'_>,
) -> Result<u32, fdt::Error> {
    if !flag(gpio, "gpio-controller")?
        || !flag(gpio, "interrupt-controller")?
        || !flag(rp1, "interrupt-controller")?
    {
        return Err(fdt::Error::BadProperty);
    }
    expect_word(gpio, "#gpio-cells", 2)?;
    expect_word(gpio, "#interrupt-cells", 2)?;
    expect_word(rp1, "#interrupt-cells", 2)?;
    expect_words(required(gpio, "interrupts")?, &[0, 4, 1, 4, 2, 4])?;
    let rp1_handle = node_handle(tree, rp1)?;
    expect_word(rp1, "interrupt-parent", rp1_handle)?;
    if gpio.property("interrupt-parent").is_some() {
        expect_word(gpio, "interrupt-parent", rp1_handle)?;
    }
    let gic = unique_compatible(tree, "arm,gic-400")?;
    expect_word(host, "interrupt-parent", node_handle(tree, gic)?)?;
    expect_bytes(host, "interrupt-names", b"pcie\0msi\0")?;
    expect_words(required(host, "interrupts")?, &[0, 233, 4, 0, 234, 4])?;
    if host.property("interrupts-extended").is_some()
        || gpio.property("interrupts-extended").is_some()
    {
        return Err(fdt::Error::BadProperty);
    }
    Ok(rp1_handle)
}

/// The clocks of RP1: one enabled clock controller, a child of the node of
/// the `phandle` `rp1_handle`, that takes a fixed oscillator of 50 MHz.
fn check_clocks(tree: Fdt<'_>, rp1_handle: u32) -> Result<(), fdt::Error> {
    let clocks = unique_compatible(tree, "raspberrypi,rp1-clocks")?;
    enabled_path(clocks)?;
    let parent = clocks.parent().ok_or(fdt::Error::BadProperty)?;
    if phandle(parent)? != Some(rp1_handle) {
        return Err(fdt::Error::BadProperty);
    }
    expect_word(clocks, "#clock-cells", 1)?;
    expect_words(required(clocks, "reg")?, &[0xc0, 0x4001_8000, 0, 0x1_0038])?;
    let oscillator = resolve(tree, word(required(clocks, "clocks")?)?)?;
    if !has_compatible(oscillator, "fixed-clock")? {
        return Err(fdt::Error::BadProperty);
    }
    expect_word(oscillator, "#clock-cells", 0)?;
    expect_word(oscillator, "clock-frequency", 50_000_000)
}

/// The registers of the two resets of the root complex `host`: the resistor
/// calibration, and the reset controller that holds the bridge reset at the
/// index 44.
fn resets(tree: Fdt<'_>, host: Node<'_>) -> Result<[Span; 2], fdt::Error> {
    expect_bytes(host, "reset-names", b"rescal\0bridge\0")?;
    let resets = required(host, "resets")?;
    if resets.len() != 12 {
        return Err(fdt::Error::BadProperty);
    }
    let rescal = resolve(tree, word(&resets[..4])?)?;
    let bridge = resolve(tree, word(&resets[4..8])?)?;
    if !has_compatible(rescal, "brcm,bcm7216-pcie-sata-rescal")?
        || !has_compatible(bridge, "brcm,brcmstb-reset")?
        || word(&resets[8..])? != 44
    {
        return Err(fdt::Error::BadProperty);
    }
    expect_word(rescal, "#reset-cells", 0)?;
    expect_word(bridge, "#reset-cells", 1)?;
    Ok([
        physical_reg(rescal, 0x10_0011_9500, 0x10)?,
        physical_reg(bridge, 0x10_0150_4318, 0x30)?,
    ])
}
