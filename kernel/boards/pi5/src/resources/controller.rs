//! The GIC-400 and the architected timer of the BCM2712 in the device tree
//! that the firmware hands over: the binding of the one interrupt
//! controller and of the timer, and the Non-secure physical timer that the
//! board uses.
//!
//! Feature: krepi.platform.pi5-boot
//!
//! The register order and the interrupt cells follow the Linux
//! `arm,gic.yaml` and `arm,arch_timer.yaml` bindings, and the physical
//! windows and the timer wiring follow Raspberry Pi's
//! `arch/arm64/boot/dts/broadcom/bcm2712.dtsi`. The module reads the tree
//! only through the node access of the fdt component; it does not infer
//! the interrupt controller from the CPU model, enables nothing and
//! accesses no register. Only the four-window layout of the BCM2712, the
//! four timer interrupts and a direct, inherited `interrupt-parent` are
//! supported; any other description is refused.

use krepi_kernel::fdt::{Error, Fdt, MAX_DEPTH, Node, Span, cells_u64};

use crate::handover::HAND_OVER;

/// The trigger of a private peripheral interrupt as the binding describes
/// it, not a configurable polarity of the GIC.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PpiTrigger {
    /// Level-sensitive, active low.
    LevelLow,
}

/// A private peripheral interrupt of the timer.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TimerPpi {
    /// The interrupt ID.
    pub intid: u32,
    /// The CPUs that it is wired to, one bit for each.
    pub cpu_mask: u8,
    /// Its trigger.
    pub trigger: PpiTrigger,
}

/// The interrupt controller and the timer of a checked tree: physical
/// descriptions, not the authority to access their registers.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Interrupts {
    /// The register frame of the distributor.
    pub distributor: Span,
    /// The register frame of the CPU interface.
    pub cpu_interface: Span,
    /// The Non-secure EL1 physical timer.
    pub nonsecure_physical_timer: TimerPpi,
}

/// The four register windows of the GIC-400 of the BCM2712, in the order of
/// the binding: the distributor, the CPU interface, the virtual interface
/// control and the virtual CPU interface.
const GIC_WINDOWS: [Span; 4] = [
    Span {
        start: 0x10_7fff_9000,
        size: 0x1000,
    },
    Span {
        start: 0x10_7fff_a000,
        size: 0x2000,
    },
    Span {
        start: 0x10_7fff_c000,
        size: 0x2000,
    },
    Span {
        start: 0x10_7fff_e000,
        size: 0x2000,
    },
];

// The GIC driver reaches the distributor and the CPU interface at the
// constants of the crate root, and the kernel tables map the windows that
// the tree confirmed: both must name the same frames.
const _: () = assert!(
    GIC_WINDOWS[0].start == crate::GIC_DISTRIBUTOR as u64
        && GIC_WINDOWS[1].start == crate::GIC_CPU as u64
);

/// The one GIC-400 and the Non-secure physical timer of `tree`, or the
/// error of the first rule that it breaks: a `totalsize` above that of the
/// hand-over profile, `LimitExceeded`; a root of other than 2 address and 2
/// size cells, `UnsupportedCells`; a root `compatible` without the Pi 5
/// entries; no or two nodes of `arm,gic-400` or of `arm,armv8-timer`; a
/// disabled node on the path of either; a binding of the controller other
/// than the four windows of the BCM2712; a timer whose parent is not the
/// controller, or a controller `phandle` that two nodes hold,
/// `AmbiguousMapping`; and a timer description other than the four
/// interrupts of the binding.
pub fn discover(tree: Fdt<'_>) -> Result<Interrupts, Error> {
    if tree.total_size() > HAND_OVER.max_blob_size {
        return Err(Error::LimitExceeded);
    }
    let root = tree.find_node("/")?.ok_or(Error::BadTree)?;
    if root.address_cells()? != 2 || root.size_cells()? != 2 {
        return Err(Error::UnsupportedCells);
    }
    check_root(root.property("compatible").ok_or(Error::MissingProperty)?)?;
    let gic = unique_compatible(tree, "arm,gic-400")?;
    let timer = unique_compatible(tree, "arm,armv8-timer")?;
    enabled_path(gic)?;
    enabled_path(timer)?;
    validate_gic(gic)?;
    let gic_phandle = phandle(gic)?.ok_or(Error::MissingProperty)?;
    if interrupt_parent(timer)? != gic_phandle {
        return Err(Error::BadProperty);
    }
    let mut references = 0;
    let mut nodes = tree.nodes();
    while let Some(node) = nodes.next() {
        if phandle(node)? == Some(gic_phandle) {
            references += 1;
        }
    }
    if references != 1 {
        return Err(Error::AmbiguousMapping);
    }
    validate_timer(timer)?;
    Ok(Interrupts {
        distributor: GIC_WINDOWS[0],
        cpu_interface: GIC_WINDOWS[1],
        nonsecure_physical_timer: TimerPpi {
            intid: crate::TIMER_INTID,
            cpu_mask: 0x0f,
            trigger: PpiTrigger::LevelLow,
        },
    })
}

/// Whether the root `compatible` `bytes` holds `raspberrypi,5-model-b` and
/// `brcm,bcm2712`: a value without its last NUL or with an empty entry,
/// `BadProperty`; an entry that is not UTF-8, `BadString`; without either
/// entry, `BadProperty`.
fn check_root(bytes: &[u8]) -> Result<(), Error> {
    let Some((&0, values)) = bytes.split_last() else {
        return Err(Error::BadProperty);
    };
    let mut board = false;
    let mut soc = false;
    for item in values.split(|byte| *byte == 0) {
        let item = core::str::from_utf8(item).map_err(|_| Error::BadString)?;
        if item.is_empty() {
            return Err(Error::BadProperty);
        }
        board |= item == "raspberrypi,5-model-b";
        soc |= item == "brcm,bcm2712";
    }
    if board && soc {
        Ok(())
    } else {
        Err(Error::BadProperty)
    }
}

/// The binding of the controller `gic`: a `compatible` of `arm,gic-400`
/// alone or with one of its two fallbacks, the empty
/// `interrupt-controller`, three interrupt cells, no `cpu-offset`, and the
/// four windows of the BCM2712 after translation, in their order.
fn validate_gic(gic: Node<'_>) -> Result<(), Error> {
    if !matches!(
        gic.property("compatible"),
        Some(
            b"arm,gic-400\0"
                | b"arm,gic-400\0arm,cortex-a15-gic\0"
                | b"arm,gic-400\0arm,cortex-a7-gic\0"
        )
    ) || !flag(gic, "interrupt-controller")?
        || word(
            gic.property("#interrupt-cells")
                .ok_or(Error::MissingProperty)?,
        )? != 3
        || gic.property("cpu-offset").is_some()
    {
        return Err(Error::BadProperty);
    }
    let mut regions = gic.reg()?;
    for expected in GIC_WINDOWS {
        let supplied = regions.next().ok_or(Error::MissingProperty)?;
        if gic.translate_reg(supplied)? != expected {
            return Err(Error::BadProperty);
        }
    }
    if regions.next().is_some() {
        return Err(Error::BadProperty);
    }
    Ok(())
}

/// The binding of the timer `timer`: a `compatible` of `arm,armv8-timer`
/// alone or with `arm,armv7-timer`, no `interrupts-extended`, the
/// `interrupt-names` of the binding if any, and the four interrupts of the
/// binding: PPIs 13, 14, 11 and 10, for the CPU mask `0xf`, level low.
fn validate_timer(timer: Node<'_>) -> Result<(), Error> {
    if !matches!(
        timer.property("compatible"),
        Some(b"arm,armv8-timer\0" | b"arm,armv8-timer\0arm,armv7-timer\0")
    ) || timer.property("interrupts-extended").is_some()
    {
        return Err(Error::BadProperty);
    }
    if let Some(names) = timer.property("interrupt-names")
        && names != b"sec-phys\0phys\0virt\0hyp-phys\0"
    {
        return Err(Error::BadProperty);
    }
    let cells = timer.property("interrupts").ok_or(Error::MissingProperty)?;
    if cells.len() != 4 * 3 * 4 {
        return Err(Error::BadProperty);
    }
    // The binding's order: secure physical, Non-secure physical, virtual and
    // EL2 physical.
    for (entry, ppi) in cells.as_chunks::<12>().0.iter().zip([13, 14, 11, 10]) {
        if word(&entry[..4])? != 1 || word(&entry[4..8])? != ppi || word(&entry[8..])? != 0x0f08 {
            return Err(Error::BadProperty);
        }
    }
    Ok(())
}

/// The one node of `tree` whose `compatible` holds `expected`: none,
/// `MissingProperty`; two, `AmbiguousMapping`.
pub(super) fn unique_compatible<'a>(tree: Fdt<'a>, expected: &str) -> Result<Node<'a>, Error> {
    let mut found = None;
    let mut nodes = tree.nodes();
    while let Some(node) = nodes.next() {
        if has_compatible(node, expected)? {
            if found.is_some() {
                return Err(Error::AmbiguousMapping);
            }
            found = Some(node);
        }
    }
    found.ok_or(Error::MissingProperty)
}

/// Whether the `compatible` of `node` holds `expected`: false without one;
/// a value without its last NUL or with an empty entry, `BadProperty`; an
/// entry that is not UTF-8, `BadString`.
pub(super) fn has_compatible(node: Node<'_>, expected: &str) -> Result<bool, Error> {
    let Some(bytes) = node.property("compatible") else {
        return Ok(false);
    };
    let Some((&0, values)) = bytes.split_last() else {
        return Err(Error::BadProperty);
    };
    let mut matches = false;
    for item in values.split(|byte| *byte == 0) {
        let item = core::str::from_utf8(item).map_err(|_| Error::BadString)?;
        if item.is_empty() {
            return Err(Error::BadProperty);
        }
        matches |= item == expected;
    }
    Ok(matches)
}

/// `node` and each of its ancestors are enabled: a disabled one,
/// `BadProperty`; a path deeper than `MAX_DEPTH`, `LimitExceeded`.
pub(super) fn enabled_path(mut node: Node<'_>) -> Result<(), Error> {
    for _ in 0..MAX_DEPTH {
        if !node.enabled()? {
            return Err(Error::BadProperty);
        }
        match node.parent() {
            Some(parent) => node = parent,
            None => return Ok(()),
        }
    }
    Err(Error::LimitExceeded)
}

/// The `interrupt-parent` of `node`, its own or the nearest ancestor's: an
/// `interrupt-map` or `interrupt-map-mask` on the way, or a `phandle` of 0
/// or `0xffffffff`, `BadProperty`; none up to the root, `MissingProperty`.
pub(super) fn interrupt_parent(mut node: Node<'_>) -> Result<u32, Error> {
    for _ in 0..MAX_DEPTH {
        if node.property("interrupt-map").is_some() || node.property("interrupt-map-mask").is_some()
        {
            return Err(Error::BadProperty);
        }
        if let Some(value) = node.property("interrupt-parent") {
            let value = word(value)?;
            return valid_phandle(value);
        }
        node = node.parent().ok_or(Error::MissingProperty)?;
    }
    Err(Error::LimitExceeded)
}

/// The `phandle` of `node`, from `phandle` or the deprecated
/// `linux,phandle`, which must agree when both are present, or none: two
/// values that differ, or a value of 0 or `0xffffffff`, `BadProperty`.
pub(super) fn phandle(node: Node<'_>) -> Result<Option<u32>, Error> {
    let standard = node.property("phandle").map(word).transpose()?;
    let legacy = node.property("linux,phandle").map(word).transpose()?;
    if let (Some(left), Some(right)) = (standard, legacy)
        && left != right
    {
        return Err(Error::BadProperty);
    }
    standard.or(legacy).map(valid_phandle).transpose()
}

/// `value` as a `phandle`, or `BadProperty` for 0 and `0xffffffff`.
fn valid_phandle(value: u32) -> Result<u32, Error> {
    if value == 0 || value == u32::MAX {
        Err(Error::BadProperty)
    } else {
        Ok(value)
    }
}

/// Whether `node` has the empty property `name`: false without it, and a
/// value that is not empty, `BadProperty`.
pub(super) fn flag(node: Node<'_>, name: &str) -> Result<bool, Error> {
    match node.property(name) {
        None => Ok(false),
        Some([]) => Ok(true),
        Some(_) => Err(Error::BadProperty),
    }
}

/// The one cell of `bytes`: other than 4 bytes, `BadProperty`.
pub(super) fn word(bytes: &[u8]) -> Result<u32, Error> {
    Ok(cells_u64(bytes, 1)? as u32)
}
