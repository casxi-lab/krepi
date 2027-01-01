//! The binding of RP1 and of its PCIe root complex on a tree of which each
//! test changes one property, and the windows of the link in the list of
//! devices: the vectors `fdt-pi5-rp1-1` to `-6`,
//! `fdt-pi5-rp1-resources-1` and `-2` and `fdt-pi5-rp1-firmware-1` of the
//! fdt contract. The last is ignored; it reads its files from the directory
//! that an environment variable names.
//!
//! Feature: krepi.platform.pi5-pcie

use super::pci::cells;
use super::*;
use crate::resources::Rp1;
use crate::resources::rp1::{bind, discover as discover_tree, discover_inta};

mod fixture;
use fixture::{Fixture, INTERRUPT_MAP};

const fn span(start: u64, size: u64) -> Span {
    Span { start, size }
}

/// The RP1 profile that the contract states.
const EXPECTED: Rp1 = Rp1 {
    controller: span(0x1000120000, 0x9310),
    rescal: span(0x1000119500, 0x10),
    bridge_reset: span(0x1001504318, 0x30),
    bridge_reset_index: 44,
    controller_intids: [265, 266],
    peripheral: span(0x1f00000000, 0x410000),
    gpio: [
        span(0x1f000d0000, 0xc000),
        span(0x1f000e0000, 0xc000),
        span(0x1f000f0000, 0xc000),
    ],
    clocks: span(0x1f00018000, 0x10038),
    oscillator_hz: 50_000_000,
};

/// The windows of the resources with the link: UART10, the GIC-400, the
/// root complex, the resistor calibration, the bridge reset and `SYSINFO`.
const LINK_WINDOWS: [Span; 7] = [
    span(0x107d001000, 0x1000),
    span(0x107fff9000, 0x1000),
    span(0x107fffa000, 0x2000),
    span(0x1000120000, 0xa000),
    span(0x1000119000, 0x1000),
    span(0x1001504000, 0x1000),
    span(0x1f00000000, 0x1000),
];

/// What a test build of the board adds to them: the part of the IO, RIO and
/// PADS windows that it uses, and the page of the interrupt registers of
/// RP1.
const TEST_WINDOWS: [Span; 4] = [
    span(0x1f000d0000, 0x4000),
    span(0x1f000e0000, 0x4000),
    span(0x1f000f0000, 0x1000),
    span(0x1f00108000, 0x1000),
];

/// The properties of the root complex that give its lines INTA to INTD.
const MAP_PROPERTIES: [&str; 3] = ["#interrupt-cells", "interrupt-map-mask", "interrupt-map"];

fn discover(fixture: Fixture) -> Result<Rp1, FdtError> {
    discover_tree(Fdt::parse(&fixture.finish()).unwrap()).map(|(rp1, _)| rp1)
}

/// The result of the tree whose `node` has the property `name` with
/// `value`.
fn changed(node: &str, name: &'static str, value: &[u8]) -> Result<Rp1, FdtError> {
    let mut fixture = Fixture::new();
    fixture.set(node, name, value);
    discover(fixture)
}

/// The result of the tree whose `node` lacks the property `name`.
fn removed(node: &str, name: &str) -> Result<Rp1, FdtError> {
    let mut fixture = Fixture::new();
    fixture.remove(node, name);
    discover(fixture)
}

/// The vector `fdt-pi5-rp1-1`.
#[test]
fn resolves_internal_x4_host_and_full_width_peripherals() {
    assert_eq!(discover(Fixture::new()), Ok(EXPECTED));
}

/// The vector `fdt-pi5-rp1-2`.
#[test]
fn rejects_external_host_and_unsupported_encodings() {
    for (node, property, value) in [
        ("pcie", "reg", &[0x10, 0x110000, 0, 0x9310][..]),
        ("pcie", "num-lanes", &[1]),
        ("pcie", "linux,pci-domain", &[1]),
        ("pcie", "#address-cells", &[2]),
        ("axi", "#size-cells", &[1]),
        ("pcie", "bus-range", &[1, 255]),
        ("pcie", "interrupts-extended", &[6, 0, 233, 4]),
        ("gpio", "interrupts-extended", &[2, 0, 4]),
        ("timer", "interrupts", &[1, 13, 0xf08]),
        (
            "rp1",
            "ranges",
            &[0xc0, 0x40000000, 0x43000000, 0, 0, 0, 0x410000],
        ),
        ("gpio", "reg", &[0xc0, 0x40410000, 0, 4]),
        ("gpio", "interrupts", &[0, 1, 1, 4, 2, 4]),
        ("gpio", "interrupt-parent", &[6]),
        ("clock", "clock-frequency", &[25_000_000]),
        ("pcie", "resets", &[4, 5, 43]),
        ("pcie", "resets", &[4, 5]),
        ("rp1", "interrupt-parent", &[0]),
        ("clocks", "clocks", &[99]),
    ] {
        let error = match property {
            "#address-cells" | "#size-cells" => FdtError::UnsupportedCells,
            "clocks" => FdtError::MissingProperty,
            _ => FdtError::BadProperty,
        };
        assert_eq!(
            changed(node, property, &cells(value)),
            Err(error),
            "{node}/{property}"
        );
    }
}

/// The vector `fdt-pi5-rp1-3`, and a node that shares the `phandle` of the
/// oscillator.
#[test]
fn rejects_disabled_ancestors_providers_and_duplicate_phandles() {
    for node in [
        "", "axi", "pcie", "rp1", "gpio", "clocks", "clock", "rescal", "reset",
    ] {
        assert_eq!(
            changed(node, "status", b"disabled\0"),
            Err(FdtError::BadProperty),
            "{node}"
        );
    }
    for (node, property, value, error) in [
        ("clock", "phandle", 0, FdtError::BadProperty),
        ("clock", "phandle", 4, FdtError::MissingProperty),
        ("clock", "phandle", u32::MAX, FdtError::BadProperty),
        ("clock", "linux,phandle", 99, FdtError::BadProperty),
        ("timer", "phandle", 3, FdtError::AmbiguousMapping),
    ] {
        assert_eq!(
            changed(node, property, &cells(&[value])),
            Err(error),
            "{node}/{property} {value}"
        );
    }
}

/// The vector `fdt-pi5-rp1-4`, and a third window of the root complex, a GPIO
/// controller of one window and clocks outside the peripherals of RP1.
#[test]
fn rejects_missing_or_malformed_cpu_translations() {
    let moved_bus = cells(&[0x10, 0, 0x20, 0, 0x10, 0]);
    let one_bank = cells(&[0xc0, 0x400d0000, 0, 0xc000]);
    let outside = cells(&[0xc0, 0x40410000, 0, 0x10038]);
    let mut windows = Fixture::new().value("pcie", "ranges");
    windows.extend(cells(&[0x03000000, 0x10, 0, 0x18, 0, 0, 0x1000]));
    for (node, property, value, error) in [
        ("pcie", "ranges", &[][..], FdtError::Unmapped),
        ("pcie", "ranges", &windows, FdtError::BadProperty),
        ("axi", "ranges", &moved_bus, FdtError::BadProperty),
        ("rp1", "ranges", &[0; 27], FdtError::BadProperty),
        ("gpio", "reg", &one_bank, FdtError::BadProperty),
        ("clocks", "reg", &outside, FdtError::BadProperty),
        (
            "pcie",
            "reset-names",
            b"bridge\0rescal\0",
            FdtError::BadProperty,
        ),
    ] {
        assert_eq!(
            changed(node, property, value),
            Err(error),
            "{node}/{property}"
        );
    }
    for (node, property, error) in [
        ("pcie", "ranges", FdtError::Unmapped),
        ("rp1", "ranges", FdtError::MissingProperty),
        ("gpio", "gpio-controller", FdtError::BadProperty),
    ] {
        assert_eq!(removed(node, property), Err(error), "{node}/{property}");
    }
}

/// The clock controller is a child of RP1, neither of the root complex nor
/// the root itself.
#[test]
fn rejects_clocks_that_are_no_child_of_rp1() {
    let mut fixture = Fixture::new();
    fixture.move_last(3);
    assert_eq!(discover(fixture), Err(FdtError::BadProperty));
    let mut fixture = Fixture::new();
    let mut root = fixture.value("", "compatible");
    root.extend(fixture.value("clocks", "compatible"));
    fixture.set("", "compatible", &root);
    fixture.remove("clocks", "compatible");
    assert_eq!(discover(fixture), Err(FdtError::BadProperty));
}

/// The vector `fdt-pi5-rp1-5`: the bring-up refuses a root complex that
/// needs what it does not serve, although the binding of RP1 holds.
#[test]
fn link_profile_rejects_additional_host_dependencies() {
    for property in [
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
    ] {
        let mut fixture = Fixture::new();
        fixture.set("pcie", property, &cells(&[1]));
        let bytes = fixture.finish();
        let tree = Fdt::parse(&bytes).unwrap();
        let refused = discover_tree(tree).err();
        assert_eq!(refused, Some(FdtError::BadProperty), "{property}");
        assert_eq!(bind(tree).unwrap().0, EXPECTED, "{property}");
    }
}

/// No property of the seven nodes of the binding is left unread: the tree is
/// refused with any byte of one changed and without any of them, but for the
/// `#address-cells` of RP1, whose default is its value.
#[test]
fn every_property_of_the_binding_has_its_one_value() {
    for node in ["pcie", "rp1", "gpio", "clocks", "clock", "rescal", "reset"] {
        for (name, value) in Fixture::new().properties(node).clone() {
            // The link does not use the lines INTA to INTD.
            let lines = node == "pcie" && MAP_PROPERTIES.contains(&name);
            let refused = |fixture: Fixture| {
                let bytes = fixture.finish();
                let tree = Fdt::parse(&bytes).unwrap();
                assert!(!lines || discover_tree(tree).is_ok(), "{name}");
                discover_inta(tree).is_err() && (lines || discover_tree(tree).is_err())
            };
            for index in 0..value.len() {
                let mut fixture = Fixture::new();
                let mut value = value.clone();
                value[index] ^= 1;
                fixture.set(node, name, &value);
                assert!(refused(fixture), "{node}/{name} byte {index}");
            }
            let mut fixture = Fixture::new();
            fixture.remove(node, name);
            let default = node == "rp1" && name == "#address-cells";
            assert_eq!(refused(fixture), !default, "{node}/{name}");
        }
    }
}

/// The resources of the kernel tree, which has no RP1.
fn resources() -> Resources {
    let bytes = kernel::kernel_tree("");
    Resources::discover(Fdt::parse(&bytes).unwrap(), DTB, IMAGE).unwrap()
}

/// Adds the link of `tree` to `resources` and checks the windows, also with
/// those of a test build after them, which a full list refuses as a whole.
fn check_windows(mut resources: Resources, tree: Fdt<'_>) {
    assert_eq!(resources.add_rp1(tree), Ok(EXPECTED));
    assert_eq!(resources.devices.regions(), LINK_WINDOWS);
    let link = resources.devices;
    let inta = resources.add_inta(tree).unwrap();
    assert_eq!((inta.intid, inta.gpio[..].len()), (261, 3));
    assert_eq!([&inta.gpio[..], &[inta.interrupts]].concat(), TEST_WINDOWS);
    assert_eq!(
        resources.devices.regions(),
        [&LINK_WINDOWS[..], &TEST_WINDOWS].concat()
    );
    for window in TEST_WINDOWS {
        assert!(EXPECTED.peripheral.contains(window).unwrap());
    }
    resources.devices = link;
    for index in 0..5 {
        let window = span(0x2000000000 + index * 0x1000, 0x1000);
        resources.devices.add(window, &resources.memory).unwrap();
    }
    let refused = resources.add_inta(tree);
    assert_eq!(refused, Err(Error::Device(DeviceError::Capacity)));
    assert_eq!(resources.devices.regions().len(), 12);
}

/// The vector `fdt-pi5-rp1-6`, with a map of three lines and of a word more,
/// and a binding that the link refuses.
#[test]
fn intx_rejects_changed_wiring_and_trigger_before_mapping() {
    let inta = |name, words: &[u32]| {
        let mut fixture = Fixture::new();
        fixture.set("pcie", name, &cells(words));
        let inta = resources().add_inta(Fdt::parse(&fixture.finish()).unwrap());
        inta.map(|inta| inta.intid)
    };
    assert_eq!(inta("interrupt-map", &INTERRUPT_MAP), Ok(261));
    for index in 0..32 {
        let mut words = INTERRUPT_MAP;
        words[index] ^= 1;
        assert!(inta("interrupt-map", &words).is_err(), "word {index}");
    }
    let longer = [&INTERRUPT_MAP[..], &[0]].concat();
    for (name, words) in [
        ("interrupt-map", &INTERRUPT_MAP[..24]),
        ("interrupt-map", &longer),
        ("#interrupt-cells", &[2]),
        ("interrupt-map-mask", &[0, 0, 0, 3]),
        ("brcm,tperst-clk-ms", &[100]),
    ] {
        assert!(inta(name, words).is_err(), "{name}");
    }
}

/// The vector `fdt-pi5-rp1-resources-1` for the windows of the link and for
/// those of a test build: 7 and 11 windows.
#[test]
fn every_rp1_profile_fits_the_complete_device_mapping_plan() {
    let bytes = Fixture::new().finish();
    check_windows(resources(), Fdt::parse(&bytes).unwrap());
}

/// The windows of the link join the three of the boot, and a tree that the
/// bring-up does not serve leaves them.
#[test]
fn ex5_the_windows_of_the_link_join_the_device_windows() {
    let mut resources = resources();
    let mut fixture = Fixture::new();
    fixture.set("pcie", "brcm,tperst-clk-ms", &cells(&[100]));
    let refused = resources.add_rp1(Fdt::parse(&fixture.finish()).unwrap());
    assert_eq!(refused, Err(Error::Rp1(FdtError::BadProperty)));
    assert_eq!(resources.devices.regions(), &LINK_WINDOWS[..3]);
    let accepted = resources.add_rp1(Fdt::parse(&Fixture::new().finish()).unwrap());
    assert_eq!(accepted, Ok(EXPECTED));
    assert_eq!(resources.devices.regions(), LINK_WINDOWS);
}

/// The vector `fdt-pi5-rp1-resources-2`, with the last rule of the binding
/// broken and with room for all windows of the link but the last, and a
/// tree without RP1.
#[test]
fn rp1_projection_is_atomic_on_late_binding_and_capacity_failure() {
    let mut resources = resources();
    let before = resources.devices.regions().to_vec();
    let mut fixture = Fixture::new();
    fixture.set("pcie", "brcm,tperst-clk-ms", &cells(&[100]));
    for (bytes, error) in [
        (fixture.finish(), FdtError::BadProperty),
        (kernel::kernel_tree(""), FdtError::MissingProperty),
    ] {
        assert_eq!(
            resources.add_rp1(Fdt::parse(&bytes).unwrap()),
            Err(Error::Rp1(error))
        );
        assert_eq!(resources.devices.regions(), before);
    }

    for index in 0..9 {
        let window = span(0x2000000000 + index * 0x1000, 0x1000);
        resources.devices.add(window, &resources.memory).unwrap();
    }
    let before = resources.devices.regions().to_vec();
    let bytes = Fixture::new().finish();
    assert_eq!(
        resources.add_rp1(Fdt::parse(&bytes).unwrap()),
        Err(Error::Device(DeviceError::Capacity))
    );
    assert_eq!(resources.devices.regions(), before);
}

/// The vector `fdt-pi5-rp1-firmware-1`.
#[test]
#[ignore = "reads merged device-tree files from KREPI_PI5_VALIDATED_DTB_DIR"]
fn discovers_rp1_in_all_merged_firmware_profiles() {
    for name in ["c1.dtb", "d0.dtb", "d0-auto.dtb"] {
        let bytes = firmware::fixture("KREPI_PI5_VALIDATED_DTB_DIR", name);
        let tree = Fdt::parse(&bytes).unwrap_or_else(|error| panic!("{name}: {error:?}"));
        let resources = Resources::discover(tree, DTB, IMAGE)
            .unwrap_or_else(|error| panic!("{name}: {error:?}"));
        check_windows(resources, tree);
    }
}
