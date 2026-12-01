//! The GIC-400 and the timer of the Pi 5 in test trees whose root, bus,
//! controller and timer each test changes; the vectors
//! `fdt-pi5-interrupts-1` to `-4` of the fdt contract, with the refused
//! descriptions and the firmware trees in the modules below.
//!
//! Feature: krepi.platform.pi5-boot

use super::*;
use crate::resources::controller::{Interrupts, PpiTrigger, TimerPpi, discover as discover_tree};

mod adversarial;
mod firmware;

type Properties = Vec<(&'static str, Vec<u8>)>;

fn cells(values: &[u32]) -> Vec<u8> {
    values
        .iter()
        .flat_map(|value| value.to_be_bytes())
        .collect()
}

fn put(properties: &mut Properties, name: &'static str, value: Vec<u8>) {
    properties.retain(|(existing, _)| *existing != name);
    properties.push((name, value));
}

fn remove(properties: &mut Properties, name: &str) {
    properties.retain(|(existing, _)| *existing != name);
}

struct Fixture {
    root: Properties,
    bus: Properties,
    gic: Properties,
    timer: Properties,
    extra: Vec<Properties>,
}

impl Default for Fixture {
    fn default() -> Self {
        Self {
            root: vec![
                (
                    "compatible",
                    b"raspberrypi,5-model-b\0brcm,bcm2712\0".to_vec(),
                ),
                ("#address-cells", cells(&[2])),
                ("#size-cells", cells(&[2])),
                ("interrupt-parent", cells(&[1])),
            ],
            bus: vec![
                ("#address-cells", cells(&[1])),
                ("#size-cells", cells(&[1])),
                ("ranges", cells(&[0, 0x10, 0, 0x80000000])),
            ],
            gic: vec![
                ("compatible", b"arm,gic-400\0".to_vec()),
                ("interrupt-controller", vec![]),
                ("#interrupt-cells", cells(&[3])),
                ("phandle", cells(&[1])),
                (
                    "reg",
                    cells(&[
                        0x7fff9000, 0x1000, 0x7fffa000, 0x2000, 0x7fffc000, 0x2000, 0x7fffe000,
                        0x2000,
                    ]),
                ),
            ],
            timer: vec![
                ("compatible", b"arm,armv8-timer\0".to_vec()),
                (
                    "interrupts",
                    cells(&[1, 13, 0x0f08, 1, 14, 0x0f08, 1, 11, 0x0f08, 1, 10, 0x0f08]),
                ),
            ],
            extra: vec![],
        }
    }
}

impl Fixture {
    fn finish(self) -> Vec<u8> {
        fn properties(builder: &mut Builder, values: Properties) {
            for (name, value) in values {
                builder.property(name, &value);
            }
        }
        let mut b = Builder::default();
        b.begin("");
        properties(&mut b, self.root);
        b.begin("arbitrary-soc-name@107c000000");
        properties(&mut b, self.bus);
        b.begin("controller@7fff9000");
        properties(&mut b, self.gic);
        b.end();
        b.end();
        b.begin("architected-timer");
        properties(&mut b, self.timer);
        b.end();
        for (index, extra) in self.extra.into_iter().enumerate() {
            b.begin(&std::format!("extra{index}"));
            properties(&mut b, extra);
            b.end();
        }
        b.end();
        b.finish()
    }
}

fn discover(bytes: &[u8]) -> Result<Interrupts, FdtError> {
    discover_tree(Fdt::parse(bytes)?)
}

fn expected() -> Interrupts {
    Interrupts {
        distributor: Span::new(0x10_7fff_9000, 0x1000).unwrap(),
        cpu_interface: Span::new(0x10_7fff_a000, 0x2000).unwrap(),
        nonsecure_physical_timer: TimerPpi {
            intid: 30,
            cpu_mask: 15,
            trigger: PpiTrigger::LevelLow,
        },
    }
}

#[test]
fn translates_gic_windows_and_decodes_nonsecure_physical_timer() {
    assert_eq!(discover(&Fixture::default().finish()).unwrap(), expected());
}

#[test]
fn accepts_explicit_timer_parent_and_supported_binding_fallbacks() {
    let mut fixture = Fixture::default();
    remove(&mut fixture.root, "interrupt-parent");
    put(&mut fixture.timer, "interrupt-parent", cells(&[1]));
    put(
        &mut fixture.timer,
        "interrupt-names",
        b"sec-phys\0phys\0virt\0hyp-phys\0".to_vec(),
    );
    put(
        &mut fixture.timer,
        "compatible",
        b"arm,armv8-timer\0arm,armv7-timer\0".to_vec(),
    );
    put(
        &mut fixture.gic,
        "compatible",
        b"arm,gic-400\0arm,cortex-a15-gic\0".to_vec(),
    );
    put(&mut fixture.gic, "linux,phandle", cells(&[1]));
    assert_eq!(discover(&fixture.finish()).unwrap(), expected());
}

#[test]
fn accepts_deprecated_phandle_alias_only_when_unambiguous() {
    let mut fixture = Fixture::default();
    remove(&mut fixture.gic, "phandle");
    put(&mut fixture.gic, "linux,phandle", cells(&[1]));
    assert_eq!(discover(&fixture.finish()).unwrap(), expected());
}

#[test]
fn ignores_unrelated_pci_cells_and_dynamic_memory_requests() {
    let mut fixture = Fixture::default();
    fixture.extra.push(vec![
        ("compatible", b"vendor,pcie\0".to_vec()),
        ("#address-cells", cells(&[3])),
        ("#size-cells", cells(&[2])),
        ("ranges", cells(&[0x02000000, 0, 0, 0x1b, 0, 0, 0x100000])),
    ]);
    fixture.extra.push(vec![
        ("compatible", b"shared-dma-pool\0".to_vec()),
        ("size", cells(&[0x4000000])),
        ("reusable", vec![]),
    ]);
    assert_eq!(discover(&fixture.finish()).unwrap(), expected());
}
