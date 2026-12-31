//! A tree of a Raspberry Pi 5 with the PCIe root complex of RP1, RP1 with
//! its GPIO and clock controllers, and the nodes that they refer to; each
//! test changes one property of it.
//!
//! Feature: krepi.platform.pi5-pcie

use super::*;

/// A node: its depth, the root at 0, its name and its properties.
struct Node {
    depth: usize,
    name: &'static str,
    properties: Vec<(&'static str, Vec<u8>)>,
}

/// The lines INTA to INTD of the link at the GIC-400, whose `phandle` is 1.
pub const INTERRUPT_MAP: [u32; 32] = [
    0, 0, 0, 1, 1, 0, 229, 4, 0, 0, 0, 2, 1, 0, 230, 4, 0, 0, 0, 3, 1, 0, 231, 4, 0, 0, 0, 4, 1, 0,
    232, 4,
];

/// The nodes of the tree, each before its children.
pub struct Fixture(Vec<Node>);

impl Fixture {
    pub fn new() -> Fixture {
        let mut tree = Fixture(vec![]);
        tree.node(
            0,
            "",
            b"raspberrypi,5-model-b\0brcm,bcm2712\0",
            &[
                ("#address-cells", &[2]),
                ("#size-cells", &[2]),
                ("interrupt-parent", &[1]),
            ],
        );
        tree.node(
            1,
            "gic",
            b"arm,gic-400\0",
            &[
                (
                    "reg",
                    &[
                        0x10, 0x7fff9000, 0, 0x1000, 0x10, 0x7fffa000, 0, 0x2000, 0x10, 0x7fffc000,
                        0, 0x2000, 0x10, 0x7fffe000, 0, 0x2000,
                    ],
                ),
                ("interrupt-controller", &[]),
                ("#interrupt-cells", &[3]),
                ("phandle", &[1]),
            ],
        );
        tree.node(
            1,
            "timer",
            b"arm,armv8-timer\0",
            &[(
                "interrupts",
                &[1, 13, 0xf08, 1, 14, 0xf08, 1, 11, 0xf08, 1, 10, 0xf08],
            )],
        );
        tree.node(
            1,
            "clock",
            b"fixed-clock\0",
            &[
                ("#clock-cells", &[0]),
                ("clock-frequency", &[50_000_000]),
                ("phandle", &[3]),
            ],
        );
        tree.node(
            1,
            "rescal",
            b"brcm,bcm7216-pcie-sata-rescal\0",
            &[
                ("reg", &[0x10, 0x119500, 0, 0x10]),
                ("#reset-cells", &[0]),
                ("phandle", &[4]),
            ],
        );
        tree.node(
            1,
            "reset",
            b"brcm,brcmstb-reset\0",
            &[
                ("reg", &[0x10, 0x1504318, 0, 0x30]),
                ("#reset-cells", &[1]),
                ("phandle", &[5]),
            ],
        );
        tree.node(
            1,
            "axi",
            b"simple-bus\0",
            &[
                ("#address-cells", &[2]),
                ("#size-cells", &[2]),
                ("ranges", &[0x10, 0, 0x10, 0, 0x10, 0]),
            ],
        );
        tree.node(
            2,
            "pcie",
            b"brcm,bcm2712-pcie\0",
            &[
                ("#address-cells", &[3]),
                ("#size-cells", &[2]),
                ("reg", &[0x10, 0x120000, 0, 0x9310]),
                ("num-lanes", &[4]),
                ("linux,pci-domain", &[2]),
                ("max-link-speed", &[2]),
                (
                    "ranges",
                    &[
                        0x02000000, 0, 0, 0x1f, 0, 0, 0xfffffffc, 0x43000000, 4, 0, 0x1c, 0, 3, 0,
                    ],
                ),
                ("interrupt-parent", &[1]),
                ("interrupts", &[0, 233, 4, 0, 234, 4]),
                ("#interrupt-cells", &[1]),
                ("interrupt-map-mask", &[0, 0, 0, 7]),
                ("interrupt-map", &INTERRUPT_MAP),
                ("resets", &[4, 5, 44]),
            ],
        );
        tree.set("pcie", "device_type", b"pci\0");
        tree.set("pcie", "interrupt-names", b"pcie\0msi\0");
        tree.set("pcie", "reset-names", b"rescal\0bridge\0");
        tree.node(
            3,
            "rp1",
            b"simple-bus\0",
            &[
                ("#address-cells", &[2]),
                ("#size-cells", &[2]),
                ("ranges", &[0xc0, 0x40000000, 0x02000000, 0, 0, 0, 0x410000]),
                ("interrupt-controller", &[]),
                ("#interrupt-cells", &[2]),
                ("interrupt-parent", &[2]),
                ("phandle", &[2]),
            ],
        );
        tree.node(
            4,
            "gpio",
            b"raspberrypi,rp1-gpio\0",
            &[
                (
                    "reg",
                    &[
                        0xc0, 0x400d0000, 0, 0xc000, 0xc0, 0x400e0000, 0, 0xc000, 0xc0, 0x400f0000,
                        0, 0xc000,
                    ],
                ),
                ("gpio-controller", &[]),
                ("interrupt-controller", &[]),
                ("#gpio-cells", &[2]),
                ("#interrupt-cells", &[2]),
                ("interrupts", &[0, 4, 1, 4, 2, 4]),
            ],
        );
        tree.node(
            4,
            "clocks",
            b"raspberrypi,rp1-clocks\0",
            &[
                ("reg", &[0xc0, 0x40018000, 0, 0x10038]),
                ("#clock-cells", &[1]),
                ("clocks", &[3]),
            ],
        );
        tree
    }

    fn node(
        &mut self,
        depth: usize,
        name: &'static str,
        compatible: &[u8],
        properties: &[(&'static str, &[u32])],
    ) {
        self.0.push(Node {
            depth,
            name,
            properties: properties
                .iter()
                .map(|(name, values)| (*name, cells(values)))
                .collect(),
        });
        self.set(name, "compatible", compatible);
    }

    /// The properties of the node `name`, to read or change.
    pub fn properties(&mut self, name: &str) -> &mut Vec<(&'static str, Vec<u8>)> {
        let node = self.0.iter_mut().find(|node| node.name == name);
        &mut node.unwrap().properties
    }

    /// The value of the property `name` of the node `node`.
    pub fn value(&mut self, node: &str, name: &str) -> Vec<u8> {
        let mut properties = self.properties(node).iter();
        properties.find(|(key, _)| *key == name).unwrap().1.clone()
    }

    /// Moves the last node, `clocks`, to the depth `depth`.
    pub fn move_last(&mut self, depth: usize) {
        self.0.last_mut().unwrap().depth = depth;
    }

    /// Gives the node `node` the property `name` with `value`, in place of
    /// one that it has.
    pub fn set(&mut self, node: &str, name: &'static str, value: &[u8]) {
        self.remove(node, name);
        self.properties(node).push((name, value.to_vec()));
    }

    pub fn remove(&mut self, node: &str, name: &str) {
        self.properties(node).retain(|(key, _)| *key != name);
    }

    pub fn finish(self) -> Vec<u8> {
        let mut builder = Builder::default();
        let mut open = 0;
        for node in self.0 {
            for _ in node.depth..open {
                builder.end();
            }
            builder.begin(node.name);
            for (name, value) in node.properties {
                builder.property(name, &value);
            }
            open = node.depth + 1;
        }
        for _ in 0..open {
            builder.end();
        }
        builder.finish()
    }
}
