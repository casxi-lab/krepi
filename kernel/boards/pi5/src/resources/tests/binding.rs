//! The shared readings of the bindings on a tree of a bus with two devices,
//! one of which names the other by its `phandle`.
//!
//! Feature: krepi.platform.pi5-boot

use super::*;
use crate::resources::binding::{
    cells, expect_bytes, expect_word, expect_words, node_handle, physical_reg, required, resolve,
    single_reg,
};

/// A Pi 5 root with a bus of 1 address and 1 size cell at `0x10_0000_0000`,
/// a device `a@1000` that names `b@2000` by `phandle` 7, and `b@2000`,
/// whose `status` is `b_status` and whose `reg` is `b_reg`.
fn tree(b_status: &[u8], b_reg: &[u32]) -> Vec<u8> {
    let mut b = root();
    b.begin("bus@1000000000");
    b.cells("#address-cells", &[1]);
    b.cells("#size-cells", &[1]);
    b.cells("ranges", &[0, 0x10, 0, 0x1000_0000]);
    b.begin("a@1000");
    b.property("compatible", b"vendor,a\0");
    b.cells("reg", &[0x1000, 0x100]);
    b.cells("link", &[7]);
    b.end();
    b.begin("b@2000");
    b.cells("phandle", &[7]);
    b.property("status", b_status);
    b.cells("reg", b_reg);
    b.end();
    b.end();
    finish(b)
}

fn node<'a>(tree: Fdt<'a>, path: &str) -> krepi_kernel::fdt::Node<'a> {
    tree.find_node(path).unwrap().unwrap()
}

#[test]
fn properties_and_cells_are_read_as_their_binding_requires() {
    let bytes = tree(b"okay\0", &[0x2000, 0x100]);
    let fdt = Fdt::parse(&bytes).unwrap();
    let a = node(fdt, "/bus@1000000000/a@1000");
    assert_eq!(required(a, "compatible"), Ok(&b"vendor,a\0"[..]));
    assert_eq!(required(a, "absent"), Err(FdtError::MissingProperty));
    assert_eq!(expect_word(a, "link", 7), Ok(()));
    assert_eq!(expect_word(a, "link", 8), Err(FdtError::BadProperty));
    assert_eq!(expect_bytes(a, "compatible", b"vendor,a\0"), Ok(()));
    assert_eq!(
        expect_bytes(a, "compatible", b"vendor,b\0"),
        Err(FdtError::BadProperty)
    );
    let link = a.property("link").unwrap();
    assert_eq!(expect_words(link, &[7]), Ok(()));
    assert_eq!(expect_words(link, &[7, 0]), Err(FdtError::BadProperty));
    assert_eq!(expect_words(link, &[6]), Err(FdtError::BadProperty));
    let bus = node(fdt, "/bus@1000000000");
    assert_eq!(cells(bus, 1, 1), Ok(()));
    assert_eq!(cells(bus, 2, 1), Err(FdtError::UnsupportedCells));
}

#[test]
fn a_single_window_translates_to_its_physical_address() {
    let bytes = tree(b"okay\0", &[0x2000, 0x100]);
    let fdt = Fdt::parse(&bytes).unwrap();
    let a = node(fdt, "/bus@1000000000/a@1000");
    assert_eq!(single_reg(a), Ok(span(0x1000, 0x100)));
    assert_eq!(
        physical_reg(a, 0x10_0000_1000, 0x100),
        Ok(span(0x10_0000_1000, 0x100))
    );
    assert_eq!(
        physical_reg(a, 0x10_0000_1000, 0x200),
        Err(FdtError::BadProperty)
    );
    // Two windows, one of size 0, and an empty `reg`, which the fdt
    // component refuses itself.
    for reg in [&[0x2000, 0x100, 0x3000, 0x100][..], &[0x2000, 0], &[]] {
        let bytes = tree(b"okay\0", reg);
        let fdt = Fdt::parse(&bytes).unwrap();
        let b = node(fdt, "/bus@1000000000/b@2000");
        assert_eq!(single_reg(b), Err(FdtError::BadProperty), "{reg:?}");
    }
    let bus = node(fdt, "/bus@1000000000");
    assert_eq!(single_reg(bus), Err(FdtError::MissingProperty));
}

#[test]
fn a_phandle_resolves_to_its_one_enabled_node() {
    let bytes = tree(b"okay\0", &[0x2000, 0x100]);
    let fdt = Fdt::parse(&bytes).unwrap();
    let b = node(fdt, "/bus@1000000000/b@2000");
    assert_eq!(resolve(fdt, 7).unwrap().name(), b.name());
    assert_eq!(node_handle(fdt, b), Ok(7));
    let a = node(fdt, "/bus@1000000000/a@1000");
    assert_eq!(node_handle(fdt, a), Err(FdtError::MissingProperty));
    assert_eq!(resolve(fdt, 8).err(), Some(FdtError::MissingProperty));
    for handle in [0, u32::MAX] {
        assert_eq!(resolve(fdt, handle).err(), Some(FdtError::BadProperty));
    }
    let bytes = tree(b"disabled\0", &[0x2000, 0x100]);
    let fdt = Fdt::parse(&bytes).unwrap();
    assert_eq!(resolve(fdt, 7).err(), Some(FdtError::BadProperty));
}

fn span(start: u64, size: u64) -> Span {
    Span { start, size }
}
