//! The readings that the device bindings of the Raspberry Pi 5 share: a
//! required property, its expected value, the cells of a node, its one
//! register window before and after translation, and the node that a
//! `phandle` names.
//!
//! Feature: krepi.platform.pi5-boot
//!
//! Each reads the tree only through the node access of the fdt component
//! and fails with one error of its error table. The bindings of the devices
//! behind the PCIe bus build on them.

use krepi_kernel::fdt::{Error, Fdt, Node, Span};

use super::controller::{enabled_path, phandle, word};

/// The value of the property `name` of `node`: absent, `MissingProperty`.
pub fn required<'a>(node: Node<'a>, name: &str) -> Result<&'a [u8], Error> {
    node.property(name).ok_or(Error::MissingProperty)
}

/// The property `name` of `node` is the one cell `expected`: absent,
/// `MissingProperty`; another value, `BadProperty`.
pub fn expect_word(node: Node<'_>, name: &str, expected: u32) -> Result<(), Error> {
    if word(required(node, name)?)? != expected {
        return Err(Error::BadProperty);
    }
    Ok(())
}

/// The property `name` of `node` is the bytes `expected`: absent,
/// `MissingProperty`; other bytes, `BadProperty`.
pub fn expect_bytes(node: Node<'_>, name: &str, expected: &[u8]) -> Result<(), Error> {
    if required(node, name)? != expected {
        return Err(Error::BadProperty);
    }
    Ok(())
}

/// `bytes` are the cells `expected`, in order: another length or value,
/// `BadProperty`.
pub fn expect_words(bytes: &[u8], expected: &[u32]) -> Result<(), Error> {
    if bytes.len() != expected.len() * 4 {
        return Err(Error::BadProperty);
    }
    for (bytes, expected) in bytes.as_chunks::<4>().0.iter().zip(expected) {
        if word(bytes)? != *expected {
            return Err(Error::BadProperty);
        }
    }
    Ok(())
}

/// The children of `node` take `address` address cells and `size` size
/// cells: other numbers, `UnsupportedCells`.
pub fn cells(node: Node<'_>, address: u32, size: u32) -> Result<(), Error> {
    if node.address_cells()? != address || node.size_cells()? != size {
        return Err(Error::UnsupportedCells);
    }
    Ok(())
}

/// The one window of the `reg` of `node`, as the node gives it: no `reg`,
/// `MissingProperty`; the errors of `Node::reg`, among them `BadProperty`
/// for an empty one; two windows, or one of size 0, `BadProperty`.
pub fn single_reg(node: Node<'_>) -> Result<Span, Error> {
    let mut regs = node.reg()?;
    let span = regs.next().ok_or(Error::MissingProperty)?;
    if regs.next().is_some() || span.size == 0 {
        return Err(Error::BadProperty);
    }
    Ok(span)
}

/// The one window of `node` after translation, which must be
/// `[start, start + size)`: another window, `BadProperty`.
pub fn physical_reg(node: Node<'_>, start: u64, size: u64) -> Result<Span, Error> {
    let result = node.translate_reg(single_reg(node)?)?;
    if result != Span::new(start, size)? {
        return Err(Error::BadProperty);
    }
    Ok(result)
}

/// The one enabled node of `tree` whose `phandle` is `handle`: a handle of
/// 0 or `0xffffffff`, `BadProperty`; no node, `MissingProperty`; two,
/// `AmbiguousMapping`; a disabled node on its path, `BadProperty`.
pub fn resolve(tree: Fdt<'_>, handle: u32) -> Result<Node<'_>, Error> {
    if handle == 0 || handle == u32::MAX {
        return Err(Error::BadProperty);
    }
    let mut found = None;
    let mut nodes = tree.nodes();
    while let Some(node) = nodes.next() {
        if phandle(node)? == Some(handle) {
            if found.is_some() {
                return Err(Error::AmbiguousMapping);
            }
            found = Some(node);
        }
    }
    let node = found.ok_or(Error::MissingProperty)?;
    enabled_path(node)?;
    Ok(node)
}

/// The `phandle` of `node`, which must name it alone in `tree`: none,
/// `MissingProperty`; the errors of [`resolve`].
pub fn node_handle(tree: Fdt<'_>, node: Node<'_>) -> Result<u32, Error> {
    let handle = phandle(node)?.ok_or(Error::MissingProperty)?;
    resolve(tree, handle)?;
    Ok(handle)
}
