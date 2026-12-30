//! The images of children in a boot bundle, and the arguments with which a
//! program has the kernel stage the segments of one. The kernel reads no ELF
//! file, so a program that loads one reads its program headers.
//!
//! Feature: krepi.kernel.creation
//!
//! The file names no other of the crate: the tests of `tools/src/bundle.rs`
//! include it and compare it with the ELF reader of the host.

/// The bytes of the header of the directory and of the boot information.
pub const HEADER_BYTES: u64 = 64;
/// The bytes of an entry of the directory.
pub const ENTRY_BYTES: u64 = 48;

/// The little-endian 32-bit field at `at` of `bytes`, or 0 past their end.
pub fn le32(bytes: &[u8], at: u64) -> u64 {
    let field = bytes.get(at as usize..).and_then(|rest| rest.get(..4));
    field.map_or(0, |field| {
        u64::from(u32::from_le_bytes(field.try_into().expect("four bytes")))
    })
}

/// The little-endian 64-bit field at `at` of `bytes`, or 0 past their end.
pub fn le64(bytes: &[u8], at: u64) -> u64 {
    let field = bytes.get(at as usize..).and_then(|rest| rest.get(..8));
    field.map_or(0, |field| {
        u64::from_le_bytes(field.try_into().expect("eight bytes"))
    })
}

/// The images of the bundle `bundle`, which starts with its directory: each
/// entry of kind 4 with its index, which `spawn_begin` takes, and its bytes.
pub fn images(bundle: &[u8]) -> impl Iterator<Item = (u64, &[u8])> {
    (0..le32(bundle, 12)).filter_map(|index| {
        let at = HEADER_BYTES + ENTRY_BYTES * index;
        let (offset, length) = (le64(bundle, at + 8), le64(bundle, at + 16));
        let bytes = bundle.get(offset as usize..)?.get(..length as usize)?;
        (le32(bundle, at) == 4).then_some((index, bytes))
    })
}

/// The arguments of `spawn_segment` for each load segment of the ELF file `image`
/// that has bytes in memory, in the order of its program headers: the offset, the
/// bytes in the file, the address, the bytes in memory and the flags. The kernel
/// maps whole pages, so the size in memory is rounded up to a page, and a segment
/// without W has as many bytes in the file, to the end of the last page.
pub fn load_segments(image: &[u8]) -> impl Iterator<Item = [u64; 5]> {
    (0..(le32(image, 56) & 0xffff))
        .map(|index| le64(image, 32) + 56 * index)
        .filter(|&at| le32(image, at) == 1 && le64(image, at + 40) > 0)
        .map(|at| {
            let [offset, address] = [8, 16].map(|field| le64(image, at + field));
            let flags = le32(image, at + 4);
            let memory = le64(image, at + 40).next_multiple_of(0x1000);
            let file = if flags & 2 == 0 {
                memory
            } else {
                le64(image, at + 32)
            };
            [offset, file, address, memory, flags]
        })
}
