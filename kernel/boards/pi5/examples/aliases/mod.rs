//! The translation tables of the Raspberry Pi 5 test build, its frames, and
//! the call that turns the MMU on with the caches on through them.
//!
//! Feature: krepi.platform.pi5-boot
//!
//! The tables use the 4 KiB granule and the 39-bit addresses of `TTBR0_EL1`,
//! from level 1. They map the image at its address by pages, as Normal
//! Write-Back memory: its text read-only and executable, its read-only data
//! read-only, the rest writable and not executable, and its stack guard
//! page not at all; the 2 MiB of UART10 as Device-nGnRnE memory; and in the
//! gigabyte at [`TEST`] the pages of the checks. Nothing else of the board
//! is mapped. The frames lie in the BSS, whose mapping is their writable,
//! cacheable alias. `MAIR_EL1` holds the two kinds of the kernel tables at
//! indexes 0 and 1 and Normal Non-cacheable memory at 2; the walks are
//! Write-Back and Inner Shareable, as for the kernel tables, so an entry
//! written through the image mapping reaches them after `DSB ISH`.

use core::arch::asm;
use core::ptr;

use krepi_arch::mmu::ImageSpans;
use krepi_arch::{cache, cpu};
use krepi_pi5::UART_BASE;
use krepi_pi5::handover::IMAGE_WINDOW;
use krepi_pi5::self_check::{DEVICE, NORMAL};

/// The gigabyte of the pages of the checks, far from the image and UART10.
pub const TEST: u64 = 0x40_0000_0000;
/// The read-only executable alias of [`CODE`].
pub const CODE_ALIAS: u64 = TEST;
/// The page whose frame the check of a page change replaces.
pub const REMAPPED: u64 = TEST + 0x1000;
/// The Non-cacheable alias of [`DATA`].
pub const UNCACHED: u64 = TEST + 0x2000;
/// A page of the test gigabyte whose entry is invalid.
pub const UNMAPPED: u64 = TEST + 0x3000;
/// The first words of [`FRAME_A`] and [`FRAME_B`].
pub const WORDS: [u64; 2] = [0x4652_414d_455f_4131, 0x4652_414d_455f_4232];
/// The bytes of a page.
pub const PAGE_BYTES: usize = 4096;

/// The start of the 2 MiB block of UART10.
const UART_BLOCK: u64 = UART_BASE as u64 & !0x1f_ffff;
/// A table entry at levels 1 and 2, and a page entry at level 3.
const TABLE: u64 = 0b11;
/// A block of Device-nGnRnE memory at level 2: `AttrIndx` 0, accessed,
/// not executable.
const DEVICE_BLOCK: u64 = 0b01 | (1 << 10) | NO_EXECUTE;
/// The bits of a Normal Write-Back entry: `AttrIndx` 1, Inner Shareable
/// (`SH` `0b11`) and accessed (`AF`).
const CACHED: u64 = (1 << 2) | (0b11 << 8) | (1 << 10);
/// Those of a Normal Non-cacheable entry: `AttrIndx` 2, Inner Shareable and
/// accessed.
const UNCACHEABLE: u64 = (2 << 2) | (0b11 << 8) | (1 << 10);
/// `AP[2]`: read-only at EL1; clear, writable. EL0 has no access.
const READ_ONLY: u64 = 1 << 7;
/// `UXN`: no execution at EL0.
const NO_EL0_EXECUTE: u64 = 1 << 54;
/// `PXN` and `UXN`: no execution.
const NO_EXECUTE: u64 = (1 << 53) | NO_EL0_EXECUTE;
/// A page of code: read-only and executable at EL1.
const CODE_PAGE: u64 = TABLE | CACHED | READ_ONLY | NO_EL0_EXECUTE;
/// A page of read-only data.
const READ_ONLY_PAGE: u64 = TABLE | CACHED | READ_ONLY | NO_EXECUTE;

/// `MAIR_EL1`: Device-nGnRnE, Normal Write-Back with read and write
/// allocation, `0xff`, and Normal Non-cacheable, `0x44`.
const MAIR: u64 = DEVICE | (NORMAL << 8) | (0x44 << 16);
/// `TCR_EL1`: `T0SZ` 25 with the 4 KiB granule, walks Inner and Outer
/// Write-Back with read and write allocation (`IRGN0`, `ORGN0` `0b01`) and
/// Inner Shareable (`SH0` `0b11`); `EPD1` 1, with `T1SZ` 25 and `TG1`
/// `0b10`; and `IPS` `0b010`, 40-bit physical addresses.
const TCR: u64 =
    25 | (0b0101 << 8) | (0b11 << 12) | (25 << 16) | (1 << 23) | (0b10 << 30) | (2 << 32);
/// The bits of `SCTLR_EL1` that [`enable`] sets: `M`, `C`, `I` and `WXN`,
/// as for the kernel tables.
const ENABLED: u64 = (1 << 0) | (1 << 2) | (1 << 12) | (1 << 19);

// Each of the image, UART10 and the test gigabyte has a level 1 entry of
// its own, and the pages of the checks share one level 3 table.
const _: () = assert!(UART_BLOCK >> 30 != 0 && UART_BLOCK >> 30 != TEST >> 30);
const _: () = assert!(UNMAPPED >> 21 == TEST >> 21);

/// A page-aligned page of 512 words: a translation table or a frame.
#[repr(C, align(4096))]
pub struct Page(pub [u64; 512]);

/// The level 1 table, the root in `TTBR0_EL1`.
static mut L1: Page = Page([0; 512]);
/// The level 2 table of the first gigabyte.
static mut LOW_L2: Page = Page([0; 512]);
/// The level 3 table of the first 2 MiB, which hold the image.
static mut IMAGE_L3: Page = Page([0; 512]);
/// The level 2 table of the gigabyte of UART10.
static mut UART_L2: Page = Page([0; 512]);
/// The level 2 table of the test gigabyte.
static mut TEST_L2: Page = Page([0; 512]);
/// The level 3 table of the pages of the checks.
static mut TEST_L3: Page = Page([0; 512]);

/// The frame of the code that the check of code publication writes.
pub static mut CODE: Page = Page([0; 512]);
/// The frame that [`REMAPPED`] maps first.
pub static mut FRAME_A: Page = Page([0; 512]);
/// The frame that [`REMAPPED`] maps after the change.
pub static mut FRAME_B: Page = Page([0; 512]);
/// The frame that the check of the invalidation reads through two aliases.
pub static mut DATA: Page = Page([0; 512]);

/// Byte `index` of the first pattern of [`DATA`], which [`build`] writes,
/// with `first`, or of the second.
pub fn pattern(index: usize, first: bool) -> u8 {
    (index as u8) ^ if first { 0xa5 } else { 0x5a }
}

/// The address of `page`, which the image mapping keeps.
pub fn address(page: *const Page) -> u64 {
    page.addr() as u64
}

/// Reads word `index` of `page`.
pub fn load(page: *const Page, index: usize) -> u64 {
    // SAFETY: as in `store`.
    unsafe { ptr::read_volatile(page.cast::<u64>().add(index)) }
}

/// Writes `value` into word `index` of `page`.
fn store(page: *mut Page, index: usize, value: u64) {
    // SAFETY: `page` is a page of this image, `index` is below 512, and only
    // this code, on CPU 0, accesses the tables and the frames; the image
    // mapping keeps their addresses once the MMU is on.
    unsafe { ptr::write_volatile(page.cast::<u64>().add(index), value) }
}

/// Writes `entry` into the entry of `table`, a table of `level`, that
/// translates `address`.
fn set(table: *mut Page, level: u32, address: u64, entry: u64) {
    store(table, ((address >> (39 - 9 * level)) & 511) as usize, entry);
}

/// Writes the tables, the words of the two frames and the first pattern of
/// [`DATA`], with the MMU off, for the image whose link symbols are
/// `image`.
///
/// # Panics
///
/// Panics with `test image exceeds its table` when the image ends above
/// 2 MiB, before any write.
pub fn build(image: &ImageSpans) {
    assert!(image.image_end <= 0x20_0000, "test image exceeds its table");
    let table = |page: *const Page| address(page) | TABLE;
    set(&raw mut L1, 1, 0, table(&raw const LOW_L2));
    set(&raw mut LOW_L2, 2, 0, table(&raw const IMAGE_L3));
    for page in (image.text_start..image.image_end).step_by(PAGE_BYTES) {
        let kind = if page < image.text_end {
            CODE_PAGE
        } else if page < image.rodata_end {
            READ_ONLY_PAGE
        } else if (image.stack_guard..image.stack_bottom).contains(&page) {
            continue;
        } else {
            TABLE | CACHED | NO_EXECUTE
        };
        set(&raw mut IMAGE_L3, 3, page, page | kind);
    }
    set(&raw mut L1, 1, UART_BLOCK, table(&raw const UART_L2));
    set(&raw mut UART_L2, 2, UART_BLOCK, UART_BLOCK | DEVICE_BLOCK);
    set(&raw mut L1, 1, TEST, table(&raw const TEST_L2));
    set(&raw mut TEST_L2, 2, TEST, table(&raw const TEST_L3));
    let code = address(&raw const CODE) | CODE_PAGE;
    set(&raw mut TEST_L3, 3, CODE_ALIAS, code);
    remap(Some(&raw const FRAME_A));
    let data = address(&raw const DATA) | TABLE | UNCACHEABLE | NO_EXECUTE;
    set(&raw mut TEST_L3, 3, UNCACHED, data);
    store(&raw mut FRAME_A, 0, WORDS[0]);
    store(&raw mut FRAME_B, 0, WORDS[1]);
    let bytes = (&raw mut DATA).cast::<u8>();
    for index in 0..PAGE_BYTES {
        // SAFETY: `index` is below the size of `DATA`, a frame of this image
        // that only this code accesses, on CPU 0 alone.
        unsafe { ptr::write_volatile(bytes.add(index), pattern(index, true)) };
    }
}

/// Writes the entry of [`REMAPPED`]: the read-only page of `frame`, or an
/// invalid entry for none. The caller completes the change with the
/// barriers and the TLB invalidation that it needs.
pub fn remap(frame: Option<*const Page>) {
    let entry = frame.map_or(0, |frame| address(frame) | READ_ONLY_PAGE);
    set(&raw mut TEST_L3, 3, REMAPPED, entry);
}

/// Invalidates the image whose link symbols are `image` in the caches, as
/// the hand-over of the default image does, and turns the MMU on with the
/// tables of [`build`], [`MAIR`] and [`TCR`], with both caches on.
///
/// # Safety
///
/// The CPU runs at EL1 with the MMU and the caches off and every exception
/// masked, and no other CPU runs; [`build`] has written the tables for
/// `image`, the link symbols of this image. The firmware wrote the image to
/// the point of coherency and left no dirty line of it, and since then only
/// this CPU has written it, with the caches off.
pub unsafe fn enable(image: &ImageSpans) {
    let bytes = image.image_end - image.text_start;
    // SAFETY: as the caller vouches; the range is the whole image, with its
    // tables and frames, from the start of `IMAGE_WINDOW`, within which the
    // link script keeps it, and the image owns it alone.
    unsafe { cache::invalidate_handoff_image(image.text_start, bytes, IMAGE_WINDOW) };
    let control = cpu::system_control() | ENABLED;
    // SAFETY: EL1 owns these registers of CPU 0, the only CPU, with the MMU
    // off. `TLBI VMALLE1`, `DSB NSH` and `ISB` drop stale TLB entries, and the
    // tables reached memory before the `DSB SY` of the invalidation. They map
    // the text, vectors, data and stack and UART10 at their own addresses
    // with kinds that allow the accesses after the call, and the invalidation
    // is the maintenance that turning the caches on requires. The asm is not
    // `nomem`, so the writes of the tables stay before it.
    unsafe {
        asm!(
            "tlbi vmalle1", "dsb nsh", "isb",
            "msr mair_el1, {mair}", "msr tcr_el1, {tcr}", "msr ttbr0_el1, {table}", "isb",
            "msr sctlr_el1, {control}", "isb",
            mair = in(reg) MAIR, tcr = in(reg) TCR, table = in(reg) address(&raw const L1),
            control = in(reg) control, options(nostack, preserves_flags)
        )
    };
}
