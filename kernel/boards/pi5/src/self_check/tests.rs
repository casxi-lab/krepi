//! The evaluation of the checks of the default image, with register values
//! written from the Arm Architecture Reference Manual and the values that
//! the kernel tables give.
//!
//! Feature: krepi.platform.pi5-boot

extern crate std;

use super::*;
use std::format;

/// `SCTLR_EL1` with the MMU and the caches on: the RES1 bits that the cold
/// entry writes, `0x30d00800`, with M, C, I and WXN.
const SCTLR: u64 = 0x30d0_0800 | 1 | (1 << 2) | (1 << 12) | (1 << 19);

/// `MAIR_EL1` with the caches on: Device-nGnRnE at index 0 and Normal
/// Write-Back at index 1.
const MAIR: u64 = 0xff00;

/// `TCR_EL1` with the caches on for 40 bits of physical address: `T0SZ` and
/// `T1SZ` 25, Write-Back walks, inner shareable, 4 KiB granules and `IPS`
/// 2.
const TCR: u64 = 25
    | (25 << 16)
    | (0b01 << 8)
    | (0b01 << 10)
    | (0b11 << 12)
    | (0b01 << 24)
    | (0b01 << 26)
    | (0b11 << 28)
    | (0b10 << 30)
    | (2 << 32);

#[test]
fn the_entry_bits_are_ee_m_c_and_i() {
    assert_eq!(entry_bits(0x30c5_0830), [0, 0, 0, 0]);
    assert_eq!(entry_bits(1 << 25), [1, 0, 0, 0]);
    assert_eq!(entry_bits(1), [0, 1, 0, 0]);
    assert_eq!(entry_bits(1 << 2), [0, 0, 1, 0]);
    assert_eq!(entry_bits(1 << 12), [0, 0, 0, 1]);
    // The mask of the cold entry: bit 25 and 0x1005.
    assert_eq!(entry_bits((1 << 25) | 0x1005), [1, 1, 1, 1]);
}

#[test]
fn the_control_registers_of_the_kernel_tables_pass() {
    assert_eq!(control_failures(SCTLR, MAIR, TCR), 0);
    // A Non-cacheable configuration, as QEMU virt runs, fails the
    // conditions of the caches.
    let uncached = control_failures(
        SCTLR & !((1 << 2) | (1 << 12)),
        0x4400,
        TCR & !(0x0f0f << 8),
    );
    assert_eq!(uncached, 0b0101_0110);
}

#[test]
fn each_condition_of_the_control_registers_has_its_bit() {
    for (bit, register) in [(0, 0), (2, 1), (12, 2), (19, 3)] {
        assert_eq!(
            control_failures(SCTLR & !(1 << bit), MAIR, TCR),
            1 << register
        );
    }
    assert_eq!(control_failures(SCTLR, 0x4400, TCR), 1 << 4);
    assert_eq!(control_failures(SCTLR, 0xff04, TCR), 1 << 5);
    for field in [8, 10, 24, 26] {
        assert_eq!(control_failures(SCTLR, MAIR, TCR ^ (0b11 << field)), 1 << 6);
    }
    for field in [12, 28] {
        assert_eq!(
            control_failures(SCTLR, MAIR, TCR & !(0b01 << field)),
            1 << 7
        );
    }
}

#[test]
fn translations_are_the_identity_with_their_attributes() {
    let address = 0x0009_3f28;
    // Normal Write-Back, inner shareable, at the same page.
    let normal = (0xff << 56) | (0b11 << 7) | 0x0009_3000;
    assert_eq!(translation_failures(normal, address, false), 0);
    // A Device page reports its shareability as outer shareable.
    let uart = 0x10_7d00_1000;
    let device = (0b10 << 7) | uart;
    assert_eq!(translation_failures(device, uart, true), 0);
    assert_eq!(translation_failures(device, uart, false), 0b10);
    assert_eq!(translation_failures(normal, address, true), 0b10);
    // A failed translation, another page, another shareability.
    assert_eq!(translation_failures(0b1001, address, false), 0b11);
    assert_eq!(translation_failures(normal + 0x1000, address, false), 0b01);
    let outer = (0xff << 56) | (0b10 << 7) | 0x0009_3000;
    assert_eq!(translation_failures(outer, address, false), 0b10);
    let uncached = (0x44 << 56) | (0b11 << 7) | 0x0009_3000;
    assert_eq!(translation_failures(uncached, address, false), 0b10);
}

#[test]
fn the_image_checks_each_reading() {
    let linked = Span {
        start: 0x80000,
        size: 0x7_9000,
    };
    let good = ImageReads {
        invalidated: linked,
        linked,
        data: 7,
        bss: 0,
        written: 9,
        pattern: true,
    };
    assert_eq!(image_failures(&good, 0x80000, 7, 9), 0);
    assert_eq!(image_failures(&good, 0x81000, 7, 9), 1);
    let shorter = Span {
        size: 0x7_8000,
        ..linked
    };
    let cases = [
        (
            ImageReads {
                invalidated: shorter,
                ..good
            },
            1,
        ),
        (ImageReads { data: 0, ..good }, 1 << 1),
        (ImageReads { bss: 1, ..good }, 1 << 2),
        (ImageReads { written: 0, ..good }, 1 << 3),
        (
            ImageReads {
                pattern: false,
                ..good
            },
            1 << 4,
        ),
    ];
    for (reads, failures) in cases {
        assert_eq!(image_failures(&reads, 0x80000, 7, 9), failures, "{reads:?}");
    }
}

#[test]
fn the_pattern_has_distinct_words_of_which_none_is_zero() {
    let words: std::vec::Vec<u64> = (0..512).map(pattern).collect();
    for (index, word) in words.iter().enumerate() {
        assert_ne!(*word, 0);
        assert!(!words[..index].contains(word), "{index}");
    }
}

#[test]
fn the_build_id_is_read_from_its_note() {
    let mut note = std::vec::Vec::from(*b"\x04\0\0\0\x14\0\0\0\x03\0\0\0GNU\0");
    note.extend(0u8..20);
    let id = BuildId::from_note(&note).unwrap();
    assert_eq!(format!("{id}"), "000102030405060708090a0b0c0d0e0f10111213");
    assert_eq!(BuildId::from_note(&note[..35]), None);
    for at in [0, 4, 8, 12, 15] {
        let mut other = note.clone();
        other[at] ^= 1;
        assert_eq!(BuildId::from_note(&other), None, "{at}");
    }
}

#[test]
fn ex5_the_control_registers_of_the_kernel_tables_pass() {
    assert_eq!(control_failures(0x30d8_1805, 0xff00, 0x2_b519_3519), 0);
    assert_eq!(control_failures(0x30d8_1805, 0x4400, 0x2_b519_3519), 0x10);
}
