//! A board run of the test build of the object table, three cold boots of
//! the entry `pi5-object-table` of the HIL regression list, held against
//! each other and against the records that the objects contract gives. The
//! test is ignored: it reads the serial output of the cold boots,
//! `cold-boot-0.bin` to `cold-boot-2.bin`, from the directory that
//! `KREPI_PI5_OBJECT_TABLE_RUN` names, and the ELF of the build from the
//! file that `KREPI_PI5_OBJECT_TABLE_ELF` names.
//!
//! Feature: krepi.kernel.object-table
//!
//! The expectation is computed by a model of its own, not by the code of
//! the board, from the default record, the RAM banks and firmware
//! reservations of the device tree of the firmware, as the build writes
//! them, the tree, and the image from `__text_start` to `__image_end` of
//! the ELF, never from an earlier run: the usable ranges are the complete
//! pages of each bank less the pages that a reservation, the image or the
//! tree touches; the direct map maps each 2 MiB block inside a usable range
//! as a block and the rest of the ranges as pages, with the tables that the
//! page-tables contract gives for them; the record passes its checks on
//! their pages with the four CPUs of the board; and each allocation, in its
//! order, takes the first pages of the lowest usable range that holds it.
//! The checks and the pages
//! of the allocations are those of `validate_capacities` of the core, which
//! the markers of the entry and the host tests pin on their own.

extern crate std;

use crate::object_wiring::{DEFAULT_CAPACITIES, OTHER_PAGES, TABLE_POOL};
use krepi_arch::mmu::{Counted, Counts, Plan};
use krepi_kernel::fdt::Span;
use krepi_kernel::objects::validate_capacities;
use krepi_kernel::page_tables::{DIRECT_MAP_TABLES, ENTRIES, Tables, direct_map};
use std::collections::BTreeSet;
use std::string::{String, ToString};
use std::{env, format, fs, path::PathBuf, vec::Vec};

/// The CPUs of the board, which its CPU profile requires.
const CPUS: u64 = 4;

/// A page, 4 KiB.
const PAGE: u64 = 0x1000;

/// A block, 2 MiB, which a level 3 table maps with pages.
const BLOCK: u64 = 0x20_0000;

/// What a level 2 table maps, 1 GiB.
const GIGABYTE: u64 = 0x4000_0000;

/// The type of a section of symbols, `SHT_SYMTAB`.
const SYMBOLS: u32 = 2;

/// The type of a section of notes, `SHT_NOTE`.
const NOTES: u32 = 7;

/// The type of a section without bytes in the file, `SHT_NOBITS`.
const NO_BITS: u32 = 8;

/// The self-check of the build when the table was built.
const CHECK: &str = "CASXI_CHECK name=object-table failures=0x0000000000000000";

/// The names of the eight allocations in their order.
const NAMES: [&str; 8] = [
    "processes",
    "threads",
    "endpoints",
    "notifications",
    "device-grants",
    "capability-tables",
    "region-tables",
    "write-sets",
];

/// The file that `variable` names, joined with `name` when it names a
/// directory.
fn read(variable: &str, name: Option<&str>) -> Vec<u8> {
    let path = env::var_os(variable).unwrap_or_else(|| panic!("{variable} must be set"));
    let mut path = PathBuf::from(path);
    path.extend(name);
    fs::read(&path).unwrap_or_else(|error| panic!("{}: {error}", path.display()))
}

/// The little-endian value of `N` bytes at `at` of `bytes`.
fn value<const N: usize>(bytes: &[u8], at: usize) -> u64 {
    let mut word = [0; 8];
    word[..N].copy_from_slice(&bytes[at..at + N]);
    u64::from_le_bytes(word)
}

/// The sections of the little-endian ELF64 file `elf`, each as its type,
/// its bytes, none for `SHT_NOBITS`, and the index of the section it links.
fn sections(elf: &[u8]) -> Vec<(u32, &[u8], usize)> {
    assert_eq!(elf[..6], *b"\x7fELF\x02\x01", "a little-endian ELF64 file");
    let (offset, size) = (value::<8>(elf, 0x28), value::<2>(elf, 0x3a));
    (0..value::<2>(elf, 0x3c))
        .map(|index| (offset + index * size) as usize)
        .map(|header| {
            let kind = value::<4>(elf, header + 4) as u32;
            let start = value::<8>(elf, header + 0x18) as usize;
            let length = value::<8>(elf, header + 0x20) as usize;
            let length = if kind == NO_BITS { 0 } else { length };
            let link = value::<4>(elf, header + 0x28) as usize;
            (kind, &elf[start..start + length], link)
        })
        .collect()
}

/// The value of the symbol `name` of `elf`.
fn symbol(elf: &[u8], name: &str) -> u64 {
    let all = sections(elf);
    let (_, table, link) = all.iter().find(|section| section.0 == SYMBOLS).unwrap();
    let names = all[*link].1;
    for entry in table.as_chunks::<24>().0 {
        let text = &names[value::<4>(entry, 0) as usize..];
        if text.split(|byte| *byte == 0).next() == Some(name.as_bytes()) {
            return value::<8>(entry, 8);
        }
    }
    panic!("the ELF has no symbol {name}")
}

/// The GNU build-id of `elf` in lowercase hexadecimal: the descriptor of its
/// note of type 3 and name `GNU`.
fn build_id(elf: &[u8]) -> String {
    let notes = sections(elf)
        .into_iter()
        .filter(|section| section.0 == NOTES);
    let note = notes
        .map(|section| section.1)
        .find(|note| value::<4>(note, 8) == 3 && note[12..16] == *b"GNU\0");
    let note = note.expect("a GNU build-id");
    let id = &note[16..16 + value::<4>(note, 4) as usize];
    id.iter().map(|byte| format!("{byte:02x}")).collect()
}

/// The records of the serial output `bytes`: its lines that start with
/// `CASXI_`, without their line endings.
fn records(bytes: &[u8]) -> Vec<String> {
    (bytes.split(|byte| *byte == b'\n'))
        .map(|line| line.strip_suffix(b"\r").unwrap_or(line))
        .filter(|line| line.starts_with(b"CASXI_"))
        .map(|line| String::from_utf8_lossy(line).into_owned())
        .collect()
}

/// The value of the field `key` of `record`, decimal or hexadecimal with
/// `0x`.
fn field(record: &str, key: &str) -> u64 {
    let text = (record.split(' '))
        .find_map(|part| part.strip_prefix(key)?.strip_prefix('='))
        .unwrap_or_else(|| panic!("{record} has no field {key}"));
    match text.strip_prefix("0x") {
        Some(hex) => u64::from_str_radix(hex, 16).unwrap(),
        None => text.parse().unwrap(),
    }
}

/// The record of `kind` and the range `[start, end)`.
fn range(kind: &str, (start, end): (u64, u64)) -> String {
    format!("CASXI_{kind} start={start:#018x} end={end:#018x}")
}

/// The ranges `[start, end)` of the records of `kind` among `records`.
fn ranges(records: &[String], kind: &str) -> Vec<(u64, u64)> {
    (records.iter())
        .filter(|record| record.starts_with(&format!("CASXI_{kind} ")))
        .map(|record| (field(record, "start"), field(record, "end")))
        .collect()
}

/// The usable ranges of the banks `banks` less the pages that a range of
/// `excluded` touches, each a maximal range of whole pages inside one bank,
/// in address order.
fn usable(banks: &[(u64, u64)], excluded: &[(u64, u64)]) -> Vec<(u64, u64)> {
    let mut cuts: Vec<(u64, u64)> = (excluded.iter())
        .map(|(start, end)| (start / PAGE * PAGE, end.next_multiple_of(PAGE)))
        .collect();
    cuts.sort();
    let mut out = Vec::new();
    for (start, end) in banks {
        let (mut at, end) = (start.next_multiple_of(PAGE), end / PAGE * PAGE);
        for (cut, after) in &cuts {
            if *cut > at && at < end {
                out.push((at, (*cut).min(end)));
            }
            at = at.max(*after);
        }
        if at < end {
            out.push((at, end));
        }
    }
    out.sort();
    out
}

/// The record of the direct map of the usable ranges `free`: its tables, the
/// root, one of level 2 for each GiB that a range touches and one of level 3
/// for each block that a range covers in part; the blocks inside a range;
/// and the other pages.
fn tables(free: &[(u64, u64)]) -> String {
    let (mut level2, mut level3) = (BTreeSet::new(), BTreeSet::new());
    let (mut blocks, mut pages) = (0, 0);
    for (start, end) in free {
        level2.extend(start / GIGABYTE..end.div_ceil(GIGABYTE));
        for block in start / BLOCK..end.div_ceil(BLOCK) {
            let (from, to) = (block * BLOCK, (block + 1) * BLOCK);
            if *start <= from && to <= *end {
                blocks += 1;
            } else {
                level3.insert(block);
                pages += (to.min(*end) - from.max(*start)) / PAGE;
            }
        }
    }
    let tables = 1 + level2.len() + level3.len();
    format!("CASXI_TABLES direct={tables},{blocks},{pages}")
}

/// The records that the contracts give for the records `got` of a cold
/// boot, the image `[image.0, image.1)` and the build-id `build`: the boot
/// and start records, the records of the tree and of the boot memory map as
/// the build wrote them, once they agree with each other, the direct map and
/// the eight allocations of the model, the self-check and the end record.
fn expected(got: &[String], image: (u64, u64), build: &str) -> Vec<String> {
    let tree = got.iter().find(|record| record.starts_with("CASXI_DTB "));
    let tree = tree.expect("the record of the tree");
    let (banks, firmware) = (ranges(got, "RAM"), ranges(got, "RESERVED"));
    let bytes: u64 = banks.iter().map(|(start, end)| end - start).sum();
    assert_eq!(field(tree, "banks"), banks.len() as u64, "{tree}");
    assert_eq!(field(tree, "ram"), bytes, "{tree}");
    let address = field(tree, "address");
    let mut excluded = firmware.clone();
    excluded.extend([image, (address, address + field(tree, "bytes"))]);
    let mut free = usable(&banks, &excluded);
    let pages = free.iter().map(|(start, end)| (end - start) / PAGE).sum();
    let record = DEFAULT_CAPACITIES.encode();
    let capacities = validate_capacities(&record, pages, TABLE_POOL, CPUS, OTHER_PAGES);
    let capacities = capacities.expect("the default record passes its checks");
    let mut out = Vec::from(head(build));
    out.push(tree.clone());
    out.extend(banks.iter().map(|bank| range("RAM", *bank)));
    out.extend(firmware.iter().map(|span| range("RESERVED", *span)));
    out.push(tables(&free));
    for (name, allocation) in NAMES.iter().zip(capacities.allocations()) {
        let size = allocation.pages * PAGE;
        let fit = free.iter_mut().find(|(start, end)| end - *start >= size);
        let fit = fit.unwrap_or_else(|| panic!("no usable range holds the {name}"));
        let kind = format!("ALLOCATION name={name} pages={}", allocation.pages);
        out.push(range(&kind, (fit.0, fit.0 + size)));
        fit.0 += size;
    }
    out.extend([CHECK.to_string(), "CASXI_RESUMED".to_string()]);
    out
}

/// The boot and start records of the build with the build-id `build`.
fn head(build: &str) -> [String; 2] {
    [
        format!("CASXI_BOOT kernel=krepi board=raspberry-pi-5 el=1 build={build}"),
        "CASXI_TEST image=pi5-object-table".to_string(),
    ]
}

/// The three cold boots of a board run wrote the same records, and those
/// are the records that the contracts give for the board and the ELF.
#[test]
#[ignore = "reads a board run from KREPI_PI5_OBJECT_TABLE_RUN and its ELF from KREPI_PI5_OBJECT_TABLE_ELF"]
fn a_board_run_carves_the_allocations_of_the_contract() {
    let elf = read("KREPI_PI5_OBJECT_TABLE_ELF", None);
    let boots: Vec<Vec<String>> = (0..3)
        .map(|boot| format!("cold-boot-{boot}.bin"))
        .map(|name| records(&read("KREPI_PI5_OBJECT_TABLE_RUN", Some(&name))))
        .collect();
    for (boot, records) in boots.iter().enumerate().skip(1) {
        assert_eq!(records, &boots[0], "cold boot {boot} against cold boot 0");
    }
    let image = (symbol(&elf, "__text_start"), symbol(&elf, "__image_end"));
    assert_eq!(boots[0], expected(&boots[0], image, &build_id(&elf)));
}

/// On the 8 GB model with the image and the tree of the tests, the model
/// gives the records that the build writes with the direct map and the boot
/// wiring.
#[test]
fn the_model_gives_the_records_of_the_boot_wiring() {
    let map = super::map();
    let mut table = super::ownership(&map).unwrap();
    let carved = super::carve_with(&mut table, &super::allocations(), |_| {}).unwrap();
    let build = "0123456789abcdef0123456789abcdef01234567";
    let (tree, image) = (map.boot_ranges()[1], super::IMAGE);
    let bytes = super::kernel_tree("").len();
    let ram = map.described_bytes();
    let mut got = Vec::from(head(build));
    got.push(format!(
        "CASXI_DTB address={:#018x} bytes={bytes} banks=3 ram={ram}",
        tree.start
    ));
    for (kind, spans) in [("RAM", map.ram()), ("RESERVED", map.firmware_ranges())] {
        got.extend(
            spans
                .iter()
                .map(|span| range(kind, (span.start, span.end().unwrap()))),
        );
    }
    let mut set = Tables::<DIRECT_MAP_TABLES, true>::new([[0; ENTRIES]; DIRECT_MAP_TABLES]);
    let mut direct = Counts::new();
    let mut plan = Counted {
        plan: direct_map(&mut set, &map, 0x1000_0000, 40).unwrap(),
        counts: &mut direct,
    };
    while plan.next_step().is_some() {}
    got.push(format!(
        "CASXI_TABLES direct={},{},{}",
        direct.tables, direct.blocks, direct.pages
    ));
    for (name, carved) in NAMES.iter().zip(carved) {
        let kind = format!("ALLOCATION name={name} pages={}", carved.size() / PAGE);
        got.push(range(
            &kind,
            (carved.start(), carved.start() + carved.size()),
        ));
    }
    got.extend([CHECK.to_string(), "CASXI_RESUMED".to_string()]);
    let image = (image.start, image.start + image.size);
    assert_eq!(expected(&got, image, build), got);
}

/// With the exclusions of the prototype on the 8 GB model, the model of the
/// direct map gives the counts of the page-tables contract; and a block that
/// two ranges share has one table.
#[test]
fn the_model_counts_the_direct_map_of_the_contract() {
    let map = super::map();
    let bank = |span: &Span| (span.start, span.end().unwrap());
    let banks: Vec<(u64, u64)> = map.ram().iter().map(bank).collect();
    let excluded = [(0, 0x8_0000), (0x8_0000, 0x1a_7000), (0x20_0000, 0x21_3ad4)];
    let counts = tables(&usable(&banks, &excluded));
    assert_eq!(counts, "CASXI_TABLES direct=11,4092,581");
    let shared = [(0x1000, 0x3000), (0x5000, 0x40_0000)];
    assert_eq!(tables(&shared), "CASXI_TABLES direct=3,1,509");
}

/// The model of the usable ranges cuts whole pages out of each bank and
/// keeps the banks apart.
#[test]
fn the_model_cuts_whole_pages_out_of_each_bank() {
    let banks = [(0x800, 0x1_0000), (0x1_0000, 0x2_0000)];
    let excluded = [(0x2001, 0x2002), (0x0, 0x1800), (0x1_f000, 0x3_0000)];
    let ranges = [(0x3000, 0x1_0000), (0x1_0000, 0x1_f000)];
    assert_eq!(usable(&banks, &excluded), ranges);
}
