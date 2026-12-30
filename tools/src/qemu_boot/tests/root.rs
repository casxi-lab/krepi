//! The tests of the case `root-boot`: its records before the
//! self-checks, the identity of its runs and the disassembly of the return
//! to EL0.
//!
//! Feature: krepi.kernel.user-execution

use super::*;

/// The publication record of a good run: two pages from the second page of
/// the boot bundle of [`symbols`].
const PUBLISH: &[u8] = b"CASXI_PUBLISH start=0x0000000040291000 pages=2";
/// The record of the entry to EL0 of a good run.
const EL0: &[u8] = b"CASXI_EL0 entry=0x0000004000001000 stack=0x0000004000200000 asid=1";
/// The self-checks of the root, of its two first capabilities at first, and that
/// of the image, the depth of the stack.
const NAMES: [&str; 7] = [
    "root-handles",
    "first-registers",
    "boot-information",
    "bundle-directory",
    "root-segments",
    "virtual-counter",
    "stack-depth",
];
/// The disassembly of a return to EL0 without a TLB invalidation.
const DISASSEMBLY: &str = "0000000040206020 <__el0_return>:\n\
                           40206020:      \tmsr\tTTBR0_EL1, x1\n\
                           40206024:      \tisb\n\
                           4020608c:      \teret\n";

/// The transcript of a run with the records `publish` and `el0` and the
/// self-checks of the image with no failure.
fn transcript(publish: &[u8], el0: &[u8]) -> Vec<u8> {
    let checks = NAMES.map(|name| format!("CASXI_CHECK name={name} failures=0x{:016x}", 0));
    let mut records: Vec<&[u8]> = vec![b"CASXI_TEST image=root-boot", publish, el0];
    records.extend(checks.iter().map(String::as_bytes));
    records.push(b"CASXI_RESUMED");
    lines(&records)
}

/// The checks of the runs of `transcripts` with the disassembly
/// `disassembly`, for a bundle whose directory gives the root entry
/// `0x4000001000` and an RX segment of two pages at its second page.
fn judged(transcripts: &[&[u8]], disassembly: Option<&str>) -> Vec<Check> {
    let run = |transcript: &&[u8]| Run {
        receipt: image_receipt(transcript, Machine::Virt),
        transcript: transcript.to_vec(),
    };
    let runs: Vec<Run> = transcripts.iter().map(run).collect();
    let mut symbols = symbols();
    let values = [0x40_0000_1000, 0x4029_1000, 2];
    symbols.extend(ROOT_DIRECTORY.map(str::to_string).into_iter().zip(values));
    judge_records(
        case("root-boot"),
        IMAGE_SHA256,
        &symbols,
        None,
        disassembly,
        &runs,
    )
}

/// The names of the failed checks of three runs of `transcript`, joined.
fn thrice(transcript: &[u8]) -> String {
    failed(&judged(&[transcript; 3], Some(DISASSEMBLY))).join(", ")
}

/// Three identical good runs pass, each record and self-check a check of
/// its own, then the runs, their identity and the switch.
#[test]
fn three_identical_runs_that_enter_the_root_pass() {
    let good = transcript(PUBLISH, EL0);
    assert_eq!(thrice(&good), "");
    let checks = judged(&[good.as_slice()], Some(DISASSEMBLY));
    let names: Vec<&str> = checks.iter().map(|check| check.name.as_str()).collect();
    assert_eq!(
        names,
        [
            "run 1 receipt",
            "run 1 transcript",
            "run 1 publication",
            "run 1 root entry",
            "run 1 root-handles",
            "run 1 first-registers",
            "run 1 boot-information",
            "run 1 bundle-directory",
            "run 1 root-segments",
            "run 1 virtual-counter",
            "run 1 stack-depth",
            "runs",
            "identical transcripts",
            "switch without TLB invalidation",
        ]
    );
    let root = case("root-boot");
    assert_eq!((root.runs, root.machine), (3, Machine::Virt));
    assert_eq!(case_inputs(root), Vec::new());
}

/// A publication of other pages than those of the RX segment of the
/// directory, inside the boot bundle or outside it, or not of the
/// contract's form fails its check in every run.
#[test]
fn a_publication_other_than_the_rx_segment_fails() {
    for publish in [
        &b"CASXI_PUBLISH start=0x0000000040292000 pages=2"[..],
        b"CASXI_PUBLISH start=0x0000000040291000 pages=1",
        b"CASXI_PUBLISH start=0x0000000040290800 pages=1",
        b"CASXI_PUBLISH start=0x0000000040295000 pages=2",
        b"CASXI_PUBLISH start=0x000000004028f000 pages=1",
        b"CASXI_PUBLISH start=0x0000000040291000 pages=0",
        b"CASXI_PUBLISH start=0x0000000040291000 pages=02",
        b"CASXI_PUBLISH start=0x00000000402910A0 pages=1",
        b"CASXI_PUBLISH start=0x0000000040291000",
    ] {
        let failed = thrice(&transcript(publish, EL0));
        let expected = "run 1 publication, run 2 publication, run 3 publication";
        assert_eq!(failed, expected, "{}", publish.escape_ascii());
    }
}

/// An entry other than the root entry of the directory, inside the root's
/// segments or outside them, another stack top or ASID, or a record not of
/// the contract's form fails its check in every run.
#[test]
fn an_entry_to_el0_other_than_the_contract_fails() {
    for el0 in [
        &b"CASXI_EL0 entry=0x0000004000002000 stack=0x0000004000200000 asid=1"[..],
        b"CASXI_EL0 entry=0x0000004000000ff8 stack=0x0000004000200000 asid=1",
        b"CASXI_EL0 entry=0x00000040001ef000 stack=0x0000004000200000 asid=1",
        b"CASXI_EL0 entry=0x0000004000001000 stack=0x00000040001ff000 asid=1",
        b"CASXI_EL0 entry=0x0000004000001000 stack=0x0000004000200000 asid=2",
        b"CASXI_EL0 entry=0x0000004000001000 stack=0x0000004000200000 asid=1 cpu=0",
        b"CASXI_EL0 entry=0x4000001000 stack=0x0000004000200000 asid=1",
    ] {
        let failed = thrice(&transcript(PUBLISH, el0));
        let expected = "run 1 root entry, run 2 root entry, run 3 root entry";
        assert_eq!(failed, expected, "{}", el0.escape_ascii());
    }
}

/// The publication must come before the entry to EL0, the runs must be
/// identical, and the return must switch the tables without a TLB
/// invalidation, by a disassembly that is known.
#[test]
fn the_order_the_identity_and_the_switch_are_required() {
    let swapped = thrice(&transcript(EL0, PUBLISH));
    assert!(swapped.starts_with("run 1 transcript, run 1 publication, run 1 root entry"));
    let good = transcript(PUBLISH, EL0);
    let other = transcript(b"CASXI_PUBLISH start=0x0000000040292000 pages=2", EL0);
    let checks = judged(
        &[good.as_slice(), other.as_slice(), good.as_slice()],
        Some(DISASSEMBLY),
    );
    assert_eq!(
        failed(&checks),
        ["run 2 publication", "identical transcripts"]
    );
    let invalidated = DISASSEMBLY.replace("isb", "tlbi\tvmalle1");
    for disassembly in [None, Some(invalidated.as_str())] {
        let checks = judged(&[good.as_slice(); 3], disassembly);
        assert_eq!(failed(&checks), ["switch without TLB invalidation"]);
    }
}

/// A failure of one of the two first capabilities of the root, bits 0 and 1, or of
/// the endpoint bound to its thread, bit 2, and
/// a depth of 0, bit 0, or above the limit, bit 1, each fail their check, and so
/// does a transcript without the record or with it after the end of the root.
#[test]
fn the_two_handles_and_the_depth_of_the_stack_are_required() {
    let good = String::from_utf8(transcript(PUBLISH, EL0)).expect("ASCII");
    for name in ["root-handles", "stack-depth"] {
        let record = format!("CASXI_CHECK name={name} failures=0x{:016x}\r\n", 0);
        assert!(good.contains(&record));
        for bits in 1..8 {
            let wrong = format!("CASXI_CHECK name={name} failures=0x{bits:016x}\r\n");
            let failed = thrice(good.replace(&record, &wrong).as_bytes());
            assert_eq!(failed, format!("run 1 {name}, run 2 {name}, run 3 {name}"));
        }
        let missing = good.replace(&record, "");
        for transcript in [missing.clone(), missing + &record] {
            let failed = thrice(transcript.as_bytes());
            assert!(failed.starts_with("run 1 transcript, "), "{failed}");
            assert!(failed.contains(&format!("run 1 {name}, ")), "{failed}");
        }
    }
}

/// The directory of a bundle gives the root entry and the address and the
/// pages of its one RX segment; a bundle without the magic, without its
/// entries or with two RX segments gives none.
#[test]
fn the_directory_gives_the_entry_and_the_one_rx_segment() {
    let mut bundle = vec![0; 0x4000];
    bundle[..8].copy_from_slice(b"KREPIBB1");
    bundle[12] = 3;
    bundle[32..40].copy_from_slice(&0x40_0000_1040u64.to_le_bytes());
    for (index, (access, offset, memory)) in [
        (1u8, 0x1000u64, 0x1234u64),
        (2, 0x3000, 0x10),
        (3, 0x3000, 0x20),
    ]
    .into_iter()
    .enumerate()
    {
        let at = 64 + 48 * index;
        (bundle[at], bundle[at + 4]) = (1, access);
        bundle[at + 8..at + 16].copy_from_slice(&offset.to_le_bytes());
        bundle[at + 24..at + 32].copy_from_slice(&memory.to_le_bytes());
    }
    let values = root_directory(&bundle, 0x4029_0000);
    assert_eq!(values, Ok([0x40_0000_1040, 0x4029_1000, 2]));
    let mut two = bundle.clone();
    two[64 + 48 + 4] = 1;
    let mut short = bundle.clone();
    short[14] = 1;
    for wrong in [&two, &short, &bundle[1..].to_vec()] {
        assert!(root_directory(wrong, 0x4029_0000).is_err());
    }
}
