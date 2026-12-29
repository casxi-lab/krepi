//! The tests of the case whose root makes the operations of the ABI: its records
//! in their order, each self-check with no failure, and its end by a halt of the
//! core.
//!
//! Feature: krepi.kernel.dispatch

use super::*;

/// The records of a good run after the start record, in their order, for the
/// bundle of [`judged`].
const RECORDS: [&str; 12] = [
    "CASXI_PUBLISH start=0x0000000040291000 pages=2",
    "CASXI_EL0 entry=0x0000004000001000 stack=0x0000004000200000 asid=1",
    "CASXI_CHECK name=root-capabilities failures=0x0000000000000000",
    "CASXI_CHECK name=call-status failures=0x0000000000000000",
    "CASXI_CHECK name=call-results failures=0x0000000000000000",
    "CASXI_CHECK name=call-entries failures=0x0000000000000000",
    "CASXI_CHECK name=call-state failures=0x0000000000000000",
    "CASXI_CHECK name=time failures=0x0000000000000000",
    "CASXI_CHECK name=stack-depth failures=0x0000000000000000",
    "",
    "CASXI_DISPATCH_HALT",
    "CASXI_HALTED",
];
/// The place in [`RECORDS`] of the first record of the halt.
const HALT: usize = 9;

/// The checks of the judgment that read a record after the start record.
const READING: [&str; 10] = [
    "run 1 transcript",
    "run 1 publication",
    "run 1 root entry",
    "run 1 root-capabilities",
    "run 1 call-status",
    "run 1 call-results",
    "run 1 call-entries",
    "run 1 call-state",
    "run 1 time",
    "run 1 stack-depth",
];

/// The checks of one run whose transcript is the start record and `records`,
/// for a bundle whose directory gives the root entry `0x4000001000` and an RX
/// segment of two pages at its second page.
fn judged(records: &[&str]) -> Vec<Check> {
    let mut all: Vec<&[u8]> = vec![b"CASXI_TEST image=dispatch"];
    all.extend(records.iter().map(|record| record.as_bytes()));
    let transcript = lines(&all);
    let run = Run {
        receipt: image_receipt(&transcript, Machine::Virt),
        transcript,
    };
    let mut symbols = symbols();
    let values = [0x40_0000_1000, 0x4029_1000, 2];
    symbols.extend(ROOT_DIRECTORY.map(str::to_string).into_iter().zip(values));
    let disassembly = "0000000040206020 <__el0_return>:\n\
                       40206020:      \tmsr\tTTBR0_EL1, x1\n\
                       4020608c:      \teret\n";
    let case = case("dispatch");
    judge_records(
        case,
        IMAGE_SHA256,
        &symbols,
        None,
        Some(disassembly),
        &[run],
    )
}

/// One good run passes, each record and each self-check a check of its own.
#[test]
fn the_records_of_a_good_run_pass() {
    let checks = judged(&RECORDS);
    assert_eq!(failed(&checks), Vec::<&str>::new());
    let names: Vec<&str> = checks.iter().map(|check| check.name.as_str()).collect();
    let last = [
        "runs",
        "identical transcripts",
        "switch without TLB invalidation",
    ];
    assert_eq!(names, [&["run 1 receipt"][..], &READING, &last].concat());
    let dispatch = case("dispatch");
    assert_eq!((dispatch.runs, dispatch.machine), (1, Machine::Virt));
}

/// Without any one record, or with any two neighbours exchanged, the transcript
/// is not that of the case, and every check of a record fails with it.
#[test]
fn a_missing_record_and_another_order_fail() {
    for at in 0..RECORDS.len() {
        let mut missing = RECORDS.to_vec();
        missing.remove(at);
        assert_eq!(failed(&judged(&missing)), READING, "without {at}");
    }
    for at in 1..RECORDS.len() {
        let mut exchanged = RECORDS;
        exchanged.swap(at - 1, at);
        assert_eq!(failed(&judged(&exchanged)), READING, "{at} before");
    }
}

/// A self-check that reports a failure fails its own check alone, whichever the
/// call is whose bit it sets.
#[test]
fn a_failed_self_check_fails_alone() {
    for at in 2..HALT {
        for bit in [0, 10, 33] {
            let wrong = format!("{:#018x}", 1_u64 << bit);
            let record = RECORDS[at].replace("0x0000000000000000", &wrong);
            let mut records = RECORDS;
            records[at] = &record;
            assert_eq!(failed(&judged(&records)), [READING[at + 1]], "{record}");
        }
    }
}

/// Each of these ends fails after any number of the records from the entry to EL0
/// on, unless both give the good run: a halt of the core with its two records, the
/// panic of the image, an exception at EL1, the last record of a halt alone, the
/// two records exchanged and the end of the other images.
#[test]
fn a_halt_that_is_not_the_end_of_the_program_fails() {
    let ends: [&[&str]; 6] = [
        &["", "CASXI_DISPATCH_HALT", "CASXI_HALTED"],
        &[
            "",
            "CASXI_PANIC kernel state missing",
            "CASXI_PANIC_LOCATION file=src/transition.rs line=1 column=1",
            "CASXI_HALTED",
        ],
        &["", "CASXI_EXCEPTION vector=4 class=sync", "CASXI_HALTED"],
        &["CASXI_HALTED"],
        &["", "CASXI_HALTED", "CASXI_DISPATCH_HALT"],
        &["CASXI_RESUMED"],
    ];
    for end in ends {
        for kept in 2..=RECORDS.len() {
            let records = [&RECORDS[..kept], end].concat();
            let good = records == RECORDS;
            let expected: &[&str] = if good { &[] } else { &READING };
            assert_eq!(failed(&judged(&records)), expected, "{kept} and {end:?}");
        }
    }
}
