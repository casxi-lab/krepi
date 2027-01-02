//! The tests of the two cases whose children end, `process-faults` and `process-end`, of their
//! user faults, their self-checks and their halt.
//!
//! Feature: krepi.kernel.process-lifecycle

use super::creation::{self, judged};

/// The records of the user faults of a good run of `process-faults`, the first also of `process-end`, after `CASXI_ENTRY vector=8 `.
const RECORDS: [&str; 11] = [
    "ESR=0x0000000092000007 ELR=0x0000004020000044 FAR=0x00000040201fbff8 class=data-abort cause=1 ec=0x24 address=0x00000040201fbff8",
    "ESR=0x000000008200000f ELR=0x00000040201ffff0 FAR=0x00000040201ffff0 class=instruction-abort cause=4 ec=0x20 address=0x00000040201ffff0",
    "ESR=0x0000000082000005 ELR=0x0000007ffffff000 FAR=0x0000007ffffff000 class=instruction-abort cause=3 ec=0x20 address=0x0000007ffffff000",
    "ESR=0x000000008a000000 ELR=0x000000402000005a FAR=0x000000402000005a class=pc-alignment cause=5 ec=0x22 address=0x000000402000005a",
    "ESR=0x0000000002000000 ELR=0x0000004020000060 FAR=0x000000402000005a class=unknown cause=6 ec=0x00 address=none",
    "ESR=0x000000006230e41b ELR=0x0000004020000068 FAR=0x000000402000005a class=trapped-access cause=7 ec=0x18 address=none",
    "ESR=0x00000000f2000076 ELR=0x0000004020000070 FAR=0x000000402000005a class=breakpoint cause=8 ec=0x3c address=none",
    "ESR=0x0000000002000000 ELR=0x0000004020000078 FAR=0x000000402000005a class=unknown cause=6 ec=0x00 address=none",
    "ESR=0x00000000f2000001 ELR=0x0000004020000080 FAR=0x000000402000005a class=breakpoint cause=8 ec=0x3c address=none",
    "ESR=0x000000009200004f ELR=0x0000004020000094 FAR=0x0000000040260000 class=data-abort cause=2 ec=0x24 address=0x0000000040260000",
    "ESR=0x00000000ca000022 ELR=0x0000004020000030 FAR=0x0000000040260000 class=other cause=9 ec=0x32 address=none",
];

/// Each case, the number of its user faults, and the names of the checks of their records and
/// then of the self-checks, among which that of [`SETTLE`] has its own form.
const CASES: [(&str, usize, &str); 2] = [
    (
        "process-faults",
        11,
        "guard-read execute-data unmapped misaligned undefined cycle-counter breakpoint hypercall abort sentinel-write software-step \
         notified state fault sentinel others reaped refused alive counts ended-threads stack-depth root-kill",
    ),
    (
        "process-end",
        1,
        "guard-read kept exited notified late closed again rounds began killed sentinel silent outcome returned reused denied baseline \
         peers observer all-gone expiry CASXI_SETTLE ended-threads stack-depth root-exit",
    ),
];
/// A good record of that form.
const SETTLE: &str = "CASXI_SETTLE waits=32 alone=1 together=1";

/// The records of a good run after the start record.
fn records((_, faults, names): (&str, usize, &str)) -> Vec<String> {
    let checks = Vec::from_iter(names.split(' ').skip(faults));
    let mut records = creation::records(&checks, 0, 0);
    if let Some(at) = checks.iter().position(|name| *name == "CASXI_SETTLE") {
        records[2 + at] = SETTLE.to_string();
    }
    let faults = RECORDS[..faults].iter();
    records.splice(
        2..2,
        faults.map(|record| format!("CASXI_ENTRY vector=8 {record}")),
    );
    records.pop();
    records.extend(["", "CASXI_DISPATCH_HALT", "CASXI_HALTED"].map(str::to_string));
    records
}

/// A good run passes. It fails without any record, the self-check before the exit of the root
/// among them, with any two neighbours exchanged, and with the self-check of a program that
/// has faulted, as the root does when its exit returns, wherever that is.
#[test]
fn the_records_of_a_run_are_those_of_the_case_in_their_order() {
    let panic = "CASXI_CHECK name=program-fault failures=0x0000000000000001";
    for case in CASES {
        let good = records(case);
        let fails = |records: Vec<String>| !judged(case.0, &records).is_empty();
        assert!(!fails(good.clone()));
        for at in 0..good.len() {
            let [mut missing, mut exchanged, mut panicked] = [0; 3].map(|_| good.clone());
            missing.remove(at);
            exchanged.swap(at.saturating_sub(1), at);
            panicked.insert(at, panic.to_string());
            let failed = [missing, exchanged, panicked].map(fails);
            assert_eq!(failed, [true, at > 0, true], "{} {at}", case.0);
        }
    }
}

/// Another value in a record fails the check of that record alone, and so does another
/// address in each place of it. The `FAR` of a fault without an address is not judged.
#[test]
fn each_value_of_a_record_is_judged() {
    for case in CASES {
        let good = records(case);
        for (at, name) in case.2.split(' ').enumerate() {
            let (record, own) = (&good[2 + at], [format!("run 1 {name}")]);
            if record == SETTLE {
                continue;
            }
            let failed = |other: String| {
                let mut records = good.clone();
                records[2 + at] = other;
                judged(case.0, &records)
            };
            // The first word of an entry, and the first two of a self-check, name the record.
            let naming = if at < case.1 { 1 } else { 2 };
            for word in record.split(' ').skip(naming) {
                let (head, last) = word.split_at(word.len() - 1);
                let other = format!("{head}{}", if last == "1" { 2 } else { 1 });
                let free = word.starts_with("FAR=") && record.ends_with("none");
                let expected = if free { &[][..] } else { &own };
                let judged = failed(record.replacen(word, &other, 1));
                assert_eq!(judged, expected, "{other}");
            }
            if let Some((_, address)) = record.split_once("address=0x") {
                assert_eq!(failed(record.replace(address, "0000004020000000")), own);
            }
        }
    }
}

/// The record of the transition that ends many waits has at least 32 of them and two times,
/// of any length. Another number of waits, no time and another form fail its check alone.
#[test]
fn the_times_of_a_transition_are_written_and_have_no_limit() {
    let good = records(CASES[1]);
    let at = good.iter().position(|record| record == SETTLE).unwrap();
    let failed = |record: &str| {
        let mut records = good.clone();
        records[at] = format!("CASXI_SETTLE {record}");
        judged("process-end", &records)
    };
    for record in [
        "waits=63 alone=18446744073709551615 together=1",
        "waits=63 alone=1 together=18446744073709551615",
    ] {
        assert!(failed(record).is_empty(), "{record}");
    }
    for record in [
        "waits=31 alone=1 together=1",
        "waits=63 alone=0 together=1",
        "waits=63 alone=1 together=0",
        "waits=63 alone=1",
        "waits=63 alone=0x1 together=1",
        "waits=63 together=1 alone=1",
        "waits=63 alone=1 together=1 more=1",
    ] {
        assert_eq!(failed(record), ["run 1 CASXI_SETTLE"], "{record}");
    }
}
