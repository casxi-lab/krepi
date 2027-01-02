//! The tests of the case whose children end, of its user faults, its self-checks and its halt.
//!
//! Feature: krepi.kernel.process-lifecycle

use super::creation::{self, judged};

/// The records of the user faults of a good run, after `CASXI_ENTRY vector=8 `.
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

/// The names of the checks of [`RECORDS`], and then of the self-checks.
const NAMES: &str = "guard-read execute-data unmapped misaligned undefined cycle-counter breakpoint hypercall abort sentinel-write software-step \
     notified state fault sentinel others reaped refused alive counts ended-threads stack-depth root-kill";

/// The records of a good run after the start record.
fn records() -> Vec<String> {
    let checks = Vec::from_iter(NAMES.split(' ').skip(RECORDS.len()));
    let mut records = creation::records(&checks, 0, 0);
    let faults = RECORDS.map(|record| format!("CASXI_ENTRY vector=8 {record}"));
    records.splice(2..2, faults);
    records.pop();
    records.extend(["", "CASXI_DISPATCH_HALT", "CASXI_HALTED"].map(str::to_string));
    records
}

/// A good run passes. It fails without any record, with any two neighbours exchanged, and with
/// the self-check of a program that has faulted, wherever that is.
#[test]
fn the_records_of_a_run_are_those_of_the_case_in_their_order() {
    let panic = "CASXI_CHECK name=program-fault failures=0x0000000000000001";
    let good = records();
    let fails = |records: Vec<String>| !judged("process-faults", &records).is_empty();
    assert!(!fails(good.clone()));
    for at in 0..good.len() {
        let [mut missing, mut exchanged, mut panicked] = [0; 3].map(|_| good.clone());
        missing.remove(at);
        exchanged.swap(at.saturating_sub(1), at);
        panicked.insert(at, panic.to_string());
        let failed = [missing, exchanged, panicked].map(fails);
        assert_eq!(failed, [true, at > 0, true], "{at}");
    }
}

/// Another value in a record fails the check of that record alone, and so does another
/// address in each place of it. The `FAR` of a fault without an address is not judged.
#[test]
fn each_value_of_a_record_is_judged() {
    let good = records();
    for (at, name) in NAMES.split(' ').enumerate() {
        let (record, own) = (&good[2 + at], [format!("run 1 {name}")]);
        let failed = |other: String| {
            let mut records = good.clone();
            records[2 + at] = other;
            judged("process-faults", &records)
        };
        // The first word of an entry, and the first two of a self-check, name the record.
        let naming = if at < RECORDS.len() { 1 } else { 2 };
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
