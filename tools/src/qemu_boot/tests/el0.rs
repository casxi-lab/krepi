//! The tests of the case of processes at EL0: its page and entry records,
//! its self-checks and the shape of its transcript.
//!
//! Feature: krepi.kernel.user-execution

use super::*;

/// The records of a good run of `el0-processes` between its start record
/// and its self-checks.
const RECORDS: [&str; 19] = [
    "CASXI_PAGE asid=1 va=0x0000004000004000 pa=0x00000000401d6000",
    "CASXI_PAGE asid=2 va=0x0000004000004000 pa=0x00000000401e8000",
    "CASXI_ENTRY vector=8 ESR=0x0000000056000000 ELR=0x00000040000012b0 FAR=0x0000000000000000 class=svc",
    "CASXI_ENTRY vector=8 ESR=0x0000000056000001 ELR=0x00000040000012c0 FAR=0x0000000000000000 class=svc",
    "CASXI_ENTRY vector=9 ESR=0x0000000056000000 ELR=0x000000400000120c FAR=0x0000000000000000 class=irq",
    "CASXI_CHECK name=partner failures=0x0000000000000000",
    "CASXI_ENTRY vector=8 ESR=0x0000000092000007 ELR=0x00000040000012dc FAR=0x00000040001efff8 class=data-abort cause=1 ec=0x24 address=0x00000040001efff8",
    "CASXI_ENTRY vector=8 ESR=0x000000009200004f ELR=0x00000040000012e8 FAR=0x000000004025d000 class=data-abort cause=2 ec=0x24 address=0x000000004025d000",
    "CASXI_ENTRY vector=8 ESR=0x000000008200000f ELR=0x00000040001fffb0 FAR=0x00000040001fffb0 class=instruction-abort cause=4 ec=0x20 address=0x00000040001fffb0",
    "CASXI_ENTRY vector=8 ESR=0x0000000082000005 ELR=0x0000007ffffff000 FAR=0x0000007ffffff000 class=instruction-abort cause=3 ec=0x20 address=0x0000007ffffff000",
    "CASXI_ENTRY vector=8 ESR=0x000000008a000000 ELR=0x000000400000131e FAR=0x000000400000131e class=pc-alignment cause=5 ec=0x22 address=0x000000400000131e",
    "CASXI_ENTRY vector=8 ESR=0x000000006232f805 ELR=0x0000004000001328 FAR=0x000000400000131e class=trapped-access cause=7 ec=0x18 address=none",
    "CASXI_ENTRY vector=8 ESR=0x000000006230e41b ELR=0x0000004000001330 FAR=0x000000400000131e class=trapped-access cause=7 ec=0x18 address=none",
    "CASXI_ENTRY vector=8 ESR=0x00000000f2000076 ELR=0x0000004000001338 FAR=0x000000400000131e class=breakpoint cause=8 ec=0x3c address=none",
    "CASXI_ENTRY vector=8 ESR=0x0000000002000000 ELR=0x0000004000001340 FAR=0x000000400000131e class=unknown cause=6 ec=0x00 address=none",
    "CASXI_ENTRY vector=8 ESR=0x000000001fe00000 ELR=0x0000004000001348 FAR=0x000000400000131e class=other cause=9 ec=0x07 address=none",
    "CASXI_ENTRY vector=8 ESR=0x000000006232f801 ELR=0x0000004000001350 FAR=0x000000400000131e class=trapped-access cause=7 ec=0x18 address=none",
    "CASXI_ENTRY vector=8 ESR=0x000000006230e419 ELR=0x0000004000001358 FAR=0x000000400000131e class=trapped-access cause=7 ec=0x18 address=none",
    "CASXI_ENTRY vector=8 ESR=0x000000006220c00b ELR=0x0000004000001360 FAR=0x000000400000131e class=trapped-access cause=7 ec=0x18 address=none",
];

/// The symbols of the image and the values of its bundle directory: the
/// image from `0x4020_0000`, the bundle after it, the sentinel in its data,
/// an RX segment of two pages at the root's first page and the RW segment
/// at its fourth.
fn processes_symbols() -> Vec<(String, u64)> {
    [
        (SENTINEL_SYMBOL, 0x4025_d000),
        ("__boot_bundle_start", 0x402c_0000),
        ("__boot_bundle_end", 0x402c_6000),
        ("__text_start", 0x4020_0000),
        ("__image_end", 0x402c_0000),
        ("code start", 0x40_0000_1000),
        ("code end", 0x40_0000_3000),
        ("data start", 0x40_0000_4000),
    ]
    .map(|(name, value)| (name.to_string(), value))
    .to_vec()
}

/// The transcript of a run with `records` and the self-checks of the case
/// with no failure.
fn transcript(records: &[String]) -> Vec<u8> {
    let Judgment::Processes(_, End::Resumed(names)) = case("el0-processes").judgment else {
        panic!("the case of processes")
    };
    let mut all = vec!["CASXI_TEST image=el0-processes".to_string()];
    all.extend_from_slice(records);
    all.extend(
        names
            .iter()
            .map(|name| format!("CASXI_CHECK name={name} failures=0x{:016x}", 0)),
    );
    all.push("CASXI_RESUMED".to_string());
    lines(&all.iter().map(String::as_bytes).collect::<Vec<_>>())
}

/// The checks of one run of `transcript`.
fn judged(transcript: &[u8]) -> Vec<Check> {
    let run = Run {
        receipt: image_receipt(transcript, Machine::Virt),
        transcript: transcript.to_vec(),
    };
    let case = case("el0-processes");
    judge_records(case, IMAGE_SHA256, &processes_symbols(), None, None, &[run])
}

/// The good records with record `index` replaced by `record`.
fn with(index: usize, record: &str) -> Vec<String> {
    let mut records = RECORDS.map(str::to_string).to_vec();
    records[index] = record.to_string();
    records
}

/// A good run passes, with a check for its receipt, its transcript, each
/// record and each self-check, then the runs.
#[test]
fn a_run_with_the_records_of_the_contract_passes() {
    let checks = judged(&transcript(&RECORDS.map(str::to_string)));
    assert_eq!(failed(&checks), Vec::<&str>::new());
    let names: Vec<&str> = checks.iter().map(|check| check.name.as_str()).collect();
    assert_eq!(names.len(), 2 + 19 + 14 + 1);
    assert_eq!(
        names[..6],
        [
            "run 1 receipt",
            "run 1 transcript",
            "run 1 page asid 1",
            "run 1 page asid 2",
            "run 1 svc",
            "run 1 svc-immediate"
        ]
    );
    assert_eq!(
        [names[6], names[7], names[20], names[21], names[35]],
        [
            "run 1 timer-irq",
            "run 1 partner",
            "run 1 debug-channel",
            "run 1 own-value",
            "runs"
        ]
    );
}

/// A record that departs from the contract fails its own check and no
/// other.
#[test]
fn a_record_other_than_the_contract_fails_its_check() {
    let entry = |esr: &str, elr: &str, far: &str, rest: &str| {
        format!("CASXI_ENTRY vector=8 ESR=0x{esr} ELR=0x{elr} FAR=0x{far} {rest}")
    };
    let cases = [
        (1, RECORDS[0].replace("asid=1", "asid=2"), "page asid 2"),
        (
            0,
            RECORDS[0].replace("0x0000004000004000", "0x0000004000005000"),
            "page asid 1",
        ),
        (
            0,
            RECORDS[0].replace("0x00000000401d6000", "0x0000000040201000"),
            "page asid 1",
        ),
        (
            0,
            RECORDS[0].replace("0x00000000401d6000", "0x00000000401d6008"),
            "page asid 1",
        ),
        (2, RECORDS[2].replace("56000000", "56000002"), "svc"),
        (
            2,
            RECORDS[2].replace("ELR=0x00000040000012b0", "ELR=0x00000040000032b0"),
            "svc",
        ),
        (
            3,
            RECORDS[3].replace("class=svc", "class=other"),
            "svc-immediate",
        ),
        (4, RECORDS[4].replace("vector=9", "vector=8"), "timer-irq"),
        (
            5,
            RECORDS[5].replace("0000000000000000", "0000000000000004"),
            "partner",
        ),
        (6, RECORDS[6].replace("01efff8", "01f0008"), "guard-read"),
        (
            6,
            RECORDS[6].replace("address=0x00000040001efff8", "address=none"),
            "guard-read",
        ),
        (6, RECORDS[6].replace("cause=1", "cause=2"), "guard-read"),
        (6, RECORDS[6].replace("92000007", "9200000f"), "guard-read"),
        (
            7,
            RECORDS[7].replace("4025d000", "4025d008"),
            "sentinel-write",
        ),
        (
            7,
            RECORDS[7].replace("9200004f", "9200000f"),
            "sentinel-write",
        ),
        (8, RECORDS[8].replace("ec=0x20", "ec=0x21"), "execute-data"),
        (
            9,
            entry(
                "82000005",
                "0000007fffffe000",
                "0000007fffffe000",
                "class=instruction-abort cause=3 ec=0x20 address=0x0000007fffffe000",
            ),
            "branch-unmapped",
        ),
        (10, RECORDS[10].replace("131e", "131c"), "branch-misaligned"),
        (
            11,
            RECORDS[11].replace("6232f805", "6232f807"),
            "physical-timer",
        ),
        (
            11,
            RECORDS[11].replace("address=none", "address=0x000000400000131e"),
            "physical-timer",
        ),
        (
            13,
            RECORDS[13].replace("f2000076", "f2000077"),
            "breakpoint",
        ),
        (14, RECORDS[14].replace("cause=6", "cause=9"), "undefined"),
        (
            15,
            RECORDS[15].replace("class=other", "class=unknown"),
            "fp-trap",
        ),
        (
            18,
            entry(
                "0000000002000000",
                "0000004000001360",
                "000000400000131e",
                "class=unknown cause=6 ec=0x00 address=none",
            ),
            "debug-channel",
        ),
        (
            18,
            RECORDS[18].replace(" address=none", ""),
            "debug-channel",
        ),
    ];
    for (index, record, label) in cases {
        let checks = judged(&transcript(&with(index, &record)));
        assert_eq!(
            failed(&checks),
            [format!("run 1 {label}").as_str()],
            "{record}"
        );
    }
}

/// A transcript with a record missing, one more or another start record
/// fails its transcript and every record check; a failed self-check fails
/// its check.
#[test]
fn a_transcript_of_another_shape_fails() {
    let mut fewer = RECORDS.map(str::to_string).to_vec();
    fewer.remove(5);
    let mut more = RECORDS.map(str::to_string).to_vec();
    more.insert(5, RECORDS[5].to_string());
    let renamed = transcript(&RECORDS.map(str::to_string));
    let renamed = String::from_utf8(renamed)
        .unwrap()
        .replace("image=el0-processes", "image=root-boot");
    for bad in [transcript(&fewer), transcript(&more), renamed.into_bytes()] {
        let checks = judged(&bad);
        let failed = failed(&checks);
        assert_eq!(failed.len(), 1 + 19 + 14, "{failed:?}");
        assert_eq!(failed[0], "run 1 transcript");
    }
    let good = String::from_utf8(transcript(&RECORDS.map(str::to_string))).unwrap();
    let bad = good.replace(
        "name=faults failures=0x0000000000000000",
        "name=faults failures=0x0000000000000001",
    );
    assert_eq!(failed(&judged(bad.as_bytes())), ["run 1 faults"]);
}

/// The directory values of a bundle: its RX and RW segments, or a failure
/// without one RX segment and an RW segment.
#[test]
fn the_segments_of_the_bundle_give_the_code_and_the_data() {
    let entry = |kind: u32, access: u32, memory: u64, address: u64| {
        let mut entry = [0u8; 48];
        entry[..4].copy_from_slice(&kind.to_le_bytes());
        entry[4..8].copy_from_slice(&access.to_le_bytes());
        entry[24..32].copy_from_slice(&memory.to_le_bytes());
        entry[32..40].copy_from_slice(&address.to_le_bytes());
        entry
    };
    let bundle = |entries: &[[u8; 48]]| {
        let mut bytes = b"KREPIBB1".to_vec();
        bytes.resize(64, 0);
        bytes[12..16].copy_from_slice(&(entries.len() as u32).to_le_bytes());
        entries
            .iter()
            .for_each(|entry| bytes.extend_from_slice(entry));
        bytes
    };
    let code = entry(1, 1, 0x1800, 0x40_0000_1000);
    let data = entry(1, 3, 0x100, 0x40_0000_4000);
    let good = bundle(&[code, entry(1, 2, 8, 0x40_0000_3000), data]);
    assert_eq!(
        segment_values(&good),
        Ok([0x40_0000_1000, 0x40_0000_2800, 0x40_0000_4000])
    );
    for bad in [
        bundle(&[code]),
        bundle(&[code, code, data]),
        bundle(&[entry(2, 1, 1, 1), data]),
    ] {
        assert!(segment_values(&bad).is_err());
    }
}

/// A run of `asid-reuse` passes with 256 rounds or more with ASID 1 and its
/// four self-checks, and fails its record with fewer rounds or another ASID.
#[test]
fn the_rounds_record_holds_256_rounds_with_asid_1() {
    let run = |rounds: &str| {
        let checks = ["release-order", "fresh-mapping", "own-value", "same-rounds"]
            .map(|name| format!("CASXI_CHECK name={name} failures=0x{:016x}", 0));
        let mut records = vec![
            "CASXI_TEST image=asid-reuse".to_string(),
            rounds.to_string(),
        ];
        records.extend(checks);
        records.push("CASXI_RESUMED".to_string());
        let transcript = lines(&records.iter().map(String::as_bytes).collect::<Vec<_>>());
        let run = Run {
            receipt: image_receipt(&transcript, Machine::Virt),
            transcript,
        };
        let case = case("asid-reuse");
        let checks = judge_records(case, IMAGE_SHA256, &processes_symbols(), None, None, &[run]);
        failed(&checks).join(", ")
    };
    assert_eq!(run("CASXI_ROUNDS rounds=256 asid=1"), "");
    assert_eq!(run("CASXI_ROUNDS rounds=300 asid=1"), "");
    for bad in [
        "rounds=255 asid=1",
        "rounds=256 asid=2",
        "rounds=0256 asid=1",
    ] {
        assert_eq!(run(&format!("CASXI_ROUNDS {bad}")), "run 1 rounds");
    }
}
