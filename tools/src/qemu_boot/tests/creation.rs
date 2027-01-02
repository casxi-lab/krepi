//! The tests of the case whose root creates objects and two children: its
//! records in their order, those of the children among them, each self-check with
//! no failure, and its end by the program. The case `vm` has the same test.
//!
//! Feature: krepi.kernel.creation

use super::*;

/// The self-checks of the program and of its children in their order, and that of
/// the image.
const NAMES: [&str; 20] = [
    "created",
    "denied",
    "quota",
    "occupied",
    "rounds",
    "staging",
    "registers",
    "child-denied",
    "child-quota",
    "child-staging",
    "child-refused",
    "child-image",
    "child-handles",
    "child-memory",
    "child-created",
    "child-image",
    "child-handles",
    "child-memory",
    "child-occupied",
    "stack-depth",
];

/// The records of a run after the start record with the self-checks `names`, of
/// which that of the place `failing` reports the mask `mask`, for the bundle of
/// [`judged`].
pub(super) fn records(names: &[&str], failing: usize, mask: u64) -> Vec<String> {
    let mut records = vec![
        "CASXI_PUBLISH start=0x0000000040291000 pages=2".to_string(),
        "CASXI_EL0 entry=0x0000004000001000 stack=0x0000004000200000 asid=1".to_string(),
    ];
    for (at, name) in names.iter().enumerate() {
        let mask = if at == failing { mask } else { 0 };
        records.push(format!("CASXI_CHECK name={name} failures={mask:#018x}"));
    }
    records.push("CASXI_RESUMED".to_string());
    records
}

/// The names of the failed checks of one run of the case `name` with `records`, for
/// a bundle whose directory gives the root entry `0x4000001000` and an RX segment of
/// two pages at its second page.
pub(super) fn judged(name: &str, records: &[String]) -> Vec<String> {
    let start = format!("CASXI_TEST image={name}");
    let mut all: Vec<&[u8]> = vec![start.as_bytes()];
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
    let (case, code) = (case(name), Some(disassembly));
    let checks = judge_records(case, IMAGE_SHA256, &symbols, None, code, &[run]);
    failed(&checks).into_iter().map(str::to_string).collect()
}

/// A good run of the case `image`, which has one, with the self-checks `names`
/// passes; without any one record, or with one more at any place, it fails; and a
/// self-check that reports a failure in one of the bits `bits` fails its own check alone.
pub(super) fn each_is_required(image: &str, names: &[&str], bits: [u32; 2]) {
    let good = records(names, 0, 0);
    assert_eq!(judged(image, &good), Vec::<String>::new());
    for at in 0..good.len() {
        let mut missing = good.clone();
        missing.remove(at);
        assert!(!judged(image, &missing).is_empty(), "without {at}");
    }
    for at in 0..=good.len() {
        let mut more = good.clone();
        more.insert(at, good[2].clone());
        assert!(!judged(image, &more).is_empty(), "with one more at {at}");
    }
    for (at, name) in names.iter().enumerate() {
        for bit in bits {
            let failed = judged(image, &records(names, at, 1 << bit));
            assert_eq!(failed, [format!("run 1 {name}")], "{bit}");
        }
    }
    let case = case(image);
    assert_eq!((case.runs, case.machine), (1, Machine::Virt));
}

/// Each record is required, and each self-check without a failure, of an endpoint or
/// of a notification.
#[test]
fn each_self_check_is_required_with_no_failure() {
    each_is_required("creation", &NAMES, [0, 32]);
}
