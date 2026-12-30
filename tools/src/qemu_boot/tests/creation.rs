//! The tests of the case whose root creates objects and two children: its
//! records in their order, those of the children among them, each self-check with
//! no failure, and its end by the program.
//!
//! Feature: krepi.kernel.creation

use super::*;

/// The self-checks of the program and of its children in their order, and that of
/// the image.
const NAMES: [&str; 18] = [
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
    "child-created",
    "child-image",
    "child-handles",
    "child-occupied",
    "stack-depth",
];

/// The records of a run after the start record, in which the self-check of the
/// place `failing` reports the mask `mask`, for the bundle of [`judged`].
fn records(failing: usize, mask: u64) -> Vec<String> {
    let mut records = vec![
        "CASXI_PUBLISH start=0x0000000040291000 pages=2".to_string(),
        "CASXI_EL0 entry=0x0000004000001000 stack=0x0000004000200000 asid=1".to_string(),
    ];
    for (at, name) in NAMES.iter().enumerate() {
        let mask = if at == failing { mask } else { 0 };
        records.push(format!("CASXI_CHECK name={name} failures={mask:#018x}"));
    }
    records.push("CASXI_RESUMED".to_string());
    records
}

/// The names of the failed checks of one run with `records`, for a bundle whose
/// directory gives the root entry `0x4000001000` and an RX segment of two pages
/// at its second page.
fn judged(records: &[String]) -> Vec<String> {
    let mut all: Vec<&[u8]> = vec![b"CASXI_TEST image=creation"];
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
    let (case, code) = (case("creation"), Some(disassembly));
    let checks = judge_records(case, IMAGE_SHA256, &symbols, None, code, &[run]);
    failed(&checks).into_iter().map(str::to_string).collect()
}

/// A good run passes; without any one record it fails; and a self-check that
/// reports a failure, of an endpoint or of a notification, fails its own check
/// alone.
#[test]
fn each_self_check_is_required_with_no_failure() {
    let good = records(0, 0);
    assert_eq!(judged(&good), Vec::<String>::new());
    for at in 0..good.len() {
        let mut missing = good.clone();
        missing.remove(at);
        assert!(!judged(&missing).is_empty(), "without {at}");
    }
    for (at, name) in NAMES.iter().enumerate() {
        for bit in [0, 32] {
            let failed = judged(&records(at, 1 << bit));
            assert_eq!(failed, [format!("run 1 {name}")], "{bit}");
        }
    }
    let creation = case("creation");
    assert_eq!((creation.runs, creation.machine), (1, Machine::Virt));
}
