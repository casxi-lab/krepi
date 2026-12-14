//! The tests of the cases of the context component: the self-checks of the
//! context switch before the exception record of the FP/SIMD trap at EL1
//! that ends it, and the self-checks of the refused contexts and of their
//! control.
//!
//! Feature: krepi.kernel.context

use super::*;

/// The self-checks of `context-switch`, in the order of their records.
const CHECKS: [&str; 5] = [
    "first-clear",
    "first-defaults",
    "round-compare",
    "rounds",
    "eager-fp",
];

/// The exception record of a good run of `context-switch`: the trap at
/// `krepi_test_fp_site` of [`symbols`].
const FP_RECORD: &str = "CASXI_EXCEPTION vector=4 ESR=0x000000001fe00000 ELR=0x0000000040201160 FAR=0x0000000000000000 SPSR=0x00000000200003c5 class=fp";

/// The transcript of a run with the start record, the self-checks of the
/// case with `masks`, an empty line, `record` and `last`.
fn transcript(masks: [u64; 5], record: &str, last: &str) -> Vec<u8> {
    let mut all = vec!["CASXI_TEST image=context-switch".to_string()];
    let checks = CHECKS.iter().zip(masks);
    all.extend(checks.map(|(name, mask)| format!("CASXI_CHECK name={name} failures={mask:#018x}")));
    all.extend([String::new(), record.to_string(), last.to_string()]);
    lines(&all.iter().map(String::as_bytes).collect::<Vec<_>>())
}

/// A run of `context-switch` passes with its five self-checks with no
/// failure and then the trap at the site, each a check of its own; a
/// failed self-check, a trap of another class or elsewhere, and a
/// transcript of another shape fail.
#[test]
fn the_self_checks_come_before_the_trap_that_ends_the_run() {
    let good = transcript([0; 5], FP_RECORD, "CASXI_HALTED");
    let checks = judge_one("context-switch", good, Machine::Virt);
    assert_eq!(failed(&checks), Vec::<&str>::new());
    let names: Vec<&str> = checks.iter().map(|check| check.name.as_str()).collect();
    assert_eq!(
        names,
        [
            "run 1 receipt",
            "run 1 transcript",
            "run 1 first-clear",
            "run 1 first-defaults",
            "run 1 round-compare",
            "run 1 rounds",
            "run 1 eager-fp",
            "run 1 exception 1",
            "runs",
        ]
    );
    let judged = |masks, record: &str, last| {
        let checks = judge_one(
            "context-switch",
            transcript(masks, record, last),
            Machine::Virt,
        );
        failed(&checks).join(", ")
    };
    // Process 1 did not report `first-clear`, and process 0 found FPCR
    // other than the default.
    assert_eq!(
        judged([0x8000, 1, 0, 0, 0], FP_RECORD, "CASXI_HALTED"),
        "run 1 first-clear, run 1 first-defaults"
    );
    assert_eq!(
        judged([0, 0, 0b10, 0x10, 0b11], FP_RECORD, "CASXI_HALTED"),
        "run 1 round-compare, run 1 rounds, run 1 eager-fp"
    );
    let elsewhere = FP_RECORD.replace("ELR=0x0000000040201160", "ELR=0x0000000040201164");
    let brk = FP_RECORD
        .replace("ESR=0x000000001fe00000", "ESR=0x00000000f2000000")
        .replace("class=fp", "class=brk");
    for record in [elsewhere, brk] {
        assert_eq!(judged([0; 5], &record, "CASXI_HALTED"), "run 1 exception 1");
    }
    // The run must halt at the trap, after the checks.
    let every = "run 1 transcript, run 1 first-clear, run 1 first-defaults, run 1 round-compare, run 1 rounds, run 1 eager-fp, run 1 exception 1";
    assert_eq!(judged([0; 5], FP_RECORD, "CASXI_RESUMED"), every);
    let mut early: Vec<&[u8]> = vec![
        b"CASXI_TEST image=context-switch",
        b"",
        FP_RECORD.as_bytes(),
    ];
    let records: Vec<String> = (CHECKS.iter())
        .map(|name| format!("CASXI_CHECK name={name} failures={:#018x}", 0))
        .collect();
    early.extend(records.iter().map(String::as_bytes));
    early.push(b"CASXI_HALTED");
    let checks = judge_one("context-switch", lines(&early), Machine::Virt);
    assert_eq!(failed(&checks).join(", "), every);
}

/// The self-checks of `context-validate`, in the order of their records:
/// that of the supervisor, then those of the three refused cases and of
/// the control of the image.
const REFUSED: [&str; 5] = [
    "fault-records",
    "refused-pc",
    "refused-sp",
    "refused-pstate",
    "control-exit",
];

/// The transcript of a run of `context-validate` with the start record,
/// the self-checks with `masks` and `CASXI_RESUMED`.
fn refused_transcript(masks: [u64; 5]) -> Vec<u8> {
    let mut all = vec!["CASXI_TEST image=context-validate".to_string()];
    let checks = REFUSED.iter().zip(masks);
    all.extend(checks.map(|(name, mask)| format!("CASXI_CHECK name={name} failures={mask:#018x}")));
    all.push("CASXI_RESUMED".to_string());
    lines(&all.iter().map(String::as_bytes).collect::<Vec<_>>())
}

/// A run of `context-validate` passes with its five self-checks with no
/// failure and `CASXI_RESUMED`, each a check of its own, and with no
/// exception record; a failed self-check fails its own check, and a refused
/// context that halts the image with a panic fails every check.
#[test]
fn the_refused_contexts_end_with_the_checks_of_their_cases() {
    let checks = judge_one(
        "context-validate",
        refused_transcript([0; 5]),
        Machine::Virt,
    );
    assert_eq!(failed(&checks), Vec::<&str>::new());
    let names: Vec<&str> = checks.iter().map(|check| check.name.as_str()).collect();
    assert_eq!(
        names,
        [
            "run 1 receipt",
            "run 1 transcript",
            "run 1 fault-records",
            "run 1 refused-pc",
            "run 1 refused-sp",
            "run 1 refused-pstate",
            "run 1 control-exit",
            "runs",
        ]
    );
    // The second case left a trace, the third record had an address, and
    // the control did not reach its trace.
    let checks = judge_one(
        "context-validate",
        refused_transcript([0b1_0000_0000, 0, 0b1000, 0, 0b100]),
        Machine::Virt,
    );
    assert_eq!(
        failed(&checks).join(", "),
        "run 1 fault-records, run 1 refused-sp, run 1 control-exit"
    );
    let halted = lines(&[
        b"CASXI_TEST image=context-validate",
        b"",
        b"CASXI_PANIC context: ProgramCounter",
        b"CASXI_PANIC_LOCATION file=boards/qemu-virt/examples/el0/mod.rs line=280 column=41",
        b"CASXI_HALTED",
    ]);
    let checks = judge_one("context-validate", halted, Machine::Virt);
    assert_eq!(
        failed(&checks).join(", "),
        "run 1 transcript, run 1 fault-records, run 1 refused-pc, run 1 refused-sp, run 1 refused-pstate, run 1 control-exit"
    );
}
