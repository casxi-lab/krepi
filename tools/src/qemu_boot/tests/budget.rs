//! The tests of the case of budgets and scheduling: the self-checks of the
//! image, those of its call and of its waits among them, and its end.
//!
//! Feature: krepi.kernel.scheduling
//! Feature: krepi.kernel.ipc
//! Feature: krepi.kernel.waits

use super::*;

/// The self-checks of `budget-schedule`, in the order of their records.
const CHECKS: [&str; 10] = [
    "per-cpu",
    "exhausted",
    "preemption",
    "control-reserve",
    "stack-depth",
    "ipc-round-trip",
    "ipc-loan",
    "wait-signal",
    "wait-timeout",
    "wait-set",
];

/// The transcript of a run of `budget-schedule` with the start record, the
/// self-checks with `masks` and `CASXI_RESUMED`.
fn transcript(masks: [u64; 10]) -> Vec<u8> {
    let mut all = vec!["CASXI_TEST image=budget-schedule".to_string()];
    let checks = CHECKS.iter().zip(masks);
    all.extend(checks.map(|(name, mask)| format!("CASXI_CHECK name={name} failures={mask:#018x}")));
    all.push("CASXI_RESUMED".to_string());
    lines(&all.iter().map(String::as_bytes).collect::<Vec<_>>())
}

/// A run of `budget-schedule` passes with its ten self-checks with no
/// failure and `CASXI_RESUMED`, each a check of its own; a failed
/// self-check fails its own check, and a refused spawn, which halts the
/// image with a panic, fails every check.
#[test]
fn the_case_holds_its_ten_self_checks() {
    let checks = judge_one("budget-schedule", transcript([0; 10]), Machine::Virt);
    assert_eq!(failed(&checks), Vec::<&str>::new());
    let names: Vec<&str> = checks.iter().map(|check| check.name.as_str()).collect();
    assert_eq!(
        names,
        [
            "run 1 receipt",
            "run 1 transcript",
            "run 1 per-cpu",
            "run 1 exhausted",
            "run 1 preemption",
            "run 1 control-reserve",
            "run 1 stack-depth",
            "run 1 ipc-round-trip",
            "run 1 ipc-loan",
            "run 1 wait-signal",
            "run 1 wait-timeout",
            "run 1 wait-set",
            "runs",
        ]
    );
    // The control thread was chosen without credit, the interrupt at the end
    // of a period never came, the second reply passed, and a wait expired before
    // its deadline.
    let checks = judge_one(
        "budget-schedule",
        transcript([0, 1, 1, 0, 0, 16, 0, 0, 2, 0]),
        Machine::Virt,
    );
    assert_eq!(
        failed(&checks).join(", "),
        "run 1 exhausted, run 1 preemption, run 1 ipc-round-trip, run 1 wait-timeout"
    );
    let halted = lines(&[
        b"CASXI_TEST image=budget-schedule",
        b"",
        b"CASXI_PANIC spawn refused",
        b"CASXI_PANIC_LOCATION file=boards/qemu-virt/examples/budget-schedule.rs line=1 column=1",
        b"CASXI_HALTED",
    ]);
    let checks = judge_one("budget-schedule", halted, Machine::Virt);
    assert_eq!(
        failed(&checks).join(", "),
        "run 1 transcript, run 1 per-cpu, run 1 exhausted, run 1 preemption, run 1 control-reserve, run 1 stack-depth, run 1 ipc-round-trip, run 1 ipc-loan, run 1 wait-signal, run 1 wait-timeout, run 1 wait-set"
    );
}
