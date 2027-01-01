//! The tests of the case of budgets, scheduling, calls and waits: the records of the boot
//! of its root, the self-checks of its program and of the image, and its end.
//!
//! Feature: krepi.kernel.scheduling
//! Feature: krepi.kernel.ipc
//! Feature: krepi.kernel.waits

use super::creation::each_is_required;

/// The self-checks of `budget-schedule`, in the order of their records.
const CHECKS: [&str; 13] = [
    "ipc-round-trip",
    "ipc-transfer",
    "ipc-loan",
    "wait-sources",
    "revoked",
    "refused",
    "wait-timeout",
    "wait-set",
    "wait-signal",
    "preemption",
    "exhausted",
    "control-reserve",
    "stack-depth",
];

/// Each record is required, and each self-check without a failure of its first bit or of
/// a later one.
#[test]
fn each_self_check_is_required_with_no_failure() {
    each_is_required("budget-schedule", &CHECKS, [0, 1]);
}
