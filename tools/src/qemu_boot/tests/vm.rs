//! The test of the case whose root uses private memory: its records in their order,
//! each self-check with no failure, and its end by the program.
//!
//! Feature: krepi.kernel.private-memory

use super::creation::each_is_required;

/// The self-checks of the program in their order, and that of the image.
const NAMES: [&str; 21] = [
    "first-region",
    "first-commit",
    "unused-registers",
    "bad-arguments",
    "reserve",
    "commit",
    "decommit",
    "mprotect",
    "release",
    "overlap",
    "bounds",
    "no-execution",
    "many-pages",
    "denied-accesses",
    "returned-pages",
    "long-release",
    "page-limits",
    "region-limits",
    "quota",
    "quota-returned",
    "stack-depth",
];

/// Each record is required, and each self-check without a failure of its first step or
/// of a later one.
#[test]
fn each_self_check_is_required_with_no_failure() {
    each_is_required("vm", &NAMES, [0, 12]);
}
