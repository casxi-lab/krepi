//! The qualification cases of krepi, held to the names that
//! `verification/qualification/cases.json` may have. The gate runs the cases
//! of that file, whatever they are: that none leaves it, changes its name or
//! loses its proof is a rule of krepi.

use std::collections::BTreeSet;

use serde_json::{Value, json};

use super::layout::PRODUCTION;
use crate::formal::qualify::{load_cases, units};

/// The cases kept from the CAS project, in its order.
const KEPT: [&str; 103] = [
    "str_from",
    "arithmetic",
    "checked",
    "integer-conversions",
    "option-combinators",
    "single-loop",
    "nested-loop",
    "split-loop",
    "loop-break-tail",
    "loop-break-branch",
    "iterator-adapters",
    "index-loop",
    "option-reference-eq",
    "trim-by-index",
    "vector-operations",
    "closure-parameter",
    "generic-trait",
    "ordered-maps",
    "shared-pointers",
    "recursion",
    "formatting",
    "floats",
    "binary64-bits",
    "binary64-values",
    "clock",
    "atomics",
    "observations",
    "slices",
    "field-interface",
    "polynomial-interface",
    "default-method",
    "default-self-call",
    "default-direct-call",
    "checks-before-loop",
    "return-before-loop",
    "flag-before-loop",
    "loop-in-branch",
    "placement-before-loop",
    "returns-then-helper",
    "owned-before-loop",
    "owned-then-helper",
    "coefficient-map",
    "registry-records",
    "registry-static-reference",
    "registry-str-names",
    "const-str-names",
    "static-str-table",
    "string-match",
    "string-literal-return",
    "enum-index-cast",
    "function-pointers",
    "series-summer",
    "error-conversion",
    "map-iteration",
    "map-reverse-iteration",
    "map-next-back",
    "map-entry",
    "map-last",
    "map-loop-charge",
    "map-next-back-charge",
    "term-walk",
    "map-term-walk",
    "carried-term-walk",
    "view-map-loop",
    "view-map-range",
    "view-index-loop",
    "view-value-join",
    "view-borrowed-helper",
    "view-map-helper",
    "monomial-order",
    "range-loop",
    "literal-variant-match",
    "registry-items",
    "subtrait-loop",
    "elimination-skeleton",
    "shared-term",
    "match-machine",
    "match-machine-arc",
    "term-layout-cut",
    "match-search",
    "strategy-data",
    "strategy-recursive",
    "strategy-loop",
    "indexed-field-sum",
    "collection-tree-copy",
    "collection-tree-map",
    "collection-tree-walk",
    "collection-tree-frame-enum",
    "string-bytes",
    "string-chars",
    "collection-tree-kinds",
    "collection-hand-traits",
    "collection-tree-keyed-frames",
    "collection-value-instance",
    "iterator-arena",
    "iterator-owned-stack",
    "generic-into-iterator-loop",
    "generic-into-iterator-step",
    "moving-if-join",
    "moving-if-helper",
    "unwrap-in-loop",
    "unwrap-in-helper",
    "division-walk",
];

/// The cases that krepi added, in the order of their arrival.
const NEW: [&str; 94] = [
    "cfg-shape",
    "const-generic",
    "r1-function-item-value",
    "r2-iterator-any",
    "r3-iterator-flatten",
    "r4-closure-callback",
    "r5-stop-path-borrow-join",
    "r6-same-enum-name",
    "r7-private-enum",
    "borrowed-view-by-value",
    "own-iterator-next",
    "slice-range-generic",
    "byte-string-slice",
    "const-array-repeat",
    "option-slice-join",
    "option-slice-arms",
    "byte-string-return",
    "const-bool-parameter",
    "nested-array-index",
    "plan-iterator-from-mut",
    "iterator-in-iterator",
    "iterator-driven-loop",
    "or-chain-let",
    "negation-flag",
    "or-chain-helper",
    "negation-in-condition",
    "element-enum-match",
    "element-enum-by-value",
    "repr-c-array-field",
    "capacity-at-new",
    "slice-is-empty",
    "nested-index-call",
    "fallible-constant",
    "negation-return",
    "option-array-by-value",
    "shared-table-read",
    "shared-table-join",
    "shared-storage-lengths",
    "table-of-mut-slices",
    "repr-c-enum-buffer",
    "generation-handle",
    "nested-enum-payload",
    "loop-through-mut-table",
    "u128-array-element",
    "align-attribute",
    "saved-context-frame",
    "try-then-indexed-writes",
    "u128-scaled-conversion",
    "link-walk-through-tables",
    "shared-table-loop",
    "staged-plan-results",
    "record-in-words",
    "chained-plan-steps",
    "sparse-copy-table",
    "nested-class-field",
    "source-in-record-update",
    "mut-table-lent-shared",
    "link-walk-with-mut-table",
    "components-in-one-write-set",
    "result-array-by-value",
    "plan-loop-descent",
    "enum-in-two-parts",
    "queue-neighbours-in-copies",
    "optional-registrations",
    "links-by-wait-kind",
    "fields-of-nested-elements",
    "r8-variant-named-bool",
    "r8-variant-named-result",
    "r9-lean-keyword-binding",
    "option-slice-call-in-value",
    "option-slice-literal-check",
    "option-slice-literal",
    "option-slice-helper",
    "record-from-constant",
    "slice-element-by-mut",
    "match-on-pairs",
    "borrowed-structure-in-field",
    "root-lent-in-parts",
    "plan-from-slice-element",
    "update-from-call",
    "queue-by-payload",
    "flags-with-lent-table",
    "match-on-two-integers",
    "constant-from-const-fn",
    "field-named-as-module",
    "shift-by-element",
    "write-by-link",
    "last-kept-option",
    "kept-on-error",
    "overwrite-in-arm",
    "borrow-lent-through-borrow",
    "borrow-lent-by-value",
    "phase-of-many-parts",
    "borrower-lent-in-field",
];

/// The units of these cases: each case and each theorem of a case.
const UNITS: usize = 200;

const COMMITTED: &str = include_str!("../../../verification/qualification/cases.json");

/// Checks that the cases of `text`, a `cases.json`, are [`KEPT`], then
/// [`NEW`], and that they have [`UNITS`] units.
fn check(text: &str) -> Result<(), String> {
    let cases = load_cases(text, &PRODUCTION)?;
    let names: Vec<&str> = cases.iter().map(|case| case.name.as_str()).collect();
    let frozen: Vec<&str> = KEPT.iter().chain(&NEW).copied().collect();
    if names != frozen {
        let place = (names.iter().zip(&frozen)).position(|(name, frozen)| name != frozen);
        let place = place.unwrap_or(names.len().min(frozen.len()));
        let [name, frozen] = [&names, &frozen].map(|list| list.get(place));
        return Err(format!("case {place} is {name:?}, not {frozen:?}"));
    }
    match units(&cases).len() {
        UNITS => Ok(()),
        units => Err(format!("the cases have {units} units, not {UNITS}")),
    }
}

#[test]
fn the_committed_case_list_is_frozen() {
    assert_eq!(check(COMMITTED), Ok(()));
    let frozen: BTreeSet<&str> = KEPT.iter().chain(&NEW).copied().collect();
    assert_eq!(frozen.len(), 197);
}

#[test]
fn a_case_that_leaves_changes_its_name_or_loses_its_proof_fails() {
    type Edit = fn(&mut Vec<Value>);
    let fewer = format!("the cases have {} units, not {UNITS}", UNITS - 1);
    let edits: [(Edit, &str); 4] = [
        (
            |cases| drop(cases.remove(1)),
            "case 1 is Some(\"checked\"), not Some(\"arithmetic\")",
        ),
        (
            |cases| cases.swap(1, 2),
            "case 1 is Some(\"checked\"), not Some(\"arithmetic\")",
        ),
        (
            |cases| cases[184]["name"] = json!("flags"),
            "case 184 is Some(\"flags\"), not Some(\"flags-with-lent-table\")",
        ),
        (
            |cases| drop(cases[1].as_object_mut().expect("a case").remove("proof")),
            &fewer,
        ),
    ];
    for (edit, problem) in edits {
        let mut file: Value = serde_json::from_str(COMMITTED).expect("JSON");
        edit(file["cases"].as_array_mut().expect("the cases"));
        assert_eq!(check(&file.to_string()), Err(problem.to_string()));
    }
}
