---
source: cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78
paths:
  - xtask/src/formal/premises.rs
  - xtask/src/formal/premises/tests.rs
  - xtask/src/formal/registry.rs
  - xtask/src/formal/legacy/impact_tests.rs
destination:
  - xtask/src/formal/premises.rs
  - xtask/src/formal/registry.rs
  - xtask/src/formal/guard.rs
treatment: ported
features: none
---

# Porting record: xtask/src/formal/premises.rs

## Summary

The text check of the premises of the proof gate of the CAS project: a
premise is a hypothesis of a target that restates a theorem of another
target over its own generated types, and the check compares it with what it
restates from the Lean sources alone. Taken are `problems`,
`premise_problems`, `provider` and `text_problems` (lines 51 to 283),
`Side`, `reached`, `may_refer`, `may_name` and `imported` (lines 287 to
423), the reading of declarations (lines 426 to 637), of names and of
binders (lines 641 to 804) and `premise_statement` (lines 843 to 861); the
fields of `Premise` in `registry.rs` (lines 72 to 88); and the rule that a
change of a premise needs a review, here a rule of
[`cargo xtask formal guard`](../formal-verification.md#guard). It is
released under the MIT License as part of krepi, as the
[porting conventions](../conventions/porting.md#licensing-of-ported-code)
state for the tooling taken from the CAS project.

## Changes

- The name of a declaration does not give its module: a namespace of krepi
  is spread over several files. The check reads the declarations of every
  hand-written module once, finds each by its full name and refuses a
  name that is declared twice, but by private declarations of two modules. A
  copy has the name of its original in the namespace of the premise.
- The type of a theorem of krepi is its statement, a constant that
  `statements.json` names. The check compares the body of the premise with
  that of the statement, a `def` of the type `Prop` each, character by
  character but for white space, so the names that a quantifier binds, the
  types of its binders and the hypotheses before it are compared with the
  rest. The CAS project read the binders and the statement of the theorem
  itself, and let a premise leave out the types of its binders. White space
  counts where it can carry a meaning, as in a string or after a `let`.
- The originals are in the modules that reach the generated definitions of
  the proving target alone, as the base round finds them, in place of its
  proof modules: the statement side of krepi may not import a proof.
- The rules of the registry are apart from the check of the text
  (`registry::premise_rules`): both targets are formal, and a premise is
  registered once. New rules of the text check: the theorem has a proved
  statement in `statements.json`; the module of the premise is not a proof
  module, where the CAS project required one, so that the statement hash
  covers it; a proof module of the target imports it, so that the stage of
  the target holds it; it reaches the generated modules of the target alone;
  it holds premises of one provider alone, and no two copies and parameters
  of a premise share a name; and no copy may read a parameter, which only the
  premise binds.
- The Lean text is read through the tokens of `lean.rs` in place of a
  scanner of its own, to which every line that starts with documentation, an
  attribute or `#` began a command. Here a line begins one only when it
  begins outside comments, strings and brackets, at the first column, and has
  the keyword of a command after its documentation, attributes and modifiers.
  What else follows a declaration, such as a documented constructor or a `#`
  command, belongs to it, so that a copy may be refused for it, but never
  passes without it. A declaration also has the attributes, the modifiers
  and the lines `open … in` and `set_option … in` before its keyword, which
  the CAS project left out.
- Scopes are followed as Lean opens and closes them, `section`, `mutual` and
  names of several parts among them. A file is refused where a scope begins
  or ends within a line or ends under another name, where a name has a
  letter that the tokens leave out, or where Lean may read other tokens than
  `lean.rs`, as in `//-1`, `]'a'` and `2def`.

## Tests carried over

The tests of `xtask/src/formal/premises/tests.rs` are in `premises.rs` where
the table names no other file.

| CAS project test | krepi test | Expected values |
| --- | --- | --- |
| `declarations_include_their_documentation_and_end_at_the_next_command`, line 149 | The same name | The text of a declaration begins at the `open … in` before it; more declarations are read |
| `names_keep_the_dot_of_names_resolved_by_their_type`, line 179 | The same name | Unchanged; more names are read |
| `a_faithful_premise_passes`, line 198 | The same name | Unchanged, on a premise and a statement that are both a `def` |
| `copies_are_compared_as_whole_declarations`, line 209 | The same name | Unchanged; a copy that is not declared is added |
| `premises_restate_the_statement_with_the_registered_parameters`, line 237 | The same name | One problem names the statement, whatever part of the body differs |
| `the_copies_are_exactly_the_definitions_the_statement_reaches`, line 293 | The same name | Unchanged; what both sides import is no original |
| `no_other_declaration_of_one_side_may_carry_a_name_of_the_statement`, line 331 | The same name | Unchanged; a module that only the provider imports is added |
| `the_registry_entries_of_a_premise_are_checked`, line 404 | The same name in `registry.rs`, and `the_theorem_and_the_module_of_a_premise_are_checked` | The texts are krepi's; a premise in a proof module is a problem, not the reverse |
| `new_premises_need_review` of `legacy/impact_tests.rs`, line 393 | The same name in `guard.rs` | One rule names the premise and its target |
| `changed_and_removed_premises_need_review` of `legacy/impact_tests.rs`, line 417 | The same name in `guard.rs` | One rule names the premise and its target; every field is changed once |

New are `a_copy_that_the_scan_cannot_follow_differs`,
`the_premises_of_two_providers_are_in_two_modules`,
`a_name_that_two_modules_declare_fails` and
`each_committed_statement_is_found_by_its_name`, which reads the committed
Lean project, `inventory::tests::the_text_of_a_premise_is_compared_in_the_check`,
and `base::tests::the_premises_are_compared_outside_the_lanes` and
`base::tests::a_merge_without_the_conclusion_of_the_premises_is_not_verified`.

## Behaviour changes

- The check of the text has a unit of its own in the gate, `premises`, in
  the base round of the qualification job and of a run without a part, over
  every premise of the registry. In the CAS project a run checked the
  premises of its targets and failed without naming a unit. Test:
  `base::tests::the_premises_are_compared_outside_the_lanes`.
- `cargo xtask formal check` still refuses a target with premises, which
  keep the rules and the text, since the gate does not compare their
  elaborated terms. Test: `registry::tests::non_empty_premises_are_refused`.

## Hardware evidence to re-obtain

None: the check reads text on the host.

## Not carried over

- The check of the elaborated terms: `Link`, `links`, `gate_checks`,
  `PRINTER`, `terms_source`, `parse_terms`, `Names`, `generated_names`,
  `difference` and `compare` (lines 865 to 1378), with the tests
  `the_elaborated_sides_agree_up_to_the_identified_names`,
  `each_side_prints_its_terms` and
  `the_gate_checks_the_premises_of_the_targets_it_runs` (lines 465 to 672).
- `theorem_statement` (lines 823 to 839): the statement of a theorem of
  krepi is a definition of its own.
