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

The two checks of the premises of the proof gate of the CAS project: a
premise is a hypothesis of a target that restates a theorem of another
target over its own generated types. The first compares it with what it
restates from the Lean sources alone, the second compares the terms that
Lean made of both. Taken for the first are `problems`,
`premise_problems`, `provider` and `text_problems` (lines 51 to 283),
`Side`, `reached`, `may_refer`, `may_name` and `imported` (lines 287 to
423), the reading of declarations (lines 426 to 637), of names and of
binders (lines 641 to 804) and `premise_statement` (lines 843 to 861); for
the second `Link`, `links`, `gate_checks`, `PRINTER`, `terms_source`,
`parse_terms`, `Names`, `generated_names`, `difference` and `compare` (lines
865 to 1378); the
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
  copy has below the namespace of the premise the path that its original has
  below that of the statement, since the definitions of a statement of krepi
  may have one name in two namespaces.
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
  (`registry::premise_rules`): both targets are formal and have no reviewed
  external declarations, and a premise is registered once. New rules of the
  text check: the theorem has a proved statement in `statements.json`;
  the module of the premise is not a proof
  module, where the CAS project required one, so that the statement hash
  covers it; a proof module of the target imports it, so that the stage of
  the target holds it; it reaches the generated modules of the target alone;
  it holds premises of one provider alone; no two copies of a premise share
  a full name, and a parameter shares its written name with no copy and no
  other parameter; no copy may read a parameter, which only the premise
  binds; and no other formal target lists the proof module of the theorem or
  one that imports the premise.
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
  `lean.rs`, as in `//-1`, `]'a'` and `2def`; the source rules share this
  reading (`Token::Unread` and `apart` of `lean.rs`).
- The terms are those of the proposition on the statement side: for the
  proving target the body of the statement, where the CAS project printed the
  type of the theorem; the audit of the target checks that this type is the
  statement. One Lean program prints either side of any premise: it imports
  Lean alone and reads the names, the namespaces of the layout and the module
  of that proposition, no proof, as data. That of the CAS project held the
  names and imported the modules, which could change what it printed.
- A matcher or another auxiliary definition prints as its value and an
  auxiliary theorem as its type, where the CAS project gave the names, which
  Lean 4.35.0 may take from an earlier definition of one file alone.
- The printer writes names by their segments and levels by their
  constructors, where that of the CAS project took what Lean shows, in which
  `?u + 1` is a level or a name, and a copy, a parameter or a generated
  declaration as what it is to both sides, where the CAS project rewrote the
  names, so that a real one could collide. It also prints the definitions of
  external declarations and of hand-written constants.
- The printed lines end with their count and are refused where one is
  missing, not whole or not in its place.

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
| `the_elaborated_sides_agree_up_to_the_identified_names`, line 465 | The same name | On what Lean printed for the modules in `fixtures/premises/`; names, levels and constants that could print alike and sides that are not whole are added, and constants that one stage gives another value |
| `each_side_prints_its_terms`, line 537 | The same name | One program and what it reads for each side; the hash of what the fixtures depend on and sides out of order are added |
| `the_gate_checks_the_premises_of_the_targets_it_runs`, line 561 | The same name in `run.rs`, and `the_merge_compares_what_both_targets_printed_of_a_premise` in `merge.rs` | A run that judges both targets, or the merge of the parts, compares them; a run of one compares nothing |
| `new_premises_need_review` of `legacy/impact_tests.rs`, line 393 | The same name in `guard.rs` | One rule names the premise and its target |
| `changed_and_removed_premises_need_review` of `legacy/impact_tests.rs`, line 417 | The same name in `guard.rs` | One rule names the premise and its target; every field is changed once |

New are `a_copy_that_the_scan_cannot_follow_differs`,
`the_premises_of_two_providers_are_in_two_modules`,
`a_name_that_two_modules_declare_fails`,
`two_copies_of_one_name_keep_the_namespaces_of_their_originals`,
`a_parameter_shares_its_name_with_no_copy_and_no_other_parameter`,
`an_original_outside_the_namespace_of_the_statement_keeps_its_name`,
`each_side_prints_the_copies_below_their_namespaces`,
`each_committed_statement_is_found_by_its_name` and
`each_committed_statement_has_a_faithful_premise`, which read the committed
Lean project, `inventory::tests::the_text_of_a_premise_is_compared_in_the_check`,
`base::tests::the_premises_are_compared_outside_the_lanes`,
`base::tests::a_merge_without_the_conclusion_of_the_premises_is_not_verified`,
`merge::tests::a_waiver_of_the_target_that_takes_a_premise_leaves_it_uncompared`,
`merge::tests::a_premise_of_a_rejected_target_leaves_the_merge_rejected` and
`a_restated_theorem_of_a_module_of_two_targets_fails`, with those of the terms
that a lane prints:
`comparator::tests::the_comparator_prints_the_premises_of_its_target_after_the_comparison`
and those after it, and in `merge.rs`
`the_terms_of_the_lane_and_of_the_target_are_the_same`,
`a_lane_without_the_terms_of_its_target_is_a_problem`,
`a_rejected_comparator_leaves_the_merge_rejected` and
`a_waived_target_needs_no_terms_of_its_lane`.

## Behaviour changes

- The check of the text has a unit of its own in the gate, `premises`, in
  the base round of the qualification job and of a run without a part, over
  every premise of the registry. In the CAS project a run checked the
  premises of its targets and failed without naming a unit. Test:
  `base::tests::the_premises_are_compared_outside_the_lanes`.
- Each target prints its side where it is judged, into the receipt, and the
  merge of the parts compares the sides. The CAS project compared them in one
  process, as a run of krepi without a part does. Test:
  `merge::tests::the_merge_compares_what_both_targets_printed_of_a_premise`.
- Each target prints its side again in the comparator run of its lane, from
  the build whose proofs the comparator judged, and the merge requires the
  same lines of both prints. The CAS project printed each side once. Test:
  `merge::tests::the_terms_of_the_lane_and_of_the_target_are_the_same`.
- A premise is not compared where a waiver covers the target that takes it,
  and a waiver of the other target alone leaves the merge without a
  conclusion; the CAS project had no waivers. Test:
  `merge::tests::a_waiver_of_the_target_that_takes_a_premise_leaves_it_uncompared`.

## Hardware evidence to re-obtain

None: the checks run on the host.

## Not carried over

- The terms of a target that an earlier run printed: the gate of krepi
  reuses nothing of another run.
- `theorem_statement` (lines 823 to 839): the statement of a theorem of
  krepi is a definition of its own.
