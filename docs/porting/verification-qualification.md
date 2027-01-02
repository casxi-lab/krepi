---
source: cas-project@f2d2fba26cbf09474e6df8e59650014ae58dec78
paths:
  - verification/qualification/Cargo.toml
  - verification/qualification/src/lib.rs
  - verification/qualification/cases.json
  - verification/Casxi/Qualification/Arithmetic.lean
  - verification/Casxi/Qualification/Checked.lean
  - verification/Casxi/Qualification/SingleLoop.lean
  - verification/externals/Qual/StrFrom/FunsExternal.lean
  - verification/externals/Qual/MatchMachineArc/FunsExternal.lean
  - verification/externals/Qual/MatchMachineArc/TypesExternal.lean
  - verification/externals/Qual/TermLayoutCut/FunsExternal.lean
  - verification/externals/Qual/TermLayoutCut/TypesExternal.lean
destination:
  - verification/qualification/
  - verification/Krepi/Qualification/Arithmetic.lean
  - verification/Krepi/Qualification/Checked.lean
  - verification/Krepi/Qualification/SingleLoop.lean
  - verification/externals/Qual/
treatment: ported
features: none
---

# Porting record: verification/qualification/

## Summary

The qualification of the proof gate of the CAS project, which records the
outcome of the pinned Charon and Aeneas on small code shapes:

- the qualification crate, one module per shape, with 103 of its 112 cases
  in `cases.json`: those whose expected external functions and types reach
  no `num-*` crate;
- the 3 proofs of those cases that the gate keeps, of the cases
  `arithmetic`, `checked` and `single-loop`;
- the 5 reviewed external declaration files of the 3 kept cases with a
  `models` directory, `str_from`, `match-machine-arc` and `term-layout-cut`.

They are taken because the expectations of these cases were worked out
against the behaviour of the tools and record which shapes they translate,
reject, or translate into Lean that does not type-check. The crate, the
cases, the proofs and the external declarations are released under the MIT
License as part of krepi, as the
[porting conventions](../conventions/porting.md#licensing-of-ported-code)
state for the tooling taken from the CAS project.

New in krepi, and not taken from the CAS project:

- the 35 cases after `division-walk` in `cases.json` and their modules at
  the end of `src/lib.rs`: `cfg-shape` and `const-generic`, one case for each
  of the items R1 to R7 of the
  [provable Rust subset](../conventions/provable-subset.md#constructs-and-alternatives),
  whose shapes follow the Examples there, `borrowed-view-by-value`,
  `own-iterator-next`, `slice-range-generic`, `byte-string-slice` and
  `const-array-repeat`, which record
  [code shapes](../domains/boot-platform/fdt/proof.md#code-shapes) of the
  device-tree module, `option-slice-join`, `option-slice-arms` and
  `byte-string-return`, which record two constructs of that module that the
  [provable Rust subset](../conventions/provable-subset.md#constructs-the-tools-do-not-support)
  lists among those that the tools do not support, and the alternative of
  the first, and `const-bool-parameter`, `nested-array-index`,
  `plan-iterator-from-mut`, `iterator-in-iterator` and
  `iterator-driven-loop`, which record
  [code shapes](../domains/memory/page-tables/proof.md#code-shapes) of the
  page-table module, and `or-chain-let`, `negation-flag`,
  `or-chain-helper`, `negation-in-condition`, `element-enum-match` and
  `element-enum-by-value`, which record three constructs of that module
  that the provable Rust subset lists among those that the tools do not
  support, each with its alternative, and `repr-c-array-field`, which
  records the layout of C that the table sets of that module take, and
  `capacity-at-new`, `slice-is-empty`, `nested-index-call`,
  `fallible-constant`, `negation-return` and `option-array-by-value`, which
  record shapes of the device-tree and page-table modules that their proof
  paths name after their lists of code shapes;
- the 5 cases after `option-array-by-value` in `cases.json` and their
  modules at the end of `src/lib.rs`: `shared-table-read`,
  `shared-table-join` and `shared-storage-lengths`, which record three
  constructs of the object-table module that the
  [provable Rust subset](../conventions/provable-subset.md#constructs-the-tools-do-not-support)
  lists among those that the tools do not support, and
  `table-of-mut-slices` and `repr-c-enum-buffer`, which record
  [code shapes](../domains/objects-capabilities/objects/proof.md#code-shapes)
  of that module, the first with the alternatives of the three;
- the 3 cases after `repr-c-enum-buffer` in `cases.json` and their modules
  at the end of `src/lib.rs`: `generation-handle`, `nested-enum-payload`
  and `loop-through-mut-table`, which record further
  [code shapes](../domains/objects-capabilities/objects/proof.md#code-shapes)
  of the object-table module;
- the 2 cases after `loop-through-mut-table` in `cases.json` and their
  modules at the end of `src/lib.rs`: `u128-array-element` and
  `align-attribute`, which record
  [code shapes](../domains/boot-platform/context/proof.md#code-shapes)
  of the context module;
- the 2 cases after `align-attribute` in `cases.json` and their modules at
  the end of `src/lib.rs`: `saved-context-frame` and
  `try-then-indexed-writes`, which record further
  [code shapes](../domains/boot-platform/context/proof.md#code-shapes) of
  the context module;
- the case after `try-then-indexed-writes` in `cases.json` and its module
  at the end of `src/lib.rs`: `u128-scaled-conversion`, which records the
  `u128` arithmetic of the
  [code shapes](../domains/scheduling/budget-ledger/proof.md#code-shapes)
  of the budget-ledger module;
- the 5 cases after `u128-scaled-conversion` in `cases.json` and their
  modules at the end of `src/lib.rs`: `link-walk-through-tables`,
  `staged-plan-results`, `record-in-words` and `chained-plan-steps`, which
  record [code shapes](../domains/objects-capabilities/capabilities/proof.md#code-shapes)
  of the capabilities module, and `shared-table-loop`, which records the
  construct in whose place the first of them stands;
- the 3 cases after `chained-plan-steps` in `cases.json` and their modules
  at the end of `src/lib.rs`: `sparse-copy-table`, `nested-class-field` and
  `source-in-record-update`, which record further
  [code shapes](../domains/scheduling/budget-ledger/proof.md#code-shapes)
  of the budget-ledger module;
- the 2 cases after `source-in-record-update` in `cases.json` and their modules
  at the end of `src/lib.rs`: `mut-table-lent-shared` and
  `link-walk-with-mut-table`, which record code shapes of the
  [waits](../domains/ipc-waits/waits/proof.md#code-shapes) and
  [IPC](../domains/ipc-waits/ipc/proof.md#code-shapes) modules;
- the case after `link-walk-with-mut-table` in `cases.json` and its module
  at the end of `src/lib.rs`: `components-in-one-write-set`, which records a
  further code shape of the IPC module;
- the 2 cases after `components-in-one-write-set` in `cases.json` and their
  modules at the end of `src/lib.rs`: `result-array-by-value` and
  `plan-loop-descent`, which record further
  [code shapes](../domains/objects-capabilities/capabilities/proof.md#code-shapes)
  of the capabilities module;
- the case after `plan-loop-descent` in `cases.json` and its module at the end
  of `src/lib.rs`: `enum-in-two-parts`, which records no shape of a kernel
  module but two extractions of one enumeration whose definitions are
  imported together, as those of the targets of the objects, budget-ledger
  and capabilities components are
  ([R6](../conventions/provable-subset.md#r6-enumeration-names-across-targets));
- the 3 cases after `enum-in-two-parts` in `cases.json` and their
  modules at the end of `src/lib.rs`: `queue-neighbours-in-copies`,
  `optional-registrations` and `links-by-wait-kind`, which record further
  [code shapes](../domains/ipc-waits/waits/proof.md#code-shapes) of the waits
  module, the last two for its wait sets;
- the case after `links-by-wait-kind` in `cases.json` and its module at the
  end of `src/lib.rs`: `fields-of-nested-elements`, which records a further
  code shape of the wait sets of the waits module;
- the 3 cases after `fields-of-nested-elements` in `cases.json` and their
  modules at the end of `src/lib.rs`: `r8-variant-named-bool`,
  `r8-variant-named-result` and `r9-lean-keyword-binding`, which record the
  items [R8](../conventions/provable-subset.md#r8-variants-named-like-a-type-of-lean)
  and [R9](../conventions/provable-subset.md#r9-bindings-named-like-a-keyword-of-lean)
  of the provable subset;
- the 4 cases after `r9-lean-keyword-binding` in `cases.json` and their
  modules at the end of `src/lib.rs`: `option-slice-call-in-value`,
  `option-slice-literal-check`, `option-slice-literal` and
  `option-slice-helper`, which record how far the construct of
  `option-slice-join` reaches and a second alternative to it;
- the 3 cases after `option-slice-helper` in `cases.json` and their modules
  at the end of `src/lib.rs`: `record-from-constant`, `slice-element-by-mut`
  and `match-on-pairs`, which record further code shapes of the
  [IPC](../domains/ipc-waits/ipc/proof.md#code-shapes) module;
- the 3 cases after `match-on-pairs` in `cases.json` and their modules at
  the end of `src/lib.rs`: `borrowed-structure-in-field`,
  `root-lent-in-parts` and `plan-from-slice-element`, which record code
  shapes of the kernel root and of the
  [creation](../domains/objects-capabilities/creation/proof.md#code-shapes)
  module;
- the 3 cases after `plan-from-slice-element` in `cases.json` and their modules
  at the end of `src/lib.rs`: `update-from-call`, `queue-by-payload` and
  `flags-with-lent-table`, which record further
  [code shapes](../domains/ipc-waits/waits/proof.md#code-shapes) of the waits
  module;
- the 2 cases after `flags-with-lent-table` in `cases.json` and their modules
  at the end of `src/lib.rs`: `match-on-two-integers`, which records the
  [code shape](../domains/runtime-sdk/dispatch/proof.md#code-shapes) of the
  dispatch table, and `constant-from-const-fn`, which records how the
  [creation](../domains/objects-capabilities/creation/proof.md#code-shapes)
  module empties a staging record;
- the case after `constant-from-const-fn` in `cases.json` and its module at the
  end of `src/lib.rs`: `field-named-as-module`, which records a form that the
  [provable subset](../conventions/provable-subset.md) excludes;
- the 5 cases after `field-named-as-module` in `cases.json` and their modules at
  the end of `src/lib.rs`: `shift-by-element`, `write-by-link`,
  `last-kept-option`, `kept-on-error` and `overwrite-in-arm`, which record
  [code shapes](../domains/memory/vm/proof.md#code-shapes) of the vm module;
- the 2 cases after `overwrite-in-arm` in `cases.json` and their modules at the
  end of `src/lib.rs`: `borrow-lent-through-borrow` and `borrow-lent-by-value`,
  which record a form that the
  [provable subset](../conventions/provable-subset.md) excludes, and the form in
  its place;
- the 2 cases after `borrow-lent-by-value` in `cases.json` and their modules at
  the end of `src/lib.rs`: `phase-of-many-parts`, which records a
  [code shape](../domains/objects-capabilities/lifecycle/proof.md#code-shapes)
  of the process lifecycle, and `borrower-lent-in-field`, which records a form
  that the provable subset excludes;
- the reviewed external types of `r7-private-enum`,
  `verification/externals/Qual/R7PrivateEnum/TypesExternal.lean`;
- the definitions in `verification/Krepi/Qualification/Models/`
  (`Arc.lean` and `FromStr.lean`), which the external declarations of
  `str_from`, `match-machine-arc` and `term-layout-cut` use. They are
  written from the types that those declarations need and from the
  documentation of the Rust standard library alone; the definitions of the
  CAS project that its declarations used were not read. They serve only the
  type checking of these three cases: they are not models, are not
  registered in `verification/models.json`, and no proof target uses them.

## Changes

### The crate

- The package is renamed `formal-qualification`, so the crate is
  `formal_qualification`, in place of the names of the CAS project. Its
  manifest declares an empty `[workspace]`, so that the crate is a workspace
  of its own with its own `Cargo.lock`, which holds the crate alone. The
  manifest gains `license = "MIT"`, which every krepi manifest declares, and
  a new description, and keeps `unsafe_code = "forbid"`.
- The 4 dependencies (`num-bigint`, `num-integer`, `num-rational`,
  `num-traits`) are removed, so the crate depends on no crate. The lint
  table declares the configuration `board` with the value `pi5`, which
  `cfg_shape` tests.
- The modules of the 9 cases that reach a `num-*` crate are removed with
  their documentation (lines of `src/lib.rs`): `pub mod
  rewrite_value_providers;` (10) and the file
  `src/rewrite_value_providers.rs`, `big_integers` (351 to 362),
  `rationals` (364 to 384), `reference_slice` (720 to 777),
  `field_rational_instance` (1241 to 1305), `series_summer_owned` (1831 to
  2147), `to_primitive_default` (9153 to 9163), `to_primitive_own` (9165 to
  9178) and `series_parameters` (9180 to 10036). No other module refers to
  them. The helper modules `budget` and `meter`, which have no case of their
  own, are kept.
- Documentation:
  - the crate documentation (lines 1 to 8) names the krepi proof gate and
    `cargo xtask formal run`, says that the shapes up to `division_walk`
    come from the CAS project, whose library their documentation calls "the
    library", and that the modules after it record shapes of the provable
    subset;
  - the documentation of `str_from` (lines 12 to 14) says that the
    conversion is replaced by its reviewed external declaration, and no
    longer names the UTF-8 model and its vector generator;
  - the documentation of `default_self_call` expects the Lean error with
    the name derived from the new crate name,
    `...SelfCallSeven.Insts.Formal_qualificationDefault_self_callSelfCallDivisorsU8`,
    which the pinned tools report;
  - the documentation of `term_layout_cut` says that the case installs
    reviewed external declarations in which `Arc` is a structure, in place
    of the structure model of `Arc`.
- The 35 new modules are appended after `division_walk`: `cfg_shape`,
  `const_generic`, `r1_function_item_value`, `r2_iterator_any`,
  `r3_iterator_flatten`, `r4_closure_callback`,
  `r5_stop_path_borrow_join`, `r6_same_enum_name` with the modules `objects`
  and `capabilities`, `r7_private_enum`, `borrowed_view_by_value`,
  `own_iterator_next`, `slice_range_generic`, `byte_string_slice`,
  `const_array_repeat`, `option_slice_join`, `option_slice_arms`,
  `byte_string_return`, `const_bool_parameter`, `nested_array_index`,
  `plan_iterator_from_mut`, `iterator_in_iterator`, `iterator_driven_loop`,
  `or_chain_let`, `negation_flag`, `or_chain_helper`,
  `negation_in_condition`, `element_enum_match`, `element_enum_by_value`,
  `repr_c_array_field`, `capacity_at_new`, `slice_is_empty`,
  `nested_index_call`, `fallible_constant`, `negation_return` and
  `option_array_by_value`. Each defines the types it uses.
- The 5 modules of the object-table cases are appended after
  `option_array_by_value`: `shared_table_read`, `shared_table_join`,
  `shared_storage_lengths`, `table_of_mut_slices` and
  `repr_c_enum_buffer`. Each defines the types it uses.
- The 3 further modules of the object-table cases are appended after
  `repr_c_enum_buffer`: `generation_handle`, `nested_enum_payload` and
  `loop_through_mut_table`. Each defines the types it uses.
- The 2 modules of the context cases are appended after
  `loop_through_mut_table`: `u128_array_element` and `align_attribute`.
  Each defines the types it uses.
- The 2 further modules of the context cases are appended after
  `align_attribute`: `saved_context_frame` and `try_then_indexed_writes`.
  Each defines the types it uses.
- The module of the budget-ledger case is appended after
  `try_then_indexed_writes`: `u128_scaled_conversion`. It defines the
  constants it uses.
- The 5 modules of the capabilities cases are appended after
  `u128_scaled_conversion`: `link_walk_through_tables`,
  `shared_table_loop`, `staged_plan_results`, `record_in_words` and
  `chained_plan_steps`. Each defines the types it uses.
- The 3 further modules of the budget-ledger cases are appended after
  `chained_plan_steps`: `sparse_copy_table`, `nested_class_field` and
  `source_in_record_update`. Each defines the types it uses.
- The 2 modules of the waits and IPC cases are appended after
  `source_in_record_update`: `mut_table_lent_shared` and
  `link_walk_with_mut_table`. Each defines the types it uses.
- The further module of the IPC case is appended after
  `link_walk_with_mut_table`: `components_in_one_write_set`. It defines the
  types it uses.
- The 2 further modules of the capabilities cases are appended after
  `components_in_one_write_set`: `result_array_by_value` and
  `plan_loop_descent`. Each defines the types it uses.
- The module `enum_in_two_parts`, with the modules `objects` and
  `capabilities`, is appended after `plan_loop_descent`. The second uses the
  enumeration and the function of the first.
- The 3 further modules of the waits cases are appended after
  `enum_in_two_parts`: `queue_neighbours_in_copies`, `optional_registrations`
  and `links_by_wait_kind`. Each defines the types it uses.
- The further module of the waits cases is appended after
  `links_by_wait_kind`: `fields_of_nested_elements`. It defines the types it
  uses.
- The 3 modules of R8 and R9 are appended after `fields_of_nested_elements`:
  `r8_variant_named_bool`, `r8_variant_named_result` and
  `r9_lean_keyword_binding`. Each defines the types it uses.
- The 4 further modules of the join of an `Option` of borrowed bytes are
  appended after `r9_lean_keyword_binding`: `option_slice_call_in_value`,
  `option_slice_literal_check`, `option_slice_literal` and
  `option_slice_helper`. Each defines the types it uses.
- The 3 further modules of the IPC cases are appended after
  `option_slice_helper`: `record_from_constant`, `slice_element_by_mut` and
  `match_on_pairs`. Each defines the types it uses.
- The 3 modules of the cases of the kernel root and of the creation module
  are appended after `match_on_pairs`: `borrowed_structure_in_field`,
  `root_lent_in_parts` and `plan_from_slice_element`. Each defines the types
  it uses.
- The 3 further modules of the waits cases are appended after
  `plan_from_slice_element`: `update_from_call`, `queue_by_payload` and
  `flags_with_lent_table`. Each defines the types it uses.
- The modules of the dispatch table and of the staging record are appended
  after `flags_with_lent_table`: `match_on_two_integers` and
  `constant_from_const_fn`; `field_named_as_module` and those of the vm module,
  `shift_by_element`, `write_by_link`, `last_kept_option`, `kept_on_error` and
  `overwrite_in_arm`, follow them, and then `borrow_lent_through_borrow`,
  `borrow_lent_by_value` and, of the module lifecycle, `phase_of_many_parts` and
  `borrower_lent_in_field`. Each defines the types it uses.

### The cases

`cases.json` keeps schema 1 and the formatting of the CAS project. Its
cases are the 103 kept cases in the order of the CAS project, then the
new ones. In the CAS project the kept cases are 67 translated, 28 rejected and
8 ill-typed (5 with their type errors in `Funs.lean`, 3 in `Types.lean`); 4
have `opaque`, 2 `loop_sources`, 3 `models` and 3 `proof`. After the
[revised expectations](#revised-expectations) of 27 of them, which follow
the pinned tools, they are 76 translated, 19 rejected and 8 ill-typed. The
other changes to the kept cases are mechanical and follow from the changes
to the crate:

| Rule | Field | Cases |
| --- | --- | --- |
| The cases that reach a `num-*` crate are removed | All | `big-integers`, `rationals`, `reference-slice`, `field-rational-instance`, `series-summer-owned`, `to-primitive-default`, `to-primitive-own`, `series-parameters`, `rewrite-value-providers` |
| The crate name of the CAS project becomes `formal_qualification` | `diagnostics`: 100 occurrences in 63 entries | `nested-loop`, `option-reference-eq`, `floats`, `return-before-loop`, `flag-before-loop`, `loop-in-branch`, `owned-before-loop`, `registry-static-reference`, `registry-str-names`, `const-str-names`, `string-literal-return`, `function-pointers`, `carried-term-walk`, `view-map-loop`, `view-map-range`, `view-index-loop`, `view-value-join`, `view-borrowed-helper`, `indexed-field-sum`, `collection-tree-walk`, `collection-tree-frame-enum`, `collection-tree-keyed-frames`, `collection-value-instance`, `moving-if-join`, `unwrap-in-loop` |
| The same | `external_functions`: 13 occurrences in 12 entries | `nested-loop`, `binary64-bits`, `binary64-values`, `observations`, `return-before-loop`, `flag-before-loop`, `loop-in-branch`, `owned-before-loop` |
| The same | `external_types`: 3 occurrences in 3 entries | `observations`, `term-layout-cut` |
| The proofs that are not kept are removed | `proof` | `str_from`, `binary64-values`, `clock`, `observations`, `field-interface`, `polynomial-interface`, `default-method`, `coefficient-map`, `registry-records`, `series-summer`, `literal-variant-match`, `registry-items`, `elimination-skeleton` |
| The kept proofs name the namespace `Krepi.Qualification` | `proof` | `arithmetic` (`Krepi.Qualification.Arithmetic.mul_mod_spec`), `checked` (`Krepi.Qualification.Checked.add_within_spec`), `single-loop` (`Krepi.Qualification.SingleLoop.charge_each_spec`) |
| The directories of reviewed external declarations keep their paths, which now hold the krepi files | `models` | `str_from`, `match-machine-arc`, `term-layout-cut` |
| The source file of a loop is reported relative to the crate, which is a workspace of its own | `loop_sources`: `verification/qualification/src/lib.rs` becomes `src/lib.rs` | `unwrap-in-helper` (1 entry), `division-walk` (4 entries) |

The first 9 new cases record what the pinned tools gave on `darwin-arm64`
with the arguments and environment of the extraction of
`cargo xtask formal run`, each extraction and each Lake build in a directory
of its own:

| Case | Expectation |
| --- | --- |
| `cfg-shape` | Translated; the one loop is that of `map_pages`, the helper of the default configuration |
| `const-generic` | Translated, without external items |
| `r1-function-item-value` | Rejected: Aeneas stops at a lifetime constraint that it does not support, and `Iterator::any` is an external function |
| `r2-iterator-any` | Translated; `Iterator::any` is an external function |
| `r3-iterator-flatten` | Ill-typed in `Funs.lean`: the library has no `flatten` in its `Iterator` |
| `r4-closure-callback` | Translated, without external items: the library defines `Result::map_err` |
| `r5-stop-path-borrow-join` | Translated, without external items |
| `r6-same-enum-name` | Translated, without external items, and the two parts can be imported together; before a change of the reviewed patch, ill-typed in `Check.lean` ([below](#the-case-r6-same-enum-name)) |
| `r7-private-enum` | Ill-typed in `TypesExternal.lean`: the `discriminant` attribute rejects the private enumeration with `invalid scope` |

The other new cases record shapes of the device-tree, page-table,
object-table, context, budget-ledger, capabilities, waits, IPC, vm and lifecycle
modules, of the kernel root with the creation module, of the dispatch table, and
constructs that the tools reject in them, and `enum-in-two-parts` two
extractions of one enumeration; `r8-variant-named-bool`,
`r8-variant-named-result` and `r9-lean-keyword-binding` record items of the
provable subset, and the 4 after them the bounds of `option-slice-join`. But
for `result-array-by-value`, `plan-loop-descent`, `enum-in-two-parts`,
`record-from-constant`, `slice-element-by-mut`, `match-on-pairs`,
`borrowed-structure-in-field`, `root-lent-in-parts`,
`plan-from-slice-element`, `update-from-call`, `queue-by-payload`,
`flags-with-lent-table`, `match-on-two-integers`,
`constant-from-const-fn`, `field-named-as-module`, `shift-by-element`,
`write-by-link`, `last-kept-option`, `kept-on-error`, `overwrite-in-arm`,
`borrow-lent-through-borrow`, `borrow-lent-by-value`, `phase-of-many-parts` and
`borrower-lent-in-field`, their expectations are what the same tools gave on
`darwin-arm64` for the extraction with the arguments of the gate: the
diagnostics, the external items and the loops. Those twenty-four were not
extracted there: their expectations are what the qualification of the gate
gives, which is the first to extract them and to build their generated code.
It is also the first to extract `components-in-one-write-set` in its present
form, since the tools rejected a branch of its first form, and the first to
build the generated code of the device-tree cases that are translated; that of
each page-table case, of each object-table case that is translated, of each
context case, of the budget-ledger case, of each capabilities case up to
`chained-plan-steps` that is translated and of the waits and IPC cases up to
`fields-of-nested-elements` but `components-in-one-write-set` also built with
`lake build --wfail` on `darwin-arm64`, and so did that of
`option-slice-literal` and `option-slice-helper`. The same build gave the
type errors of `r8-variant-named-bool`, `r8-variant-named-result` and
`r9-lean-keyword-binding`.

| Case | Shape | Expectation |
| --- | --- | --- |
| `borrowed-view-by-value` | A view of borrowed bytes taken by value in methods without a loop, which call helpers that hold the loops and take only the slice and scalars, and a view of the same bytes built with a `match`; in `view-index-loop` and `view-borrowed-helper`, which are rejected, the function of the loop takes the view by reference | Translated, without external items; the loops of its two helpers |
| `own-iterator-next` | Two iterators of their own, which hold a slice or a view and a cursor: their inherent `next(&mut self)` holds no loop, calls a step helper with the slice and the cursor, stores the new cursor and returns a plain value or a view | Translated, without external items; the loops of its two step helpers |
| `slice-range-generic` | Generic helpers that take `&items[a..b]` of a slice of any element type, for the filled part of an array field and for a part of a byte slice | Translated, without external items; the loop of its byte sum |
| `byte-string-slice` | Byte-string literals given as `&[u8]` arguments to a loop helper, one literal in each arm of a `match` among them | Translated, without external items; the loop of the helper |
| `const-array-repeat` | Array repeat expressions in `const` items, one of them of another `const`, and a `Copy` structure with an array field that a loop helper takes by value and returns in a tuple | Translated, without external items; the loop of the helper |
| `option-slice-join` | A `match` on an `Option` of borrowed bytes whose arms give the bytes or a `const` empty slice, the joined slice then checked by a call with `?` and stored in the value that the function returns | Rejected: `Nested borrows are not supported yet` in that function; no external items or loops |
| `option-slice-arms` | The alternative of `option-slice-join`: each arm checks its own slice and builds its own value | Translated, without external items or loops |
| `byte-string-return` | Byte-string literals returned as `&'static [u8]` by the arms of a `match`, and a loop helper that compares bytes with the result | Rejected: `There should be no bottoms in the value` in the function that returns them; no external items; the loop of the helper |
| `const-bool-parameter` | A type with a `bool` const parameter, as a set of the page tables has its region, whose methods pass the parameter and the capacity as values to a helper that branches on them; a `const fn` constructor; entries that take a set of each region | Translated, without external items or loops |
| `nested-array-index` | A pool of tables held inline as `[[u64; 512]; N]`: a loop helper over the pool reads `tables[table][entry]`, another takes one table `&tables[table]`, and a method writes an entry through the field | Translated, without external items; the loops of its two helpers |
| `plan-iterator-from-mut` | Entries that take their set by `&'a mut` and return an iterator of their own: one holds the set as a shared reborrow and reads it in `next`, the other holds only the source that the entry takes by `&'a`, the target borrowed through the lifetime | Translated, without external items or loops |
| `iterator-in-iterator` | An iterator of its own that holds another, a `Copy` view of a slice, calls its `next` through the field, and copies it out, advances the copy and stores it back | Translated, without external items or loops |
| `iterator-driven-loop` | Loops that drive an iterator of its own held by value in a local until its `next` gives none, one `while let` and one `loop` with a `match` that returns from its arms with the iterator where it stopped | Translated, without external items; the loops of its two functions |
| `or-chain-let` | A `let` bound to a chain of `\|\|` that ends in a comparison, tested by an `if` | Ill-typed: in `Funs.lean` Lean cannot decide the `if` (`failed to synthesize Decidable`); no diagnostics or external items |
| `negation-flag` | A `bool` that the arms of a `match` give as a negation and a literal, bound to a local and tested by an `if` | Ill-typed: in `Funs.lean` Lean cannot decide the `if` (`failed to synthesize Decidable`); no diagnostics or external items |
| `or-chain-helper` | The alternative to a `let` bound to a chain of `\|\|` that ends in a comparison, which Lean cannot decide: the chain is the value of a helper that returns `bool`, called in the condition of an `if` | Translated, without external items or loops |
| `negation-in-condition` | The alternative to a `bool` that the arms of a `match` give as a negation and a literal, which Lean cannot decide: the `match` updates counts and gives no value, and the negation is the condition of an `if` | Translated, without external items or loops |
| `element-enum-match` | A `match` that binds the fields of a variant of an enumeration field of an array element borrowed through `&self` | Rejected: `Not allowed to expand enumerations with several variants` in that function; no external items or loops |
| `element-enum-by-value` | The alternative of `element-enum-match`: the field is passed by value to a function that matches on it | Translated, without external items or loops |
| `repr-c-array-field` | A structure with `#[repr(C)]` whose first field is a pool held inline as `[[u64; 512]; N]`, before a count, as a set of the page tables fixes its layout so that a board names the address of its pool; a `const fn` constructor and methods that read and write through the fields | Translated, without external items or loops |
| `capacity-at-new` | A table whose capacity is fixed when the code compiles and whose storage is given at `new`, as the pool of a table set and the extents of the page ownership table are: arrays of a const length, of arrays and of records, with a count of the slots in use that only the entries change | Translated, without external items or loops |
| `slice-is-empty` | `is_empty` of a slice, of bytes and of records, as the parse of a device tree and the page ownership table call it on their inputs | Translated, without external items or loops |
| `nested-index-call` | A read of an array of arrays of a const length whose inner index is the result of a function call, as the walks of the page tables read their pool: with the outer index a constant, with the outer index a variable after a `match`, and in the right operand of a short-circuit `\|\|` | Translated, without external items or loops; the tools guard the read with an assertion of the outer index |
| `fallible-constant` | Constants whose initializers can fail at run time, an `as` conversion and a shift, as the attributes of a descriptor and the limits of the parse of a device tree are | Translated, without external items or loops; the tools make each constant a computation that the functions bind before they use its value |
| `negation-return` | A negated Boolean that a function returns, as a value and inside `Ok`, as the path check of a device tree and the availability of a range are | Translated, without external items; the loop of its helper |
| `option-array-by-value` | A field of `Option` of a `Copy` structure of an array and a count, reached through two fields of a value taken by value and taken apart with `match` with an early return for `None`, after which the bare array goes by value to a helper with a loop that indexes it, as the check of the timer interrupts of a CPU topology does | Translated, without external items; the loop of the helper |
| `shared-table-read` | A table that holds a `&'a mut` slice of slots, whose method reads an element through `&self`, and a function that reads one through a parameter that takes the table by `&`, after checks of the index that return early | Rejected: `Unreachable` in the method and the function; no external items or loops |
| `shared-table-join` | A table that holds a `&'a mut` slice, whose methods take it by `&` and branch in their own bodies after they read its fields: a value that the arms of an `if` give, written to a buffer taken by `&mut`, and checks that return an error | Rejected: `Mutable borrows inside shared borrows are not supported yet` and `Unreachable` in the two methods; no external items or loops |
| `shared-storage-lengths` | The lengths of the two `&'a mut` slices of a structure taken by `&`, compared in a chain of `&&` | Rejected: `Unreachable` in that function; no external items or loops |
| `table-of-mut-slices` | The alternatives of the three: a table that holds a `&'a mut` slice for each of two pools; the methods that read an element take it by `&self` and pass a `Copy` view of it, its capacity copied and its slices reborrowed shared, to functions that hold the branches, one of which passes the view on twice; a method of a buffer that takes the table by `&` beside itself by `&mut` passes the view to a function that holds the branches and writes the buffer; a method that takes the table by `&mut` reads it through the view before it writes an element; methods that take it by `&` pass copies of its fields, with a buffer taken by `&mut`, to functions that hold the branches; and a constructor that takes the storage by value and compares the lengths of its slices in an array | Translated, without external items; the loops of its two helpers |
| `repr-c-enum-buffer` | A buffer with `#[repr(C)]` of an array of keys and an array of copies, enumerations with data in the layout of C, with a count: a key compared field by field, a copy passed by value to the function that matches on it, a counter of 64 bits that wraps, and pages of items checked with `checked_mul` | Translated, without external items; the loops of its two methods |
| `generation-handle` | A handle with `#[repr(C)]` of a pool number, a slot number and a generation, taken by value, resolved against a table of two pools that holds a `&'a mut` slice for each, through a view that a function with the branches takes: the pool number compared exactly with the first pool number plus the place of the pool by `checked_add`, the slot number with the capacity and with the length of the slice, and the slot live when it is used at the generation of the handle | Translated, without external items or loops |
| `nested-enum-payload` | An enumeration with data whose payload is an enumeration with data whose payload is a structure, all with `#[repr(C)]`, as the state of a slot holds its owner: the field of the elements of a `&mut` slice passed by value to a function that matches on it, written with the payloads of both levels built, and read back through both levels | Translated, without external items or loops |
| `loop-through-mut-table` | A method of a buffer that takes a table of two `&'a mut` slices and a record of counts by `&mut` beside itself by `&mut`, empties itself in both outcomes and, unless armed, calls a method that takes it by `&` and holds a loop, which calls a method of the table with the record, whose `match` on the key gives one of the slices to a function that writes it and which adds to the record with `wrapping_add` | Translated, without external items; the loop of the write-back |
| `u128-array-element` | Vector registers held as `u128` elements, as the saved user context holds `q0` to `q31`: a `Copy` structure whose array of 32 `u128` elements lies between `u64` fields, built with repeat expressions; an element read and written by a constant index through a field, the structure copied by assignment and the copy written, and an element compared with a `u128` literal | Translated, without external items or loops |
| `align-attribute` | A `Copy` structure with `#[repr(C, align(16))]`, as the saved user context is aligned for the stores of 128 bits: built from its arguments with a repeat expression, written through its fields, and checked by a function of comparisons on its fields that returns `bool` | Translated, without external items or loops |
| `saved-context-frame` | The saved user context as a frame of 816 bytes with `#[repr(C, align(16))]`: a `Copy` structure whose fields are 31 `u64` registers, five `u64` words, 32 `u128` registers and two `u64` words, in that order, with constant assertions of its size, its alignment and the offset of each field; built from its arguments with repeat expressions of `u64` and `u128` zeros and two constants, read through an element of 128 bits and a word, and written through `&mut` at two constant indices. Its `start_from` names its three functions, as a kernel target names its roots, so the tools do not translate the assertions, which the compiler checks | Translated, without external items or loops |
| `try-then-indexed-writes` | A method by `&mut self` that calls a check by `&self`, which returns `Result` with an enumeration of errors, with `?` before its first write and then writes the words of an array taken by value to three constant indices of an array field, as a write entry of the saved user context writes the results of a call after `validate`; a refused call returns the error and leaves the structure as it was | Translated, without external items or loops |
| `u128-scaled-conversion` | A count of 64 bits scaled by a rate of 64 bits in `u128`, as the budget ledger converts a platform parameter in microseconds into ticks of the counter: both widened with `as u128`, multiplied and divided by a `u128` constant, rounded down, or up by adding the divisor less one before the division; the result compared with a constant of `u64::MAX` widened with `as u128` and narrowed with `as u64` after the comparison | Translated, without external items or loops |
| `link-walk-through-tables` | The walk of the links between the entries of several tables that lie in one slice, as the capability tables find the live ancestors of an entry: entries without a branch take a table that holds a `&'a mut` slice by `&` and pass the slice, reborrowed shared, with the number of the slots of a table in a `Copy` structure by value; the functions that take that structure place a link by `process * slots + slot`, read its entry from the copy of a buffer taken by `&` when it holds one and from the slice otherwise, and walk the links of an array by index loops, one with a return at the first marked entry and one that gathers the live links in an array with their number | Translated, without external items; the loops of its two walks |
| `shared-table-loop` | A loop of a function that takes a table that holds a `&'a mut` slice by `&`, each turn of which reads an element through a method that takes the table by `&` and has no branch; in `link-walk-through-tables` the function that loops takes the slice, reborrowed shared | Rejected: `Joining region abstractions containing shared loans whose shared value contains borrows is not supported yet` in that function; no external items or loops |
| `staged-plan-results` | A plan in the place of branches, as the write entries of the capability tables take the object table by `&` beside the write-set buffer by `&mut`: a method by `&mut self` without a branch takes the `Result` of the checks, a plan or an error, from a function, derives an array of keys from it by a `match` through `&Result`, stages each key by its constant index in an array literal of calls that return `Result`, and lends the plan and the slice of results, with a field of `self` by `&mut`, to a function that returns the error of the plan, walks the results with `?` in a loop and then writes the copies | Translated, without external items; the loop over the results |
| `record-in-words` | A record in the words of its storage, as an entry of a capability table lies in the words that the object table holds: two bytes packed into a word with `<<` and `\|` and taken out with `>>` and `as u8`, a field narrower than a word widened and narrowed with `as`, an array of references written and read by index loops at places computed from constants, through helpers that take the array of words by `&` and by `&mut`, and one reference replaced in a storage structure taken by `&mut` | Translated, without external items; the loops that write and read the references |
| `chained-plan-steps` | The places of a plan carried out one after another in place of a loop, as a step of a revocation of the capability tables makes its deletions: a method by `&mut self` without a branch, which takes a table that holds a `&'a mut` slice by `&`, calls another one for each of three places, and the `Result` of each call goes by value into the function that gives the next place, which takes the plan by `&Result` and returns an error of the call before with `?`; the method of a place lends the place to a function that matches it through `&Result<Option<_>, _>` with the nested pattern `Ok(Some(_))` and with arms for `Ok(None)` and `Err(_)`, which return | Translated, without external items or loops |
| `sparse-copy-table` | A table whose changed items lie in copies, as the budget ledger holds the records of a write set in progress: the copies are a structure inside that of the table, with an array of bytes by slot number, each 0 or one more than the index of the copy of its slot, the slot numbers, the items and their number; a read takes an element of the bytes, less one and widened with `as usize`, as the index into the items, or gives the item of the table, or a constant beyond it; a write by `&mut` replaces the copy of its slot, adds one, whose index plus one it narrows with `as u8`, or, once the copies are full, writes the item of the table | Translated, without external items or loops |
| `nested-class-field` | A write of a structure into a field of the innermost of three nested structures, as the budget ledger writes the class ledger of a class in its copies: a function by `&mut` whose `match` on an enumeration assigns another field in each arm, a read of the field that the enumeration chooses, by value, and a function that assigns an integer and a flag one structure less deep, one after the other | Translated, without external items or loops |
| `source-in-record-update` | An `Option` of a structure written inside a structure update, as the budget ledger writes the record of a loan and of its withdrawal: a `Copy` record updated with `..record` to `Some` of a structure of a reference and a sum of `u8`, beside an enumeration that a function gives from two fields of the same record, and updated to `None` beside another field of the same record | Translated, without external items or loops |
| `mut-table-lent-shared` | A table that holds a `&'a mut` slice, held by `&mut` by functions that branch and loop and lend it by `&` to others, as the entries of the waits and IPC modules hold the object table: one lends it to a check whose error it returns with `?`, then in each arm of a `match` to another function, and writes a copy back into it after the arms; another lends it in each turn of a loop to a check and in both arms of its result to another function, writes back and returns or goes on, and lends it once more after the loop. In `shared-table-join` and `shared-table-loop`, which are rejected, the function that branches or loops takes the table by `&` | Translated, without external items; the loop of the second function |
| `link-walk-with-mut-table` | A walk along the links between the entries of two tables by a function that holds a third one by `&mut`, as a call of the IPC module follows the calls of other threads: each turn of the loop lends that table by `&` to the check of a reference, reads the next reference from the two others through a function that returns an `Option`, and returns at a reference that is not live, at one without a link and at the slot that it looks for | Translated, without external items; the loop of the walk |
| `components-in-one-write-set` | Entries of three components in one write set, as an entry of the IPC module composes them: a function that makes its check with `?` before the first write and then calls an entry of each component, which takes the component and the buffer by `&mut` and the table by `&`, one of them also in an arm of a `match`; and a loop that ends each item whose check fails in a write set of its own, which commits the buffer and the copies of the three components, and returns at the first item that passes | Translated, without external items; the loop of the second function |
| `result-array-by-value` | The results of several calls given by value in one array, as the capability tables find the count of an object among the pools of the object table: a function without a branch takes a table that holds a `&'a mut` slice by `&` and passes an array literal of calls, one for each of three pools, that return `Result<u64, _>`, by value to a function with an index loop, which returns the first element that is not the refusal of its pool through a function that changes the error, a count or another error of that pool, and an error of its own after the loop when every pool refuses the reference | Translated, without external items; the loop over the results |
| `plan-loop-descent` | The plan of a step made by a loop over its two places, as a step of a revocation of the capability tables plans its deletions, with the search of the items so far that the loop of a step of a teardown makes: the state of the loop is a structure with an array of items, a structure of the place where the descent goes on to the first child, the next sibling or the entry above, and the index; inside an `if`, whose value is the pair of the structures, a turn takes the next leaf and the entries above it from functions that loop, lends the array of the items so far to a function that looks them up in a loop, writes its item into the array and takes the new place from a function that reads the links through the copies of a buffer; after the loop the place decides which of two other fields of the first structure, a reference and a flag, is written | Translated, without external items; the loop of the plan and those of the search of the buffer, of the walk to a leaf, of the entries above an entry and of the two that look up the items |
| `enum-in-two-parts` | An enumeration of one module and a function that returns it, extracted twice: by the part that starts from that module, and by the part of another module, whose function calls that function and matches on its error; in `r6-same-enum-name` each part has an enumeration of its own | Translated, without external items or loops, and the two parts can be imported together |
| `queue-neighbours-in-copies` | A thread put at the tail of a queue and taken out of it on the copies of a write set, as the waits module links the waiters of a notification and the waits with a deadline: a `Copy` enumeration chooses the queue, and so the links in a record that a `match` gives or replaces by a structure update; one call changes the copies of two or three records, the thread and its neighbours, each found through an array of bytes by slot number, and a neighbour is an `Option` whose arms write a record or the ends of the queue | Translated, without external items or loops |
| `optional-registrations` | An array of optional registrations by position in the record of a thread, as the waits module reads and replaces those of a wait set: the element of a checked position passed by value to a function that matches on the `Option`, a loop that compares the elements of the other positions with an object and returns at the first that holds it, and an element replaced by a registration or by none in the array, which is then written back; the free positions are written out, since a repeat expression of an `Option` brings `Option::clone`, which has no model, into the extraction | Translated, without external items; the loop of the comparison |
| `links-by-wait-kind` | The links of a waiter in a queue, which lie in a field of its record or in one of its optional registrations, as the waits module reads and writes those of a wait-set waiter: a `match` on the kind of the wait chooses between the field and the element that a loop finds by its object, and a write changes the element by a structure update inside `Some` | Translated, without external items; the loop of the search |
| `fields-of-nested-elements` | Records of elements that are not `Copy`, with their copies, as the waits module holds the wait set of each thread: an array of records, each with an array of elements whose one field is optional; a read takes that field of an element by value through both arrays, from the copy that a sparse index finds or from the table; a write reads it from every element of the record, replaces one in an array of the fields and assigns each of them to its element of the copy; and a loop assigns them from the copies to the table, with an element of an element on both sides | Translated, without external items; the loop of the write-back |
| `r8-variant-named-bool` | An enumeration with a variant `Bool` and a derived `PartialEq`, whose `eq` returns a `bool`, and a function that compares two of its values | Ill-typed: in `Funs.lean` Lean takes `Bool` for the variant (`Application type mismatch`); no diagnostics, external items or loops |
| `r8-variant-named-result` | An enumeration with a variant `Result` and a method that returns a `bool` | Ill-typed: in `Funs.lean` Lean takes `Result` for the variant (`Application type mismatch`); no diagnostics, external items or loops |
| `r9-lean-keyword-binding` | An arm of a `match` that binds the payload of an `Option` to `at` and reads a field of the element of an array at it | Ill-typed: in `Funs.lean` Lean reads the second statement of the arm as arguments of the first (`Function expected`); no diagnostics, external items or loops |
| `option-slice-call-in-value` | The join of `option-slice-join` with the value built right after it, by an expression that calls a function on the joined slice | Rejected: `Nested borrows are not supported yet` in that function; no external items or loops |
| `option-slice-literal-check` | The join with `&[]` in place of the `const`, the joined slice then checked by a call with `?` | Rejected: `Unimplemented: found a loan and its corresponding borrow in the same region abstraction` in that function; no external items or loops |
| `option-slice-literal` | The join with `&[]`, the value built right after it without a computation between | Translated, without external items or loops |
| `option-slice-helper` | Another alternative of `option-slice-join`: a private function holds the `match` and returns the joined slice at once, and its caller checks the slice and builds the value | Translated, without external items or loops |
| `record-from-constant` | A record made from a constant by a structure update, as the IPC module gives the fields of a reply record and of an endpoint whose slot describes another object: a read returns the record of the slot when it names the reference, otherwise `Reply { thread, ..FRESH }` or `Endpoint { endpoint, ..CLEARED }`, and beyond the table the constant itself; the constants hold a nested constant, an enumeration without data, an array and three `Option` fields; in `source-in-record-update` the base of an update is a parameter | Translated, without external items or loops |
| `slice-element-by-mut` | An element of a `&mut` slice lent by `&mut` as an argument, as the end of a write set of the IPC module writes the results of a completed wait into the saved context of its thread: a function matches on an `Option` of a `Copy` record, checks the index that the record gives against the length of the slice and passes `&mut contexts[slot]` to a method that takes the record by value, writes fields of the element and returns nothing; without a record and beyond the slice nothing changes; in `nested-enum-payload` a field of an element is written in place | Translated, without external items or loops |
| `match-on-pairs` | A `match` on a pair with a `Result` in it, as the IPC module decides what a reply and a call find: one on a `Result` and an `Option` of an enumeration with data, one variant of which is taken through all three levels, and one on two `Result`s with an arm for each of the four combinations; and an `Option` of a pair of a reference and that enumeration, which is not `Copy`, returned from a `match` on two `Option`s and from one on an enumeration and an `Option`, and taken apart by a caller that returns early without one; in `nested-enum-payload` a `match` takes one value, and in `staged-plan-results` the `Result`s stand in an array | Translated, without external items or loops |
| `borrowed-structure-in-field` | A structure with a field that borrows another structure by `&mut`, as the kernel root borrows the tables of the records that it keeps by slot: its constructor checks a value and stores the reference; two entries take it by `&mut` and only lend the tables through the field, in one call, to a function that takes them by `&mut`, branches while it holds them, lends them by `&` to a function that reads an element by value and by `&mut` to functions that write one, and writes a field of an element of an array in place; the elements of one table are optional references and those of the other are not `Copy`; in `table-of-mut-slices` every borrowed field is a slice | Translated, without external items or loops |
| `root-lent-in-parts` | A structure whose three fields borrow for one lifetime, a table on borrowed storage by value and two structures by `&mut`, beside a component by value, as those of the kernel root: the entry takes the structure by `&mut` and only lends its parts apart, once and in one call, and every other function takes the parts that it uses; one of them branches after each of seven calls, of which four lend the table by `&mut` and three by `&`; a function that branches takes the table by `&mut` also where it only lends it by `&`; one without a branch takes it by `&`, makes both of its calls and gives the two results to a function without the table, which gives the first error; in `components-in-one-write-set` no structure holds the table and the components | Translated, without external items or loops |
| `plan-from-slice-element` | A plan that borrows from an element of a `&mut` slice, as the first step of the boot of the root copies tables into the segment of its process slot: a structure that borrows the slice and a source for one lifetime is taken by value, the index is checked, and the plan comes back in one variant of an enumeration whose other variants borrow nothing, in a pair with a reference in a `Result`; a second function of the same argument and the same enumeration gives only the variants that borrow nothing, and passes the structure on by value to a function that writes the element and gives a plan without a borrow; in `plan-iterator-from-mut` the two sets are arguments and the plan is the whole result | Translated, without external items or loops |
| `update-from-call` | A structure update whose base is the result of a call, as the waits module ends a wait: a revocation of a wait on a wait set replaces the pause alone in the structure that another function returns, whose report a loop finds, and the end of any wait replaces an enumeration and an `Option` in the record that a function reads by slot number, a constant beyond the table, before it writes the record back; no `let` holds the base, and its other fields, an array and an `Option` of an enumeration with data among them, go into the new structure; in `record-from-constant` the base is a constant, and in `source-in-record-update` a parameter | Translated, without external items; the loop of the report |
| `queue-by-payload` | An enumeration with data that chooses a place of storage, as the waits module names a queue: two variants carry the reference of a notification, whose record holds the ends of the queue, and the third, without data, names a table whose ends the state holds; one function gives the enumeration in an `Option` from an optional registration, and its caller takes it out and passes it on; by it a `match` reads the links of a thread and the ends of the queue and writes them back into the same place, in a record by a structure update; and the keys of two neighbours, of an enumeration with data as well, are returned by value in an array, which the caller takes apart into a longer one; in `queue-neighbours-in-copies` the enumeration of the queues has no data, and in `loop-through-mut-table` that of the keys chooses only where a value is written | Translated, without external items or loops |
| `flags-with-lent-table` | A loop that writes an element of two arrays of `bool`, the fields of a local structure, and lends a table by `&mut` in the same turn, as the waits module checks the sources of a wait set: the table holds two `&'a mut` slices beside a number, and the function that takes it by `&mut` lends it by `&` to a lookup in an arm of a `match` and returns the `bool` that is the element of the one array and, with the element of an array of `bool` taken by value, decides that of the other; the caller of the loop lends the table again; in `plan-loop-descent` a loop writes one array of a local structure and lends no table by `&mut`, and in `loop-through-mut-table` and `mut-table-lent-shared` one lends the table and writes no array of its own | Translated, without external items; the loop of the check |
| `match-on-two-integers` | A `match` on two integers with one arm for each row, as the dispatch table gives an operation by the version and the number of a call: a function that returns early for an immediate and a version that it refuses matches on the pair of two `u64` fields of a structure taken by `&`; each arm but the last has a literal in both places and passes the number of the registers that its row uses, and a variant of an enumeration with their values in its fields, to a function that makes the checks shared by the rows, and the last arm refuses every other pair; no arm returns early and nothing follows the `match`; the loop over the registers that a row does not use is left out, since `nested-array-index` has its shape; in `literal-variant-match` one integer literal stands in the pattern of a variant, and in `match-on-pairs` the pair holds enumerations | Translated, without external items or loops |
| `constant-from-const-fn` | A constant whose initializer calls a `const fn`, written whole into an element of an array behind a `&mut`, as the creation module empties the staging record of a process slot: an associated constant of a structure that is not `Copy` holds another constant, a flag and the plan that the `const fn` gives, which fills an array of structures with a constant by a repeat expression, and a function that checks the index assigns the constant to the element; in `const-array-repeat` a constant holds such a repeat expression itself and a function returns it, and in `record-from-constant` constants without a call are returned or are the base of a structure update | Translated, without external items or loops |
| `field-named-as-module` | A structure with a field that has the name of a module of the crate, before a field whose type comes from that module: in the generated structure the name of the field stands for the field in the types after it. The generated names start with the module below the crate root, so the field has the name of the module of the case itself | Ill-typed: in `Types.lean` Lean takes the name of the module for the field (`Invalid field`); no diagnostics, external items or loops |
| `shift-by-element` | A set of numbers with one bit for each in an array of words of 64 bits, as the VM head of a process holds its rows in use and its 2 MiB slots with a table: the word of an element is its number divided by 64, and its bit is read with `>>`, set with `<<` and `|` and cleared with `<<` and `^`, each shift by the remainder, a variable, in functions that take the array by value and its length as a const generic parameter; a function that takes the structure of two sets of different lengths by `&mut` branches on a bit and writes both sets; in `record-in-words` every shift is by a constant | Translated, without external items or loops |
| `write-by-link` | A write whose place a link chooses, as the vm module takes a region into its table and out of it: a link is the number of a row plus 1, or 0 for none, and a function without a result that takes the structure of the head and the slice of the rows by `&mut` writes a field of the head for the link 0 and else one of the row of the link; its caller writes the row of a link before it and one of another row, or none, after it, by the links of a row that it takes by value; in `link-walk-through-tables` links are only read, and in `queue-neighbours-in-copies` a neighbour is an `Option` | Translated, without external items or loops |
| `last-kept-option` | A loop from the last page of a range back to the first that carries an `Option` of a structure and gives it after its last turn, as the vm module checks that every page of a range is committed and finds the first one with work: a page with work puts a new structure in the place of the one before, and a page that is not committed ends the loop with `return Err`, so the state of the loop is the `Option` and the page and both its ends give a `Result`, which two callers take apart with `?` before they match on the `Option`; in `leading_inverse` of `field-interface` a loop that goes back as well breaks at the first element that it finds, and its errors come from a `?` | Translated, without external items; the loop of the check |
| `kept-on-error` | A function that is generic in the type of the value of a `Result` and takes a write set by `&mut` beside it, as entries of the vm module pass the result of each part up to the write-back: a value comes back as it was given and leaves the set as it is, and an error alone empties the set before it comes back; two entries take the result apart with `?`, each at two types, a structure or an `Option` and the unit; in `collection-tree-copy` a type parameter without a bound is that of the structure behind the `&mut` itself, and nothing fails | Translated, without external items or loops |
| `overwrite-in-arm` | A `match` with an arm that overwrites a whole structure behind a `&mut` with the result of a function, as the vm module empties the head of a process whose last frame has returned: the structure, neither `Clone` nor `Copy`, holds two arrays and an enumeration with data, which the other arm writes alone; before the `match` a table that holds two `&'a mut` slices goes by `&mut` to the checks and to the write phase, so each arm has those loans to give back beside its write; in `division-walk` an arm overwrites a map with the result of a call and no parameter holds a borrow of its own, and in `constant-from-const-fn` a constant overwrites an element of an array, in no arm of a `match` | Translated, without external items or loops |
| `borrow-lent-through-borrow` | A method that takes a structure with a `&'a mut` slice and a `&'a` word by `&mut` and gives an element of the slice, or none beyond it, by `&mut`, as the storage of the lower tables lends the tables of a process; its caller, which has the structure by value, writes the element | Rejected: Aeneas reports that it finds no variable for a symbolic value, in the method; no external items or loops |
| `borrow-lent-by-value` | The same with the structure taken by value, so that the element is lent for the lifetime of the slice and the structure is given up | Translated, without external items or loops |
| `phase-of-many-parts` | A `match` on the phase of a record, whose arms lend up to twelve parts by `&mut`, one of them a structure with a `&'a mut` slice, to the function of the phase, or give up storage that the caller lent in a structure by value, and meet in one result | Translated, without external items or loops |
| `borrower-lent-in-field` | A function that takes by value a structure whose one field is a `&'r mut` to a structure with a `&'a mut` slice | Rejected: Aeneas reports `Unimplemented`, in the function; no external items or loops |

`r6-same-enum-name` and `enum-in-two-parts` have a form that no case of the
CAS project has: their `start_from` is empty and their `parts` list two
modules, each with its own `module` and `start_from`, which are extracted
separately; the gate writes a module `Check.lean` in the directory of the
case that imports the `Funs` module of each part. `r7-private-enum` extracts
`Phase` with `opaque`, so that it is an external type, and names the
directory of its reviewed external types in `models`.

### The proofs

- The files move to `verification/Krepi/Qualification/`, and the proofs
  and the generated definitions take the namespaces `Krepi.Qualification`
  and `KrepiGen` in place of those of the CAS project.
- Each file is a Lean `module`: it imports the generated definitions with
  `public import`, and its theorem is `public`, so that its proof is
  private.
- The documentation of `Arithmetic.lean` says "as in prime-field
  arithmetic" in place of "as in the prime-field code".
- `SingleLoop.lean` uses `ite_false` where it used `if_false`, which Lean
  4.35.0 deprecates; the deprecation warning fails the build, which turns
  warnings into errors. The proofs are otherwise unchanged.

### The external declarations

- The names of the CAS project become the krepi names: the generated
  namespace `KrepiGen`, the definitions `Krepi.Qualification.Models.Arc`
  and `Krepi.Qualification.Models.FromStr` in place of the models of the CAS
  project, and the crate `formal_qualification`. The comments name
  `cargo xtask formal run` in place of the qualification command of the CAS
  project, and call the definitions they use qualification definitions in
  place of models.
- The comment of `StrFrom/FunsExternal.lean` no longer names the target
  that shared its definition, and describes the krepi definition: bytes that
  are not UTF-8 give the undefined-behaviour error.
- The files follow the templates that Aeneas at the pinned commit
  generates: their option headers set `linter.internalConstructors` as
  well, and the generated declarations of `TermLayoutCut/TypesExternal.lean`
  are in the order of the template, with the source file `src/lib.rs`. The
  templates write the type parameters of the `Arc` functions in `Type _`;
  the reviewed functions keep them in `Type`, as the structure `Arc` takes
  its value type in `Type`. Each file declares only axioms that its template
  declares.

## Tests carried over

The crate has no tests of its own: each kept case is a test of the pinned
tools, which the qualification of `cargo xtask formal run` compares with its
expectation, and each kept proof is built and its theorem audited there.

| CAS project | krepi | Expected values |
| --- | --- | --- |
| The 103 kept cases of `verification/qualification/cases.json` | The first 103 cases of `verification/qualification/cases.json` | Changed by the rules of the table above, and for 27 cases by the [revised expectations](#revised-expectations) |
| `mul_mod_spec` of `verification/Casxi/Qualification/Arithmetic.lean` | `Krepi.Qualification.Arithmetic.mul_mod_spec` | Unchanged statement |
| `add_within_spec` of `verification/Casxi/Qualification/Checked.lean` | `Krepi.Qualification.Checked.add_within_spec` | Unchanged statement |
| `charge_each_spec` of `verification/Casxi/Qualification/SingleLoop.lean` | `Krepi.Qualification.SingleLoop.charge_each_spec` | Unchanged statement |

### Revised expectations

The CAS project recorded the expectations of the kept cases with Charon
0.1.281, Aeneas `d119a47` and Lean 4.31.0. The pinned tools, Charon 0.1.312,
Aeneas `4acbb6d` with the reviewed patch and Lean 4.35.0, change the result
of 27 of them. Each of the 27 now expects what the pinned tools give, which
is the same in the image and on `darwin-arm64`: its `expect` is
`translated` where the translation is complete and the generated Lean
builds, and `rejected` where the translation is not complete; its
`diagnostics`, `external_functions` and `external_types` are those of the
extraction; and its other fields, `loop_sources` among them, are unchanged.

The evidence for every change is a controlled comparison. On this crate,
with the arguments and the environment of the extraction of
`cargo xtask formal run` and the same Rust toolchain, Charon 0.1.281 and
Aeneas `d119a47` reproduce all 103 expectations of the CAS project,
diagnostics, external items and loop sources included, and the pinned
Charon and Aeneas give exactly the 27 changes below. The crate, the host,
the Rust toolchain and the arguments are the same in the two runs, so
neither the port of the crate nor the host causes the changes. The old side
ran the release build of Aeneas `d119a47` without the patch; the CAS
project pins the patched build (its tool installation and
`verification/tooling/` at `f2d2fba`), and the release build reproduces all
103 of its expectations. The pinned side carried the reviewed patch with
the SHA-256 `9656c257a42a96af3b7f1660315b2f3c27212b86bb3fc1a332f127b068d04456`,
which changes only the Lean translation of `Option<&mut T>::unwrap`, called
by none of the 27 cases, and the uniqueness of generated Lean names, on
which no compared field depends except the loop sources of `division-walk`,
unchanged. The patch in force also names the `Discriminant` instance of an
enumeration, which changes none of the 27
([below](#the-case-r6-same-enum-name)).

Where a change of the tools that explains a case was found, its entry names
it. A commit whose diff adds the new message or the library model, or a
change of what Charon writes that its output shows, is named as the cause.
A commit whose content and tests match the case, found without bisection,
is named as the most likely cause, together with the other Aeneas commits
that the evidence does not exclude. Between `d119a47` and `4acbb6d`, 17
Aeneas commits also move its Charon pin, and with it the Charon that writes
the code Aeneas reads for each case; none of them is excluded for such an
entry either. Paths of Aeneas are at `4acbb6d` unless an entry says
`d119a47`. Two entries, `registry-str-names` and `const-str-names`, rest on
the comparison alone for the change of their error.

The `[Error]` line of a rejected case comes with `[Warn ]` lines saying
that the body of a function could not be translated because of the error;
an entry calls such a line the warning for that function.

#### A. Rejected before, translated now (9)

These cases expected a rejection. The pinned tools translate them
completely, without a diagnostic, and their generated Lean builds, so they
expect `translated`. Each difference is the translation itself and the
absence of the expected diagnostics.

- `registry-static-reference`: expected `[Error] Unreachable` and the
  warning for `arity`. At `d119a47`, reading `arity` through the
  `&'static FunctionRecord` that `record` returns found no loan for that
  borrow (`src/interp/InterpBorrowsCore.ml:629` at `d119a47`,
  `lookup_loan`). Most likely Aeneas `21345f80` (pull request #1438), which
  adds support for the `'static` region, whose loans a region abstraction of
  that region owns; its test `ret_static` in `tests/src/static.rs` returns a
  borrow of a static. Not excluded: `f383079c` (#1472), which fixes the
  support for `'static` and changes the file of the old error, and
  `fc321a28` (#1457).
- `static-str-table`: expected no diagnostic: Aeneas `d119a47` ended with the
  uncaught exception `Invalid_argument "option is None"` in
  `SymbolicToPureValues.tvalue_to_texpr`
  (`src/symbolic/SymbolicToPureValues.ml:127` at `d119a47`), the lookup of
  the loan of a shared borrow, with exit status 2 and no Lean. Most likely
  Aeneas `fc321a28` (#1457), which projects the loans of the `'static`
  borrows inside the value of a global, here the `&'static str` field of
  each element of `TABLE`; its test `StaticStr` in
  `tests/src/constants-lean.rs` has that shape. Not excluded: `21345f80`
  (#1438) and `f383079c` (#1472), which add and fix the support for
  `'static`.
- `string-literal-return`: expected
  `[Error] There should be no bottoms in the value` and the warning for
  `name`, from the check of a read place (`src/interp/InterpExpressions.ml:55`
  at `d119a47`). Most likely Aeneas `21345f80` (#1438); its test
  `branch_str` returns a string literal from each branch, as `name` does
  from each arm. Not excluded: `f383079c` (#1472), `fd23a233` (#1464), which
  rewrote the evaluation of places that this check is part of, and
  `fc321a28` (#1457).
- `view-map-range`, `view-value-join`, `moving-if-join`: expected
  `[Error] Internal error, please file an issue` and the warning for
  `term_after`, `scaled_next` or `reduce`. At `d119a47` the join after a
  `match` or an `if` met a borrow inside a shared loan while it mapped the
  region abstractions to their borrows and loans, which it cannot do
  (`src/interp/InterpMatchCtxs.ml:230` at `d119a47`, in
  `compute_abs_borrows_loans_maps`). Most likely Aeneas `fc321a28` (#1457),
  which detects that state before the join with a recoverable error, so that
  the translation duplicates the code after the branching instead of
  joining: the generated `term_after` matches on `term` in each arm of the
  `match` on `after`, `scaled_next` multiplies by 3 in each arm, and
  `reduce` repeats the rest of the function in each branch of the `if`. Not
  excluded: `21345f80` (#1438), which also changes the join.
  `view-map-range` also loses the external function `Borrow::borrow`
  (group D).
- `subtrait-loop`, `generic-into-iterator-loop`: expected
  `[Error] Could not find: type_var_id: 2 from ExtractBase.Item`, and
  `type_var_id: 0` respectively, from the extraction of the function of a
  loop (`src/extract/ExtractBase.ml:479` at `d119a47`). Most likely Aeneas
  `8e62dc3d` (#1465), which keeps, among the generic parameters of the
  function of a loop, those that appear only in a trait clause used in the
  loop; its tests in `tests/src/issue-1436-loop-generics.rs` include a loop
  over an `impl IntoIterator`, as in `total`, and a parameter used only
  through a supertrait clause, as `F: LoopTags` in `double_cells`. Not
  excluded: `6c2788d1` (#1412) and `34fb52a7` (#1452), which also change
  `src/extract/ExtractBase.ml`.
- `indexed-field-sum`: expected `[Error] Unimplemented binary operation` and
  the warning for `advance`. Charon 0.1.281 wrote `index + 1` of `advance` as
  the binary operation `AddChecked`, which Aeneas `d119a47` rejects
  (`src/interp/InterpExpressions.ml:1175` at `d119a47`); Charon 0.1.312 has
  no checked operations and writes it as `Add` that panics on overflow.
  Aeneas `308778ab` updated to that Charon (pin `373d840` to `f87da80`) and
  removed the rejection.

#### B. Still rejected, other diagnostics (7)

- `registry-str-names`, `const-str-names`: expected
  `[Error] Assertion failed: new value doesn't have the same type as its destination`
  and no external function; observed
  `[Error] Found a case of unsupported nested borrows` and the external
  function `core::str::traits::{impl core::cmp::PartialEq<str> for str}::eq`;
  the warning for `lookup` is unchanged. At `d119a47` the assertion
  (`src/interp/InterpPaths.ml:260` at `d119a47`), in the write of a value
  to a place, failed at the comparison `RECORDS[index].name == name`, a call
  of `<&A as PartialEq<&B>>::eq` (the error's span is that function in
  `core`); Aeneas then ended with the uncaught exception of
  `static-str-table`, exit status 2, and wrote no Lean and no list of
  external items. The pinned Aeneas reaches the loop of `lookup` and stops
  at its long-standing limitation on nested borrows
  (`src/interp/InterpBorrows.ml:2060`), with exit status 1 and its list of
  external items. The extra external function is the comparison of `str`,
  which both versions of Charon leave without a body. Reading the code
  points to Aeneas `fd23a233` (#1464) for the assertion: the old check
  compared a type whose regions it had erased with one whose regions it had
  not, and `fd23a233`, the only commit between `d119a47` and `4acbb6d` that
  changes `src/interp/InterpPaths.ml`, compares the two types with their
  regions erased. It points to `fc321a28` (#1457) for the exception, as for
  `static-str-table`. Neither was bisected; the change of the error rests on
  the controlled comparison.
- `function-pointers`: expected
  `[Error] Invalid input for unop: cast<formal_qualification::function_pointers::halve, fn(u64) -> u64> on formal_qualification::function_pointers::halve`;
  observed
  `[Error] Invalid input for unop: fn_def_to_fn_ptr on formal_qualification::function_pointers::halve`.
  The other 6 diagnostics are unchanged. Charon replaced the cast kind
  `FnPtr(Ty, Ty)`, which its OCaml library prints as `cast<src, tgt>`, with
  `FnDefToFnPtr`, printed as `fn_def_to_fn_ptr`
  (`charon-ml/src/PrintFmt.ml:653` of Charon 0.1.312); Aeneas `34659d2a`
  updated to that Charon (pin `08d7c9d` to `de8736f`).
- `view-map-loop`, `view-index-loop`, `view-borrowed-helper`: expected
  `[Error] Internal error, please file an issue`; observed
  `[Error] Joining region abstractions containing shared loans whose shared value contains borrows is not supported yet`;
  the warning for `add_row`, `sum` or `sum_values` is unchanged. The old
  error is that of the joins of group A, here at the loop of a method or
  function that holds a shared borrow of a view with a `&str` field. The
  check that Aeneas `fc321a28` (#1457) adds
  (`src/interp/InterpReduceCollapse.ml:1373`) names it; at a loop the
  translation cannot duplicate code instead of joining, so it stops there.
- `collection-tree-frame-enum`: expected
  `[Error] Internal error, please file an issue`; observed
  `[Error] Unimplemented: found a loan and its corresponding borrow in the same region abstraction (this can happen in some situations involving the 'static lifetime)`;
  the warnings for `copy_frames` and `equal_pairs` are unchanged. At
  `d119a47` a sanity check that two region abstractions to merge are
  distinct failed (`src/interp/InterpAbs.ml:2188` at `d119a47`). Aeneas
  `21345f80` (#1438) checks the same condition before the merge and reports
  it as this limitation (`src/interp/InterpReduceCollapse.ml:781`).

#### C. `Vec::is_empty` no longer external (5)

`trim-by-index`, `polynomial-interface`, `term-walk`, `carried-term-walk`
and `collection-hand-traits` expected the external function
`alloc::vec::{alloc::vec::Vec<T>}::is_empty`, which the pinned tools do not
report; nothing else changes, and `carried-term-walk` is still rejected
with its diagnostics. Aeneas `27735db2` (#1487) adds the model
`alloc.vec.Vec.is_empty` (`backends/lean/Aeneas/Std/Alloc/Vec.lean:101`)
and maps the Rust function to it (`src/extract/ExtractBuiltinLean.ml:256`),
so the generated code calls the library and no template declares it.

#### D. `Borrow::borrow` no longer external (7)

`ordered-maps`, `coefficient-map`, `map-term-walk`, `view-map-range` (group
A), `view-map-helper`, `monomial-order` and `division-walk` expected the
external function `core::borrow::{impl core::borrow::Borrow<T> for T}::borrow`,
which the pinned tools do not report. Apart from the changes of group A to
`view-map-range`, its `expect` and its diagnostics, nothing else changes,
and the 4 loop sources of `division-walk` are the same. Aeneas `ae18927b`
(#1482) adds the model of the blanket implementation,
`core.borrow.Borrow.Blanket.borrow`
(`backends/lean/Aeneas/Std/Core/Borrow.lean:17`), and maps the Rust function
to it (`src/extract/ExtractBuiltinLean.ml:402`), so the generated code uses
`core.borrow.Borrow.Blanket` from the library.

#### The case `r6-same-enum-name`

This case is new in krepi and none of the 27. A change of the reviewed patch
changed its result; the commits of Charon, Aeneas and Lean are the same.

It expected `ill-typed`, with the error in `Check.lean`, the module that
imports its two parts, each of which has an enumeration `Error`. The
attribute `discriminant` of the Aeneas library declared the instance of
`Discriminant` without a name
(`backends/lean/Aeneas/Data/Discriminant.lean:133`), so Lean named it at the
root after the last component of the path, `instDiscriminantErrorIsize` in
both parts, and the second import failed. The third change that the header
of the patch lists names it `<enumeration>.instDiscriminant`, inside the
namespace of the part, so the case expects `translated`.

The evidence is a controlled comparison of two runs of the qualification on
`linux-aarch64`: on the tree of `a7007e6` in the image with the patch
`9656c257`, and on the tree of `7b917a7` in the image with the patch
`75929e7b`, which adds that third change. Of the crate and its 155 cases, the
second tree changes this expectation alone, so neither the host nor the
crate explains the change:

- the generated files, the diagnostics, the external items and the loops of
  all 155 cases are the same;
- the build of `Check.lean` of `r6-same-enum-name` passes instead of failing,
  and the result of the other 154 cases is the same.

The 13 generated files of the targets `fdt`, `page-tables`, `objects`,
`context`, `budget-ledger` and `address-space`, extracted from the tree of
`5303cd9`, are byte for byte the same with both patches. Those of `objects`
and `budget-ledger`, which both extract 7 enumerations of the objects
component, can be imported together only with the new patch.

## Behaviour changes

- 76 kept cases keep the expectation of the CAS project apart from the
  rules above. The other 27 expect what the pinned tools give, which differs
  from what the earlier Charon and Aeneas of the CAS project gave; the
  [revised expectations](#revised-expectations) explain each, and the
  qualification of `cargo xtask formal run` checks them.
- The cases `str_from`, `match-machine-arc` and `term-layout-cut` type-check
  against the krepi definitions in place of the definitions of the CAS
  project. `fromStr` fails with the undefined-behaviour error on bytes that
  are not UTF-8, which no Rust `&str` holds; the comment of the CAS project
  described a deterministic result for such bytes. No kept proof reaches
  either definition.

## Hardware evidence to re-obtain

None: the qualification runs on the host.

## Not carried over

- The 9 cases that reach a `num-*` crate, their modules, the file
  `src/rewrite_value_providers.rs`, the 4 `num-*` dependencies, and the
  directory `verification/externals/Qual/RewriteValues/` of the case
  `rewrite-value-providers`: the crate depends on no crate.
- `src/bin/model_vectors.rs` and `src/bin/provider_vectors/mod.rs`, which
  generated the vectors of the differential checks of models: the gate has
  no such check, and the definitions that the cases use are not models.
- `clippy.toml` of the crate: `cargo xtask check` does not lint the crate,
  whose shapes are inputs of the tools.
- The 15 other proofs of `verification/Casxi/Qualification/`: those of the
  13 kept cases whose `proof` is removed, and `SeriesSummerOwned.lean` and
  `RewriteValues.lean` of removed cases.
- The model definitions of the CAS project that its external declarations
  import: krepi writes its own, as the summary states.
