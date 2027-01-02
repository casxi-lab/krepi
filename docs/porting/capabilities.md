---
source: prototype@ec8305c618a8f4e84e0707fa56beac5673f4675e
paths:
  - src/capabilities/authorities.rs
  - src/capabilities/cleanup.rs
  - src/capabilities/grants.rs
  - src/capabilities/mod.rs
  - src/capabilities/notifications.rs
  - src/capabilities/publication.rs
  - src/capabilities/reservation.rs
  - src/capabilities/target.rs
  - src/capabilities/tests.rs
  - src/capabilities/tests/admission.rs
  - src/capabilities/tests/endpoints.rs
  - src/capabilities/tests/endpoints/admission.rs
  - src/capabilities/tests/endpoints/lifetime.rs
  - src/capabilities/tests/lifetime.rs
  - src/capabilities/tests/quota.rs
  - src/capabilities/tests/transfers.rs
  - src/capabilities/transfer.rs
  - src/capabilities/types.rs
  - src/objects/tests.rs
destination:
  - kernel/src/capabilities.rs
  - kernel/src/capabilities
treatment: redesigned
features:
  - krepi.kernel.capabilities
---

# Porting record: kernel/src/capabilities.rs

## Summary

The module `capabilities` of the provable core `krepi-kernel`, the code of
the [capabilities contract](../domains/objects-capabilities/capabilities/contract.md):
the tables with their handles and rights, the lookup, the installation of
the first capability of an object, derivation with badges, copy, `close`,
the steps of revocation and of teardown, the table side of transfer and the
counts of the capabilities of each object. It is new code, written from the
contract in the [provable Rust subset](../conventions/provable-subset.md)
and the code shapes of the
[proof path](../domains/objects-capabilities/capabilities/proof.md#code-shapes);
no code of the prototype's registry is taken. What the prototype gives are
the rules that the contract takes as clauses of its own, with their
[references](../domains/objects-capabilities/capabilities/contract.md#references),
and the host tests: 38 of `src/capabilities/tests`, which the contract
freezes as its
[legacy test vectors](../domains/objects-capabilities/capabilities/contract.md#legacy-test-vectors),
and `objects-7` of the objects contract, whose rules of rights are those of
this component. All 39 are replayed in
`kernel/src/capabilities/tests/results.rs`.

| Legacy path | krepi path |
| --- | --- |
| `src/capabilities/mod.rs` and `types.rs`: the registry, its spaces and nodes, the rights, the errors and the resolution of a token | `kernel/src/capabilities.rs`, `kernel/src/capabilities/entry.rs`, `reads.rs` and `lookup.rs`, from the contract |
| `src/capabilities/grants.rs`, `authorities.rs` and `notifications.rs`: seeding and derivation | `kernel/src/capabilities/placing.rs`, from the contract |
| `src/capabilities/target.rs`: the references that a node holds to its object | `kernel/src/capabilities/counts.rs`, the counts of capabilities, from the contract |
| `src/capabilities/cleanup.rs`: close, revocation and the teardown of a space | `kernel/src/capabilities/removal.rs`, the deletion of an entry, and `revocation.rs`, the steps of a revocation and of a teardown, from the contract |
| `src/capabilities/transfer.rs`: the offer, commit and abort of a transfer | `kernel/src/capabilities/transfer.rs`, with the reservation in `placing.rs`, from the contract |
| `src/capabilities/reservation.rs`: the limits of the spaces and the reserves of control spaces | None: each process slot has a table of one size, without a reserve |
| `src/capabilities/publication.rs`: the first capability of a new thread | None: `install` in the write set that allocates the object takes its place |
| `src/capabilities/tests.rs` and `tests/endpoints.rs`: fixtures and module declarations | The fixture of `kernel/src/capabilities/tests/results.rs` |
| `src/capabilities/tests/admission.rs`: 8 tests | `kernel/src/capabilities/tests/results.rs` |
| `src/capabilities/tests/endpoints/admission.rs`: 5 tests | `kernel/src/capabilities/tests/results.rs` |
| `src/capabilities/tests/endpoints/lifetime.rs`: 5 tests | `kernel/src/capabilities/tests/results.rs` |
| `src/capabilities/tests/lifetime.rs`: 9 tests | `kernel/src/capabilities/tests/results.rs` |
| `src/capabilities/tests/quota.rs`: 4 tests | `kernel/src/capabilities/tests/results.rs` |
| `src/capabilities/tests/transfers.rs`: 7 tests | `kernel/src/capabilities/tests/results.rs` |
| `src/objects/tests.rs`: `objects-7` of the objects contract | `kernel/src/capabilities/tests/results.rs` |

## Changes

- **Design.** The module is written from the contract, not from the
  prototype's `Registry`: the contract's behaviour changes and its error
  table list what differs, among them a table of slots for each process in
  place of one array of nodes for the kernel, generations in place of a
  counter of tokens, and counts in place of references that hold an object.
- **Storage.** The registry was one value with its spaces and nodes, which
  a close, a revocation and a teardown copied whole. Here the entries lie
  in the storage that the boot carves, as words that the object table holds
  and that this module alone reads and writes as fields, and a write entry
  changes copies in the write-set buffer that the composer commits or
  discards.
- **Links.** A node held the key of its parent, and the prototype found the
  descendants of a node by walking the parents of every node. Here an entry
  holds the references of its ancestors, at most 16, of its two siblings and
  of the ends of the chain of its children, so each operation does a bounded
  amount of work that does not grow with the tables.
- **Steps.** A revocation and the teardown of a space each ran to their end
  in one call. Here each call is one transaction of bounded work: a
  revocation sets the mark of its target and then deletes at most 4
  capabilities in a call, and a teardown takes at most 4 slots in a step.
  The progress of a revocation is in the tables alone.
- **Kinds.** The prototype had one entry for each kind of target to seed
  and to resolve. Here `install` and `lookup` take the kind, which gives
  the pool and the rights.
- **Layout.** The types and the entries are in
  `kernel/src/capabilities.rs`, and the files below
  `kernel/src/capabilities` hold their bodies: the words of an entry in
  `entry.rs`, the reads in `reads.rs`, the checks of a handle in
  `lookup.rs`, the new capabilities in `placing.rs`, the deletion in
  `removal.rs`, the steps of a revocation and of a teardown in
  `revocation.rs`, the commit and the abort of a transfer in `transfer.rs`
  and the counts in `counts.rs`.
- **Per-CPU state.** The object table, the tables and the write-set buffer
  come in as arguments; the module has no global state.

## Tests carried over

The vector file
`verification/vectors/objects-capabilities/capabilities.vectors` holds the
38 vectors of the contract and `objects-7`, in 389 cases. Each has a test of
its own in `kernel/src/capabilities/tests/results.rs`, named after its
vector, which asserts the expected output of each case, and a further test
writes the outputs for the comparison with the replay of the specification,
which the contract names. The expected outputs are
those of the contract's rows, which differ from the prototype's assertions
where its behaviour changes say so.

| Vector | Legacy test | Cases |
| --- | --- | ---: |
| `caps-admission-1` | `configuration_rights_and_exact_owner_are_checked` | 39 |
| `caps-admission-2` | `foreign_namespace_and_forged_tokens_confer_no_authority` | 6 |
| `caps-admission-3` | `resolution_returns_only_requested_native_authority` | 3 |
| `caps-admission-4` | `derivation_can_only_reduce_granted_rights` | 7 |
| `caps-admission-5` | `full_local_quota_and_global_nodes_fail_without_retaining` | 6 |
| `caps-admission-6` | `closed_ancestry_keeps_global_node_quota_charged` | 8 |
| `caps-admission-7` | `token_and_space_generations_never_wrap` | 5 |
| `caps-admission-8` | `dead_target_and_attenuated_native_seed_fail_atomically` | 1 |
| `caps-endpoint-admission-1` | `endpoint_and_thread_capabilities_reject_cross_kind_resolution` | 14 |
| `caps-endpoint-admission-2` | `derivation_preserves_badge_kind_and_attenuation` | 10 |
| `caps-endpoint-admission-3` | `seed_rejects_attenuated_foreign_and_stale_endpoints_atomically` | 2 |
| `caps-endpoint-admission-4` | `closed_endpoint_cannot_gain_new_authority_but_keeps_cleanup_identity` | 6 |
| `caps-endpoint-admission-5` | `token_and_capacity_failure_do_not_retain_endpoint` | 7 |
| `caps-endpoint-lifetime-1` | `endpoint_tombstones_preserve_nonlocal_descendants_until_revoke` | 12 |
| `caps-endpoint-lifetime-2` | `dead_service_rejects_new_authority_and_pins_backing_until_cleanup` | 4 |
| `caps-endpoint-lifetime-3` | `mixed_target_cleanup_preflights_every_reference_before_releasing` | 6 |
| `caps-endpoint-lifetime-4` | `cleanup_aggregates_one_endpoint_across_distinct_badges` | 7 |
| `caps-endpoint-lifetime-5` | `dead_namespace_cleanup_and_reuse_preserve_outward_endpoint_caps` | 10 |
| `caps-lifetime-1` | `closed_intermediate_survives_until_ancestor_revocation` | 12 |
| `caps-lifetime-2` | `dead_target_remains_queryable_but_cannot_be_derived_or_reaped` | 5 |
| `caps-lifetime-3` | `dead_caller_loses_access_before_explicit_table_teardown` | 3 |
| `caps-lifetime-4` | `owner_space_reuse_does_not_inherit_tombstone_authority` | 7 |
| `caps-lifetime-5` | `recycled_cap_slot_gets_a_distinct_scalar_token` | 5 |
| `caps-lifetime-6` | `full_depth_chain_prunes_in_reverse_order` | 13 |
| `caps-lifetime-7` | `revoke_only_removes_the_selected_subtree` | 8 |
| `caps-lifetime-8` | `cleanup_preflight_is_atomic_across_multiple_targets` | 6 |
| `caps-lifetime-9` | `full_depth_reserved_chain_returns_both_namespace_reservations` | 8 |
| `caps-quota-1` | `hidden_receive_reserves_live_quota_before_commit` | 13 |
| `caps-quota-2` | `pending_move_retains_source_live_quota_until_resolution` | 22 |
| `caps-quota-3` | `cancelled_or_revoked_receive_releases_only_its_reservation` | 22 |
| `caps-quota-4` | `closed_source_does_not_release_destination_reservation_before_abort` | 9 |
| `caps-transfer-1` | `hidden_copy_reserves_capacity_and_commits_attenuated_rights_once` | 13 |
| `caps-transfer-2` | `pending_move_locks_source_and_abort_restores_only_original_authority` | 12 |
| `caps-transfer-3` | `committed_move_keeps_closed_ancestry_charged_until_destination_closes` | 7 |
| `caps-transfer-4` | `revocation_drains_pending_move_without_resurrecting_source_or_reused_slot` | 11 |
| `caps-transfer-5` | `failed_offer_is_atomic_on_rights_and_capacity` | 12 |
| `caps-transfer-6` | `source_and_destination_death_each_abort_without_revival` | 14 |
| `caps-transfer-7` | `ordinary_closed_nodes_cannot_consume_reserved_control_capacity` | 26 |
| `objects-7` | `attenuated_receipts_cannot_regain_control_or_change_state` | 8 |

Replayed in part; the other assertions of the test have no case:

- `caps-admission-1`: the registry number, a second space of one owner, the
  limits of a space and the owner receipts with fewer rights belong to the
  prototype's registration of spaces; a table is that of its process slot.
- `caps-admission-2`: another registry and a caller of another pool; there
  is no registry number, and the caller is never an argument of an
  operation.
- `caps-admission-3`, `caps-endpoint-admission-1` and `caps-transfer-2`:
  native handles restricted to the rights asked, and GRANT, REVOKE or every
  right as the rights of a resolution; a reference carries no rights, and an
  operation asks for its own.
- `caps-admission-5`: the capacities of nodes and of spaces of the registry;
  a table has its own slots.
- `caps-admission-7` and `caps-endpoint-admission-5`: the end of the
  counter of tokens and of the generations of spaces; each slot has a
  generation of its own.
- `caps-endpoint-lifetime-3`, `caps-endpoint-lifetime-4` and
  `caps-lifetime-8`: a count that the test damages, which made a teardown
  fail; only the entries of the module change a count.
- `caps-endpoint-lifetime-5`, `caps-lifetime-3`, `caps-lifetime-4`,
  `caps-lifetime-9`, `caps-transfer-3` and `caps-transfer-7`: the refusals
  for a dead caller, whose thread runs no more, and the spaces with their
  receipts, duplicate owners and control reserves, as above.
- `caps-transfer-6`: the refusal of a commit after the termination of a
  process, before the teardown of its table; the termination belongs to the
  lifecycle component.
- `caps-admission-8`, `caps-endpoint-admission-4`,
  `caps-endpoint-lifetime-2` and `caps-lifetime-2`: the refusals for a dead
  target, a closed endpoint and an endpoint whose owner is dead, and the
  refused reaping of an object that a capability names; the states of an
  object are not checks of this component, and a capability holds back no
  reclamation.
- `caps-endpoint-admission-3`: native handles with fewer rights, as above.
  The installation of an endpoint of another object table, `WrongPool`,
  cannot be written in the notation of the vector file, which has one
  table;
  `an_installation_gives_the_error_of_its_first_broken_check` of
  `kernel/src/capabilities/tests/filling.rs` makes it with the number of
  another pool.
- `objects-7`: creating a thread, terminating a process or a thread,
  beginning a wait and retaining a resource are operations of other
  components. The part of the row that is here is the lookup for the right
  that each of them needs, which the lookups for CONTROL of a process and of
  a thread refuse with `PermissionDenied`.

## Behaviour changes

Each behaviour change of the contract that concerns an entry of the module
is fixed by the vectors that it changes, and by the tests of the module in
the files below `kernel/src/capabilities/tests`:

- **Handles.** A handle is a slot with its generation, where a token came
  from one counter of the registry
  (`ex1_a_handle_is_the_slot_and_its_generation` of `examples.rs`,
  `forged_out_of_range_and_stale_handles_are_refused` of `handles.rs`, and
  `caps-lifetime-5`).
- **One table for each process slot.** The generations of a table start
  again for each process that occupies the slot, and no space is registered
  (`a_slot_retires_and_the_next_process_starts_anew` of `handles.rs`).
- **The slot is named.** The caller names the slot of a new capability:
  `InvalidSlot` and `SlotOccupied` take the place of the prototype's
  `QuotaExceeded` and `NodeCapacity`
  (`every_slot_of_a_table_takes_a_capability_and_no_slot_beyond_it` of
  `handles.rs` and `a_child_gives_the_error_of_its_first_broken_check` of
  `filling.rs`).
- **Depth.** A chain ends at 16 live ancestors with `DepthExceeded`, where
  the nodes of the registry bounded it
  (`a_chain_ends_at_sixteen_live_ancestors` of `filling.rs`).
- **Close deletes.** A close empties its slot at once and its children take
  its place in the chain of its siblings, where a closed node stayed while
  it had descendants
  (`the_children_of_a_closed_capability_take_its_place` of `close.rs`).
- **Capabilities do not hold objects.** The last capability of an endpoint
  or a notification releases it, and a capability of any other object goes
  stale when the object is released, where each node held a reference that
  kept its object
  (`the_last_capability_releases_its_object_and_credits_the_owner`,
  `other_objects_outlive_their_last_capability` and
  `a_close_of_a_stale_capability_changes_no_count` of `close.rs`).
- **Revocation in steps.** The first call of a revocation ends every use of
  the descendants, the later ones delete them, and the last one reports
  completion, where one call deleted them all and returned their number
  (`a_pending_revocation_ends_every_use_of_the_subtree` and
  `the_steps_remove_a_tree_in_post_order` of `revocation.rs`, and
  `caps-lifetime-1`, `caps-lifetime-7` and `caps-transfer-4`).
- **A move frees its source.** The commit of a move deletes the source, and
  the received capability takes its place, where the source stayed as a
  closed node charged to the sender
  (`a_copy_and_a_move_are_committed_and_aborted` of `transfer.rs`,
  `caps-quota-2` and `caps-transfer-3`).
- **What ends a transfer.** The commit of a transfer fails once its
  reservation or the source of its move is deleted, by a teardown among
  others, not because a process is terminated
  (`a_teardown_of_either_side_ends_a_pending_move` of `transfer.rs`,
  `caps-quota-4` and `caps-transfer-6`). A copy commits also after the close
  of its source, where the prototype refused it
  (`a_copy_outlives_its_source` of `transfer.rs`).
- **Teardown in steps.** A teardown takes the slots of the table in steps
  and leaves the descendants in other tables below the ancestors that are
  left, where it left closed nodes
  (`a_teardown_leaves_the_descendants_in_other_tables` of `teardown.rs`,
  `caps-lifetime-4` and `caps-lifetime-6`).
- **States of other components.** No entry checks the lifecycle state of the
  caller or of the object, or whether an endpoint is closed, where the
  prototype gave `InvalidState` (`caps-endpoint-admission-4`,
  `caps-endpoint-lifetime-2` and `caps-lifetime-2`).
- **Badges.** A derivation sets the badge, once, where the seeding of an
  endpoint did (`a_badge_is_set_once_and_kept` of `filling.rs`).
- **Rights.** A mask has five bits, and each kind defines its own
  (`each_mask_gives_exactly_its_rights_or_an_error` of `filling.rs`).
- **Errors.** `InvalidHandle`, `NoCapability` and `StaleHandle` take the
  place of `UnknownToken`, and an entry whose revocation or move is pending
  has an error of its own
  (`a_lookup_gives_the_error_of_its_first_broken_check` of `handles.rs`).

## Hardware evidence to re-obtain

The prototype ran the QEMU suites of
`tools/src/suites/kernel/capabilities.rs`, tokens, derivation, revocation
and the termination of owners from EL0, and of
`tools/src/suites/kernel/transfers.rs`, the copy and the move of capabilities
in messages. krepi has the tokens, derivation and revocation of one process
from EL0, in the case `dispatch` of `cargo xtask qemu-boot`, and a call that
copies and one that moves a capability to another process, in the case
`budget-schedule`, and the end of an owner, in the cases `process-faults` and,
with objects and capabilities of its own, `process-end`. The rest is the QEMU tests
that the contract's
[testing obligations](../domains/objects-capabilities/capabilities/contract.md#testing-obligations)
name.

## Not carried over

- The prototype's registry itself, with its spaces, their limits, their
  receipts and control reserves, its native handles with restricted rights
  and its counts of spaces and nodes: the module is written from the
  contract, whose error table states what each of its errors became.
- The tests of `src/objects/tests.rs` other than `objects-7`: they belong to
  the [object table](objects.md), the [scheduler](scheduler.md) and the
  components of waits and lifetimes.
