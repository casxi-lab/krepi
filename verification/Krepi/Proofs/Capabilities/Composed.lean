module

public import Krepi.SpecProperties.Capabilities.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Capabilities.ComposedKernelLemmas
import Krepi.Proofs.Capabilities.ComposedEntryLemmas
import Krepi.Proofs.Capabilities.ComposedReachableLemmas

/-!
# Capabilities: proofs about the composed layer

One theorem for each registered statement of
`Krepi.SpecProperties.Capabilities.Invariants` about the composed layer,
whose type is exactly that statement, in the order of that module: the
establishment of its invariants by the state after `ObjectTable::new` and
`Tables::new`; for each transaction of a write entry and each step of the
composed layer of the objects component that it admits, that it keeps the
composed state well-formed and its invariants; and, on every reachable
state, the invariants and the alignment of each transaction with the steps
of the composed layer of the objects component. This module does not import
the proofs of the invariants of the entries.

A theorem whose proof is `sorry` is planned: `verification/statements.json`
registers it as `planned` until a proof pull request proves it, and the
others as `proved`; a proved theorem restates lemmas of the modules
`Krepi.Proofs.Capabilities.*Lemmas`. No proof module imports this one, so
that a proved module never imports a planned theorem; lemmas that several
proof modules share go into modules of their own that hold no registered
theorem. Mathlib is imported so that the gate counts the heartbeats of each
theorem. No feature document covers the component, so the theorems name no
feature ID.
-/

namespace Krepi.Proofs.Capabilities.Composed

open Krepi.SpecProperties.Capabilities

/-- Proves `ComposedInitHolds`. -/
public theorem composedInitHolds : ComposedInitHolds := fun _ _ _ _ _ _ ht h =>
  ⟨ComposedKernelLemmas.composedInit_wellFormed ht h, ComposedKernelLemmas.composedInit_holds ht h⟩

/-- Proves `ComposedInstallKeeps`. -/
public theorem composedInstallKeeps : ComposedInstallKeeps := fun _ _ hw hh h =>
  ComposedEntryLemmas.stepBy_keeps hw hh h

/-- Proves `ComposedDeriveKeeps`. -/
public theorem composedDeriveKeeps : ComposedDeriveKeeps := fun _ _ hw hh h =>
  ComposedEntryLemmas.stepBy_keeps hw hh h

/-- Proves `ComposedCopyKeeps`. -/
public theorem composedCopyKeeps : ComposedCopyKeeps := fun _ _ hw hh h =>
  ComposedEntryLemmas.stepBy_keeps hw hh h

/-- Proves `ComposedCloseKeeps`. -/
public theorem composedCloseKeeps : ComposedCloseKeeps := fun _ _ hw hh h =>
  ComposedEntryLemmas.stepBy_keeps hw hh h

/-- Proves `ComposedRevokeKeeps`. -/
public theorem composedRevokeKeeps : ComposedRevokeKeeps := fun _ _ hw hh h =>
  ComposedEntryLemmas.stepBy_keeps hw hh h

/-- Proves `ComposedReserveKeeps`. -/
public theorem composedReserveKeeps : ComposedReserveKeeps := fun _ _ hw hh h =>
  ComposedEntryLemmas.stepBy_keeps hw hh h

/-- Proves `ComposedCommitKeeps`. -/
public theorem composedCommitKeeps : ComposedCommitKeeps := fun _ _ hw hh h =>
  ComposedEntryLemmas.stepBy_keeps hw hh h

/-- Proves `ComposedAbortKeeps`. -/
public theorem composedAbortKeeps : ComposedAbortKeeps := fun _ _ hw hh h =>
  ComposedEntryLemmas.stepBy_keeps hw hh h

/-- Proves `ComposedTeardownStepKeeps`. -/
public theorem composedTeardownStepKeeps : ComposedTeardownStepKeeps := fun _ _ hw hh h =>
  ComposedEntryLemmas.stepBy_keeps hw hh h

/-- Proves `ComposedBootRootKeeps`. -/
public theorem composedBootRootKeeps : ComposedBootRootKeeps := fun _ _ hw hh h =>
  ComposedKernelLemmas.composedBootRoot_keeps hw hh h

/-- Proves `ComposedCreateKeeps`. -/
public theorem composedCreateKeeps : ComposedCreateKeeps := fun _ _ hw hh h =>
  ComposedKernelLemmas.composedCreate_keeps hw hh h

/-- Proves `ComposedSpawnKeeps`. -/
public theorem composedSpawnKeeps : ComposedSpawnKeeps := fun _ _ hw hh h =>
  ComposedKernelLemmas.composedSpawn_keeps hw hh h

/-- Proves `ComposedReleaseObjectKeeps`. -/
public theorem composedReleaseObjectKeeps : ComposedReleaseObjectKeeps := fun _ _ hw hh h =>
  ComposedKernelLemmas.composedReleaseObject_keeps hw hh h

/-- Proves `ComposedReapKeeps`. -/
public theorem composedReapKeeps : ComposedReapKeeps := fun _ _ hw hh h =>
  ComposedKernelLemmas.composedReap_keeps hw hh h

/-- Proves `ComposedCountKeeps`. -/
public theorem composedCountKeeps : ComposedCountKeeps := fun _ _ hw hh h =>
  ComposedKernelLemmas.composedCount_keeps hw hh h

/-- Proves `ReachableWellFormed`. -/
public theorem reachableWellFormed : ReachableWellFormed := fun _ h =>
  (ComposedReachableLemmas.reachable_inv h).1

/-- Proves `ReachableHolds`. -/
public theorem reachableHolds : ReachableHolds := fun _ h =>
  (ComposedReachableLemmas.reachable_inv h).2.1

/-- Proves `ReachableProjects`. -/
public theorem reachableProjects : ReachableProjects := fun _ _ _ h ha hs =>
  ComposedReachableLemmas.reachable_projects h ha hs

end Krepi.Proofs.Capabilities.Composed
