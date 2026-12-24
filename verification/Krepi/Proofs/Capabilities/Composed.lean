module

public import Krepi.SpecProperties.Capabilities.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Capabilities.ComposedKernelLemmas
import Krepi.Proofs.Capabilities.ComposedEntryLemmas
import Krepi.Proofs.Capabilities.CapReachableLemmas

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
`Krepi.Proofs.Capabilities.Invariants`, only the helper modules whose lemmas
it restates.

Every theorem here restates lemmas of the modules
`Krepi.Proofs.Capabilities.*Lemmas`, which hold the proofs. No proof module
imports this one; lemmas that several proof modules share go into
modules of their own that hold no registered theorem. Mathlib is imported so
that the gate counts the heartbeats of each theorem.
-/

namespace Krepi.Proofs.Capabilities.Composed

open Krepi.SpecProperties.Capabilities

/-- Proves `ComposedInitHolds`. Feature: `krepi.kernel.capabilities`. -/
public theorem composedInitHolds : ComposedInitHolds := fun _ _ _ _ _ _ ht h =>
  ⟨ComposedKernelLemmas.composedInit_wellFormed ht h, ComposedKernelLemmas.composedInit_holds ht h⟩

/-- Proves `ComposedInstallKeeps`. Feature: `krepi.kernel.capabilities`. -/
public theorem composedInstallKeeps : ComposedInstallKeeps := fun _ _ hw hh h =>
  ComposedEntryLemmas.stepBy_keeps hw hh h

/-- Proves `ComposedDeriveKeeps`. Feature: `krepi.kernel.capabilities`. -/
public theorem composedDeriveKeeps : ComposedDeriveKeeps := fun _ _ hw hh h =>
  ComposedEntryLemmas.stepBy_keeps hw hh h

/-- Proves `ComposedCopyKeeps`. Feature: `krepi.kernel.capabilities`. -/
public theorem composedCopyKeeps : ComposedCopyKeeps := fun _ _ hw hh h =>
  ComposedEntryLemmas.stepBy_keeps hw hh h

/-- Proves `ComposedCloseKeeps`. Feature: `krepi.kernel.capabilities`. -/
public theorem composedCloseKeeps : ComposedCloseKeeps := fun _ _ hw hh h =>
  ComposedEntryLemmas.stepBy_keeps hw hh h

/-- Proves `ComposedRevokeKeeps`. Feature: `krepi.kernel.capabilities`. -/
public theorem composedRevokeKeeps : ComposedRevokeKeeps := fun _ _ hw hh h =>
  ComposedEntryLemmas.stepBy_keeps hw hh h

/-- Proves `ComposedReserveKeeps`. Feature: `krepi.kernel.capabilities`. -/
public theorem composedReserveKeeps : ComposedReserveKeeps := fun _ _ hw hh h =>
  ComposedEntryLemmas.stepBy_keeps hw hh h

/-- Proves `ComposedCommitKeeps`. Feature: `krepi.kernel.capabilities`. -/
public theorem composedCommitKeeps : ComposedCommitKeeps := fun _ _ hw hh h =>
  ComposedEntryLemmas.stepBy_keeps hw hh h

/-- Proves `ComposedAbortKeeps`. Feature: `krepi.kernel.capabilities`. -/
public theorem composedAbortKeeps : ComposedAbortKeeps := fun _ _ hw hh h =>
  ComposedEntryLemmas.stepBy_keeps hw hh h

/-- Proves `ComposedTeardownStepKeeps`. Feature: `krepi.kernel.capabilities`. -/
public theorem composedTeardownStepKeeps : ComposedTeardownStepKeeps := fun _ _ hw hh h =>
  ComposedEntryLemmas.stepBy_keeps hw hh h

/-- Proves `ComposedBootRootKeeps`. Feature: `krepi.kernel.capabilities`. -/
public theorem composedBootRootKeeps : ComposedBootRootKeeps := fun _ _ hw hh h =>
  ComposedKernelLemmas.composedBootRoot_keeps hw hh h

/-- Proves `ComposedCreateKeeps`. Feature: `krepi.kernel.capabilities`. -/
public theorem composedCreateKeeps : ComposedCreateKeeps := fun _ _ hw hh h =>
  ComposedKernelLemmas.composedCreate_keeps hw hh h

/-- Proves `ComposedSpawnKeeps`. Feature: `krepi.kernel.capabilities`. -/
public theorem composedSpawnKeeps : ComposedSpawnKeeps := fun _ _ hw hh h =>
  ComposedKernelLemmas.composedSpawn_keeps hw hh h

/-- Proves `ComposedReleaseObjectKeeps`. Feature: `krepi.kernel.capabilities`. -/
public theorem composedReleaseObjectKeeps : ComposedReleaseObjectKeeps := fun _ _ hw hh h =>
  ComposedKernelLemmas.composedReleaseObject_keeps hw hh h

/-- Proves `ComposedReapKeeps`. Feature: `krepi.kernel.capabilities`. -/
public theorem composedReapKeeps : ComposedReapKeeps := fun _ _ hw hh h =>
  ComposedKernelLemmas.composedReap_keeps hw hh h

/-- Proves `ComposedCountKeeps`. Feature: `krepi.kernel.capabilities`. -/
public theorem composedCountKeeps : ComposedCountKeeps := fun _ _ hw hh h =>
  ComposedKernelLemmas.composedCount_keeps hw hh h

/-- Proves `ReachableWellFormed`. Feature: `krepi.kernel.capabilities`. -/
public theorem reachableWellFormed : ReachableWellFormed := fun _ h =>
  (CapReachableLemmas.reachable_inv h).1

/-- Proves `ReachableHolds`. Feature: `krepi.kernel.capabilities`. -/
public theorem reachableHolds : ReachableHolds := fun _ h =>
  (CapReachableLemmas.reachable_inv h).2.1

/-- Proves `ReachableProjects`. Feature: `krepi.kernel.capabilities`. -/
public theorem reachableProjects : ReachableProjects := fun _ _ _ h ha hs =>
  CapReachableLemmas.reachable_projects h ha hs

end Krepi.Proofs.Capabilities.Composed
