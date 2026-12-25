module

public import Krepi.SpecProperties.Creation.FirstCaps
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Creation.InitLemmas

/-!
# Creation: proofs of the invariants of the first capabilities

One theorem for each registered statement of
`Krepi.SpecProperties.Creation.FirstCaps`, whose type is exactly that statement,
in the order of that module: the establishment of the four invariants of the
layer by `ObjectTable::new` and `Tables::new`; that each of the four transactions
and every other transition of the layer keeps each of them; that they hold of
every reachable state; and the two facts about the usage of capability slots that
follow there.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. No proof module imports this one, so that a proved module never
imports a planned theorem; lemmas that several proof modules share go into
modules of their own that hold no registered theorem. Mathlib is imported so
that the gate counts the heartbeats of each theorem. No feature document
covers the component, so the theorems name no feature ID.
-/

namespace Krepi.Proofs.Creation.FirstCaps

open Krepi.SpecProperties.Creation.FirstCaps
open Krepi.Proofs.Creation.InitLemmas

/-- Proves `InitFirstCapsHold`. -/
public theorem initFirstCapsHold : InitFirstCapsHold :=
  fun _ _ _ _ _ _ ht hs => init_firstCapsHold ht hs

/-- Proves `InitSlotsExact`. -/
public theorem initSlotsExact : InitSlotsExact :=
  fun _ _ _ _ _ _ ht hs => init_slotsExact ht hs

/-- Proves `InitSlotLimits`. -/
public theorem initSlotLimits : InitSlotLimits :=
  fun _ _ _ _ _ _ ht hs => init_slotLimits ht hs

/-- Proves `InitOrdinaryOnly`. -/
public theorem initOrdinaryOnly : InitOrdinaryOnly :=
  fun _ _ _ _ _ tables ht _ => init_ordinaryOnly ht tables

/-- Proves `BootRootFirstCapsHold`. -/
public theorem bootRootFirstCapsHold : BootRootFirstCapsHold := by
  sorry

/-- Proves `BootRootSlotsExact`. -/
public theorem bootRootSlotsExact : BootRootSlotsExact := by
  sorry

/-- Proves `BootRootSlotLimits`. -/
public theorem bootRootSlotLimits : BootRootSlotLimits := by
  sorry

/-- Proves `BootRootOrdinaryOnly`. -/
public theorem bootRootOrdinaryOnly : BootRootOrdinaryOnly := by
  sorry

/-- Proves `CreateEndpointFirstCapsHold`. -/
public theorem createEndpointFirstCapsHold : CreateEndpointFirstCapsHold := by
  sorry

/-- Proves `CreateEndpointSlotsExact`. -/
public theorem createEndpointSlotsExact : CreateEndpointSlotsExact := by
  sorry

/-- Proves `CreateEndpointSlotLimits`. -/
public theorem createEndpointSlotLimits : CreateEndpointSlotLimits := by
  sorry

/-- Proves `CreateEndpointOrdinaryOnly`. -/
public theorem createEndpointOrdinaryOnly : CreateEndpointOrdinaryOnly := by
  sorry

/-- Proves `CreateNotificationFirstCapsHold`. -/
public theorem createNotificationFirstCapsHold : CreateNotificationFirstCapsHold := by
  sorry

/-- Proves `CreateNotificationSlotsExact`. -/
public theorem createNotificationSlotsExact : CreateNotificationSlotsExact := by
  sorry

/-- Proves `CreateNotificationSlotLimits`. -/
public theorem createNotificationSlotLimits : CreateNotificationSlotLimits := by
  sorry

/-- Proves `CreateNotificationOrdinaryOnly`. -/
public theorem createNotificationOrdinaryOnly : CreateNotificationOrdinaryOnly := by
  sorry

/-- Proves `SpawnCommitFirstCapsHold`. -/
public theorem spawnCommitFirstCapsHold : SpawnCommitFirstCapsHold := by
  sorry

/-- Proves `SpawnCommitSlotsExact`. -/
public theorem spawnCommitSlotsExact : SpawnCommitSlotsExact := by
  sorry

/-- Proves `SpawnCommitSlotLimits`. -/
public theorem spawnCommitSlotLimits : SpawnCommitSlotLimits := by
  sorry

/-- Proves `SpawnCommitOrdinaryOnly`. -/
public theorem spawnCommitOrdinaryOnly : SpawnCommitOrdinaryOnly := by
  sorry

/-- Proves `OtherFirstCapsHold`. -/
public theorem otherFirstCapsHold : OtherFirstCapsHold := by
  sorry

/-- Proves `OtherSlotsExact`. -/
public theorem otherSlotsExact : OtherSlotsExact := by
  sorry

/-- Proves `OtherSlotLimits`. -/
public theorem otherSlotLimits : OtherSlotLimits := by
  sorry

/-- Proves `OtherOrdinaryOnly`. -/
public theorem otherOrdinaryOnly : OtherOrdinaryOnly := by
  sorry

/-- Proves `ReachableHolds`. -/
public theorem reachableHolds : ReachableHolds := by
  sorry

/-- Proves `ReachableChargeCovered`. -/
public theorem reachableChargeCovered : ReachableChargeCovered := by
  sorry

/-- Proves `ReachableEmptyCountsNone`. -/
public theorem reachableEmptyCountsNone : ReachableEmptyCountsNone := by
  sorry

end Krepi.Proofs.Creation.FirstCaps
