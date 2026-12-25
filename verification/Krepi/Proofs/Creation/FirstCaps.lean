module

public import Krepi.SpecProperties.Creation.FirstCaps
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Creation.BootLayerLemmas
import Krepi.Proofs.Creation.CreateLayerLemmas
import Krepi.Proofs.Creation.InitLemmas
import Krepi.Proofs.Creation.OtherLemmas
import Krepi.Proofs.Creation.ReachableLemmas
import Krepi.Proofs.Creation.SpawnLemmas

/-!
# Creation: proofs of the invariants of the first capabilities

One theorem for each registered statement of
`Krepi.SpecProperties.Creation.FirstCaps`, whose type is exactly that statement,
in the order of that module: the establishment of the four invariants of the
layer by `ObjectTable::new` and `Tables::new`; that each of the four transactions
and every other transition of the layer keeps each of them; that they hold of
every reachable state; and the two facts about the usage of capability slots that
follow there.

Every theorem here is proved: the establishment from one lemma for each
invariant, and the preservation from one lemma for each transaction and one for
every other transition, which gives the four invariants together;
`reachableHolds` follows from these lemmas by induction on the steps to a
reachable state, and `reachableChargeCovered` and `reachableEmptyCountsNone`
from the invariants of that state. No proof module imports this one; the lemmas
are in modules of their own that hold no registered theorem. Mathlib is imported
so that the gate counts the heartbeats of each theorem. No feature document
covers the component, so the theorems name no feature ID.
-/

namespace Krepi.Proofs.Creation.FirstCaps

open Krepi.SpecProperties.Creation.FirstCaps
open Krepi.Proofs.Creation.BootLayerLemmas
open Krepi.Proofs.Creation.CreateLayerLemmas
open Krepi.Proofs.Creation.InitLemmas
open Krepi.Proofs.Creation.OtherLemmas
open Krepi.Proofs.Creation.ReachableLemmas
open Krepi.Proofs.Creation.SpawnLemmas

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
public theorem bootRootFirstCapsHold : BootRootFirstCapsHold :=
  fun _ _ h e => (bootRoot_keeps h e).1

/-- Proves `BootRootSlotsExact`. -/
public theorem bootRootSlotsExact : BootRootSlotsExact :=
  fun _ _ h e => (bootRoot_keeps h e).2.1

/-- Proves `BootRootSlotLimits`. -/
public theorem bootRootSlotLimits : BootRootSlotLimits :=
  fun _ _ h e => (bootRoot_keeps h e).2.2.1

/-- Proves `BootRootOrdinaryOnly`. -/
public theorem bootRootOrdinaryOnly : BootRootOrdinaryOnly :=
  fun _ _ h e => (bootRoot_keeps h e).2.2.2

/-- Proves `CreateEndpointFirstCapsHold`. -/
public theorem createEndpointFirstCapsHold : CreateEndpointFirstCapsHold :=
  fun _ _ h e => (createEndpoint_step h e).1

/-- Proves `CreateEndpointSlotsExact`. -/
public theorem createEndpointSlotsExact : CreateEndpointSlotsExact :=
  fun _ _ h e => (createEndpoint_step h e).2.1

/-- Proves `CreateEndpointSlotLimits`. -/
public theorem createEndpointSlotLimits : CreateEndpointSlotLimits :=
  fun _ _ h e => (createEndpoint_step h e).2.2.1

/-- Proves `CreateEndpointOrdinaryOnly`. -/
public theorem createEndpointOrdinaryOnly : CreateEndpointOrdinaryOnly :=
  fun _ _ h e => (createEndpoint_step h e).2.2.2

/-- Proves `CreateNotificationFirstCapsHold`. -/
public theorem createNotificationFirstCapsHold : CreateNotificationFirstCapsHold :=
  fun _ _ h e => (createNotification_step h e).1

/-- Proves `CreateNotificationSlotsExact`. -/
public theorem createNotificationSlotsExact : CreateNotificationSlotsExact :=
  fun _ _ h e => (createNotification_step h e).2.1

/-- Proves `CreateNotificationSlotLimits`. -/
public theorem createNotificationSlotLimits : CreateNotificationSlotLimits :=
  fun _ _ h e => (createNotification_step h e).2.2.1

/-- Proves `CreateNotificationOrdinaryOnly`. -/
public theorem createNotificationOrdinaryOnly : CreateNotificationOrdinaryOnly :=
  fun _ _ h e => (createNotification_step h e).2.2.2

/-- Proves `SpawnCommitFirstCapsHold`. -/
public theorem spawnCommitFirstCapsHold : SpawnCommitFirstCapsHold :=
  fun _ _ h e => (spawnCommit_step h e).1

/-- Proves `SpawnCommitSlotsExact`. -/
public theorem spawnCommitSlotsExact : SpawnCommitSlotsExact :=
  fun _ _ h e => (spawnCommit_step h e).2.1

/-- Proves `SpawnCommitSlotLimits`. -/
public theorem spawnCommitSlotLimits : SpawnCommitSlotLimits :=
  fun _ _ h e => (spawnCommit_step h e).2.2.1

/-- Proves `SpawnCommitOrdinaryOnly`. -/
public theorem spawnCommitOrdinaryOnly : SpawnCommitOrdinaryOnly :=
  fun _ _ h e => (spawnCommit_step h e).2.2.2

/-- Proves `OtherFirstCapsHold`. -/
public theorem otherFirstCapsHold : OtherFirstCapsHold :=
  fun _ _ h e => (other_holds h e).1

/-- Proves `OtherSlotsExact`. -/
public theorem otherSlotsExact : OtherSlotsExact :=
  fun _ _ h e => (other_holds h e).2.1

/-- Proves `OtherSlotLimits`. -/
public theorem otherSlotLimits : OtherSlotLimits :=
  fun _ _ h e => (other_holds h e).2.2.1

/-- Proves `OtherOrdinaryOnly`. -/
public theorem otherOrdinaryOnly : OtherOrdinaryOnly :=
  fun _ _ h e => (other_holds h e).2.2.2

/-- Proves `ReachableHolds`. -/
public theorem reachableHolds : ReachableHolds :=
  fun _ h => firstCaps_holds h

/-- Proves `ReachableChargeCovered`. -/
public theorem reachableChargeCovered : ReachableChargeCovered :=
  fun _ _ _ _ h hr _ ht => charge_covered (firstCaps_holds h) hr ht

/-- Proves `ReachableEmptyCountsNone`. -/
public theorem reachableEmptyCountsNone : ReachableEmptyCountsNone :=
  fun _ _ _ h hr hf => empty_counts (firstCaps_holds h) hr hf

end Krepi.Proofs.Creation.FirstCaps
