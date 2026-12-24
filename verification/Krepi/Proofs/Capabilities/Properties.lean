module

public import Krepi.SpecProperties.Capabilities.Properties
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Capabilities.CapPropertiesLemmas
import Krepi.Proofs.Capabilities.CapReachableLemmas
import Krepi.Proofs.Capabilities.CapWritesLemmas

/-!
# Capabilities: proofs of the properties

One theorem for each property of
`Krepi.SpecProperties.Capabilities.Properties`, whose type is exactly that
property, in the order of that module.

Every theorem here is proved from lemmas of the modules
`Krepi.Proofs.Capabilities.*Lemmas`, which hold the proofs. No proof module
imports this one; lemmas that several proof modules share go into
modules of their own that hold no registered theorem. Mathlib is imported so
that the gate counts the heartbeats of each theorem.
-/

namespace Krepi.Proofs.Capabilities.Properties

open Krepi.SpecProperties.Capabilities
open CapReachableLemmas (reachable_inv)

/-- Proves `RightsNeverGrow`. Feature: `krepi.kernel.capabilities`. -/
public theorem rightsNeverGrow : RightsNeverGrow := by
  exact ⟨fun _ _ _ _ _ _ _ _ h => CapPropertiesLemmas.derive_rights h,
    fun _ _ _ _ _ _ h => CapPropertiesLemmas.copy_rights h,
    fun _ _ _ _ _ _ _ _ _ h => CapPropertiesLemmas.reserve_rights h⟩

/-- Proves `RevokeEmptiesSubtree`. Feature: `krepi.kernel.capabilities`. -/
public theorem revokeEmptiesSubtree : RevokeEmptiesSubtree := fun _ _ _ _ hr h =>
  CapPropertiesLemmas.revokeEmpties_core (reachable_inv hr).1 (reachable_inv hr).2.1 h

/-- Proves `WritesWithinKeys`. Feature: `krepi.kernel.capabilities`. -/
public theorem writesWithinKeys : WritesWithinKeys := fun _ hr =>
  CapWritesLemmas.writes_core (reachable_inv hr).1.1 (reachable_inv hr).2.2.1.1

/-- Proves `ClosedHandleRefused`. Feature: `krepi.kernel.capabilities`. -/
public theorem closedHandleRefused : ClosedHandleRefused := by
  exact fun _ _ _ _ h => CapPropertiesLemmas.close_refused h

/-- Proves `GenerationsGrow`. Feature: `krepi.kernel.capabilities`. -/
public theorem generationsGrow : GenerationsGrow := fun _ _ _ _ hr hs hx =>
  CapPropertiesLemmas.generationsGrow_core (reachable_inv (.step hr hs)).2.1.1.1 hs hx

/-- Proves `DeletionsBounded`. Feature: `krepi.kernel.capabilities`. -/
public theorem deletionsBounded : DeletionsBounded := by
  exact ⟨fun _ _ _ _ _ h => CapPropertiesLemmas.revoke_fc h,
    fun _ _ _ _ _ h =>
      ⟨(CapPropertiesLemmas.td_facts h).1, (CapPropertiesLemmas.td_facts h).2.1⟩⟩

/-- Proves `TeardownClearsBatch`. Feature: `krepi.kernel.capabilities`. -/
public theorem teardownClearsBatch : TeardownClearsBatch := by
  exact fun _ _ _ _ _ hn h => (CapPropertiesLemmas.td_facts h).2.2 hn

/-- Proves `CountIsHolders`. Feature: `krepi.kernel.capabilities`. -/
public theorem countIsHolders : CountIsHolders := fun _ _ _ hr h =>
  CapPropertiesLemmas.countIsHolders_core (reachable_inv hr).2.1.1 h

end Krepi.Proofs.Capabilities.Properties
