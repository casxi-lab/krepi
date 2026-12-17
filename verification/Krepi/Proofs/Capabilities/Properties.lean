module

public import Krepi.SpecProperties.Capabilities.Properties
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Capabilities.PropertiesLemmas
import Krepi.Proofs.Capabilities.ComposedReachableLemmas
import Krepi.Proofs.Capabilities.WritesLemmas

/-!
# Capabilities: proofs of the properties

One theorem for each property of
`Krepi.SpecProperties.Capabilities.Properties`, whose type is exactly that
property, in the order of that module.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. No proof module imports this one, so that a proved module never
imports a planned theorem; lemmas that several proof modules share go into
modules of their own that hold no registered theorem. Mathlib is imported so
that the gate counts the heartbeats of each theorem. No feature document
covers the component, so the theorems name no feature ID.
-/

namespace Krepi.Proofs.Capabilities.Properties

open Krepi.SpecProperties.Capabilities
open ComposedReachableLemmas (reachable_inv)

/-- Proves `RightsNeverGrow`. -/
public theorem rightsNeverGrow : RightsNeverGrow := by
  exact ⟨fun _ _ _ _ _ _ _ _ h => PropertiesLemmas.derive_rights h,
    fun _ _ _ _ _ _ h => PropertiesLemmas.copy_rights h,
    fun _ _ _ _ _ _ _ _ _ h => PropertiesLemmas.reserve_rights h⟩

/-- Proves `RevokeEmptiesSubtree`. -/
public theorem revokeEmptiesSubtree : RevokeEmptiesSubtree := fun _ _ _ _ hr h =>
  PropertiesLemmas.revokeEmpties_core (reachable_inv hr).1 (reachable_inv hr).2.1 h

/-- Proves `WritesWithinKeys`. -/
public theorem writesWithinKeys : WritesWithinKeys := fun _ hr =>
  WritesLemmas.writes_core (reachable_inv hr).1.1 (reachable_inv hr).2.2.1.1

/-- Proves `ClosedHandleRefused`. -/
public theorem closedHandleRefused : ClosedHandleRefused := by
  exact fun _ _ _ _ h => PropertiesLemmas.close_refused h

/-- Proves `GenerationsGrow`. -/
public theorem generationsGrow : GenerationsGrow := fun _ _ _ _ hr hs hx =>
  PropertiesLemmas.generationsGrow_core (reachable_inv (.step hr hs)).2.1.1.1 hs hx

/-- Proves `DeletionsBounded`. -/
public theorem deletionsBounded : DeletionsBounded := by
  exact ⟨fun _ _ _ _ _ h => PropertiesLemmas.revoke_fc h,
    fun _ _ _ _ _ h => ⟨(PropertiesLemmas.td_facts h).1, (PropertiesLemmas.td_facts h).2.1⟩⟩

/-- Proves `TeardownClearsBatch`. -/
public theorem teardownClearsBatch : TeardownClearsBatch := by
  exact fun _ _ _ _ _ hn h => (PropertiesLemmas.td_facts h).2.2 hn

/-- Proves `CountIsHolders`. -/
public theorem countIsHolders : CountIsHolders := fun _ _ _ hr h =>
  PropertiesLemmas.countIsHolders_core (reachable_inv hr).2.1.1 h

end Krepi.Proofs.Capabilities.Properties
