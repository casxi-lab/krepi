module

public import Krepi.SpecProperties.Waits.Properties
import Mathlib.Util.CountHeartbeats

/-!
# Waits: proofs of the properties

One theorem for each property of `Krepi.SpecProperties.Waits.Properties`,
whose type is exactly that property, in the order of that module.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. No proof module imports this one, so that a proved module never
imports a planned theorem; lemmas that several proof modules share go into
modules of their own that hold no registered theorem. Mathlib is imported so
that the gate counts the heartbeats of each theorem. No feature document
covers the component, so the theorems name no feature ID.
-/

namespace Krepi.Proofs.Waits.Properties

open Krepi.SpecProperties.Waits

/-- Proves `OneResult`. -/
public theorem oneResult : OneResult := by
  sorry

/-- Proves `SingleWinner`. -/
public theorem singleWinner : SingleWinner := by
  sorry

/-- Proves `ExpiryFirst`. -/
public theorem expiryFirst : ExpiryFirst := by
  sorry

/-- Proves `ExpiryOrdered`. -/
public theorem expiryOrdered : ExpiryOrdered := by
  sorry

/-- Proves `BitsDeliveredOnce`. -/
public theorem bitsDeliveredOnce : BitsDeliveredOnce := by
  sorry

/-- Proves `DrainInOrder`. -/
public theorem drainInOrder : DrainInOrder := by
  sorry

/-- Proves `PausesNamed`. -/
public theorem pausesNamed : PausesNamed := by
  sorry

/-- Proves `WritesWithinKeys`. -/
public theorem writesWithinKeys : WritesWithinKeys := by
  sorry

end Krepi.Proofs.Waits.Properties
