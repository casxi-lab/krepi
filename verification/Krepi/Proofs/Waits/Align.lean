module

public import Krepi.SpecProperties.Waits.Align
import Mathlib.Util.CountHeartbeats

/-!
# Waits: proofs of the alignment with the IPC specification

One theorem for each statement of `Krepi.SpecProperties.Waits.Align`, whose
type is exactly that statement, in the order of that module: what `begin`,
`deliver`, `complete` and `source_ready` do to the projection of the wait
records is what the IPC specification writes for them, both decide alike
whether a deadline has passed, and the other entries keep the waits of the IPC
component.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. No proof module imports this one, so that a proved module never
imports a planned theorem; lemmas that several proof modules share go into
modules of their own that hold no registered theorem. Mathlib is imported so
that the gate counts the heartbeats of each theorem. No feature document
covers the component, so the theorems name no feature ID.
-/

namespace Krepi.Proofs.Waits.Align

open Krepi.SpecProperties.Waits

/-- Proves `BeginAligned`. -/
public theorem beginAligned : BeginAligned := by
  sorry

/-- Proves `DeliverAligned`. -/
public theorem deliverAligned : DeliverAligned := by
  sorry

/-- Proves `CompleteAligned`. -/
public theorem completeAligned : CompleteAligned := by
  sorry

/-- Proves `SourceReadyAligned`. -/
public theorem sourceReadyAligned : SourceReadyAligned := by
  sorry

/-- Proves `DeadlinesAligned`. -/
public theorem deadlinesAligned : DeadlinesAligned := by
  sorry

/-- Proves `OwnEntriesAligned`. -/
public theorem ownEntriesAligned : OwnEntriesAligned := by
  sorry

end Krepi.Proofs.Waits.Align
