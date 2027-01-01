module

public import Krepi.SpecProperties.Lifecycle.AlignParts
import Krepi.Proofs.Lifecycle.OrderLemmas
import Krepi.Proofs.Lifecycle.PartLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Lifecycle: proofs of the alignment with the parts

One theorem for each statement of
`Krepi.SpecProperties.Lifecycle.AlignParts`, whose type is exactly that
statement, in the order of that module: the processes of the threads match
the thread pools of both layers; and the functions of the IPC, waits and VM
components that the entries call leave the capabilities.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. No proof module imports this one, so that a proved module never
imports a planned theorem; lemmas that several proof modules share go into
modules of their own that hold no registered theorem. Mathlib is imported so
that the gate counts the heartbeats of each theorem. No feature document
covers the component, so the theorems name no feature ID.
-/

namespace Krepi.Proofs.Lifecycle.AlignParts

open Krepi.SpecProperties.Lifecycle

/-- Proves `HomesMatchPools`. -/
public theorem homesMatchPools : HomesMatchPools :=
  OrderLemmas.homes_match

/-- Proves `PartsKeepCaps`. -/
public theorem partsKeepCaps : PartsKeepCaps :=
  PartLemmas.parts_keep

end Krepi.Proofs.Lifecycle.AlignParts
