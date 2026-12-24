module

public import Krepi.SpecProperties.Loader.Rules
import Mathlib.Util.CountHeartbeats

/-!
# Loader: proofs of the rules of `validate`

One theorem for each rule of `Krepi.SpecProperties.Loader.Rules`, whose type
is exactly that rule, in the order of that module: the checks of a segment
step, of a commit step and of the step `Limits`, with what each accepts.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. No proof module imports this one, so that a proved module never
imports a planned theorem; lemmas that several proof modules share go into
modules of their own that hold no registered theorem. Mathlib is imported so
that the gate counts the heartbeats of each theorem. No feature document
covers the component, so the theorems name no feature ID.
-/

namespace Krepi.Proofs.Loader.Rules

open Krepi.SpecProperties.Loader

/-- Proves `SegmentRules`. -/
public theorem segmentRules : SegmentRules := by
  sorry

/-- Proves `CommitRules`. -/
public theorem commitRules : CommitRules := by
  sorry

/-- Proves `LimitsRules`. -/
public theorem limitsRules : LimitsRules := by
  sorry

end Krepi.Proofs.Loader.Rules
