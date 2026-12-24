module

public import Krepi.SpecProperties.Loader.Rules
import Krepi.Proofs.Loader.ChecksLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Loader: proofs of the rules of `validate`

One theorem for each rule of `Krepi.SpecProperties.Loader.Rules`, whose type
is exactly that rule, in the order of that module: the checks of a segment
step, of a commit step and of the step `Limits`, with what each accepts.

Every theorem here is proved: `Krepi.Proofs.Loader.ChecksLemmas` shows that
each step gives the result of its table of checks, and a rule is the two parts
of that result, the error of the first broken row and the value of a table
without one. No proof module imports this one; lemmas that several proof
modules share are in modules of their own that hold no registered theorem.
Mathlib is imported so that the gate counts the heartbeats of each theorem. No
feature document covers the component, so the theorems name no feature ID.
-/

namespace Krepi.Proofs.Loader.Rules

open Krepi.SpecProperties.Loader

/-- Proves `SegmentRules`. -/
public theorem segmentRules : SegmentRules := by
  intro plan s l
  have h := rules_of_result .segment (segmentStep_eq plan s l)
  refine ⟨h.1, ?_⟩
  rintro p rfl
  exact h.2

/-- Proves `CommitRules`. -/
public theorem commitRules : CommitRules :=
  fun plan entry l => rules_of_result .commit (commitStep_eq plan entry l)

/-- Proves `LimitsRules`. -/
public theorem limitsRules : LimitsRules :=
  fun _ b l => rules_of_result .limits (limitsStep_eq b l)

end Krepi.Proofs.Loader.Rules
