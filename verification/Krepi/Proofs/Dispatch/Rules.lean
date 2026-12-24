module

public import Krepi.SpecProperties.Dispatch.Rules
import Mathlib.Util.CountHeartbeats

/-!
# Dispatch: proofs of the rules

One theorem for each rule of `Krepi.SpecProperties.Dispatch.Rules`, whose type
is exactly that rule, in the order of that module: the rules 1 to 5 of the
contract for `syscall`, 1 to 3 over every table, 4 and 5 over well-formed ones.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. No proof module imports this one, so that a proved module never
imports a planned theorem; lemmas that several proof modules share go into
modules of their own that hold no registered theorem. Mathlib is imported so
that the gate counts the heartbeats of each theorem. No feature document
covers the component, so the theorems name no feature ID.
-/

namespace Krepi.Proofs.Dispatch.Rules

open Krepi.SpecProperties.Dispatch

/-- Proves `ImmediateRefused`. -/
public theorem immediateRefused : ImmediateRefused := by
  sorry

/-- Proves `VersionRefused`. -/
public theorem versionRefused : VersionRefused := by
  sorry

/-- Proves `NumberRefused`. -/
public theorem numberRefused : NumberRefused := by
  sorry

/-- Proves `UnusedRefused`. -/
public theorem unusedRefused : UnusedRefused := by
  sorry

/-- Proves `CallAccepted`. -/
public theorem callAccepted : CallAccepted := by
  sorry

end Krepi.Proofs.Dispatch.Rules
