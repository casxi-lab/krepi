module

public import Krepi.SpecProperties.Loader.Properties
import Mathlib.Util.CountHeartbeats

/-!
# Loader: proofs of the properties

One theorem for each property of `Krepi.SpecProperties.Loader.Properties`,
whose type is exactly that property, in the order of that module.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. No proof module imports this one, so that a proved module never
imports a planned theorem; lemmas that several proof modules share go into
modules of their own that hold no registered theorem. Mathlib is imported so
that the gate counts the heartbeats of each theorem. No feature document
covers the component, so the theorems name no feature ID.
-/

namespace Krepi.Proofs.Loader.Properties

open Krepi.SpecProperties.Loader

/-- Proves `NoWritableExecutablePage`. -/
public theorem noWritableExecutablePage : NoWritableExecutablePage := by
  sorry

/-- Proves `SegmentsBelowGuard`. -/
public theorem segmentsBelowGuard : SegmentsBelowGuard := by
  sorry

/-- Proves `CommitWithinPrivatePages`. -/
public theorem commitWithinPrivatePages : CommitWithinPrivatePages := by
  sorry

/-- Proves `LimitsKeepWindow`. -/
public theorem limitsKeepWindow : LimitsKeepWindow := by
  sorry

end Krepi.Proofs.Loader.Properties
