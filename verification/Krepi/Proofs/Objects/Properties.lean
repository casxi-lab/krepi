module

public import Krepi.SpecProperties.Objects.Properties
import Mathlib.Util.CountHeartbeats

/-!
# Objects: proofs of the properties

One theorem for each property of `Krepi.SpecProperties.Objects`, whose
type is exactly that property: the counts that add up, the generations that
grow, the total resolution, the choice of the lowest free slot, the exact
quota entries, the writes of the write-set table, the failures of the write
phase and the audit counters that count no failure.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. No proof module imports this one, so that a proved module never
imports a planned theorem; lemmas that several proof modules share go into
modules of their own that hold no registered theorem. Mathlib is imported so
that the gate counts the heartbeats of each theorem. No feature document
covers the component, so the theorems name no feature ID.
-/

namespace Krepi.Proofs.Objects.Properties

open Krepi.SpecProperties.Objects

/-- Proves `CountsAddUp`. -/
public theorem countsAddUp : CountsAddUp := by
  sorry

/-- Proves `GenerationsGrow`. -/
public theorem generationsGrow : GenerationsGrow := by
  sorry

/-- Proves `ResolveTotal`. -/
public theorem resolveTotal : ResolveTotal := by
  sorry

/-- Proves `ChooseLowest`. -/
public theorem chooseLowest : ChooseLowest := by
  sorry

/-- Proves `QuotaEntriesExact`. -/
public theorem quotaEntriesExact : QuotaEntriesExact := by
  sorry

/-- Proves `WritesAsListed`. -/
public theorem writesAsListed : WritesAsListed := by
  sorry

/-- Proves `FaultInjection`. -/
public theorem faultInjection : FaultInjection := by
  sorry

/-- Proves `NoFailureCounted`. -/
public theorem noFailureCounted : NoFailureCounted := by
  sorry

end Krepi.Proofs.Objects.Properties
