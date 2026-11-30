module

public import Krepi.SpecProperties.Objects.Properties
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Objects.PropertiesLemmas
import Krepi.Proofs.Objects.TrackLemmas

/-!
# Objects: proofs of the properties

One theorem for each property of `Krepi.SpecProperties.Objects`, whose
type is exactly that property: the counts that add up, the generations that
grow, the total resolution, the choice of the lowest free slot, the exact
quota entries, the writes of the write-set table, the failures of the write
phase and the audit counters that count no failure.

Every theorem here is proved, as a restatement of a lemma of
`Krepi.Proofs.Objects.PropertiesLemmas` or `Krepi.Proofs.Objects.TrackLemmas`.
No proof module imports this one, so that a proved module never imports a
planned theorem; lemmas that several proof modules share go into modules of
their own that hold no registered theorem. Mathlib is imported so that the
gate counts the heartbeats of each theorem. No feature document covers the
component, so the theorems name no feature ID.
-/

namespace Krepi.Proofs.Objects.Properties

open Krepi.SpecProperties.Objects

/-- Proves `CountsAddUp`. -/
public theorem countsAddUp : CountsAddUp :=
  props_countsAddUp

/-- Proves `GenerationsGrow`. -/
public theorem generationsGrow : GenerationsGrow :=
  track_generationsGrow

/-- Proves `ResolveTotal`. -/
public theorem resolveTotal : ResolveTotal :=
  props_resolveTotal

/-- Proves `ChooseLowest`. -/
public theorem chooseLowest : ChooseLowest :=
  props_chooseLowest

/-- Proves `QuotaEntriesExact`. -/
public theorem quotaEntriesExact : QuotaEntriesExact :=
  props_quotaEntriesExact

/-- Proves `WritesAsListed`. -/
public theorem writesAsListed : WritesAsListed :=
  props_writesAsListed

/-- Proves `FaultInjection`. -/
public theorem faultInjection : FaultInjection :=
  props_faultInjection

/-- Proves `NoFailureCounted`. -/
public theorem noFailureCounted : NoFailureCounted :=
  track_noFailureCounted

end Krepi.Proofs.Objects.Properties
