module

public import Krepi.SpecTests.Waits.Stp
import Mathlib.Util.CountHeartbeats

/-!
# Waits: proofs of the specification tests

One theorem for each specification test of `Krepi.SpecTests.Waits.Stp`,
whose type is exactly that test, in the order of that module: for each
requirement, WAIT-R01 to WAIT-R13, the input that the specification accepts and
the input that it rejects.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. No proof module imports this one, so that a proved module never
imports a planned theorem; lemmas that several proof modules share go into
modules of their own that hold no registered theorem. Mathlib is imported so
that the gate counts the heartbeats of each theorem. No feature document
covers the component, so the theorems name no feature ID.
-/

namespace Krepi.Proofs.Waits.Stp

open Krepi.SpecTests.Waits

/-- Proves `CompletionsAccepted`. -/
public theorem completionsAccepted : CompletionsAccepted := by
  sorry

/-- Proves `CompletionsRejected`. -/
public theorem completionsRejected : CompletionsRejected := by
  sorry

/-- Proves `GenerationsAccepted`. -/
public theorem generationsAccepted : GenerationsAccepted := by
  sorry

/-- Proves `GenerationsRejected`. -/
public theorem generationsRejected : GenerationsRejected := by
  sorry

/-- Proves `SignalsAccepted`. -/
public theorem signalsAccepted : SignalsAccepted := by
  sorry

/-- Proves `SignalsRejected`. -/
public theorem signalsRejected : SignalsRejected := by
  sorry

/-- Proves `DeadlinesAccepted`. -/
public theorem deadlinesAccepted : DeadlinesAccepted := by
  sorry

/-- Proves `DeadlinesRejected`. -/
public theorem deadlinesRejected : DeadlinesRejected := by
  sorry

/-- Proves `SleepsAccepted`. -/
public theorem sleepsAccepted : SleepsAccepted := by
  sorry

/-- Proves `SleepsRejected`. -/
public theorem sleepsRejected : SleepsRejected := by
  sorry

/-- Proves `RegistrationsAccepted`. -/
public theorem registrationsAccepted : RegistrationsAccepted := by
  sorry

/-- Proves `RegistrationsRejected`. -/
public theorem registrationsRejected : RegistrationsRejected := by
  sorry

/-- Proves `ReportsAccepted`. -/
public theorem reportsAccepted : ReportsAccepted := by
  sorry

/-- Proves `ReportsRejected`. -/
public theorem reportsRejected : ReportsRejected := by
  sorry

/-- Proves `WinnersAccepted`. -/
public theorem winnersAccepted : WinnersAccepted := by
  sorry

/-- Proves `WinnersRejected`. -/
public theorem winnersRejected : WinnersRejected := by
  sorry

/-- Proves `CancellationsAccepted`. -/
public theorem cancellationsAccepted : CancellationsAccepted := by
  sorry

/-- Proves `CancellationsRejected`. -/
public theorem cancellationsRejected : CancellationsRejected := by
  sorry

/-- Proves `RevocationsAccepted`. -/
public theorem revocationsAccepted : RevocationsAccepted := by
  sorry

/-- Proves `RevocationsRejected`. -/
public theorem revocationsRejected : RevocationsRejected := by
  sorry

/-- Proves `ReleasesAccepted`. -/
public theorem releasesAccepted : ReleasesAccepted := by
  sorry

/-- Proves `ReleasesRejected`. -/
public theorem releasesRejected : ReleasesRejected := by
  sorry

/-- Proves `TimesAccepted`. -/
public theorem timesAccepted : TimesAccepted := by
  sorry

/-- Proves `TimesRejected`. -/
public theorem timesRejected : TimesRejected := by
  sorry

/-- Proves `NoChangeAccepted`. -/
public theorem noChangeAccepted : NoChangeAccepted := by
  sorry

/-- Proves `NoChangeRejected`. -/
public theorem noChangeRejected : NoChangeRejected := by
  sorry

end Krepi.Proofs.Waits.Stp
