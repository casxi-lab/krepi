module

public import Krepi.SpecTests.Waits.Stp
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Waits.WaitFixtureLemmas

/-!
# Waits: proofs of the specification tests

One theorem for each specification test of `Krepi.SpecTests.Waits.Stp`,
whose type is exactly that test, in the order of that module: for each
requirement, WAIT-R01 to WAIT-R13, the input that the specification accepts and
the input that it rejects.

Every theorem here is proved: each test is a closed proposition, which the
kernel decides by evaluation (`decide +kernel`); a local instance decides the
equality of two `Except` values, which the tests compare. Every test starts
from the literal states of `Krepi.Proofs.Waits.WaitFixtureLemmas`: the two
fixtures, and for `SignalsRejected`, `WinnersAccepted`, `WinnersRejected`,
`RevocationsAccepted`, `RevocationsRejected` and `ReleasesAccepted` the states
after the leading steps of their cases, each checked there by a decision of its
own; two conjuncts of `RevocationsAccepted` are theorems of that module. No
proof module imports this one; lemmas that several proof modules share go into
modules of their own that hold no registered theorem. Mathlib is imported so
that the gate counts the heartbeats of each theorem. The feature document of the
component covers the waits of calls and receives alone, so the theorems name no
feature ID.
-/

namespace Krepi.Proofs.Waits.Stp

open Krepi.SpecTests.Waits WaitFixtureLemmas

attribute [local instance] Krepi.Proofs.Ipc.StpFixtureLemmas.instDecidableEqExcept

/-- Proves `CompletionsAccepted`. -/
public theorem completionsAccepted : CompletionsAccepted := by
  unfold CompletionsAccepted; rw [F_eq, F4_eq]; decide +kernel

/-- Proves `CompletionsRejected`. -/
public theorem completionsRejected : CompletionsRejected := by
  unfold CompletionsRejected; rw [F_eq]; decide +kernel

/-- Proves `GenerationsAccepted`. -/
public theorem generationsAccepted : GenerationsAccepted := by
  unfold GenerationsAccepted; rw [F_eq]; decide +kernel

/-- Proves `GenerationsRejected`. -/
public theorem generationsRejected : GenerationsRejected := by
  unfold GenerationsRejected; rw [F_eq]; decide +kernel

/-- Proves `SignalsAccepted`. -/
public theorem signalsAccepted : SignalsAccepted := by
  unfold SignalsAccepted; rw [F_eq]; decide +kernel

/-- Proves `SignalsRejected`. -/
public theorem signalsRejected : SignalsRejected := by
  unfold SignalsRejected; rw [F_eq]; simp only [obs_signalled]; decide +kernel

/-- Proves `DeadlinesAccepted`. -/
public theorem deadlinesAccepted : DeadlinesAccepted := by
  unfold DeadlinesAccepted; rw [F_eq, F4_eq]; decide +kernel

/-- Proves `DeadlinesRejected`. -/
public theorem deadlinesRejected : DeadlinesRejected := by
  unfold DeadlinesRejected; rw [F_eq]; decide +kernel

/-- Proves `SleepsAccepted`. -/
public theorem sleepsAccepted : SleepsAccepted := by
  unfold SleepsAccepted; rw [F_eq]; decide +kernel

/-- Proves `SleepsRejected`. -/
public theorem sleepsRejected : SleepsRejected := by
  unfold SleepsRejected; rw [F_eq]; decide +kernel

/-- Proves `RegistrationsAccepted`. -/
public theorem registrationsAccepted : RegistrationsAccepted := by
  unfold RegistrationsAccepted; rw [F_eq]; decide +kernel

/-- Proves `RegistrationsRejected`. -/
public theorem registrationsRejected : RegistrationsRejected := by
  unfold RegistrationsRejected; rw [F_eq]; decide +kernel

/-- Proves `ReportsAccepted`. -/
public theorem reportsAccepted : ReportsAccepted := by
  unfold ReportsAccepted; rw [F4_eq]; decide +kernel

/-- Proves `ReportsRejected`. -/
public theorem reportsRejected : ReportsRejected := by
  unfold ReportsRejected; rw [F4_eq]; decide +kernel

/-- Proves `WinnersAccepted`. -/
public theorem winnersAccepted : WinnersAccepted := by
  unfold WinnersAccepted; rw [F4_eq]; simp only [obs_queue, obs_queue_append]; decide +kernel

/-- Proves `WinnersRejected`. -/
public theorem winnersRejected : WinnersRejected := by
  unfold WinnersRejected; rw [F4_eq]; simp only [obs_queue_append]; decide +kernel

/-- Proves `CancellationsAccepted`. -/
public theorem cancellationsAccepted : CancellationsAccepted := by
  unfold CancellationsAccepted; rw [F4_eq]; decide +kernel

/-- Proves `CancellationsRejected`. -/
public theorem cancellationsRejected : CancellationsRejected := by
  unfold CancellationsRejected; rw [F4_eq]; decide +kernel

/-- Proves `RevocationsAccepted`. -/
public theorem revocationsAccepted : RevocationsAccepted := by
  unfold RevocationsAccepted; rw [F4_eq]; simp only [obs_revoked, obs_revoked_append]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, revokedCall, revokedReceive⟩

/-- Proves `RevocationsRejected`. -/
public theorem revocationsRejected : RevocationsRejected := by
  unfold RevocationsRejected; rw [F4_eq]; simp only [obs_revoked]; decide +kernel

/-- Proves `ReleasesAccepted`. -/
public theorem releasesAccepted : ReleasesAccepted := by
  unfold ReleasesAccepted; rw [F4_eq]; simp only [obs_queue, obs_queue_append]; decide +kernel

/-- Proves `ReleasesRejected`. -/
public theorem releasesRejected : ReleasesRejected := by
  unfold ReleasesRejected; rw [F_eq]; decide +kernel

/-- Proves `TimesAccepted`. -/
public theorem timesAccepted : TimesAccepted := by
  unfold TimesAccepted; rw [F_eq]; decide +kernel

/-- Proves `TimesRejected`. -/
public theorem timesRejected : TimesRejected := by
  unfold TimesRejected; rw [F_eq]; decide +kernel

/-- Proves `NoChangeAccepted`. -/
public theorem noChangeAccepted : NoChangeAccepted := by
  unfold NoChangeAccepted; rw [F_eq]; decide +kernel

/-- Proves `NoChangeRejected`. -/
public theorem noChangeRejected : NoChangeRejected := by
  unfold NoChangeRejected; rw [F_eq, F4_eq]; decide +kernel

end Krepi.Proofs.Waits.Stp
