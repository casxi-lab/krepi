module

public import Krepi.SpecTests.Ipc.Stp
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Ipc.StpFixtureLemmas

/-!
# IPC: proofs of the specification tests

One theorem for each specification test of `Krepi.SpecTests.Ipc.Stp`,
whose type is exactly that test, in the order of that module: for each
requirement, IPC-R01 to IPC-R11, the input that the specification accepts and
the input that it rejects.

Every theorem here is proved: each test is a closed proposition, which the
kernel decides by evaluation (`decide +kernel`); a local instance decides the
equality of two `Except` values, which the tests compare. Every test starts
from the literal states of `Krepi.Proofs.Ipc.StpFixtureLemmas`: the two
fixtures, and for `CyclesAccepted`, `CyclesRejected`, `LendingAccepted` and
`LendingRejected` the states after the endpoints that their cases create and
after each link of the chain of nested calls, each checked there by a
decision of its own. No proof module imports this one; lemmas that several
proof modules share go into modules of their own that hold no registered
theorem. Mathlib is imported so that the gate counts the heartbeats of each
theorem. No feature document covers the component, so the theorems name no
feature ID.
-/

namespace Krepi.Proofs.Ipc.Stp

open Krepi.Spec Krepi.Spec.Ipc Krepi.SpecTests.Ipc StpFixtureLemmas

/-- Equality of two `Except` values, decided by their constructors and
payloads, so that the kernel decides the tests that compare results; Lean
core has no such instance. -/
local instance instDecidableEqExcept {ε α : Type} [DecidableEq ε] [DecidableEq α] :
    DecidableEq (Except ε α)
  | .ok a, .ok b => if h : a = b then isTrue (h ▸ rfl) else isFalse fun e => h (Except.ok.inj e)
  | .error a, .error b =>
    if h : a = b then isTrue (h ▸ rfl) else isFalse fun e => h (Except.error.inj e)
  | .ok _, .error _ => isFalse nofun
  | .error _, .ok _ => isFalse nofun

/-- Proves `EndpointsAccepted`. -/
public theorem endpointsAccepted : EndpointsAccepted := by
  unfold EndpointsAccepted; rw [F_eq]; decide +kernel

/-- Proves `EndpointsRejected`. -/
public theorem endpointsRejected : EndpointsRejected := by
  unfold EndpointsRejected; rw [F_eq]; decide +kernel

/-- Proves `CallsAccepted`. -/
public theorem callsAccepted : CallsAccepted := by
  unfold CallsAccepted; rw [F_eq]; decide +kernel

/-- Proves `CallsRejected`. -/
public theorem callsRejected : CallsRejected := by
  unfold CallsRejected; rw [F_eq]; decide +kernel

/-- Proves `CyclesAccepted`. -/
public theorem cyclesAccepted : CyclesAccepted := by
  unfold CyclesAccepted CYCLE; rw [F_eq]
  simp only [List.cons_append, List.nil_append, obs_run2 cycle_ok]; decide +kernel

/-- Proves `CyclesRejected`. -/
public theorem cyclesRejected : CyclesRejected := by
  unfold CyclesRejected CYCLE; rw [F_eq, obs_run2 cycle_ok]; decide +kernel

/-- Proves `RepliesAccepted`. -/
public theorem repliesAccepted : RepliesAccepted := by
  unfold RepliesAccepted; rw [F_eq]; decide +kernel

/-- Proves `RepliesRejected`. -/
public theorem repliesRejected : RepliesRejected := by
  unfold RepliesRejected; rw [F_eq]; decide +kernel

/-- Proves `BadgesAccepted`. -/
public theorem badgesAccepted : BadgesAccepted := by
  unfold BadgesAccepted; rw [F_eq]; decide +kernel

/-- Proves `BadgesRejected`. -/
public theorem badgesRejected : BadgesRejected := by
  unfold BadgesRejected; rw [F_eq]; decide +kernel

/-- Proves `TransferAccepted`. -/
public theorem transferAccepted : TransferAccepted := by
  unfold TransferAccepted; rw [F_eq]; decide +kernel

/-- Proves `TransferRejected`. -/
public theorem transferRejected : TransferRejected := by
  unfold TransferRejected; rw [F_eq]; decide +kernel

/-- Proves `LendingAccepted`. -/
public theorem lendingAccepted : LendingAccepted := by
  unfold LendingAccepted NESTED; rw [F_eq]
  simp only [List.cons_append, List.nil_append, obs_run2 nested_ok]; decide +kernel

/-- Proves `LendingRejected`. -/
public theorem lendingRejected : LendingRejected := by
  unfold LendingRejected; rw [F_eq]; exact ⟨lendingChain, by decide +kernel⟩

/-- Proves `DeadlinesAccepted`. -/
public theorem deadlinesAccepted : DeadlinesAccepted := by
  unfold DeadlinesAccepted; rw [F_eq]; decide +kernel

/-- Proves `DeadlinesRejected`. -/
public theorem deadlinesRejected : DeadlinesRejected := by
  unfold DeadlinesRejected; rw [F_eq]; decide +kernel

/-- Proves `ClosureAccepted`. -/
public theorem closureAccepted : ClosureAccepted := by
  unfold ClosureAccepted; rw [F_eq]; decide +kernel

/-- Proves `ClosureRejected`. -/
public theorem closureRejected : ClosureRejected := by
  unfold ClosureRejected; rw [F_eq]; decide +kernel

/-- Proves `RevocationAccepted`. -/
public theorem revocationAccepted : RevocationAccepted := by
  unfold RevocationAccepted; rw [F_eq]; decide +kernel

/-- Proves `RevocationRejected`. -/
public theorem revocationRejected : RevocationRejected := by
  unfold RevocationRejected; rw [F_eq]; decide +kernel

/-- Proves `NoChangeAccepted`. -/
public theorem noChangeAccepted : NoChangeAccepted := by
  unfold NoChangeAccepted; rw [F_eq]; decide +kernel

/-- Proves `NoChangeRejected`. -/
public theorem noChangeRejected : NoChangeRejected := by
  unfold NoChangeRejected; rw [F_eq]; decide +kernel

end Krepi.Proofs.Ipc.Stp
