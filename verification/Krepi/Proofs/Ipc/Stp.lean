module

public import Krepi.SpecTests.Ipc.Stp
import Mathlib.Util.CountHeartbeats

/-!
# IPC: proofs of the specification tests

One theorem for each specification test of `Krepi.SpecTests.Ipc.Stp`,
whose type is exactly that test, in the order of that module: for each
requirement, IPC-R01 to IPC-R11, the input that the specification accepts and
the input that it rejects.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. No proof module imports this one, so that a proved module never
imports a planned theorem; lemmas that several proof modules share go into
modules of their own that hold no registered theorem. Mathlib is imported so
that the gate counts the heartbeats of each theorem. No feature document
covers the component, so the theorems name no feature ID.
-/

namespace Krepi.Proofs.Ipc.Stp

open Krepi.Spec Krepi.Spec.Ipc Krepi.SpecTests.Ipc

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
  unfold EndpointsAccepted; decide +kernel

/-- Proves `EndpointsRejected`. -/
public theorem endpointsRejected : EndpointsRejected := by
  unfold EndpointsRejected; decide +kernel

private theorem callsAccepted0 : obs F ORDER (get (res A)) = .ok (some (.replied ⟨5, 6⟩)) := by
  decide +kernel

private theorem callsAccepted1 : obs F ORDER (fun s => (receiveBy s S (h 0 1) 0 1 2 6).map (·.2)) =
    .ok (.results (.received (h 1 2) 20 ⟨3, 4⟩ 0)) := by
  decide +kernel

private theorem callsAccepted2 : obs F (ORDER ++ [rs S (h 0 1) 0 6, ps S (h 1 2) 9 10 7])
    (fun s => (receiveBy s S (h 0 1) 0 1 2 8).map (·.2)) =
    .ok (.results (.received (h 1 3) 30 ⟨7, 8⟩ 0)) := by
  decide +kernel

private theorem callsAccepted3 : obs F [mn A 5 10, rs S (h 0 1) 0 1, cs A (h 5 1) 1 2 0 2]
    (get (res S)) = .ok (some (.received (h 1 1) 10 ⟨1, 2⟩ 0)) := by
  decide +kernel

private theorem callsAccepted4 : obs F [mn A 5 10, cs A (h 5 1) 1 2 0 1]
    (fun s => (receiveBy s S (h 0 1) 0 1 2 2).map (·.2)) =
    .ok (.results (.received (h 1 1) 10 ⟨1, 2⟩ 0)) := by
  decide +kernel

/-- Proves `CallsAccepted`. -/
public theorem callsAccepted : CallsAccepted := by
  unfold CallsAccepted
  exact ⟨callsAccepted0, callsAccepted1, callsAccepted2, callsAccepted3, callsAccepted4⟩

/-- Proves `CallsRejected`. -/
public theorem callsRejected : CallsRejected := by
  unfold CallsRejected; decide +kernel

/-- Proves `CyclesAccepted`. -/
public theorem cyclesAccepted : CyclesAccepted := by
  unfold CyclesAccepted; decide +kernel

/-- Proves `CyclesRejected`. -/
public theorem cyclesRejected : CyclesRejected := by
  sorry

/-- Proves `RepliesAccepted`. -/
public theorem repliesAccepted : RepliesAccepted := by
  unfold RepliesAccepted; decide +kernel

/-- Proves `RepliesRejected`. -/
public theorem repliesRejected : RepliesRejected := by
  unfold RepliesRejected; decide +kernel

/-- Proves `BadgesAccepted`. -/
public theorem badgesAccepted : BadgesAccepted := by
  unfold BadgesAccepted; decide +kernel

/-- Proves `BadgesRejected`. -/
public theorem badgesRejected : BadgesRejected := by
  unfold BadgesRejected; decide +kernel

/-- Proves `TransferAccepted`. -/
public theorem transferAccepted : TransferAccepted := by
  unfold TransferAccepted; decide +kernel

/-- Proves `TransferRejected`. -/
public theorem transferRejected : TransferRejected := by
  unfold TransferRejected; decide +kernel

/-- Proves `LendingAccepted`. -/
public theorem lendingAccepted : LendingAccepted := by
  sorry

/-- Proves `LendingRejected`. -/
public theorem lendingRejected : LendingRejected := by
  sorry

/-- Proves `DeadlinesAccepted`. -/
public theorem deadlinesAccepted : DeadlinesAccepted := by
  unfold DeadlinesAccepted; decide +kernel

/-- Proves `DeadlinesRejected`. -/
public theorem deadlinesRejected : DeadlinesRejected := by
  unfold DeadlinesRejected; decide +kernel

/-- Proves `ClosureAccepted`. -/
public theorem closureAccepted : ClosureAccepted := by
  unfold ClosureAccepted; decide +kernel

/-- Proves `ClosureRejected`. -/
public theorem closureRejected : ClosureRejected := by
  unfold ClosureRejected; decide +kernel

/-- Proves `RevocationAccepted`. -/
public theorem revocationAccepted : RevocationAccepted := by
  unfold RevocationAccepted; decide +kernel

/-- Proves `RevocationRejected`. -/
public theorem revocationRejected : RevocationRejected := by
  unfold RevocationRejected; decide +kernel

/-- Proves `NoChangeAccepted`. -/
public theorem noChangeAccepted : NoChangeAccepted := by
  unfold NoChangeAccepted; decide +kernel

/-- Proves `NoChangeRejected`. -/
public theorem noChangeRejected : NoChangeRejected := by
  unfold NoChangeRejected; decide +kernel

end Krepi.Proofs.Ipc.Stp
