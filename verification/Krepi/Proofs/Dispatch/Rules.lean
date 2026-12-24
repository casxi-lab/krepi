module

public import Krepi.SpecProperties.Dispatch.Rules
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Dispatch.SyscallLemmas

/-!
# Dispatch: proofs of the rules

One theorem for each rule of `Krepi.SpecProperties.Dispatch.Rules`, whose type
is exactly that rule, in the order of that module: the rules 1 to 5 of the
contract for `syscall`, 1 to 3 over every table, 4 and 5 over well-formed ones.

Every theorem here is proved: the rules 1 and 2 by the definition of
`syscall`, the rules 3 to 5 from the lemmas of
`Krepi.Proofs.Dispatch.SyscallLemmas`. No proof module imports this one;
lemmas that several proof modules share go into modules of their own that hold
no registered theorem. Mathlib is imported so that the gate counts the
heartbeats of each theorem. No feature document covers the component, so the
theorems name no feature ID.
-/

namespace Krepi.Proofs.Dispatch.Rules

open Krepi.Spec.Dispatch Krepi.SpecProperties.Dispatch

/-- Proves `ImmediateRefused`. -/
public theorem immediateRefused : ImmediateRefused := by
  intro α t immediate r h
  rw [syscall, ite_eq_left h]

/-- Proves `VersionRefused`. -/
public theorem versionRefused : VersionRefused := by
  intro α t r h
  rw [syscall, VERSION, ite_eq_right (not_not_intro rfl), ite_eq_left h]

/-- Proves `NumberRefused`. -/
public theorem numberRefused : NumberRefused := fun _ _ _ => syscall_noRow

/-- Proves `UnusedRefused`. -/
public theorem unusedRefused : UnusedRefused := by
  intro α t r hw h7 row hm hv hn h
  rw [syscall_row hw h7 hm hv hn, ite_eq_right]
  rintro ⟨h6, hu⟩
  exact h.elim (absurd h6) fun ⟨i, hi, h⟩ => h (hu i hi)

/-- Proves `CallAccepted`. -/
public theorem callAccepted : CallAccepted := by
  intro α t r hw h7 h6 row hm hv hn hu
  rw [syscall_row hw h7 hm hv hn, ite_eq_left (And.intro h6 hu)]

end Krepi.Proofs.Dispatch.Rules
