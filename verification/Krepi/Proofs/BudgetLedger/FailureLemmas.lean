module

public import Krepi.SpecProperties.BudgetLedger.Invariants
import Mathlib.Util.CountHeartbeats

/-!
# Budget ledger: the errors of each entry

Lemmas about the failures of the entries of the specification of the
`budget-ledger` component, for general states and inputs:

- results: `failures_bind_error` takes apart a `do` block of `Except` that fails,
  into a first step that fails or a continuation that fails;
  `failures_throw_bind_error` gives the error of a `throw`, and
  `failures_pure_ne_error` closes the branch of a `pure`;
- the resolution of a thread reference fails only with `WrongPool` or
  `StaleReference` (`failures_resolve_error`);
- each entry fails only with the errors of its row of the error table
  (`failures_new`, `failures_admitRoot`, `failures_admit`,
  `failures_release`, `failures_charge`, `failures_replenish`,
  `failures_replenishClass`, `failures_lend`, `failures_withdraw`,
  `failures_available`, `failures_cpuTime`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.BudgetLedger

open Krepi.Spec.BudgetLedger
open Krepi.Spec.Objects (ObjectRef)

/-! ## Results -/

/-- A bind fails exactly when its first step fails with that error, or the
first step succeeds and the continuation fails on its value. -/
theorem failures_bind_error {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {e : ε} :
    x >>= f = .error e ↔ x = .error e ∨ ∃ a, x = .ok a ∧ f a = .error e := by
  cases x <;> simp [bind, Except.bind]

/-- `pure a` does not fail. -/
theorem failures_pure_ne_error {ε α : Type} (a : α) (e : ε) : (pure a : Except ε α) ≠ .error e := by
  simp [pure, Except.pure]

/-- A `throw` followed by anything fails with the error thrown. -/
theorem failures_throw_bind_error {ε α β : Type} {e e' : ε} {f : α → Except ε β} :
    ((throw e' : Except ε α) >>= f) = .error e ↔ e' = e := by
  simp [throw, throwThe, MonadExceptOf.throw, Except.bind, bind]

/-- The resolution of a thread reference fails with `WrongPool` or
`StaleReference` alone. -/
theorem failures_resolve_error {s : State} {r : ObjectRef} {e : Error}
    (h : s.resolve r = .error e) : e = .wrongPool ∨ e = .staleReference := by
  unfold State.resolve at h
  split at h
  · cases h
  · cases h
    rename_i x _
    cases x <;> simp [Error.ofResolve]

/-! ## The errors of each entry -/

theorem failures_new {p : Parameters} {f n : UInt64} {e : Error} (h : Ledger.new p f n = .error e) :
    e ∈ [.invalidConfiguration, .overflow] := by
  unfold Ledger.new at h
  simp only at h
  repeat' split at h
  all_goals first | (cases h; simp) | cases h

theorem failures_admitRoot {s : State} {r : ObjectRef} {n : UInt64} {e : Error}
    (h : s.admitRoot r n = .error e) : e ∈ [.wrongPool, .staleReference, .admissionRejected] := by
  unfold State.admitRoot at h
  rcases failures_bind_error.1 h with h | ⟨i, -, h⟩
  · rcases failures_resolve_error h with rfl | rfl <;> simp
  simp only at h
  split at h
  · rw [failures_throw_bind_error] at h; subst h; simp
  · exact absurd h (failures_pure_ne_error _ _)

theorem failures_admit {s : State} {c d : ObjectRef} {k : Class} {a : PerClass UInt64} {x : Class}
    {n : UInt64} {e : Error} (h : s.admit c d k a x n = .error e) :
    e ∈ [.invalidConfiguration, .wrongPool, .staleReference, .admissionRejected] := by
  unfold State.admit at h
  split at h
  · rw [failures_throw_bind_error] at h; subst h; simp
  rcases failures_bind_error.1 h with h | ⟨ci, -, h⟩
  · rcases failures_resolve_error h with rfl | rfl <;> simp
  rcases failures_bind_error.1 h with h | ⟨di, -, h⟩
  · rcases failures_resolve_error h with rfl | rfl <;> simp
  simp only at h
  split at h
  · rw [failures_throw_bind_error] at h; subst h; simp
  · exact absurd h (failures_pure_ne_error _ _)

theorem failures_release {s : State} {o d : ObjectRef} {n : UInt64} {e : Error}
    (h : s.release o d n = .error e) : e ∈ [.wrongPool, .staleReference, .outstandingLoan] := by
  unfold State.release at h
  rcases failures_bind_error.1 h with h | ⟨oi, -, h⟩
  · rcases failures_resolve_error h with rfl | rfl <;> simp
  rcases failures_bind_error.1 h with h | ⟨di, -, h⟩
  · rcases failures_resolve_error h with rfl | rfl <;> simp
  simp only at h
  split at h
  · rw [failures_throw_bind_error] at h; subst h; simp
  · exact absurd h (failures_pure_ne_error _ _)

theorem failures_charge {s : State} {t o : ObjectRef} {a b : UInt64} {e : Error}
    (h : s.charge t o a b = .error e) : e ∈ [.wrongPool, .staleReference] := by
  unfold State.charge at h
  rcases failures_bind_error.1 h with h | ⟨ti, -, h⟩
  · rcases failures_resolve_error h with rfl | rfl <;> simp
  rcases failures_bind_error.1 h with h | ⟨oi, -, h⟩
  · rcases failures_resolve_error h with rfl | rfl <;> simp
  exact absurd h (failures_pure_ne_error _ _)

theorem failures_replenish {s : State} {t : Target} {n : UInt64} {e : Error}
    (h : s.replenish t n = .error e) : e ∈ [.wrongPool, .staleReference] := by
  unfold State.replenish at h
  cases t with
  | thread r =>
    simp only at h
    rcases failures_bind_error.1 h with h | ⟨i, -, h⟩
    · rcases failures_resolve_error h with rfl | rfl <;> simp
    exact absurd h (failures_pure_ne_error _ _)
  | cls k => exact absurd h (failures_pure_ne_error _ _)

theorem failures_replenishClass (s : State) (k : Class) (n : UInt64) (e : Error) :
    s.replenish (.cls k) n ≠ .error e :=
  failures_pure_ne_error _ _

theorem failures_lend {s : State} {a b : ObjectRef} {e : Error} (h : s.lend a b = .error e) :
    e ∈ [.wrongPool, .staleReference, .outstandingLoan, .loanDepth] := by
  unfold State.lend at h
  rcases failures_bind_error.1 h with h | ⟨li, -, h⟩
  · rcases failures_resolve_error h with rfl | rfl <;> simp
  rcases failures_bind_error.1 h with h | ⟨bi, -, h⟩
  · rcases failures_resolve_error h with rfl | rfl <;> simp
  simp only at h
  generalize lentContext a (s.recordAt li) = p at h
  obtain ⟨o, d⟩ := p
  simp only at h
  split at h <;>
  · rcases failures_bind_error.1 h with h | ⟨oi, -, h⟩
    · first
        | (rcases failures_resolve_error h with rfl | rfl <;> simp)
        | exact absurd h (failures_pure_ne_error _ _)
    split at h
    · rw [failures_throw_bind_error] at h; subst h; simp
    split at h
    · rw [failures_throw_bind_error] at h; subst h; simp
    · exact absurd h (failures_pure_ne_error _ _)

theorem failures_withdraw {s : State} {b : ObjectRef} {e : Error} (h : s.withdraw b = .error e) :
    e ∈ [.wrongPool, .staleReference] := by
  unfold State.withdraw at h
  rcases failures_bind_error.1 h with h | ⟨bi, -, h⟩
  · rcases failures_resolve_error h with rfl | rfl <;> simp
  simp only at h
  split at h <;> exact absurd h (failures_pure_ne_error _ _)

theorem failures_available {s : State} {t : ObjectRef} {n : UInt64} {e : Error}
    (h : s.available t n = .error e) : e ∈ [.wrongPool, .staleReference] := by
  unfold State.available at h
  rcases failures_bind_error.1 h with h | ⟨i, -, h⟩
  · rcases failures_resolve_error h with rfl | rfl <;> simp
  exact absurd h (failures_pure_ne_error _ _)

theorem failures_cpuTime {s : State} {t : ObjectRef} {e : Error} (h : s.cpuTime t = .error e) :
    e ∈ [.wrongPool, .staleReference] := by
  unfold State.cpuTime at h
  rcases failures_bind_error.1 h with h | ⟨i, -, h⟩
  · rcases failures_resolve_error h with rfl | rfl <;> simp
  exact absurd h (failures_pure_ne_error _ _)

end Krepi.Proofs.BudgetLedger
