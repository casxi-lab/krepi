module

public import Krepi.SpecProperties.BudgetLedger.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.BudgetLedger.StateLemmas
import Krepi.Proofs.BudgetLedger.ArithLemmas
import Krepi.Proofs.BudgetLedger.FrameLemmas

/-!
# Budget ledger: `Ledger::new` and the state after it

The ledger that `Ledger::new` returns and the state after it, with the
cleared record in every slot of the thread pool, establish the invariants of
the state of the `budget-ledger` component:

- `new_ok` takes `Ledger::new` apart: the checks that passed and the ledger;
- `new_wellFormed`, `new_unallocated`, `new_rootAdmitted`, `new_classes` and
  `new_epoch` are the facts of that ledger that the invariants read;
- `init_wellFormed`, `init_holds` and `init_bounded` establish the invariants
  of `State.init` from those facts, for every table;
- `new_init` exports them together, for the establishment of the composed
  layer, whose initial state has `State.init` as its state.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.BudgetLedger

open Krepi.Spec.BudgetLedger
open Krepi.Spec.Objects (ObjectTable)

/-! ## `Ledger::new` -/

/-- `Ledger::new` that succeeds: the converted period is from 1 tick to below
$2^{62}$, the converted caps and margin fit 64 bits and add up to at most the
period, and the ledger is that of the starting state. -/
theorem new_ok {p : Parameters} {f now : UInt64} {l : Ledger} (h : Ledger.new p f now = .ok l) :
    1 ≤ p.periodTicks f.toNat ∧ p.periodTicks f.toNat < 2 ^ 62 ∧
      (∀ k, (p.capTicks f.toNat).get k < 2 ^ 64) ∧ p.marginTicks f.toNat < 2 ^ 64 ∧
      (p.capTicks f.toNat).control + (p.capTicks f.toNat).interactive +
          (p.capTicks f.toNat).background + p.marginTicks f.toNat ≤ p.periodTicks f.toNat ∧
      l = { epoch := now, period := UInt64.ofNat (p.periodTicks f.toNat),
            caps := PerClass.ofFn fun k => UInt64.ofNat ((p.capTicks f.toNat).get k),
            margin := UInt64.ofNat (p.marginTicks f.toNat), classes := PerClass.const ⟨0, 0⟩,
            unallocated := PerClass.ofFn fun k => UInt64.ofNat ((p.capTicks f.toNat).get k),
            rootAdmitted := false } := by
  unfold Ledger.new at h
  simp only at h
  split at h
  · exact absurd h (by simp)
  split at h
  · exact absurd h (by simp)
  rename_i h2
  split at h
  · exact absurd h (by simp)
  rename_i h3
  split at h
  · exact absurd h (by simp)
  rename_i h4
  simp only [Except.ok.injEq] at h
  subst h
  simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq,
    not_or, Nat.not_le] at h2
  obtain ⟨hp, hc, hi, hb, hm⟩ := h2
  refine ⟨by omega, by omega, fun k => ?_, hm, by omega, rfl⟩
  cases k
  · exact hc
  · exact hi
  · exact hb

theorem new_wellFormed {p : Parameters} {f now : UInt64} {l : Ledger}
    (h : Ledger.new p f now = .ok l) : l.WellFormed := by
  obtain ⟨h1, h2, hc, hm, h4, rfl⟩ := new_ok h
  have hc' := fun k => toNat_ofNat_of_lt (hc k)
  simp only [Ledger.WellFormed, Ledger.P, Ledger.cap, perClass_get_ofFn, toNat_ofNat_of_lt hm,
    toNat_ofNat_of_lt (show p.periodTicks f.toNat < 2 ^ 64 by omega), hc']
  exact ⟨h1, h2, h4⟩

theorem new_unallocated {p : Parameters} {f now : UInt64} {l : Ledger}
    (h : Ledger.new p f now = .ok l) : l.unallocated = l.caps := by
  obtain ⟨-, -, -, -, -, rfl⟩ := new_ok h
  rfl

theorem new_rootAdmitted {p : Parameters} {f now : UInt64} {l : Ledger}
    (h : Ledger.new p f now = .ok l) : l.rootAdmitted = false := by
  obtain ⟨-, -, -, -, -, rfl⟩ := new_ok h
  rfl

theorem new_classes {p : Parameters} {f now : UInt64} {l : Ledger}
    (h : Ledger.new p f now = .ok l) : l.classes = PerClass.const ⟨0, 0⟩ := by
  obtain ⟨-, -, -, -, -, rfl⟩ := new_ok h
  rfl

theorem new_epoch {p : Parameters} {f now : UInt64} {l : Ledger}
    (h : Ledger.new p f now = .ok l) : l.epoch = now := by
  obtain ⟨-, -, -, -, -, rfl⟩ := new_ok h
  rfl

/-! ## The state after `Ledger::new` -/

@[simp] theorem init_ledger (l : Ledger) (t : ObjectTable) : (State.init l t).ledger = l := rfl
@[simp] theorem init_table (l : Ledger) (t : ObjectTable) : (State.init l t).table = t := rfl
@[simp] theorem init_records (l : Ledger) (t : ObjectTable) :
    (State.init l t).records = List.replicate (t.capacity .thread) Record.cleared := rfl

theorem init_recordAt (l : Ledger) (t : ObjectTable) (i : Nat) :
    (State.init l t).recordAt i = Record.cleared := by
  simp [State.recordAt, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

/-- Every record of the state after `Ledger::new` is the cleared record. -/
theorem init_forall {P : Record → Prop} (h : P Record.cleared) (l : Ledger) (t : ObjectTable) :
    ∀ x ∈ (State.init l t).records, P x := by
  intro x hx
  simp only [init_records, List.mem_replicate] at hx
  rw [hx.2]
  exact h

theorem init_wellFormed {l : Ledger} (hl : l.WellFormed) (t : ObjectTable) :
    (State.init l t).WellFormed :=
  ⟨hl, by simp⟩

theorem init_holds {l : Ledger} (hu : l.unallocated = l.caps) (hr : l.rootAdmitted = false)
    (t : ObjectTable) : (State.init l t).Holds := by
  refine ⟨fun k _ => ?_, init_forall (fun k _ _ => cleared_holding k) l t,
    init_forall cleared_loanShaped l t, ⟨fun _ => hu, fun h => ?_⟩, init_forall (P := fun x => x.pending = 0) rfl l t⟩
  · simp only [State.holdingsOf, init_records, holdingsOf_replicate_cleared, init_ledger, hu,
      Nat.zero_add, Ledger.cap]
  · simp only [init_ledger, hr] at h
    exact absurd h (by simp)

theorem init_bounded {l : Ledger} (hc : l.classes = PerClass.const ⟨0, 0⟩) (t : ObjectTable)
    (τ : Nat) : (State.init l t).Bounded τ :=
  ⟨init_forall (by simp) l t, fun k _ => by simp [hc]⟩

/-- The state after `Ledger::new` is well-formed, every invariant that holds
at every time holds, and so do the bounds at every time. -/
theorem new_init {p : Parameters} {f now : UInt64} {l : Ledger} (h : Ledger.new p f now = .ok l)
    (t : ObjectTable) :
    (State.init l t).WellFormed ∧ (State.init l t).Holds ∧ ∀ τ, (State.init l t).Bounded τ :=
  ⟨init_wellFormed (new_wellFormed h) t, init_holds (new_unallocated h) (new_rootAdmitted h) t,
    init_bounded (new_classes h) t⟩

end Krepi.Proofs.BudgetLedger
