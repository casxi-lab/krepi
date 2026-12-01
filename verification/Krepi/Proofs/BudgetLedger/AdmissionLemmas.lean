module

public import Krepi.SpecProperties.BudgetLedger.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.BudgetLedger.StateLemmas
import Krepi.Proofs.BudgetLedger.ArithLemmas
import Krepi.Proofs.BudgetLedger.FrameLemmas

/-!
# Budget ledger: admission and release

The admission of the root, the admission of a thread and `release` of the
specification of the `budget-ledger` component, for general states:

- `admitRoot_ok`, `admit_ok` and `release_ok` take an entry that succeeds
  apart: its checks and the state that it gives, written with `setRecord`
  and the records `admitCreator` and `releaseOwner`, whose holdings
  `admitCreator_holding` and `releaseOwner_holding` give; the checks of
  `admit` read as `amountsValid_above`, `amountsValid_self` and
  `amountsHeld_le`;
- `admitRoot_wellFormed`, `admit_wellFormed` and `release_wellFormed` keep
  the state well-formed, with no other premise;
- `admitRoot_keeps`, `admit_keeps` and `release_keeps` export, for each
  entry, its well-formedness together with the invariants that it keeps on
  a well-formed state where all of them hold: every one for the admission of
  the root; all but Conservation for the admission of a thread; all but
  Conservation and the holdings by class for `release`;
- `admitRoot_bounded`, `admit_bounded` and `release_bounded` keep the bounds
  from a time to the time of the entry.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.BudgetLedger

open Krepi.Spec.BudgetLedger
open Krepi.Spec.Objects (ObjectRef)

/-! ## The admission of the root -/

/-- The admission of the root that succeeds: the root resolves to slot `i`,
the root flag was clear, and the state is the one with the admitted record
of the root in slot `i`, the unallocated holdings 0 and the root flag set. -/
theorem admitRoot_ok {s s' : State} {root : ObjectRef} {now : UInt64}
    (h : s.admitRoot root now = .ok s') :
    ∃ i, s.resolve root = .ok i ∧ s.ledger.rootAdmitted = false ∧
      s' = { s.setRecord i (s.ledger.admitted .control .control s.ledger.unallocated now.toNat) with
        ledger := { s.ledger with unallocated := PerClass.const 0, rootAdmitted := true } } := by
  unfold State.admitRoot at h
  rw [exc_bind_ok] at h
  obtain ⟨i, hi, h⟩ := h
  refine ⟨i, hi, ?_⟩
  simp only at h
  split at h
  · exact absurd h (exc_throw_bind_ne _ _ _)
  · rename_i hr
    refine ⟨by simpa using hr, ?_⟩
    rw [exc_pure_ok] at h
    exact h.symm

theorem admitRoot_wellFormed {s s' : State} {root : ObjectRef} {now : UInt64} (hw : s.WellFormed)
    (h : s.admitRoot root now = .ok s') : s'.WellFormed := by
  obtain ⟨i, -, -, rfl⟩ := admitRoot_ok h
  exact wellFormed_frame hw rfl rfl rfl (length_setRecord _ _ _) rfl

theorem admitRoot_conserved {s s' : State} {root : ObjectRef} {now : UInt64} (hw : s.WellFormed)
    (hh : s.Holds) (h : s.admitRoot root now = .ok s') : s'.Conserved := by
  obtain ⟨i, hi, hr, rfl⟩ := admitRoot_ok h
  have hlt := resolve_lt hw hi
  have hu : s.ledger.unallocated = s.ledger.caps := hh.2.2.2.1.1 hr
  intro k hk
  have e := holdingsOf_setRecord hlt
    (s.ledger.admitted .control .control s.ledger.unallocated now.toNat) k
  have hc := hh.1 k hk
  have h0 := holding_le_holdingsOf s i k
  change (s.setRecord i _).holdingsOf k + ((PerClass.const 0 : PerClass UInt64).get k).toNat =
    (s.ledger.caps.get k).toNat
  simp only [Record.holding, admitted_holdings, perClass_get_const, hu, Ledger.cap] at e hc h0 ⊢
  simp only [UInt64.toNat_zero]
  omega

theorem admitRoot_holds {s s' : State} {root : ObjectRef} {now : UInt64} (hw : s.WellFormed)
    (hh : s.Holds) (h : s.admitRoot root now = .ok s') : s'.Holds := by
  have hc := admitRoot_conserved hw hh h
  obtain ⟨i, -, -, rfl⟩ := admitRoot_ok h
  refine ⟨hc, ?_, ?_, ?_, ?_⟩
  · exact holdingsByClass_setRecord hh.2.1 (fun k _ ha => by simp [above_control] at ha) i
  · exact loansShaped_setRecord hh.2.2.1 (admitted_loanShaped _ _ _ _ _) i
  · exact ⟨fun e => absurd e (by simp), fun _ => rfl⟩
  · exact pendingZero_setRecord hh.2.2.2.2 rfl i

/-- The admission of the root keeps the state well-formed and every invariant
that holds at every time. -/
theorem admitRoot_keeps {s s' : State} {root : ObjectRef} {now : UInt64} (hw : s.WellFormed)
    (hh : s.Holds) (h : s.admitRoot root now = .ok s') : s'.WellFormed ∧ s'.Holds :=
  ⟨admitRoot_wellFormed hw h, admitRoot_holds hw hh h⟩

/-- The admission of the root keeps the bounds from `t` to its time. -/
theorem admitRoot_bounded {s s' : State} {root : ObjectRef} {now : UInt64} {t : Nat}
    (hb : s.Bounded t) (ht : t ≤ now.toNat) (h : s.admitRoot root now = .ok s') :
    s'.Bounded now.toNat := by
  obtain ⟨i, -, -, rfl⟩ := admitRoot_ok h
  have hb' := bounded_setRecord (bounded_mono hb ht)
    (r := s.ledger.admitted .control .control s.ledger.unallocated now.toNat)
    ⟨by simp, by simp, toNat_ofNat_le _⟩ i
  exact bounded_frame hb' rfl rfl rfl rfl

/-! ## The admission of a thread -/

/-- Check 1 of `admit`: the amount of each class above the class of the
thread is 0. -/
theorem amountsValid_above {k : Class} {a : PerClass UInt64} (hv : amountsValid k a = true)
    {j : Class} (ha : j.above k = true) : (a.get j).toNat = 0 := by
  simp only [amountsValid, Bool.and_eq_true, List.all_eq_true] at hv
  have := hv.2 j (mem_class_all j)
  simpa [ha] using this

/-- Check 1 of `admit`: the amount of the class of the thread is not 0. -/
theorem amountsValid_self {k : Class} {a : PerClass UInt64} (hv : amountsValid k a = true) :
    (a.get k).toNat ≠ 0 := by
  simp only [amountsValid, Bool.and_eq_true, bne_iff_ne, ne_eq] at hv
  exact hv.1

/-- Check 3 of `admit`: the amount of each class is at most the creator's
holding of that class. -/
theorem amountsHeld_le {r : Record} {a : PerClass UInt64} (hh : amountsHeld r a = true) (j : Class) :
    (a.get j).toNat ≤ r.holding j := by
  simp only [amountsHeld, List.all_eq_true, decide_eq_true_eq] at hh
  exact hh j (mem_class_all j)

/-- The record of the creator after an admission: brought up to date, with
each holding lowered by the amount of its class. -/
abbrev admitCreator (l : Ledger) (r : Record) (a : PerClass UInt64) (t : Nat) : Record :=
  { l.upToDate r t with
    holdings := PerClass.ofFn fun j => UInt64.ofNat (r.holding j - (a.get j).toNat) }

theorem admitCreator_holding (l : Ledger) (r : Record) (a : PerClass UInt64) (t : Nat) (j : Class) :
    (admitCreator l r a t).holding j = r.holding j - (a.get j).toNat := by
  simp only [Record.holding, perClass_get_ofFn]
  exact toNat_ofNat_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (UInt64.toNat_lt _))

/-- The admission of a thread that succeeds: check 1, the creator resolves to
`ci` and the child to `di`, check 3, and the state with the creator's record
in `ci` and then the admitted record in `di`. -/
theorem admit_ok {s s' : State} {c d : ObjectRef} {k : Class} {a : PerClass UInt64} {e : Class}
    {now : UInt64} (h : s.admit c d k a e now = .ok s') :
    amountsValid k a = true ∧ ∃ ci di, s.resolve c = .ok ci ∧ s.resolve d = .ok di ∧
      amountsHeld (s.recordAt ci) a = true ∧
      s' = (s.setRecord ci (admitCreator s.ledger (s.recordAt ci) a now.toNat)).setRecord di
        (s.ledger.admitted k e a now.toNat) := by
  unfold State.admit at h
  simp only at h
  split at h
  · exact absurd h (exc_throw_bind_ne _ _ _)
  rename_i hv
  refine ⟨by simpa using hv, ?_⟩
  rw [exc_bind_ok] at h
  obtain ⟨ci, hci, h⟩ := h
  rw [exc_bind_ok] at h
  obtain ⟨di, hdi, h⟩ := h
  refine ⟨ci, di, hci, hdi, ?_⟩
  split at h
  · exact absurd h (exc_throw_bind_ne _ _ _)
  rename_i hheld
  refine ⟨by simpa using hheld, ?_⟩
  rw [exc_pure_ok] at h
  exact h.symm

theorem admit_wellFormed {s s' : State} {c d : ObjectRef} {k : Class} {a : PerClass UInt64}
    {e : Class} {now : UInt64} (hw : s.WellFormed) (h : s.admit c d k a e now = .ok s') :
    s'.WellFormed := by
  obtain ⟨-, ci, di, -, -, -, rfl⟩ := admit_ok h
  exact wellFormed_setRecord (wellFormed_setRecord hw _ _) _ _

/-- The admission of a thread keeps the state well-formed and every invariant
that holds at every time but Conservation, which needs the premises of the
composition. -/
theorem admit_keeps {s s' : State} {c d : ObjectRef} {k : Class} {a : PerClass UInt64} {e : Class}
    {now : UInt64} (hw : s.WellFormed) (hh : s.Holds) (h : s.admit c d k a e now = .ok s') :
    s'.WellFormed ∧ s'.HoldingsByClass ∧ s'.LoansShaped ∧ s'.UnallocatedShaped ∧ s'.PendingZero := by
  have hw' := admit_wellFormed hw h
  obtain ⟨hv, ci, di, -, -, -, rfl⟩ := admit_ok h
  refine ⟨hw', ?_, ?_, hh.2.2.2.1, ?_⟩
  · refine holdingsByClass_setRecord (holdingsByClass_setRecord hh.2.1 ?_ ci) ?_ di
    · intro j hj ha
      rw [admitCreator_holding, holdingsByClass_recordAt hh.2.1 ci j hj ha]
      simp
    · exact fun j _ ha => amountsValid_above hv ha
  · refine loansShaped_setRecord (loansShaped_setRecord hh.2.2.1 ?_ ci) (admitted_loanShaped _ _ _ _ _) di
    exact loansShaped_recordAt hh.2.2.1 ci
  · refine pendingZero_setRecord (pendingZero_setRecord hh.2.2.2.2 ?_ ci) rfl di
    exact pendingZero_recordAt hh.2.2.2.2 ci

/-- The admission of a thread keeps the bounds from `t` to its time. -/
theorem admit_bounded {s s' : State} {c d : ObjectRef} {k : Class} {a : PerClass UInt64}
    {e : Class} {now : UInt64} {t : Nat} (hb : s.Bounded t) (ht : t ≤ now.toNat)
    (h : s.admit c d k a e now = .ok s') : s'.Bounded now.toNat := by
  obtain ⟨-, ci, di, -, -, -, rfl⟩ := admit_ok h
  have hb' := bounded_mono hb ht
  have hr := bounded_recordAt hb' ci
  refine bounded_setRecord (bounded_setRecord hb' ?_ ci) ?_ di
  · exact ⟨Nat.le_trans (upToDate_spent_le s.ledger (s.recordAt ci) now.toNat) hr.1, hr.2.1,
      upToDate_stamp_le s.ledger (s.recordAt ci) now.toNat⟩
  · exact ⟨by simp, by simp, toNat_ofNat_le _⟩

/-! ## `release` -/

/-- The record of the owner after a release: brought up to date, with each
holding of the child added to its holding of the same class. -/
abbrev releaseOwner (l : Ledger) (r d : Record) (t : Nat) : Record :=
  { l.upToDate r t with
    holdings := PerClass.ofFn fun j => UInt64.ofNat (r.holding j + d.holding j) }

/-- The holding of the owner after a release, when the sum fits 64 bits, as it
does under Conservation. -/
theorem releaseOwner_holding (l : Ledger) (r d : Record) (t : Nat) {j : Class}
    (h : r.holding j + d.holding j < 2 ^ 64) :
    (releaseOwner l r d t).holding j = r.holding j + d.holding j := by
  simp only [Record.holding, perClass_get_ofFn] at h ⊢
  exact toNat_ofNat_of_lt h

/-- `release` that succeeds: the owner resolves to `oi` and the child to
`di`, the child has no source, and the state with the owner's record in `oi`
and then the cleared record in `di`. -/
theorem release_ok {s s' : State} {o d : ObjectRef} {now : UInt64}
    (h : s.release o d now = .ok s') :
    ∃ oi di, s.resolve o = .ok oi ∧ s.resolve d = .ok di ∧ (s.recordAt di).source = none ∧
      s' = (s.setRecord oi (releaseOwner s.ledger (s.recordAt oi) (s.recordAt di) now.toNat)).setRecord
        di Record.cleared := by
  unfold State.release at h
  rw [exc_bind_ok] at h
  obtain ⟨oi, hoi, h⟩ := h
  rw [exc_bind_ok] at h
  obtain ⟨di, hdi, h⟩ := h
  refine ⟨oi, di, hoi, hdi, ?_⟩
  simp only at h
  split at h
  · exact absurd h (exc_throw_bind_ne _ _ _)
  rename_i hs
  refine ⟨by simpa using hs, ?_⟩
  rw [exc_pure_ok] at h
  exact h.symm

theorem release_wellFormed {s s' : State} {o d : ObjectRef} {now : UInt64} (hw : s.WellFormed)
    (h : s.release o d now = .ok s') : s'.WellFormed := by
  obtain ⟨oi, di, -, -, -, rfl⟩ := release_ok h
  exact wellFormed_setRecord (wellFormed_setRecord hw _ _) _ _

/-- `release` keeps the state well-formed and every invariant that holds at
every time but Conservation and the holdings by class, which need the
premises of the composition. -/
theorem release_keeps {s s' : State} {o d : ObjectRef} {now : UInt64} (hw : s.WellFormed)
    (hh : s.Holds) (h : s.release o d now = .ok s') :
    s'.WellFormed ∧ s'.LoansShaped ∧ s'.UnallocatedShaped ∧ s'.PendingZero := by
  have hw' := release_wellFormed hw h
  obtain ⟨oi, di, -, -, -, rfl⟩ := release_ok h
  refine ⟨hw', ?_, hh.2.2.2.1, ?_⟩
  · refine loansShaped_setRecord (loansShaped_setRecord hh.2.2.1 ?_ oi) cleared_loanShaped di
    exact loansShaped_recordAt hh.2.2.1 oi
  · refine pendingZero_setRecord (pendingZero_setRecord hh.2.2.2.2 ?_ oi) rfl di
    exact pendingZero_recordAt hh.2.2.2.2 oi

/-- `release` keeps the bounds from `t` to its time. -/
theorem release_bounded {s s' : State} {o d : ObjectRef} {now : UInt64} {t : Nat}
    (hb : s.Bounded t) (ht : t ≤ now.toNat) (h : s.release o d now = .ok s') :
    s'.Bounded now.toNat := by
  obtain ⟨oi, di, -, -, -, rfl⟩ := release_ok h
  have hb' := bounded_mono hb ht
  have hr := bounded_recordAt hb' oi
  refine bounded_setRecord (bounded_setRecord hb' ?_ oi) ?_ di
  · exact ⟨Nat.le_trans (upToDate_spent_le s.ledger (s.recordAt oi) now.toNat) hr.1, hr.2.1,
      upToDate_stamp_le s.ledger (s.recordAt oi) now.toNat⟩
  · exact ⟨by simp, by simp, by simp⟩

end Krepi.Proofs.BudgetLedger
