module

public import Krepi.SpecProperties.BudgetLedger.Properties
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.BudgetLedger.StateLemmas
import Krepi.Proofs.BudgetLedger.ArithLemmas
import Krepi.Proofs.BudgetLedger.ChargeLemmas
import Krepi.Proofs.BudgetLedger.WritesLemmas

/-!
# Budget ledger: the context of a charge and of the dispatch credit

Lemmas about the owner of the context in the specification of the
`budget-ledger` component, for general states and inputs:

- on a well-formed state, a charge of a thread that is not the owner writes
  the owner's record as the closed form gives it, adds the interval to the
  `cpu` of the thread alone, and writes the class ledger of the owner's
  class alone (`context_charge`);
- the dispatch credit is at most the remaining credit of the record and of
  the class ledger of the owner of the context, is 0 when either has none,
  and the end of the period is after the time (`context_credit_le_min`,
  `context_credit_zero`, `context_lt_periodEnd`, `context_available`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.BudgetLedger

open Krepi.Spec.BudgetLedger
open Krepi.Spec.Objects (ObjectRef)

/-! ## A charge goes to the owner -/

/-- The four facts of a charge of a thread `t` on the context of another
thread `o` on a well-formed state. -/
theorem context_charge {s s' : State} {t o : ObjectRef} {since now : UInt64} (hw : s.WellFormed)
    (hne : t.slot ≠ o.slot) (h : s.charge t o since now = .ok s') :
    s'.recordAt o.slot.toNat =
        s.ledger.chargeRecord (s.recordAt o.slot.toNat) since.toNat now.toNat ∧
      s'.recordAt t.slot.toNat = { s.recordAt t.slot.toNat with
        cpu := UInt64.ofNat ((s.recordAt t.slot.toNat).cpu.toNat + (now.toNat - since.toNat)) } ∧
      s'.ledger.classes.get (s.recordAt o.slot.toNat).cls =
        s.ledger.chargeClass (s.recordAt o.slot.toNat).cls
          (s.ledger.classes.get (s.recordAt o.slot.toNat).cls) since.toNat now.toNat ∧
      ∀ k, k ≠ (s.recordAt o.slot.toNat).cls →
        s'.ledger.classes.get k = s.ledger.classes.get k := by
  obtain ⟨ti, oi, hti, hoi, rfl⟩ := charge_ok h
  have hlt := resolve_lt hw hti
  have hlo := resolve_lt hw hoi
  obtain ⟨rfl, -⟩ := resolve_ok hti
  obtain ⟨rfl, -⟩ := resolve_ok hoi
  have hn := slot_toNat_ne hne
  simp only [chargeOwner, chargeThread]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [recordAt_setRecord_ne _ _ (Ne.symm hn), setClass_recordAt, recordAt_setRecord_self hlo]
  · rw [recordAt_setRecord_self (by simpa using hlt), setClass_recordAt,
      recordAt_setRecord_ne _ _ hn]
  · simp [ledger_setClass_classes]
  · intro k hk
    simp [ledger_setClass_classes, hk]

/-! ## The dispatch credit -/

/-- The smaller of two remaining credits, written back as 64 bits, is at most
each of them. -/
theorem context_credit_le_min (a b : Nat) :
    (UInt64.ofNat (min a b)).toNat ≤ a ∧ (UInt64.ofNat (min a b)).toNat ≤ b := by
  have := toNat_ofNat_le (min a b)
  omega

/-- The credit is 0 when the budget is 0 or the record or its class has
debt. -/
theorem context_credit_zero (l : Ledger) (O : Record) (c : ClassLedger)
    (hz : O.budget = 0 ∨ 0 < O.debt ∨ 0 < l.classDebt O.cls c) :
    UInt64.ofNat (min O.remaining (l.classRemaining O.cls c)) = 0 := by
  have : min O.remaining (l.classRemaining O.cls c) = 0 := by
    simp only [Record.remaining, Record.debt, Ledger.classRemaining, Ledger.classDebt,
      remainingOf, debtOf] at hz ⊢
    omega
  rw [this]; rfl

/-- On a well-formed ledger, a time from the epoch and below $2^{63}$ lies
before the end of its period, which fits 64 bits. -/
theorem context_lt_periodEnd {l : Ledger} (hw : l.WellFormed) {now : Nat} (hE : l.E ≤ now)
    (hn : now < 2 ^ 63) : now < (UInt64.ofNat (l.periodEnd now)).toNat := by
  have hb := index_bounds l hw.1 hE
  have hP := hw.2.1
  have e : l.periodEnd now = l.E + l.index now * l.P + l.P := by
    simp only [Ledger.periodEnd, Krepi.Spec.BudgetLedger.periodEnd, Ledger.index, Nat.succ_mul]
    omega
  rw [toNat_ofNat_of_lt (by omega)]
  exact hb.2

/-- The dispatch credit of `available` on a well-formed state at a time from
the epoch and below $2^{63}$. -/
theorem context_available {s : State} {t : ObjectRef} {now : UInt64} {av : Available}
    (hw : s.WellFormed) (hE : s.ledger.E ≤ now.toNat) (hn : now.toNat < 2 ^ 63)
    (h : s.available t now = .ok av) :
    let O := s.ledger.upToDate (s.recordAt av.owner.slot.toNat) now.toNat
    let c := s.ledger.classUpToDate O.cls (s.ledger.classes.get O.cls) now.toNat
    av.owner = contextOwner t (s.recordAt t.slot.toNat) ∧ av.credit.toNat ≤ O.remaining ∧
      av.credit.toNat ≤ s.ledger.classRemaining O.cls c ∧
      (O.budget = 0 ∨ 0 < O.debt ∨ 0 < s.ledger.classDebt O.cls c → av.credit = 0) ∧
      now.toNat < av.periodEnd.toNat := by
  obtain ⟨i, hi, rfl⟩ := props_available_ok h
  obtain ⟨rfl, -⟩ := resolve_ok hi
  simp only
  generalize s.ledger.upToDate (s.recordAt (contextOwner t (s.recordAt t.slot.toNat)).slot.toNat)
    now.toNat = O
  generalize s.ledger.classUpToDate O.cls (s.ledger.classes.get O.cls) now.toNat = c
  have h1 := context_credit_le_min O.remaining (s.ledger.classRemaining O.cls c)
  exact ⟨trivial, h1.1, h1.2, context_credit_zero s.ledger O c,
    context_lt_periodEnd hw.1 hE hn⟩

end Krepi.Proofs.BudgetLedger
