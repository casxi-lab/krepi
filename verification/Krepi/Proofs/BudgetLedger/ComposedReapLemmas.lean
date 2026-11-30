module

public import Krepi.SpecProperties.BudgetLedger.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.BudgetLedger.StateLemmas
import Krepi.Proofs.BudgetLedger.FrameLemmas
import Krepi.Proofs.BudgetLedger.AdmissionLemmas
import Krepi.Proofs.BudgetLedger.ConditionalLemmas
import Krepi.Proofs.BudgetLedger.ThreadSlotLemmas
import Krepi.Proofs.BudgetLedger.SameTableLemmas

/-!
# Budget ledger: the reap of a thread in the composed layer

The reap of the thread of a process in the composed layer of the
specification of the `budget-ledger` component, for general states: the
transition taken apart (`reap_apply_ok`), and the per-step conjunctions that
the statements on the transition and on the reachable states restate:
`reap_step_wellFormed` (well-formedness alone) and `reap_step_keeps`
(well-formedness and every invariant of the composed layer), with their
forms for `Composed.StepBy`.

The creator of the child is another live thread whose class is not below
the child's, so the premises of `release_keeps_if` hold. No source names the
child's thread: the owner of every source is, by induction on the depth of
the source along the loans (`reap_owner_lent`), a thread that has lent its
context, and the child has lent its context to none. The release of the
child's slot changes that slot alone, so every other reference resolves as
before.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.BudgetLedger

open Krepi.Spec.BudgetLedger
open Krepi.Spec.Objects (ObjectRef ObjectTable)

/-- A reap that succeeds: the child resolves, it has a creator, no creator
entry names it, it has lent its context to none, then `release` to the
reference of its creator's slot and the release of its slot. -/
theorem reap_apply_ok {c c' : Composed} {child : ObjectRef} {now : UInt64}
    (h : c.apply (.reap child now) = some (.ok c')) :
    ∃ ci oi s t, c.state.resolve child = .ok ci ∧ c.creatorAt ci = some oi ∧
      some ci ∉ c.creator ∧ c.lentAt ci = none ∧
      c.state.release (threadRef c.state.table oi) child now = .ok s ∧
      releaseThread s.table child = .ok t ∧
      c' = { c with state := { s with table := t }, creator := c.creator.set ci none } := by
  simp only [Composed.apply] at h
  split at h
  · simp only [Option.some.injEq] at h
    unfold Composed.reap at h
    obtain ⟨ci, h1, h⟩ := exc_bind_ok.1 h
    rw [exc_mapError_ok] at h1
    split at h
    · rename_i oi hoi
      simp only at h
      split at h
      · exact absurd h (exc_throw_bind_ne _ _ _)
      rename_i hany
      split at h
      · exact absurd h (exc_throw_bind_ne _ _ _)
      rename_i hl
      obtain ⟨s, h2, h⟩ := exc_bind_ok.1 h
      rw [exc_mapError_ok] at h2
      obtain ⟨t, h3, h⟩ := exc_bind_ok.1 h
      rw [exc_mapError_ok] at h3
      exact ⟨ci, oi, s, t, h1, hoi, by simpa using hany, by simpa using hl, h2, h3,
        (exc_pure_ok.1 h).symm⟩
    · exact absurd h (by simp)
  · exact absurd h (by simp)

/-- `release` that succeeds on a well-formed state: the child had no source
and its record is cleared; every other record keeps its source and its
class, and every record but the owner's stays; the table stays. -/
theorem reap_release_records {s s' : State} {o d : ObjectRef} {now : UInt64} (hw : s.WellFormed)
    (h : s.release o d now = .ok s') :
    s'.table = s.table ∧ (s.recordAt d.slot.toNat).source = none ∧
      s'.recordAt d.slot.toNat = Record.cleared ∧
      ∀ x, x ≠ d.slot.toNat → (s'.recordAt x).source = (s.recordAt x).source ∧
        (s'.recordAt x).cls = (s.recordAt x).cls ∧
        (x ≠ o.slot.toNat → s'.recordAt x = s.recordAt x) := by
  obtain ⟨oi, di, hoi, hdi, hsrc, rfl⟩ := release_ok h
  obtain ⟨rfl, -⟩ := resolve_ok hoi
  obtain ⟨rfl, -⟩ := resolve_ok hdi
  refine ⟨rfl, hsrc, recordAt_setRecord_self (by rw [length_setRecord]; exact resolve_lt hw hdi) _,
    fun x hx => ?_⟩
  rw [recordAt_setRecord_ne _ _ hx]
  by_cases hxo : x = o.slot.toNat
  · subst hxo
    rw [recordAt_setRecord_self (resolve_lt hw hoi)]
    exact ⟨rfl, rfl, fun e => absurd rfl e⟩
  · rw [recordAt_setRecord_ne _ _ hxo]
    exact ⟨rfl, rfl, fun _ => rfl⟩

/-- A thread with a source has a lender: a slot that has lent its context to
it, whose lent context is the source. -/
theorem reap_lender {c : Composed} (h : c.LoansMatch) {j : Nat} {src : Source} (hj : j < c.slots)
    (hs : (c.state.recordAt j).source = some src) :
    ∃ i < c.slots, c.lentAt i = some j ∧ c.lentContext i = src := by
  have h2 := (h j hj).2.1
  rw [hs] at h2
  simp only [Option.isSome_some, ↓reduceIte] at h2
  have hpos : 0 < c.lendersOf j := by omega
  unfold Composed.lendersOf at hpos
  obtain ⟨i, hi, hp⟩ := List.countP_pos_iff.1 hpos
  rw [List.mem_range] at hi
  rw [beq_iff_eq] at hp
  have h1 := (h i hi).1
  simp only [Composed.loanOk, hp, Bool.and_eq_true, bne_iff_ne, ne_eq, hs, beq_iff_eq,
    Option.some.injEq] at h1
  exact ⟨i, hi, hp, h1.2.symm⟩

/-- The owner of every source is the reference of a slot that has lent its
context and has no source: by induction on the depth of the source, along
the lenders. -/
theorem reap_owner_lent {c : Composed} (h : c.LoansMatch) (d : Nat) :
    ∀ j X, j < c.slots → (c.state.recordAt j).source = some ⟨X, d⟩ →
      ∃ i < c.slots, c.lentAt i ≠ none ∧ X = threadRef c.state.table i := by
  induction d with
  | zero =>
    intro j X hj hs
    obtain ⟨i, hi, hl, hc⟩ := reap_lender h hj hs
    unfold Composed.lentContext at hc
    cases hsi : (c.state.recordAt i).source with
    | none =>
      rw [hsi] at hc
      simp only [Source.mk.injEq] at hc
      omega
    | some src =>
      rw [hsi] at hc
      simp only [Source.mk.injEq] at hc
      omega
  | succ n ih =>
    intro j X hj hs
    obtain ⟨i, hi, hl, hc⟩ := reap_lender h hj hs
    unfold Composed.lentContext at hc
    cases hsi : (c.state.recordAt i).source with
    | none =>
      rw [hsi] at hc
      simp only [Source.mk.injEq] at hc
      exact ⟨i, hi, by simp [hl], hc.1.symm⟩
    | some src =>
      rw [hsi] at hc
      simp only [Source.mk.injEq] at hc
      obtain ⟨o, dd⟩ := src
      simp only at hc
      obtain ⟨rfl, hd⟩ := hc
      exact ih i o hi (by rw [hsi]; congr; omega)

/-- A reap keeps the composed layer well-formed. -/
theorem reap_step_wellFormed {c c' : Composed} {child : ObjectRef} {now : UInt64}
    (hw : c.WellFormed) (h : c.apply (.reap child now) = some (.ok c')) : c'.WellFormed := by
  obtain ⟨ci, oi, s, t, -, -, -, -, hrel, hrt, rfl⟩ := reap_apply_ok h
  obtain ⟨sl, -, -, hcap, -, -⟩ := releaseThread_ok hrt
  have hsw := release_wellFormed hw.1 hrel
  have htab := (reap_release_records hw.1 hrel).1
  refine threadSlot_wellFormed hw (wellFormed_withTable hsw (hcap .thread)) ?_ List.length_set rfl
  simp only [Composed.slots]
  rw [hcap .thread, htab]

/-- A reap keeps the composed layer well-formed and every invariant of the
composed layer: those of its state, free slots holding nothing, creators
live and loans matching the sources. -/
theorem reap_step_keeps {c c' : Composed} {child : ObjectRef} {now : UInt64}
    (hw : c.WellFormed) (hh : c.Holds) (h : c.apply (.reap child now) = some (.ok c')) :
    c'.WellFormed ∧ c'.Holds := by
  have hw' := reap_step_wellFormed hw h
  obtain ⟨ci, oi, s, t, hci, hoi, hany, hlent, hrel, hrt, hc'⟩ := reap_apply_ok h
  have hst : c'.state = { s with table := t } := by rw [hc']
  have hcr' : c'.creator = c.creator.set ci none := by rw [hc']
  have hl' : c'.lentTo = c.lentTo := by rw [hc']
  obtain ⟨rfl, hcilt, -⟩ := resolve_ok hci
  obtain ⟨sl, hsl, hown, hcap, hnum, hne⟩ := releaseThread_ok hrt
  obtain ⟨htab, hdsrc, hdrec, hrec⟩ := reap_release_records hw.1 hrel
  -- the creator: another live thread whose class is not below the child's
  have hok := hh.2.2.1 _ hcilt
  simp only [Composed.creatorOk, hoi, Bool.and_eq_true, bne_iff_ne, ne_eq,
    decide_eq_true_eq] at hok
  obtain ⟨⟨hoc, hoa⟩, hlev⟩ := hok
  have holt : oi < c.slots := threadSlot_lt_of_allocatedAt hoa
  have hor : (threadRef c.state.table oi).slot.toNat = oi := threadRef_slot holt
  rw [hor] at hrec
  have hsh := (release_keeps_if hw.1 hh.1 (fun e => hoc (by rw [← hor, e]))
    (by rw [hor]; exact hlev) hrel).2
  -- the table of the new state
  have htab' : c'.state.table = t := by rw [hst]
  have hn : c'.slots = c.slots := by
    simp only [Composed.slots, htab', hcap .thread, htab]
  have hnum' : c'.state.table.numberNat .thread = c.state.table.numberNat .thread := by
    rw [htab', hnum .thread, htab]
  have hne' : ∀ j, j ≠ child.slot.toNat →
      c'.state.table.slot? .thread j = c.state.table.slot? .thread j := fun j hj => by
    rw [htab', hne j hj, htab]
  have hrec' : ∀ x, c'.state.recordAt x = s.recordAt x := fun x => by rw [hst]; rfl
  have hcrj : ∀ j, j ≠ child.slot.toNat → c'.creatorAt j = c.creatorAt j := fun j hj => by
    simp only [Composed.creatorAt, hcr', sameTable_getD_set, hj, false_and, ↓reduceIte]
  have hcrc : c'.creatorAt child.slot.toNat = none := by
    simp only [Composed.creatorAt, hcr', sameTable_getD_set]
    split <;> simp_all [Composed.creatorAt]
  have hla : ∀ j, c'.lentAt j = c.lentAt j := fun j => by simp only [Composed.lentAt, hl']
  have hca : c'.allocatedAt child.slot.toNat = false := by
    simp [Composed.allocatedAt, htab', hsl, hown]
  have hsrc : ∀ x, (c'.state.recordAt x).source = (c.state.recordAt x).source := fun x => by
    rw [hrec' x]
    by_cases hx : x = child.slot.toNat
    · subst hx; rw [hdrec, hdsrc]; rfl
    · exact (hrec x hx).1
  refine ⟨hw', by rw [hst]; exact holds_withTable.2 hsh, ?_, ?_, ?_⟩
  · -- free slots hold nothing
    intro j hj ha
    rw [hn] at hj
    by_cases hjc : j = child.slot.toNat
    · subst hjc
      exact ⟨by rw [hrec']; exact hdrec, hcrc, by rw [hla]; exact hlent⟩
    · rw [threadSlot_allocatedAt_congr (hne' j hjc)] at ha
      obtain ⟨h1, h2, h3⟩ := hh.2.1 j hj ha
      have hjo : j ≠ oi := fun e => by subst e; rw [hoa] at ha; exact absurd ha (by simp)
      exact ⟨by rw [hrec', (hrec j hjc).2.2 hjo, h1], by rw [hcrj j hjc, h2], by rw [hla, h3]⟩
  · -- creators live
    intro j hj
    rw [hn] at hj
    by_cases hjc : j = child.slot.toNat
    · subst hjc
      simp only [Composed.creatorOk, hcrc]
    · have hok := hh.2.2.1 j hj
      unfold Composed.creatorOk at hok ⊢
      rw [hcrj j hjc]
      cases hcj : c.creatorAt j with
      | none => rfl
      | some x =>
        rw [hcj] at hok
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hok ⊢
        obtain ⟨⟨hxj, hxa⟩, hlv⟩ := hok
        have hxc : x ≠ child.slot.toNat := by
          intro e
          have hm := threadSlot_mem_of_getD hcj
          rw [e] at hm
          exact hany hm
        refine ⟨⟨hxj, ?_⟩, ?_⟩
        · rw [threadSlot_allocatedAt_congr (hne' x hxc)]; exact hxa
        · rw [hrec', hrec', (hrec j hjc).2.1, (hrec x hxc).2.1]; exact hlv
  · -- loans match the sources
    refine threadSlot_loansMatch_frame hh.2.2.2 hn hl' hsrc (fun x hx => ?_) ?_
    · have hxc : x ≠ child.slot.toNat := fun e => by subst e; rw [hlent] at hx; exact absurd hx (by simp)
      exact threadSlot_threadRef_congr hnum' (hne' x hxc)
    · intro j hj src hs hlv
      obtain ⟨X, d⟩ := src
      obtain ⟨i, hi, hli, rfl⟩ := reap_owner_lent hh.2.2.2 d j X hj hs
      have hic : (threadRef c.state.table i).slot.toNat ≠ child.slot.toNat := by
        rw [threadRef_slot hi]
        intro e
        subst e
        exact hli hlent
      unfold Composed.sourceLive at hlv ⊢
      rw [hsrc j, hs]
      rw [hs] at hlv
      dsimp only at hlv ⊢
      rw [threadSlot_resolve_congr hnum' (hne' _ hic)]
      exact hlv

/-- A reap is the transition of an action `reap`. -/
theorem reap_stepBy {c c' : Composed} (h : c.StepBy .reap c') :
    ∃ child now, c.apply (.reap child now) = some (.ok c') := by
  obtain ⟨a, ha, h⟩ := h
  cases a with
  | reap child now => exact ⟨child, now, h⟩
  | _ => cases ha

/-- `reap_step_wellFormed` for `Composed.StepBy`. -/
theorem reap_stepBy_wellFormed {c c' : Composed} (hw : c.WellFormed) (h : c.StepBy .reap c') :
    c'.WellFormed := by
  obtain ⟨_, _, h⟩ := reap_stepBy h
  exact reap_step_wellFormed hw h

/-- `reap_step_keeps` for `Composed.StepBy`. -/
theorem reap_stepBy_keeps {c c' : Composed} (hw : c.WellFormed) (hh : c.Holds)
    (h : c.StepBy .reap c') : c'.WellFormed ∧ c'.Holds := by
  obtain ⟨_, _, h⟩ := reap_stepBy h
  exact reap_step_keeps hw hh h

end Krepi.Proofs.BudgetLedger
