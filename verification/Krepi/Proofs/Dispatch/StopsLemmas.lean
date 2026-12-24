module

public import Krepi.SpecProperties.Dispatch.Align
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Objects.InitLemmas
import Krepi.Proofs.BudgetLedger.StateLemmas
import Krepi.Proofs.BudgetLedger.AdmissionLemmas
import Krepi.Proofs.BudgetLedger.ChargeLemmas
import Krepi.Proofs.BudgetLedger.WritesLemmas
import Krepi.Proofs.BudgetLedger.ComposedBootLemmas
import Krepi.Proofs.BudgetLedger.ComposedSpawnLemmas
import Krepi.Proofs.BudgetLedger.ComposedReapLemmas
import Krepi.Proofs.BudgetLedger.DeliverLemmas
import Krepi.Proofs.BudgetLedger.FinishLemmas

/-!
# Dispatch: lemmas about the stops and the composed layer

Lemmas about the model of the stops of a scheduler dispatch
(`Krepi.Spec.Dispatch.Stops`) and the layer that it charges
(`Krepi.Spec.BudgetLedger.Composed`), for general states:

- after a step of the composed layer the root flag is set
  (`apply_rootAdmitted`), and after `ObjectTable::new` no thread reference
  resolves, so on a reachable state where one resolves the flag is set
  (`reachable_rootAdmitted`);
- so on a reachable state the step `account` with a charge succeeds exactly
  when the charge does (`apply_charge_ok`);
- a stop of a CPU that runs a dispatch, and `preempt` only of one that is
  due, is the end of that dispatch (`stop_running`), which succeeds exactly
  when the charge does (`endDispatch_ok`); every other stop is refused
  (`stop_idle`, `preempt_notDue`);
- the three cases of a return: with no dispatch, with one that is due and
  with one that is not (`stopOrContinue_idle`, `stopOrContinue_due`,
  `stopOrContinue_notDue`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Dispatch

open Krepi.Spec.BudgetLedger
open Krepi.Spec.Dispatch
open Krepi.Spec.Objects (ObjectRef ObjectTable)
open Krepi.SpecProperties.Dispatch
open Krepi.Proofs.BudgetLedger

/-! ## The root flag -/

/-- States that agree outside keys without the unallocated holdings have the
same root flag. -/
private theorem rootAdmitted_of_sameOutside {keys : List Key} {s s' : State}
    (h : State.SameOutside keys s s') (hk : Key.unallocated ∉ keys) :
    s'.ledger.rootAdmitted = s.ledger.rootAdmitted :=
  (h.2.2.2.2.2.2.2.2 hk).2

/-- The end of a call keeps the ledger. -/
private theorem finish_ledger {c c' : Composed} {r : ObjectRef} (h : c.finish r = .ok c') :
    c'.state.ledger = c.state.ledger := by
  unfold Composed.finish at h
  simp only at h
  split at h
  · exact absurd h (exc_throw_bind_ne _ _ _)
  obtain ⟨s, h1, h⟩ := exc_bind_ok.1 h
  rw [exc_mapError_ok] at h1
  rw [exc_pure_ok] at h
  subst h
  exact (finish_fold_frame h1 fun t j t' hF => by
    obtain ⟨p, hp, he⟩ := exc_bind_ok.1 hF
    rw [exc_pure_ok] at he
    subst he
    exact ⟨_, p.1, hp⟩).1

/-- A step that moves no holding keeps the root flag. -/
private theorem account_rootAdmitted {c c' : Composed} {a : Accounting}
    (h : c.account a = .ok c') :
    c'.state.ledger.rootAdmitted = c.state.ledger.rootAdmitted := by
  unfold Composed.account at h
  obtain ⟨s, h1, h⟩ := exc_bind_ok.1 h
  rw [exc_mapError_ok] at h1
  rw [exc_pure_ok] at h
  subst h
  cases a with
  | charge => exact rootAdmitted_of_sameOutside (writes_charge h1) (by simp [State.chargeKeys])
  | replenish t =>
    exact rootAdmitted_of_sameOutside (writes_replenish h1)
      (by cases t <;> simp [State.replenishKeys])

/-- After a successful transition of the composed layer the root flag is
set: the boot of the root sets it, and every other transition needs it and
keeps it. -/
private theorem apply_rootAdmitted {c c' : Composed} {a : Action} (h : c.apply a = some (.ok c')) :
    c'.state.ledger.rootAdmitted = true := by
  by_cases hr : c.state.ledger.rootAdmitted = true
  · cases a with
    | bootRoot => simp [Composed.apply, hr] at h
    | spawn =>
      obtain ⟨_, _, _, -, h1, -, rfl⟩ := spawn_apply_ok h
      exact (rootAdmitted_of_sameOutside (writes_admit h1) (by simp [admitKeys])).trans hr
    | reap =>
      obtain ⟨_, _, _, _, -, -, -, -, h1, -, rfl⟩ := reap_apply_ok h
      exact (rootAdmitted_of_sameOutside (writes_release h1) (by simp [releaseKeys])).trans hr
    | deliver =>
      obtain ⟨_, h1, -, -, rfl⟩ := deliver_ok h
      exact (rootAdmitted_of_sameOutside (writes_lend h1) (by simp [lendKeys])).trans hr
    | finish =>
      simp only [Composed.apply, hr, ite_true, Option.some.injEq] at h
      rw [finish_ledger h, hr]
    | account =>
      simp only [Composed.apply, hr, ite_true, Option.some.injEq] at h
      rw [account_rootAdmitted h, hr]
  · cases a with
    | bootRoot =>
      obtain ⟨_, _, _, -, h1, rfl⟩ := bootRoot_apply_ok h
      obtain ⟨_, -, -, rfl⟩ := admitRoot_ok h1
      rfl
    | _ => simp [Composed.apply, hr] at h

/-- After `ObjectTable::new` no thread reference resolves. -/
private theorem init_resolve_ne {caps : Krepi.Spec.Objects.Capacities} {first : UInt64}
    {st : Krepi.Spec.Objects.Storage} {t : ObjectTable}
    (ht : ObjectTable.new caps first st = .ok t) (l : Ledger) (r : ObjectRef) (i : Nat) :
    (Composed.init t l).state.resolve r ≠ .ok i := by
  intro h
  obtain ⟨-, -, -, sl, hsl, hlive⟩ := resolve_ok h
  replace hsl : t.slot? .thread i = some sl := hsl
  unfold ObjectTable.slot? at hsl
  split at hsl
  · have hm := List.mem_of_getElem? hsl
    rw [Krepi.Proofs.Objects.new_slots ht] at hm
    simp only [reduceCtorEq, ite_false] at hm
    rw [List.eq_of_mem_replicate hm] at hlive
    simp [Krepi.Spec.Objects.Slot.liveAt, Krepi.Spec.Objects.Slot.fresh,
      Krepi.Spec.Objects.Slot.owner?] at hlive
  · exact absurd hsl (by simp)

/-- On a reachable state of the composed layer where a thread reference
resolves, the root flag is set. -/
private theorem reachable_rootAdmitted {c : Composed} (h : Composed.Reachable c) {r : ObjectRef}
    {i : Nat} (hr : c.state.resolve r = .ok i) : c.state.ledger.rootAdmitted = true := by
  cases h with
  | init ht _ => exact absurd hr (init_resolve_ne ht _ _ _)
  | step _ hs =>
    obtain ⟨_, ha⟩ := hs
    exact apply_rootAdmitted ha

/-- On a reachable state of the composed layer, the step `account` with a
charge succeeds exactly when the charge does, with the same state. -/
theorem apply_charge_ok {c c' : Composed} (h : Composed.Reachable c) {t o : ObjectRef}
    {since now : UInt64} :
    c.apply (.account (.charge t o since now)) = some (.ok c') ↔
      c.account (.charge t o since now) = .ok c' := by
  constructor
  · intro ha
    simp only [Composed.apply] at ha
    split at ha
    · exact Option.some.inj ha
    · exact absurd ha (by simp)
  · intro ha
    have ha' := ha
    unfold Composed.account at ha'
    obtain ⟨_, h1, -⟩ := exc_bind_ok.1 ha'
    rw [exc_mapError_ok] at h1
    obtain ⟨_, _, hi, -⟩ := charge_ok h1
    simp [Composed.apply, reachable_rootAdmitted h hi, ha]

/-! ## The stops -/

variable {c : Cpu} {d : SchedulerDispatch} {now : UInt64}

/-- A dispatch is to stop exactly when it is due. -/
private theorem mustStop_iff : c.mustStop d now = true ↔ Due c d now := by
  simp [Cpu.mustStop, Due]

/-- The end of a dispatch succeeds exactly when the composed layer takes its
charge; the CPU after it has the ledger after the charge, no dispatch and a
clear flag. -/
theorem endDispatch_ok {c' : Cpu} :
    c.endDispatch d now = .ok c' ↔
      c.ledger.account (.charge d.thread d.owner d.start now) = .ok c'.ledger ∧
        c'.current = none ∧ c'.reschedule = false := by
  obtain ⟨l', cur, res⟩ := c'
  unfold Cpu.endDispatch
  cases c.ledger.account (.charge d.thread d.owner d.start now) with
  | ok l =>
    simp only [Except.ok.injEq, Cpu.mk.injEq]
    exact and_congr Iff.rfl (and_congr eq_comm eq_comm)
  | error e => simp

/-- A stop of a CPU that runs the dispatch `d`, `preempt` only when `d` is
due, is the end of `d`. -/
theorem stop_running (hc : c.current = some d) {k : Stop} (hk : k = .preempt → Due c d now) :
    c.stop k now = c.endDispatch d now := by
  cases k with
  | preempt => simp [Cpu.stop, Cpu.preempt, hc, mustStop_iff.2 (hk rfl)]
  | yieldNow => simp [Cpu.stop, Cpu.yieldNow, hc]
  | block => simp [Cpu.stop, Cpu.block, hc]

/-- A stop without a dispatch gives `InvalidState`. -/
theorem stop_idle (hc : c.current = none) (k : Stop) : c.stop k now = .error .invalidState := by
  cases k <;> simp [Cpu.stop, Cpu.preempt, Cpu.yieldNow, Cpu.block, hc]

/-- `preempt` of a dispatch that is not due gives `InvalidState`. -/
theorem preempt_notDue (hc : c.current = some d) (hd : ¬ Due c d now) :
    c.stop .preempt now = .error .invalidState := by
  simp [Cpu.stop, Cpu.preempt, hc, mustStop_iff, hd]

/-! ## The return -/

/-- A return with no dispatch changes nothing. -/
theorem stopOrContinue_idle (hc : c.current = none) : c.stopOrContinue now = .ok c := by
  simp [Cpu.stopOrContinue, hc]

/-- A return stops a dispatch that is due as `preempt` does. -/
theorem stopOrContinue_due (hc : c.current = some d) (hd : Due c d now) :
    c.stopOrContinue now = c.stop .preempt now := by
  simp [Cpu.stopOrContinue, Cpu.stop, hc, mustStop_iff.2 hd]

/-- A return with a dispatch that is not due changes nothing. -/
theorem stopOrContinue_notDue (hc : c.current = some d) (hd : ¬ Due c d now) :
    c.stopOrContinue now = .ok c := by
  simp [Cpu.stopOrContinue, hc, mustStop_iff, hd]

end Krepi.Proofs.Dispatch
