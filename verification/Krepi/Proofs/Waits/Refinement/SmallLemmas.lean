module

public import Krepi.Statements.Waits.Records
public import Krepi.Statements.Waits.Release
public import Krepi.Statements.Waits.Deadlines
public import Krepi.Proofs.Waits.Refinement.WroteLemmas
public import Krepi.Proofs.Waits.Refinement.ResolvedLemmas
import Krepi.Proofs.Waits.Refinement.ShowsWritesLemmas
import Krepi.Proofs.Waits.Refinement.EntrySpecLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Waits: the entries that write one record or none

`deliver`, `unpause` and `first_deadline`, each in the form of its statement. An entry has first an
equation of its code on every path, over the view that the copies read (`deliver_code_eq` and the
like), whether or not the buffer takes the key. The two that write change the record of a present
thread under the key of its slot, which `put_record_spec` relates to `State.modifyWait`.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Waits
open Krepi.Spec.Objects (WriteSet)
open Krepi.Spec.Waits
open Krepi.Statements Krepi.Statements.Waits
open Krepi.Statements.Waits.Objects (refOf)
open Krepi.Statements.Waits.Caps (entryRefOf)
open Krepi.Proofs.Objects.Refinement (spec_iff spec_of_eq)
open Krepi.Proofs.Waits.WaitStateLemmas Krepi.Proofs.Waits.WaitQueueLemmas
open Krepi.Proofs.Waits.Refinement.CodeLemmas Krepi.Proofs.Waits.Refinement.ObjectsLemmas
open Krepi.Proofs.Waits.Refinement.ShowsLemmas Krepi.Proofs.Waits.Refinement.SpecLemmas
open Krepi.Proofs.Waits.Refinement.ViewLemmas

namespace Krepi.Proofs.Waits.Refinement.EntryLemmas

variable {w : waits.Waits} {wc : waits.WaitCopies} {t : objects.ObjectTable}
  {ws : objects.WriteSet} {B : WriteSet} {s : State} {r : objects.ObjectRef}

/-! ## One record -/

/-- The copies after the write of the wait `x` into the record of its thread. -/
abbrev putWait (w : waits.Waits) (wc : waits.WaitCopies) (x : waits.Wait) : waits.WaitCopies :=
  (copies w).put wc x.thread.slot { (viewOf w wc).wait x.thread.slot.val with wait := x }

/-- The key of a present thread is staged and its record, which is not that of a new thread, is
changed by `g`: the state is changed by `f`. -/
theorem put_record_spec (hU : Usize64) (h : StateRepr w wc t ws B s)
    (hr : Present s.table .thread r.slot.val r) (hn : s.waitAt r.slot.val ≠ .fresh)
    (hR : Room B [T r.slot.val] 0) {g : waits.Wait → waits.Wait} {f : WaitRecord → WaitRecord}
    (hg : ∀ x, (g x).thread = x.thread)
    (hv : ∀ x q, Packed x → waitVal ⟨g x, q⟩ = f (waitVal ⟨x, q⟩))
    (hp : ∀ x, Packed x → Packed (g x)) :
    objects.write_set.WriteSet.stage ws t (.Slot .Thread r.slot) ⦃ _ ws' =>
      Wrote w wc (putWait w wc (g ((viewOf w wc).waitOf r))) t ws ws' s
        (s.modifyWait r.slot.val f) [T r.slot.val] ∧
      (putWait w wc (g ((viewOf w wc).waitOf r))).completion = wc.completion ⦄ := by
  have hS := shows_of_repr h
  obtain ⟨h1, h2, h3⟩ := hS.recorded hn
  have he : (viewOf w wc).waitOf r = ((viewOf w wc).wait r.slot.val).wait := by
    simp only [View.waitOf, present_inj h1 hr, ↓reduceIte]
  have hi : (g ((viewOf w wc).wait r.slot.val).wait).thread = r := (hg _).trans (present_inj h1 hr)
  rw [he]
  refine spec_mono (stage_staged_spec (k := T r.slot.val) h.buffer_eq rfl rfl hU)
    fun ⟨_, ws'⟩ hs => ⟨?_, ?_⟩
  · unfold putWait
    rw [hi]
    exact wrote_of_shows h (hS.putRecord (f := f) (by rw [hi]; exact hr)
      ((hv _ _ h3).trans (congrArg f h2)) (hp _ h3)) hs
      ((beside_staged h hs).put _ (staged_held hR _ List.mem_cons_self)) hR fun _ => Iff.rfl
  · unfold putWait
    rw [copies_put]
    split <;> rfl

/-! ## Deliver -/

/-- `deliver` on every path: the wait is a call and keeps the first of its entries, or nothing is
written. -/
theorem deliver_code_eq (h : WaitsShaped wc) (r : objects.ObjectRef) :
    waits.deliver w wc t ws r = (do
      let o ← objects.table.ObjectTable.resolve t r .Thread
      match o with
      | .Err e => ok (.Err (refusal e), wc, t, putBack t, ws)
      | .Ok _ =>
        let x := (viewOf w wc).waitOf r
        if waitKindOf x.kind = .call then do
          let (_, ws') ← objects.write_set.WriteSet.stage ws t (.Slot .Thread r.slot)
          ok (.Ok (), putWait w wc { x with
            entries := Std.Array.make 2#usize [x.entries.val.getD 0 none, none] },
            t, putBack t, ws')
        else ok (.Err .InvalidState, wc, t, putBack t, ws)) := by
  unfold waits.deliver
  refine congrArg (Aeneas.Std.bind _) (funext fun o => ?_)
  cases o with
  | Err e => simp only [resolution_eq, mapResult, branch_err, from_residual_err, bind_ok]; rfl
  | Ok _ =>
    simp only [resolution_eq, mapResult, branch_ok, bind_ok, wait_of_eq h, check_call_eq,
      slot_key_eq, drop_transfer_eq h]
    cases hk : ((viewOf w wc).waitOf r).kind <;> simp only [waitKindOf, reduceCtorEq, ↓reduceIte,
      branch_ok, branch_err, from_residual_err, bind_ok] <;> rfl

/-- The entries of a call without that of its transfer. -/
theorem take_packed {α β : Type} (f : α → β) : ∀ {l : List (Option α)}, l.length = 2 →
    (l.getD 0 none = none → l.getD 1 none = none) →
    [l.getD 0 none, none].filterMap (·.map f) = (l.filterMap (·.map f)).take 1
  | [none, _], _, h => by cases h rfl; rfl
  | [some _, none], _, _ => rfl
  | [some _, some _], _, _ => rfl

theorem deliver_refines : Deliver := by
  intro hU w wc t ws B s thread keys h hL hR
  rw [deliver_code_eq h.shaped]
  rcases resolved_thread h hL thread with ⟨e, hx, hr⟩ | ⟨x, hx, hr, hp⟩
  · rw [hx, bind_ok, deliver_refused hr]
    exact spec_of_eq (a := (.Err (refusal e), wc, t, _, ws)) rfl
      ⟨tableKept_refl t, rfl, rfl, rfl⟩
  have hv : waitKindOf ((viewOf w wc).waitOf thread).kind = (s.waitAt thread.slot.val).kind :=
    congrArg WaitRecord.kind ((shows_of_repr h).waitOf hp)
  rw [hx, deliver_eq hr, bind_ok]
  dsimp only
  rw [hv]
  by_cases hk : (s.waitAt thread.slot.val).kind = .call
  · have hK : keys = [T thread.slot.val] := congrArg (List.map itemKey) (deliverKeys_of hr hk)
    clear_value keys
    subst hK
    obtain ⟨⟨_, ws'⟩, hs, hW, hc⟩ := spec_iff.1 (put_record_spec hU h hp
      (fun e => by rw [e] at hk; cases hk) hR
      (g := fun x => { x with entries := Std.Array.make 2#usize [x.entries.val.getD 0 none, none] })
      (f := fun w => { w with entries := w.entries.take 1 }) (fun _ => rfl)
      (fun x q hq => congrArg (fun l => { waitVal ⟨x, q⟩ with entries := l })
        (take_packed entryRefOf x.entries.property hq)) fun _ _ _ => rfl)
    simp only [hk, ↓reduceIte, hs, bind_ok, uncurry_apply_pair]
    exact spec_of_eq (a := (.Ok (), _, t, _, ws')) rfl ⟨tableKept_refl t, hW, hc⟩
  · simp only [hk, ↓reduceIte]
    exact spec_of_eq (a := (.Err .InvalidState, wc, t, _, ws)) rfl
      ⟨tableKept_refl t, rfl, rfl, rfl⟩

/-! ## Unpause -/

/-- `unpause` on every path: the pause names the entry and ends, or nothing is written. -/
theorem unpause_code_eq (h : WaitsShaped wc) (r : objects.ObjectRef) (e : capabilities.EntryRef) :
    waits.unpause w wc t ws r e = (do
      let o ← objects.table.ObjectTable.resolve t r .Thread
      match o with
      | .Err y => ok (.Err (refusal y), wc, t, putBack t, ws)
      | .Ok _ =>
        let x := (viewOf w wc).waitOf r
        if x.pause.map entryRefOf = some (entryRefOf e) then do
          let (_, ws') ← objects.write_set.WriteSet.stage ws t (.Slot .Thread r.slot)
          ok (.Ok (some r), putWait w wc { x with pause := none }, t, putBack t, ws')
        else ok (.Ok none, wc, t, putBack t, ws)) := by
  unfold waits.unpause
  refine congrArg (Aeneas.Std.bind _) (funext fun o => ?_)
  cases o with
  | Err e => simp only [resolution_eq, mapResult, branch_err, from_residual_err, bind_ok]; rfl
  | Ok _ =>
    have hp : (((viewOf w wc).waitOf r).pause.any fun p => decide (entryRefOf p = entryRefOf e)) =
        decide (((viewOf w wc).waitOf r).pause.map entryRefOf = some (entryRefOf e)) := by
      cases ((viewOf w wc).waitOf r).pause <;> simp
    simp only [resolution_eq, mapResult, branch_ok, bind_ok, wait_of_eq h, is_paused_by_eq, hp,
      slot_key_eq, clear_pause_eq h, decide_eq_true_eq]
    rfl

theorem unpause_refines : Unpause := by
  intro hU w wc t ws B s thread entry i keys h hL hR
  rw [unpause_code_eq h.shaped]
  rcases resolved_thread h hL thread with ⟨e, hx, hr⟩ | ⟨x, hx, hr, hp⟩
  · rw [hx, bind_ok, unpause_refused hr]
    exact spec_of_eq (a := (.Err (refusal e), wc, t, _, ws)) rfl
      ⟨tableKept_refl t, rfl, rfl, rfl⟩
  have hv : ((viewOf w wc).waitOf thread).pause.map entryRefOf =
    (s.waitAt thread.slot.val).pause := congrArg WaitRecord.pause ((shows_of_repr h).waitOf hp)
  rw [hx, unpause_eq hr, bind_ok]
  dsimp only
  rw [hv]
  by_cases hk : (s.waitAt thread.slot.val).pause = some (entryRefOf entry)
  · have hK : keys = [T thread.slot.val] := congrArg (List.map itemKey) (unpauseKeys_of hr hk)
    clear_value keys
    subst hK
    obtain ⟨⟨_, ws'⟩, hs, hW, hc⟩ := spec_iff.1 (put_record_spec hU h hp
      (fun e => by rw [e] at hk; cases hk) hR
      (g := fun x => { x with pause := none }) (f := fun w => { w with pause := none })
      (fun _ => rfl) (fun _ _ _ => rfl) fun _ hq => hq)
    simp only [i, hk, ↓reduceIte, hs, bind_ok, uncurry_apply_pair]
    exact spec_of_eq (a := (.Ok (some thread), _, t, _, ws')) rfl
      ⟨tableKept_refl t, rfl, hW, hc⟩
  · simp only [i, hk, ↓reduceIte]
    exact spec_of_eq (a := (.Ok none, wc, t, _, ws)) rfl
      ⟨tableKept_refl t, rfl, rfl, rfl, rfl⟩

/-! ## The first deadline -/

/-- `first_deadline`: the first thread of the table with the fields of its record. -/
theorem first_deadline_code_eq (h : WaitsShaped wc) : waits.first_deadline w wc =
    ok ((viewOf w wc).ends.first.map fun j =>
      let x := ((viewOf w wc).wait j.val).wait
      ⟨x.thread, x.generation, x.deadline, x.kind⟩) := by
  rw [waits.first_deadline, ends_eq, bind_ok, uncurry_apply_pair]
  cases (viewOf w wc).ends.first with
  | none => rfl
  | some j => dsimp only; rw [wait_at_eq h, bind_ok]; rfl

theorem first_deadline_refines : FirstDeadline := by
  intro _ w wc t ws B s h hw hs
  have hS := shows_of_repr h
  have he : (viewOf w wc).ends.first.map (·.val) = s.deadlines.first :=
    congrArg Ends.first hS.deadlines
  refine spec_of_eq (first_deadline_code_eq h.shaped) ?_
  unfold State.firstDeadline
  rw [← he]
  cases hj : (viewOf w wc).ends.first with
  | none => rfl
  | some j =>
    rw [hj] at he
    obtain ⟨hp, hv, -⟩ := hS.waiting (kind_of_mem_queuesOf
      ((first_of_settled hw (holds_iff.1 hs).1 .deadlines).2 j.val he.symm))
    simp only [Option.map_some, ← hv]
    exact congrArg (fun x => some (Expiry.mk x _ _ _)) hp.1

end Krepi.Proofs.Waits.Refinement.EntryLemmas
