module

public import Krepi.Statements.Waits.Records
public import Krepi.Statements.Waits.Release
public import Krepi.Proofs.Waits.Refinement.BlocksLemmas
public import Krepi.Proofs.Waits.Refinement.SmallLemmas
import Krepi.Proofs.Waits.Refinement.EntrySpecLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Waits: the entries that end the wait of a thread

`complete`, `source_ready` and `cancel`, each in the form of its statement. An entry has first an
equation of its code on every path, over the view that the copies read (`complete_code_eq` and the
like), whether or not the buffer takes the keys. The end of the wait in it is `end_wait`, which
`end_wait_spec` relates to `State.endWait`; the pause that `cancel` ends is `put_record_spec`.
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
  {ws : objects.WriteSet}

/-! ## Complete -/

/-- `complete` on every path: the wait is pending with the generation and ends, or nothing is
written. -/
theorem complete_code_eq (h : WaitsShaped wc) (r : objects.ObjectRef) (g : U64)
    (o : waits.Outcome) : waits.complete w wc t ws r g o = (do
      let y ← objects.table.ObjectTable.resolve t r .Thread
      match y with
      | .Err e => ok (.Err (refusal e), wc, t, putBack t, ws)
      | .Ok _ =>
        let x := (viewOf w wc).waitOf r
        if (waitKindOf x.kind != .none && word64 x.generation == word64 g) = true then do
          let (y, wc', ws') ← waits.end_wait w wc t ws x (endingOf (viewOf w wc) x o)
          ok (.Ok y, wc', t, putBack t, ws')
        else ok (.Ok none, wc, t, putBack t, ws)) := by
  unfold waits.complete
  refine congrArg (Aeneas.Std.bind _) (funext fun y => ?_)
  cases y with
  | Err e => simp only [resolution_eq, mapResult, branch_err, from_residual_err, bind_ok]; rfl
  | Ok _ =>
    have hp : (isWait ((viewOf w wc).waitOf r).kind &&
        decide (((viewOf w wc).waitOf r).generation = g)) =
        (waitKindOf ((viewOf w wc).waitOf r).kind != .none &&
          word64 ((viewOf w wc).waitOf r).generation == word64 g) := by
      rw [word64_beq]
      cases ((viewOf w wc).waitOf r).kind <;> rfl
    simp only [resolution_eq, mapResult, branch_ok, bind_ok, wait_of_eq h, is_pending_eq, hp,
      ending_eq h]
    rfl

theorem complete_refines : Complete := by
  intro hU w wc t ws B s thread g outcome x i keys h hL ho hw hs hn hR
  rw [complete_code_eq h.shaped]
  rcases resolved_thread h hL thread with ⟨e, hx, hr⟩ | ⟨y, hx, hr, hp⟩
  · rw [hx, bind_ok, complete_refused hr]
    exact spec_of_eq (a := (.Err (refusal e), wc, t, _, ws)) rfl
      ⟨tableKept_refl t, rfl, rfl, rfl⟩
  have hS := shows_of_repr h
  have hv := hS.waitOf hp
  have h1 : waitKindOf ((viewOf w wc).waitOf thread).kind = (s.waitAt thread.slot.val).kind :=
    congrArg WaitRecord.kind hv
  have h2 : word64 ((viewOf w wc).waitOf thread).generation =
    (s.waitAt thread.slot.val).generation := congrArg WaitRecord.generation hv
  rw [hx, bind_ok, complete_at hr]
  dsimp only
  rw [h1, h2]
  change (if s.pending thread.slot.val (word64 g) = true then _ else _) ⦃ _ ⦄
  by_cases hk : s.pending thread.slot.val (word64 g) = true
  · have hK : keys = (s.endKeys thread.slot.val).map itemKey :=
      congrArg (List.map itemKey) (completeKeys_of hr hk)
    clear_value keys; subst hK
    have hk' : (s.waitAt thread.slot.val).kind ≠ .none := by
      simp only [State.pending, Bool.and_eq_true, bne_iff_ne] at hk; exact hk.1
    obtain ⟨he, hy⟩ := hS.ending hn hk' ho
    have hx' := hS.waitOf_waiting hp hk'
    rw [← hx'] at he hy
    obtain ⟨⟨_, wc', ws'⟩, hs, rfl, hW, hc⟩ :=
      spec_iff.1 (end_wait_spec hU h hw (holds_iff.1 hs).1 hn hk' hx' he hR)
    simp only [i, hk, ↓reduceIte, hs, bind_ok, uncurry_apply_pair]
    refine spec_of_eq (a := (.Ok _, _, t, _, ws')) rfl ⟨tableKept_refl t, ?_, hW, hc⟩
    rw [hy]
    cases x.wakes with
    | true => exact congrArg some (congrArg refOf (hx' ▸ present_inj (hS.waiting hk').1 hp))
    | false => rfl
  · simp only [i, hk]
    exact spec_of_eq (a := (.Ok none, wc, t, _, ws)) rfl ⟨tableKept_refl t, rfl, rfl, rfl, rfl⟩

/-! ## A call on a registered endpoint -/

/-- `source_ready` on every path: the thread waits on its wait set with the endpoint at a position
and its wait ends, or nothing is written. -/
theorem source_ready_code_eq (h : WaitsShaped wc) (ep r : objects.ObjectRef) :
    waits.source_ready w wc t ws ep r = (do
      let y ← objects.table.ObjectTable.resolve t r .Thread
      match y with
      | .Err e => ok (.Err (refusal e), wc, t, putBack t, ws)
      | .Ok _ =>
        let x := (viewOf w wc).waitOf r
        match (viewOf w wc).waitsOn x .Endpoint ep with
        | none => ok (.Ok none, wc, t, putBack t, ws)
        | some p => do
          let (y, wc', ws') ← waits.end_wait w wc t ws x
            (reportedEnd (viewOf w wc) r (oneMark p) noMarks)
          ok (.Ok y, wc', t, putBack t, ws')) := by
  unfold waits.source_ready
  refine congrArg (Aeneas.Std.bind _) (funext fun y => ?_)
  cases y with
  | Err e => simp only [resolution_eq, mapResult, branch_err, from_residual_err, bind_ok]; rfl
  | Ok _ =>
    simp only [resolution_eq, mapResult, branch_ok, bind_ok, wait_of_eq h, waits_on_eq h]
    cases hp : (viewOf w wc).waitsOn ((viewOf w wc).waitOf r) .Endpoint ep with
    | none => rfl
    | some p =>
      have hq : p < 4 := by
        unfold View.waitsOn at hp
        split at hp <;> first | exact (positionOf_some hp).1 | cases hp
      have hv : (scalarOf .Usize p).val = p := CopiesLemmas.place_val (by omega)
      simp only [Option.map_some, single_eq (show scalarOf .Usize p < 4#usize from
        (hv.symm ▸ hq : (scalarOf .Usize p).val < 4)), hv, bind_ok, waits_no_position_eq,
        reported_eq h]
      rfl

theorem source_ready_refines : SourceReady := by
  intro hU w wc t ws B s ep thread i keys h hL hw hs hn hR
  rw [source_ready_code_eq h.shaped]
  rcases resolved_thread h hL thread with ⟨e, hx, hr⟩ | ⟨y, hx, hr, hp⟩
  · rw [hx, bind_ok, sourceReady_refused hr]
    exact spec_of_eq (a := (.Err (refusal e), wc, t, _, ws)) rfl
      ⟨tableKept_refl t, rfl, rfl, rfl⟩
  have hS := shows_of_repr h
  have h1 : waitKindOf ((viewOf w wc).waitOf thread).kind = (s.waitAt thread.slot.val).kind :=
    congrArg WaitRecord.kind (hS.waitOf hp)
  have hq : (viewOf w wc).waitsOn ((viewOf w wc).waitOf thread) .Endpoint ep =
      s.waitsOnEndpoint thread.slot.val (refOf ep) := by
    rw [View.waitsOn, State.waitsOnEndpoint, ← h1, onSet_waitKindOf]
    split
    · next hk =>
      rw [(waitOf_own (fun e => by rw [e] at hk; cases hk)).2, hS.positionOf hp]; rfl
    · rfl
  rw [hx, bind_ok, sourceReady_eq hr]
  dsimp only [i]
  rw [hq]
  cases hk : s.waitsOnEndpoint thread.slot.val (refOf ep) with
  | none =>
    exact spec_of_eq (a := (.Ok none, wc, t, _, ws)) rfl ⟨tableKept_refl t, rfl, rfl, rfl, rfl⟩
  | some p =>
    have hK : keys = (s.endKeys thread.slot.val).map itemKey :=
      congrArg (List.map itemKey) (sourceReadyKeys_of hr hk)
    clear_value keys; subst hK
    obtain ⟨hk1, hp4, -⟩ := waitsOnEndpoint_some hk
    have hk' : (s.waitAt thread.slot.val).kind ≠ .none := by rw [hk1]; nofun
    have hx' := hS.waitOf_waiting hp hk'
    have ht : ((viewOf w wc).wait thread.slot.val).wait.thread = thread :=
      present_inj (hS.waiting hk').1 hp
    have he := hS.reported hn hk1 (mem_oneMark hp4) (gone := []) (c := noMarks) fun _ => Iff.rfl
    rw [ht] at he
    obtain ⟨⟨_, wc', ws'⟩, hs, rfl, hW, hc⟩ :=
      spec_iff.1 (end_wait_spec hU h hw (holds_iff.1 hs).1 hn hk' hx' he hR)
    simp only [hs, bind_ok, uncurry_apply_pair]
    exact spec_of_eq (a := (.Ok _, _, t, _, ws')) rfl
      ⟨tableKept_refl t, congrArg (fun r => some (refOf r)) (hx' ▸ ht), hW,
        match wc'.completion, hc with | none, hc => hc.elim | some d, hc => ⟨d, rfl, hc⟩⟩

/-! ## Cancel -/

/-- `cancel` on every path: a wait on a notification, on the wait set or a sleep ends, a wait of the
IPC component stays, and without a wait a pause ends. -/
theorem cancel_code_eq (h : WaitsShaped wc) (r : objects.ObjectRef) :
    waits.cancel w wc t ws r = (do
      let y ← objects.table.ObjectTable.resolve t r .Thread
      match y with
      | .Err e => ok (.Err (refusal e), wc, t, putBack t, ws)
      | .Ok _ =>
        let x := (viewOf w wc).waitOf r
        match waitKindOf x.kind with
        | .call => ok (.Ok (), wc, t, putBack t, ws)
        | .receive => ok (.Ok (), wc, t, putBack t, ws)
        | .none =>
          if (x.pause.map entryRefOf).isSome = true then do
            let (_, ws') ← objects.write_set.WriteSet.stage ws t (.Slot .Thread r.slot)
            ok (.Ok (), putWait w wc { x with pause := none }, t, putBack t, ws')
          else ok (.Ok (), wc, t, putBack t, ws)
        | _ => do
          let (_, wc', ws') ← waits.end_wait w wc t ws x ⟨none, none, noMarks⟩
          ok (.Ok (), wc', t, putBack t, ws')) := by
  unfold waits.cancel
  refine congrArg (Aeneas.Std.bind _) (funext fun y => ?_)
  cases y with
  | Err e => simp only [resolution_eq, mapResult, branch_err, from_residual_err, bind_ok]; rfl
  | Ok _ =>
    simp only [resolution_eq, mapResult, branch_ok, bind_ok, wait_of_eq h, is_paused_eq,
      ending_eq h, slot_key_eq, clear_pause_eq h, Option.isSome_map]
    cases ((viewOf w wc).waitOf r).kind <;> rfl

theorem cancel_refines : Cancel := by
  intro hU w wc t ws B s thread i keys h hL hw hs hn hR
  rw [cancel_code_eq h.shaped]
  rcases resolved_thread h hL thread with ⟨e, hx, hr⟩ | ⟨y, hx, hr, hp⟩
  · rw [hx, bind_ok, cancel_refused hr]
    exact spec_of_eq (a := (.Err (refusal e), wc, t, _, ws)) rfl
      ⟨tableKept_refl t, rfl, rfl, rfl⟩
  have hS := shows_of_repr h
  have hv := hS.waitOf hp
  have h1 : waitKindOf ((viewOf w wc).waitOf thread).kind = (s.waitAt thread.slot.val).kind :=
    congrArg WaitRecord.kind hv
  have h2 : ((viewOf w wc).waitOf thread).pause.map entryRefOf =
    (s.waitAt thread.slot.val).pause := congrArg WaitRecord.pause hv
  have hK : keys = _ := congrArg (List.map itemKey) (cancelKeys_eq hr)
  clear_value keys; subst hK
  rw [hx, bind_ok, cancel_eq hr]
  dsimp only [i]
  rw [h1, h2]
  have keep : ∀ {k : List Krepi.Spec.Objects.Key}, k = [] →
      Wrote w wc wc t ws ws s s k ∧ wc.completion = wc.completion ∧
        (k = [] → s = s ∧ Same wc wc ws ws) := by
    rintro k rfl; exact ⟨Wrote.refl h, rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
  cases hk : (s.waitAt thread.slot.val).kind with
  | call | receive =>
    exact spec_of_eq (a := (.Ok (), wc, t, _, ws)) rfl ⟨tableKept_refl t, keep rfl⟩
  | none =>
    by_cases hq : (s.waitAt thread.slot.val).pause.isSome = true
    · simp only [hk, hq, ↓reduceIte] at hR ⊢
      obtain ⟨⟨_, ws'⟩, hs, hW, hc⟩ := spec_iff.1 (put_record_spec hU h hp
        (fun e => by rw [e] at hq; cases hq) hR
        (g := fun x => { x with pause := none }) (f := fun w => { w with pause := none })
        (fun _ => rfl) (fun _ _ _ => rfl) fun _ hq => hq)
      rw [hs]
      exact spec_of_eq (a := (.Ok (), _, t, _, ws')) (bind_ok _ _)
        ⟨tableKept_refl t, hW, hc, nofun⟩
    · simp only [hq]
      exact spec_of_eq (a := (.Ok (), wc, t, _, ws)) rfl ⟨tableKept_refl t, keep rfl⟩
  | notification | waitSet | sleep =>
    have hk' : (s.waitAt thread.slot.val).kind ≠ .none := by rw [hk]; nofun
    rw [hk] at hR
    obtain ⟨⟨_, wc', ws'⟩, hs, -, hW, hc⟩ := spec_iff.1 (end_wait_spec (o := none) (p := none)
      (e := ⟨none, none, noMarks⟩) (gone := []) hU h hw (holds_iff.1 hs).1 hn hk'
      (hS.waitOf_waiting hp hk') ⟨trivial, rfl, fun _ => Iff.rfl⟩ hR)
    dsimp only; rw [hs]
    exact spec_of_eq (a := (.Ok (), wc', t, _, ws')) (bind_ok _ _) ⟨tableKept_refl t, hW,
      match wc'.completion, hc with | none, _ => rfl | some _, hc => hc.elim, nofun⟩

end Krepi.Proofs.Waits.Refinement.EntryLemmas
