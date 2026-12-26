module

public import Krepi.Statements.Waits.Records
public import Krepi.Statements.Waits.Deadlines
public import Krepi.Proofs.Waits.Refinement.BlocksLemmas
public import Krepi.Proofs.Waits.Refinement.ResolvedLemmas
import Krepi.Proofs.Waits.Refinement.EntrySpecLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Waits: the entries that only begin a wait

`begin` and `sleep`, each in the form of its statement. An entry has first an equation of its code
on every path, over the view that the copies read (`begin_code_eq`, `sleep_code_eq`): a refusal
and the return of a time that has passed write nothing, and otherwise `start_wait` runs. The
refinement then takes the state from `start_wait_spec`.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Waits
open Krepi.Spec.Objects (WriteSet)
open Krepi.Spec.Waits
open Krepi.Statements Krepi.Statements.Waits
open Krepi.Statements.Waits.Objects (refOf)
open Krepi.Statements.Waits.Caps (entryRefOf)
open Krepi.Proofs.Objects.Refinement (spec_iff word64_toNat)
open Krepi.Proofs.Waits.WaitQueueLemmas
open Krepi.Proofs.Waits.Refinement.CodeLemmas Krepi.Proofs.Waits.Refinement.ObjectsLemmas
open Krepi.Proofs.Waits.Refinement.ShowsLemmas Krepi.Proofs.Waits.Refinement.SpecLemmas
open Krepi.Proofs.Waits.Refinement.ViewLemmas

namespace Krepi.Proofs.Waits.Refinement.EntryLemmas

variable {w : waits.Waits} {wc : waits.WaitCopies} {t : objects.ObjectTable}
  {ws : objects.WriteSet}

/-! ## Begin -/

/-- The reasons of the code in the words of the specification. -/
theorem startError_eq (x : waits.Wait) (d n : U64) : startError x d n =
    if waitKindOf x.kind != .none || (x.pause.map entryRefOf).isSome ||
        passed (word64 d) (word64 n) then some .InvalidState
    else if (word64 x.generation).toNat = GENERATION_LIMIT then some .GenerationExhausted
    else none := by
  have h1 : isWait x.kind = (waitKindOf x.kind != .none) := by cases x.kind <;> rfl
  have h2 : passedIn d n = passed (word64 d) (word64 n) := by
    simp only [passedIn, passed, bne, word64_beq_zero, word64_toNat, ne_eq, decide_not]
    rfl
  rw [startError, h1, h2, Option.isSome_map, word64_toNat]
  rfl

/-- `begin` on every path: a reference that does not resolve and a check that fails give their error
and nothing is written; otherwise the wait begins, for one entry or two. -/
theorem begin_code_eq (h : WaitsShaped wc) (r : objects.ObjectRef) (k : waits.IpcWait)
    (ep : objects.ObjectRef) (e : capabilities.EntryRef) (x : Option capabilities.EntryRef)
    (d n : U64) : waits.begin w wc t ws r k ep e x d n = (do
      let y ← objects.table.ObjectTable.resolve t r .Thread
      match y with
      | .Err z => ok (.Err (refusal z), wc, t, putBack t, ws)
      | .Ok _ =>
        match startError ((viewOf w wc).waitOf r) d n with
        | some y => ok (.Err y, wc, t, putBack t, ws)
        | none => do
          let (wc', ws') ← waits.start_wait w wc t ws r (ipcKindOf k) (some ep)
            (Std.Array.make 2#usize [some e, x]) d
          ok (.Ok (), wc', t, putBack t, ws')) := by
  unfold waits.begin
  refine congrArg (Aeneas.Std.bind _) (funext fun y => ?_)
  cases y with
  | Err e => simp only [resolution_eq, mapResult, branch_err, from_residual_err, bind_ok]; rfl
  | Ok _ =>
    simp only [resolution_eq, mapResult, branch_ok, bind_ok, wait_of_eq h, check_start_eq,
      kind_of_eq]
    cases startError ((viewOf w wc).waitOf r) d n with
    | none => simp only [okUnless, branch_ok, bind_ok]; rfl
    | some e => simp only [okUnless, branch_err, from_residual_err, bind_ok]; rfl

theorem begin_refines : Begin := by
  intro hU w wc t ws B s thread kind ep entry x d now k keys h hL hw hs hR
  rw [begin_code_eq h.shaped]
  rcases resolved_thread h hL thread with ⟨e, hx, hr⟩ | ⟨y, hx, hr, hp⟩ <;> rw [hx, bind_ok]
  · rw [begin_refused hr]
    exact (spec_ok _).2 ⟨tableKept_refl t, rfl, rfl, rfl⟩
  have hv := (shows_of_repr h).waitOf hp
  have h1 : waitKindOf ((viewOf w wc).waitOf thread).kind = (s.waitAt thread.slot.val).kind :=
    congrArg WaitRecord.kind hv
  have h2 : ((viewOf w wc).waitOf thread).pause.map entryRefOf =
    (s.waitAt thread.slot.val).pause := congrArg WaitRecord.pause hv
  have h3 : word64 ((viewOf w wc).waitOf thread).generation =
    (s.waitAt thread.slot.val).generation := congrArg WaitRecord.generation hv
  have hb := begin_eq (k := k) (ep := refOf ep) (e := entryRefOf entry)
    (x := x.map entryRefOf) (d := word64 d) (now := word64 now) hr
  dsimp only
  rw [startError_eq, h1, h2, h3]
  split at hb <;> (try split at hb) <;> rw [hb]
  · next hc =>
    simp only [hc, ↓reduceIte]; exact (spec_ok _).2 ⟨tableKept_refl t, rfl, rfl, rfl⟩
  · next hc hg =>
    simp only [hc, hg, ↓reduceIte]; exact (spec_ok _).2 ⟨tableKept_refl t, rfl, rfl, rfl⟩
  · next hc hg =>
    have hK : keys = (s.startKeys thread.slot.val (word64 d)).map itemKey :=
      congrArg (List.map itemKey) (beginKeys_of hr hb)
    clear_value keys
    subst hK
    simp only [hc, hg, ↓reduceIte]
    simp only [Bool.or_eq_true, not_or, bne_iff_ne, ne_eq, Decidable.not_not] at hc
    obtain ⟨⟨wc', ws'⟩, hs, hW, hc⟩ := spec_iff.1 (start_wait_spec hU h hw (holds_iff.1 hs).1 hp
      hc.1.1 hg (k := ipcKindOf kind) (k' := k.kind) (by cases kind <;> rfl)
      (by cases kind <;> nofun) (src := some ep) (es := Std.Array.make 2#usize [some entry, x])
      (l := entryRefOf entry :: (x.map entryRefOf).toList) (by cases x <;> rfl)
      (by exact fun h => nomatch h) hR)
    simp only [Bool.false_eq_true, ↓reduceIte, hs, bind_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨tableKept_refl t, hW, hc⟩

/-! ## Sleep -/

/-- `sleep` on every path: a time that has passed gives success at once and the last generation an
error, with nothing written; otherwise the wait begins, without a source and without an entry. -/
theorem sleep_code_eq (h : WaitsShaped wc) (p : waits.Party) (d n : U64) :
    waits.sleep w wc t ws p d n = (do
      if (word64 d).toNat ≤ (word64 n).toNat then
        ok (.Ok (.Results (.Success (Std.Array.repeat 5#usize 0#u64))), wc, t, putBack t, ws)
      else if (word64 ((viewOf w wc).waitOf p.thread).generation).toNat = GENERATION_LIMIT then
        ok (.Err .GenerationExhausted, wc, t, putBack t, ws)
      else do
        let (wc', ws') ← waits.start_wait w wc t ws p.thread .Sleep none
          (Std.Array.make 2#usize [none, none]) d
        ok (.Ok .Blocked, wc', t, putBack t, ws')) := by
  unfold waits.sleep
  simp only [word64_toNat]
  by_cases hd : d ≤ n
  · rw [ite_eq_left hd, ite_eq_left (show d.val ≤ n.val from hd)]
    rfl
  rw [ite_eq_right hd, ite_eq_right (show ¬d.val ≤ n.val from hd), wait_of_eq h, bind_ok,
    check_generation_eq, bind_ok]
  by_cases hg : ((viewOf w wc).waitOf p.thread).generation.val = 2 ^ 64 - 1
  · rw [ite_eq_left hg, ite_eq_left (show _ = GENERATION_LIMIT from hg)]
    simp only [branch_err, from_residual_err, bind_ok]
    rfl
  · rw [ite_eq_right hg, ite_eq_right (show ¬_ = GENERATION_LIMIT from hg)]
    simp only [branch_ok, bind_ok]
    rfl

theorem sleep_refines : Sleep := by
  intro hU w wc t ws B s caller d now p keys h hr hw hs hR
  have hp := present_of_runs hr
  have hg : word64 ((viewOf w wc).waitOf caller.thread).generation =
    (s.waitAt caller.thread.slot.val).generation :=
      congrArg WaitRecord.generation ((shows_of_repr h).waitOf hp)
  have hi : p.thread.slot.toNat = caller.thread.slot.val := refOf_slot_toNat caller.thread
  have hb := sleep_eq (s := s) (p := p) (d := word64 d) (now := word64 now)
  rw [hi] at hb
  rw [sleep_code_eq h.shaped, hg]
  split at hb <;> (try split at hb) <;> rw [hb]
  · next hc =>
    simp only [hc, ↓reduceIte]; exact (spec_ok _).2 ⟨tableKept_refl t, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
  · next hc hl =>
    simp only [hc, hl, ↓reduceIte]; exact (spec_ok _).2 ⟨tableKept_refl t, rfl, rfl, rfl⟩
  · next hc hl =>
    have hK : keys = (s.startKeys caller.thread.slot.val (word64 d)).map itemKey :=
      congrArg (List.map itemKey) (hi ▸ sleepKeys_of hb)
    clear_value keys
    subst hK
    obtain ⟨⟨wc', ws'⟩, hs, hW, hc'⟩ := spec_iff.1 (start_wait_spec hU h hw (holds_iff.1 hs).1 hp
      (hi ▸ hr.2.1) hl (k := .Sleep) rfl nofun (src := none)
      (es := Std.Array.make 2#usize [none, none]) (l := []) rfl (fun _ => rfl) hR)
    simp only [hc, hl, ↓reduceIte, hs, bind_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨tableKept_refl t, hW, hc'⟩

end Krepi.Proofs.Waits.Refinement.EntryLemmas
