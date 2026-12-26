module

public import Krepi.Statements.Waits.WaitSets
public import Krepi.Proofs.Waits.Refinement.LookupsLemmas
public import Krepi.Proofs.Waits.Refinement.WroteLemmas
import Krepi.Proofs.Waits.Refinement.ShowsWritesLemmas
import Krepi.Proofs.Waits.Refinement.JoinedSpecLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Waits: the entries that register a source

`check_source`, `wait_set_add` and `wait_set_remove`, each in the form of its statement. An entry
has first an equation of its code on every path (`check_source_code_eq` and the like), over what
the copies read, whether or not the buffer takes the key. The two that write change one position of
the wait set of the caller, who is present since it is live (`present_of_live`), under the key of
its slot, which `put_held_spec` relates to `State.setRegistration`.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Waits
open Krepi.Spec.Objects (WriteSet)
open Krepi.Spec.Waits
open Krepi.Statements Krepi.Statements.Waits
open Krepi.Statements.Waits.Objects (refOf)
open Krepi.Proofs.Objects.Refinement (spec_iff word64_toNat)
open Krepi.Proofs.Waits.Refinement.CodeLemmas Krepi.Proofs.Waits.Refinement.CopiesLemmas
open Krepi.Proofs.Waits.Refinement.ObjectsLemmas Krepi.Proofs.Waits.Refinement.ShowsLemmas
open Krepi.Proofs.Waits.Refinement.SpecLemmas Krepi.Proofs.Waits.Refinement.ViewLemmas

namespace Krepi.Proofs.Waits.Refinement.EntryLemmas

variable {w : waits.Waits} {wc : waits.WaitCopies} {t : objects.ObjectTable}
  {ws : objects.WriteSet} {B : WriteSet} {s : State} {c : waits.Party}

/-! ## The source of a handle -/

/-- `check_source` on every path: one lookup for a notification, and a second one for an endpoint
only where the first fails for the type of the object. -/
theorem check_source_code_eq (T : capabilities.Tables) (t : objects.ObjectTable) (c : waits.Party)
    (p hd : U64) : waits.check_source T t c p hd = (do
      if 4 ≤ p.val then ok (.Err .InvalidPosition, t, putBack t) else
        let x ← capabilities.Tables.lookup T t c.process hd .Notification capabilities.Rights.WAIT
        if wrongType x = true then do
          let y ← capabilities.Tables.lookup T t c.process hd .Endpoint
            capabilities.Rights.RECEIVE
          ok (mapResult (fun f => ⟨.Endpoint, f.object, f.entry⟩) refusedIn y, t, putBack t)
        else ok (mapResult (fun f => ⟨.Notification, f.object, f.entry⟩) refusedIn x, t,
          putBack t)) := by
  rw [waits.check_source, index_of_eq, bind_ok]
  by_cases h1 : p.val < 4
  · simp only [h1, Nat.not_le.2 h1, ↓reduceIte, branch_ok, bind_ok, use_of_eq, is_wrong_type_eq,
      source_of_eq, useOf, uncurry_apply_pair]
    rfl
  · simp only [h1, Nat.not_lt.1 h1, ↓reduceIte, branch_err, from_residual_err, bind_ok]
    rfl

theorem check_source_refines : CheckSource := by
  intro hU T t s c p hd hC
  rw [check_source_code_eq, checkSource_eq, word64_toNat]
  by_cases h1 : 4 ≤ p.val
  · simp only [h1, ↓reduceIte]
    exact (spec_ok _).2 ⟨tableKept_refl t, rfl⟩
  simp only [h1, ↓reduceIte]
  have hk := sourceKind_cases s (partyOf c) (word64 hd)
  rcases looked_up hU hC c.process hd (u := .wait) (useOf_use .Notification).1
    (useOf_use .Notification).2 with ⟨e, hx, hs⟩ | ⟨f, hx, hs⟩ <;>
    replace hs : s.caps.lookupFor (partyOf c).process (word64 hd) .wait = _ := hs <;>
    rw [show capabilities.Tables.lookup T t c.process hd .Notification capabilities.Rights.WAIT = _
      from hx, bind_ok]
  · by_cases hw : wrongType (.Err e) = true
    · rw [(hk.resolve_right fun h => h.1 (hs.trans (congrArg _ ((wrongType_err e).1 hw)))).2,
        ite_eq_left hw]
      rcases looked_up hU hC c.process hd (u := .receive) (useOf_use .Endpoint).1
        (useOf_use .Endpoint).2 with ⟨e, hx, hs⟩ | ⟨f, hx, hs⟩ <;>
        rw [show capabilities.Tables.lookup T t c.process hd .Endpoint
          capabilities.Rights.RECEIVE = _ from hx, bind_ok,
          show s.caps.lookupFor (partyOf c).process _ SourceKind.endpoint.use = _ from hs]
      · exact (spec_ok _).2 ⟨tableKept_refl t, errorOf_refusedIn e⟩
      · exact (spec_ok _).2 ⟨tableKept_refl t, rfl⟩
    · have hn := hk.resolve_left fun h =>
        hw ((wrongType_err e).2 (Except.error.inj (hs.symm.trans h.1)))
      rw [hn.2.1, hs, ite_eq_right hw]
      exact (spec_ok _).2 ⟨tableKept_refl t, errorOf_refusedIn e⟩
  · have hn := (hk.resolve_left fun h => by rw [hs] at h; cases h.1).2.2 ⟨_, hs⟩
    rw [hn, show s.caps.lookupFor (partyOf c).process _ SourceKind.notification.use = _ from hs]
    exact (spec_ok _).2 ⟨tableKept_refl t, rfl⟩

/-! ## One position of the caller -/

/-- The live caller of an entry is present. -/
theorem present_of_live (h : PartyLive s (partyOf c)) :
    Present s.table .thread c.thread.slot.val c.thread := by
  unfold PartyLive State.resolveThread at h
  refine present_of_isOk (k := .thread) rfl ?_
  cases hr : s.table.resolve (refOf c.thread) .thread with
  | ok _ => rfl
  | error _ => rw [show s.table.resolve (partyOf c).thread .thread = _ from hr] at h; cases h

/-- The key of a present thread is staged and the position `p` of its wait set is written. -/
theorem put_held_spec (hU : Usize64) (h : StateRepr w wc t ws B s) {r : objects.ObjectRef}
    (hr : Present s.table .thread r.slot.val r) {ks : List Krepi.Spec.Objects.Key}
    (hK : ks = [T r.slot.val]) (hR : Room B ks 0) (p : Nat) (x : Option waits.Registered) :
    objects.write_set.WriteSet.stage ws t (.Slot .Thread r.slot) ⦃ _ ws' =>
      Wrote w wc (putHeld (copies w) wc r p x) t ws ws' s
        (s.setRegistration r.slot.val p (x.map registrationOf)) ks ∧
      (putHeld (copies w) wc r p x).completion = wc.completion ⦄ := by
  subst hK
  refine spec_mono (stage_staged_spec (k := T r.slot.val) h.buffer_eq rfl rfl hU)
    fun ⟨_, ws'⟩ hs => ⟨?_, ?_⟩
  · exact wrote_of_shows h ((shows_of_repr h).putHeld hr p x) hs
      ((beside_staged h hs).putHeld p x (staged_held hR _ List.mem_cons_self)) hR fun _ => Iff.rfl
  · unfold putHeld
    rw [copies_putSet]
    split <;> rfl

/-! ## A source registered -/

/-- `wait_set_add` on every path: the position gets the source without links, or one of the three
checks fails and nothing is written. -/
theorem wait_set_add_code_eq (h : WaitsShaped wc) (c : waits.Party) (p : U64) (x : waits.Source) :
    waits.wait_set_add w wc t ws c p x = (do
      if 4 ≤ p.val then ok (.Err .InvalidPosition, wc, t, putBack t, ws)
      else if (viewOf w wc).elsewhere c.thread p.val x.object = true then
        ok (.Err .DuplicateSource, wc, t, putBack t, ws)
      else if ((viewOf w wc).held c.thread p.val).isSome = true then
        ok (.Err .PositionOccupied, wc, t, putBack t, ws)
      else
        let (_, ws') ← objects.write_set.WriteSet.stage ws t (.Slot .Thread c.thread.slot)
        ok (.Ok (), putHeld (copies w) wc c.thread p.val (some ⟨x, UNLINKED⟩), t, putBack t,
          ws')) := by
  rw [waits.wait_set_add, index_of_eq, bind_ok]
  by_cases h1 : p.val < 4
  · obtain ⟨hq, hv⟩ := position_lt h1
    simp only [h1, Nat.not_le.2 h1, ↓reduceIte, branch_ok, bind_ok, check_add_eq h _ _ hq, hv]
    by_cases h2 : (viewOf w wc).elsewhere c.thread p.val x.object = true
    · simp only [h2, ↓reduceIte, branch_err, from_residual_err, bind_ok]; rfl
    by_cases h3 : ((viewOf w wc).held c.thread p.val).isSome = true
    · simp only [h2, h3, Bool.false_eq_true, ↓reduceIte, branch_err, from_residual_err, bind_ok]
      rfl
    · simp only [h2, h3, Bool.false_eq_true, ↓reduceIte, branch_ok, bind_ok, slot_key_eq,
        set_held_eq h _ hq, hv, waits_unlinked_eq]
      rfl
  · simp only [h1, Nat.not_lt.1 h1, ↓reduceIte, branch_err, from_residual_err, bind_ok]; rfl

theorem wait_set_add_refines : WaitSetAdd := by
  intro hU w wc t ws B s c p x q y keys h hl hR
  have hr := present_of_live hl
  have hh := (shows_of_repr h).held hr
  have he : (viewOf w wc).elsewhere c.thread p.val x.object = (List.range 4).any fun j =>
      decide (j ≠ p.val) && (s.registrationAt c.thread.slot.val j).any fun z =>
        z.source.object == y.object := congrArg (List.any (List.range 4)) (funext fun j => by
    rw [← hh]; cases (viewOf w wc).held c.thread j <;> rfl)
  have hE : s.waitSetAdd q (word64 p) y = _ := waitSetAdd_eq
  rw [word64_toNat, show q.thread.slot.toNat = _ from refOf_slot_toNat c.thread, ← he, ← hh,
    Option.isSome_map] at hE
  rw [wait_set_add_code_eq h.shaped]
  by_cases h1 : 4 ≤ p.val
  · simp only [h1, ↓reduceIte] at hE ⊢
    rw [hE]; exact (spec_ok _).2 ⟨tableKept_refl t, rfl, rfl, rfl⟩
  by_cases h2 : (viewOf w wc).elsewhere c.thread p.val x.object = true
  · simp only [h1, h2, ↓reduceIte] at hE ⊢
    rw [hE]; exact (spec_ok _).2 ⟨tableKept_refl t, rfl, rfl, rfl⟩
  by_cases h3 : ((viewOf w wc).held c.thread p.val).isSome = true
  · simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte] at hE ⊢
    rw [hE]; exact (spec_ok _).2 ⟨tableKept_refl t, rfl, rfl, rfl⟩
  simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte] at hE ⊢
  have hK : keys = [T c.thread.slot.val] := (congrArg (List.map itemKey)
    (waitSetAddKeys_eq hE)).trans (congrArg (fun i => [T i]) (refOf_slot_toNat c.thread))
  obtain ⟨⟨_, ws'⟩, hs, hW, hc⟩ :=
    spec_iff.1 (put_held_spec hU h hr hK hR p.val (some ⟨x, UNLINKED⟩))
  rw [hE, hs, bind_ok, uncurry_apply_pair]
  exact (spec_ok _).2 ⟨tableKept_refl t, hW, hc⟩

/-! ## A source removed -/

/-- `wait_set_remove` on every path: the position is free, or one of the two checks fails and
nothing is written. -/
theorem wait_set_remove_code_eq (h : WaitsShaped wc) (c : waits.Party) (p : U64) :
    waits.wait_set_remove w wc t ws c p = (do
      if 4 ≤ p.val then ok (.Err .InvalidPosition, wc, t, putBack t, ws)
      else if ((viewOf w wc).held c.thread p.val).isSome = true then
        let (_, ws') ← objects.write_set.WriteSet.stage ws t (.Slot .Thread c.thread.slot)
        ok (.Ok (), putHeld (copies w) wc c.thread p.val none, t, putBack t, ws')
      else ok (.Err .PositionEmpty, wc, t, putBack t, ws)) := by
  rw [waits.wait_set_remove, index_of_eq, bind_ok]
  by_cases h1 : p.val < 4
  · obtain ⟨hq, hv⟩ := position_lt h1
    simp only [h1, Nat.not_le.2 h1, ↓reduceIte, branch_ok, bind_ok, held_at_eq h _ hq,
      check_taken_eq, hv]
    by_cases h2 : ((viewOf w wc).held c.thread p.val).isSome = true
    · simp only [h2, ↓reduceIte, branch_ok, bind_ok, slot_key_eq, set_held_eq h _ hq, hv]; rfl
    · simp only [h2, Bool.false_eq_true, ↓reduceIte, branch_err, from_residual_err, bind_ok]; rfl
  · simp only [h1, Nat.not_lt.1 h1, ↓reduceIte, branch_err, from_residual_err, bind_ok]; rfl

theorem wait_set_remove_refines : WaitSetRemove := by
  intro hU w wc t ws B s c p q keys h hl hR
  have hr := present_of_live hl
  have hE : s.waitSetRemove q (word64 p) = _ := waitSetRemove_eq
  rw [word64_toNat, show q.thread.slot.toNat = _ from refOf_slot_toNat c.thread,
    ← (shows_of_repr h).held hr, Option.isNone_map, ← Option.not_isSome] at hE
  rw [wait_set_remove_code_eq h.shaped]
  by_cases h1 : 4 ≤ p.val
  · simp only [h1, ↓reduceIte] at hE ⊢
    rw [hE]; exact (spec_ok _).2 ⟨tableKept_refl t, rfl, rfl, rfl⟩
  by_cases h2 : ((viewOf w wc).held c.thread p.val).isSome = true
  · simp only [h1, h2, ↓reduceIte] at hE ⊢
    have hK : keys = [T c.thread.slot.val] := (congrArg (List.map itemKey)
      (waitSetRemoveKeys_eq hE)).trans (congrArg (fun i => [T i]) (refOf_slot_toNat c.thread))
    obtain ⟨⟨_, ws'⟩, hs, hW, hc⟩ := spec_iff.1 (put_held_spec hU h hr hK hR p.val none)
    rw [hE, hs, bind_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨tableKept_refl t, hW, hc⟩
  · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hE ⊢
    rw [hE]; exact (spec_ok _).2 ⟨tableKept_refl t, rfl, rfl, rfl⟩

end Krepi.Proofs.Waits.Refinement.EntryLemmas
