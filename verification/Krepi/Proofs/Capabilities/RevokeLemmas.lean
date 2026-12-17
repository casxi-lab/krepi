module

public import Krepi.SpecProperties.Capabilities.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Capabilities.CapTableLemmas
import Krepi.Proofs.Capabilities.CapLinkLemmas
import Krepi.Proofs.Capabilities.CapTreeLemmas
import Krepi.Proofs.Capabilities.CapUpdateLemmas
import Krepi.Proofs.Capabilities.PlaceLemmas
import Krepi.Proofs.Capabilities.RemoveChainLemmas
import Krepi.Proofs.Capabilities.RemoveHoldsLemmas
import Krepi.Proofs.Capabilities.CloseLemmas
import Krepi.Proofs.Capabilities.RevokeStepLemmas

/-!
# Capabilities: `Tables::revoke`

A call resolves its handle to a live usable target (`revoke_target`), then completes
at once, sets the mark of the target (`set_*`) or runs one step (`revoke_ok`). It keeps
the invariants (`revoke_wellFormed`, `revoke_holds`), changes objects, counts and filled
entries as a removal of leaves (`revokeCall_objects`), and an `Again` lowers
`revokeMeasure` (`revoke_terminates`). Mathlib is imported so that the gate counts the
heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Capabilities.RevokeLemmas

open Krepi.Spec.Capabilities
open Krepi.Spec.Objects (ObjectRef)
open Krepi.Proofs.Capabilities.CapTableLemmas Krepi.Proofs.Capabilities.CapUpdateLemmas
open Krepi.Proofs.Capabilities.RemoveHoldsLemmas Krepi.Proofs.Capabilities.RevokeStepLemmas

/-! ## Updates that keep the filled entries -/

theorem setEntry_setEntry (s : State) (p i : Nat) (a b : Entry) :
    (s.setEntry p i a).setEntry p i b = s.setEntry p i b := by
  unfold State.setEntry
  by_cases hp : p < s.tables.length
  · simp [List.getD_eq_getElem?_getD, hp]
  · simp [List.set_eq_of_length_le (Nat.le_of_not_lt hp)]

theorem upd_filledIn {t : State} {q : EntryRef} {f : Entry → Entry}
    (hf : ∀ x, (f x).filled = x.filled) : (t.update q f).filledIn = t.filledIn := by
  funext p
  cases hq : t.live q
  · rw [update_of_not_live f hq]
  · obtain ⟨e, hd, hu⟩ := update_of_live f hq
    have := filledIn_setEntry t (by rw [← deref?_eq]; exact hd) (f e) p
    rw [hf] at this; rw [hu]; omega

/-! ## The mark of a live entry set -/

section Set

variable {s : State} {r : EntryRef}

/-- Clearing the mark after setting it gives the state with the mark cleared. -/
theorem set_back (hr : s.live r = true) :
    (s.update r ({ · with revocation := .removing })).live r = true ∧
      (s.update r ({ · with revocation := .removing })).update r ({ · with revocation := .clear }) =
        s.update r ({ · with revocation := .clear }) := by
  obtain ⟨hn, e, hd, hf, hep, hg⟩ := CapTableLemmas.live_iff.1 hr
  obtain ⟨e1, hd1, hu1⟩ := update_of_live ({ · with revocation := .removing }) hr
  obtain ⟨e2, hd2, hu2⟩ := update_of_live ({ · with revocation := .clear }) hr
  rw [hd] at hd1 hd2; cases hd1; cases hd2
  have hd' : (s.update r ({ · with revocation := .removing })).deref? r =
      some { e with revocation := .removing } := by
    rw [update_deref? hr]; simp [entryOf_eq, hd]
  have hl := CapTableLemmas.live_iff.2 ⟨hn, _, hd', hf, hep, hg⟩
  obtain ⟨e3, hd3, hu3⟩ := update_of_live ({ · with revocation := .clear }) hl
  rw [hd'] at hd3; cases hd3
  exact ⟨hl, by rw [hu3, hu1, hu2, setEntry_setEntry]⟩

theorem set_live (hr : s.live r = true) : (s.update r ({ · with revocation := .removing })).live = s.live := by
  rw [← mark_live (set_back hr).1, (set_back hr).2, mark_live hr]

theorem set_nearest (hr : s.live r = true) :
    (s.update r ({ · with revocation := .removing })).nearest = s.nearest := by
  funext l; simp [State.nearest, set_live hr]

theorem set_chainFrom (hr : s.live r = true) (n : Nat) (q : EntryRef) :
    (s.update r ({ · with revocation := .removing })).chainFrom q n = s.chainFrom q n := by
  rw [← mark_chainFrom (set_back hr).1, (set_back hr).2, mark_chainFrom hr]

theorem set_fresh (hr : s.live r = true) : (s.update r ({ · with revocation := .removing })).fresh = s.fresh := by
  rw [← mark_fresh (set_back hr).1, (set_back hr).2, mark_fresh hr]

theorem set_reservedAt (hr : s.live r = true) :
    (s.update r ({ · with revocation := .removing })).reservedAt = s.reservedAt := by
  rw [← mark_reservedAt (set_back hr).1, (set_back hr).2, mark_reservedAt hr]

theorem set_filledCount (hr : s.live r = true) :
    (s.update r ({ · with revocation := .removing })).filledCount = s.filledCount := by
  rw [← mark_filledCount (set_back hr).1, (set_back hr).2, mark_filledCount hr]

/-- A field other than the mark of the entry of a live reference is kept. -/
theorem set_field {α : Type} (φ : Entry → α) (hφ : ∀ x, φ { x with revocation := .removing } = φ x)
    {y : EntryRef} (hy : s.live y = true) :
    φ ((s.update r ({ · with revocation := .removing })).entryOf y) = φ (s.entryOf y) := by
  rw [update_entryOf' hy]
  split
  · exact hφ _
  · rfl

/-- A cell after the setting: a cell before, with its mark set or not. -/
theorem set_cells (hr : s.live r = true) {c : Cell}
    (hc : c ∈ (s.update r ({ · with revocation := .removing })).cells) :
    ∃ x, (⟨c.process, c.slot, x⟩ : Cell) ∈ s.cells ∧
      (c.entry = x ∨ c.entry = { x with revocation := .removing }) := by
  rcases (update_mem_cells hr).1 hc with ⟨h1, h2, h3⟩ | ⟨-, h⟩
  · obtain ⟨e, -, -, hce, -, he⟩ := live_cell hr
    refine ⟨e, ?_, Or.inr (by rw [h3, he])⟩
    rw [h1, h2]; exact hce
  · exact ⟨c.entry, h, Or.inl rfl⟩

theorem set_wellFormed (hw : s.WellFormed) (hr : s.live r = true) :
    (s.update r ({ · with revocation := .removing })).WellFormed := by
  obtain ⟨e, hd, hu⟩ := update_of_live ({ · with revocation := .removing }) hr
  have hf : e.filled = true := by have := entryOf_filled hr; rwa [entryOf_eq, hd] at this
  rw [hu]
  refine wellFormed_setEntry hw _ _ ?_
  have h := hw.2.2.2.2 _ (mk_mem_cells.2 (by rw [← deref?_eq]; exact hd))
  have h1 : ({ e with revocation := .removing } : Entry).filled = true := hf
  unfold Entry.shaped at h ⊢
  simp only [h1, hf, ite_true] at h ⊢
  exact h

/-- Setting the mark of a live usable entry without a move keeps every functional invariant. -/
theorem set_holds (hw : s.WellFormed) (hh : s.Holds) (hr : s.live r = true)
    (hus : (s.entryOf r).state = .usable) (hmv : (s.entryOf r).moving.isNone = true) :
    (s.update r ({ · with revocation := .removing })).Holds := by
  obtain ⟨hE, hO, hR, hL, hC, hP, hA, hN, hU, hM, hMv⟩ := hh
  have hf : ∀ {c : Cell} {x : Entry}, (c.entry = x ∨ c.entry = { x with revocation := .removing }) →
      c.entry.filled = true → x.filled = true := by
    intro c x h hfl; rcases h with h | h <;> (rw [h] at hfl; exact hfl)
  have hL' : (s.update r ({ · with revocation := .removing })).LinksMatch := by
    intro c hc hfl
    obtain ⟨x, hx, hcx⟩ := set_cells hr hc
    have h' := hL _ hx (hf hcx hfl)
    have hcl : s.linkOk c = s.linkOk ⟨c.process, c.slot, x⟩ := by
      rcases hcx with h | h <;> (obtain ⟨_, _, _⟩ := c; simp only at h; subst h; rfl)
    rw [CapLinkLemmas.linkOk_congr (by rw [set_live hr]) (by rw [set_live hr]) (by rw [set_live hr])
      (by rw [set_live hr]) (by rw [set_nearest hr])
      (fun h => set_field Entry.next (fun _ => rfl) h)
      (fun h => ⟨set_field Entry.previous (fun _ => rfl) h,
        by rw [set_nearest hr, set_field Entry.path (fun _ => rfl) h]⟩)
      (fun h => ⟨set_field Entry.previous (fun _ => rfl) h,
        by rw [set_nearest hr, set_field Entry.path (fun _ => rfl) h]⟩)
      (fun h => ⟨set_field Entry.next (fun _ => rfl) h,
        by rw [set_nearest hr, set_field Entry.path (fun _ => rfl) h]⟩)
      (fun h => ⟨set_field Entry.firstChild (fun _ => rfl) h,
        set_field Entry.lastChild (fun _ => rfl) h⟩)
      (by rw [set_chainFrom hr, set_filledCount hr]), hcl]
    exact h'
  refine ⟨fun c hc => ?_, fun c hc hfl => ?_, fun c hc hfl q hq => ?_, hL', fun c hc hfl => ?_,
    fun c hc hfl => ?_, fun c hc hfl => ?_, fun q hq j hj => ?_, fun p hp => ?_, fun c hc hm => ?_,
    fun c hc hfl => ?_⟩
  · obtain ⟨x, hx, hcx⟩ := set_cells hr hc
    have := hE _ hx
    unfold State.epochOk at this ⊢
    rw [update_objects]
    rcases hcx with h | h <;> (rw [h]; exact this)
  · obtain ⟨x, hx, hcx⟩ := set_cells hr hc
    have := hO _ hx (hf hcx hfl)
    unfold State.objectFresh at this ⊢
    rw [update_objects]
    rcases hcx with h | h <;> (rw [h]; exact this)
  · obtain ⟨x, hx, hcx⟩ := set_cells hr hc
    rw [set_fresh hr]
    exact hR _ hx (hf hcx hfl) q (by rcases hcx with h | h <;> (rw [h] at hq; exact hq))
  · obtain ⟨x, hx, hcx⟩ := set_cells hr hc
    have hy : (s.update r ({ · with revocation := .removing })).live c.ref = true := by
      rw [set_live hr]
      have h1 : c.ref = (⟨c.process, c.slot, x⟩ : Cell).ref := by
        rcases hcx with h | h <;> (show c.entry.ref _ _ = x.ref _ _; rw [h]; try rfl)
      rw [h1]; exact live_cell_ref hw hx (hf hcx hfl)
    rw [CapTreeLemmas.childrenOk_iff]
    refine RemoveChainLemmas.childrenOk_of hL' (set_wellFormed hw hr) hy (fun z hz => ?_) ?_
    · obtain ⟨d, hd, hdf, hdn, rfl⟩ := CapTableLemmas.mem_childrenOf.1 hz
      obtain ⟨x', hx', hcx'⟩ := set_cells hr hd
      have hp : d.entry.path = x'.path := by rcases hcx' with h | h <;> rw [h]
      have hdl := live_cell_ref hw hx' (hf hcx' hdf)
      have hdr : d.ref = (⟨d.process, d.slot, x'⟩ : Cell).ref := by
        rcases hcx' with h | h <;> (show d.entry.ref _ _ = x'.ref _ _; rw [h]; try rfl)
      rw [set_nearest hr, hp] at hdn
      have hs := RemoveChainLemmas.mem_children hL hC (by rw [set_live hr] at hy; exact hy)
        (CapTableLemmas.mem_childrenOf.2 ⟨_, hx', hf hcx' hdf, hdn, hdr.symm⟩)
      unfold State.children at hs ⊢
      rw [set_chainFrom hr, set_filledCount hr,
        set_field Entry.firstChild (fun _ => rfl) (by rw [set_live hr] at hy; exact hy)]
      exact hs
    · have hys : s.live c.ref = true := by rw [set_live hr] at hy; exact hy
      rw [set_field Entry.lastChild (fun _ => rfl) hys, set_live hr]
      exact RemoveChainLemmas.lc_none_or_live hC hys
  · obtain ⟨x, hx, hcx⟩ := set_cells hr hc
    have := hP _ hx (hf hcx hfl)
    have hp : c.entry.path = x.path := by rcases hcx with h | h <;> rw [h]
    rw [CapLinkLemmas.pathOk_congr (s := s) (fun z _ => by rw [set_live hr]) (fun z _ hz => by
      rw [set_live hr, set_field Entry.path (fun _ => rfl) hz])]
    unfold State.pathOk at this ⊢
    rw [hp]; exact this
  · obtain ⟨x, hx, hcx⟩ := set_cells hr hc
    have := hA _ hx (hf hcx hfl)
    have hp : c.entry.path = x.path ∧ c.entry.kind = x.kind ∧ c.entry.object = x.object ∧
        c.entry.rights = x.rights ∧ c.entry.badge = x.badge := by
      rcases hcx with h | h <;> rw [h] <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    unfold State.attenuated at this ⊢
    rw [set_nearest hr, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2]
    rcases CapLinkLemmas.nearest_isNone_or_live s x.path with ha | ha
    · simp [ha]
    · simp only [set_field Entry.kind (fun _ => rfl) ha, set_field Entry.object (fun _ => rfl) ha,
        set_field Entry.rights (fun _ => rfl) ha, set_field Entry.badge (fun _ => rfl) ha]
      exact this
  · obtain ⟨e, hd, hu⟩ := update_of_live ({ · with revocation := .removing }) hr
    rw [hu] at hj ⊢
    have h1 := hN q hq j hj
    rw [holders_eq] at h1 ⊢
    have h2 := sum_countP_setEntry s (s.countsFor q j) (by rw [← deref?_eq]; exact hd)
      { e with revocation := .removing }
    have h3 : s.countsFor q j { e with revocation := .removing } = s.countsFor q j e := rfl
    rw [h3] at h2
    change s.countAt q j = ((s.setEntry r.process.toNat r.slot.toNat
      { e with revocation := .removing }).tables.map (·.countP (s.countsFor q j))).sum
    omega
  · rw [update_length] at hp
    have := hU p hp
    unfold State.usageOk at this ⊢
    rw [update_objects, upd_filledIn (f := ({ · with revocation := .removing })) (fun _ => rfl)]
    exact this
  · rcases (update_mem_cells hr).1 hc with ⟨-, -, h3⟩ | ⟨-, h⟩
    · rw [h3]; exact ⟨hus, hmv⟩
    · exact hM _ h hm
  · obtain ⟨x, hx, hcx⟩ := set_cells hr hc
    have := hMv _ hx (hf hcx hfl)
    have hp : c.entry.path = x.path ∧ c.entry.moving = x.moving ∧ c.entry.state = x.state ∧
        c.ref = (⟨c.process, c.slot, x⟩ : Cell).ref := by
      rcases hcx with h | h <;>
        exact ⟨by rw [h], by rw [h], by rw [h], by show c.entry.ref _ _ = x.ref _ _; rw [h]; try rfl⟩
    unfold State.moveOk at this ⊢
    simp only [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, set_reservedAt hr, set_live hr] at this ⊢
    cases h1 : s.reservedAt x.moving <;> cases h2 : s.live (x.path.headD .none) <;>
      simp only [h1, h2, Bool.and_false, Bool.false_and, Bool.and_true, Bool.not_false,
        Bool.not_true, Bool.or_true, Bool.true_or, Bool.or_false] at this ⊢
    · exact this
    · rw [set_field Entry.moving (fun _ => rfl) h2]; exact this
    · have hl := CapLinkLemmas.live_of_reservedAt h1
      rw [set_field Entry.state (fun _ => rfl) hl, set_field Entry.path (fun _ => rfl) hl]
      exact this
    · have hl := CapLinkLemmas.live_of_reservedAt h1
      rw [set_field Entry.state (fun _ => rfl) hl, set_field Entry.path (fun _ => rfl) hl,
        set_field Entry.moving (fun _ => rfl) h2]
      exact this

end Set

/-! ## The removal of leaves and one step, with their results -/

/-- The removal of leaves keeps the state well-formed and fills no entry of any table. -/
theorem removeLeaves_wf {r : EntryRef} : ∀ (n : Nat) {s s' : State} {ks : List Key},
    s.WellFormed → s.removeLeaves r n = .ok (s', ks) → s'.WellFormed ∧ ∀ q, s'.filledIn q ≤ s.filledIn q
  | 0, _, _, _, hw, h => by
    simp only [State.removeLeaves, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]; exact ⟨hw, fun _ => Nat.le_refl _⟩
  | n + 1, _, _, _, hw, h => by
    rcases removeLeaves_ok h with ⟨-, rfl⟩ | ⟨-, t, ks', h1, h2⟩
    · exact ⟨hw, fun _ => Nat.le_refl _⟩
    · obtain ⟨w, hq⟩ := removeLeaves_wf n (remove_wellFormed hw h1) h2
      exact ⟨w, fun q => Nat.le_trans (hq q) (by have := remove_filledIn hw h1 q; omega)⟩

/-- One step of the revocation, with its result: `Again` while the target has a child. -/
theorem revokeStep_res {s s' : State} {r : EntryRef} {v : RevokeResult}
    (h : s.revokeStep r = .ok (s', v)) : ∃ n t ks, 0 < n ∧ s.removeLeaves r n = .ok (t, ks) ∧
      ((t.hasChild r = true ∧ s' = t ∧ v = .again) ∨
        (t.hasChild r = false ∧ s' = t.update r ({ · with revocation := .clear }) ∧ v = .complete)) := by
  unfold State.revokeStep at h
  cases hk : s.revokeStepKeyed r with
  | error e => rw [hk] at h; cases h
  | ok p =>
    obtain ⟨s'', v', ks'⟩ := p
    rw [hk] at h
    simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    unfold State.revokeStepKeyed at hk
    rw [cap_bind_ok] at hk
    obtain ⟨⟨t, ks⟩, h1, h2⟩ := hk
    refine ⟨_, t, ks, by decide, h1, ?_⟩
    simp only at h2
    split at h2 <;> rename_i hc <;> simp only [cap_pure_ok, Prod.mk.injEq] at h2
    · exact Or.inl ⟨hc, h2.1.symm, h2.2.1.symm⟩
    · exact Or.inr ⟨by simpa using hc, h2.1.symm, h2.2.1.symm⟩

/-! ## `Tables::revoke` -/

section Revoke

variable {s s' : State} {caller : ObjectRef} {hd : UInt64} {v : RevokeResult}

/-- The target of a resolved handle: live, the usable entry that the caller views, without a move. -/
theorem revoke_target {c : Checks} {i : Nat} {e : Entry} (hw : s.WellFormed)
    (h : s.resolveHandle caller hd c = .ok (i, e)) :
    i = Handle.slot hd ∧ s.live (refAt caller i e.generation) = true ∧
      s.entryOf (refAt caller i e.generation) = e ∧ s.view caller i = e ∧ e.state = .usable ∧
      e.moving.isNone = true ∧ (refAt caller i e.generation).slot.toNat = i := by
  obtain ⟨hi0, hi, he, hep, hu, -, -, hm⟩ := CloseLemmas.resolveHandle_ok h
  have hs : (refAt caller i e.generation).slot.toNat = i := toNat_ofNat16 (Nat.lt_of_lt_of_le hi (slots_le hw))
  have hd : s.deref? (refAt caller i e.generation) = some e := by rw [deref?_eq, hs]; exact he
  have hg := (PlaceLemmas.shaped_generation (hw.2.2.2.2 _ (mk_mem_cells.2 he))).1
  refine ⟨hi0, live_iff.2 ⟨?_, e, hd, by unfold Entry.filled; rw [hu], hep, rfl⟩,
    by rw [entryOf_eq, hd]; rfl, by simp [State.view, he, hep], hu, hm, hs⟩
  simp only [refAt, EntryRef.isNone, beq_eq_false_iff_ne, ne_eq]
  intro h0; rw [h0] at hg; simp at hg

/-- A call: a step of a marked target, the pending transition, or completion at once. -/
theorem revoke_ok (h : s.revoke caller hd = .ok (s', v)) : ∃ i e,
    s.resolveHandle caller hd .revoke = .ok (i, e) ∧
      ((e.revocation = .removing ∧ s.revokeStep (refAt caller i e.generation) = .ok (s', v)) ∨
        (e.revocation = .clear ∧ s.hasChild (refAt caller i e.generation) = true ∧
          s' = s.update (refAt caller i e.generation) ({ · with revocation := .removing }) ∧
          v = .again) ∨
        (s.hasChild (refAt caller i e.generation) = false ∧ s' = s ∧ v = .complete)) := by
  unfold State.revoke at h
  rw [cap_bind_ok] at h
  obtain ⟨⟨i, e⟩, h1, h2⟩ := h
  refine ⟨i, e, h1, ?_⟩
  simp only at h2
  split at h2
  · rename_i hr; exact Or.inl ⟨by simpa using hr, h2⟩
  · rename_i hr
    split at h2 <;> rename_i hc <;> simp only [cap_pure_ok, Prod.mk.injEq] at h2
    · exact Or.inr (Or.inl ⟨by cases hx : e.revocation <;> simp_all, hc, h2.1.symm, h2.2.symm⟩)
    · exact Or.inr (Or.inr ⟨by simpa using hc, h2.1.symm, h2.2.symm⟩)

/-- A call of `revoke` keeps the state well-formed. -/
theorem revokeCall_wellFormed (hw : s.WellFormed) (h : s.revoke caller hd = .ok (s', v)) :
    s'.WellFormed := by
  obtain ⟨i, e, h1, h2⟩ := revoke_ok h
  rcases h2 with ⟨-, h2⟩ | ⟨-, -, rfl, -⟩ | ⟨-, rfl, -⟩
  · obtain ⟨n, t, ks, -, h3, h4⟩ := revokeStep_ok h2
    have ht := (removeLeaves_wf n hw h3).1
    rcases h4 with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact ht
    · cases hr : t.live (refAt caller i e.generation)
      · rw [update_of_not_live _ hr]; exact ht
      · exact mark_wellFormed ht hr
  · exact set_wellFormed hw (revoke_target hw h1).2.1
  · exact hw

/-- A call of `revoke` keeps every functional invariant. -/
theorem revokeCall_holds (hw : s.WellFormed) (hh : s.Holds) (h : s.revoke caller hd = .ok (s', v)) :
    s'.Holds := by
  obtain ⟨i, e, h1, h2⟩ := revoke_ok h
  obtain ⟨-, hl, he, -, hu, hm, -⟩ := revoke_target hw h1
  rcases h2 with ⟨-, h2⟩ | ⟨-, -, rfl, -⟩ | ⟨-, rfl, -⟩
  · exact revokeStep_holds hw hh h2
  · exact set_holds hw hh hl (by rw [he]; exact hu) (by rw [he]; exact hm)
  · exact hh

/-- A call of `revoke` changes the objects, the counts and the filled entries of each table
as a removal of leaves below a target does. -/
theorem revokeCall_objects (h : s.revoke caller hd = .ok (s', v)) : ∃ r n t ks,
    s.removeLeaves r n = .ok (t, ks) ∧ s'.objects = t.objects ∧ s'.counts = t.counts ∧
      s'.filledIn = t.filledIn := by
  obtain ⟨i, e, -, h2⟩ := revoke_ok h
  rcases h2 with ⟨-, h2⟩ | ⟨-, -, rfl, -⟩ | ⟨-, rfl, -⟩
  · obtain ⟨n, t, ks, -, h3, h4⟩ := revokeStep_ok h2
    refine ⟨_, n, t, ks, h3, ?_⟩
    rcases h4 with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨update_objects _ _ _, update_counts _ _ _, upd_filledIn fun _ => rfl⟩
  · exact ⟨.none, 0, s, [], rfl, update_objects _ _ _, update_counts _ _ _, upd_filledIn fun _ => rfl⟩
  · exact ⟨.none, 0, _, [], rfl, rfl, rfl, rfl⟩

/-- A call of `revoke` fills no entry of any table. -/
theorem revokeCall_filledIn (hw : s.WellFormed) (h : s.revoke caller hd = .ok (s', v)) (q : Nat) :
    s'.filledIn q ≤ s.filledIn q := by
  obtain ⟨_, n, _, _, h1, -, -, h2⟩ := revokeCall_objects h
  rw [h2]; exact (removeLeaves_wf n hw h1).2 q

/-- `revoke` keeps the state well-formed (the shape of `RevokeWellFormed`). -/
theorem revoke_wellFormed (hw : s.WellFormed) (h : State.Step .revoke s s') : s'.WellFormed := by
  obtain ⟨_, _, _, -, hc⟩ := h
  exact revokeCall_wellFormed hw hc

/-- `revoke` keeps every functional invariant (the shape of the eleven `Revoke…` statements). -/
theorem revoke_holds (hw : s.WellFormed) (hh : s.Holds) (h : State.Step .revoke s s') : s'.Holds := by
  obtain ⟨_, _, _, -, hc⟩ := h
  exact revokeCall_holds hw hh hc

/-- A call of `revoke` that ends with `Again` lowers `revokeMeasure`, whether the process is live or not. -/
theorem revoke_terminates (hw : s.WellFormed) (hh : s.Holds) (h : s.revoke caller hd = .ok (s', .again)) :
    s'.revokeMeasure caller hd < s.revokeMeasure caller hd := by
  obtain ⟨i, e, h1, h2⟩ := revoke_ok h
  obtain ⟨rfl, hl, he, hv, -, -, hs⟩ := revoke_target hw h1
  unfold State.revokeMeasure
  rw [hv]
  rcases h2 with ⟨hr, h2⟩ | ⟨hr, -, rfl, -⟩ | ⟨-, -, hc⟩
  · obtain ⟨n, t, ks, hn, h3, h4⟩ := revokeStep_res h2
    rcases h4 with ⟨hc, rfl, -⟩ | ⟨-, -, hc⟩
    · have hf := (removeLeaves_keeps n hw hh h3).2.2.1
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.pos_iff_ne_zero.1 hn)
      have hc' : s.hasChild (refAt caller (Handle.slot hd) e.generation) = true := by
        rcases removeLeaves_ok h3 with ⟨-, rfl⟩ | ⟨hs', -⟩
        · exact hc
        · exact hs'
      simp only [hc', Nat.zero_lt_succ, and_self, ite_true, hr] at hf ⊢
      split <;> omega
    · cases hc
  · have hd2 := update_deref? (f := ({ · with revocation := .removing })) hl
      (refAt caller (Handle.slot hd) e.generation)
    simp only [and_self, ite_true, he, deref?_eq, hs] at hd2
    rw [set_filledCount hl, PlaceLemmas.view_eq hd2]
    obtain ⟨-, -, -, hep, -⟩ := CloseLemmas.resolveHandle_ok h1
    simp [hep, hr]
  · cases hc

end Revoke

end Krepi.Proofs.Capabilities.RevokeLemmas
