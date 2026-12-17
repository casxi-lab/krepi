module

public import Krepi.Proofs.Capabilities.RemoveHoldsLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Capabilities.CapTableLemmas
import Krepi.Proofs.Capabilities.CapFrameLemmas
import Krepi.Proofs.Capabilities.CapChainLemmas
import Krepi.Proofs.Capabilities.CapLinkLemmas
import Krepi.Proofs.Capabilities.CapTreeLemmas
import Krepi.Proofs.Capabilities.CapUpdateLemmas
import Krepi.Proofs.Capabilities.RemoveChainLemmas

/-!
# Capabilities: one step of a revocation

The removal of leaves below a target is a chain of deletions
(`removeLeaves_ok`); the clearing of the mark of the target changes no other
field (`mark_*`). One step keeps the state well-formed
(`revokeStep_wellFormed`) and every functional invariant (`revokeStep_holds`),
removes one filled entry at least when the target has a child
(`revokeStep_filledCount`), marks none (`revokeStep_markedCount`), and changes
the object table only by its deletions (`revokeStep_objects`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Capabilities.RevokeStepLemmas

open Krepi.Spec.Capabilities
open Krepi.Proofs.Capabilities.CapTableLemmas Krepi.Proofs.Capabilities.CapFrameLemmas
open Krepi.Proofs.Capabilities.CapChainLemmas Krepi.Proofs.Capabilities.CapUpdateLemmas
open Krepi.Proofs.Capabilities.RemoveHoldsLemmas

/-! ## The mark of revocation of a live entry cleared -/

section Mark

variable {s : State} {r : EntryRef}

theorem mark_live (hr : s.live r = true) :
    (s.update r ({ · with revocation := .clear })).live = s.live := by
  funext y
  apply Bool.eq_iff_iff.2
  rw [CapTableLemmas.live_iff, CapTableLemmas.live_iff, update_deref? hr]
  by_cases hn : y.process.toNat = r.process.toNat ∧ y.slot.toNat = r.slot.toNat
  · simp only [hn, and_self, ite_true]
    obtain ⟨e, hd, -, -, -, he⟩ := live_cell hr
    have hd' : s.deref? y = some e := by rw [deref?_eq, hn.1, hn.2, ← deref?_eq, hd]
    rw [hd', he]
    simp [Entry.filled]
  · simp [hn]

/-- A field other than the mark of the entry of a live reference is kept. -/
theorem mark_field {α : Type} (φ : Entry → α) (hφ : ∀ x, φ { x with revocation := .clear } = φ x)
    {y : EntryRef} (hy : s.live y = true) :
    φ ((s.update r ({ · with revocation := .clear })).entryOf y) = φ (s.entryOf y) := by
  rw [update_entryOf' hy]
  split
  · exact hφ _
  · rfl

theorem mark_nearest (hr : s.live r = true) :
    (s.update r ({ · with revocation := .clear })).nearest = s.nearest := by
  funext l; simp [State.nearest, mark_live hr]

theorem mark_chainFrom (hr : s.live r = true) : ∀ n q,
    (s.update r ({ · with revocation := .clear })).chainFrom q n = s.chainFrom q n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro q
    rw [chainFrom_succ, chainFrom_succ, mark_live hr]
    cases hq : s.live q
    · rfl
    · simp only [ite_true]
      rw [ih, mark_field Entry.next (fun _ => rfl) hq]

theorem mark_fresh (hr : s.live r = true) :
    (s.update r ({ · with revocation := .clear })).fresh = s.fresh := by
  funext y
  unfold State.fresh
  rw [update_deref? hr]
  by_cases hn : y.process.toNat = r.process.toNat ∧ y.slot.toNat = r.slot.toNat
  · obtain ⟨e, hd, -, -, -, he⟩ := live_cell hr
    have hd' : s.deref? y = some e := by rw [deref?_eq, hn.1, hn.2, ← deref?_eq, hd]
    rw [hd', he]
    simp [hn]
  · simp [hn]

theorem mark_reservedAt (hr : s.live r = true) :
    (s.update r ({ · with revocation := .clear })).reservedAt = s.reservedAt := by
  funext y
  unfold State.reservedAt
  rw [update_deref? hr]
  by_cases hn : y.process.toNat = r.process.toNat ∧ y.slot.toNat = r.slot.toNat
  · obtain ⟨e, hd, -, -, -, he⟩ := live_cell hr
    have hd' : s.deref? y = some e := by rw [deref?_eq, hn.1, hn.2, ← deref?_eq, hd]
    rw [hd', he]
    simp [hn, Entry.reserved]
  · simp [hn]

/-- A cell after the clearing: a cell before, with its mark cleared or not. -/
theorem mark_cells (hr : s.live r = true) {c : Cell}
    (hc : c ∈ (s.update r ({ · with revocation := .clear })).cells) :
    ∃ x, (⟨c.process, c.slot, x⟩ : Cell) ∈ s.cells ∧
      (c.entry = x ∨ c.entry = { x with revocation := .clear }) := by
  rcases (update_mem_cells hr).1 hc with ⟨h1, h2, h3⟩ | ⟨-, h⟩
  · obtain ⟨e, -, -, hce, -, he⟩ := live_cell hr
    refine ⟨e, ?_, Or.inr (by rw [h3, he])⟩
    rw [h1, h2]; exact hce
  · exact ⟨c.entry, h, Or.inl rfl⟩

theorem mark_set (hr : s.live r = true) : ∃ e, s.deref? r = some e ∧ e.filled = true ∧
    s.update r ({ · with revocation := .clear }) =
      s.setEntry r.process.toNat r.slot.toNat { e with revocation := .clear } := by
  obtain ⟨e, hd, hu⟩ := update_of_live (fun x => { x with revocation := .clear }) hr
  obtain ⟨-, e', hd', hf, -⟩ := CapTableLemmas.live_iff.1 hr
  rw [hd] at hd'; cases hd'
  exact ⟨e, hd, hf, hu⟩

theorem mark_wellFormed (hw : s.WellFormed) (hr : s.live r = true) :
    (s.update r ({ · with revocation := .clear })).WellFormed := by
  obtain ⟨e, hd, hf, hu⟩ := mark_set hr
  rw [hu]
  refine wellFormed_setEntry hw _ _ ?_
  have h := hw.2.2.2.2 _ (mk_mem_cells.2 (by rw [← deref?_eq]; exact hd))
  have h1 : ({ e with revocation := .clear } : Entry).filled = true := hf
  unfold Entry.shaped at h ⊢
  simp only [h1, hf, ite_true] at h ⊢
  exact h

theorem mark_filledCount (hr : s.live r = true) :
    (s.update r ({ · with revocation := .clear })).filledCount = s.filledCount := by
  obtain ⟨e, hd, -, hu⟩ := mark_set hr
  rw [hu, filledCount_eq, filledCount_eq]
  have := sum_countP_setEntry s Entry.filled (by rw [← deref?_eq]; exact hd)
    { e with revocation := .clear }
  have h1 : ({ e with revocation := .clear } : Entry).filled = e.filled := rfl
  rw [h1] at this; omega

theorem mark_markedCount (hr : s.live r = true) :
    (s.update r ({ · with revocation := .clear })).markedCount ≤ s.markedCount := by
  obtain ⟨e, hd, -, hu⟩ := mark_set hr
  rw [hu, markedCount_eq, markedCount_eq]
  have := sum_countP_setEntry s (·.revocation == .removing) (by rw [← deref?_eq]; exact hd)
    { e with revocation := .clear }
  have h1 : (({ e with revocation := .clear } : Entry).revocation == .removing) = false := rfl
  rw [h1] at this; simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at this; omega

theorem mark_holds (hw : s.WellFormed) (hh : s.Holds) (hr : s.live r = true) :
    (s.update r ({ · with revocation := .clear })).Holds := by
  obtain ⟨hE, hO, hR, hL, hC, hP, hA, hN, hU, hM, hMv⟩ := hh
  have hf : ∀ {c : Cell} {x : Entry}, (c.entry = x ∨ c.entry = { x with revocation := .clear }) →
      c.entry.filled = true → x.filled = true := by
    intro c x h hfl; rcases h with h | h <;> (rw [h] at hfl; exact hfl)
  have hL' : (s.update r ({ · with revocation := .clear })).LinksMatch := by
    intro c hc hfl
    obtain ⟨x, hx, hcx⟩ := mark_cells hr hc
    have h' := hL _ hx (hf hcx hfl)
    have hcl : s.linkOk c = s.linkOk ⟨c.process, c.slot, x⟩ := by
      rcases hcx with h | h <;> (obtain ⟨_, _, _⟩ := c; simp only at h; subst h; rfl)
    rw [CapLinkLemmas.linkOk_congr (by rw [mark_live hr]) (by rw [mark_live hr]) (by rw [mark_live hr])
      (by rw [mark_live hr]) (by rw [mark_nearest hr])
      (fun h => mark_field Entry.next (fun _ => rfl) h)
      (fun h => ⟨mark_field Entry.previous (fun _ => rfl) h,
        by rw [mark_nearest hr, mark_field Entry.path (fun _ => rfl) h]⟩)
      (fun h => ⟨mark_field Entry.previous (fun _ => rfl) h,
        by rw [mark_nearest hr, mark_field Entry.path (fun _ => rfl) h]⟩)
      (fun h => ⟨mark_field Entry.next (fun _ => rfl) h,
        by rw [mark_nearest hr, mark_field Entry.path (fun _ => rfl) h]⟩)
      (fun h => ⟨mark_field Entry.firstChild (fun _ => rfl) h,
        mark_field Entry.lastChild (fun _ => rfl) h⟩)
      (by rw [mark_chainFrom hr, mark_filledCount hr]), hcl]
    exact h'
  refine ⟨fun c hc => ?_, fun c hc hfl => ?_, fun c hc hfl q hq => ?_, hL', fun c hc hfl => ?_,
    fun c hc hfl => ?_, fun c hc hfl => ?_, fun q hq j hj => ?_, fun p hp => ?_, fun c hc hm => ?_,
    fun c hc hfl => ?_⟩
  · obtain ⟨x, hx, hcx⟩ := mark_cells hr hc
    have := hE _ hx
    unfold State.epochOk at this ⊢
    rw [update_objects]
    rcases hcx with h | h <;> (rw [h]; exact this)
  · obtain ⟨x, hx, hcx⟩ := mark_cells hr hc
    have := hO _ hx (hf hcx hfl)
    unfold State.objectFresh at this ⊢
    rw [update_objects]
    rcases hcx with h | h <;> (rw [h]; exact this)
  · obtain ⟨x, hx, hcx⟩ := mark_cells hr hc
    rw [mark_fresh hr]
    exact hR _ hx (hf hcx hfl) q (by rcases hcx with h | h <;> (rw [h] at hq; exact hq))
  · obtain ⟨x, hx, hcx⟩ := mark_cells hr hc
    have hy : (s.update r ({ · with revocation := .clear })).live c.ref = true := by
      rw [mark_live hr]
      have h1 : c.ref = (⟨c.process, c.slot, x⟩ : Cell).ref := by
        rcases hcx with h | h <;> (show c.entry.ref _ _ = x.ref _ _; rw [h]; try rfl)
      rw [h1]; exact live_cell_ref hw hx (hf hcx hfl)
    rw [CapTreeLemmas.childrenOk_iff]
    refine RemoveChainLemmas.childrenOk_of hL' (mark_wellFormed hw hr) hy (fun z hz => ?_) ?_
    · obtain ⟨d, hd, hdf, hdn, rfl⟩ := CapTableLemmas.mem_childrenOf.1 hz
      obtain ⟨x', hx', hcx'⟩ := mark_cells hr hd
      have hp : d.entry.path = x'.path := by rcases hcx' with h | h <;> rw [h]
      have hdl := live_cell_ref hw hx' (hf hcx' hdf)
      have hdr : d.ref = (⟨d.process, d.slot, x'⟩ : Cell).ref := by
        rcases hcx' with h | h <;> (show d.entry.ref _ _ = x'.ref _ _; rw [h]; try rfl)
      rw [mark_nearest hr, hp] at hdn
      have hs := RemoveChainLemmas.mem_children hL hC (by rw [mark_live hr] at hy; exact hy)
        (CapTableLemmas.mem_childrenOf.2 ⟨_, hx', hf hcx' hdf, hdn, hdr.symm⟩)
      unfold State.children at hs ⊢
      rw [mark_chainFrom hr, mark_filledCount hr,
        mark_field Entry.firstChild (fun _ => rfl) (by rw [mark_live hr] at hy; exact hy)]
      exact hs
    · have hys : s.live c.ref = true := by rw [mark_live hr] at hy; exact hy
      rw [mark_field Entry.lastChild (fun _ => rfl) hys, mark_live hr]
      exact RemoveChainLemmas.lc_none_or_live hC hys
  · obtain ⟨x, hx, hcx⟩ := mark_cells hr hc
    have := hP _ hx (hf hcx hfl)
    have hp : c.entry.path = x.path := by rcases hcx with h | h <;> rw [h]
    rw [CapLinkLemmas.pathOk_congr (s := s) (fun z _ => by rw [mark_live hr]) (fun z _ hz => by
      rw [mark_live hr, mark_field Entry.path (fun _ => rfl) hz])]
    unfold State.pathOk at this ⊢
    rw [hp]; exact this
  · obtain ⟨x, hx, hcx⟩ := mark_cells hr hc
    have := hA _ hx (hf hcx hfl)
    have hp : c.entry.path = x.path ∧ c.entry.kind = x.kind ∧ c.entry.object = x.object ∧
        c.entry.rights = x.rights ∧ c.entry.badge = x.badge := by
      rcases hcx with h | h <;> rw [h] <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    unfold State.attenuated at this ⊢
    rw [mark_nearest hr, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2]
    rcases CapLinkLemmas.nearest_isNone_or_live s x.path with ha | ha
    · simp [ha]
    · simp only [mark_field Entry.kind (fun _ => rfl) ha, mark_field Entry.object (fun _ => rfl) ha,
        mark_field Entry.rights (fun _ => rfl) ha, mark_field Entry.badge (fun _ => rfl) ha]
      exact this
  · obtain ⟨e, hd, -, hu⟩ := mark_set hr
    rw [hu] at hj ⊢
    have h1 := hN q hq j hj
    rw [holders_eq] at h1 ⊢
    have h2 := sum_countP_setEntry s (s.countsFor q j) (by rw [← deref?_eq]; exact hd)
      { e with revocation := .clear }
    have h3 : s.countsFor q j { e with revocation := .clear } = s.countsFor q j e := rfl
    rw [h3] at h2
    change s.countAt q j = ((s.setEntry r.process.toNat r.slot.toNat
      { e with revocation := .clear }).tables.map (·.countP (s.countsFor q j))).sum
    omega
  · obtain ⟨e, hd, -, hu⟩ := mark_set hr
    rw [hu, length_setEntry] at hp
    have := hU p hp
    rw [hu]
    unfold State.usageOk at this ⊢
    have h2 := filledIn_setEntry s (by rw [← deref?_eq]; exact hd) { e with revocation := .clear } p
    have h3 : ({ e with revocation := .clear } : Entry).filled = e.filled := rfl
    rw [h3] at h2
    have h4 : (s.setEntry r.process.toNat r.slot.toNat { e with revocation := .clear }).filledIn p =
        s.filledIn p := by omega
    rw [h4]; exact this
  · obtain ⟨x, hx, hcx⟩ := mark_cells hr hc
    rcases hcx with h | h
    · rw [h] at hm ⊢; exact hM _ hx hm
    · rw [h] at hm; cases hm
  · obtain ⟨x, hx, hcx⟩ := mark_cells hr hc
    have := hMv _ hx (hf hcx hfl)
    have hp : c.entry.path = x.path ∧ c.entry.moving = x.moving ∧ c.entry.state = x.state ∧
        c.ref = (⟨c.process, c.slot, x⟩ : Cell).ref := by
      rcases hcx with h | h <;>
        exact ⟨by rw [h], by rw [h], by rw [h], by show c.entry.ref _ _ = x.ref _ _; rw [h]; try rfl⟩
    unfold State.moveOk at this ⊢
    simp only [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, mark_reservedAt hr, mark_live hr] at this ⊢
    cases h1 : s.reservedAt x.moving <;> cases h2 : s.live (x.path.headD .none) <;>
      simp only [h1, h2, Bool.and_false, Bool.false_and, Bool.and_true, Bool.not_false,
        Bool.not_true, Bool.or_true, Bool.true_or, Bool.or_false] at this ⊢
    · exact this
    · rw [mark_field Entry.moving (fun _ => rfl) h2]; exact this
    · have hl := CapLinkLemmas.live_of_reservedAt h1
      rw [mark_field Entry.state (fun _ => rfl) hl, mark_field Entry.path (fun _ => rfl) hl]
      exact this
    · have hl := CapLinkLemmas.live_of_reservedAt h1
      rw [mark_field Entry.state (fun _ => rfl) hl, mark_field Entry.path (fun _ => rfl) hl,
        mark_field Entry.moving (fun _ => rfl) h2]
      exact this

end Mark

/-! ## The removal of leaves -/

theorem leafFrom_live {s : State} : ∀ (n : Nat) {q : EntryRef}, s.live q = true →
    s.live (s.leafFrom q n) = true
  | 0, _, h => h
  | n + 1, q, h => by
    unfold State.leafFrom
    split
    · split
      · rename_i hf; exact leafFrom_live n hf
      · exact h
    · exact h

/-- The leaf that a step removes next is live when the target has a child. -/
theorem leaf_live {s : State} {r : EntryRef} (h : s.hasChild r = true) :
    s.live (s.leafFrom r MAX_DEPTH) = true := by
  show s.live (s.leafFrom r (15 + 1)) = true
  unfold State.hasChild at h
  unfold State.leafFrom
  cases hd : s.deref? r with
  | none => rw [hd] at h; cases h
  | some e =>
    rw [hd] at h
    simp only [Option.any_some] at h
    simp only [h, ite_true]
    exact leafFrom_live 15 h

theorem removeLeaves_ok {s s' : State} {r : EntryRef} {n : Nat} {ks : List Key}
    (h : s.removeLeaves r (n + 1) = .ok (s', ks)) :
    (s.hasChild r = false ∧ s' = s) ∨ (s.hasChild r = true ∧ ∃ t ks',
      s.remove (s.leafFrom r MAX_DEPTH).process.toNat (s.leafFrom r MAX_DEPTH).slot.toNat = .ok t ∧
        t.removeLeaves r n = .ok (s', ks')) := by
  unfold State.removeLeaves at h
  split at h
  · rename_i hc
    right
    simp only at h
    rw [cap_bind_ok] at h
    obtain ⟨t, h1, h2⟩ := h
    rw [cap_bind_ok] at h2
    obtain ⟨⟨s'', ks'⟩, h3, h4⟩ := h2
    simp only [cap_pure_ok, Prod.mk.injEq] at h4
    obtain ⟨rfl, -⟩ := h4
    exact ⟨hc, t, ks', h1, h3⟩
  · rename_i hc
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    exact Or.inl ⟨by simpa using hc, h.1.symm⟩

/-- The removal of leaves keeps the invariants, removes one filled entry at least
when the target has a child, and marks none. -/
theorem removeLeaves_keeps {r : EntryRef} : ∀ (n : Nat) {s s' : State} {ks : List Key},
    s.WellFormed → s.Holds → s.removeLeaves r n = .ok (s', ks) →
      s'.WellFormed ∧ s'.Holds ∧
        s'.filledCount + (if 0 < n ∧ s.hasChild r = true then 1 else 0) ≤ s.filledCount ∧
        s'.markedCount ≤ s.markedCount
  | 0, s, s', ks, hw, hh, h => by
    simp only [State.removeLeaves, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact ⟨hw, hh, by simp, Nat.le_refl _⟩
  | n + 1, s, s', ks, hw, hh, h => by
    rcases removeLeaves_ok h with ⟨hc, rfl⟩ | ⟨hc, t, ks', h1, h2⟩
    · exact ⟨hw, hh, by simp [hc], Nat.le_refl _⟩
    · have hwt := remove_wellFormed hw h1
      obtain ⟨w', h', f', m'⟩ := removeLeaves_keeps n hwt (remove_holds hw hh h1) h2
      have hf := remove_filledCount hw h1
      have hl := leaf_live hc
      obtain ⟨-, x, hx, hxf, -⟩ := CapTableLemmas.live_iff.1 hl
      rw [← deref?_eq, hx] at hf
      simp only [Option.any_some, hxf, ite_true] at hf
      refine ⟨w', h', ?_, Nat.le_trans m' (remove_markedCount hw h1)⟩
      rw [ite_eq_left (⟨Nat.zero_lt_succ n, hc⟩ : 0 < n + 1 ∧ s.hasChild r = true)]
      split at f' <;> omega

/-! ## One step of the revocation -/

theorem revokeStep_ok {s s' : State} {r : EntryRef} {v : RevokeResult}
    (h : s.revokeStep r = .ok (s', v)) : ∃ n t ks, 0 < n ∧ s.removeLeaves r n = .ok (t, ks) ∧
      ((t.hasChild r = true ∧ s' = t) ∨
        (t.hasChild r = false ∧ s' = t.update r ({ · with revocation := .clear }))) := by
  unfold State.revokeStep at h
  cases hk : s.revokeStepKeyed r with
  | error e => rw [hk] at h; cases h
  | ok p =>
    obtain ⟨s'', v', ks'⟩ := p
    rw [hk] at h
    simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    unfold State.revokeStepKeyed at hk
    rw [cap_bind_ok] at hk
    obtain ⟨⟨t, ks⟩, h1, h2⟩ := hk
    refine ⟨_, t, ks, by decide, h1, ?_⟩
    simp only at h2
    split at h2
    · rename_i hc
      simp only [cap_pure_ok, Prod.mk.injEq] at h2
      exact Or.inl ⟨hc, h2.1.symm⟩
    · rename_i hc
      simp only [cap_pure_ok, Prod.mk.injEq] at h2
      exact Or.inr ⟨by simpa using hc, h2.1.symm⟩

/-- The state after the clearing of a mark: as before when the reference is
not live. -/
theorem clear_keeps {t : State} {r : EntryRef} (hw : t.WellFormed) (hh : t.Holds) :
    (t.update r ({ · with revocation := .clear })).WellFormed ∧
      (t.update r ({ · with revocation := .clear })).Holds ∧
      (t.update r ({ · with revocation := .clear })).filledCount = t.filledCount ∧
      (t.update r ({ · with revocation := .clear })).markedCount ≤ t.markedCount ∧
      (t.update r ({ · with revocation := .clear })).objects = t.objects ∧
      (t.update r ({ · with revocation := .clear })).counts = t.counts := by
  cases hr : t.live r
  · rw [update_of_not_live _ hr]; exact ⟨hw, hh, rfl, Nat.le_refl _, rfl, rfl⟩
  · obtain ⟨e, -, -, hu⟩ := mark_set hr
    exact ⟨mark_wellFormed hw hr, mark_holds hw hh hr, mark_filledCount hr, mark_markedCount hr,
      update_objects _ _ _, by rw [hu]; rfl⟩

/-- One step of the revocation keeps the state well-formed. -/
theorem revokeStep_wellFormed {s s' : State} {r : EntryRef} {v : RevokeResult}
    (hw : s.WellFormed) (hh : s.Holds) (h : s.revokeStep r = .ok (s', v)) : s'.WellFormed := by
  obtain ⟨_, t, ks, -, h1, h2⟩ := revokeStep_ok h
  obtain ⟨w, ht, -⟩ := removeLeaves_keeps _ hw hh h1
  rcases h2 with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact w
  · exact (clear_keeps w ht).1

/-- One step of the revocation keeps every functional invariant. -/
theorem revokeStep_holds {s s' : State} {r : EntryRef} {v : RevokeResult}
    (hw : s.WellFormed) (hh : s.Holds) (h : s.revokeStep r = .ok (s', v)) : s'.Holds := by
  obtain ⟨_, t, ks, -, h1, h2⟩ := revokeStep_ok h
  obtain ⟨w, ht, -⟩ := removeLeaves_keeps _ hw hh h1
  rcases h2 with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact ht
  · exact (clear_keeps w ht).2.1

/-- One step of the revocation removes one filled entry at least when the
target has a child, and adds none. -/
theorem revokeStep_filledCount {s s' : State} {r : EntryRef} {v : RevokeResult}
    (hw : s.WellFormed) (hh : s.Holds) (h : s.revokeStep r = .ok (s', v)) :
    s'.filledCount + (if s.hasChild r = true then 1 else 0) ≤ s.filledCount := by
  obtain ⟨n, t, ks, hn, h1, h2⟩ := revokeStep_ok h
  obtain ⟨w, ht, hf, -⟩ := removeLeaves_keeps _ hw hh h1
  simp only [hn, true_and] at hf
  rcases h2 with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact hf
  · rw [(clear_keeps w ht).2.2.1]; exact hf

/-- One step of the revocation marks no entry. -/
theorem revokeStep_markedCount {s s' : State} {r : EntryRef} {v : RevokeResult}
    (hw : s.WellFormed) (hh : s.Holds) (h : s.revokeStep r = .ok (s', v)) :
    s'.markedCount ≤ s.markedCount := by
  obtain ⟨_, t, ks, -, h1, h2⟩ := revokeStep_ok h
  obtain ⟨w, ht, -, hm⟩ := removeLeaves_keeps _ hw hh h1
  rcases h2 with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact hm
  · exact Nat.le_trans (clear_keeps w ht).2.2.2.1 hm

/-- One step of the revocation changes the object table and the counts only by
its deletions (`removeLeaves_ok`, `RemoveHoldsLemmas.remove_objects`). -/
theorem revokeStep_objects {s s' : State} {r : EntryRef} {v : RevokeResult}
    (hw : s.WellFormed) (hh : s.Holds) (h : s.revokeStep r = .ok (s', v)) :
    ∃ n t ks, 0 < n ∧ s.removeLeaves r n = .ok (t, ks) ∧ s'.objects = t.objects ∧
      s'.counts = t.counts := by
  obtain ⟨n, t, ks, hn, h1, h2⟩ := revokeStep_ok h
  obtain ⟨w, ht, -⟩ := removeLeaves_keeps _ hw hh h1
  refine ⟨n, t, ks, hn, h1, ?_⟩
  rcases h2 with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨(clear_keeps w ht).2.2.2.2.1, (clear_keeps w ht).2.2.2.2.2⟩

end Krepi.Proofs.Capabilities.RevokeStepLemmas
