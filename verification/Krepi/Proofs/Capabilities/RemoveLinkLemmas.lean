module

public import Krepi.Proofs.Capabilities.RemoveLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Capabilities.CapTableLemmas
import Krepi.Proofs.Capabilities.CapLinkLemmas
import Krepi.Proofs.Capabilities.CapTreeLemmas
import Krepi.Proofs.Capabilities.CapFillLemmas
import Krepi.Proofs.Capabilities.PlaceChildLemmas

/-!
# Capabilities: the deletion of an entry, its paths, attenuation and moves

On the tables after the deletion of a filled entry `E` (`delState`): a live
reference keeps its nearest live ancestor, or takes that of `E` when that was
`E` (`nearest_del`); the paths still match, every entry is still within its
nearest live ancestor, the references stay fresh, the moves match, the
marks keep their shape and the epochs and references to objects stay fresh.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Capabilities.RemoveLinkLemmas

open Krepi.Spec.Capabilities
open Krepi.Proofs.Capabilities.CapTableLemmas Krepi.Proofs.Capabilities.RemoveLemmas
open Krepi.Proofs.Capabilities.CapTreeLemmas Krepi.Proofs.Capabilities.PlaceChildLemmas

/-- The deletion of the filled entry `e` of slot `i` of table `p` on a state
where the references, links, children, paths and attenuation match. -/
structure Ctx (s : State) (p i : Nat) (e : Entry) : Prop extends At s p i e where
  refs : s.RefsFresh
  links : s.LinksMatch
  children : s.ChildrenListed
  paths : s.PathsMatch
  att : s.Attenuated

/-- A live reference is not among the live references of its own path. -/
theorem self_not_mem {s : State} (hp : s.PathsMatch) {z : EntryRef} (hz : s.live z = true) :
    z ∉ (s.entryOf z).path.filter s.live := by
  intro hm
  obtain ⟨k, hk, hkz⟩ := List.getElem_of_mem hm
  have h := pathOk_filter (pathOk_of_live hp hz) k hk
  rw [hkz] at h
  have := congrArg List.length h
  simp only [List.length_drop] at this
  omega

/-- The live references of a path after the deletion: those before, but `E`. -/
theorem filter_del {s : State} {p i : Nat} {e : Entry} (h : At s p i e) (l : List EntryRef) :
    l.filter (delState s p i e).live = (l.filter s.live).filter (· != e.ref p i) := by
  rw [List.filter_filter]
  congr 1; funext z; rw [h.live_del, Bool.and_comm]

theorem ne_none_of_live {s : State} {q : EntryRef} (h : s.live q = true) : q ≠ .none := by
  rintro rfl; rw [not_live_none] at h; cases h

namespace Ctx

variable {s : State} {p i : Nat} {e : Entry}

theorem pathOk (hc : Ctx s p i e) {y : EntryRef} (hy : s.live y = true) :
    s.pathOk (s.entryOf y) = true := pathOk_of_live hc.paths hy

theorem E_not_mem (hc : Ctx s p i e) : e.ref p i ∉ e.path.filter s.live := by
  have := self_not_mem hc.paths hc.live; rwa [hc.entryOf] at this

/-- The nearest live ancestor of `E` is not `E`. -/
theorem a_ne (hc : Ctx s p i e) : s.nearest e.path ≠ e.ref p i := by
  intro h
  rcases CapLinkLemmas.nearest_cases s e.path with h' | ⟨hl, hm⟩
  · rw [h] at h'
    have := (live_iff.1 hc.live).1
    rw [h'] at this; cases this
  · rw [h] at hl hm; exact hc.E_not_mem (List.mem_filter.2 ⟨hm, hl⟩)

theorem nearest_del_ne (h : At s p i e) {l : List EntryRef} (hn : s.nearest l ≠ e.ref p i) :
    (delState s p i e).nearest l = s.nearest l := by
  rw [nearest_eq_head, nearest_eq_head, filter_del h] at *
  cases hl : l.filter s.live with
  | nil => rfl
  | cons z r =>
    rw [hl] at hn
    simp only [List.head?_cons, Option.getD_some] at hn
    simp [hn]

theorem nearest_del (hc : Ctx s p i e) {y : EntryRef} (hy : s.live y = true) :
    (delState s p i e).nearest (s.entryOf y).path =
      if s.nearest (s.entryOf y).path = e.ref p i then s.nearest e.path
      else s.nearest (s.entryOf y).path := by
  split
  · rename_i hE
    have hpn := path_nearest (hc.pathOk hy) (by rw [hE]; exact ne_none_of_live hc.live)
    rw [nearest_eq_head, filter_del hc.toAt, hpn, hE, hc.entryOf, nearest_eq_head (l := e.path)]
    have hf : (e.path.filter s.live).filter (· != e.ref p i) = e.path.filter s.live :=
      List.filter_eq_self.2 fun z hz => by
        simp only [bne_iff_ne, ne_eq]; rintro rfl; exact hc.E_not_mem hz
    simp [hf]
  · rename_i hE; exact nearest_del_ne hc.toAt hE

theorem pathsMatch_del (hc : Ctx s p i e) : (delState s p i e).PathsMatch := by
  intro c hcm hfl
  obtain ⟨hy, -, hce⟩ := hc.filled_del hcm hfl
  have hp := hc.pathOk hy
  rw [hce]
  unfold State.pathOk at hp ⊢
  rw [(rmEntry_keep s p i e c.ref _).path]
  rw [List.all_eq_true] at hp ⊢
  intro qk hm
  have h1 := hp qk hm
  simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h1 ⊢
  rw [hc.live_del]
  cases hq : s.live qk.1
  · left; rfl
  · rw [hq] at h1
    simp only [Bool.true_and, bne_eq_false_iff_eq]
    by_cases hqE : qk.1 = e.ref p i
    · exact Or.inl hqE
    · right
      rw [hc.entryOf_del hq hqE, (rmEntry_keep ..).path, filter_del hc.toAt, filter_del hc.toAt]
      rcases h1 with h1 | h1
      · cases h1
      · rw [h1]

theorem holds_trans {a b c : Nat} (h1 : Rights.holds a b = true) (h2 : Rights.holds b c = true) :
    Rights.holds a c = true := by
  simp only [Rights.holds, beq_iff_eq] at *
  rw [← h2, Nat.and_assoc, h1]

theorem attenuated_del (hc : Ctx s p i e) : (delState s p i e).Attenuated := by
  intro c hcm hfl
  obtain ⟨hy, -, hce⟩ := hc.filled_del hcm hfl
  rw [hce]
  have k := rmEntry_keep s p i e c.ref (s.entryOf c.ref)
  obtain ⟨x, -, hxf, hxc, -, hx⟩ := live_cell hy
  have hA := hc.att _ hxc hxf
  rw [← hx] at hA
  have hAe := hc.att _ hc.mem hc.filled
  have tr : ∀ z, s.live z = true → z ≠ e.ref p i →
      (delState s p i e).entryOf z = rmEntry s p i e z (s.entryOf z) := fun z hz hne =>
    hc.entryOf_del hz hne
  unfold State.attenuated at hA hAe ⊢
  simp only at hA hAe ⊢
  rw [k.path, k.kind, k.object, k.rights, k.badge, hc.nearest_del hy]
  split
  · rename_i hE
    rw [hE] at hA
    simp only [(live_iff.1 hc.live).1, Bool.false_or, hc.entryOf, Bool.and_eq_true, beq_iff_eq] at hA
    rcases CapLinkLemmas.nearest_isNone_or_live s e.path with ha | ha
    · simp [ha]
    · have kk := rmEntry_keep s p i e (s.nearest e.path) (s.entryOf (s.nearest e.path))
      simp only [(live_iff.1 ha).1, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hAe ⊢
      rw [tr _ ha hc.a_ne, kk.kind, kk.object, kk.rights, kk.badge]
      obtain ⟨⟨⟨g1, g2⟩, g3⟩, g4⟩ := hAe
      obtain ⟨⟨⟨f1, f2⟩, f3⟩, f4⟩ := hA
      refine ⟨⟨⟨g1.trans f1, g2.trans f2⟩, holds_trans g3 f3⟩, ?_⟩
      simp only [Bool.or_eq_true, beq_iff_eq] at g4 f4 ⊢
      rcases g4 with g4 | g4
      · exact Or.inl g4
      · rcases f4 with f4 | f4
        · rw [g4, f4]; exact Or.inl rfl
        · exact Or.inr (g4.trans f4)
  · rename_i hE
    rcases CapLinkLemmas.nearest_isNone_or_live s (s.entryOf c.ref).path with ha | ha
    · simp [ha]
    · have kk := rmEntry_keep s p i e (s.nearest (s.entryOf c.ref).path)
        (s.entryOf (s.nearest (s.entryOf c.ref).path))
      rw [tr _ ha hE, kk.kind, kk.object, kk.rights, kk.badge]
      exact hA

theorem fresh_liveOr {q : EntryRef} (h : s.fresh q = true) : s.fresh (s.liveOr q) = true := by
  unfold State.liveOr; split
  · exact h
  · rfl

theorem refsFresh_del (hc : Ctx s p i e) : (delState s p i e).RefsFresh := by
  intro c hcm hfl q hq
  obtain ⟨hy, -, hce⟩ := hc.filled_del hcm hfl
  apply hc.fresh_del
  have hx := refsFresh_of_live hc.refs hy
  have he := refsFresh_of_live hc.refs hc.live
  rw [hc.entryOf] at he
  have hfr : ∀ q, (q ∈ (s.entryOf c.ref).refs ∨ q ∈ e.refs ∨ q = s.liveOr e.previous ∨
      q = s.liveOr e.next ∨ q = .none) → s.fresh q = true := by
    rintro q (h | h | rfl | rfl | rfl)
    · exact hx q h
    · exact he q h
    · exact fresh_liveOr (he _ (by simp [Entry.refs]))
    · exact fresh_liveOr (he _ (by simp [Entry.refs]))
    · rfl
  rw [hce] at hq
  simp only [Entry.refs, List.mem_cons] at hq
  apply hfr
  rcases hq with rfl | rfl | rfl | rfl | rfl | h
  · rw [rmEntry_moving]; split <;> simp [Entry.refs]
  · rw [rmEntry_previous]; repeat' split
    all_goals simp [Entry.refs]
  · rw [rmEntry_next]; repeat' split
    all_goals simp [Entry.refs]
  · rw [rmEntry_firstChild]; repeat' split
    all_goals simp [Entry.refs]
  · rw [rmEntry_lastChild]; repeat' split
    all_goals simp [Entry.refs]
  · rw [(rmEntry_keep s p i e c.ref _).path] at h; simp [Entry.refs, h]

theorem movesMatch_del (h : At s p i e) (hMv : ∀ c ∈ s.cells, c.entry.filled = true →
    c.ref ≠ e.ref p i → s.moveOk c = true) : (delState s p i e).MovesMatch := by
  intro c hcm hfl
  obtain ⟨hy, hne, hce⟩ := h.filled_del hcm hfl
  obtain ⟨x, -, hxf, hxc, hxr, hx⟩ := live_cell hy
  have hm := hMv _ hxc hxf (by rw [hxr]; exact hne)
  have k := rmEntry_keep s p i e c.ref (s.entryOf c.ref)
  unfold State.moveOk at hm ⊢
  simp only at hm ⊢
  rw [hxr] at hm
  simp only [← hx] at hm
  rw [hce, k.path, k.1, rmEntry_moving, h.reservedAt_del, h.live_del]
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', bne_iff_ne,
    ne_eq] at hm ⊢
  obtain ⟨hm1, hm2⟩ := hm
  refine ⟨?_, ?_⟩
  · split
    · exact Or.inl rfl
    · rename_i hcnd
      rcases hm1 with hm1 | ⟨⟨⟨hu, hr⟩, hs⟩, hp⟩
      · exact Or.inl hm1
      · right
        have hmE : (s.entryOf c.ref).moving ≠ e.ref p i := by
          intro hE
          rw [hE, h.entryOf] at hs hp
          refine hcnd ⟨hs, hE, ?_⟩
          rw [List.headD_eq_head?_getD, hp]; rfl
        have hl := CapLinkLemmas.live_of_reservedAt hr
        have kk := rmEntry_keep s p i e (s.entryOf c.ref).moving (s.entryOf (s.entryOf c.ref).moving)
        rw [h.entryOf_del hl hmE, kk.1, kk.path]
        exact ⟨⟨⟨hu, hr, hmE⟩, hs⟩, hp⟩
  · rcases hm2 with (hm2 | hm2) | hm2
    · exact Or.inl (Or.inl hm2)
    · exact Or.inl (Or.inr (by rw [hm2]; rfl))
    · by_cases hl : s.live ((s.entryOf c.ref).path.headD .none) = true
      · by_cases hsE : (s.entryOf c.ref).path.headD .none = e.ref p i
        · exact Or.inl (Or.inr (by rw [hsE, bne_self_eq_false, Bool.and_false]))
        · right
          rw [h.entryOf_del hl hsE, rmEntry_moving]
          split
          · rename_i hcnd; exact absurd (hm2.symm.trans hcnd.2.1) hne
          · exact hm2
      · exact Or.inl (Or.inr (by rw [Bool.not_eq_true] at hl; rw [hl, Bool.false_and]))

theorem marksShaped_del (h : At s p i e) (hM : s.MarksShaped) : (delState s p i e).MarksShaped := by
  intro c hcm hr
  rcases h.cells_del hcm with ⟨-, -, he⟩ | ⟨-, x, hx, k, kf⟩
  · rw [he, deleted_revocation] at hr; cases hr
  · cases hf : c.entry.filled
    · rw [kf (by rw [← k.filled]; exact hf)] at hr ⊢; exact hM _ hx hr
    · obtain ⟨hy, -, hce⟩ := h.filled_del hcm hf
      obtain ⟨x', -, hxf, hxc, hxr, hx'⟩ := live_cell hy
      have k' := rmEntry_keep s p i e c.ref (s.entryOf c.ref)
      rw [hce, k'.revocation, hx'] at hr
      have := hM _ hxc hr
      rw [hce, k'.1, rmEntry_moving, hx']
      refine ⟨this.1, ?_⟩
      split
      · rfl
      · exact this.2

theorem epochsMatch_del (h : At s p i e) (hE : s.EpochsMatch) : (delState s p i e).EpochsMatch := by
  have ho : (delState s p i e).objects = s.objects := (kept_rmState s p i e).objects
  intro c hcm
  have he := hE _ h.mem
  rcases h.cells_del hcm with ⟨h1, h2, h3⟩ | ⟨-, x, hx, k, -⟩
  · unfold State.epochOk at he ⊢
    rw [ho, h1, h3, deleted_epoch, deleted_filled]
    split <;> simp_all
  · have hx' := hE _ hx
    unfold State.epochOk at hx' ⊢
    rw [ho, k.filled, k.2.2.1]; exact hx'

theorem objectsFresh_del (h : At s p i e) (hO : s.ObjectsFresh) : (delState s p i e).ObjectsFresh := by
  have ho : (delState s p i e).objects = s.objects := (kept_rmState s p i e).objects
  intro c hcm hfl
  rcases h.cells_del hcm with ⟨-, -, h3⟩ | ⟨-, x, hx, k, -⟩
  · rw [h3, deleted_filled] at hfl; cases hfl
  · have hx' := hO _ hx (by rw [← k.filled]; exact hfl)
    unfold State.objectFresh at hx' ⊢
    rw [ho, k.kind, k.object]; exact hx'

end Ctx

end Krepi.Proofs.Capabilities.RemoveLinkLemmas
