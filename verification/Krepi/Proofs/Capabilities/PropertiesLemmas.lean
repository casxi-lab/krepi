module

public import Krepi.SpecProperties.Capabilities.Invariants
public import Krepi.Proofs.Capabilities.PlaceLinkLemmas
public import Krepi.Proofs.Capabilities.RemoveLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Objects.TableLemmas
import Krepi.Proofs.Capabilities.CapTableLemmas
import Krepi.Proofs.Capabilities.CapFrameLemmas
import Krepi.Proofs.Capabilities.CapTreeLemmas
import Krepi.Proofs.Capabilities.CapUpdateLemmas
import Krepi.Proofs.Capabilities.CapChainLemmas
import Krepi.Proofs.Capabilities.PlaceLemmas
import Krepi.Proofs.Capabilities.RemoveHoldsLemmas
import Krepi.Proofs.Capabilities.CloseLemmas
import Krepi.Proofs.Capabilities.DeriveLemmas
import Krepi.Proofs.Capabilities.ReserveLemmas
import Krepi.Proofs.Capabilities.RevokeStepLemmas
import Krepi.Proofs.Capabilities.RevokeLemmas
import Krepi.Proofs.Capabilities.ComposedKernelLemmas

/-!
# Capabilities: lemmas for the properties

The view of the target after `derive`, `copy` and `reserve` (`place_view`);
`close` and the view of its slot (`close_refused`); the filled entries after a
call of `revoke` and a step of a teardown, with no well-formedness
(`revoke_fc`, `td_facts`); and the cores of three properties on reachable
states, with the invariants in place of reachability (`revokeEmpties_core`,
`countIsHolders_core`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Capabilities.PropertiesLemmas

open Krepi.Spec.Capabilities
open Krepi.Spec.Objects (Kind ObjectRef Pool)
open Krepi.Proofs.Capabilities.CapTableLemmas Krepi.Proofs.Capabilities.RemoveLemmas
open Krepi.Proofs.Capabilities.CapUpdateLemmas
open Krepi.Proofs.Capabilities.RemoveHoldsLemmas Krepi.Proofs.Capabilities.RevokeStepLemmas

variable {s s' t u : State}

/-! ## Views -/

/-- A view is unfilled when no entry of its slot at the generation of the process is filled. -/
theorem view_filled {p : ObjectRef} {i : Nat} : (s.view p i).filled = false ↔
    ∀ x, s.entry? p.slot.toNat i = some x → x.epoch = p.generation → x.filled = false := by
  unfold State.view
  cases hx : s.entry? p.slot.toNat i with
  | none => simp [Entry.cleared, Entry.filled]
  | some x => by_cases he : x.epoch = p.generation <;> simp [he, Entry.cleared, Entry.filled]

/-- The target of `place`, as its process sees it after `place` and any kept change. -/
theorem place_view {proc : ObjectRef} {i : Nat} {c : Capability} {parent R : EntryRef}
    (ht : s.checkTarget proc i = .ok ()) (h : s.place proc i c parent = .ok (s', R))
    (hk : Kept s' u) : Keep (PlaceLemmas.placed s proc i c (PlaceLinkLemmas.prevOf s parent))
      (u.view proc i) := by
  have hs : (s.entry? proc.slot.toNat i).isSome := by
    cases hx : s.entry? proc.slot.toNat i
    · have := (PlaceLemmas.checkTarget_ok ht).2; simp [State.view, hx, Entry.cleared] at this
    · rfl
  have k1 := ((Kept.refl ({ s' with tables := (s.setEntry proc.slot.toNat i (PlaceLemmas.placed s
    proc i c (PlaceLinkLemmas.prevOf s parent))).tables } : State)).update
    (q := PlaceLinkLemmas.prevOf s parent) (f := PlaceLinkLemmas.linkPrev R)
    (fun _ => keep_refl _)).update (q := parent)
    (f := PlaceLinkLemmas.linkParent R (PlaceLinkLemmas.firstOf s parent)) (fun _ => keep_refl _)
  rw [← PlaceLinkLemmas.place_eq h] at k1
  obtain ⟨y, hy, k, -⟩ := (k1.trans hk).entry _ _ _ (entry?_setEntry_self (s := s) _ hs)
  rw [PlaceLemmas.view_eq hy]
  simp only [k.2.2.1, PlaceLemmas.placed, ↓reduceIte]
  exact k

/-! ## Deletions without well-formedness -/

/-- A deletion: at most one fewer filled entry, the deleted entry in its slot, and no
view of a slot filled that was not, nor that of the slot deleted. -/
theorem rm_facts {q j : Nat} (h : s.remove q j = .ok s') :
    s'.filledCount ≤ s.filledCount ∧ s.filledCount ≤ s'.filledCount + 1 ∧
      (∀ e, s.entry? q j = some e → e.filled = true → s'.entry? q j = some e.deleted) ∧
      ∀ (p : ObjectRef) (i : Nat), (s.view p i).filled = false ∨ (p.slot.toNat = q ∧ i = j) →
        (s'.view p i).filled = false := by
  rcases remove_cases h with ⟨rfl, hn⟩ | ⟨e, he, hf, s3, h3, hd⟩
  · refine ⟨Nat.le_refl _, Nat.le_add_right _ _, fun e he hf => by simp [he, hf] at hn, ?_⟩
    rintro p i (hv | ⟨rfl, rfl⟩)
    · exact hv
    · refine view_filled.2 fun x hx _ => ?_
      rw [hx] at hn; simpa using hn
  · have t1 := (remove_tables hf h3 hd).1
    have hk := kept_rmState s q j e
    obtain ⟨y, hy, k, -⟩ := hk.entry q j e he
    have hsum := sum_countP_setEntry (rmState s q j e) Entry.filled hy e.deleted
    rw [hk.sum (fun _ _ k => k.filled), k.filled, hf, deleted_filled] at hsum
    have hfc : s'.filledCount + 1 = s.filledCount := by
      rw [CapFrameLemmas.filledCount_of_tables t1, filledCount_eq, filledCount_eq]
      simpa [delState] using hsum
    have hent : s'.entry? = (delState s q j e).entry? := CapFrameLemmas.entry?_of_tables t1
    refine ⟨by omega, by omega, fun e' he' _ => ?_, fun p i hv => view_filled.2 fun x hx hxe => ?_⟩
    · rw [he] at he'; cases he'
      rw [hent, delState, entry?_setEntry_self _ (by rw [hy]; rfl)]
    · rw [hent, delState, entry?_setEntry] at hx
      split at hx
      · cases hx; exact deleted_filled e
      · rename_i hne
        obtain ⟨x0, hx0, k0, -⟩ := hk.entry' hx
        rw [k0.filled]
        rcases hv with hv | ⟨h1, h2⟩
        · exact view_filled.1 hv x0 hx0 (by rw [← k0.2.2.1]; exact hxe)
        · exact absurd ⟨h1, h2, by rw [hy]; rfl⟩ hne

/-- An update that keeps whether entries are filled keeps the filled entries. -/
theorem upd_fc {q : EntryRef} {f : Entry → Entry} (hf : ∀ x, (f x).filled = x.filled) :
    (s.update q f).filledCount = s.filledCount := by
  cases hq : s.live q
  · rw [update_of_not_live f hq]
  · obtain ⟨e, hd, hu⟩ := update_of_live f hq
    have := sum_countP_setEntry s Entry.filled (by rw [← deref?_eq]; exact hd) (f e)
    rw [hf] at this; rw [hu, filledCount_eq, filledCount_eq]; omega

theorem leaves_fc {r : EntryRef} : ∀ (n : Nat) {s s' : State} {ks : List Key},
    s.removeLeaves r n = .ok (s', ks) →
      s'.filledCount ≤ s.filledCount ∧ s.filledCount ≤ s'.filledCount + n
  | 0, _, _, _, h => by
    simp only [State.removeLeaves, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]; omega
  | n + 1, _, _, _, h => by
    rcases removeLeaves_ok h with ⟨-, rfl⟩ | ⟨-, t, ks', h1, h2⟩
    · omega
    · have := rm_facts h1; have := leaves_fc n h2; omega

/-- One step of a revocation removes at most 4 filled entries and fills none. -/
theorem step_fc {r : EntryRef} {v : RevokeResult} (h : s.revokeStep r = .ok (s', v)) :
    s'.filledCount ≤ s.filledCount ∧ s.filledCount ≤ s'.filledCount + 4 := by
  unfold State.revokeStep at h
  cases hk : s.revokeStepKeyed r with
  | error e => rw [hk] at h; cases h
  | ok x =>
    obtain ⟨s'', v', ks'⟩ := x
    rw [hk] at h
    simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    unfold State.revokeStepKeyed at hk
    obtain ⟨⟨t, ks⟩, h1, h2⟩ := cap_bind_ok.1 hk
    have := leaves_fc 4 h1
    simp only at h2
    split at h2 <;> simp only [cap_pure_ok, Prod.mk.injEq] at h2 <;> obtain ⟨rfl, -⟩ := h2
    · exact this
    · rw [upd_fc]; exact this; exact fun _ => rfl

/-- A call of `revoke` removes at most 4 filled entries and fills none. -/
theorem revoke_fc {a : ObjectRef} {hd : UInt64} {v : RevokeResult}
    (h : s.revoke a hd = .ok (s', v)) :
    s'.filledCount ≤ s.filledCount ∧ s.filledCount ≤ s'.filledCount + 4 := by
  obtain ⟨i, e, -, h2⟩ := RevokeLemmas.revoke_ok h
  rcases h2 with ⟨-, h2⟩ | ⟨-, -, rfl, -⟩ | ⟨-, rfl, -⟩
  · exact step_fc h2
  · rw [upd_fc]; omega; exact fun _ => rfl
  · omega

/-- The deletions of the filled entries of a list of slots of `p`, by a function `f`
with the recursion of a step of a teardown: the slots of the list are left unfilled,
no unfilled view is filled, and at most one filled entry goes for each slot. -/
theorem slots_facts {p : ObjectRef}
    {f : State → ObjectRef → List Nat → Except CapabilityError (State × List Key)}
    (h0 : ∀ s, f s p [] = .ok (s, []))
    (h1 : ∀ s i is, f s p (i :: is) = if (s.view p i).filled then do
      let s' ← s.remove p.slot.toNat i
      let (s'', ks) ← f s' p is
      pure (s'', s.removeKeys p.slot.toNat i ++ ks) else f s p is) :
    ∀ (l : List Nat) {s s' : State} {ks : List Key}, f s p l = .ok (s', ks) →
      (∀ i, i ∈ l ∨ (s.view p i).filled = false → (s'.view p i).filled = false) ∧
        s'.filledCount ≤ s.filledCount ∧ s.filledCount ≤ s'.filledCount + l.length
  | [], _, _, _, h => by
    rw [h0, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact ⟨fun i hi => hi.resolve_left List.not_mem_nil, Nat.le_refl _, Nat.le_add_right _ _⟩
  | i :: is, s, _, _, h => by
    rw [h1] at h
    split at h
    · obtain ⟨t, h2, h3⟩ := cap_bind_ok.1 h
      obtain ⟨⟨u, ks'⟩, h4, h5⟩ := cap_bind_ok.1 h3
      simp only [cap_pure_ok, Prod.mk.injEq] at h5
      obtain ⟨rfl, -⟩ := h5
      obtain ⟨a1, a2, -, a4⟩ := rm_facts h2
      obtain ⟨b1, b2, b3⟩ := slots_facts h0 h1 is h4
      refine ⟨fun j hj => b1 j ?_, by omega, by simp only [List.length_cons]; omega⟩
      rcases hj with hj | hj
      · rcases List.mem_cons.1 hj with rfl | hj
        · exact Or.inr (a4 p j (Or.inr ⟨rfl, rfl⟩))
        · exact Or.inl hj
      · exact Or.inr (a4 p j (Or.inl hj))
    · rename_i hv
      obtain ⟨b1, b2, b3⟩ := slots_facts h0 h1 is h
      refine ⟨fun j hj => b1 j ?_, b2, by simp only [List.length_cons]; omega⟩
      rcases hj with hj | hj
      · rcases List.mem_cons.1 hj with rfl | hj
        · exact Or.inr (by simpa using hv)
        · exact Or.inl hj
      · exact Or.inr hj

/-- A step of a teardown removes at most 4 filled entries and fills none; without a
pending target it leaves its slots unfilled, as the process sees them. -/
theorem td_facts {p : ObjectRef} {next : UInt64} {v : TeardownResult}
    (h : s.teardownStep p next = .ok (s', v)) :
    s'.filledCount ≤ s.filledCount ∧ s.filledCount ≤ s'.filledCount + 4 ∧
      (s.pendingTarget? p next.toNat = none →
        ∀ i ∈ List.range' next.toNat (min 4 (s.slots - next.toNat)),
          (s'.view p i).filled = false) := by
  unfold State.teardownStep at h
  cases hk : s.teardownStepKeyed p next with
  | error e => rw [hk] at h; cases h
  | ok x =>
    obtain ⟨s'', v', ks⟩ := x
    rw [hk] at h
    simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    unfold State.teardownStepKeyed at hk
    simp only at hk
    obtain ⟨-, hk⟩ := DeriveLemmas.ite_throw_ok hk
    split at hk
    · rename_i i hi
      obtain ⟨⟨t, w, ks'⟩, h2, h3⟩ := cap_bind_ok.1 hk
      simp only [cap_pure_ok, Prod.mk.injEq] at h3
      obtain ⟨rfl, -, -⟩ := h3
      have := step_fc (r := refAt p i (s.view p i).generation) (v := w)
        (by unfold State.revokeStep; rw [h2]; rfl)
      exact ⟨this.1, this.2, fun hn => by rw [hn] at hi; cases hi⟩
    · obtain ⟨⟨t, ks'⟩, h2, h3⟩ := cap_bind_ok.1 hk
      simp only [cap_pure_ok, Prod.mk.injEq] at h3
      obtain ⟨rfl, -, -⟩ := h3
      suffices hs : (∀ i, i ∈ List.range' next.toNat (min 4 (s.slots - next.toNat)) ∨
          (s.view p i).filled = false → (t.view p i).filled = false) ∧
          t.filledCount ≤ s.filledCount ∧ s.filledCount ≤ t.filledCount +
            (List.range' next.toNat (min 4 (s.slots - next.toNat))).length by
        refine ⟨hs.2.1, ?_, fun _ i hi => hs.1 i (Or.inl hi)⟩
        have := hs.2.2; simp only [List.length_range'] at this; omega
      refine slots_facts ?_ ?_ _ h2 <;> intros <;> rfl

/-! ## `close` -/

/-- After `close`, every lookup of the handle fails, and its slot is empty at a higher
generation or retired. -/
theorem close_refused {a : ObjectRef} {hd : UInt64} (h : s.close a hd = .ok s') :
    (∀ (k : Kind) (rt : UInt8), ∃ e, s'.lookup a hd k rt = .error e) ∧
      ((s'.view a (Handle.slot hd)).state = .empty ∧
          Handle.generation hd < (s'.view a (Handle.slot hd)).generation.toNat ∨
        (s'.view a (Handle.slot hd)).state = .retired) := by
  obtain ⟨i, e, h1, h2⟩ := CloseLemmas.close_ok h
  obtain ⟨rfl, -, he, hep, hu, hg, -⟩ := CloseLemmas.resolveHandle_ok h1
  have hd' := (rm_facts h2).2.2.1 e he (by unfold Entry.filled; rw [hu])
  refine ⟨fun k rt => ?_, ?_⟩
  · cases hl : s'.lookup a hd k rt with
    | error x => exact ⟨x, rfl⟩
    | ok x =>
      unfold State.lookup at hl
      obtain ⟨⟨i', e'⟩, h3, -⟩ := cap_bind_ok.1 hl
      obtain ⟨rfl, -, he', -, hu', -⟩ := CloseLemmas.resolveHandle_ok h3
      rw [hd'] at he'; cases he'
      unfold Entry.deleted at hu'; split at hu' <;> cases hu'
  · rw [PlaceLemmas.view_eq hd']
    simp only [deleted_epoch, hep, ↓reduceIte]
    unfold Entry.deleted
    split
    · rename_i hlt
      exact Or.inl ⟨rfl, by show _ < (e.generation + 1).toNat; rw [deleted_gen_succ hlt]; omega⟩
    · exact Or.inr rfl

/-! ## Rights -/

theorem derive_rights {a : ObjectRef} {src rights slot badge hd : UInt64}
    (h : s.derive a src rights slot badge = .ok (s', hd)) :
    let se := s.view a (Handle.slot src); let e := s'.view a slot.toNat
    e.kind = se.kind ∧ e.object = se.object ∧ Rights.holds se.rights.toNat e.rights.toNat = true ∧
      (e.badge = se.badge ∨ se.badge = 0) := by
  dsimp only
  obtain ⟨hwf, -, si, se, src', path, R, h1, hb, ht, -, hp⟩ := DeriveLemmas.derive_ok h
  obtain ⟨rfl, -, he, hep, -, -, hr, -⟩ := CloseLemmas.resolveHandle_ok h1
  have k := place_view ht hp (Kept.refl _)
  rw [PlaceLemmas.view_eq he]
  simp only [hep, ↓reduceIte]
  refine ⟨k.kind, k.object, by rw [k.rights]; exact (DeriveLemmas.mask_ok hwf hr).2, ?_⟩
  rw [k.badge]
  rcases DeriveLemmas.derive_badge hb with h | h
  · exact Or.inl h
  · exact Or.inr h.2

theorem copy_rights {a : ObjectRef} {src slot hd : UInt64} (h : s.copy a src slot = .ok (s', hd)) :
    let se := s.view a (Handle.slot src); let e := s'.view a slot.toNat
    e.kind = se.kind ∧ e.object = se.object ∧ e.rights = se.rights ∧ e.badge = se.badge := by
  dsimp only
  obtain ⟨-, si, se, src', path, R, h1, ht, -, hp⟩ := DeriveLemmas.copy_ok h
  obtain ⟨rfl, -, he, hep, -⟩ := CloseLemmas.resolveHandle_ok h1
  have k := place_view ht hp (Kept.refl _)
  rw [PlaceLemmas.view_eq he]
  simp only [hep, ↓reduceIte]
  exact ⟨k.kind, k.object, k.rights, k.badge⟩

theorem reserve_rights {a b : ObjectRef} {src rights slot : UInt64} {m : TransferMode}
    {r : EntryRef} (h : s.reserve a src rights m b slot = .ok (s', r)) :
    let se := s.view a (Handle.slot src); let e := s'.view b slot.toNat
    e.kind = se.kind ∧ e.object = se.object ∧ Rights.holds se.rights.toNat e.rights.toNat = true ∧
      e.badge = se.badge := by
  dsimp only
  obtain ⟨hwf, -, si, se, src', path, s1, h1, ht, -, hp, hm⟩ := ReserveLemmas.reserve_ok h
  obtain ⟨rfl, -, he, hep, -, -, hr, -⟩ := CloseLemmas.resolveHandle_ok h1
  have hk : Kept s1 s' := by
    rcases hm with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact Kept.refl _
    · exact (Kept.refl _).update fun _ => keep_refl _
  have k := place_view ht hp hk
  rw [PlaceLemmas.view_eq he]
  simp only [hep, ↓reduceIte]
  exact ⟨k.kind, k.object, by rw [k.rights]; exact (DeriveLemmas.mask_ok hwf hr).2, k.badge⟩

/-! ## Revocation -/

/-- A call of `revoke` that completes: the removal of leaves below the target with no
child left and its mark cleared, or completion at once of an unmarked target. -/
theorem revoke_done {a : ObjectRef} {hd : UInt64} (h : s.revoke a hd = .ok (s', .complete)) :
    ∃ i e, s.resolveHandle a hd .revoke = .ok (i, e) ∧
      ((∃ n t ks, s.removeLeaves (refAt a i e.generation) n = .ok (t, ks) ∧
        t.hasChild (refAt a i e.generation) = false ∧
        s' = t.update (refAt a i e.generation) ({ · with revocation := .clear })) ∨
      (e.revocation = .clear ∧ s.hasChild (refAt a i e.generation) = false ∧ s' = s)) := by
  unfold State.revoke at h
  obtain ⟨⟨i, e⟩, h1, h2⟩ := cap_bind_ok.1 h
  refine ⟨i, e, h1, ?_⟩
  simp only at h2
  split at h2
  · obtain ⟨n, t, ks, -, h3, ⟨-, -, h4⟩ | ⟨hc, rfl, -⟩⟩ := RevokeLemmas.revokeStep_res h2
    · cases h4
    · exact Or.inl ⟨n, t, ks, h3, hc, rfl⟩
  · split at h2 <;> simp only [cap_pure_ok, Prod.mk.injEq] at h2
    · cases h2.2
    · rename_i hr hc
      exact Or.inr ⟨by cases hx : e.revocation <;> simp_all, by simpa using hc, h2.1.symm⟩

/-- A live first child of a live entry is one deeper. -/
theorem depth_child (hh : s.Holds) {q : EntryRef} (hq : s.live q = true)
    (hf : s.live (s.entryOf q).firstChild = true) :
    ((s.entryOf q).path.filter s.live).length + 1 =
      ((s.entryOf (s.entryOf q).firstChild).path.filter s.live).length := by
  obtain ⟨c, -, -, hcr, hce, hl⟩ := CapTreeLemmas.linkFacts_of_live hh.2.2.2.1 hq
  have hn := hl.first
  rw [hce, hcr] at hn
  rcases hn with hn | ⟨-, hn⟩
  · rw [hn] at hf; cases hf
  obtain ⟨x, -, hxf, hxc, -, hxe⟩ := live_cell hf
  have hp := hh.2.2.2.2.2.1 _ hxc hxf
  rw [← hxe] at hp
  rw [← CapTreeLemmas.depth_nearest hp (by rw [hn]; intro h0; rw [h0] at hq; cases hq), hn]

theorem depth_leaf (hh : s.Holds) : ∀ (n : Nat) {q : EntryRef}, s.live q = true →
    ((s.entryOf q).path.filter s.live).length ≤
      ((s.entryOf (s.leafFrom q n)).path.filter s.live).length
  | 0, _, _ => Nat.le_refl _
  | n + 1, q, hq => by
    obtain ⟨e, hd, -, -, -, he⟩ := live_cell hq
    unfold State.leafFrom
    rw [hd]
    dsimp only
    split
    · rename_i hf
      rw [← he] at hf ⊢
      have := depth_child hh hq hf; have := depth_leaf hh n hf; omega
    · exact Nat.le_refl _

/-- The leaf that a step removes is not the target. -/
theorem leaf_ne (hh : s.Holds) {r : EntryRef} (hr : s.live r = true) (hc : s.hasChild r = true) :
    s.leafFrom r MAX_DEPTH ≠ r := by
  obtain ⟨e, hd, -, -, -, he⟩ := live_cell hr
  unfold State.hasChild at hc
  rw [hd, Option.any_some, ← he] at hc
  have h1 := depth_child hh hr hc
  have h2 := depth_leaf hh 15 hc
  have h3 : s.leafFrom r MAX_DEPTH = s.leafFrom (s.entryOf r).firstChild 15 := by
    show s.leafFrom r (15 + 1) = _
    conv => lhs; unfold State.leafFrom
    rw [hd]; dsimp only; rw [← he]; simp [hc]
  intro h4; rw [← h3, h4] at h2; omega

/-- The removal of leaves below a live target keeps it live. -/
theorem leaves_live {r : EntryRef} : ∀ (n : Nat) {s s' : State} {ks : List Key}, s.WellFormed →
    s.Holds → s.live r = true → s.removeLeaves r n = .ok (s', ks) → s'.live r = true
  | 0, _, _, _, _, _, hl, h => by
    simp only [State.removeLeaves, Except.ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact hl
  | n + 1, s, _, _, hw, hh, hl, h => by
    rcases removeLeaves_ok h with ⟨-, rfl⟩ | ⟨hc, t, ks', h1, h2⟩
    · exact hl
    refine leaves_live n (remove_wellFormed hw h1) (remove_holds hw hh h1) ?_ h2
    obtain ⟨x, hx, hxf, -, -, -⟩ := live_cell (leaf_live hc)
    rcases remove_cases h1 with ⟨-, hn⟩ | ⟨e, he, hf, s3, h3, hd⟩
    · rw [← deref?_eq, hx] at hn; simp [hxf] at hn
    have hA : At s _ _ e := ⟨hw, he, hf⟩
    rw [CapFrameLemmas.live_of_tables (remove_tables hf h3 hd).1, hA.live_del, hl,
      ← hA.eq_of_live (leaf_live hc) rfl rfl]
    simpa using (leaf_ne hh hl hc).symm

/-- No filled entry has in its path a live entry without a live first child. -/
theorem no_desc (hh : s.Holds) {r : EntryRef} (hr : s.live r = true) (hc : s.hasChild r = false) :
    ∀ (n : Nat) (c : Cell), c ∈ s.cells → c.entry.filled = true →
      (c.entry.path.filter s.live).length ≤ n → r ∉ c.entry.path
  | n, c, hcc, hf, hn, hm => by
    have hpo := hh.2.2.2.2.2.1 c hcc hf
    have hal : s.live (s.nearest c.entry.path) = true := by
      unfold State.nearest
      cases hx : c.entry.path.find? s.live with
      | none => exact absurd hr (by simpa using List.find?_eq_none.1 hx r hm)
      | some x => exact List.find?_some hx
    have hne : s.nearest c.entry.path ≠ .none := fun h0 => by rw [h0] at hal; cases hal
    have hmem : r ∈ c.entry.path.filter s.live := List.mem_filter.2 ⟨hm, hr⟩
    have hdn := CapTreeLemmas.depth_nearest hpo hne
    rw [CapTreeLemmas.path_nearest hpo hne] at hmem
    rcases List.mem_cons.1 hmem with h1 | h1
    · obtain ⟨er, hdr, hfr, hcr, hrr, her⟩ := live_cell hr
      have hcR := CapTreeLemmas.childrenOk_iff.1 (hh.2.2.2.2.1 _ hcr hfr)
      rw [hrr] at hcR
      have hin : c.ref ∈ s.childrenOf r := List.mem_map.2
        ⟨c, List.mem_filter.2 ⟨List.mem_filter.2 ⟨hcc, hf⟩, by simp [← h1]⟩, rfl⟩
      obtain ⟨y, hy⟩ := List.exists_mem_of_length_pos (hcR.1 ▸ List.length_pos_of_mem hin)
      have := CapTreeLemmas.live_of_mem_chainFrom_head hy
      unfold State.hasChild at hc
      rw [hdr, Option.any_some, ← her, this] at hc; cases hc
    · obtain ⟨y, -, hyf, hyc, -, hye⟩ := live_cell hal
      rw [hye] at h1 hdn
      match n with
      | 0 => omega
      | n + 1 =>
        exact no_desc hh hr hc n _ hyc hyf (by show (y.path.filter s.live).length ≤ n; omega)
          (List.mem_filter.1 h1).1

/-- The core of `RevokeEmptiesSubtree`, with the invariants in place of reachability. -/
theorem revokeEmpties_core {c : Composed} {s' : State} {a : ObjectRef} {hd : UInt64}
    (hw : c.WellFormed) (hh : c.Holds) (h : c.state.revoke a hd = .ok (s', .complete)) :
    let t := refAt a (Handle.slot hd) (c.state.view a (Handle.slot hd)).generation
    s'.live t = true ∧ (s'.view a (Handle.slot hd)).revocation = .clear ∧
      ∀ p i e, s'.entry? p i = some e → e.filled = true → t ∉ e.path := by
  obtain ⟨i, e, h1, h2⟩ := revoke_done h
  obtain ⟨rfl, hl, -, hv, -, -, hs⟩ := RevokeLemmas.revoke_target hw.1 h1
  rw [hv]
  dsimp only
  rcases h2 with ⟨n, u, ks, h3, hc, rfl⟩ | ⟨hrev, hc, rfl⟩
  · have hlt := leaves_live n hw.1 hh.1 hl h3
    obtain ⟨w, hH, -, -⟩ := removeLeaves_keeps n hw.1 hh.1 h3
    obtain ⟨-, hH', -⟩ := clear_keeps (r := refAt a (Handle.slot hd) e.generation) w hH
    have hd2 := update_deref? (f := ({ · with revocation := .clear })) hlt
      (refAt a (Handle.slot hd) e.generation)
    simp only [and_self, ite_true, deref?_eq, hs] at hd2
    refine ⟨by rw [mark_live hlt]; exact hlt, by rw [PlaceLemmas.view_eq (proc := a) hd2]; split <;> rfl,
      fun p i e he hf => no_desc hH' (by rw [mark_live hlt]; exact hlt) ?_ _ ⟨p, i, e⟩
        (mk_mem_cells.2 he) hf (Nat.le_refl _)⟩
    obtain ⟨x, hx, -, -, -, hxe⟩ := live_cell hlt
    unfold State.hasChild at hc ⊢
    rw [update_deref? hlt, mark_live hlt, hxe]
    rw [hx] at hc
    simpa using hc
  · exact ⟨hl, by rw [hv]; exact hrev, fun p i e he hf => no_desc hh.1 hl hc _ ⟨p, i, e⟩
      (mk_mem_cells.2 he) hf (Nat.le_refl _)⟩

/-! ## Counts -/

/-- The count of a live object is the number of filled entries other than replies that
name it, on a state whose filled entries name fresh objects and whose counts match. -/
theorem countIsHolders_core {r : ObjectRef} {n : Nat} (hh : s.Holds) (h : s.count r = .ok n) :
    n = (s.tables.flatten.filter fun e => e.filled && e.kind != .reply && e.object == r).length := by
  unfold State.count at h
  cases hq : s.objects.poolOf? r.pool with
  | none => rw [hq] at h; cases h
  | some q =>
    rw [hq] at h
    simp only at h
    cases hres : s.objects.resolve r q.kind with
    | error => rw [hres] at h; cases h
    | ok sl =>
      rw [hres] at h; cases h
      have hpq := Krepi.Proofs.Objects.poolOf?_eq_some_iff.1 hq
      obtain ⟨q', hq', -, hsl, hlive⟩ := Krepi.Proofs.Objects.resolve_ok hres
      obtain rfl : q' = q := by cases q <;> cases hq' <;> rfl
      rw [hh.2.2.2.2.2.2.2.1 q' (by cases q' <;> decide) _
        (Krepi.Proofs.Objects.slot?_eq_some_iff.1 hsl).1, holders_eq, ← List.countP_eq_length_filter,
        List.countP_flatten]
      congr 1
      refine List.map_congr_left fun tb htb => List.countP_congr fun e he => ?_
      obtain ⟨p, hp⟩ := List.mem_iff_getElem?.1 htb
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 he
      have hc : (⟨p, j, e⟩ : Cell) ∈ s.cells := mk_mem_cells.2 (by
        rw [entry?_eq, List.getD_eq_getElem?_getD, hp]; exact hj)
      rw [CapFrameLemmas.countsFor_eq]
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
      constructor
      · rintro ⟨⟨⟨⟨hf, hk⟩, hkq⟩, hs⟩, hres'⟩
        obtain ⟨sl', hsl'⟩ := CapFrameLemmas.resolves_iff.1 hres'
        obtain ⟨q2, hq2, hn2, hsl2, hl2⟩ := Krepi.Proofs.Objects.resolve_ok hsl'
        rw [hkq] at hq2; cases hq2
        rw [hs, hsl] at hsl2; cases hsl2
        refine ⟨⟨hf, hk⟩, ?_⟩
        cases r; cases he' : e.object
        rw [he'] at hn2 hs hl2
        simp only [Krepi.Spec.Objects.Slot.liveAt, Bool.and_eq_true, beq_iff_eq] at hlive hl2
        simp only [Krepi.Spec.Objects.ObjectRef.mk.injEq]
        exact ⟨UInt64.toNat_inj.1 (hn2.symm.trans hpq), UInt32.toNat_inj.1 hs,
          hl2.2.symm.trans hlive.2⟩
      · rintro ⟨⟨hf, hk⟩, rfl⟩
        obtain ⟨q2, x, hq2, hn2, -, -⟩ := ComposedKernelLemmas.objectFresh_iff.1 (hh.2.1 _ hc hf)
        rw [ComposedKernelLemmas.objectKind_eq hk] at hq2
        obtain rfl : q2 = q' :=
          Option.some.inj ((Krepi.Proofs.Objects.poolOf?_eq_some_iff.2 hn2).symm.trans hq)
        refine ⟨⟨⟨⟨hf, hk⟩, hq2⟩, rfl⟩, CapFrameLemmas.resolves_iff.2 ⟨sl, ?_⟩⟩
        rw [← hres]
        unfold Krepi.Spec.Objects.ObjectTable.resolve
        rw [hq2, show q2.kind.pool? = some q2 by cases q2 <;> rfl]

end Krepi.Proofs.Capabilities.PropertiesLemmas
