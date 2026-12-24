module

public import Krepi.Proofs.Capabilities.Refinement.DescentSpecLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Objects.TableLemmas
import Krepi.Proofs.Objects.QuotaLemmas
import Krepi.Proofs.Capabilities.CapTableLemmas
import Krepi.Proofs.Capabilities.CapFrameLemmas
import Krepi.Proofs.Capabilities.CapLinkLemmas
import Krepi.Proofs.Capabilities.CapTreeLemmas
import Krepi.Proofs.Capabilities.RemoveChainLemmas
import Krepi.Proofs.Capabilities.RemoveHoldsLemmas

/-!
# Capabilities: the plan of a step of a revocation

`planStep` chooses the deletions of a step on the state `s` before the call;
`State.removeLeaves` chooses each on the state `u` that the ones before it
left. This module proves that they choose the same (`revoke_step`), for a
live target of a state with the invariants:

- the deletion of an entry that is not the last capability of an endpoint or
  a notification (`RevokeShared`) succeeds (`revoke_remove`) and releases
  nothing (`revoke_releaseKeys`), and every deletion of the step is one, since
  the target, which stays, has the kind and the object of each entry below it
  (`revoke_shared_of_two`, `RevokeDescends.same`);
- `RevokeStepped` states what `s` and `u` agree on, and `RevokeBelow` where
  the plan stands: at a start on the way of `u` from the target to its next
  leaf, the first children of `s` and `u` being equal but at the ancestors of
  the start and, once it has lost its last child, at the start. A round of the
  plan keeps the first, and after it the plan stands so again or the target
  has no child (`RevokeStands`, `revoke_round`).

For the callers: `revokeStepKeyed_of_removeLeaves` gives the step from its
deletions, `hasChild_firstLive` the check for a child, and `planStep_first`
with `revoke_first_key` the key of the first deletion, which the write set of
a step that goes on holds.
-/

@[expose] public section

open Krepi.Spec.Capabilities
open Krepi.Proofs.Capabilities.CapTableLemmas Krepi.Proofs.Capabilities.CapFrameLemmas
open Krepi.Proofs.Capabilities.CapTreeLemmas Krepi.Proofs.Capabilities.RemoveLemmas
open Krepi.Proofs.Capabilities.RemoveHoldsLemmas

namespace Krepi.Proofs.Capabilities.Refinement

/-! ## A deletion that releases nothing -/

/-- The entry `e` is not the last capability of an endpoint or a notification. -/
def RevokeShared (s : State) (e : Entry) : Prop :=
  ∀ q, e.kind.pool? = some q → (releasedItem? e.kind).isSome = true →
    (∃ sl, s.objects.resolve e.object e.kind = .ok sl) → 2 ≤ s.countAt q e.object.slot.toNat

theorem revoke_releaseKeys {s : State} {e : Entry} (h : RevokeShared s e) :
    s.releaseKeys e = [] := by
  unfold State.releaseKeys
  split
  · rename_i q it sl hq hit hsl
    have := h q hq (by rw [hit]; rfl) ⟨sl, hsl⟩
    rw [ite_eq_right (by omega)]
  · rfl

theorem revoke_dropCount {s : State} {e : Entry} (h : RevokeShared s e) :
    ∃ t, s.dropCount e = .ok t ∧ t.tables = s.tables ∧ t.objects = s.objects := by
  unfold State.dropCount
  split
  · exact ⟨s, rfl, rfl, rfl⟩
  · rename_i _ _ q hq _
    split
    · rename_i sl hsl
      simp only
      split
      · rename_i it hit
        have := h q hq (by rw [hit]; rfl) ⟨sl, hsl⟩
        rw [ite_eq_right (by omega)]
        exact ⟨_, rfl, rfl, rfl⟩
      · exact ⟨_, rfl, rfl, rfl⟩
    · exact ⟨s, rfl, rfl, rfl⟩
  · exact ⟨s, rfl, rfl, rfl⟩

/-- The credit of the deletion of a filled entry succeeds and keeps the object table well-formed. -/
theorem revoke_credit {s : State} {p i : Nat} {e : Entry} (h : At s p i e) (hu : s.UsageCovers)
    (ht : s.objects.WellFormed) :
    ∃ t, (delState s p i e).credit p = .ok t ∧ t.objects.WellFormed := by
  have ho : (delState s p i e).objects = s.objects := (kept_rmState s p i e).objects
  have hin : 1 ≤ s.filledIn p := by
    have := h.filledIn_del p
    rw [ite_eq_left (rfl : p = p)] at this; omega
  have hp := hu p (entry?_lt h.wf h.entry).1
  unfold State.usageOk at hp
  cases hsl : s.objects.slot? .process p with
  | none => rw [hsl] at hp; simp only [beq_iff_eq] at hp; omega
  | some sl =>
    rw [hsl] at hp
    simp only [decide_eq_true_eq] at hp
    have h1 : 1 ≤ (sl.record.get .capabilitySlots).ordinary.toNat := Nat.le_trans hin hp
    obtain ⟨r', hr⟩ : ∃ r', sl.record.credit .capabilitySlots 1 .ordinary = .ok r' :=
      ⟨_, Krepi.Proofs.Objects.credit_ordinary_ok.2 ⟨h1, rfl⟩⟩
    refine ⟨{ delState s p i e with
      objects := s.objects.setSlot .process p { sl with record := r' } }, ?_, ?_⟩
    · unfold State.credit State.withRecord
      rw [ho, hsl]
      simp only [hr]
    · have hs := Krepi.Proofs.Objects.wf_shaped ht hsl
      refine Krepi.Proofs.Objects.wellFormed_setSlot ht (by decide) hsl
        ⟨hs.1, hs.2.1, Or.inl ⟨rfl, ?_⟩⟩ rfl rfl rfl
      rcases hs.2.2 with h2 | h2
      · exact h2.2
      · rw [h2, Krepi.Proofs.Objects.quota_get_zero] at h1
        exact absurd h1 (by decide)

/-- The deletion of an entry that is not the last capability of its object succeeds and keeps the
object table well-formed. -/
theorem revoke_remove {s : State} {p i : Nat} {e : Entry} (h : At s p i e)
    (hu : s.UsageCovers) (ht : s.objects.WellFormed) (hk : RevokeShared s e) :
    ∃ t, s.remove p i = .ok t ∧ t.tables = (delState s p i e).tables ∧ t.objects.WellFormed := by
  have hs := kept_rmState s p i e
  have ho : (delState s p i e).objects = s.objects := hs.objects
  have hc : (delState s p i e).counts = s.counts := hs.counts
  obtain ⟨t, h3, ht3⟩ := revoke_credit h hu ht
  obtain ⟨c1, c2, c3⟩ := sameSlots_withRecord h3
  have hk3 : RevokeShared t e := by
    intro q hq hit hsl
    have h2 := hk q hq hit (resolves_iff.1 (by
      rw [← ho, ← resolves_sameSlots c1]; exact resolves_iff.2 hsl))
    unfold State.countAt at h2 ⊢
    rw [c3, hc]; exact h2
  obtain ⟨u, h4, h5, h6⟩ := revoke_dropCount hk3
  refine ⟨u, ?_, h5.trans c2, by rw [h6]; exact ht3⟩
  unfold State.remove
  rw [h.entry]
  simp only [h.filled, Bool.not_true, Bool.false_eq_true, ite_false]
  exact cap_bind_ok.2 ⟨t, h3, h4⟩

/-- Of two live entries with one kind and one object, neither is the last capability of it. -/
theorem revoke_shared_of_two {s : State} (hh : s.Holds) {x y : EntryRef} (hx : s.live x = true)
    (hy : s.live y = true) (hne : x ≠ y) (hk : (s.entryOf y).kind = (s.entryOf x).kind)
    (ho : (s.entryOf y).object = (s.entryOf x).object) : RevokeShared s (s.entryOf x) := by
  intro q hq hit ⟨sl, hsl⟩
  obtain ⟨a, -, haf, hac, har, hae⟩ := live_cell hx
  obtain ⟨b, -, hbf, hbc, hbr, hbe⟩ := live_cell hy
  rw [hae] at hq hit hsl hk ho ⊢
  rw [hbe] at hk ho
  obtain ⟨q', hq', -, hs, -⟩ := Krepi.Proofs.Objects.resolve_ok hsl
  rw [hq] at hq'; cases hq'
  have hr : (a.kind != .reply) = true := by
    cases hka : a.kind <;> rw [hka] at hit <;> first | rfl | cases hit
  have hca : s.countsFor q a.object.slot.toNat a = true := by
    rw [countsFor_eq, haf, hr, hq, resolves_iff.2 ⟨sl, hsl⟩]; simp
  have hcb : s.countsFor q a.object.slot.toNat b = true := by
    rw [countsFor_eq, hbf, hk, ho, hr, hq, resolves_iff.2 ⟨sl, hsl⟩]; simp
  rw [hh.2.2.2.2.2.2.2.1 q (Krepi.Proofs.Objects.mem_pool_all q) _
    (Krepi.Proofs.Objects.slot?_eq_some_iff.1 hs).1]
  have hnd : [(⟨x.process.toNat, x.slot.toNat, a⟩ : Cell),
      ⟨y.process.toNat, y.slot.toNat, b⟩].Nodup :=
    List.pairwise_pair.2 fun h => hne (har.symm.trans ((congrArg Cell.ref h).trans hbr))
  refine hnd.length_le_of_subset fun c hc => ?_
  rcases List.mem_cons.1 hc with rfl | hc
  · exact List.mem_filter.2 ⟨hac, hca⟩
  · rw [List.mem_singleton.1 hc]; exact List.mem_filter.2 ⟨hbc, hcb⟩

/-! ## The state before the call and the state after some deletions -/

/-- What the state `u` after some deletions below `target` and the state `s` before them share. -/
structure RevokeStepped (s : State) (target : EntryRef) (u : State) : Prop where
  wf : u.WellFormed
  holds : u.Holds
  table : u.objects.WellFormed
  target : u.live target = true
  live : ∀ y, u.live y = true → s.live y = true
  next : ∀ y, u.live y = true → (s.entryOf y).next = (u.entryOf y).next
  near : ∀ y, u.live y = true →
    s.nearest (s.entryOf y).path = u.nearest (u.entryOf y).path

/-- Where the plan stands on `u` while leaves are left: `d.start` is below the target on the way to
the next leaf, that leaf itself when `d.childless`; and the first children of `s` and `u` are equal
but at the ancestors of `d.start` and, when `d.childless`, at `d.start`. -/
structure RevokeBelow (s : State) (target : EntryRef) (u : State) (d : Descending) : Prop where
  isSome : d.start.isNone = false
  ne : target ≠ d.start
  down : RevokeDescends u target d.start
  leaf : d.childless = true → u.live (u.entryOf d.start).firstChild = false
  first : ∀ y, u.live y = true → y ∈ revoke_above u d.start ∨ (d.childless = true ∧ y = d.start) ∨
    (s.entryOf y).firstChild = (u.entryOf y).firstChild

/-- Where the plan stands on `u`: nowhere once the target has no child, or below it. -/
def RevokeStands (s : State) (target : EntryRef) (u : State) (d : Descending) : Prop :=
  (d.start.isNone = true ∧ u.hasChild target = false) ∨ RevokeBelow s target u d

namespace RevokeStepped

variable {s u : State} {target : EntryRef}

theorem links (h : RevokeStepped s target u) : u.LinksMatch := h.holds.2.2.2.1
theorem children (h : RevokeStepped s target u) : u.ChildrenListed := h.holds.2.2.2.2.1
theorem paths (h : RevokeStepped s target u) : u.PathsMatch := h.holds.2.2.2.2.2.1
theorem attenuated (h : RevokeStepped s target u) : u.Attenuated := h.holds.2.2.2.2.2.2.1

theorem liveOr (h : RevokeStepped s target u) {q : EntryRef}
    (hq : q.isNone = true ∨ u.live q = true) : s.liveOr q = u.liveOr q := by
  unfold State.liveOr
  rcases hq with hq | hq
  · rw [revoke_not_live s hq, revoke_not_live u hq]
  · rw [h.live q hq, hq]

/-- A live next sibling reads alike on both states. -/
theorem nextLive (h : RevokeStepped s target u) {y : EntryRef} (hy : u.live y = true) :
    nextLive s y = u.liveOr (u.entryOf y).next := by
  unfold Refinement.nextLive
  rw [revoke_isNone_false hy, h.next y hy]
  exact h.liveOr (RemoveChainLemmas.lf_of_live h.links hy).nextLive

theorem firstLive (h : RevokeStepped s target u) {y : EntryRef} (hy : u.live y = true)
    (he : (s.entryOf y).firstChild = (u.entryOf y).firstChild) :
    firstLive s y = u.liveOr (u.entryOf y).firstChild := by
  unfold Refinement.firstLive
  rw [revoke_isNone_false hy, he]
  exact h.liveOr (RemoveChainLemmas.lf_of_live h.links hy).firstLive

end RevokeStepped

/-! ## A round of the plan -/

section Round

variable {s u : State} {target : EntryRef} {d : Descending}

/-- From the start down, the first children of `s` lead to the leaf that those of `u` lead to. -/
theorem revoke_lowestFrom (h : RevokeStepped s target u) (hb : RevokeBelow s target u d)
    (hc : d.childless = false) : ∀ (n : Nat) (x : EntryRef), RevokeDescends u d.start x →
      MAX_DEPTH ≤ (revoke_above u x).length + n → RevokeDescends u d.start (lowestFrom s x n) ∧
        u.live (u.entryOf (lowestFrom s x n)).firstChild = false
  | 0, x, hx, hn => by
    have hxl := hx.live (hb.down.live h.target)
    refine ⟨hx, ?_⟩
    show u.live (u.entryOf x).firstChild = false
    cases hf : u.live (u.entryOf x).firstChild
    · rfl
    · have h1 := revoke_above_length_le h.wf hf
      rw [(revoke_above_firstChild h.links h.paths hxl hf).2.1, List.length_cons] at h1
      omega
  | n + 1, x, hx, hn => by
    have hsl := hb.down.live h.target
    have hxl := hx.live hsl
    have he : firstLive s x = u.liveOr (u.entryOf x).firstChild := by
      refine h.firstLive hxl ?_
      rcases hb.first x hxl with h1 | h1 | h1
      · have h2 := revoke_above_length_lt h.paths hsl h1
        have h3 := hx.length_le h.links h.paths hsl
        omega
      · rw [hc] at h1; cases h1.1
      · exact h1
    unfold lowestFrom
    rw [he]
    cases hf : u.live (u.entryOf x).firstChild
    · rw [ite_eq_left (RemoveChainLemmas.isNone_of_not_live hf)]; exact ⟨hx, hf⟩
    · rw [liveOr_of_live hf, revoke_isNone_false hf, ite_eq_right Bool.false_ne_true]
      refine revoke_lowestFrom h hb hc n _ (hx.trans (.step hf (.refl _))) ?_
      rw [(revoke_above_firstChild h.links h.paths hxl hf).2.1, List.length_cons]; omega

/-- The next leaf of the plan is the entry without children at the end of the way of `u` from the
start of the plan; `revoke_round` states that the specification deletes it next. -/
theorem revoke_planLeaf (h : RevokeStepped s target u) (hb : RevokeBelow s target u d) :
    RevokeDescends u d.start (planLeaf s d) ∧
      u.live (u.entryOf (planLeaf s d)).firstChild = false := by
  unfold planLeaf
  cases hc : d.childless
  · exact revoke_lowestFrom h hb hc MAX_DEPTH _ (.refl _) (Nat.le_add_left _ _)
  · exact ⟨.refl _, hb.leaf hc⟩

/-- The deletion of the entry of `r`, below the target, keeps the agreement. -/
theorem revoke_stepped_deleted {t : State} {r : EntryRef} (h : RevokeStepped s target u)
    (hd : RevokeLeafDeleted u t r) (hne : target ≠ r) (hw : t.WellFormed) (hh : t.Holds)
    (ht : t.objects.WellFormed) : RevokeStepped s target t where
  wf := hw
  holds := hh
  table := ht
  target := (hd.live _).2 ⟨h.target, hne⟩
  live y hy := h.live y ((hd.live y).1 hy).1
  next y hy := by
    obtain ⟨h1, h2⟩ := (hd.live y).1 hy
    rw [hd.next y h1 h2]; exact h.next y h1
  near y hy := by
    obtain ⟨h1, h2⟩ := (hd.live y).1 hy
    rw [hd.near h1 h2]; exact h.near y h1

/-- After the deletion of the leaf `r` with the nearest live ancestor `a`, the plan stands where
`planAfter` says. -/
theorem revoke_stands_deleted {t : State} {r a : EntryRef} (h : RevokeStepped s target u)
    (hb : RevokeBelow s target u d) (hd : RevokeLeafDeleted u t r) (hne : target ≠ r)
    (hsr : RevokeDescends u d.start r) (hta : RevokeDescends u target a)
    (hac : u.live (u.entryOf a).firstChild = true) (har : (u.entryOf a).firstChild = r) :
    RevokeStands s target t (planAfter s target r a) := by
  have hrl : u.live r = true := by rw [← har]; exact hac
  have hal := hta.live h.target
  obtain ⟨hnear, habove, hprev⟩ := revoke_above_firstChild h.links h.paths hal hac
  rw [har] at hnear habove hprev
  have hane : a ≠ r := by
    rintro rfl
    exact absurd (congrArg List.length habove) (by rw [List.length_cons]; omega)
  have hta' : RevokeDescends t target a := hd.descends h.links h.paths hta hnear.symm h.target hne
  have hfa : (t.entryOf a).firstChild = u.liveOr (u.entryOf r).next := by
    rw [hd.first a hal hane, ite_eq_left hnear.symm]
  -- the first children differ at `a` and its ancestors at most
  have hfirst : ∀ y, t.live y = true → y ∈ revoke_above u a ∨ y = a ∨
      (s.entryOf y).firstChild = (t.entryOf y).firstChild := by
    intro y hy
    obtain ⟨hyu, hyr⟩ := (hd.live y).1 hy
    have hup : y ∈ d.start :: revoke_above u d.start → y ∈ revoke_above u a ∨ y = a := by
      intro hm
      have hm' := (hsr.suffix h.links h.paths (hb.down.live h.target)).subset hm
      rw [habove] at hm'
      simp only [List.mem_cons] at hm'
      rcases hm' with h1 | h1 | h1
      · exact absurd h1 hyr
      · exact .inr h1
      · exact .inl h1
    by_cases hya : y = a
    · exact .inr (.inl hya)
    rcases hb.first y hyu with h1 | h1 | h1
    · exact (hup (List.mem_cons_of_mem _ h1)).imp_right .inl
    · exact (hup (by rw [h1.2]; exact List.mem_cons_self)).imp_right .inl
    · refine .inr (.inr ?_)
      rw [hd.first y hyu hyr, ite_eq_right (by rw [hnear]; exact hya)]; exact h1
  unfold planAfter
  rw [h.nextLive hrl]
  cases hn : u.live (u.entryOf r).next
  · -- the last sibling
    have hni := RemoveChainLemmas.isNone_of_not_live hn
    rw [ite_eq_left hni]
    have hleaf : t.live (t.entryOf a).firstChild = false := by
      rw [hfa]; exact revoke_not_live t hni
    by_cases hat : a = target
    · refine .inl ⟨by rw [ite_eq_left hat]; rfl, ?_⟩
      rw [← hat, revoke_hasChild_eq ((hd.live a).2 ⟨hal, hane⟩)]; exact hleaf
    · refine .inr ?_
      rw [ite_eq_right hat]
      refine ⟨revoke_isNone_false hal, Ne.symm hat, hta', fun _ => hleaf, fun y hy => ?_⟩
      rcases hfirst y hy with h1 | h1 | h1
      · exact .inl (by show y ∈ revoke_above t a; rw [hd.above a hal hane]; exact h1)
      · exact .inr (.inl ⟨rfl, h1⟩)
      · exact .inr (.inr h1)
  · -- a next sibling
    rw [liveOr_of_live hn, revoke_isNone_false hn, ite_eq_right Bool.false_ne_true]
    rw [liveOr_of_live hn] at hfa
    have hlf := RemoveChainLemmas.lf_of_live h.links hrl
    obtain ⟨hnp, hnn⟩ : (u.entryOf (u.entryOf r).next).previous = r ∧
        u.nearest (u.entryOf (u.entryOf r).next).path = u.nearest (u.entryOf r).path := by
      rcases hlf.next with h1 | h1
      · rw [hn] at h1; cases h1
      · exact h1
    have hnr : (u.entryOf r).next ≠ r := by
      intro h1
      rw [h1] at hnp
      rw [hnp, hrl] at hprev; cases hprev
    have hnt : t.live (u.entryOf r).next = true := (hd.live _).2 ⟨hn, hnr⟩
    have hna : revoke_above u (u.entryOf r).next = a :: revoke_above u a := by
      have := revoke_above_cons h.paths hn (by
        rw [hnn, hnear]; exact RemoveLinkLemmas.ne_none_of_live hal)
      rwa [hnn, hnear] at this
    have hnt' : revoke_above t (u.entryOf r).next = a :: revoke_above u a := by
      rw [hd.above _ hn hnr, hna]
    refine .inr ⟨revoke_isNone_false hn, ?_, hta'.trans (.step ?_ ?_), fun h1 => ?_, fun y hy => ?_⟩
    · show target ≠ (u.entryOf r).next
      intro h1
      have h2 := hta.length_le h.links h.paths h.target
      rw [h1, hna, List.length_cons] at h2
      omega
    · rw [hfa]; exact hnt
    · rw [hfa]; exact .refl _
    · cases h1
    · show y ∈ revoke_above t (u.entryOf r).next ∨ _
      rw [hnt']
      rcases hfirst y hy with h1 | h1 | h1
      · exact .inl (List.mem_cons_of_mem _ h1)
      · exact .inl (by rw [h1]; exact List.mem_cons_self)
      · exact .inr (.inr h1)

/-- A round of the plan while the target has a child: the leaf that the plan names is the one that
the specification deletes; its deletion succeeds, with the ancestor of the plan; and the plan goes
on where it says. -/
theorem revoke_round (h : RevokeStepped s target u) (hb : RevokeBelow s target u d) {r a : EntryRef}
    (hr : r = planLeaf s d) (ha : a = s.nearest (s.entryOf r).path) :
    u.hasChild target = true ∧ u.leafFrom target MAX_DEPTH = r ∧ u.live r = true ∧
      ∃ e t, u.deref? r = some e ∧ Removable u r.process.toNat r.slot.toNat e ∧
        a = u.nearest e.path ∧ u.remove r.process.toNat r.slot.toNat = .ok t ∧
        RevokeStepped s target t ∧ RevokeStands s target t (planAfter s target r a) := by
  obtain ⟨hsr, hleaf⟩ := revoke_planLeaf h hb
  rw [← hr] at hsr hleaf
  have htr : RevokeDescends u target r := hb.down.trans hsr
  have hne : target ≠ r := by
    rintro rfl
    have h1 := hb.down.length_lt h.links h.paths h.target hb.ne
    have h2 := hsr.length_le h.links h.paths (hb.down.live h.target)
    omega
  have hrl := htr.live h.target
  obtain ⟨a', hta, hac, har⟩ := htr.last hne
  obtain ⟨hnear, -, hprev⟩ := revoke_above_firstChild h.links h.paths (hta.live h.target) hac
  rw [har] at hnear hprev
  have haa : a = a' := by rw [ha, h.near r hrl, hnear]
  obtain ⟨e, hde, hf, -, href, he⟩ := live_cell hrl
  replace href : e.ref r.process.toNat r.slot.toNat = r := href
  have hat : At u r.process.toNat r.slot.toNat e := ⟨h.wf, hde, hf⟩
  have hsh : RevokeShared u e := by
    obtain ⟨h1, h2⟩ := htr.same h.links h.paths h.attenuated h.target
    rw [← he]; exact revoke_shared_of_two h.holds hrl h.target (Ne.symm hne) h1.symm h2.symm
  obtain ⟨t, hrm, htt, hto⟩ := revoke_remove hat h.holds.2.2.2.2.2.2.2.2.1 h.table hsh
  have hd : RevokeLeafDeleted u t r := by
    have := revoke_leafDeleted hat h.holds (by rw [← he]; exact hleaf)
      (by rw [← he]; exact hprev) htt
    rwa [href] at this
  refine ⟨by rw [revoke_hasChild_eq h.target]; exact htr.hasChild hne,
    revoke_leafFrom h.links h.paths htr _ h.target hleaf
      (Nat.le_trans (revoke_above_length_le h.wf hrl) (Nat.le_add_left _ _)), hrl, e, t, hde,
    ⟨hat, h.links, h.holds.2.2.2.2.2.2.2.2.1, h.table, .inr (revoke_releaseKeys hsh)⟩,
    by rw [← he, ha]; exact h.near r hrl, hrm,
    revoke_stepped_deleted h hd hne (remove_wellFormed h.wf hrm)
      (remove_holds h.wf h.holds hrm) hto, ?_⟩
  rw [haa]
  exact revoke_stands_deleted h hb hd hne hsr hta hac har

end Round

/-! ## The rounds of a step -/

theorem planStep_isNone (s : State) (target : EntryRef) (n : Nat) {d : Descending}
    (h : d.start.isNone = true) : planStep s target (n + 1) d =
      ((.none, .none) :: (planStep s target n d).1, (planStep s target n d).2) := by
  rw [planStep, ite_eq_left h]

theorem planStep_isSome (s : State) (target : EntryRef) (n : Nat) {d : Descending}
    (h : d.start.isNone = false) {r a : EntryRef} (hr : r = planLeaf s d)
    (ha : a = s.nearest (s.entryOf r).path) : planStep s target (n + 1) d =
      ((r, a) :: (planStep s target n (planAfter s target r a)).1,
        (planStep s target n (planAfter s target r a)).2) := by
  subst hr ha
  rw [planStep, ite_eq_right (by rw [h]; exact Bool.false_ne_true)]

theorem revoke_removeLeaves_done {s : State} {r : EntryRef} (h : s.hasChild r = false) :
    ∀ n, s.removeLeaves r n = .ok (s, [])
  | 0 => rfl
  | n + 1 => by rw [State.removeLeaves, ite_eq_right (by rw [h]; exact Bool.false_ne_true)]

/-- The rounds of the plan from where it stands on `u`, against the removal of leaves on `u`. -/
theorem revoke_rounds {s : State} {target : EntryRef} : ∀ (n : Nat) {u : State} {d : Descending},
    RevokeStepped s target u → RevokeStands s target u d →
      ∃ v ks, Deletes u (planStep s target n d).1 v ks ∧
        u.removeLeaves target n = .ok (v, ks) ∧ RevokeStepped s target v ∧
        RevokeStands s target v (planStep s target n d).2
  | 0, u, _, h, hp => ⟨u, [], .nil u, rfl, h, hp⟩
  | n + 1, u, d, h, .inl hp => by
    obtain ⟨v, ks, h1, h2, h3, h4⟩ := revoke_rounds n h (.inl hp)
    rw [revoke_removeLeaves_done hp.2] at h2 ⊢
    rw [planStep_isNone s target n hp.1]
    exact ⟨v, ks, .skip rfl h1, h2, h3, h4⟩
  | n + 1, u, d, h, .inr hb => by
    obtain ⟨hc, hl, hrl, e, t, hde, hrm, ha, hok, hst, hs⟩ := revoke_round h hb rfl rfl
    obtain ⟨v, ks, h1, h2, h3, h4⟩ := revoke_rounds n hst hs
    rw [planStep_isSome s target n hb.isSome rfl rfl]
    refine ⟨v, _, .delete hrl hde hrm ha hok h1, ?_, h3, h4⟩
    rw [State.removeLeaves, ite_eq_left hc, hl]
    exact cap_bind_ok.2 ⟨t, hok, cap_bind_ok.2 ⟨(v, ks), h2, rfl⟩⟩

/-- A live target has a child exactly when its first child is live. -/
theorem hasChild_firstLive {s : State} {target : EntryRef} (h : s.live target = true) :
    s.hasChild target = !(firstLive s target).isNone := by
  unfold firstLive
  rw [revoke_hasChild_eq h, revoke_isNone_false h, ite_eq_right Bool.false_ne_true]
  cases hc : s.live (s.entryOf target).firstChild
  · rw [RemoveChainLemmas.isNone_of_not_live hc]; rfl
  · rw [liveOr_of_live hc, revoke_isNone_false hc]; rfl

/-- **The plan of a step.** On a state with the invariants and for a live target, the deletions that
`planStep` chooses in `n` rounds before the first write are those of `State.removeLeaves`, each on
the state that the ones before it left; each succeeds; and the plan stands nowhere at its end exactly
when the target has no child then. The target stays live and the invariants hold after them. -/
theorem revoke_step {s : State} {target : EntryRef} (hw : s.WellFormed) (hh : s.Holds)
    (ht : s.objects.WellFormed) (hl : s.live target = true) (n : Nat) :
    ∃ u ks, Deletes s (planStep s target n ⟨firstLive s target, false⟩).1 u ks ∧
      s.removeLeaves target n = .ok (u, ks) ∧
      (planStep s target n ⟨firstLive s target, false⟩).2.start.isNone = !u.hasChild target ∧
      u.live target = true ∧ u.WellFormed ∧ u.Holds ∧ u.objects.WellFormed := by
  have h0 : RevokeStepped s target s :=
    ⟨hw, hh, ht, hl, fun _ h => h, fun _ _ => rfl, fun _ _ => rfl⟩
  have hs : RevokeStands s target s ⟨firstLive s target, false⟩ := by
    have hc := hasChild_firstLive hl
    cases hf : (firstLive s target).isNone
    · rw [hf, revoke_hasChild_eq hl] at hc
      have he : firstLive s target = (s.entryOf target).firstChild := by
        rw [h0.firstLive hl rfl, liveOr_of_live hc]
      have hab := (revoke_above_firstChild h0.links h0.paths hl hc).2.1
      refine .inr ⟨hf, ?_, ?_, fun h => (by cases h), fun _ _ => .inr (.inr rfl)⟩
      · show target ≠ firstLive s target
        rw [he]
        intro h
        rw [← h] at hab
        exact absurd (congrArg List.length hab) (by rw [List.length_cons]; omega)
      · show RevokeDescends s target (firstLive s target)
        rw [he]; exact .step hc (.refl _)
    · rw [hf] at hc; exact .inl ⟨hf, hc⟩
  obtain ⟨u, ks, h1, h2, h3, h4⟩ := revoke_rounds n h0 hs
  refine ⟨u, ks, h1, h2, ?_, h3.target, h3.wf, h3.holds, h3.table⟩
  rcases h4 with ⟨h5, h6⟩ | h5
  · rw [h5, h6]; rfl
  · rw [h5.isSome, revoke_hasChild_eq h3.target, h5.down.hasChild h5.ne]; rfl

/-- A step of the revocation from its deletions: the mark cleared and completion when they leave no
child, else `Again`. -/
theorem revokeStepKeyed_of_removeLeaves {s u : State} {target : EntryRef} {ks : List Key}
    (h : s.removeLeaves target REVOKE_BATCH = .ok (u, ks)) : s.revokeStepKeyed target =
      .ok (if u.hasChild target then (u, .again, ks)
        else (u.update target ({ · with revocation := .clear }), .complete, target.key :: ks)) := by
  unfold State.revokeStepKeyed
  refine cap_bind_ok.2 ⟨(u, ks), h, ?_⟩
  simp only
  split <;> rfl

/-! ## The first deletion of a plan -/

/-- Once the search has ended, a plan names no entry. -/
theorem planStep_isNone_all (s : State) (target : EntryRef) : ∀ (n : Nat) {d : Descending},
    d.start.isNone = true →
      planStep s target n d = (List.replicate n (EntryRef.none, EntryRef.none), d)
  | 0, _, _ => rfl
  | n + 1, d, h => by
    rw [planStep_isNone s target n h, planStep_isNone_all s target n h]; rfl

theorem revoke_lowestFrom_isNone (s : State) : ∀ (n : Nat) {r : EntryRef}, r.isNone = false →
    (lowestFrom s r n).isNone = false
  | 0, _, h => h
  | n + 1, r, h => by
    unfold lowestFrom
    cases hf : (firstLive s r).isNone
    · rw [ite_eq_right Bool.false_ne_true]; exact revoke_lowestFrom_isNone s n hf
    · rw [ite_eq_left (rfl : true = true)]; exact h

/-- A plan names an entry at its first place when the search has not ended before it, so also when
it has not ended after its last place. -/
theorem planStep_first (s : State) (target : EntryRef) (n : Nat) {d : Descending}
    (h : d.start.isNone = false ∨ (planStep s target (n + 1) d).2.start.isNone = false) :
    ∃ r a ds, (planStep s target (n + 1) d).1 = (r, a) :: ds ∧ r.isNone = false := by
  have hs : d.start.isNone = false := by
    rcases h with h | h
    · exact h
    · cases hd : d.start.isNone
      · rfl
      · rw [planStep_isNone_all s target _ hd, hd] at h; cases h
  rw [planStep_isSome s target n hs rfl rfl]
  refine ⟨_, _, _, rfl, ?_⟩
  unfold planLeaf
  cases d.childless
  · exact revoke_lowestFrom_isNone s MAX_DEPTH hs
  · exact hs

/-- The keys of a sequence of deletions hold that of the first. -/
theorem revoke_first_key {s u : State} {r a : EntryRef} {ds : List (EntryRef × EntryRef)}
    {ks : List Key} (h : Deletes s ((r, a) :: ds) u ks) (hr : r.isNone = false) :
    r.key ∈ ks := by
  cases h with
  | skip h1 _ => rw [hr] at h1; cases h1
  | delete _ hd hm _ _ _ =>
    refine List.mem_append_left _ ?_
    unfold State.removeKeys
    rw [hm.entry]
    simp only [hm.filled, Bool.not_true, Bool.false_eq_true, ite_false]
    exact List.mem_append_left _ List.mem_cons_self

end Krepi.Proofs.Capabilities.Refinement
