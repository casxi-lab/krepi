module

public import Krepi.SpecProperties.Capabilities.Invariants
public import Krepi.SpecProperties.Capabilities.Properties
public import Krepi.SpecProperties.Objects.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Objects.TableLemmas
import Krepi.Proofs.Objects.WriteSetLemmas
import Krepi.Proofs.Capabilities.CapTableLemmas
import Krepi.Proofs.Capabilities.CapFrameLemmas
import Krepi.Proofs.Capabilities.PlaceLinkLemmas
import Krepi.Proofs.Capabilities.InstallLemmas
import Krepi.Proofs.Capabilities.DeriveLemmas
import Krepi.Proofs.Capabilities.ReserveLemmas
import Krepi.Proofs.Capabilities.CloseLemmas
import Krepi.Proofs.Capabilities.RevokeLemmas
import Krepi.Proofs.Capabilities.CommitLemmas
public import Krepi.Proofs.Capabilities.RemoveLemmas

/-!
# Capabilities: the writes of an entry stay within its keys

`State.SameOutside K` is reflexive, transitive and monotone in `K`; each primitive
write keeps it for the keys that it writes (`so_setEntry`, `so_update`, `so_setCount`,
`so_withRecord`, `dropCount_so`), and so do `place`, `remove`, the removal of leaves,
the deletions of a step of a teardown and the nine write entries (`writes_core`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Capabilities.CapWritesLemmas

open Krepi.Spec.Capabilities
open Krepi.Spec.Objects (Kind ObjectRef Pool)
open Krepi.Proofs.Capabilities.CapTableLemmas

/-- Every slot outside the process pool has the record of 0. -/
def ZeroRecords (s : State) : Prop :=
  ∀ q i sl, q ≠ .process → s.objects.slot? q i = some sl → sl.record = .zero

variable {K K' : List Key} {s t u : State}

theorem so_refl : State.SameOutside K s s :=
  ⟨rfl, rfl, rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl,
    fun _ _ _ => rfl, fun _ => rfl⟩

theorem so_trans (h : State.SameOutside K s t) (h' : State.SameOutside K t u) :
    State.SameOutside K s u := by
  obtain ⟨a, b, c, d, e, f, g, i, j⟩ := h
  obtain ⟨a', b', c', d', e', f', g', i', j'⟩ := h'
  exact ⟨a'.trans a, b'.trans b, c'.trans c, fun p => (d' p).trans (d p),
    fun p n k => (e' p n k).trans (e p n k),
    fun q n k => ⟨(f' q n k).1.trans (f q n k).1, (f' q n k).2.trans (f q n k).2⟩,
    fun q k => (g' q k).trans (g q k), fun q n k => (i' q n k).trans (i q n k),
    fun k => (j' k).trans (j k)⟩

theorem so_mono (hK : ∀ k ∈ K, k ∈ K') (h : State.SameOutside K s t) : State.SameOutside K' s t := by
  obtain ⟨a, b, c, d, e, f, g, i, j⟩ := h
  exact ⟨a, b, c, d, fun p n k => e p n (k ∘ hK _), fun q n k => f q n (k ∘ hK _),
    fun q k => g q (k ∘ hK _), fun q n k => i q n (fun hq => k hq ∘ hK _), fun k => j (k ∘ hK _)⟩

theorem so_append (h : State.SameOutside K s t) (h' : State.SameOutside K' t u) :
    State.SameOutside (K ++ K') s u :=
  so_trans (so_mono (fun _ hk => List.mem_append_left _ hk) h)
    (so_mono (fun _ hk => List.mem_append_right _ hk) h')

/-- Writes to the tables alone. -/
theorem so_tables (ho : t.objects = s.objects) (hc : t.counts = s.counts)
    (hl : ∀ p, (t.tables.getD p []).length = (s.tables.getD p []).length)
    (hn : t.tables.length = s.tables.length)
    (he : ∀ p i, Key.entry p i ∉ K → t.entry? p i = s.entry? p i) : State.SameOutside K s t :=
  ⟨by rw [ho], by rw [ho], hn, hl, he, fun _ _ _ => ⟨by rw [ho], by simp only [State.countAt, hc]⟩,
    fun _ _ => by rw [ho], fun _ _ _ => by rw [ho], fun _ => by rw [ho]⟩

theorem so_setEntry {p i : Nat} {e : Entry} (hk : Key.entry p i ∈ K) :
    State.SameOutside K s (s.setEntry p i e) :=
  so_tables rfl rfl (setEntry_lengths _ _ _ _) (length_setEntry _ _ _ _) fun a b hab =>
    entry?_setEntry_ne _ _ (by
      by_cases h : a = p ∧ b = i
      · obtain ⟨rfl, rfl⟩ := h; exact absurd hk hab
      · omega)

theorem so_update {r : EntryRef} {f : Entry → Entry} (hk : s.live r = true → r.key ∈ K) :
    State.SameOutside K s (s.update r f) := by
  cases hl : s.live r
  · rw [update_of_not_live f hl]; exact so_refl
  · obtain ⟨e, -, hu⟩ := update_of_live f hl
    rw [hu]; exact so_setEntry (hk hl)

theorem so_setCount {q : Pool} {j n : Nat} (hk : Key.object q j ∈ K) :
    State.SameOutside K s (s.setCount q j n) :=
  ⟨rfl, rfl, rfl, fun _ => rfl, fun _ _ _ => rfl, fun q' j' hk' => ⟨rfl, by
    rw [CapFrameLemmas.countAt_setCount, ite_eq_right_iff]
    rintro ⟨rfl, rfl, -⟩; exact absurd hk hk'⟩, fun _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl⟩

/-- A write of one slot of the object table. -/
theorem so_setSlot {q : Pool} {j : Nat} {x sl : Krepi.Spec.Objects.Slot}
    (ht : t.tables = s.tables) (hc : t.counts = s.counts)
    (ho : t.objects = s.objects.setSlot q j x) (hs : s.objects.slot? q j = some sl)
    (h6 : Key.object q j ∉ K → x.state = sl.state ∧ x.generation = sl.generation)
    (h8 : (q = .process → Key.record j ∉ K) → x.record = sl.record) : State.SameOutside K s t := by
  refine ⟨by rw [ho]; simp, by rw [ho]; simp, by rw [ht], fun _ => by rw [ht],
    fun _ _ _ => by simp only [State.entry?, ht], fun q' j' hk => ⟨?_, by simp only [State.countAt, hc]⟩,
    fun _ _ => by rw [ho]; simp, fun q' j' hk => ?_, fun _ => by rw [ho]; simp⟩
  · rw [ho, Krepi.Proofs.Objects.slot?_setSlot]
    split
    · rename_i h; obtain ⟨rfl, rfl, -⟩ := h; rw [hs]; simp [h6 hk]
    · rfl
  · rw [ho, Krepi.Proofs.Objects.slot?_setSlot]
    split
    · rename_i h; obtain ⟨rfl, rfl, -⟩ := h; rw [hs]; simp [h8 hk]
    · rfl

theorem so_withRecord {p : Nat} {f : Krepi.Spec.Objects.QuotaRecord → Except _ _}
    (hk : Key.record p ∈ K) (h : s.withRecord p f = .ok t) : State.SameOutside K s t := by
  obtain ⟨sl, r, hs, -, rfl⟩ := CapFrameLemmas.withRecord_ok h
  exact so_setSlot rfl rfl rfl hs (fun _ => ⟨rfl, rfl⟩) fun h => absurd hk (h rfl)

theorem zero_of_so (h : State.SameOutside K s t) (hz : ZeroRecords s) : ZeroRecords t := by
  intro q i sl hq hs
  have := h.2.2.2.2.2.2.2.1 q i (fun h' => absurd h' hq)
  rw [hs] at this
  cases hs' : s.objects.slot? q i with
  | none => rw [hs'] at this; cases this
  | some x =>
    rw [hs'] at this; simp only [Option.map_some, Option.some.injEq] at this
    rw [this]; exact hz q i x hq hs'

theorem zero_setSlot {p : Nat} {x : Krepi.Spec.Objects.Slot} (hz : ZeroRecords s)
    (ho : t.objects = s.objects.setSlot .process p x) : ZeroRecords t := fun q j sl hq hs =>
  hz q j sl hq (by rw [ho, Krepi.Proofs.Objects.slot?_setSlot_ne _ (Or.inl hq)] at hs; exact hs)

theorem so_setCounts {q : Pool} {c : Krepi.Spec.Objects.Counts} (hk : Key.counts q ∈ K) :
    State.SameOutside K s { s with objects := s.objects.setCounts q c } :=
  ⟨by simp, by simp, rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => ⟨by simp, rfl⟩,
    fun q' hk' => by
      rw [Krepi.Proofs.Objects.counts_setCounts, ite_eq_right_iff]; rintro rfl; exact absurd hk hk',
    fun _ _ _ => by simp, fun _ => by simp⟩

theorem so_kernel {k : Krepi.Spec.Objects.QuotaRecord} (hk : Key.kernel ∈ K) :
    State.SameOutside K s { s with objects := { s.objects with kernel := k } } :=
  ⟨rfl, rfl, rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl,
    fun _ _ _ => rfl, fun h => absurd hk h⟩

/-- The release writes its object slot, the counts of its pool and its owner's record. -/
theorem release_so {q : Pool} {r : ObjectRef} {item : Krepi.Spec.Objects.Item} (hq : q ≠ .process)
    (hz : ZeroRecords s) (h : s.release q r item = .ok t)
    (hk : Key.object q r.slot.toNat ∈ K ∧ Key.counts q ∈ K)
    (ho : ∀ sl, s.objects.slot? q r.slot.toNat = some sl →
      (∀ o, sl.owner? = some (.process o) → Key.record o.slot.toNat ∈ K) ∧
        (sl.owner? = some .kernel → Key.kernel ∈ K)) : State.SameOutside K s t := by
  unfold State.release at h
  split at h
  · cases h
  rename_i sl hsl
  split at h
  · cases h
  rename_i sl' c' hrc
  obtain ⟨-, -, -, hcase⟩ := Krepi.Proofs.Objects.releaseCopy_ok hrc
  have h1 := so_trans (so_setSlot (s := s) (t := { s with objects := s.objects.setSlot q r.slot.toNat sl' })
    rfl rfl rfl hsl (fun h => absurd hk.1 h) (fun _ => by
      rw [hz q _ sl hq hsl]; rcases hcase with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> rfl))
    (so_setCounts (c := c') hk.2)
  simp only at h
  split at h
  · split at h
    · cases h; exact so_trans h1 (so_kernel ((ho sl hsl).2 (by assumption)))
    · cases h
  · split at h
    · exact so_trans h1 (so_withRecord ((ho sl hsl).1 _ (by assumption)) h)
    · cases h
  · cases h

theorem resolve_slot {o : Krepi.Spec.Objects.ObjectTable} {r : ObjectRef} {k : Kind} {q : Pool}
    {sl : Krepi.Spec.Objects.Slot} (hp : k.pool? = some q) (h : o.resolve r k = .ok sl) :
    o.slot? q r.slot.toNat = some sl := by
  unfold Krepi.Spec.Objects.ObjectTable.resolve at h
  rw [hp] at h
  simp only at h
  split at h
  · cases h
  split at h
  · split at h
    · cases h; assumption
    · cases h
  · cases h

theorem objectKey_eq {r : ObjectRef} {k : Kind} {q : Pool} (hk : k ≠ .reply)
    (hp : k.pool? = some q) : objectKey r k = [.object q r.slot.toNat] := by
  cases k <;> simp_all [objectKey, objectKind]

/-- The count of the deleted entry writes its object slot and the keys of the release. -/
theorem dropCount_so {e : Entry} (hz : ZeroRecords s) (h : s.dropCount e = .ok t)
    (hk : ∀ k ∈ objectKey e.object e.kind ++ s.releaseKeys e, k ∈ K) : State.SameOutside K s t := by
  unfold State.dropCount at h
  split at h
  · cases h; exact so_refl
  · rename_i _ _ q hp hr
    split at h
    · rename_i sl hsl
      have ho : Key.object q e.object.slot.toNat ∈ K :=
        hk _ (List.mem_append_left _ (by rw [objectKey_eq hr hp]; simp))
      simp only at h
      split at h
      · rename_i item hit
        split at h
        · rename_i hn
          have hq : q ≠ .process := by
            cases hke : e.kind <;> simp_all [releasedItem?, Krepi.Spec.Objects.Kind.pool?] <;>
              (subst_vars; decide)
          have hs := resolve_slot hp hsl
          have hm : ∀ k ∈ s.releaseKeys e, k ∈ K := fun k hk' => hk k (List.mem_append_right _ hk')
          have hrk : ∀ k, (k = .counts q ∨ (∃ o, sl.owner? = some (.process o) ∧
              k = .record o.slot.toNat) ∨ (sl.owner? = some .kernel ∧ k = .kernel)) → k ∈ K := by
            intro k hk'
            refine hm k ?_
            unfold State.releaseKeys; rw [hp, hit, hsl]
            rcases hk' with rfl | ⟨o, ho', rfl⟩ | ⟨ho', rfl⟩
            · simp [hn]
            all_goals simp [hn, ho']
          refine so_trans (so_setCount ho) (release_so hq (zero_of_so (so_setCount ho) hz) h
            ⟨ho, hrk _ (Or.inl rfl)⟩ fun sl' hs' => ?_)
          rw [show sl' = sl from Option.some.inj (hs'.symm.trans hs)]
          exact ⟨fun o ho' => hrk _ (Or.inr (Or.inl ⟨o, ho', rfl⟩)),
            fun ho' => hrk _ (Or.inr (Or.inr ⟨ho', rfl⟩))⟩
        · cases h; exact so_setCount ho
      · cases h; exact so_setCount ho
    · cases h; exact so_refl
  · cases h; exact so_refl

theorem live_setEntry {p i : Nat} {e : Entry} {r : EntryRef} (h : (s.setEntry p i e).live r = true) :
    r.key = .entry p i ∨ s.live r = true := by
  by_cases hr : r.process.toNat = p ∧ r.slot.toNat = i
  · left; unfold EntryRef.key; rw [hr.1, hr.2]
  · right
    unfold State.live at h ⊢
    rw [deref?_eq, entry?_setEntry_ne _ _ (by omega)] at h
    exact h

theorem live_update {q r : EntryRef} {f : Entry → Entry} (h : (s.update q f).live r = true) :
    (s.live q = true ∧ r.key = q.key) ∨ s.live r = true := by
  cases hl : s.live q
  · rw [update_of_not_live f hl] at h; exact Or.inr h
  · obtain ⟨e, -, hu⟩ := update_of_live f hl
    rw [hu] at h
    exact (live_setEntry h).imp (fun h' => ⟨rfl, h'⟩) id

theorem so_addCount {o : ObjectRef} {k : Kind} (hk : ∀ x ∈ objectKey o k, x ∈ K) :
    State.SameOutside K s (s.addCount o k) := by
  unfold State.addCount
  split
  · exact so_refl
  · split
    · rename_i q hq; exact so_setCount (hk _ (by rw [objectKey_eq (by assumption) hq]; simp))
    · exact so_refl

/-- `place` writes the keys of `placeKeys`. -/
theorem place_so {proc : ObjectRef} {i : Nat} {c : Capability} {parent R : EntryRef}
    (h : s.place proc i c parent = .ok (t, R)) : State.SameOutside (s.placeKeys proc i c parent) s t := by
  have hk : ∀ x ∈ [parent, if s.live parent then ((s.deref? parent).map (·.lastChild)).getD .none
      else .none], s.live x = true → x.key ∈ s.placeKeys proc i c parent := fun x hx hl => by
    unfold State.placeKeys
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _
      (List.mem_map_of_mem (List.mem_filter.2 ⟨hx, hl⟩))))
  have hE : Key.entry proc.slot.toNat i ∈ s.placeKeys proc i c parent := by
    unfold State.placeKeys; simp
  have hp : s.live (PlaceLinkLemmas.prevOf s parent) = true →
      (PlaceLinkLemmas.prevOf s parent).key ∈ s.placeKeys proc i c parent := by
    intro hl
    unfold PlaceLinkLemmas.prevOf at hl ⊢
    cases hd : s.deref? parent with
    | none => simp [hd, not_live_none] at hl
    | some e =>
      by_cases hc : (s.live parent && s.live e.lastChild) = true
      · simp only [hd, hc, ite_true] at hl ⊢
        rw [Bool.and_eq_true] at hc
        exact hk _ (by simp [hd, hc.1]) hl
      · simp [hd, hc, not_live_none] at hl
  have hB : ∀ {e : Entry}, (s.setEntry proc.slot.toNat i e).live (PlaceLinkLemmas.prevOf s parent) =
      true → (PlaceLinkLemmas.prevOf s parent).key ∈ s.placeKeys proc i c parent := fun hl =>
    (live_setEntry hl).elim (fun h' => by rw [h']; exact hE) hp
  have h' := (PlaceLinkLemmas.place_ok h).2
  unfold PlaceLinkLemmas.linked at h'
  refine so_trans (so_setEntry hE) (so_trans (so_update hB) (so_trans (so_update fun hl => ?_)
    (so_trans (so_addCount fun x hx => ?_) (so_withRecord (by unfold State.placeKeys; simp) h'))))
  · rcases live_update hl with ⟨h1, h2⟩ | h1
    · rw [h2]; exact hB h1
    · exact (live_setEntry h1).elim (fun h3 => by rw [h3]; exact hE) (hk _ (by simp))
  · unfold State.placeKeys; exact List.mem_append_left _ (List.mem_append_right _ hx)

theorem kso_update {r : EntryRef} {f : Entry → Entry} (hf : ∀ x, RemoveLemmas.Keep x (f x))
    (h : RemoveLemmas.Kept s t ∧ State.SameOutside K s t) (hk : s.live r = true → r.key ∈ K) :
    RemoveLemmas.Kept s (t.update r f) ∧ State.SameOutside K s (t.update r f) :=
  ⟨h.1.update hf, so_trans h.2 (so_update fun hl => hk (by rw [← h.1.live]; exact hl))⟩

theorem nearest_head {l : List EntryRef} (h : s.live (l.headD .none) = true) :
    s.nearest l = l.headD .none := by
  cases l with
  | nil => simp [not_live_none] at h
  | cons x xs => simp only [List.headD_cons] at h ⊢; simp [State.nearest, h]

/-- The unlinking and the clearing of `moving` write the live neighbours and ancestor. -/
theorem rmState_so {p i : Nat} {e : Entry}
    (hk : ∀ x ∈ [e.previous, e.next, e.firstChild, e.lastChild, s.nearest e.path],
      s.live x = true → x.key ∈ K) : State.SameOutside K s (RemoveLemmas.rmState s p i e) := by
  have hk' : ∀ x ∈ [s.liveOr e.previous, s.liveOr e.next, e.firstChild, e.lastChild,
      s.nearest e.path], s.live x = true → x.key ∈ K := by
    intro x hx hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    any_goals rw [RemoveLemmas.live_liveOr] at hl; rw [RemoveLemmas.liveOr_of_live hl]
    all_goals exact hk _ (by simp) hl
  have hu : RemoveLemmas.Kept s (s.unlink e) ∧ State.SameOutside K s (s.unlink e) := by
    unfold State.unlink
    simp only
    split <;> split <;> split <;>
      repeat' first
        | refine kso_update (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) ?_ ?_
        | exact And.intro (RemoveLemmas.Kept.refl _) so_refl
    all_goals exact hk' _ (by simp)
  unfold RemoveLemmas.rmState
  split
  · refine (kso_update (f := ({ · with moving := .none }))
      (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hu fun hl => ?_).2
    have := hk (s.nearest e.path) (by simp) (by rw [nearest_head hl]; exact hl)
    rwa [nearest_head hl] at this
  · exact hu.2

theorem resolve_setSlot {o : Krepi.Spec.Objects.ObjectTable} {r : ObjectRef} {k : Kind} {p : Nat}
    {x : Krepi.Spec.Objects.Slot} (hk : k.pool? ≠ some .process) :
    (o.setSlot .process p x).resolve r k = o.resolve r k := by
  unfold Krepi.Spec.Objects.ObjectTable.resolve
  split
  · rfl
  · rename_i q hq
    rw [Krepi.Proofs.Objects.numberNat_setSlot,
      Krepi.Proofs.Objects.slot?_setSlot_ne _ (Or.inl (by rintro rfl; exact hk hq))]

theorem releaseKeys_setSlot {e : Entry} {p : Nat} {x : Krepi.Spec.Objects.Slot}
    (ho : t.objects = s.objects.setSlot .process p x) (hc : t.counts = s.counts) :
    t.releaseKeys e = s.releaseKeys e := by
  unfold State.releaseKeys State.countAt
  rw [ho, hc]
  cases e.kind <;> first | rfl | rw [resolve_setSlot (by decide)]

/-- A deletion writes the keys of `removeKeys`, computed before it. -/
theorem remove_so {p i : Nat} (hz : ZeroRecords s) (h : s.remove p i = .ok t) :
    State.SameOutside (s.removeKeys p i) s t := by
  rcases RemoveLemmas.remove_ok h with ⟨e, he, hf, s3, h3, hd⟩ | ⟨rfl, -⟩
  · unfold State.removeKeys
    split
    rotate_left
    · rename_i he'; rw [he] at he'; cases he'
    rename_i e' he'
    rw [he] at he'; cases he'
    rw [ite_eq_right_of_eq_false _ _ (by simp [hf])]
    have hk := RemoveLemmas.kept_rmState s p i e
    obtain ⟨sl, r, -, -, hs3⟩ := CapFrameLemmas.credit_ok h3
    have ho : s3.objects = s.objects.setSlot .process p { sl with record := r } := by
      rw [hs3]; simp only [setEntry_objects, hk.objects]
    refine so_trans (so_trans (rmState_so (p := p) (i := i) fun x hx hl =>
      List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _
        (List.mem_map_of_mem (List.mem_filter.2 ⟨hx, hl⟩))))) (so_trans (so_setEntry (by simp))
        (so_withRecord (by simp) h3))) (dropCount_so (zero_setSlot hz ho) hd fun k hk' => ?_)
    rw [releaseKeys_setSlot ho (by rw [hs3]; simp only [setEntry_counts, hk.counts])] at hk'
    rcases List.mem_append.1 hk' with h | h
    · exact List.mem_append_left _ (List.mem_append_right _ h)
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
  · exact so_refl

theorem removeLeaves_so {r : EntryRef} : ∀ (n : Nat) {s t : State} {ks : List Key},
    ZeroRecords s → s.removeLeaves r n = .ok (t, ks) → State.SameOutside ks s t
  | 0, _, _, _, _, h => by
    simp only [State.removeLeaves, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact so_refl
  | n + 1, _, _, _, hz, h => by
    unfold State.removeLeaves at h
    split at h
    · simp only at h
      rw [cap_bind_ok] at h
      obtain ⟨u, h1, h⟩ := h
      rw [cap_bind_ok] at h
      obtain ⟨⟨v, ks'⟩, h2, h⟩ := h
      simp only [cap_pure_ok, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have h1 := remove_so hz h1
      exact so_append h1 (removeLeaves_so n (zero_of_so h1 hz) h2)
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact so_refl

theorem revokeStepKeyed_so {r : EntryRef} {v : RevokeResult} {ks : List Key} (hz : ZeroRecords s)
    (h : s.revokeStepKeyed r = .ok (t, v, ks)) : State.SameOutside ks s t := by
  unfold State.revokeStepKeyed at h
  rw [cap_bind_ok] at h
  obtain ⟨⟨u, ks'⟩, h1, h⟩ := h
  have h1 := removeLeaves_so _ hz h1
  simp only at h
  split at h <;> simp only [cap_pure_ok, Prod.mk.injEq] at h <;> obtain ⟨rfl, -, rfl⟩ := h
  · exact h1
  · exact so_trans (so_mono (fun _ => List.mem_cons_of_mem _) h1)
      (so_update fun _ => List.mem_cons_self ..)

/-- The deletions of a list of slots by any `f` with the recursion of a teardown step. -/
theorem slots_so {p : ObjectRef}
    {f : State → ObjectRef → List Nat → Except CapabilityError (State × List Key)}
    (h0 : ∀ s, f s p [] = .ok (s, []))
    (h1 : ∀ s i is, f s p (i :: is) = if (s.view p i).filled then do
      let s' ← s.remove p.slot.toNat i
      let (s'', ks) ← f s' p is
      pure (s'', s.removeKeys p.slot.toNat i ++ ks) else f s p is) :
    ∀ (l : List Nat) {s s' : State} {ks : List Key}, ZeroRecords s → f s p l = .ok (s', ks) →
      State.SameOutside ks s s'
  | [], _, _, _, _, h => by
    rw [h0, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact so_refl
  | i :: is, s, _, _, hz, h => by
    rw [h1] at h
    split at h
    · rw [cap_bind_ok] at h
      obtain ⟨t, h2, h3⟩ := h
      rw [cap_bind_ok] at h3
      obtain ⟨⟨u, ks'⟩, h4, h5⟩ := h3
      simp only [cap_pure_ok, Prod.mk.injEq] at h5
      obtain ⟨rfl, rfl⟩ := h5
      have h2 := remove_so hz h2
      exact so_append h2 (slots_so h0 h1 is (zero_of_so h2 hz) h4)
    · exact slots_so h0 h1 is hz h

theorem teardown_so {p : ObjectRef} {n : UInt64} {v : TeardownResult} {ks : List Key}
    (hz : ZeroRecords s) (h : s.teardownStepKeyed p n = .ok (t, v, ks)) :
    State.SameOutside ks s t := by
  unfold State.teardownStepKeyed at h
  simp only at h
  obtain ⟨-, h⟩ := DeriveLemmas.ite_throw_ok h
  split at h <;> rw [cap_bind_ok] at h
  · obtain ⟨⟨u, w, ks'⟩, h2, h3⟩ := h
    simp only [cap_pure_ok, Prod.mk.injEq] at h3
    obtain ⟨rfl, -, rfl⟩ := h3
    exact revokeStepKeyed_so hz h2
  · obtain ⟨⟨u, ks'⟩, h2, h3⟩ := h
    simp only [cap_pure_ok, Prod.mk.injEq] at h3
    obtain ⟨rfl, -, rfl⟩ := h3
    refine slots_so ?_ ?_ _ hz h2 <;> intros <;> rfl

/-- A source that resolves with requested rights resolves with none. -/
theorem source_zero {caller : ObjectRef} {hd : UInt64} {r : Nat} {x : Nat × Entry}
    (h : s.resolveHandle caller hd (.source r) = .ok x) :
    s.resolveHandle caller hd (.source 0) = .ok x := by
  obtain ⟨hi, -, he, hep, -, -, hR, -⟩ := CloseLemmas.resolveHandle_ok h
  have hv : s.view caller (Handle.slot hd) = x.2 := by
    unfold State.view; rw [← hi, he]; simp [hep]
  rw [← hv] at hR
  have hR0 : Rights.holds (s.view caller (Handle.slot hd)).rights.toNat (GRANT ||| 0) = true := by
    rw [Nat.or_zero]; exact DeriveLemmas.holds_lor (by rw [Nat.or_comm]; exact hR)
  unfold State.resolveHandle at h ⊢
  extract_lets i e k8 k7 k6 k5 k4 k3 k2 k1 at h
  extract_lets m6 m5 m4 m3 m2 m1
  have e5 : m5 = k5 := by
    simp only [m5, k5, show m6 = k6 from rfl, e, i]
    simp only [Checks.source] at hR ⊢
    simp only [hR, hR0]
  have e1 : m1 = k1 := by simp only [m1, k1, m2, k2, m3, k3, m4, k4, e5]; rfl
  rw [e1]; exact h

theorem install_so {p r : ObjectRef} {sl rt rc hd : UInt64} {k : Kind}
    (h : s.install p sl k r rt rc = .ok (t, hd)) : State.SameOutside (State.installKeys p sl k r) s t := by
  obtain ⟨-, -, -, -, -, -, R, hp, -⟩ := InstallLemmas.install_ok h
  refine so_mono (fun x hx => ?_) (place_so hp)
  simpa [State.placeKeys, State.installKeys, not_live_none, InstallLemmas.installCap] using hx

theorem child_some {caller : ObjectRef} {src : UInt64} {r : Nat} {si : Nat} {se : Entry}
    (h : s.resolveHandle caller src (.source r) = .ok (si, se)) :
    s.childOf caller src = some (refAt caller si se.generation, se) := by
  unfold State.childOf; rw [source_zero h]

theorem derive_so {a : ObjectRef} {src rt sl b hd : UInt64} (h : s.derive a src rt sl b = .ok (t, hd)) :
    State.SameOutside (s.deriveKeys a src sl) s t := by
  obtain ⟨-, -, si, se, _, _, R, hr, -, -, hn, hp⟩ := DeriveLemmas.derive_ok h
  obtain ⟨rfl, -, -⟩ := DeriveLemmas.newPath_ok hn
  unfold State.deriveKeys; rw [child_some hr]
  have := place_so hp
  exact so_mono (fun _ hx => hx) this

theorem copy_so {a : ObjectRef} {src sl hd : UInt64} (h : s.copy a src sl = .ok (t, hd)) :
    State.SameOutside (s.deriveKeys a src sl) s t := by
  obtain ⟨-, si, se, _, _, R, hr, -, hn, hp⟩ := DeriveLemmas.copy_ok h
  obtain ⟨rfl, -, -⟩ := DeriveLemmas.newPath_ok hn
  unfold State.deriveKeys; rw [child_some hr]
  have := place_so hp
  exact so_mono (fun _ hx => hx) this

theorem reserve_so {a b : ObjectRef} {src rt sl : UInt64} {m : TransferMode} {r : EntryRef}
    (hw : s.WellFormed) (h : s.reserve a src rt m b sl = .ok (t, r)) :
    State.SameOutside (s.reserveKeys a src b sl) s t := by
  obtain ⟨-, -, si, se, _, _, s1, hr, -, hn, hp, hm⟩ := ReserveLemmas.reserve_ok h
  obtain ⟨rfl, -, -⟩ := DeriveLemmas.newPath_ok hn
  unfold State.reserveKeys; rw [child_some hr]
  have h1 := place_so hp
  rcases hm with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact h1
  · refine so_trans h1 (so_update fun _ => ?_)
    unfold State.placeKeys
    exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem
      (List.mem_filter.2 ⟨by simp, (DeriveLemmas.source_ok hw hr).2.1⟩))))

theorem close_so {a : ObjectRef} {hd : UInt64} (hz : ZeroRecords s) (h : s.close a hd = .ok t) :
    State.SameOutside (s.closeKeys a hd) s t := by
  obtain ⟨i, e, hr, h⟩ := CloseLemmas.close_ok h
  unfold State.closeKeys; rw [← (CloseLemmas.resolveHandle_ok hr).1]
  exact remove_so hz h

theorem revoke_so {a : ObjectRef} {hd : UInt64} {v : RevokeResult} (hz : ZeroRecords s)
    (h : s.revoke a hd = .ok (t, v)) : State.SameOutside (s.revokeKeys a hd) s t := by
  obtain ⟨i, e, hr, ⟨hm, h⟩ | ⟨hm, hc, rfl, -⟩ | ⟨-, rfl, -⟩⟩ := RevokeLemmas.revoke_ok h
  · unfold State.revokeKeys State.revokeStep at *
    rw [hr]; simp only [hm, beq_self_eq_true, ite_true]
    cases hk : s.revokeStepKeyed (refAt a i e.generation) with
    | error => rw [hk] at h; cases h
    | ok y =>
      obtain ⟨u, w, ks⟩ := y
      rw [hk] at h; simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact revokeStepKeyed_so hz hk
  · unfold State.revokeKeys; rw [hr]; simp only [hm, hc]
    exact so_update fun _ => List.mem_singleton_self _
  · exact so_refl

theorem commit_so {r : EntryRef} {hd : UInt64} (hz : ZeroRecords s) (h : s.commit r = .ok (t, hd)) :
    State.SameOutside (s.commitKeys r) s t := by
  obtain ⟨e, hc, hm⟩ := CommitLemmas.commit_ok h
  unfold State.commitKeys
  split
  rotate_left
  · rename_i he; rw [hc] at he; cases he
  rename_i e' he; rw [hc] at he; cases he
  rcases hm with ⟨hm, h⟩ | ⟨hm, rfl⟩
  · simp only [hm, beq_self_eq_true, ite_true]
    exact so_trans (so_setEntry (List.mem_cons_self ..))
      (so_mono (fun _ => List.mem_cons_of_mem _) (remove_so hz h))
  · rw [ite_eq_right_of_eq_false _ _ (by simpa using hm)]
    exact so_setEntry (List.mem_singleton_self _)

theorem abort_so {r : EntryRef} {v : AbortResult} (hz : ZeroRecords s) (h : s.abort r = .ok (t, v)) :
    State.SameOutside (s.abortKeys r) s t := by
  unfold State.abortKeys
  rcases CommitLemmas.abort_ok h with ⟨hr, rfl⟩ | ⟨hr, h⟩
  · exact so_refl
  · rw [hr]; exact remove_so hz h

theorem teardownStep_so {p : ObjectRef} {n : UInt64} {v : TeardownResult} (hz : ZeroRecords s)
    (h : s.teardownStep p n = .ok (t, v)) : State.SameOutside (s.teardownKeys p n) s t := by
  unfold State.teardownKeys State.teardownStep at *
  cases hk : s.teardownStepKeyed p n with
  | error => rw [hk] at h; cases h
  | ok y =>
    obtain ⟨u, w, ks⟩ := y
    rw [hk] at h; simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact teardown_so hz hk

/-- The core of `WritesWithinKeys` on one state. -/
theorem writes_core (hw : s.WellFormed) (ho : s.objects.WellFormed) :
    (∀ (s' : State) (p : ObjectRef) (sl : UInt64) (k : Kind) (r : ObjectRef) (rt rc h : UInt64),
      s.install p sl k r rt rc = .ok (s', h) →
        State.SameOutside (State.installKeys p sl k r) s s') ∧
    (∀ (s' : State) (a : ObjectRef) (src rt sl b h : UInt64),
      s.derive a src rt sl b = .ok (s', h) → State.SameOutside (s.deriveKeys a src sl) s s') ∧
    (∀ (s' : State) (a : ObjectRef) (src sl h : UInt64), s.copy a src sl = .ok (s', h) →
      State.SameOutside (s.deriveKeys a src sl) s s') ∧
    (∀ (s' : State) (a : ObjectRef) (h : UInt64), s.close a h = .ok s' →
      State.SameOutside (s.closeKeys a h) s s') ∧
    (∀ (s' : State) (a : ObjectRef) (h : UInt64) (v : RevokeResult), s.revoke a h = .ok (s', v) →
      State.SameOutside (s.revokeKeys a h) s s') ∧
    (∀ (s' : State) (a b : ObjectRef) (src rt sl : UInt64) (m : TransferMode) (r : EntryRef),
      s.reserve a src rt m b sl = .ok (s', r) → State.SameOutside (s.reserveKeys a src b sl) s s') ∧
    (∀ (s' : State) (r : EntryRef) (h : UInt64), s.commit r = .ok (s', h) →
      State.SameOutside (s.commitKeys r) s s') ∧
    (∀ (s' : State) (r : EntryRef) (v : AbortResult), s.abort r = .ok (s', v) →
      State.SameOutside (s.abortKeys r) s s') ∧
    ∀ (s' : State) (p : ObjectRef) (n : UInt64) (v : TeardownResult),
      s.teardownStep p n = .ok (s', v) → State.SameOutside (s.teardownKeys p n) s s' := by
  have hz : ZeroRecords s := fun q i sl hq hs =>
    ((Krepi.Proofs.Objects.wf_shaped ho hs).2.2.resolve_left fun h => hq h.1)
  exact ⟨fun _ _ _ _ _ _ _ _ => install_so, fun _ _ _ _ _ _ _ => derive_so,
    fun _ _ _ _ _ => copy_so, fun _ _ _ => close_so hz, fun _ _ _ _ => revoke_so hz,
    fun _ _ _ _ _ _ _ _ => reserve_so hw, fun _ _ _ => commit_so hz, fun _ _ _ => abort_so hz,
    fun _ _ _ _ => teardownStep_so hz⟩

end Krepi.Proofs.Capabilities.CapWritesLemmas
