module

public import Krepi.Proofs.Capabilities.RemoveChainLemmas
public import Krepi.Proofs.Capabilities.CapFrameLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Capabilities.CapTableLemmas
import Krepi.Proofs.Objects.TableLemmas
import Krepi.Proofs.Objects.QuotaLemmas
import Krepi.Proofs.Objects.WriteSetLemmas

/-!
# Capabilities: `State.remove`

The deletion of a filled entry keeps the state well-formed
(`remove_wellFormed`) and every functional invariant (`remove_holds`;
`remove_holds_of` needs the moves to match only at the other entries); it
removes one filled entry from its table (`remove_filledIn`,
`remove_filledCount`), marks none (`remove_markedCount`), and changes the
object table by the credit of one capability slot and, at the last
capability of an endpoint or a notification, its release
(`remove_objects`). A slot without a filled entry is kept.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Capabilities.RemoveHoldsLemmas

open Krepi.Spec.Capabilities
open Krepi.Spec.Objects (Kind ObjectRef ObjectTable Slot SlotState QuotaRecord Item)
open Krepi.Proofs.Capabilities.CapTableLemmas Krepi.Proofs.Capabilities.CapFrameLemmas
open Krepi.Proofs.Capabilities.RemoveLemmas

/-! ## The object table after the release of a last capability -/

/-- The ordinary usage of capability slots of the record of a slot. -/
def usage (x : Slot) : Nat := (x.record.get .capabilitySlots).ordinary.toNat

/-- The state and generation of a slot. -/
def sg (x : Slot) : SlotState × UInt64 := (x.state, x.generation)

/-- `o'` after the release of slot `j` of pool `q` of `o`: the other slots and
the usages kept, slot `j` neither allocated nor below. -/
structure Released (o o' : ObjectTable) (q : Krepi.Spec.Objects.Pool) (j : Nat) : Prop where
  ne : q ≠ .process
  caps : o'.caps = o.caps
  first : o'.first = o.first
  use : ∀ j', (o'.slot? .process j').map usage = (o.slot? .process j').map usage
  other : ∀ q' j', (q' = q → j' ≠ j) → (o'.slot? q' j').map sg = (o.slot? q' j').map sg
  slot : ∃ x y, o.slot? q j = some x ∧ o'.slot? q j = some y ∧ y.owner? = none ∧
    (x.generation.toNat < y.generation.toNat ∨ (y.generation = x.generation ∧ y.isFree = false))

theorem Released.record {o o₁ : ObjectTable} {q : Krepi.Spec.Objects.Pool} {j m : Nat} {x : Slot}
    {r : QuotaRecord} (h : Released o o₁ q j) (hx : o₁.slot? .process m = some x)
    (hu : usage { x with record := r } = usage x) :
    Released o (o₁.setSlot .process m { x with record := r }) q j := by
  have hs : (o₁.slot? .process m).isSome := by rw [hx]; rfl
  refine ⟨h.ne, by simp [h.caps], by simp [h.first], fun j' => ?_, fun q' j' hn => ?_, ?_⟩
  · rw [← h.use j', Krepi.Proofs.Objects.slot?_setSlot]
    split
    · rename_i hj; obtain ⟨-, rfl, -⟩ := hj; rw [hx]; exact congrArg some hu
    · rfl
  · rw [← h.other q' j' hn, Krepi.Proofs.Objects.slot?_setSlot]
    split
    · rename_i hj; obtain ⟨rfl, rfl, -⟩ := hj; rw [hx]; rfl
    · rfl
  · obtain ⟨x₀, y, h1, h2, h3⟩ := h.slot
    exact ⟨x₀, y, h1, by rw [Krepi.Proofs.Objects.slot?_setSlot_ne _ (Or.inl h.ne)]; exact h2, h3⟩

theorem release_ok {s s' : State} {q : Krepi.Spec.Objects.Pool} {r : ObjectRef} {item : Item}
    (hq : q ≠ .process) (hi : item ≠ .capabilitySlots) (h : s.release q r item = .ok s') :
    s'.tables = s.tables ∧ s'.counts = s.counts ∧ Released s.objects s'.objects q r.slot.toNat := by
  unfold State.release at h
  split at h
  · cases h
  rename_i sl hsl
  split at h
  · cases h
  rename_i sl' c' hrc
  obtain ⟨-, -, -, hcase⟩ := Krepi.Proofs.Objects.releaseCopy_ok hrc
  have hs : (s.objects.slot? q r.slot.toNat).isSome := by rw [hsl]; rfl
  have h1 : Released s.objects ((s.objects.setSlot q r.slot.toNat sl').setCounts q c') q
      r.slot.toNat := by
    refine ⟨hq, by simp, by simp, fun j' => ?_, fun q' j' hn => ?_, sl, sl', hsl, ?_, ?_, ?_⟩
    · rw [Krepi.Proofs.Objects.slot?_setCounts,
        Krepi.Proofs.Objects.slot?_setSlot_ne _ (Or.inl (Ne.symm hq))]
    · rw [Krepi.Proofs.Objects.slot?_setCounts, Krepi.Proofs.Objects.slot?_setSlot_ne _
        (by by_cases h' : q' = q; exact Or.inr (hn h'); exact Or.inl h')]
    · rw [Krepi.Proofs.Objects.slot?_setCounts, Krepi.Proofs.Objects.slot?_setSlot_self _ hs]
    · rcases hcase with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> rfl
    · rcases hcase with ⟨hg, rfl, -⟩ | ⟨-, rfl, -⟩
      · left
        show sl.generation.toNat < (sl.generation + 1).toNat
        rw [UInt64.toNat_add, UInt64.toNat_one,
          Nat.mod_eq_of_lt (by simp [Krepi.Spec.Objects.GENERATION_MAX] at hg; omega)]
        omega
      · exact Or.inr ⟨rfl, rfl⟩
  simp only at h
  split at h
  · split at h
    · simp only [Except.ok.injEq] at h; subst h
      exact ⟨rfl, rfl, h1.ne, h1.caps, h1.first, h1.use, h1.other, h1.slot⟩
    · cases h
  · split at h
    · obtain ⟨x, r', hx, hr, rfl⟩ := withRecord_ok h
      refine ⟨rfl, rfl, h1.record hx ?_⟩
      obtain ⟨-, rfl⟩ := Krepi.Proofs.Objects.credit_ordinary_ok.1 hr
      simp only [usage, Krepi.Proofs.Objects.quota_get_set_ne _ _ (Ne.symm hi)]
    · cases h
  · cases h

/-- The count of the deleted entry: nothing when it counts for no slot, else its
slot minus one, with the release at the last capability. -/
theorem dropCount_ok {t t' : State} {e : Entry} (hf : e.filled = true) (h : t.dropCount e = .ok t') :
    (t' = t ∧ ∀ q j, t.countsFor q j e = false) ∨
    ∃ q, (∀ q' j', t.countsFor q' j' e = true ↔ q' = q ∧ j' = e.object.slot.toNat) ∧
      (t' = t.setCount q e.object.slot.toNat (t.countAt q e.object.slot.toNat - 1) ∨
        ∃ item, q ≠ .process ∧ item ≠ .capabilitySlots ∧ t.countAt q e.object.slot.toNat ≤ 1 ∧
          (t.setCount q e.object.slot.toNat (t.countAt q e.object.slot.toNat - 1)).release q
            e.object item = .ok t') := by
  unfold State.dropCount at h
  split at h
  · rename_i hk; cases h
    exact Or.inl ⟨rfl, fun q j => by rw [countsFor_eq, hk]; simp⟩
  · rename_i _ _ q hp hr
    split at h
    · rename_i sl hsl
      right
      refine ⟨q, fun q' j' => ?_, ?_⟩
      · have : resolves t.objects e.object e.kind = true := resolves_iff.2 ⟨sl, hsl⟩
        rw [countsFor_eq, hf, hp, this]
        by_cases h1 : q' = q
        · subst h1
          by_cases h2 : j' = e.object.slot.toNat
          · subst h2; simpa using hr
          · have := Ne.symm h2; simp [h2, this]
        · have := Ne.symm h1; simp [h1, this]
      · simp only at h
        split at h
        · rename_i item hit
          split at h
          · rename_i hn
            refine Or.inr ⟨item, ?_, ?_, hn, h⟩ <;> cases hke : e.kind <;>
              simp_all [releasedItem?, Krepi.Spec.Objects.Kind.pool?] <;> (subst_vars; decide)
          · simp only [Except.ok.injEq] at h; exact Or.inl h.symm
        · simp only [Except.ok.injEq] at h; exact Or.inl h.symm
    · rename_i hsl
      cases h
      refine Or.inl ⟨rfl, fun q' j' => ?_⟩
      have : resolves t.objects e.object e.kind = false := by
        unfold resolves; rw [hsl]
      rw [countsFor_eq, this]; simp
  · cases h
    exact Or.inl ⟨rfl, fun q j => by rw [countsFor_eq]; simp_all⟩

theorem dropCount_frame {t t' : State} {e : Entry} (hf : e.filled = true)
    (h : t.dropCount e = .ok t') : t'.tables = t.tables ∧ t'.objects.caps = t.objects.caps ∧
      ∀ q, (t'.counts.get q).length = (t.counts.get q).length := by
  rcases dropCount_ok hf h with ⟨rfl, -⟩ | ⟨q, -, rfl | ⟨item, hq, hi, -, hr⟩⟩
  · exact ⟨rfl, rfl, fun _ => rfl⟩
  · exact ⟨rfl, rfl, setCount_length _ _ _ _⟩
  · obtain ⟨h1, h2, h3⟩ := release_ok hq hi hr
    exact ⟨h1, h3.caps, fun q' => by rw [h2]; exact setCount_length _ _ _ _ _⟩

/-! ## Invariants on the object table -/

theorem epochsMatch_congr {t t' : State} (ht : t'.tables = t.tables)
    (hp : ∀ j, (t'.objects.slot? .process j).map sg = (t.objects.slot? .process j).map sg)
    (h : t.EpochsMatch) : t'.EpochsMatch := by
  intro c hc
  have h' := h c (cells_of_tables ht ▸ hc)
  have hq := hp c.process
  unfold State.epochOk at h' ⊢
  cases hx : t.objects.slot? .process c.process with
  | none => rw [hx] at h'; cases h'
  | some x =>
    rw [hx] at h' hq
    cases hy : t'.objects.slot? .process c.process with
    | none => rw [hy] at hq; cases hq
    | some y =>
      rw [hy] at hq
      simp only [Option.map_some, Option.some.injEq, sg, Prod.mk.injEq] at hq
      simp only [hq.2, slot_isFree_congr hq.1, slot_liveAt_congr hq.1 hq.2]
      exact h'

theorem objectFresh_mono {t t' : State} {e : Entry} (hn : t'.objects.first = t.objects.first)
    (hs : ∀ q x, t.objects.slot? q e.object.slot.toNat = some x → ∃ y,
      t'.objects.slot? q e.object.slot.toNat = some y ∧ (x.generation.toNat < y.generation.toNat ∨
        (y.generation = x.generation ∧ (x.isFree = false → y.isFree = false))))
    (h : t.objectFresh e = true) : t'.objectFresh e = true := by
  unfold State.objectFresh at h ⊢
  have hnum : ∀ q, t'.objects.numberNat q = t.objects.numberNat q := fun q => by
    simp [ObjectTable.numberNat, hn]
  cases hk : (objectKind e.kind).pool? with
  | none => rw [hk] at h; cases h
  | some q =>
    simp only [hk, hnum] at h ⊢
    cases hx : t.objects.slot? q e.object.slot.toNat with
    | none => rw [hx] at h; simp at h
    | some x =>
      rw [hx] at h
      obtain ⟨y, hy, hm⟩ := hs q x hx
      rw [hy]
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
        Bool.not_eq_true'] at h ⊢
      refine ⟨h.1, ?_⟩
      rcases h.2 with h2 | ⟨h2, h3⟩ <;> rcases hm with hm | ⟨hm1, hm2⟩
      · exact Or.inl (by omega)
      · exact Or.inl (by rw [hm1]; exact h2)
      · exact Or.inl (by rw [h2]; exact hm)
      · exact Or.inr ⟨h2.trans hm1.symm, hm2 h3⟩

theorem resolves_at {o o' : ObjectTable} {r : ObjectRef} {k : Kind} {q : Krepi.Spec.Objects.Pool}
    (hk : k.pool? = some q) (hf : o'.first = o.first)
    (hs : (o'.slot? q r.slot.toNat).map sg = (o.slot? q r.slot.toNat).map sg) :
    resolves o' r k = resolves o r k := by
  have hn : o'.numberNat q = o.numberNat q := by simp [ObjectTable.numberNat, hf]
  unfold resolves ObjectTable.resolve
  simp only [hk, hn]
  by_cases h : o.numberNat q = r.pool.toNat
  · simp only [h, ne_eq, not_true_eq_false, ite_false]
    cases hx : o.slot? q r.slot.toNat with
    | none =>
      rw [hx] at hs
      cases hy : o'.slot? q r.slot.toNat with
      | none => rfl
      | some y => rw [hy] at hs; cases hs
    | some x =>
      rw [hx] at hs
      cases hy : o'.slot? q r.slot.toNat with
      | none => rw [hy] at hs; cases hs
      | some y =>
        rw [hy] at hs
        simp only [Option.map_some, Option.some.injEq, sg, Prod.mk.injEq] at hs
        simp only [slot_liveAt_congr hs.1 hs.2]
        by_cases hl : x.liveAt r.generation = true <;> simp [hl]
  · simp only [h, ne_eq, not_false_eq_true, ite_true]

theorem holders_congr {t t' : State} {q : Krepi.Spec.Objects.Pool} {j : Nat}
    (ht : t'.tables = t.tables) (hf : t'.objects.first = t.objects.first)
    (hs : (t'.objects.slot? q j).map sg = (t.objects.slot? q j).map sg) :
    t'.holders q j = t.holders q j := by
  rw [holders_eq, holders_eq, ht]
  congr 1
  apply List.map_congr_left
  intro tb _
  apply List.countP_congr
  intro x _
  rw [countsFor_eq, countsFor_eq]
  cases hp : x.kind.pool? == some q <;> cases hj : x.object.slot.toNat == j <;>
    simp only [Bool.and_false, Bool.false_and, Bool.and_true]
  rw [resolves_at (beq_iff_eq.1 hp) hf (by rw [beq_iff_eq.1 hj]; exact hs)]

theorem holders_dead {t : State} {q : Krepi.Spec.Objects.Pool} {j : Nat} {y : Slot}
    (hy : t.objects.slot? q j = some y) (ho : y.owner? = none) : t.holders q j = 0 := by
  unfold State.holders
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro c _ h
  rw [countsFor_eq] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨-, hk⟩, hj⟩, hr⟩ := h
  obtain ⟨sl, hsl⟩ := resolves_iff.1 hr
  unfold ObjectTable.resolve at hsl
  simp only [hk] at hsl
  split at hsl
  · cases hsl
  · rw [hj, hy] at hsl
    simp only at hsl
    split at hsl
    · rename_i hl; simp [Slot.liveAt, ho] at hl
    · cases hsl

theorem usageOk_of {s u t : State} {p' k : Nat} (hu : s.usageOk p' = true)
    (hf : t.filledIn p' + k = s.filledIn p')
    (h1 : (t.objects.slot? .process p').map usage = (u.objects.slot? .process p').map usage)
    (h2 : (u.objects.slot? .process p').map (fun x => usage x + k) =
      (s.objects.slot? .process p').map usage) : t.usageOk p' = true := by
  unfold State.usageOk at hu ⊢
  cases hx : s.objects.slot? .process p' <;> cases hy : u.objects.slot? .process p' <;>
    cases hz : t.objects.slot? .process p' <;> simp_all [usage]
  omega

theorem credit_usage {t t' : State} {p : Nat} (h : t.credit p = .ok t') (j : Nat) :
    (t'.objects.slot? .process j).map (fun x => usage x + if j = p then 1 else 0) =
      (t.objects.slot? .process j).map usage := by
  obtain ⟨sl, r', hsl, hr, rfl⟩ := credit_ok h
  obtain ⟨h1, rfl⟩ := Krepi.Proofs.Objects.credit_ordinary_ok.1 hr
  simp only
  rw [Krepi.Proofs.Objects.slot?_setSlot]
  by_cases hj : j = p
  · subst hj
    simp only [hsl, Option.isSome_some, and_self, ite_true, Option.map_some, Option.some.injEq,
      usage, Krepi.Proofs.Objects.quota_get_set_self]
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 h1)]
    simp only [UInt64.toNat_one] at h1 ⊢
    omega
  · simp [hj]

/-! ## The deletion -/

theorem holders_del {s : State} {p i : Nat} {e : Entry} (h : At s p i e)
    (q : Krepi.Spec.Objects.Pool) (j : Nat) :
    (delState s p i e).holders q j + (if s.countsFor q j e then 1 else 0) = s.holders q j := by
  have hTo : (delState s p i e).objects = s.objects := (kept_rmState s p i e).objects
  have hc : (delState s p i e).countsFor q j = s.countsFor q j := by
    funext x; unfold State.countsFor; rw [hTo]
  rw [holders_eq, holders_eq, hc]
  have := h.sum_del (Q := s.countsFor q j) fun x y k => by
    unfold State.countsFor; rw [k.filled, k.kind, k.object]
  rw [this, countsFor_eq s q j e.deleted, deleted_filled]
  simp

theorem markedCount_eq (s : State) :
    s.markedCount = (s.tables.map (·.countP (·.revocation == .removing))).sum := by
  rw [State.markedCount, ← List.countP_eq_length_filter]
  exact countP_cells s (fun x => x.revocation == .removing)

theorem cell_eq {s : State} {p i : Nat} {e : Entry} (he : s.entry? p i = some e) {c : Cell}
    (hc : c ∈ s.cells) (h1 : c.process = p) (h2 : c.slot = i) : c.entry = e := by
  have : s.entry? p i = some c.entry := by rw [← h1, ← h2]; exact mk_mem_cells.1 hc
  rw [he] at this; exact (Option.some.inj this).symm

/-- The moves match at every filled entry but that of slot `i` of table `p`. -/
def MovesBut (s : State) (p i : Nat) : Prop :=
  ∀ c ∈ s.cells, c.entry.filled = true → ¬(c.process = p ∧ c.slot = i) → s.moveOk c = true

theorem movesBut_of (h : s.MovesMatch) (p i : Nat) : MovesBut s p i := fun c hc hf _ => h c hc hf

/-- The cases of a deletion: a slot without a filled entry is kept; a filled
entry is deleted, credited and its count dropped. -/
theorem remove_cases {s s' : State} {p i : Nat} (h : s.remove p i = .ok s') :
    (s' = s ∧ (s.entry? p i).any Entry.filled = false) ∨
      ∃ e, s.entry? p i = some e ∧ e.filled = true ∧ ∃ s3,
        (delState s p i e).credit p = .ok s3 ∧ s3.dropCount e = .ok s' := by
  rcases remove_ok h with ⟨e, he, hf, s3, h1, h2⟩ | ⟨hs, hn⟩
  · exact Or.inr ⟨e, he, hf, s3, h1, h2⟩
  · refine Or.inl ⟨hs, ?_⟩
    cases he : s.entry? p i with
    | none => rfl
    | some e => simp [hn e he]

theorem remove_tables {s s' : State} {p i : Nat} {e : Entry} (hf : e.filled = true) {s3 : State}
    (h3 : (delState s p i e).credit p = .ok s3) (hd : s3.dropCount e = .ok s') :
    s'.tables = (delState s p i e).tables ∧ s'.objects.caps = s.objects.caps ∧
      ∀ q, (s'.counts.get q).length = (s.counts.get q).length := by
  obtain ⟨h1, h2, h3⟩ := sameSlots_withRecord h3
  obtain ⟨d1, d2, d3⟩ := dropCount_frame hf hd
  have hk := kept_rmState s p i e
  refine ⟨d1.trans h2, d2.trans (h1.1.trans ?_), fun q => (d3 q).trans ?_⟩
  · exact congrArg ObjectTable.caps hk.objects
  · rw [h3]; exact congrArg (fun c => (c.get q).length) hk.counts

/-- The deletion keeps the state well-formed. -/
theorem remove_wellFormed {s s' : State} {p i : Nat} (hw : s.WellFormed)
    (h : s.remove p i = .ok s') : s'.WellFormed := by
  rcases remove_cases h with ⟨rfl, -⟩ | ⟨e, he, hf, s3, h3, hd⟩
  · exact hw
  · obtain ⟨t1, t2, t3⟩ := remove_tables hf h3 hd
    have hT := (At.wellFormed_del ⟨hw, he, hf⟩ : (delState s p i e).WellFormed)
    exact wellFormed_of hT t1 (t2.trans (congrArg ObjectTable.caps (kept_rmState s p i e).objects).symm)
      fun q => (t3 q).trans (congrArg (fun c => (c.get q).length) (kept_rmState s p i e).counts).symm

/-- The deletion keeps every functional invariant; the moves need to match
only at the entries of other slots. -/
theorem remove_holds_of {s s' : State} {p i : Nat} (hw : s.WellFormed)
    (hh : s.EpochsMatch ∧ s.ObjectsFresh ∧ s.RefsFresh ∧ s.LinksMatch ∧ s.ChildrenListed ∧
      s.PathsMatch ∧ s.Attenuated ∧ s.Counted ∧ s.UsageCovers ∧ s.MarksShaped)
    (hmv : MovesBut s p i) (h : s.remove p i = .ok s') : s'.Holds := by
  obtain ⟨hE, hO, hR, hL, hC, hP, hA, hN, hU, hM⟩ := hh
  rcases remove_cases h with ⟨rfl, hn⟩ | ⟨e, he, hf, s3, h3, hd⟩
  · refine ⟨hE, hO, hR, hL, hC, hP, hA, hN, hU, hM, fun c hc hfc => hmv c hc hfc ?_⟩
    rintro ⟨h1, h2⟩
    have he : s'.entry? p i = some c.entry := by rw [← h1, ← h2]; exact mk_mem_cells.1 hc
    rw [he] at hn; simp [hfc] at hn
  have ha : At s p i e := ⟨hw, he, hf⟩
  have hc : RemoveChainLemmas.Ctx s p i e := ⟨ha, hR, hL, hC, hP, hA⟩
  have hk := kept_rmState s p i e
  have hTo : (delState s p i e).objects = s.objects := hk.objects
  have hTc : (delState s p i e).counts = s.counts := hk.counts
  obtain ⟨c1, c2, c3⟩ := sameSlots_withRecord h3
  obtain ⟨t1, t2, -⟩ := remove_tables hf h3 hd
  have hcf : ∀ q j x, s3.countsFor q j x = s.countsFor q j x := fun q j x => by
    rw [countsFor_sameSlots c1]; unfold State.countsFor; rw [hTo]
  have hca : ∀ q j, s3.countAt q j = s.countAt q j := fun q j => by
    simp only [State.countAt, c3, hTc]
  have hcap : ∀ q j, j < s'.objects.capacity q → j < s.objects.capacity q := fun q j hj => by
    simpa [ObjectTable.capacity, t2] using hj
  have hNT : ∀ q ∈ Krepi.Spec.Objects.Pool.all, ∀ j < s'.objects.capacity q,
      s.countAt q j = (delState s p i e).holders q j + if s.countsFor q j e then 1 else 0 :=
    fun q hq j hj => by rw [holders_del ha, hN q hq j (hcap q j hj)]
  have hmT : (delState s p i e).MovesMatch := RemoveLinkLemmas.Ctx.movesMatch_del ha fun c hcm hfc hne =>
    hmv c hcm hfc fun ⟨h1, h2⟩ => hne (by
      show c.entry.ref c.process c.slot = e.ref p i; rw [h1, h2, cell_eq he hcm h1 h2])
  have hE3 : s3.EpochsMatch := epochsMatch_sameSlots c1 c2 (RemoveLinkLemmas.Ctx.epochsMatch_del ha hE)
  have hO3 : s3.ObjectsFresh := objectsFresh_sameSlots c1 c2 (RemoveLinkLemmas.Ctx.objectsFresh_del ha hO)
  have hlen : s'.tables.length = s.tables.length := by
    rw [t1]; unfold delState; rw [length_setEntry]; exact hk.length
  have hU' : (∀ j, (s'.objects.slot? .process j).map usage = (s3.objects.slot? .process j).map usage) →
      s'.UsageCovers := fun hs p' hp' => by
    rw [hlen] at hp'
    refine usageOk_of (hU p' hp') ?_ (hs p') (by rw [credit_usage h3 p', hTo])
    rw [filledIn_of_tables t1]; exact ha.filledIn_del p'
  have hrest : ∀ t : State, t.tables = (delState s p i e).tables → t.EpochsMatch → t.ObjectsFresh →
      t.Counted → t.UsageCovers → t.Holds := fun t ht h1 h2 h3 h4 =>
    ⟨h1, h2, (refsFresh_of_tables ht).2 hc.refsFresh_del, (linksMatch_of_tables ht).2 hc.linksMatch_del,
      (childrenListed_of_tables ht).2 hc.childrenListed_del, (pathsMatch_of_tables ht).2 hc.pathsMatch_del,
      (attenuated_of_tables ht).2 hc.attenuated_del, h3, h4,
      (marksShaped_of_tables ht).2 (RemoveLinkLemmas.Ctx.marksShaped_del ha hM),
      (movesMatch_of_tables ht).2 hmT⟩
  refine hrest s' t1 ?_ ?_ ?_ ?_
  all_goals rcases dropCount_ok hf hd with ⟨rfl, hnc⟩ | ⟨q0, hiff, rfl | ⟨item, hq0, hit, hn1, hrel⟩⟩
  -- epochs
  · exact hE3
  · exact epochsMatch_sameSlots (sameSlots_refl _) rfl hE3
  · obtain ⟨r1, -, r3⟩ := release_ok hq0 hit hrel
    exact epochsMatch_congr r1 (fun j => r3.other _ j fun h => absurd h.symm r3.ne) hE3
  -- objects
  · exact hO3
  · exact objectsFresh_sameSlots (sameSlots_refl _) rfl hO3
  · obtain ⟨r1, -, r3⟩ := release_ok hq0 hit hrel
    intro c hcm hfc
    refine objectFresh_mono r3.first (fun q x hx => ?_) (hO3 c (cells_of_tables r1 ▸ hcm) hfc)
    by_cases hqj : q = q0 ∧ c.entry.object.slot.toNat = e.object.slot.toNat
    · obtain ⟨rfl, hj⟩ := hqj
      obtain ⟨x₀, y, hx₀, hy, -, hm⟩ := r3.slot
      rw [hj] at hx ⊢
      have : x₀ = x := Option.some.inj (hx₀.symm.trans hx)
      subst this
      exact ⟨y, hy, hm.imp id fun ⟨a, b⟩ => ⟨a, fun _ => b⟩⟩
    · have := r3.other q _ fun h1 h2 => hqj ⟨h1, h2⟩
      rw [hx] at this
      cases hy : s'.objects.slot? q c.entry.object.slot.toNat with
      | none => rw [hy] at this; cases this
      | some y =>
        rw [hy] at this
        simp only [Option.map_some, Option.some.injEq, sg, Prod.mk.injEq] at this
        exact ⟨y, rfl, Or.inr ⟨this.2, by rw [slot_isFree_congr this.1]; exact id⟩⟩
  -- counts
  · intro q hq j hj
    have h' := hNT q hq j hj
    rw [← hcf q j e, hnc q j] at h'
    simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at h'
    rw [hca, h', holders_sameSlots c1 c2]
  · intro q hq j hj
    have h' := hNT q hq j hj
    rw [countAt_setCount, holders_sameSlots (s' := s3.setCount _ _ _) c1 c2]
    split
    · rename_i hqj
      obtain ⟨rfl, rfl, -⟩ := hqj
      rw [← hcf, (hiff _ _).2 ⟨rfl, rfl⟩] at h'
      simp only [ite_true] at h'
      rw [hca]; omega
    · rename_i hqj
      have : s.countsFor q j e = false := by
        rw [← hcf]
        cases hb : s3.countsFor q j e
        · rfl
        · obtain ⟨rfl, rfl⟩ := (hiff _ _).1 hb
          refine absurd ⟨rfl, rfl, ?_⟩ hqj
          rw [c3, hTc, hw.2.2.2.1 q hq]; exact hcap q _ hj
      rw [this] at h'
      simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at h'
      rw [hca, h']
  · obtain ⟨r1, r2, r3⟩ := release_ok hq0 hit hrel
    intro q hq j hj
    have h' := hNT q hq j hj
    by_cases hqj : q = q0 ∧ j = e.object.slot.toNat
    · obtain ⟨rfl, rfl⟩ := hqj
      obtain ⟨-, y, -, hy, hy0, -⟩ := r3.slot
      have hcs : s'.countAt q e.object.slot.toNat = (s3.setCount q e.object.slot.toNat
          (s3.countAt q e.object.slot.toNat - 1)).countAt q e.object.slot.toNat := by
        simp only [State.countAt, r2]
      rw [holders_dead hy hy0, hcs, countAt_setCount]
      split
      · omega
      · rename_i hc'
        refine absurd ⟨rfl, rfl, ?_⟩ hc'
        rw [c3, hTc, hw.2.2.2.1 q hq]; exact hcap q _ hj
    · have : s.countsFor q j e = false := by
        rw [← hcf]
        cases hb : s3.countsFor q j e
        · rfl
        · exact absurd ((hiff _ _).1 hb) hqj
      rw [this] at h'
      simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at h'
      rw [holders_congr (t := s3.setCount q0 _ _) r1 r3.first (r3.other q j fun h1 h2 => hqj ⟨h1, h2⟩),
        holders_sameSlots (s' := s3.setCount _ _ _) c1 c2]
      have hcs : s'.countAt q j = (s3.setCount q0 e.object.slot.toNat
          (s3.countAt q0 e.object.slot.toNat - 1)).countAt q j := by
        simp only [State.countAt, r2]
      rw [hcs, countAt_setCount, ite_eq_right fun hc' => hqj ⟨hc'.1, hc'.2.1⟩, hca, h']
  -- usage
  · exact hU' fun _ => rfl
  · exact hU' fun _ => rfl
  · obtain ⟨-, -, r3⟩ := release_ok hq0 hit hrel
    exact hU' r3.use

/-- The deletion keeps every functional invariant. -/
theorem remove_holds {s s' : State} {p i : Nat} (hw : s.WellFormed) (hh : s.Holds)
    (h : s.remove p i = .ok s') : s'.Holds :=
  remove_holds_of hw ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1, hh.2.2.2.2.1, hh.2.2.2.2.2.1,
    hh.2.2.2.2.2.2.1, hh.2.2.2.2.2.2.2.1, hh.2.2.2.2.2.2.2.2.1, hh.2.2.2.2.2.2.2.2.2.1⟩
    (movesBut_of hh.2.2.2.2.2.2.2.2.2.2 p i) h

/-- The deletion removes one filled entry from table `p` when slot `i` holds
one, and none otherwise. -/
theorem remove_filledIn {s s' : State} {p i : Nat} (hw : s.WellFormed)
    (h : s.remove p i = .ok s') (q : Nat) :
    s'.filledIn q + (if q = p ∧ (s.entry? p i).any Entry.filled = true then 1 else 0) =
      s.filledIn q := by
  rcases remove_cases h with ⟨rfl, hn⟩ | ⟨e, he, hf, s3, h3, hd⟩
  · rw [hn]; simp
  · obtain ⟨t1, -, -⟩ := remove_tables hf h3 hd
    rw [filledIn_of_tables t1, ← (At.mk hw he hf).filledIn_del q, he]
    simp [hf]

theorem remove_filledCount {s s' : State} {p i : Nat} (hw : s.WellFormed)
    (h : s.remove p i = .ok s') :
    s'.filledCount + (if (s.entry? p i).any Entry.filled = true then 1 else 0) = s.filledCount := by
  rcases remove_cases h with ⟨rfl, hn⟩ | ⟨e, he, hf, s3, h3, hd⟩
  · rw [hn]; simp
  · obtain ⟨t1, -, -⟩ := remove_tables hf h3 hd
    rw [filledCount_of_tables t1, ← (At.mk hw he hf).filledCount_del, he]
    simp [hf]

/-- The deletion marks no entry. -/
theorem remove_markedCount {s s' : State} {p i : Nat} (hw : s.WellFormed)
    (h : s.remove p i = .ok s') : s'.markedCount ≤ s.markedCount := by
  rcases remove_cases h with ⟨rfl, -⟩ | ⟨e, he, hf, s3, h3, hd⟩
  · exact Nat.le_refl _
  · obtain ⟨t1, -, -⟩ := remove_tables hf h3 hd
    have := (At.mk hw he hf).sum_del (Q := (·.revocation == .removing)) fun x y k => by
      rw [k.revocation]
    rw [markedCount_eq, markedCount_eq, t1]
    rw [deleted_revocation, show (RevocationMark.clear == RevocationMark.removing) = false from rfl]
      at this
    simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at this
    omega

/-- The deletion changes the object table by the credit of one capability slot,
then the count of the object of the entry (`dropCount`). -/
theorem remove_objects {s s' : State} {p i : Nat} (h : s.remove p i = .ok s') :
    (s' = s ∧ (s.entry? p i).any Entry.filled = false) ∨
      ∃ e, s.entry? p i = some e ∧ e.filled = true ∧ ∃ sl r',
      s.objects.slot? .process p = some sl ∧
      sl.record.credit .capabilitySlots 1 .ordinary = .ok r' ∧ ∃ t : State,
        t.objects = s.objects.setSlot .process p { sl with record := r' } ∧ t.counts = s.counts ∧
        t.dropCount e = .ok s' := by
  rcases remove_cases h with h0 | ⟨e, he, hf, s3, h3, hd⟩
  · exact Or.inl h0
  · obtain ⟨sl, r', hsl, hr, rfl⟩ := credit_ok h3
    have hk := kept_rmState s p i e
    have hTo : (delState s p i e).objects = s.objects := hk.objects
    refine Or.inr ⟨e, he, hf, sl, r', ?_, hr, _, ?_, ?_, hd⟩
    · rw [← hTo]; exact hsl
    · show (delState s p i e).objects.setSlot _ _ _ = _; rw [hTo]
    · exact hk.counts

end Krepi.Proofs.Capabilities.RemoveHoldsLemmas
