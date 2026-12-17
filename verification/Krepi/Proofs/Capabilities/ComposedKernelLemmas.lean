module

public import Krepi.SpecProperties.Capabilities.Invariants
public import Krepi.SpecProperties.Objects.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Objects.TableLemmas
import Krepi.Proofs.Objects.QuotaLemmas
import Krepi.Proofs.Objects.WriteSetLemmas
import Krepi.Proofs.Objects.HoldsLemmas
import Krepi.Proofs.Objects.CountLemmas
import Krepi.Proofs.Objects.InitLemmas
import Krepi.Proofs.Objects.ReachableLemmas
import Krepi.Proofs.Objects.PropertiesLemmas
import Krepi.Proofs.Capabilities.CapTableLemmas
public import Krepi.Proofs.Capabilities.CapFrameLemmas
import Krepi.Proofs.Capabilities.CapInitLemmas

/-!
# Capabilities: the steps of the objects layer in the composed layer

A step of the composed layer of the objects component that the composed layer
admits keeps every slot of the object table up to a record with no less
ordinary usage of capability slots, occupies a free slot at its generation
or above, or releases an allocated slot to a later generation or retires it,
a process slot only without that usage (`SlotRel`, `KStep`; `kernel_kstep`).
It keeps the capacities, the pool numbers and the length of the abstract
counts, and lowers no abstract count of capability slots. Such a step keeps
the composed state well-formed and its invariants (`kstep_keeps`), and so
does each of the six steps (`composedBootRoot_keeps` ...), as the initial
state holds them (`composedInit_wellFormed`, `composedInit_holds`). The
facts of the objects layer on the kernel state are those of its own proofs
(`kernel_objects`, `composedInit_objects`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Capabilities.ComposedKernelLemmas

open Krepi.Spec.Capabilities
open Krepi.Spec.Objects (Kind ObjectRef ObjectTable Pool Slot QuotaRecord ObjectError Kernel
  WriteSet Copy Item AllocClass Held PerPool)
open Krepi.Proofs.Objects (except_bind_ok except_pure_ok stageAll_empty item_slot_iff
  find?_isSome_iff wellFormed_update find?_update_self find?_update_ne ws_record?_eq_some
  ws_slot?_eq_some ws_counts?_eq_some setRecord_kernel setRecord_process withRecords_ok
  occupy_ok occupyCopy_ok release_ok releaseCopy_ok choose_ok commitWith_ok item_result
  item_result_of_not_mem fits_of_find? heldAt_changeHeld slot?_setSlot owner?_none_of_isFree
  liveAt_iff resolve_ok)
open Krepi.Proofs.Capabilities.CapTableLemmas

/-! ## Slots before and after a step -/

/-- The ordinary usage of capability slots of a quota record. -/
def capUse (r : QuotaRecord) : Nat := (r.get .capabilitySlots).ordinary.toNat

/-- The slot `y` of pool `p` after a step from the slot `x`: kept but for a record with no
less ordinary usage of capability slots; occupied from free; or released, without that
usage for a process slot. -/
def SlotRel (p : Pool) (x y : Slot) : Prop :=
  (y.state = x.state ∧ y.generation = x.generation ∧ capUse x.record ≤ capUse y.record) ∨
    (x.isFree = true ∧ x.generation.toNat ≤ y.generation.toNat) ∨
    (x.owner?.isSome = true ∧ (p = .process → capUse x.record = 0) ∧ y.owner? = none ∧
      (x.generation.toNat < y.generation.toNat ∨ (y.generation = x.generation ∧ y.isFree = false)))

/-- Two object tables with the same capacities and pool numbers whose slots are related by
`SlotRel`. -/
def KRel (t t' : ObjectTable) : Prop :=
  t'.caps = t.caps ∧ t'.first = t.first ∧
    ∀ p i, (t.slot? p i = none ∧ t'.slot? p i = none) ∨
      ∃ x y, t.slot? p i = some x ∧ t'.slot? p i = some y ∧ SlotRel p x y

/-- A step of the objects layer as the composed layer reads it: the tables related by
`KRel`, and the abstract counts of the same length, none of capability slots lower. -/
def KStep (k k' : Kernel) : Prop :=
  KRel k.table k'.table ∧ k'.held.length = k.held.length ∧
    ∀ p, (k.heldAt p).capabilitySlots ≤ (k'.heldAt p).capabilitySlots

theorem slotRel_refl (p : Pool) (x : Slot) : SlotRel p x x := Or.inl ⟨rfl, rfl, Nat.le_refl _⟩

theorem slotRel_record {p : Pool} {x y : Slot} (h : SlotRel p x y) {r : QuotaRecord}
    (hr : capUse y.record ≤ capUse r) : SlotRel p x { y with record := r } := by
  rcases h with ⟨hs, hg, hc⟩ | h | ⟨ho, hc, hy, hg⟩
  · exact Or.inl ⟨hs, hg, Nat.le_trans hc hr⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨ho, hc, hy, hg⟩)

theorem slotRel_gen_of_free {p : Pool} {x y : Slot} (h : SlotRel p x y) (hx : x.isFree = true) :
    x.generation.toNat ≤ y.generation.toNat := by
  rcases h with ⟨-, hg, -⟩ | ⟨-, hg⟩ | ⟨ho, -⟩
  · exact Nat.le_of_eq (congrArg UInt64.toNat hg.symm)
  · exact hg
  · rw [owner?_none_of_isFree hx] at ho; cases ho

theorem owner_congr {x y : Slot} (hs : y.state = x.state) : y.owner? = x.owner? := by
  simp [Slot.owner?, hs]

theorem slotRel_release {p : Pool} {x y y' : Slot} (h : SlotRel p x y)
    (hl : y.owner?.isSome = true) (hc : p = .process → capUse y.record = 0)
    (ho : y'.owner? = none) (hg : y.generation.toNat < y'.generation.toNat ∨
      (y'.generation = y.generation ∧ y'.isFree = false)) : SlotRel p x y' := by
  rcases h with ⟨hs, hgen, hcap⟩ | ⟨hf, hle⟩ | ⟨-, -, hy, -⟩
  · rw [hgen] at hg
    exact Or.inr (Or.inr ⟨owner_congr hs ▸ hl, fun hp => Nat.le_zero.1 (hc hp ▸ hcap), ho, hg⟩)
  · refine Or.inr (Or.inl ⟨hf, ?_⟩)
    rcases hg with hg | ⟨hg, -⟩
    · omega
    · rw [hg]; exact hle
  · rw [hy] at hl; cases hl

/-- A generation below that of a slot, or equal to it when the slot is not free, stays so
after the step. -/
theorem slotRel_fresh {p : Pool} {x y : Slot} (h : SlotRel p x y) {g : UInt64}
    (hg : g.toNat < x.generation.toNat ∨ (g = x.generation ∧ x.isFree = false)) :
    g.toNat < y.generation.toNat ∨ (g = y.generation ∧ y.isFree = false) := by
  rcases h with ⟨hs, hgen, -⟩ | ⟨hf, hle⟩ | ⟨-, -, -, hgy⟩
  · rw [hgen, CapFrameLemmas.slot_isFree_congr hs]; exact hg
  · rcases hg with hg | ⟨-, hf'⟩
    · exact Or.inl (by omega)
    · rw [hf] at hf'; cases hf'
  · rcases hgy with hgy | ⟨hgy, hfy⟩
    · rcases hg with hg | ⟨rfl, -⟩ <;> exact Or.inl (by omega)
    · rw [hgy]
      rcases hg with hg | ⟨hg, -⟩
      · exact Or.inl hg
      · exact Or.inr ⟨hg, hfy⟩

theorem fresh_iff (g : UInt64) (x : Slot) :
    (decide (g.toNat < x.generation.toNat) || (g == x.generation && !x.isFree)) = true ↔
      g.toNat < x.generation.toNat ∨ (g = x.generation ∧ x.isFree = false) := by
  simp

/-! ## Quota entries and the usage of capability slots -/

theorem capUse_charge {r r' : QuotaRecord} {i : Item} {n : UInt64} {c : AllocClass}
    (h : r.charge i n c = .ok r') : capUse r ≤ capUse r' := by
  have := (Krepi.Proofs.Objects.charge_get h .capabilitySlots).2.2
  unfold capUse; omega

theorem capUse_credit {r r' : QuotaRecord} {i : Item} {n : UInt64} {c : AllocClass}
    (hi : i ≠ .capabilitySlots) (h : r.credit i n c = .ok r') : capUse r ≤ capUse r' := by
  have e : r'.get .capabilitySlots = r.get .capabilitySlots := by
    cases c
    · obtain ⟨-, rfl⟩ := Krepi.Proofs.Objects.credit_ordinary_ok.1 h
      exact Krepi.Proofs.Objects.quota_get_set_ne _ _ (Ne.symm hi)
    · obtain ⟨-, rfl⟩ := Krepi.Proofs.Objects.credit_control_ok.1 h
      exact Krepi.Proofs.Objects.quota_get_set_ne _ _ (Ne.symm hi)
  simp [capUse, e]

theorem capUse_onlyTables {r : QuotaRecord} (h : r.onlyTables = true) : capUse r = 0 := by
  simp only [QuotaRecord.onlyTables, List.all_eq_true] at h
  have := h .capabilitySlots (Krepi.Proofs.Objects.mem_item_all _)
  simp [Krepi.Spec.Objects.ItemQuota.used] at this
  unfold capUse; omega

/-! ## Buffers -/

/-- A buffer over `t` whose copies of slots are related to the slots of `t` by `SlotRel`. -/
def WsRel (t : ObjectTable) (ws : WriteSet) : Prop :=
  ws.WellFormed t ∧ ∀ p i y, ws.find? (.slot p i) = some (.slot y) →
    ∃ x, t.slot? p i = some x ∧ SlotRel p x y

theorem wsRel_stageAll {t : ObjectTable} {ks : List Krepi.Spec.Objects.Key} {ws : WriteSet}
    (h : WriteSet.empty.stageAll t ks = .ok ws) : WsRel t ws := by
  obtain ⟨hw, -, hk, hf⟩ := stageAll_empty h
  refine ⟨hw, fun p i y hy => ⟨y, ?_, slotRel_refl p y⟩⟩
  rw [hf _ ((hk _).1 (find?_isSome_iff.1 (by simp [hy])))] at hy
  exact item_slot_iff.1 (Option.some.inj hy)

theorem wsRel_update {t : ObjectTable} {ws : WriteSet} (h : WsRel t ws)
    {k : Krepi.Spec.Objects.Key} {c : Copy} (hm : k ∈ ws.keys) (hc : Copy.fits t k c = true)
    (hr : ∀ p i y, k = .slot p i → c = .slot y → ∃ x, t.slot? p i = some x ∧ SlotRel p x y) :
    WsRel t (ws.update k c) := by
  refine ⟨wellFormed_update h.1 hc, fun p i y hy => ?_⟩
  by_cases hk : Krepi.Spec.Objects.Key.slot p i = k
  · subst hk
    rw [find?_update_self _ hm, Option.some.injEq] at hy
    exact hr p i y rfl hy
  · rw [find?_update_ne _ hk] at hy
    exact h.2 p i y hy

theorem wsRel_setRecord {t : ObjectTable} {ws : WriteSet} (h : WsRel t ws)
    {k : Krepi.Spec.Objects.Key} {r r' : QuotaRecord} (hk : ws.record? k = some r)
    (hr : capUse r ≤ capUse r') : WsRel t (ws.setRecord k r') := by
  rw [ws_record?_eq_some] at hk
  rcases hk with ⟨rfl, hf⟩ | ⟨i, s, rfl, hf, rfl⟩
  · rw [setRecord_kernel hf]
    exact wsRel_update h (find?_isSome_iff.1 (by simp [hf])) rfl (fun _ _ _ hk => by cases hk)
  · rw [setRecord_process hf]
    obtain ⟨x, hx, hrel⟩ := h.2 _ _ _ hf
    exact wsRel_update h (find?_isSome_iff.1 (by simp [hf])) (by simp [Copy.fits, hx])
      (fun _ _ _ hk hc => by cases hk; cases hc; exact ⟨x, hx, slotRel_record hrel hr⟩)

theorem wsRel_withRecord {t : ObjectTable} {ws ws' : WriteSet} (h : WsRel t ws)
    {k : Krepi.Spec.Objects.Key} {f : QuotaRecord → Except ObjectError QuotaRecord}
    (hf : ∀ r r', f r = .ok r' → capUse r ≤ capUse r') (hw : ws.withRecord k f = .ok ws') :
    WsRel t ws' := by
  obtain ⟨r, r', hr, hfr, rfl⟩ := Krepi.Proofs.Objects.withRecord_ok hw
  exact wsRel_setRecord h hr (hf _ _ hfr)

theorem record?_setRecord_ne {ws : WriteSet} {k k' : Krepi.Spec.Objects.Key} (r : QuotaRecord)
    (h : k' ≠ k) : (ws.setRecord k r).record? k' = ws.record? k' := by
  have e : (ws.setRecord k r).find? k' = ws.find? k' := by
    unfold WriteSet.setRecord
    split <;> first | rfl | exact find?_update_ne _ h
  unfold WriteSet.record?; rw [e]

theorem wsRel_withRecords {t : ObjectTable} {ws ws' : WriteSet} (h : WsRel t ws)
    {k₁ k₂ : Krepi.Spec.Objects.Key}
    {f : QuotaRecord → QuotaRecord → Except ObjectError (QuotaRecord × QuotaRecord)}
    (hf : ∀ r₁ r₂ r₁' r₂', f r₁ r₂ = .ok (r₁', r₂') →
      capUse r₁ ≤ capUse r₁' ∧ capUse r₂ ≤ capUse r₂')
    (hw : ws.withRecords k₁ k₂ f = .ok ws') : WsRel t ws' := by
  obtain ⟨r₁, r₂, r₁', r₂', h₁, h₂, hne, hfr, rfl⟩ := withRecords_ok hw
  have hc := hf _ _ _ _ hfr
  exact wsRel_setRecord (wsRel_setRecord h h₁ hc.1)
    ((record?_setRecord_ne _ (Ne.symm hne)).trans h₂) hc.2

theorem wsRel_foldlM {t : ObjectTable} {α : Type} {g : WriteSet → α → Except ObjectError WriteSet}
    (hg : ∀ ws a ws', WsRel t ws → g ws a = .ok ws' → WsRel t ws') :
    ∀ (l : List α) {ws ws' : WriteSet}, WsRel t ws → l.foldlM g ws = .ok ws' → WsRel t ws'
  | [], _, _, h, hf => by
    simp only [List.foldlM, pure, Except.pure, Except.ok.injEq] at hf; exact hf ▸ h
  | a :: l, _, _, h, hf => by
    rw [List.foldlM_cons, except_bind_ok] at hf
    obtain ⟨ws₁, h₁, hf⟩ := hf
    exact wsRel_foldlM hg l (hg _ _ _ h h₁) hf

theorem wsRel_counts {t : ObjectTable} {ws : WriteSet} (h : WsRel t ws) {p : Pool}
    {c c' : Krepi.Spec.Objects.Counts} (hc : ws.counts? p = some c) :
    WsRel t (ws.update (.counts p) (.counts c')) :=
  wsRel_update h (find?_isSome_iff.1 (by simp [ws_counts?_eq_some.1 hc])) rfl
    (fun _ _ _ hk => by cases hk)

theorem counts?_update_slot (ws : WriteSet) (q : Pool) (j : Nat) (c : Copy) (p : Pool) :
    (ws.update (.slot q j) c).counts? p = ws.counts? p := by
  unfold WriteSet.counts?; rw [find?_update_ne _ (by simp)]

/-- `occupy` of the slot that `choose` gives. -/
theorem wsRel_occupy {t : ObjectTable} {ws ws' : WriteSet} (h : WsRel t ws) {n : UInt64}
    {cls : AllocClass} {i : UInt32} {o : Krepi.Spec.Objects.Owner} {r : ObjectRef}
    (hc : t.choose n cls = .ok i) (ho : t.occupy ws n i o = .ok (ws', r)) : WsRel t ws' := by
  obtain ⟨P, j, x, hP, hx, hfree, -, -, hij⟩ := choose_ok hc
  obtain ⟨p, s, c, s', c', hp, hs, hcn, hcopy, rfl⟩ := occupy_ok ho
  rw [hP, Option.some.injEq] at hp
  subst hp hij
  obtain ⟨-, -, rfl, -⟩ := occupyCopy_ok hcopy
  have hs' := ws_slot?_eq_some.1 hs
  obtain ⟨x', hx', hrel⟩ := h.2 _ _ _ hs'
  rw [hx, Option.some.injEq] at hx'
  subst hx'
  refine wsRel_counts (wsRel_update h (find?_isSome_iff.1 (by simp [hs']))
    (by simp [Copy.fits, hx]) (fun _ _ _ hk hc' => ?_)) ((counts?_update_slot _ _ _ _ _).trans hcn)
  cases hk; cases hc'
  have hg := slotRel_gen_of_free hrel hfree
  exact ⟨x, hx, Or.inr (Or.inl ⟨hfree, hg⟩)⟩

theorem wsRel_release {t : ObjectTable} {ws ws' : WriteSet} (h : WsRel t ws) {r : ObjectRef}
    {k : Kind} (hr : t.release ws r k = .ok ws') : WsRel t ws' := by
  obtain ⟨p, s, c, s', c', -, -, -, hs, hcn, hrc, rfl⟩ := release_ok hr
  obtain ⟨hl, -, hpr, hcase⟩ := releaseCopy_ok hrc
  have hs' := ws_slot?_eq_some.1 hs
  obtain ⟨x, hx, hrel⟩ := h.2 _ _ _ hs'
  have hrel' : SlotRel p x s' := by
    refine slotRel_release hrel ((liveAt_iff _ _).1 hl).1 (fun hp => capUse_onlyTables (hpr hp))
      ?_ ?_
    · rcases hcase with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> rfl
    · rcases hcase with ⟨hg, rfl, -⟩ | ⟨-, rfl, -⟩
      · left
        show s.generation.toNat < (s.generation + 1).toNat
        rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by
          simp only [Krepi.Spec.Objects.GENERATION_MAX] at hg; omega)]
        omega
      · exact Or.inr ⟨rfl, rfl⟩
  refine wsRel_counts (wsRel_update h (find?_isSome_iff.1 (by simp [hs']))
    (by simp [Copy.fits, hx]) (fun _ _ _ hk hc' => ?_)) ((counts?_update_slot _ _ _ _ _).trans hcn)
  cases hk; cases hc'
  exact ⟨x, hx, hrel'⟩

theorem item_none_iff {t : ObjectTable} {p : Pool} {i : Nat} :
    t.item (.slot p i) = .none ↔ t.slot? p i = none := by
  simp only [ObjectTable.item]
  split <;> simp_all

/-- The table that the commit of a buffer writes. -/
theorem krel_result {t : ObjectTable} {ws : WriteSet} (h : WsRel t ws) : KRel t (ws.result t) := by
  obtain ⟨hc, hf⟩ := Krepi.Proofs.Objects.props_result_caps ws t
  refine ⟨hc, hf, fun p i => ?_⟩
  by_cases hm : Krepi.Spec.Objects.Key.slot p i ∈ ws.keys
  · obtain ⟨c, hcp⟩ := Option.isSome_iff_exists.1 (find?_isSome_iff.2 hm)
    have hr := item_result h.1 hcp
    have hfit := fits_of_find? h.1 hcp
    cases c with
    | slot y =>
      obtain ⟨x, hx, hrel⟩ := h.2 _ _ _ hcp
      exact Or.inr ⟨x, y, hx, item_slot_iff.1 hr, hrel⟩
    | none =>
      simp only [Copy.fits, Option.isNone_iff_eq_none] at hfit
      exact Or.inl ⟨hfit, item_none_iff.1 hr⟩
    | counts _ => simp [Copy.fits] at hfit
    | record _ => simp [Copy.fits] at hfit
  · have hr := item_result_of_not_mem (t := t) hm
    cases hx : t.slot? p i with
    | none => exact Or.inl ⟨rfl, item_none_iff.1 (hr.trans (item_none_iff.2 hx))⟩
    | some x => exact Or.inr ⟨x, x, rfl, item_slot_iff.1 (hr.trans (item_slot_iff.2 hx)),
        slotRel_refl p x⟩

theorem krel_setSlot {t : ObjectTable} {p : Pool} {i : Nat} {x y : Slot}
    (hx : t.slot? p i = some x) (hr : SlotRel p x y) : KRel t (t.setSlot p i y) := by
  refine ⟨by simp [ObjectTable.setSlot]; split <;> rfl,
    by simp [ObjectTable.setSlot]; split <;> rfl,
    fun q j => ?_⟩
  rw [slot?_setSlot]
  by_cases hq : q = p ∧ j = i
  · obtain ⟨rfl, rfl⟩ := hq
    exact Or.inr ⟨x, y, hx, by simp [hx], hr⟩
  · rw [ite_eq_right_iff.2 (fun h' => absurd ⟨h'.1, h'.2.1⟩ hq)]
    cases hy : t.slot? q j with
    | none => exact Or.inl ⟨rfl, rfl⟩
    | some z => exact Or.inr ⟨z, z, rfl, rfl, slotRel_refl q z⟩


theorem capUse_startRoot {r r' : QuotaRecord} {l : Krepi.Spec.Objects.Limits}
    (h : r.startRoot l = .ok r') : capUse r ≤ capUse r' := by
  unfold capUse; rw [(Krepi.Proofs.Objects.startRoot_ok h).2.2.1]; exact Nat.le_refl _

theorem capUse_split {p c p' c' : QuotaRecord} {i : Krepi.Spec.Objects.SplitItem} {n : UInt64}
    (h : p.split c i n = .ok (p', c')) : capUse p ≤ capUse p' ∧ capUse c ≤ capUse c' := by
  have := Krepi.Proofs.Objects.split_get h .capabilitySlots
  simp [capUse, this.2.2.2.2.1, this.2.2.2.2.2.1]

theorem capUse_merge {p c p' c' : QuotaRecord} (h : p.merge c = .ok (p', c')) :
    capUse p ≤ capUse p' ∧ capUse c ≤ capUse c' := by
  obtain ⟨-, -, -, -, h1, -, h2, -⟩ := Krepi.Proofs.Objects.merge_ok h
  simp [capUse, h1, h2]

/-! ## The six steps -/

theorem kstep_commit {k k₁ : Kernel} {ws : WriteSet} {armed : Bool} (hw : WsRel k.table ws)
    (hc : k.commitWith ws armed = .ok k₁) : KStep k k₁ := by
  obtain ⟨-, rfl⟩ := commitWith_ok hc
  exact ⟨krel_result hw, rfl, fun _ => Nat.le_refl _⟩

theorem kstep_changeHeld {k k' : Kernel} (h : KStep k k') (i : Nat) (f : Held → Held)
    (hf : ∀ x, x.capabilitySlots ≤ (f x).capabilitySlots) : KStep k (k'.changeHeld i f) := by
  refine ⟨h.1, by simp [h.2.1], fun p => ?_⟩
  rw [heldAt_changeHeld]
  split
  · rename_i hp; obtain ⟨rfl, -⟩ := hp; exact Nat.le_trans (h.2.2 _) (hf _)
  · exact h.2.2 p

theorem kstep_booted {k k' : Kernel} (h : KStep k k') (b : Bool) (l : Krepi.Spec.Objects.Limits) :
    KStep k { k' with booted := b, rootStart := l } := h

theorem bootRoot_kstep {k k' : Kernel} {c l p n : UInt64} {a : Bool}
    (h : k.bootRoot c l p n a = .ok k') : KStep k k' := by
  simp only [Kernel.bootRoot] at h
  rw [except_bind_ok] at h; obtain ⟨pi, hpi, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨ti, hti, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨ws₀, h₀, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨⟨ws₁, _⟩, h₁, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨⟨ws₂, _⟩, h₂, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨ws₃, h₃, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨ws₄, h₄, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨ws₅, h₅, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨ws₆, h₆, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨k₁, hk₁, h⟩ := h
  rw [except_pure_ok] at h; subst h
  have hw := wsRel_occupy (wsRel_occupy (wsRel_stageAll h₀) hpi h₁) hti h₂
  have hw := wsRel_withRecord (wsRel_withRecord hw (fun _ _ => capUse_charge) h₃)
    (fun _ _ => capUse_startRoot) h₄
  have hw := wsRel_withRecord (wsRel_withRecord hw (fun _ _ => capUse_charge) h₅)
    (fun _ _ => capUse_charge) h₆
  exact kstep_changeHeld (kstep_changeHeld (kstep_booted (kstep_commit hw hk₁) _ _) _ _
    (fun _ => by simp [Held.add])) _ _ (fun _ => by simp [Held.add])

theorem create_kstep {k k' : Kernel} {caller : ObjectRef} {sk : Krepi.Spec.Objects.SimpleKind}
    {cls : AllocClass} {a : Bool} (h : k.create caller sk cls a = .ok k') : KStep k k' := by
  simp only [Kernel.create] at h
  rw [except_bind_ok] at h; obtain ⟨cs, -, h⟩ := h
  split at h
  case' isTrue => rw [except_bind_ok] at h; obtain ⟨_, -, h⟩ := h
  all_goals
    rw [except_bind_ok] at h; obtain ⟨_, -, h⟩ := h
    rw [except_bind_ok] at h; obtain ⟨i, hi, h⟩ := h
    rw [except_bind_ok] at h; obtain ⟨ws₀, h₀, h⟩ := h
    rw [except_bind_ok] at h; obtain ⟨⟨ws₁, _⟩, h₁, h⟩ := h
    rw [except_bind_ok] at h; obtain ⟨ws₂, h₂, h⟩ := h
    rw [except_bind_ok] at h; obtain ⟨ws₃, h₃, h⟩ := h
    rw [except_bind_ok] at h; obtain ⟨k₁, hk₁, h⟩ := h
    rw [except_pure_ok] at h; subst h
    exact kstep_changeHeld (kstep_commit (wsRel_withRecord (wsRel_withRecord
      (wsRel_occupy (wsRel_stageAll h₀) hi h₁) (fun _ _ => capUse_charge) h₂)
      (fun _ _ => capUse_charge) h₃) hk₁) _ _ (fun _ => by simp [Held.add])

theorem spawn_kstep {k k' : Kernel} {creator : ObjectRef} {shares : Krepi.Spec.Objects.Limits}
    {pages caps : UInt64} {a : Bool} (h : k.spawn creator shares pages caps a = .ok k') :
    KStep k k' := by
  simp only [Kernel.spawn] at h
  rw [except_bind_ok] at h; obtain ⟨cs, -, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨_, -, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨_, -, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨pi, hpi, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨ti, hti, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨ws₀, h₀, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨⟨ws₁, _⟩, h₁, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨⟨ws₂, _⟩, h₂, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨ws₃, h₃, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨ws₄, h₄, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨ws₅, h₅, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨ws₆, h₆, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨ws₇, h₇, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨k₁, hk₁, h⟩ := h
  rw [except_pure_ok] at h; subst h
  have hw := wsRel_occupy (wsRel_occupy (wsRel_stageAll h₀) hpi h₁) hti h₂
  have hw := wsRel_withRecord (wsRel_withRecord hw (fun _ _ => capUse_charge) h₃)
    (fun _ _ => capUse_charge) h₄
  have hw := wsRel_foldlM (fun _ _ _ hw hs => wsRel_withRecords hw
    (fun _ _ _ _ => capUse_split) hs) _ hw h₅
  have hw := wsRel_withRecord (wsRel_withRecord hw (fun _ _ => capUse_charge) h₆)
    (fun _ _ => capUse_charge) h₇
  exact kstep_changeHeld (kstep_changeHeld (kstep_changeHeld (kstep_commit hw hk₁) _ _
    (fun _ => by simp [Held.add])) _ _ (fun _ => by simp [Held.add])) _ _
    (fun _ => by simp [Held.add])

theorem throw_bind_ne {α β : Type} {e : ObjectError} {f : α → Except ObjectError β} {b : β} :
    (throw e >>= f) ≠ .ok b := by
  simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

theorem releaseObject_kstep {k k' : Kernel} {r : ObjectRef} {sk : Krepi.Spec.Objects.SimpleKind}
    {cls : AllocClass} {a : Bool} (h : k.releaseObject r sk cls none a = .ok k') : KStep k k' := by
  simp only [Kernel.releaseObject] at h
  rw [except_bind_ok] at h; obtain ⟨x, -, h⟩ := h
  split at h
  case h_2 => exact absurd h throw_bind_ne
  rw [except_bind_ok] at h; obtain ⟨o', -, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨ok, -, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨hk, hhk, h⟩ := h
  rw [except_pure_ok] at hhk; subst hhk
  rw [except_bind_ok] at h; obtain ⟨ws₀, h₀, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨ws₁, h₁, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨ws₂, h₂, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨ws₃, hws₃, h⟩ := h
  rw [except_pure_ok] at hws₃; subst hws₃
  rw [except_bind_ok] at h; obtain ⟨k₁, hk₁, h⟩ := h
  rw [except_pure_ok] at h; subst h
  exact kstep_commit (wsRel_withRecord (wsRel_release (wsRel_stageAll h₀) h₁)
    (fun _ _ => capUse_credit (by cases sk <;> decide)) h₂) hk₁

theorem reap_kstep {k k' : Kernel} {target thread : ObjectRef} {cls : AllocClass} {a : Bool}
    (h : k.reap target thread cls a = .ok k') : KStep k k' := by
  simp only [Kernel.reap] at h
  rw [except_bind_ok] at h; obtain ⟨ps, -, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨ts, -, h⟩ := h
  split at h
  case h_2 => exact absurd h throw_bind_ne
  rw [except_bind_ok] at h; obtain ⟨o', -, h⟩ := h
  split at h
  · exact absurd h throw_bind_ne
  rw [except_bind_ok] at h; obtain ⟨ok, -, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨ws₀, h₀, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨ws₁, h₁, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨ws₂, h₂, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨ws₃, h₃, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨ws₄, h₄, h⟩ := h
  exact kstep_commit (wsRel_withRecord (wsRel_release (wsRel_release (wsRel_withRecords
    (wsRel_stageAll h₀) (fun _ _ _ _ => capUse_merge) h₁) h₂) h₃)
    (fun _ _ => capUse_credit (by decide)) h₄) h

theorem count_kstep {k k' : Kernel} {d : ObjectRef} {i : Krepi.Spec.Objects.CountedItem}
    {n : UInt64} {dir : Krepi.Spec.Objects.Direction} {a : Bool} (hi : i ≠ .capabilitySlots)
    (h : k.count d i n dir a = .ok k') : KStep k k' := by
  obtain ⟨x, r', a', hx, -, -, hr, rfl⟩ := Krepi.Proofs.Objects.count_ok h
  have hc : capUse x.record ≤ capUse r' := by
    cases dir
    · exact capUse_charge hr
    · exact capUse_credit (by cases i <;> simp_all [Krepi.Spec.Objects.CountedItem.item]) hr
  have hT := krel_setSlot hx (slotRel_record (slotRel_refl _ _) hc)
  cases dir
  · refine kstep_changeHeld ?_ _ _ (fun _ => by cases i <;> simp [Held.add])
    exact ⟨hT, rfl, fun _ => Nat.le_refl _⟩
  · refine kstep_changeHeld ?_ _ _ (fun _ => by cases i <;> simp_all [Held.sub])
    exact ⟨hT, rfl, fun _ => Nat.le_refl _⟩

/-- A step of the objects layer that the composed layer admits is a `KStep`. -/
theorem kernel_kstep {c : Composed} {a : Krepi.Spec.Objects.Action} {k' : Kernel}
    (ha : c.admits a = true) (h : c.kernel.apply a = some (.ok k')) : KStep c.kernel k' := by
  cases a with
  | bootRoot => exact bootRoot_kstep (Krepi.Proofs.Objects.apply_bootRoot_ok.1 h).2
  | create => exact create_kstep (Krepi.Proofs.Objects.apply_create_ok.1 h).2
  | spawn => exact spawn_kstep (Krepi.Proofs.Objects.apply_spawn_ok.1 h).2
  | releaseObject r sk cls holder armed =>
    cases holder with
    | none => exact releaseObject_kstep (Krepi.Proofs.Objects.apply_releaseObject_ok.1 h).2
    | some _ => cases ha
  | reap => exact reap_kstep (Krepi.Proofs.Objects.apply_reap_ok.1 h).2
  | count d i n dir armed =>
    exact count_kstep (by rintro rfl; cases ha) (Krepi.Proofs.Objects.apply_count_ok.1 h).2

/-! ## The invariants after a step -/

theorem filledIn_pos {s : State} {cl : Cell} (hc : cl ∈ s.cells) (hf : cl.entry.filled = true) :
    0 < s.filledIn cl.process := by
  have he := mem_cells.1 hc
  rw [entry?_eq] at he
  rw [filledIn_eq]
  exact List.countP_pos_iff.2 ⟨_, List.mem_of_getElem? he, hf⟩

theorem filledIn_zero {s : State} {p : Nat}
    (h : ∀ cl ∈ s.cells, cl.process = p → cl.entry.filled = false) : s.filledIn p = 0 := by
  rw [filledIn_eq, List.countP_eq_zero]
  intro e he
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 he
  rw [h ⟨p, i, e⟩ (mk_mem_cells.2 (by rw [entry?_eq]; exact hi)) rfl]
  decide

theorem epochOk_iff {s : State} {cl : Cell} :
    s.epochOk cl = true ↔ ∃ x, s.objects.slot? .process cl.process = some x ∧
      (cl.entry.epoch.toNat < x.generation.toNat ∨
        (cl.entry.epoch = x.generation ∧ x.isFree = false)) ∧
      (cl.entry.filled = true → x.liveAt cl.entry.epoch = true) := by
  unfold State.epochOk
  cases hx : s.objects.slot? .process cl.process with
  | none => simp
  | some x => cases hf : cl.entry.filled <;> simp

theorem objectFresh_iff {s : State} {e : Entry} :
    s.objectFresh e = true ↔ ∃ q x, (objectKind e.kind).pool? = some q ∧
      s.objects.numberNat q = e.object.pool.toNat ∧ s.objects.slot? q e.object.slot.toNat = some x ∧
      (e.object.generation.toNat < x.generation.toNat ∨
        (e.object.generation = x.generation ∧ x.isFree = false)) := by
  unfold State.objectFresh
  cases hk : (objectKind e.kind).pool? with
  | none => simp
  | some q => cases hx : s.objects.slot? q e.object.slot.toNat <;> simp [hx]

theorem krel_epochsMatch {s : State} {t' : ObjectTable} (cs : PerPool (List Nat))
    (hw : s.WellFormed) (hE : s.EpochsMatch) (hU : s.UsageCovers) (hk : KRel s.objects t') :
    ({ s with objects := t', counts := cs } : State).EpochsMatch := by
  intro cl hcl
  change cl ∈ s.cells at hcl
  obtain ⟨x, hx, hg, hl⟩ := epochOk_iff.1 (hE cl hcl)
  rcases hk.2.2 .process cl.process with ⟨hn, -⟩ | ⟨x', y, hx', hy, hr⟩
  · rw [hn] at hx; cases hx
  rw [hx, Option.some.injEq] at hx'
  subst hx'
  refine epochOk_iff.2 ⟨y, hy, slotRel_fresh hr hg, fun hf => ?_⟩
  have hlx := hl hf
  rcases hr with ⟨hs, hgen, -⟩ | ⟨hfree, -⟩ | ⟨-, hc0, -⟩
  · rwa [CapFrameLemmas.slot_liveAt_congr hs hgen]
  · rw [liveAt_iff, owner?_none_of_isFree hfree] at hlx; cases hlx.1
  · have hu := hU _ (entry?_lt hw (mem_cells.1 hcl)).1
    unfold State.usageOk at hu
    rw [hx, decide_eq_true_eq] at hu
    have := filledIn_pos hcl hf
    unfold capUse at hc0
    rw [hc0 rfl] at hu; omega

theorem krel_objectsFresh {s : State} {t' : ObjectTable} (cs : PerPool (List Nat))
    (hO : s.ObjectsFresh) (hk : KRel s.objects t') :
    ({ s with objects := t', counts := cs } : State).ObjectsFresh := by
  intro cl hcl hf
  change cl ∈ s.cells at hcl
  obtain ⟨q, x, hq, hn, hx, hg⟩ := objectFresh_iff.1 (hO cl hcl hf)
  rcases hk.2.2 q cl.entry.object.slot.toNat with ⟨hn', -⟩ | ⟨x', y, hx', hy, hr⟩
  · rw [hn'] at hx; cases hx
  rw [hx, Option.some.injEq] at hx'
  subst hx'
  refine objectFresh_iff.2 ⟨q, y, hq, ?_, hy, slotRel_fresh hr hg⟩
  show t'.first.toNat + q.offset = _
  rw [hk.2.1]; exact hn

theorem krel_usageCovers {s : State} {t' : ObjectTable} (cs : PerPool (List Nat))
    (hE : s.EpochsMatch) (hU : s.UsageCovers) (hk : KRel s.objects t') :
    ({ s with objects := t', counts := cs } : State).UsageCovers := by
  intro p hp
  have hu := hU p hp
  unfold State.usageOk at hu ⊢
  dsimp only
  rcases hk.2.2 .process p with ⟨hn, hn'⟩ | ⟨x, y, hx, hy, hr⟩
  · rw [hn] at hu; rw [hn']; exact hu
  rw [hx, decide_eq_true_eq] at hu
  rw [hy, decide_eq_true_eq]
  change s.filledIn p ≤ _
  rcases hr with ⟨-, -, hc⟩ | ⟨hfree, -⟩ | ⟨-, hc0, -⟩
  · exact Nat.le_trans hu hc
  · rw [filledIn_zero (fun cl hcl hcp => ?_)]
    · exact Nat.zero_le _
    cases hf : cl.entry.filled
    · rfl
    obtain ⟨x', hx', -, hl⟩ := epochOk_iff.1 (hE cl hcl)
    rw [hcp, hx, Option.some.injEq] at hx'
    subst hx'
    have := ((liveAt_iff _ _).1 (hl hf)).1
    rw [owner?_none_of_isFree hfree] at this; cases this
  · unfold capUse at hc0; rw [hc0 rfl] at hu; omega

theorem clearReleased_get (s : State) (q : Pool) :
    (State.clearReleased s).get q = (s.counts.get q).mapIdx fun i n =>
      if ((s.objects.slot? q i).bind (·.owner?)).isSome then n else 0 := by
  cases q <;> rfl

theorem countAt_clearReleased (s : State) (t' : ObjectTable) (q : Pool) (i : Nat) :
    ({ s with objects := t', counts := State.clearReleased { s with objects := t' } } :
      State).countAt q i =
      if ((t'.slot? q i).bind (·.owner?)).isSome then s.countAt q i else 0 := by
  simp only [State.countAt, clearReleased_get, List.getD_eq_getElem?_getD, List.getElem?_mapIdx]
  cases (s.counts.get q)[i]? <;> simp

theorem holders_zero {s : State} {q : Pool} {i : Nat}
    (h : ∀ y, s.objects.slot? q i = some y → y.owner? = none) : s.holders q i = 0 := by
  unfold State.holders
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro cl _ hcf
  rw [CapFrameLemmas.countsFor_eq] at hcf
  simp only [Bool.and_eq_true, beq_iff_eq] at hcf
  obtain ⟨⟨⟨-, hq⟩, hi⟩, hres⟩ := hcf
  obtain ⟨sl, hsl⟩ := CapFrameLemmas.resolves_iff.1 hres
  obtain ⟨p, hp, -, hs, hl⟩ := resolve_ok hsl
  rw [hq, Option.some.injEq] at hp
  subst hp hi
  have := ((liveAt_iff _ _).1 hl).1
  rw [h _ hs] at this; cases this

theorem resolves_eq {o : ObjectTable} {r : ObjectRef} {k : Kind} {q : Pool} {x : Slot}
    (hk : k.pool? = some q) (hx : o.slot? q r.slot.toNat = some x) :
    CapFrameLemmas.resolves o r k =
      (decide (o.numberNat q = r.pool.toNat) && x.liveAt r.generation) := by
  unfold CapFrameLemmas.resolves ObjectTable.resolve
  rw [hk]
  by_cases hn : o.numberNat q = r.pool.toNat
  · cases hl : x.liveAt r.generation <;> simp [hn, hx, hl]
  · simp [hn]

theorem objectKind_eq {k : Kind} (h : k ≠ .reply) : objectKind k = k := by
  cases k <;> simp_all [objectKind]

theorem krel_counted {s : State} {t' : ObjectTable} (hO : s.ObjectsFresh) (hCt : s.Counted)
    (hk : KRel s.objects t') :
    ({ s with objects := t', counts := State.clearReleased { s with objects := t' } } :
      State).Counted := by
  intro q hq i hi
  have hi' : i < s.objects.capacity q := by
    simpa [ObjectTable.capacity, hk.1] using hi
  rw [countAt_clearReleased]
  rcases hk.2.2 q i with ⟨-, hn'⟩ | ⟨x, y, hx, hy, hr⟩
  · rw [hn']
    refine (holders_zero fun y hy => ?_).symm
    change t'.slot? q i = some y at hy
    rw [hn'] at hy; cases hy
  rw [hy]
  cases ho : y.owner? with
  | none =>
    simp only [Option.bind_some, ho, Option.isSome_none, Bool.false_eq_true, ite_false]
    refine (holders_zero fun y' hy' => ?_).symm
    change t'.slot? q i = some y' at hy'
    rw [hy, Option.some.injEq] at hy'
    rw [← hy']; exact ho
  | some o =>
    simp only [Option.bind_some, ho, Option.isSome_some, ite_true]
    rw [hCt q hq i hi']
    unfold State.holders
    congr 1
    apply List.filter_congr
    intro cl hcl
    change cl ∈ s.cells at hcl
    simp only [CapFrameLemmas.countsFor_eq]
    by_cases hpre : cl.entry.filled = true ∧ cl.entry.kind ≠ .reply ∧
        cl.entry.kind.pool? = some q ∧ cl.entry.object.slot.toNat = i
    · obtain ⟨hf, hrp, hpq, hsi⟩ := hpre
      have e : (cl.entry.filled && cl.entry.kind != .reply && cl.entry.kind.pool? == some q &&
          cl.entry.object.slot.toNat == i) = true := by simp [hf, hrp, hpq, hsi]
      rw [e, Bool.true_and, Bool.true_and]
      obtain ⟨q', x', hq', hn, hx', hg⟩ := objectFresh_iff.1 (hO cl hcl hf)
      rw [objectKind_eq hrp, hpq, Option.some.injEq] at hq'
      subst hq' hsi
      rw [hx, Option.some.injEq] at hx'
      subst hx'
      rw [resolves_eq hpq hy, resolves_eq hpq hx]
      have hnn : t'.numberNat q = s.objects.numberNat q := by
        simp [ObjectTable.numberNat, hk.2.1]
      rw [hnn]
      congr 1
      rcases hr with ⟨hs, hgen, -⟩ | ⟨hfree, hle⟩ | ⟨-, -, hyo, -⟩
      · exact (CapFrameLemmas.slot_liveAt_congr hs hgen _).symm
      · have hg' : cl.entry.object.generation.toNat < x.generation.toNat := by
          rcases hg with hg | ⟨-, hf'⟩
          · exact hg
          · rw [hfree] at hf'; cases hf'
        have hx0 : x.liveAt cl.entry.object.generation = false := by
          simp [Slot.liveAt, owner?_none_of_isFree hfree]
        rw [hx0]
        cases hl : y.liveAt cl.entry.object.generation
        · rfl
        · have := congrArg UInt64.toNat ((liveAt_iff _ _).1 hl).2; omega
      · rw [hyo] at ho; cases ho
    · have e : (cl.entry.filled && cl.entry.kind != .reply && cl.entry.kind.pool? == some q &&
          cl.entry.object.slot.toNat == i) = false := by
        cases h1 : cl.entry.filled <;> cases h2 : (cl.entry.kind != .reply) <;>
          cases h3 : (cl.entry.kind.pool? == some q) <;>
          cases h4 : (cl.entry.object.slot.toNat == i) <;> simp_all
      rw [e, Bool.false_and, Bool.false_and]

/-- The state after a step of the objects layer, with the counts of released slots cleared. -/
theorem krel_holds {s : State} {t' : ObjectTable} (hw : s.WellFormed) (hh : s.Holds)
    (hk : KRel s.objects t') :
    ({ s with objects := t', counts := State.clearReleased { s with objects := t' } } :
        State).WellFormed ∧
      ({ s with objects := t', counts := State.clearReleased { s with objects := t' } } :
        State).Holds := by
  obtain ⟨hE, hO, hRf, hL, hC, hP, hA, hCt, hU, hM, hMv⟩ := hh
  have hT : ({ s with objects := t', counts := State.clearReleased { s with objects := t' } } :
      State).tables = s.tables := rfl
  exact ⟨CapFrameLemmas.wellFormed_of hw hT hk.1 (fun q => by simp [clearReleased_get]),
    krel_epochsMatch _ hw hE hU hk, krel_objectsFresh _ hO hk,
    (CapFrameLemmas.refsFresh_of_tables hT).2 hRf, (CapFrameLemmas.linksMatch_of_tables hT).2 hL,
    (CapFrameLemmas.childrenListed_of_tables hT).2 hC,
    (CapFrameLemmas.pathsMatch_of_tables hT).2 hP, (CapFrameLemmas.attenuated_of_tables hT).2 hA,
    krel_counted hO hCt hk, krel_usageCovers _ hE hU hk,
    (CapFrameLemmas.marksShaped_of_tables hT).2 hM, (CapFrameLemmas.movesMatch_of_tables hT).2 hMv⟩

/-! ## The composed layer -/

/-- A step of the objects layer in the composed layer: admitted, that step on the kernel
state, the tables kept and the counts of released slots cleared. -/
theorem apply_kernel_ok {c c' : Composed} {a : Krepi.Spec.Objects.Action}
    (h : c.apply (.kernel a) = some (.ok c')) : c.admits a = true ∧ ∃ k,
      c.kernel.apply a = some (.ok k) ∧
        c' = ⟨k, c.tables, State.clearReleased ⟨k.table, c.tables, c.counts⟩⟩ := by
  unfold Composed.apply at h
  cases ha : c.admits a
  · simp [ha] at h
  · simp only [ha, Bool.not_true, Bool.false_eq_true, ite_false] at h
    cases hk : c.kernel.apply a with
    | none => simp [hk] at h
    | some r =>
      rw [hk] at h
      cases r with
      | error e => simp at h
      | ok k =>
        simp only [Option.map_some, Option.some.injEq, Except.ok.injEq] at h
        exact ⟨rfl, k, rfl, h.symm⟩

theorem kstep_keeps {c : Composed} {k' : Kernel} (hw : c.WellFormed) (hh : c.Holds)
    (hk : KStep c.kernel k') :
    (⟨k', c.tables, State.clearReleased ⟨k'.table, c.tables, c.counts⟩⟩ : Composed).WellFormed ∧
      (⟨k', c.tables, State.clearReleased ⟨k'.table, c.tables, c.counts⟩⟩ : Composed).Holds := by
  obtain ⟨hs, hs'⟩ := krel_holds hw.1 hh.1 hk.1
  refine ⟨⟨hs, ?_⟩, hs', fun p hp => Nat.le_trans (hh.2 p hp) (hk.2.2 p)⟩
  rw [hk.2.1, hw.2]; simp [ObjectTable.capacity, hk.1.1]

/-- A step of the objects layer that the composed layer admits keeps the composed state
well-formed and its invariants. -/
theorem kernel_keeps {c c' : Composed} {a : Krepi.Spec.Objects.Action} (hw : c.WellFormed)
    (hh : c.Holds) (h : c.apply (.kernel a) = some (.ok c')) : c'.WellFormed ∧ c'.Holds := by
  obtain ⟨ha, k', hk, rfl⟩ := apply_kernel_ok h
  exact kstep_keeps hw hh (kernel_kstep ha hk)

theorem stepBy_keeps {tr : Transition} {c c' : Composed}
    (htr : ∀ a : Action, a.transition = tr → ∃ b, a = .kernel b) (hw : c.WellFormed)
    (hh : c.Holds) (h : c.StepBy tr c') : c'.WellFormed ∧ c'.Holds := by
  obtain ⟨a, ht, h⟩ := h
  obtain ⟨b, rfl⟩ := htr a ht
  exact kernel_keeps hw hh h

/-- The boot of the root keeps the composed state well-formed and its invariants. -/
theorem composedBootRoot_keeps {c c' : Composed} (hw : c.WellFormed) (hh : c.Holds)
    (h : c.StepBy .bootRoot c') : c'.WellFormed ∧ c'.Holds :=
  stepBy_keeps (fun a h => by cases a <;> first | exact ⟨_, rfl⟩ | cases h) hw hh h

/-- A creation of an endpoint or a notification keeps them. -/
theorem composedCreate_keeps {c c' : Composed} (hw : c.WellFormed) (hh : c.Holds)
    (h : c.StepBy .create c') : c'.WellFormed ∧ c'.Holds :=
  stepBy_keeps (fun a h => by cases a <;> first | exact ⟨_, rfl⟩ | cases h) hw hh h

/-- A creation of a process keeps them. -/
theorem composedSpawn_keeps {c c' : Composed} (hw : c.WellFormed) (hh : c.Holds)
    (h : c.StepBy .spawn c') : c'.WellFormed ∧ c'.Holds :=
  stepBy_keeps (fun a h => by cases a <;> first | exact ⟨_, rfl⟩ | cases h) hw hh h

/-- A release of an endpoint or a notification without a holder keeps them. -/
theorem composedReleaseObject_keeps {c c' : Composed} (hw : c.WellFormed) (hh : c.Holds)
    (h : c.StepBy .releaseObject c') : c'.WellFormed ∧ c'.Holds :=
  stepBy_keeps (fun a h => by cases a <;> first | exact ⟨_, rfl⟩ | cases h) hw hh h

/-- A reap keeps them. -/
theorem composedReap_keeps {c c' : Composed} (hw : c.WellFormed) (hh : c.Holds)
    (h : c.StepBy .reap c') : c'.WellFormed ∧ c'.Holds :=
  stepBy_keeps (fun a h => by cases a <;> first | exact ⟨_, rfl⟩ | cases h) hw hh h

/-- A step of a counted item other than the capability slots keeps them. -/
theorem composedCount_keeps {c c' : Composed} (hw : c.WellFormed) (hh : c.Holds)
    (h : c.StepBy .count c') : c'.WellFormed ∧ c'.Holds :=
  stepBy_keeps (fun a h => by cases a <;> first | exact ⟨_, rfl⟩ | cases h) hw hh h

/-- The state after `ObjectTable::new` and `Tables::new` is well-formed. -/
theorem composedInit_wellFormed {caps : Krepi.Spec.Objects.Capacities} {first : UInt64}
    {st : Krepi.Spec.Objects.Storage} {t : ObjectTable} {n : Nat} {tables : List (List Entry)}
    (ht : ObjectTable.new caps first st = .ok t) (h : Tables.new caps n = .ok tables) :
    (Composed.init t tables).WellFormed :=
  ⟨CapInitLemmas.init_wellFormed ht h, by simp [Composed.init, Kernel.init]⟩

/-- The state after `ObjectTable::new` and `Tables::new` holds the invariants. -/
theorem composedInit_holds {caps : Krepi.Spec.Objects.Capacities} {first : UInt64}
    {st : Krepi.Spec.Objects.Storage} {t : ObjectTable} {n : Nat} {tables : List (List Entry)}
    (ht : ObjectTable.new caps first st = .ok t) (h : Tables.new caps n = .ok tables) :
    (Composed.init t tables).Holds :=
  ⟨CapInitLemmas.init_holds ht h, fun p _ => by
    rw [show (Composed.init t tables).state = State.init t tables from rfl,
      CapInitLemmas.init_filledIn h]
    exact Nat.zero_le _⟩

/-- The kernel state of the initial state holds the invariants of the objects layer. -/
theorem composedInit_objects {caps : Krepi.Spec.Objects.Capacities} {first : UInt64}
    {st : Krepi.Spec.Objects.Storage} {t : ObjectTable} (tables : List (List Entry))
    (ht : ObjectTable.new caps first st = .ok t) :
    (Composed.init t tables).kernel.WellFormed ∧ (Composed.init t tables).kernel.Holds :=
  Krepi.Proofs.Objects.init_holds ht

/-- A step of the objects layer in the composed layer keeps the invariants of the objects
layer on the kernel state. -/
theorem kernel_objects {c c' : Composed} {a : Krepi.Spec.Objects.Action}
    (hs : c.kernel.WellFormed) (hh : c.kernel.Holds) (h : c.apply (.kernel a) = some (.ok c')) :
    c'.kernel.WellFormed ∧ c'.kernel.Holds := by
  obtain ⟨-, k, hk, rfl⟩ := apply_kernel_ok h
  exact Krepi.Proofs.Objects.reachable_step_holds hs hh ⟨a, hk⟩

end Krepi.Proofs.Capabilities.ComposedKernelLemmas
