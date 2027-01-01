module

public import Krepi.Proofs.Lifecycle.RelationLemmas
import Krepi.Proofs.Objects.TableLemmas
import Krepi.Proofs.Objects.QuotaLemmas
import Krepi.Proofs.Objects.WriteSetLemmas
import Krepi.Proofs.Objects.HoldsLemmas
import Krepi.Proofs.Objects.CountLemmas
import Krepi.Proofs.Objects.PropertiesLemmas
import Krepi.Proofs.Capabilities.ComposedKernelLemmas
import Krepi.Proofs.Vm.KernelLemmas
import Krepi.Proofs.Vm.SlotLemmas
import Krepi.Proofs.Vm.OtherLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Lifecycle: what a step of the objects layer leaves

The entries take steps of the composed layer of the objects component: the release of an endpoint
or a notification, the count of an item, and the steps that an entry of the capabilities component
projects to (`Capabilities.ObjectSteps`). This module says what each leaves: of the slots and the
quota records (`releaseObject_slots`, `count_slots`, `objectSteps_items`); of the object table as a
whole (`Sheds`), from which follow the owners, references and generations of a state of this
component; and of the VM component, whose invariants hold again with the kernel state after it.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Lifecycle.KernelLemmas

open Krepi.Spec
open Krepi.Spec.Lifecycle
open Krepi.Spec.Objects (AllocClass Copy CountedItem Direction GENERATION_MAX Item Kernel Key
  ObjectError ObjectRef ObjectTable Owner Pool QuotaRecord SimpleKind Slot WriteSet)
open Krepi.Proofs.Objects
open Krepi.Proofs.Lifecycle.RelationLemmas
open Krepi.Proofs.Capabilities.ComposedKernelLemmas (apply_kernel_ok owner_congr throw_bind_ne)
open Krepi.Proofs.Vm.KernelLemmas (countSlots_effect ownerIn releaseObject_effect)
open Krepi.Proofs.Vm.SlotLemmas (occupied_eq)

/-! ## One slot -/

/-- Two slots with the same state and generation have the same owner and generation. -/
theorem reads_of_mark {o o' : Option Slot}
    (h : o'.map (fun x => (x.state, x.generation)) = o.map (fun x => (x.state, x.generation))) :
    o'.bind (·.owner?) = o.bind (·.owner?) ∧ o'.map (·.generation) = o.map (·.generation) := by
  cases o with
  | none =>
    cases o' with
    | none => exact ⟨rfl, rfl⟩
    | some _ => cases h
  | some x =>
    cases o' with
    | none => cases h
    | some y =>
      have e : (y.state, y.generation) = (x.state, x.generation) := Option.some.inj h
      have hs : y.state = x.state := congrArg Prod.fst e
      have hg : y.generation = x.generation := congrArg Prod.snd e
      exact ⟨owner_congr (x := x) (y := y) hs, congrArg some hg⟩

/-- `y` has the state and the generation of the slot `x` after the release of its object: free at
the next generation, or retired at the last one. -/
def Freed (x y : Slot) : Prop :=
  x.generation.toNat < GENERATION_MAX ∧ y.state = .free ∧ y.generation = x.generation + 1 ∨
    GENERATION_MAX ≤ x.generation.toNat ∧ y.state = .retired ∧ y.generation = x.generation

/-- A released slot has no owner, and its generation has not fallen. -/
theorem Freed.reads {x y : Slot} (h : Freed x y) :
    y.owner? = none ∧ x.generation.toNat ≤ y.generation.toNat := by
  rcases h with ⟨hl, hs, e⟩ | ⟨-, hs, e⟩
  · simp only [GENERATION_MAX, Nat.reducePow, Nat.reduceSub] at hl
    have hg : (x.generation + 1).toNat = x.generation.toNat + 1 := by
      rw [UInt64.toNat_add, UInt64.toNat_one,
        Nat.mod_eq_of_lt (by simp only [Nat.reducePow]; omega)]
    exact ⟨by simp [Slot.owner?, hs], by rw [e, hg]; omega⟩
  · exact ⟨by simp [Slot.owner?, hs], Nat.le_of_eq (by rw [e])⟩

private theorem or_of_not_and {a b : Prop} (h : ¬(a ∧ b)) : ¬a ∨ ¬b :=
  (Classical.em a).elim (fun ha => Or.inr fun hb => h ⟨ha, hb⟩) Or.inl

/-! ## The slots after a write set -/

/-- A new record of a process slot keeps what `f` reads of every slot, when it keeps it there. -/
private theorem map_setSlot {α : Type} {t : ObjectTable} {i : Nat} {x : Slot} {r : QuotaRecord}
    (hx : t.slot? .process i = some x) (f : Slot → α) (hf : f { x with record := r } = f x)
    (q : Pool) (j : Nat) :
    ((t.setSlot .process i { x with record := r }).slot? q j).map f = (t.slot? q j).map f := by
  rw [slot?_setSlot]
  split
  · next e =>
    obtain ⟨rfl, rfl, -⟩ := e
    rw [hx]
    exact congrArg some hf
  · rfl

/-- The table that a write set gives after a change of one record: no slot changes, or the record
of one process slot does. -/
private theorem result_withRecord {t : ObjectTable} {ws ws' : WriteSet} {k : Key}
    {g : QuotaRecord → Except ObjectError QuotaRecord} (hw : ws.WellFormed t)
    (h : ws.withRecord k g = .ok ws') :
    (∀ q j, (ws'.result t).slot? q j = (ws.result t).slot? q j) ∨
      ∃ i x r, (ws.result t).slot? .process i = some x ∧ g x.record = .ok r ∧
        ws'.result t = (ws.result t).setSlot .process i { x with record := r } := by
  obtain ⟨r₀, r, hr, hg, rfl⟩ := withRecord_ok h
  rcases ws_record?_eq_some.1 hr with ⟨rfl, hk⟩ | ⟨i, x, rfl, hx, rfl⟩
  · refine Or.inl fun q j => ?_
    rw [setRecord_kernel hk, result_update (k := .kernel) (c := .record r) hw
      (find?_isSome_iff.1 (by simp [hk])) rfl]
    rfl
  · refine Or.inr ⟨i, x, r, item_slot_iff.1 (item_result hw hx), hg, ?_⟩
    rw [setRecord_process hx, result_update hw (find?_isSome_iff.1 (by simp [hx]))
      (by simpa [Copy.fits] using fits_of_find? hw hx)]
    rfl

/-- The slots after a change of one record: those that are not of a process, and what `f` reads of
the others when the change keeps it. -/
private theorem slots_withRecord {t : ObjectTable} {ws ws' : WriteSet} {k : Key}
    {g : QuotaRecord → Except ObjectError QuotaRecord} (hw : ws.WellFormed t)
    (h : ws.withRecord k g = .ok ws') :
    (∀ q j, q ≠ .process → (ws'.result t).slot? q j = (ws.result t).slot? q j) ∧
      ∀ {α : Type} (f : Slot → α),
        (∀ (x : Slot) (r : QuotaRecord), g x.record = .ok r → f { x with record := r } = f x) →
        ∀ q j, ((ws'.result t).slot? q j).map f = ((ws.result t).slot? q j).map f := by
  rcases result_withRecord hw h with e | ⟨i, x, r, hx, hg, e⟩
  · exact ⟨fun q j _ => e q j, fun f _ q j => by rw [e]⟩
  · exact ⟨fun q j hq => by rw [e, slot?_setSlot_ne _ (Or.inl hq)],
      fun f hf q j => by rw [e]; exact map_setSlot hx f (hf x r hg) q j⟩

/-- The slots after the release of an endpoint or a notification on the staged copies. -/
private theorem slots_release {t : ObjectTable} {ks : List Key} {ws₀ ws₁ : WriteSet}
    {r : ObjectRef} {sk : SimpleKind} (h₀ : WriteSet.empty.stageAll t ks = .ok ws₀)
    (h₁ : t.release ws₀ r sk.kind = .ok ws₁) :
    ∃ x y, t.slot? sk.pool r.slot.toNat = some x ∧ x.liveAt r.generation = true ∧ Freed x y ∧
      ws₁.WellFormed t ∧ ∀ q j, (ws₁.result t).slot? q j =
        if q = sk.pool ∧ j = r.slot.toNat then some y else t.slot? q j := by
  obtain ⟨hw, ht, -, -⟩ := stageAll_empty h₀
  obtain ⟨p, x, c, y, c', hp, -, -, hx, -, hc, -, hw₁, e⟩ := release_result hw h₁
  obtain rfl : p = sk.pool := by cases sk <;> exact (Option.some.inj hp).symm
  have hs : t.slot? sk.pool r.slot.toNat = some x := by
    have hi := item_slot_iff.1 (item_result hw (ws_slot?_eq_some.1 hx))
    rwa [ht] at hi
  obtain ⟨hl, -, -, hy⟩ := releaseCopy_ok hc
  have hf : Freed x y := by
    rcases hy with ⟨hg, rfl, -⟩ | ⟨hg, rfl, -⟩
    · exact Or.inl ⟨hg, rfl, rfl⟩
    · exact Or.inr ⟨hg, rfl, rfl⟩
  refine ⟨x, y, hs, hl, hf, hw₁, fun q j => ?_⟩
  rw [e, ht, slot?_setCounts]
  simp [slot?_setSlot, hs]

/-! ## The steps of the objects layer -/

/-- The write sets of a release that succeeds: the slot, the credit of the owner and, with a holder,
the credit of its capability slot. -/
private theorem release_writes {k k' : Kernel} {r : ObjectRef} {sk : SimpleKind}
    {cls : AllocClass} {holder : Option ObjectRef} {a : Bool}
    (h : k.releaseObject r sk cls holder a = .ok k') :
    ∃ ks ws₀ ws₁ ok ws₂ ws₃, WriteSet.empty.stageAll k.table ks = .ok ws₀ ∧
      k.table.release ws₀ r sk.kind = .ok ws₁ ∧
      ws₁.withRecord ok (·.credit sk.item 1 cls) = .ok ws₂ ∧
      (ws₃ = ws₂ ∨ holder ≠ none ∧ ∃ hk,
        ws₂.withRecord hk (·.credit .capabilitySlots 1 .ordinary) = .ok ws₃) ∧
      k'.table = ws₃.result k.table := by
  simp only [Kernel.releaseObject] at h
  rw [except_bind_ok] at h; obtain ⟨_, -, h⟩ := h
  split at h
  case h_2 => exact absurd h throw_bind_ne
  rw [except_bind_ok] at h; obtain ⟨_, -, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨ok, -, h⟩ := h
  cases holder with
  | none =>
    simp only at h
    rw [except_bind_ok] at h; obtain ⟨hk, hhk, h⟩ := h
    rw [except_pure_ok] at hhk
    subst hhk
    rw [except_bind_ok] at h; obtain ⟨ws₀, h₀, h⟩ := h
    rw [except_bind_ok] at h; obtain ⟨ws₁, h₁, h⟩ := h
    rw [except_bind_ok] at h; obtain ⟨ws₂, h₂, h⟩ := h
    simp only at h
    rw [except_bind_ok] at h; obtain ⟨ws₃, h₃, h⟩ := h
    rw [except_pure_ok] at h₃
    subst h₃
    rw [except_bind_ok] at h; obtain ⟨k₁, hk₁, h⟩ := h
    rw [except_pure_ok] at h
    subst h
    obtain ⟨-, rfl⟩ := commitWith_ok hk₁
    exact ⟨_, ws₀, ws₁, ok, ws₂, ws₂, h₀, h₁, h₂, Or.inl rfl, rfl⟩
  | some hd =>
    simp only at h
    rw [except_bind_ok] at h; obtain ⟨_, -, h⟩ := h
    rw [except_bind_ok] at h; obtain ⟨hk, hhk, h⟩ := h
    rw [except_pure_ok] at hhk
    subst hhk
    rw [except_bind_ok] at h; obtain ⟨ws₀, h₀, h⟩ := h
    rw [except_bind_ok] at h; obtain ⟨ws₁, h₁, h⟩ := h
    rw [except_bind_ok] at h; obtain ⟨ws₂, h₂, h⟩ := h
    simp only at h
    rw [except_bind_ok] at h; obtain ⟨ws₃, h₃, h⟩ := h
    rw [except_bind_ok] at h; obtain ⟨k₁, hk₁, h⟩ := h
    rw [except_pure_ok] at h
    subst h
    obtain ⟨-, rfl⟩ := commitWith_ok hk₁
    exact ⟨_, ws₀, ws₁, ok, ws₂, ws₃, h₀, h₁, h₂,
      Or.inr ⟨Option.some_ne_none hd, _, h₃⟩, rfl⟩

private theorem credit_other {r r' : QuotaRecord} {i j : Item} {n : UInt64} {cls : AllocClass}
    (h : r.credit i n cls = .ok r') (hj : j ≠ i) : r'.get j = r.get j := by
  cases cls
  · rw [(credit_ordinary_ok.1 h).2, quota_get_set_ne _ _ hj]
  · rw [(credit_control_ok.1 h).2, quota_get_set_ne _ _ hj]

/-- **The slots after the release of an endpoint or a notification.** Its slot held a live object
and is released, every other slot that is not of a process is the same, and a process slot keeps its
state, its generation and every item but that of the object and, with a holder, the capability
slots. -/
theorem releaseObject_slots {k k' : Kernel} {r : ObjectRef} {sk : SimpleKind} {cls : AllocClass}
    {holder : Option ObjectRef} {a : Bool} (h : k.releaseObject r sk cls holder a = .ok k') :
    k'.table.caps = k.table.caps ∧ k'.table.first = k.table.first ∧
      (∃ x y, k.table.slot? sk.pool r.slot.toNat = some x ∧ x.liveAt r.generation = true ∧
        k'.table.slot? sk.pool r.slot.toNat = some y ∧ Freed x y) ∧
      (∀ q, q ≠ .process → ∀ j, q ≠ sk.pool ∨ j ≠ r.slot.toNat →
        k'.table.slot? q j = k.table.slot? q j) ∧
      (∀ j, (k'.table.slot? .process j).map (fun x => (x.state, x.generation)) =
        (k.table.slot? .process j).map (fun x => (x.state, x.generation))) ∧
      ∀ it, it ≠ sk.item → it ≠ .capabilitySlots ∨ holder = none → ∀ j,
        (k'.table.slot? .process j).map (·.record.get it) =
          (k.table.slot? .process j).map (·.record.get it) := by
  obtain ⟨ks, ws₀, ws₁, ok, ws₂, ws₃, h₀, h₁, h₂, h₃, ht⟩ := release_writes h
  obtain ⟨x, y, hx, hl, hf, hw, hs⟩ := slots_release h₀ h₁
  have hw₂ : ws₂.WellFormed k.table := by
    obtain ⟨_, _, -, -, rfl⟩ := withRecord_ok h₂
    exact setRecord_wellFormed hw _ _
  have hp : sk.pool ≠ .process := by cases sk <;> decide
  have other : ∀ q j, q ≠ .process → k'.table.slot? q j =
      if q = sk.pool ∧ j = r.slot.toNat then some y else k.table.slot? q j := fun q j hq => by
    rw [ht, ← hs q j, ← (slots_withRecord hw h₂).1 q j hq]
    rcases h₃ with e | ⟨-, hk, h₃⟩
    · rw [e]
    · exact (slots_withRecord hw₂ h₃).1 q j hq
  have read : ∀ {α : Type} (f : Slot → α),
      (∀ (x : Slot) (r' : QuotaRecord), x.record.credit sk.item 1 cls = .ok r' →
        f { x with record := r' } = f x) →
      (holder ≠ none → ∀ (x : Slot) (r' : QuotaRecord),
        x.record.credit .capabilitySlots 1 .ordinary = .ok r' → f { x with record := r' } = f x) →
      ∀ j, (k'.table.slot? .process j).map f = (k.table.slot? .process j).map f :=
    fun f hf hg j => by
      have e₁ : (ws₁.result k.table).slot? .process j = k.table.slot? .process j :=
        (hs .process j).trans (ite_eq_right fun e => hp e.1.symm)
      rw [ht, ← e₁, ← (slots_withRecord hw h₂).2 f hf .process j]
      rcases h₃ with e | ⟨hn, hk, h₃⟩
      · rw [e]
      · exact (slots_withRecord hw₂ h₃).2 f (hg hn) .process j
  exact ⟨by rw [ht]; exact (props_result_caps ws₃ k.table).1,
    by rw [ht]; exact (props_result_caps ws₃ k.table).2,
    ⟨x, y, hx, hl, (other _ _ hp).trans (ite_eq_left ⟨rfl, rfl⟩), hf⟩,
    fun q hq j hj => (other q j hq).trans
      (ite_eq_right fun e => hj.elim (fun n => n e.1) fun n => n e.2),
    read (fun x => (x.state, x.generation)) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl),
    fun it hi hh j => read (fun x => x.record.get it) (fun _ _ e => credit_other e hi)
      (fun hn _ _ e => credit_other e (hh.resolve_right hn)) j⟩

/-- **The slots after a count.** Every slot keeps its state and its generation, and a process slot
every item but the one counted. -/
theorem count_slots {k k' : Kernel} {d : ObjectRef} {c : CountedItem} {n : UInt64}
    {dir : Direction} {a : Bool} (h : k.count d c n dir a = .ok k') :
    k'.table.caps = k.table.caps ∧ k'.table.first = k.table.first ∧
      (∀ q j, (k'.table.slot? q j).map (fun x => (x.state, x.generation)) =
        (k.table.slot? q j).map (fun x => (x.state, x.generation))) ∧
      ∀ it, it ≠ c.item → ∀ j, (k'.table.slot? .process j).map (·.record.get it) =
        (k.table.slot? .process j).map (·.record.get it) := by
  obtain ⟨x, r', a', hx, -, -, hr, e⟩ := count_ok h
  have ht : k'.table = k.table.setSlot .process d.slot.toNat { x with record := r' } := by
    rw [e]; cases dir <;> rfl
  rw [ht]
  refine ⟨setSlot_caps .., setSlot_first .., map_setSlot hx (fun x => (x.state, x.generation)) rfl,
    fun it hi j => map_setSlot hx (fun x => x.record.get it) ?_ .process j⟩
  change r'.get it = x.record.get it
  cases dir
  · rw [(charge_ordinary_ok.1 hr).2, quota_get_set_ne _ _ hi]
  · rw [(credit_ordinary_ok.1 hr).2, quota_get_set_ne _ _ hi]

/-! ## Releases alone -/

/-- From `t` to `t'` no slot is occupied: every slot keeps its state and its generation, but an
endpoint or a notification of `t` may be released, to a generation that is not lower. -/
structure Sheds (t t' : ObjectTable) : Prop where
  caps : t'.caps = t.caps
  first : t'.first = t.first
  slot : ∀ q i, (t'.slot? q i).map (fun x => (x.state, x.generation)) =
      (t.slot? q i).map (fun x => (x.state, x.generation)) ∨
    (q = .endpoint ∨ q = .notification) ∧ ((t.slot? q i).bind (·.owner?)).isSome = true ∧
      (t'.slot? q i).bind (·.owner?) = none ∧
      (((t.slot? q i).map fun x : Slot => x.generation).getD 0).toNat ≤
        (((t'.slot? q i).map fun x : Slot => x.generation).getD 0).toNat

/-- Releases one after the other are releases. -/
theorem Sheds.trans {t t' t'' : ObjectTable} (h : Sheds t t') (h' : Sheds t' t'') :
    Sheds t t'' := by
  refine ⟨h'.caps.trans h.caps, h'.first.trans h.first, fun q i => ?_⟩
  rcases h.slot q i with e | ⟨hq, h₁, h₂, h₃⟩
  · rcases h'.slot q i with e' | ⟨hq, h₁, h₂, h₃⟩
    · exact Or.inl (e'.trans e)
    · rw [(reads_of_mark e).1] at h₁
      rw [(reads_of_mark e).2] at h₃
      exact Or.inr ⟨hq, h₁, h₂, h₃⟩
  · rcases h'.slot q i with e' | ⟨-, h₁', -, -⟩
    · rw [← (reads_of_mark e').1] at h₂
      rw [← (reads_of_mark e').2] at h₃
      exact Or.inr ⟨hq, h₁, h₂, h₃⟩
    · rw [h₂] at h₁'
      simp at h₁'

/-- The release of an endpoint or a notification releases, and occupies nothing. -/
theorem releaseObject_sheds {k k' : Kernel} {r : ObjectRef} {sk : SimpleKind} {cls : AllocClass}
    {holder : Option ObjectRef} {a : Bool} (h : k.releaseObject r sk cls holder a = .ok k') :
    Sheds k.table k'.table := by
  obtain ⟨hc, hf, ⟨x, y, hx, hl, hy, hg⟩, hs, hp, -⟩ := releaseObject_slots h
  refine ⟨hc, hf, fun q j => ?_⟩
  by_cases hq : q = .process
  · subst hq; exact Or.inl (hp j)
  · by_cases hj : q = sk.pool ∧ j = r.slot.toNat
    · obtain ⟨rfl, rfl⟩ := hj
      have hk : sk.pool = .endpoint ∨ sk.pool = .notification := by cases sk <;> decide
      rw [hx, hy]
      exact Or.inr ⟨hk, ((liveAt_iff _ _).1 hl).1, hg.reads.1, hg.reads.2⟩
    · exact Or.inl (by rw [hs q hq j (or_of_not_and hj)])

/-- A count releases and occupies nothing. -/
theorem count_sheds {k k' : Kernel} {d : ObjectRef} {c : CountedItem} {n : UInt64}
    {dir : Direction} {a : Bool} (h : k.count d c n dir a = .ok k') : Sheds k.table k'.table :=
  ⟨(count_slots h).1, (count_slots h).2.1, fun q j => Or.inl ((count_slots h).2.2.1 q j)⟩

/-- The steps that an entry of the capabilities component projects to release, and occupy
nothing. -/
theorem objectSteps_sheds {k k' : Kernel} (h : Capabilities.ObjectSteps k k') :
    Sheds k.table k'.table := by
  induction h with
  | refl => exact ⟨rfl, rfl, fun _ _ => Or.inl rfl⟩
  | step _ h ih =>
    rcases h with ⟨d, dir, h⟩ | ⟨r, sk, hd, h⟩
    · exact ih.trans (count_sheds (apply_count_ok.1 h).2)
    · exact ih.trans (releaseObject_sheds (apply_releaseObject_ok.1 h).2)

/-- Such steps change no item of a process but its endpoints, notifications and capability slots. -/
theorem objectSteps_items {k k' : Kernel} (h : Capabilities.ObjectSteps k k') {it : Item}
    (h₁ : it ≠ .endpoints) (h₂ : it ≠ .notifications) (h₃ : it ≠ .capabilitySlots) (j : Nat) :
    (k'.table.slot? .process j).map (·.record.get it) =
      (k.table.slot? .process j).map (·.record.get it) := by
  induction h with
  | refl => rfl
  | step _ h ih =>
    rcases h with ⟨d, dir, h⟩ | ⟨r, sk, hd, h⟩
    · exact ((count_slots (apply_count_ok.1 h).2).2.2.2 it h₃ j).trans ih
    · have hi : it ≠ sk.item := by
        cases sk
        · exact h₁
        · exact h₂
      exact ((releaseObject_slots (apply_releaseObject_ok.1 h).2).2.2.2.2.2 it hi (Or.inl h₃)
        j).trans ih

/-! ## The state of this component

The two states are any two, so that the lemmas serve every write of the capabilities state: the
table of `s.putCaps c` is `c.kernel.table`, and that of `s.putVm v` is `v.kernel.table`. -/

/-- Releases keep the process and the thread slots. -/
theorem Sheds.roles {s s' : State} (h : Sheds s.table s'.table) (hh : s'.homes = s.homes) :
    SameRoles s s' :=
  ⟨h.caps, h.first, fun q hq i => (h.slot q i).resolve_right fun e => by
    rcases hq with rfl | rfl <;> exact absurd e.1 (by decide), hh⟩

/-- A slot whose object was not released keeps its owner and its reference. -/
theorem Sheds.same {s s' : State} (h : Sheds s.table s'.table) {q : Pool} {i : Nat}
    (hr : releasedAt s.table s'.table q i = false) :
    s'.ownerAt q i = s.ownerAt q i ∧ s'.refAt q i = s.refAt q i := by
  rcases h.slot q i with e | ⟨-, h₁, h₂, -⟩
  · refine ⟨(reads_of_mark e).1, ?_⟩
    unfold State.refAt ObjectTable.number ObjectTable.numberNat
    rw [h.first, (reads_of_mark e).2]
  · rw [releasedAt, h₁, h₂] at hr
    simp at hr

/-- A slot that is occupied after releases was occupied before, with the same owner and the same
reference, and was not released. -/
theorem Sheds.occupied {s s' : State} (h : Sheds s.table s'.table) {q : Pool} {i : Nat}
    (ho : s'.occupied q i = true) :
    s.occupied q i = true ∧ s'.ownerAt q i = s.ownerAt q i ∧ s'.refAt q i = s.refAt q i ∧
      releasedAt s.table s'.table q i = false := by
  obtain ⟨o, ho'⟩ := Option.isSome_iff_exists.1 (show (s'.ownerAt q i).isSome = true from ho)
  have hr : releasedAt s.table s'.table q i = false := by
    rw [releasedAt, show (s'.table.slot? q i).bind (·.owner?) = some o from ho']
    exact Bool.and_false _
  obtain ⟨e₁, e₂⟩ := h.same hr
  exact ⟨(congrArg Option.isSome e₁).symm.trans ho, e₁, e₂, hr⟩

/-- Releases lower no generation. -/
theorem Sheds.rises {s s' : State} (h : Sheds s.table s'.table) (q : Pool) (i : Nat) :
    (s.generationAt q i).toNat ≤ (s'.generationAt q i).toNat := by
  rcases h.slot q i with e | ⟨-, -, -, h₃⟩
  · have hg := congrArg (fun o : Option UInt64 => (o.getD 0).toNat) (reads_of_mark e).2
    exact Nat.le_of_eq hg.symm
  · exact h₃

/-- A step of the objects layer that succeeds is one that the capabilities layer makes, and the
state after it is `putCaps` of the layer after the step: the kernel state changes, the capability
tables do not, and the counts of the slots without an object are cleared. -/
theorem objectStep_ok {s s' : State} {a : Objects.Action} (h : s.objectStep a = .ok s') :
    ∃ c, s.caps.apply (.kernel a) = some (.ok c) ∧
      s.caps.kernel.apply a = some (.ok c.kernel) ∧ c.tables = s.caps.tables ∧
      c.counts = Capabilities.State.clearReleased ⟨c.kernel.table, s.caps.tables, s.caps.counts⟩ ∧
      s' = s.putCaps c := by
  unfold State.objectStep at h
  split at h
  · next c hc =>
    obtain ⟨-, k, hk, e⟩ := apply_kernel_ok hc
    subst e
    exact ⟨_, hc, hk, rfl, rfl, (Except.ok.inj h).symm⟩
  · cases h
  · cases h

/-- **The slots after `objectStep` of a release**, which releases the slot of the object and no
other. -/
theorem objectStep_release {s s' : State} {r : ObjectRef} {sk : SimpleKind} {cls : AllocClass}
    {holder : Option ObjectRef} {a : Bool}
    (h : s.objectStep (.releaseObject r sk cls holder a) = .ok s') :
    Sheds s.table s'.table ∧ ∀ q i,
      releasedAt s.table s'.table q i = decide (q = sk.pool ∧ i = r.slot.toNat) := by
  obtain ⟨c, -, hk, -, -, rfl⟩ := objectStep_ok h
  have hr := (apply_releaseObject_ok.1 hk).2
  obtain ⟨-, -, ⟨x, y, hx, hl, hy, hf⟩, hs, hp, -⟩ := releaseObject_slots hr
  refine ⟨releaseObject_sheds hr, fun q i => ?_⟩
  change releasedAt s.caps.kernel.table c.kernel.table q i = _
  have same : ∀ {o o' : Option Owner}, o' = o → (o.isSome && o'.isNone) = false :=
    fun {o o'} e => by rw [e]; cases o <;> rfl
  by_cases hq : q = .process
  · subst hq
    have hn : ¬(Pool.process = sk.pool ∧ i = r.slot.toNat) := fun e => by
      cases sk <;> exact absurd e.1 (by decide)
    rw [decide_eq_false hn]
    exact same (reads_of_mark (hp i)).1
  · by_cases hj : q = sk.pool ∧ i = r.slot.toNat
    · rw [decide_eq_true hj]
      obtain ⟨rfl, rfl⟩ := hj
      unfold releasedAt
      rw [hx, hy]
      simp [((liveAt_iff _ _).1 hl).1, hf.reads.1]
    · rw [decide_eq_false hj]
      exact same (congrArg (fun o : Option Slot => o.bind (·.owner?))
        (hs q hq i (or_of_not_and hj)))

/-! ## The VM component -/

/-- A step of the objects layer that the VM component admits and that keeps the owner of every
process slot keeps its spaces, and with them its invariants. -/
private theorem vm_step {v : Vm.State} {k : Kernel} {a : Objects.Action} (h : v.Holds)
    (hk : v.kernel.apply a = some (.ok k)) (ha : v.admits a = true)
    (ho : ∀ j, ownerIn k j = ownerIn v.kernel j) : ({ v with kernel := k } : Vm.State).Holds := by
  have hs : v.spaces.mapIdx (v.spaceAfter a k) = v.spaces := by
    refine List.ext_getElem? fun j => ?_
    have e : ({ v with kernel := k } : Vm.State).occupied j = v.occupied j :=
      (occupied_eq _ j).trans ((congrArg Option.isSome (ho j)).trans (occupied_eq v j).symm)
    rw [List.getElem?_mapIdx]
    cases v.spaces[j]? with
    | none => rfl
    | some x =>
      refine congrArg some ?_
      unfold Vm.State.spaceAfter
      rw [e]
      cases v.occupied j <;> rfl
  refine Krepi.Proofs.Vm.OtherLemmas.other_holds h ⟨.kernel a, ?_⟩
  simp only [Vm.State.other, hk, ha, ↓reduceIte, hs]

/-- The invariants of the VM component hold with the kernel state after the release of an endpoint
or a notification. -/
theorem vm_holds_of_release {v : Vm.State} {k : Kernel} {r : ObjectRef} {sk : SimpleKind}
    {cls : AllocClass} {holder : Option ObjectRef} {a : Bool} (h : v.Holds)
    (hk : v.kernel.apply (.releaseObject r sk cls holder a) = some (.ok k)) :
    ({ v with kernel := k } : Vm.State).Holds :=
  vm_step h hk rfl fun j => ((releaseObject_effect h.1.1 hk).2.2 j).owner

/-- The invariants of the VM component hold with the kernel state after the steps that an entry of
the capabilities component projects to. -/
theorem vm_holds_of_objectSteps {v : Vm.State} {k : Kernel} (h : v.Holds)
    (hs : Capabilities.ObjectSteps v.kernel k) : ({ v with kernel := k } : Vm.State).Holds := by
  have key : ∀ {k₀ k₁ : Kernel}, Capabilities.ObjectSteps k₀ k₁ →
      ({ v with kernel := k₀ } : Vm.State).Holds → ({ v with kernel := k₁ } : Vm.State).Holds := by
    intro k₀ k₁ hs h₀
    induction hs with
    | refl => exact h₀
    | step _ st ih =>
      rcases st with ⟨d, dir, st⟩ | ⟨r, sk, hd, st⟩
      · have hv := vm_step ih st rfl fun j => ((countSlots_effect ih.1.1 st).2.2 j).owner
        exact hv
      · have hv := vm_holds_of_release ih st
        exact hv
  exact key hs h

end Krepi.Proofs.Lifecycle.KernelLemmas
