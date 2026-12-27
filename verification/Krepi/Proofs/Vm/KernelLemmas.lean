module

public import Krepi.Spec.Objects.Kernel
public import Krepi.SpecProperties.Objects.Invariants
import Krepi.Proofs.Objects.BootRootLemmas
import Krepi.Proofs.Objects.CountLemmas
import Krepi.Proofs.Objects.CreateLemmas
import Krepi.Proofs.Objects.HoldsLemmas
import Krepi.Proofs.Objects.OccupyLemmas
import Krepi.Proofs.Objects.PairLemmas
import Krepi.Proofs.Objects.QuotaLemmas
import Krepi.Proofs.Objects.ReapLemmas
import Krepi.Proofs.Objects.ReleaseObjectLemmas
import Krepi.Proofs.Objects.SpawnLemmas
import Krepi.Proofs.Objects.TableLemmas
import Krepi.Proofs.Objects.WriteSetLemmas
import Mathlib.Util.CountHeartbeats

/-!
# VM: what the steps of the objects component leave of a process slot

The state of the `vm` component reads of the composed layer of the objects component, for each
process slot, its owner, the quotas of its two items, committed VM pages and private pages of
loaded images, and their abstract counts. For the step `count` and for every other step that
another component makes, this module says what becomes of these values, and that the layer stays
well-formed with its capacities, without any functional invariant of the objects component:

- `count_effect`, `count_charge` and `count_credit`: the step `count`, and that it succeeds after
  its check; `count_resolve`: it keeps the references that resolve;
- `bootRoot_effect`, `spawn_effect` and `reap_effect`: the steps that occupy or free a process
  slot; `create_effect`, `releaseObject_effect` and `countSlots_effect`: the others, which keep
  every slot (`Kept`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Vm.KernelLemmas

open Krepi.Spec.Objects Krepi.Proofs.Objects

/-- The owner of the process of slot `i`. -/
def ownerIn (k : Kernel) (i : Nat) : Option Owner := (k.table.slot? .process i).bind (·.owner?)

/-- The quota record of process slot `i`. -/
def recordIn (k : Kernel) (i : Nat) : QuotaRecord :=
  (k.table.slot? .process i).elim .zero (·.record)

/-- The two items that the `vm` component counts. -/
def Paged (c : CountedItem) : Prop := c = .committedPages ∨ c = .loadedPages

/-- After a step from `k` to `k'` the layer is well-formed and booted, and has the capacities
of `k`. -/
structure Stable (k k' : Kernel) : Prop where
  wellFormed : k'.WellFormed
  caps : k'.table.caps = k.table.caps
  booted : k'.booted = true

/-- A step keeps the owner of process slot `j`, and the usages and the abstract counts of its two
items of pages; a limit may change. -/
structure Kept (k k' : Kernel) (j : Nat) : Prop where
  owner : ownerIn k' j = ownerIn k j
  ordinary : ∀ c, Paged c →
    ((recordIn k' j).get c.item).ordinary = ((recordIn k j).get c.item).ordinary
  control : ∀ c, Paged c →
    ((recordIn k' j).get c.item).control = ((recordIn k j).get c.item).control
  held : ∀ c, Paged c → (k'.heldAt j).get c = (k.heldAt j).get c

variable {k k' : Kernel}

/-! ## Records

Of the entries on a quota record, a charge and a credit of an item change that item alone, and a
split and a merge change limits alone. -/

/-- The two records have the same usages, of each class, of the two items of pages. -/
private def Same (r r' : QuotaRecord) : Prop :=
  ∀ c, Paged c → (r'.get c.item).ordinary = (r.get c.item).ordinary ∧
    (r'.get c.item).control = (r.get c.item).control

private theorem Same.refl (r : QuotaRecord) : Same r r := fun _ _ => ⟨rfl, rfl⟩

private theorem Same.trans {a b c : QuotaRecord} (h : Same a b) (h' : Same b c) : Same a c :=
  fun i hi => ⟨(h' i hi).1.trans (h i hi).1, (h' i hi).2.trans (h i hi).2⟩

private theorem charge_ne {r r' : QuotaRecord} {i j : Item} {n : UInt64} {cls : AllocClass}
    (h : r.charge i n cls = .ok r') (hj : j ≠ i) : r'.get j = r.get j := by
  cases cls
  · rw [(charge_ordinary_ok.1 h).2, quota_get_set_ne _ _ hj]
  · rw [(charge_control_ok.1 h).2, quota_get_set_ne _ _ hj]

private theorem credit_ne {r r' : QuotaRecord} {i j : Item} {n : UInt64} {cls : AllocClass}
    (h : r.credit i n cls = .ok r') (hj : j ≠ i) : r'.get j = r.get j := by
  cases cls
  · rw [(credit_ordinary_ok.1 h).2, quota_get_set_ne _ _ hj]
  · rw [(credit_control_ok.1 h).2, quota_get_set_ne _ _ hj]

/-- An item that is not one of the two items of pages. -/
private def Other (i : Item) : Prop := ∀ c, Paged c → c.item ≠ i

private theorem other_slots : Other .capabilitySlots := by rintro _ (rfl | rfl) <;> decide

private theorem other_child : Other .childProcesses := by rintro _ (rfl | rfl) <;> decide

private theorem other_simple (s : SimpleKind) : Other s.item := by
  cases s <;> rintro _ (rfl | rfl) <;> decide

private theorem same_charge {r r' : QuotaRecord} {i : Item} {n : UInt64} {cls : AllocClass}
    (h : r.charge i n cls = .ok r') (hi : Other i) : Same r r' :=
  fun c hc => by rw [charge_ne h (hi c hc)]; exact ⟨rfl, rfl⟩

private theorem same_credit {r r' : QuotaRecord} {i : Item} {n : UInt64} {cls : AllocClass}
    (h : r.credit i n cls = .ok r') (hi : Other i) : Same r r' :=
  fun c hc => by rw [credit_ne h (hi c hc)]; exact ⟨rfl, rfl⟩

private theorem same_split {p c p' c' : QuotaRecord} {i : SplitItem} {n : UInt64}
    (h : p.split c i n = .ok (p', c')) : Same p p' ∧ Same c c' := by
  refine ⟨fun e _ => ?_, fun e _ => ?_⟩
  · rw [(split_get h e.item).1]; split <;> exact ⟨rfl, rfl⟩
  · rw [(split_get h e.item).2.1]; split <;> exact ⟨rfl, rfl⟩

private theorem same_merge {p c p' c' : QuotaRecord} (h : p.merge c = .ok (p', c')) :
    Same p p' ∧ Same c .zero := by
  obtain ⟨hu, -, hp, -⟩ := merge_ok h
  have z : ∀ j : SplitItem, (0 : UInt64) = (c.get j.item).ordinary ∧
      (0 : UInt64) = (c.get j.item).control := fun j => by
    have := hu j
    simp only [ItemQuota.used] at this
    exact ⟨UInt64.toNat_inj.1 (by simp; omega), UInt64.toNat_inj.1 (by simp; omega)⟩
  refine ⟨?_, ?_⟩ <;> rintro _ (rfl | rfl)
  · exact (hp .committedPages) ▸ ⟨rfl, rfl⟩
  · exact (hp .loadedPages) ▸ ⟨rfl, rfl⟩
  · exact z .committedPages
  · exact z .loadedPages

/-! ## Slots -/

private theorem owner_slot {j : Nat} {x : Slot} (h : k.table.slot? .process j = some x) :
    ownerIn k j = x.owner? := by rw [ownerIn, h]; rfl

private theorem record_slot {j : Nat} {x : Slot} (h : k.table.slot? .process j = some x) :
    recordIn k j = x.record := by rw [recordIn, h]; rfl

private theorem record_eq {j : Nat} (h : k'.table.slot? .process j = k.table.slot? .process j) :
    recordIn k' j = recordIn k j := by rw [recordIn, recordIn, h]

/-- A slot is kept when its owner is, its record keeps the usages of pages and its counts too. -/
private theorem kept_of {j : Nat} (ho : ownerIn k' j = ownerIn k j)
    (hr : Same (recordIn k j) (recordIn k' j))
    (hh : ∀ c, Paged c → (k'.heldAt j).get c = (k.heldAt j).get c) : Kept k k' j :=
  ⟨ho, fun c hc => (hr c hc).1, fun c hc => (hr c hc).2, hh⟩

private theorem kept_slot {j : Nat} (h : k'.table.slot? .process j = k.table.slot? .process j)
    (hh : ∀ c, Paged c → (k'.heldAt j).get c = (k.heldAt j).get c) : Kept k k' j :=
  kept_of (by rw [ownerIn, ownerIn, h]) (record_eq h ▸ .refl _) hh

private theorem kept_record {j : Nat} {x y : Slot} (hx : k.table.slot? .process j = some x)
    (hy : k'.table.slot? .process j = some y) (ho : y.owner? = x.owner?)
    (hr : Same x.record y.record)
    (hh : ∀ c, Paged c → (k'.heldAt j).get c = (k.heldAt j).get c) : Kept k k' j :=
  kept_of (by rw [owner_slot hy, owner_slot hx, ho]) (by rwa [record_slot hx, record_slot hy]) hh

private theorem Kept.trans {k'' : Kernel} {j : Nat} (h : Kept k k' j) (h' : Kept k' k'' j) :
    Kept k k'' j :=
  ⟨h'.owner.trans h.owner, fun c hc => (h'.ordinary c hc).trans (h.ordinary c hc),
    fun c hc => (h'.control c hc).trans (h.control c hc),
    fun c hc => (h'.held c hc).trans (h.held c hc)⟩

/-- A change of the abstract count of capability slots keeps those of the items of pages. -/
private theorem held_slots {i j n : Nat} {f : Held → Held}
    (hf : f = (·.add .capabilitySlots n) ∨ f = (·.sub .capabilitySlots n)) {c : CountedItem}
    (hc : Paged c) : ((k.changeHeld i f).heldAt j).get c = (k.heldAt j).get c := by
  rw [heldAt_changeHeld]
  split
  · next e => rw [e.1]; rcases hf with rfl | rfl <;> rcases hc with rfl | rfl <;> rfl
  · rfl

/-- The process slots after a slot `p` that the table has is replaced. -/
private theorem set_slots {t : ObjectTable} {p : Nat} {x : Slot} (hx : t.slot? .process p = some x)
    (y : Slot) (j : Nat) :
    (t.setSlot .process p y).slot? .process j = if j = p then some y else t.slot? .process j := by
  simp [slot?_setSlot, hx]

/-- The process slots after a slot of an endpoint or a notification is replaced. -/
private theorem simple_slots (t : ObjectTable) (s : SimpleKind) (i : Nat) (y : Slot) (c : Counts)
    (j : Nat) : ((t.setSlot s.pool i y).setCounts s.pool c).slot? .process j =
      t.slot? .process j := by
  rw [slot?_setCounts, slot?_setSlot_ne _ (Or.inl (Ne.symm (create_pool_ne_process s)))]

/-- The process slots after a process slot and a thread slot are replaced. -/
private theorem pair_slots {t : ObjectTable} {p q : Nat} {x : Slot}
    (hx : t.slot? .process p = some x) (y z : Slot) (c d : Counts) (j : Nat) :
    ((((t.setSlot .process p y).setCounts .process c).setSlot .thread q z).setCounts .thread
      d).slot? .process j = if j = p then some y else t.slot? .process j := by
  rw [slot?_setCounts, slot?_setSlot_ne _ (Or.inl (by simp)), slot?_setCounts, set_slots hx]

/-- The process slots after the record of an allocated one is replaced: the table stays
well-formed, and only that record changes. -/
private theorem set_record {i : Nat} {x : Slot} {r : QuotaRecord} (hk : k.table.WellFormed)
    (hx : k.table.slot? .process i = some x) (ho : x.owner?.isSome = true)
    (ht : k'.table = k.table.setSlot .process i { x with record := r }) :
    k'.table.WellFormed ∧ k'.table.caps = k.table.caps ∧ (∀ j, ownerIn k' j = ownerIn k j) ∧
      (∀ j, j ≠ i → recordIn k' j = recordIn k j) ∧ recordIn k' i = r ∧
      recordIn k i = x.record := by
  have hs : ∀ j, k'.table.slot? .process j =
      if j = i then some { x with record := r } else k.table.slot? .process j :=
    fun j => ht ▸ set_slots hx _ j
  have hi : k'.table.slot? .process i = some { x with record := r } :=
    (hs i).trans (ite_eq_left rfl)
  obtain ⟨hg, hret, -⟩ := wf_shaped hk hx
  refine ⟨ht ▸ wellFormed_setSlot hk (by simp) hx ⟨hg, hret, Or.inl ⟨rfl, ho⟩⟩ rfl rfl rfl,
    ht ▸ setSlot_caps .., fun j => ?_, fun j hj => record_eq ((hs j).trans (ite_eq_right hj)),
    record_slot hi, record_slot hx⟩
  by_cases hj : j = i
  · rw [hj, owner_slot hi, owner_slot hx]; rfl
  · rw [ownerIn, ownerIn, hs, ite_eq_right hj]

/-- The process slots after the record of one live domain is replaced: each keeps its owner, and
its record, unless it is that of the domain. -/
private theorem owner_step {t t' : ObjectTable} {D : Domain} {r : QuotaRecord} (ht : t.WellFormed)
    (h : OwnerRecordStep t t' D r) (j : Nat) :
    (t.slot? .process j = none ∧ t'.slot? .process j = none) ∨
      ∃ x y, t.slot? .process j = some x ∧ t'.slot? .process j = some y ∧ y.owner? = x.owner? ∧
        (y.record = x.record ∨ D.slot = some j ∧ D.record = x.record ∧ y.record = r) := by
  obtain ⟨-, hw, -, ho, hD, -, -, -, hd⟩ := h
  have e := ho j
  cases hx : t.slot? .process j <;> cases hy : t'.slot? .process j <;> rw [hx, hy] at e
  · exact Or.inl ⟨rfl, rfl⟩
  · cases e
  · cases e
  · next x y =>
    have eo : y.owner? = x.owner? := Option.some.inj e
    refine Or.inr ⟨x, y, rfl, rfl, eo, ?_⟩
    by_cases hs : y.owner?.isSome = true
    · rcases hd _ ((wf_mem_domains (hw ht)).2 (Or.inr ⟨j, y, hy, hs, rfl⟩)) with ⟨hm, -⟩ | hm
      · rcases (wf_mem_domains ht).1 hm with h | ⟨i, z, hz, -, h⟩
        · cases h
        · simp only [Domain.mk.injEq, Option.some.injEq] at h
          obtain ⟨-, h₁, rfl⟩ := h
          cases hx.symm.trans hz
          exact Or.inl h₁
      · have h₁ : D.slot = some j := (congrArg Domain.slot hm).symm
        refine Or.inr ⟨h₁, ?_, congrArg Domain.record hm⟩
        rcases (wf_mem_domains ht).1 hD with h | ⟨i, z, hz, -, h⟩
        · rw [h] at h₁; cases h₁
        · rw [h] at h₁ ⊢
          cases h₁
          cases hx.symm.trans hz
          rfl
    · have h₁ := (wf_shaped (hw ht) hy).2.2.resolve_left fun h => hs h.2
      have h₂ := (wf_shaped ht hx).2.2.resolve_left fun h => hs (eo ▸ h.2)
      exact Or.inl (h₁.trans h₂.symm)

/-- A process slot that is that of `t` is kept after the record of one live domain of `t` is
replaced by one with the same usages of pages. -/
private theorem owner_kept {t : ObjectTable} {D : Domain} {r : QuotaRecord} (ht : t.WellFormed)
    (h : OwnerRecordStep t k'.table D r) (hr : Same D.record r) {j : Nat}
    (hs : t.slot? .process j = k.table.slot? .process j) (hh : k'.held = k.held) :
    Kept k k' j := by
  have hh' : ∀ c, Paged c → (k'.heldAt j).get c = (k.heldAt j).get c := fun c _ => by
    rw [Kernel.heldAt, Kernel.heldAt, hh]
  rcases owner_step ht h j with ⟨h₁, h₂⟩ | ⟨x, y, h₁, h₂, ho, hc⟩
  · exact kept_slot (h₂.trans (h₁.symm.trans hs)) hh'
  · rw [hs] at h₁
    refine kept_record h₁ h₂ ho ?_ hh'
    rcases hc with e | ⟨-, e, e'⟩
    · exact e ▸ .refl _
    · rw [← e, e']; exact hr

/-! ## The step `count` -/

/-- The abstract counts after the step `count` of `n` of item `c`. -/
private def moved (c : CountedItem) (n : UInt64) (h : Held) : Direction → Held
  | .charge => h.add c n.toNat
  | .credit => h.sub c n.toNat

/-- The state after the step `count`: the record of the process has the new quota of the item, and
its abstract counts change with it. -/
private theorem count_state {p : ObjectRef} {c : CountedItem} {n : UInt64} {d : Direction}
    {a : Bool} (h : k.count p c n d a = .ok k') :
    ∃ x r audit, k.table.slot? .process p.slot.toNat = some x ∧ x.owner?.isSome = true ∧
      (match d with
        | .charge => x.record.charge c.item n .ordinary
        | .credit => x.record.credit c.item n .ordinary) = .ok r ∧
      k' = ({ k with
        table := k.table.setSlot .process p.slot.toNat { x with record := r }
        audit } : Kernel).changeHeld p.slot.toNat (moved c n · d) := by
  obtain ⟨x, r, audit, hx, hl, -, hf, e⟩ := count_ok h
  exact ⟨x, r, audit, hx, ((liveAt_iff _ _).1 hl).1, hf, by cases d <;> exact e⟩

/-- What a step `count` that succeeds leaves: a well-formed layer with its capacities, the owner of
every slot, and the record and the abstract counts of every other slot. Of the slot of the process
it leaves the other counted items, and of the item its limit and its control usage. The ordinary
usage and the abstract count of the item have the pages more, within the limit, or less, at most
the ordinary usage. -/
theorem count_effect {p : ObjectRef} {c : CountedItem} {n : UInt64} {d : Direction}
    (hk : k.WellFormed) (h : k.count p c n d false = .ok k') :
    k'.WellFormed ∧ k'.table.caps = k.table.caps ∧ k'.booted = k.booted ∧
      (∀ j, ownerIn k' j = ownerIn k j) ∧
      (∀ j, j ≠ p.slot.toNat → recordIn k' j = recordIn k j ∧ k'.heldAt j = k.heldAt j) ∧
      let i := p.slot.toNat
      let q := (recordIn k i).get c.item
      let q' := (recordIn k' i).get c.item
      q'.limit = q.limit ∧ q'.control = q.control ∧
        (∀ e : CountedItem, e ≠ c → (recordIn k' i).get e.item = (recordIn k i).get e.item ∧
          (k'.heldAt i).get e = (k.heldAt i).get e) ∧
        match d with
        | .charge => q.ordinary.toNat + n.toNat ≤ q.limit.toNat ∧
            q'.ordinary.toNat = q.ordinary.toNat + n.toNat ∧
            (k'.heldAt i).get c = (k.heldAt i).get c + n.toNat
        | .credit => n.toNat ≤ q.ordinary.toNat ∧
            q'.ordinary.toNat + n.toNat = q.ordinary.toNat ∧
            (k'.heldAt i).get c = (k.heldAt i).get c - n.toNat := by
  obtain ⟨x, r, a, hx, hl, hf, e⟩ := count_state h
  have hh := fun j => (congrArg (·.heldAt j) e).trans
    (heldAt_changeHeld_of_lt _ _ (hk.2.1 ▸ (slot?_eq_some_iff.1 hx).1) j)
  obtain ⟨w, hc, ho, hr, e₁, e₀⟩ := set_record hk.1 hx hl (k' := k') (r := r)
    (by rw [e, changeHeld_table])
  have ⟨hb, hs⟩ : k'.booted = k.booted ∧ k'.rootStart = k.rootStart := by rw [e]; exact ⟨rfl, rfl⟩
  have hne : ∀ e : CountedItem, e ≠ c → e.item ≠ c.item := fun e => by
    cases e <;> cases c <;> decide
  refine ⟨kernel_wellFormed_frame hk w hc (by rw [e, changeHeld_held_length])
    fun h => ⟨hb ▸ h, hs⟩, hc, hb, ho, fun j hj => ⟨hr j hj, (hh j).trans (ite_eq_right hj)⟩, ?_⟩
  simp only [e₁, e₀, (hh _).trans (ite_eq_left rfl)]
  cases d <;> simp only at hf ⊢
  · obtain ⟨hle, e'⟩ := charge_ordinary_ok.1 hf
    exact ⟨(charge_get hf _).1, by rw [e', quota_get_set_self], fun e he =>
      ⟨charge_ne hf (hne e he), (held_get_add ..).trans (by rw [ite_eq_right he]; rfl)⟩, hle,
      by simpa using (charge_get hf c.item).2.2,
      (held_get_add ..).trans (by rw [ite_eq_left rfl]; rfl)⟩
  · obtain ⟨hle, e'⟩ := credit_ordinary_ok.1 hf
    have hu := (credit_get hf c.item).2.1
    have hct : (r.get c.item).control = (x.record.get c.item).control := by
      rw [e', quota_get_set_self]
    simp only [ItemQuota.used, ite_true, hct] at hu
    exact ⟨(credit_get hf _).1, hct, fun e he =>
      ⟨credit_ne hf (hne e he), (held_get_sub ..).trans (by rw [ite_eq_right he]; rfl)⟩, hle,
      by omega, (held_get_sub ..).trans (by rw [ite_eq_left rfl]; rfl)⟩

/-- The step `count` keeps every reference that resolves to a process, and makes no other do so. -/
theorem count_resolve {p r : ObjectRef} {c : CountedItem} {n : UInt64} {d : Direction} {a : Bool}
    (h : k.count p c n d a = .ok k') :
    (k'.table.resolve r .process).isOk = (k.table.resolve r .process).isOk := by
  obtain ⟨x, r', a, hx, -, -, e⟩ := count_state h
  simp only [ObjectTable.resolve, Kind.pool?, e, changeHeld_table, numberNat_setSlot, set_slots hx]
  by_cases hj : r.slot.toNat = p.slot.toNat
  · simp only [hj, ite_true, hx,
      show ({ x with record := r' } : Slot).liveAt r.generation = x.liveAt r.generation from rfl]
    split
    · rfl
    · split <;> rfl
  · simp only [hj, ite_false]

private theorem slot_resolved {p : ObjectRef} (hr : (k.table.resolve p .process).isOk = true) :
    ∃ x, k.table.resolve p .process = .ok x ∧ k.table.slot? .process p.slot.toNat = some x := by
  cases e : k.table.resolve p .process with
  | error => rw [e] at hr; cases hr
  | ok x =>
    obtain ⟨P, hP, -, hx, -⟩ := resolve_ok e
    cases hP
    exact ⟨x, rfl, hx⟩

/-- The step `count` on a reference that resolves succeeds when its entry on the record does. -/
private theorem count_run {p : ObjectRef} {c : CountedItem} {n : UInt64} {d : Direction} {x : Slot}
    {r' : QuotaRecord} (hr : k.table.resolve p .process = .ok x)
    (hx : k.table.slot? .process p.slot.toNat = some x)
    (hf : (match d with
      | .charge => x.record.charge c.item n .ordinary
      | .credit => x.record.credit c.item n .ordinary) = .ok r') :
    ∃ k', k.count p c n d false = .ok k' := by
  have e₁ : WriteSet.empty.stageAll k.table [.slot .process p.slot.toNat] =
      .ok ⟨[(.slot .process p.slot.toNat, .slot x)]⟩ := by
    simp [WriteSet.stageAll, WriteSet.stage, WriteSet.empty, WriteSet.keys, W, item_slot_iff.2 hx,
      bind, Except.bind]
  have e₂ : (⟨[(.slot .process p.slot.toNat, .slot x)]⟩ : WriteSet).record?
      (.slot .process p.slot.toNat) = some x.record := by
    simp [WriteSet.record?, WriteSet.find?]
  cases d <;> simp only at hf <;>
    simp only [Kernel.count, hr, e₁, WriteSet.withRecord, e₂, hf, Kernel.commitWith,
      WriteSet.commit, bind, Except.bind, pure, Except.pure, Bool.false_eq_true, ite_false] <;>
    exact ⟨_, rfl⟩

/-- A charge within the limit succeeds for a reference that resolves. -/
theorem count_charge {p : ObjectRef} {c : CountedItem} {n : UInt64} (_hk : k.WellFormed)
    (hr : (k.table.resolve p .process).isOk = true)
    (hn : ((recordIn k p.slot.toNat).get c.item).ordinary.toNat + n.toNat ≤
      ((recordIn k p.slot.toNat).get c.item).limit.toNat) :
    ∃ k', k.count p c n .charge false = .ok k' := by
  obtain ⟨x, e, hx⟩ := slot_resolved hr
  exact count_run e hx (charge_ordinary_ok.2 ⟨record_slot hx ▸ hn, rfl⟩)

/-- A credit of at most the ordinary usage succeeds for a reference that resolves. -/
theorem count_credit {p : ObjectRef} {c : CountedItem} {n : UInt64} (_hk : k.WellFormed)
    (hr : (k.table.resolve p .process).isOk = true)
    (hn : n.toNat ≤ ((recordIn k p.slot.toNat).get c.item).ordinary.toNat) :
    ∃ k', k.count p c n .credit false = .ok k' := by
  obtain ⟨x, e, hx⟩ := slot_resolved hr
  exact count_run e hx (credit_ordinary_ok.2 ⟨record_slot hx ▸ hn, rfl⟩)

/-! ## The steps that occupy or free a process slot -/

/-- What a step that occupies process slot `i` for `owner` leaves of it: a slot that was free of a
process, now live at some generation, with no usage of committed pages, and with `pages` private
pages charged and counted. -/
structure Occupied (k k' : Kernel) (i : Nat) (owner : Owner) (pages : UInt64) : Prop where
  slot : i < k.table.capacity .process
  before : ownerIn k i = none
  after : ownerIn k' i = some owner
  live : ∃ g, (k'.table.resolve ⟨k'.table.number .process, UInt32.ofNat i, g⟩ .process).isOk = true
  committed : ((recordIn k' i).get .committedPages).ordinary = 0 ∧
    ((recordIn k' i).get .committedPages).control = 0 ∧
    (k'.heldAt i).get .committedPages = (k.heldAt i).get .committedPages
  loaded : ((recordIn k' i).get .loadedPages).ordinary = pages ∧
    ((recordIn k' i).get .loadedPages).control = 0 ∧
    (k'.heldAt i).get .loadedPages = (k.heldAt i).get .loadedPages + pages.toNat

/-- The free process slot `i` occupied by `sp`, whose record before the charges of the private
pages and of the capability slots, `b`, has no usage of pages. -/
private theorem occupied_of {i : Nat} {x sp : Slot} {owner : Owner} {pages caps : UInt64}
    {b b₁ r : QuotaRecord} (hw : k'.table.WellFormed) (hx : k.table.slot? .process i = some x)
    (hxf : x.isFree = true) (hy : k'.table.slot? .process i = some { sp with record := r })
    (hso : sp.owner? = some owner) (hb : Same .zero b)
    (h₁ : b.charge .loadedPages pages .ordinary = .ok b₁)
    (h₂ : b₁.charge .capabilitySlots caps .ordinary = .ok r)
    (hh : k'.heldAt i = ((k.heldAt i).add .capabilitySlots caps.toNat).add .loadedPages
      pages.toNat) : Occupied k k' i owner pages := by
  have hi' := (slot?_eq_some_iff.1 hy).1
  obtain ⟨hc₁, hc₂⟩ := hb .committedPages (Or.inl rfl)
  obtain ⟨hl₁, hl₂⟩ := hb .loadedPages (Or.inr rfl)
  refine ⟨(slot?_eq_some_iff.1 hx).1, ?_, ?_, ⟨sp.generation, ?_⟩, ?_, ?_⟩
  · rw [owner_slot hx, owner?_none_of_isFree hxf]
  · rw [owner_slot hy]; exact hso
  · have hl : ({ sp with record := r } : Slot).liveAt sp.generation = true := by
      refine (liveAt_iff _ _).2 ⟨?_, rfl⟩
      show sp.owner?.isSome = true
      rw [hso]; rfl
    simp only [ObjectTable.resolve, Kind.pool?, wf_number_toNat hw, toNat_ofNat_of_lt_capacity hi',
      hy, hl, ne_eq, not_true_eq_false, ite_false, ite_true]
    rfl
  · rw [record_slot hy, hh]
    show (r.get .committedPages).ordinary = 0 ∧ (r.get .committedPages).control = 0 ∧ _
    rw [charge_ne h₂ (by decide), charge_ne h₁ (by decide)]
    exact ⟨hc₁, hc₂, rfl⟩
  · rw [record_slot hy, hh]
    show (r.get .loadedPages).ordinary = pages ∧ (r.get .loadedPages).control = 0 ∧ _
    rw [charge_ne h₂ (by decide), (charge_ordinary_ok.1 h₁).2, quota_get_set_self]
    refine ⟨?_, hl₂, rfl⟩
    show (b.get .loadedPages).ordinary + pages = pages
    rw [show (b.get .loadedPages).ordinary = 0 from hl₁, UInt64.zero_add]

/-- The boot of the root occupies one process slot for the kernel domain, whose limit of committed
pages is the one given, and keeps the others. -/
theorem bootRoot_effect {committed loaded pages caps : UInt64} {a : Bool} (hk : k.WellFormed)
    (h : k.apply (.bootRoot committed loaded pages caps a) = some (.ok k')) :
    k.booted = false ∧ Stable k k' ∧ ∃ i, Occupied k k' i .kernel pages ∧
      ((recordIn k' i).get .committedPages).limit = committed ∧ ∀ j, j ≠ i → Kept k k' j := by
  have hw := bootRoot_wellFormed hk h
  obtain ⟨hb, h⟩ := apply_bootRoot_ok.1 h
  obtain ⟨x, y, sp, sq, p, q, cp, cq, K, b₁, b₂, RP, _, hx, hxf, -, -, hsp, -, -, h₁, h₂, h₃, -,
    e⟩ := bootRoot_ok hk.1 h
  have hp : p < k.held.length := hk.2.1 ▸ (slot?_eq_some_iff.1 hx).1
  have ht := congrArg Kernel.table e
  simp only [changeHeld_table] at ht
  have hR : ∀ j, ObjectTable.slot? { (((k.table.setSlot .process p sp).setCounts .process
      cp).setSlot .thread q sq).setCounts .thread cq with kernel := K } .process j =
      if j = p then some sp else k.table.slot? .process j := pair_slots hx sp sq cp cq
  have hs := set_slots ((hR p).trans (ite_eq_left rfl)) { sp with record := RP }
  rw [← ht] at hs
  have hy := (hs p).trans (ite_eq_left rfl)
  have hh : ∀ j, k'.heldAt j = if j = p then
      ((k.heldAt p).add .capabilitySlots caps.toNat).add .loadedPages pages.toNat
      else k.heldAt j := fun j => by
    rw [e, heldAt_changeHeld_of_lt _ _ (by simpa using hp)]
    split
    · rw [heldAt_changeHeld_of_lt _ _ (by simpa using hp), ite_eq_left rfl]; rfl
    · next hj => rw [heldAt_changeHeld, ite_eq_right fun h => hj h.1]; rfl
  have hl := (startRoot_ok h₁).2.1
  refine ⟨hb, ⟨hw, by rw [ht]; simp, by rw [e]; rfl⟩, p,
    occupied_of hw.1 hx hxf hy (by rw [hsp]; rfl) ?_ h₂ h₃ ((hh p).trans (ite_eq_left rfl)), ?_,
    fun j hj => kept_slot ?_ fun c _ => by rw [hh, ite_eq_right hj]⟩
  · rintro _ (rfl | rfl)
    · exact hl .committedPages ▸ ⟨rfl, rfl⟩
    · exact hl .loadedPages ▸ ⟨rfl, rfl⟩
  · rw [record_slot hy]
    show (RP.get .committedPages).limit = _
    rw [charge_ne h₃ (by decide), charge_ne h₂ (by decide)]
    exact congrArg ItemQuota.limit (hl .committedPages)
  · rw [hs, ite_eq_right hj, hR, ite_eq_right hj]

/-- A buffer over table `t` that holds the copies of the process slots `c` and `p`, `cs` and `sp`
with the records `a` and `b`, and of no other process slot. -/
private structure Two (t : ObjectTable) (c p : Nat) (cs sp : Slot) (ws : WriteSet)
    (a b : QuotaRecord) : Prop where
  wf : ws.WellFormed t
  fst : ws.find? (.slot .process c) = some (.slot { cs with record := a })
  snd : ws.find? (.slot .process p) = some (.slot { sp with record := b })
  rest : ∀ j, j ≠ c → j ≠ p → ws.find? (.slot .process j) = none

section Two

variable {t : ObjectTable} {c p : Nat} {cs sp : Slot} {ws ws' : WriteSet} {a b : QuotaRecord}
  {f : QuotaRecord → Except ObjectError QuotaRecord}

private theorem Two.swap (h : Two t c p cs sp ws a b) : Two t p c sp cs ws b a :=
  ⟨h.wf, h.snd, h.fst, fun j h₁ h₂ => h.rest j h₂ h₁⟩

private theorem Two.put (h : Two t c p cs sp ws a b) (hcp : c ≠ p) (a' : QuotaRecord) :
    Two t c p cs sp (ws.setRecord (.slot .process c) a') a' b := by
  obtain ⟨w, hc, ho, -⟩ := setRecord_process_spec h.wf h.fst a'
  exact ⟨w, hc, (ho _ (by simp [Ne.symm hcp])).trans h.snd,
    fun j h₁ h₂ => (ho _ (by simp [h₁])).trans (h.rest j h₁ h₂)⟩

private theorem Two.record (h : Two t c p cs sp ws a b) :
    ws.record? (.slot .process c) = some a := by simp only [WriteSet.record?, h.fst]

private theorem Two.entry (h : Two t c p cs sp ws a b) (hcp : c ≠ p)
    (e : ws.withRecord (.slot .process c) f = .ok ws') :
    ∃ a', f a = .ok a' ∧ Two t c p cs sp ws' a' b := by
  obtain ⟨r, a', hr, hf, rfl⟩ := withRecord_ok e
  cases h.record.symm.trans hr
  exact ⟨a', hf, h.put hcp a'⟩

/-- The splits of the shares change limits alone, of the creator's record and of the child's. -/
private theorem Two.splits {shares : Limits} (hcp : c ≠ p) :
    ∀ (L : List SplitItem) {ws ws' : WriteSet} {a b : QuotaRecord}, Two t c p cs sp ws a b →
      L.foldlM (fun ws i => ws.withRecords (.slot .process c) (.slot .process p)
        fun x y => x.split y i (shares.get i)) ws = .ok ws' →
      ∃ a' b', Two t c p cs sp ws' a' b' ∧ Same a a' ∧ Same b b'
  | [], _, _, a, b, h, e => by
    rw [List.foldlM_nil, except_pure_ok] at e
    exact e ▸ ⟨a, b, h, .refl a, .refl b⟩
  | i :: L, ws, ws', a, b, h, e => by
    rw [List.foldlM_cons, except_bind_ok] at e
    obtain ⟨ws₁, h₁, e⟩ := e
    obtain ⟨r, s, a₁, b₁, hr, hs, -, hf, rfl⟩ := withRecords_ok h₁
    cases h.record.symm.trans hr
    cases h.swap.record.symm.trans hs
    obtain ⟨a', b', h', ha, hb⟩ :=
      Two.splits hcp L ((h.put hcp a₁).swap.put (Ne.symm hcp) b₁).swap e
    exact ⟨a', b', h', (same_split hf).1.trans ha, (same_split hf).2.trans hb⟩

/-- The process slots of the result of the buffer. -/
private theorem Two.slots (h : Two t c p cs sp ws a b) (j : Nat) :
    (ws.result t).slot? .process j = if j = p then some { sp with record := b }
      else if j = c then some { cs with record := a } else t.slot? .process j := by
  split
  · next e => exact e ▸ item_slot_iff.1 (item_result h.wf h.snd)
  · split
    · next e => exact e ▸ item_slot_iff.1 (item_result h.wf h.fst)
    · next h₁ h₂ =>
      have := item_result_of_not_mem (t := t) (find?_eq_none_iff.1 (h.rest j h₂ h₁))
      simp only [ObjectTable.item] at this
      revert this
      cases (ws.result t).slot? .process j <;> cases t.slot? .process j <;> simp

end Two

/-- `spawn` taken apart as far as this module needs it: the live creator's slot `cs` and a free
slot `x` at `p`, and the process slots and the abstract counts after it, with the new record `r`
of the creator, which keeps the usages of pages, and that of the child, `b` with its private pages
and its capability slots charged, where `b` has no usage of pages. -/
private theorem spawn_slots {creator : ObjectRef} {shares : Limits} {pages caps : UInt64}
    {armed : Bool} (hk : k.WellFormed) (h : k.spawn creator shares pages caps armed = .ok k') :
    ∃ (cs x sp : Slot) (p : Nat) (r b b₁ r' : QuotaRecord),
      k.table.slot? .process creator.slot.toNat = some cs ∧ k.table.slot? .process p = some x ∧
      x.isFree = true ∧ creator.slot.toNat ≠ p ∧ sp.owner? = some (.process creator) ∧
      Same cs.record r ∧ Same .zero b ∧ b.charge .loadedPages pages .ordinary = .ok b₁ ∧
      b₁.charge .capabilitySlots caps .ordinary = .ok r' ∧
      (∀ j, k'.table.slot? .process j = if j = p then some { sp with record := r' }
        else if j = creator.slot.toNat then some { cs with record := r }
        else k.table.slot? .process j) ∧
      ∃ T a, k' = ((({ k with table := T, audit := a } : Kernel).changeHeld creator.slot.toNat
        (·.add .capabilitySlots 2)).changeHeld p (·.add .capabilitySlots caps.toNat)).changeHeld p
          (·.add .loadedPages pages.toNat) := by
  simp only [Kernel.spawn, except_bind_ok] at h
  obtain ⟨cs, hcs, _, -, _, -, pi, hpi, ti, hti, ws, hws, ⟨ws₁, r₁⟩, h₁, h⟩ := h
  simp only at h
  obtain ⟨⟨ws₂, r₂⟩, h₂, h⟩ := h
  simp only [except_pure_ok] at h
  obtain ⟨ws₃, h₃, ws₄, h₄, ws₅, h₅, ws₆, h₆, ws₇, h₇, s₁, hs₁, h⟩ := h
  obtain ⟨P, hP, -, hsl, hlive⟩ := resolve_ok hcs
  cases hP
  obtain ⟨P, p, x, hP, hx, hxf, -, -, hpj⟩ := choose_ok hpi
  rw [wf_poolOf?_number hk.1, Option.some.injEq] at hP
  subst hP hpj
  have hcp : creator.slot.toNat ≠ pi.toNat := fun e => by
    rw [e, hx] at hsl
    cases hsl
    simp [liveAt_iff, owner?_none_of_isFree hxf] at hlive
  obtain ⟨hw, -, hkeys, hfind⟩ := stageAll_empty hws
  have hcd := hfind (.slot .process pi.toNat) (by simp)
  rw [item_slot_iff.2 hx] at hcd
  obtain ⟨P, sx, cx, sp, cp, hP, hsx, -, hcopy, hws₁, hw₁, -⟩ := occupy_result hw h₁
  rw [wf_poolOf?_number hk.1, Option.some.injEq] at hP
  subst hP
  cases hcd.symm.trans (ws_slot?_eq_some.1 hsx)
  obtain ⟨-, -, hsp, -, -⟩ := occupyCopy_ok hcopy
  simp only [ite_true] at hsp
  obtain ⟨Q, sy, cy, sq, cq, hQ, -, -, -, hws₂, hw₂, -⟩ := occupy_result hw₁ h₂
  rw [wf_poolOf?_number hk.1, Option.some.injEq] at hQ
  subst hQ
  have hf : ∀ j, ws₂.find? (.slot .process j) =
      (ws.update (.slot .process pi.toNat) (.slot sp)).find? (.slot .process j) := fun j => by
    rw [hws₂, find?_update_ne _ (by simp), find?_update_ne _ (by simp), hws₁,
      find?_update_ne _ (by simp)]
  have two : Two k.table creator.slot.toNat pi.toNat cs sp ws₂ cs.record sp.record := by
    refine ⟨hw₂, ?_, ?_, fun j h₁ h₂ => ?_⟩
    · rw [hf, find?_update_ne _ (by simp [hcp]), hfind _ List.mem_cons_self, item_slot_iff.2 hsl]
    · rw [hf, find?_update_self _ ((hkeys _).2 (by simp))]
    · rw [hf, find?_update_ne _ (by simp [h₂]), find?_eq_none_iff, hkeys]
      simp [h₁, h₂]
  obtain ⟨c₁, hc₁, two⟩ := two.entry hcp h₃
  obtain ⟨c₂, hc₂, two⟩ := two.entry hcp h₄
  obtain ⟨r, b, two, ha, hb⟩ := two.splits hcp SplitItem.all h₅
  obtain ⟨b₁, hb₁, two⟩ := two.swap.entry (Ne.symm hcp) h₆
  obtain ⟨r', hb₂, two⟩ := two.entry (Ne.symm hcp) h₇
  obtain ⟨-, rfl⟩ := commitWith_ok hs₁
  refine ⟨cs, x, sp, pi.toNat, r, b, b₁, r', hsl, hx, hxf, hcp, by rw [hsp]; rfl,
    ((same_charge hc₁ other_child).trans (same_charge hc₂ other_slots)).trans ha, .trans ?_ hb,
    hb₁, hb₂, ?_, _, _, h.symm⟩
  · rw [hsp]
    rintro _ (rfl | rfl) <;> simp [start_get, CountedItem.item]
  · rw [← h]
    exact two.swap.slots

/-- The creation of a process occupies one process slot, owned by the creator, and keeps the
others. -/
theorem spawn_effect {creator : ObjectRef} {shares : Limits} {pages caps : UInt64} {a : Bool}
    (hk : k.WellFormed) (h : k.apply (.spawn creator shares pages caps a) = some (.ok k')) :
    k.booted = true ∧ Stable k k' ∧ ∃ i, Occupied k k' i (.process creator) pages ∧
      ∀ j, j ≠ i → Kept k k' j := by
  have hw := spawn_wellFormed hk h
  obtain ⟨hb, h⟩ := apply_spawn_ok.1 h
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcaps, _⟩ := spawn_spec hk h
  obtain ⟨cs, x, sp, p, r, b, b₁, r', hsl, hx, hxf, hcp, hso, hr, hz, h₁, h₂, hs, T, a, e⟩ :=
    spawn_slots hk h
  have hp : p < k.held.length := hk.2.1 ▸ (slot?_eq_some_iff.1 hx).1
  refine ⟨hb, ⟨hw, hcaps, by rw [e]; exact hb⟩, p,
    occupied_of hw.1 hx hxf ((hs p).trans (ite_eq_left rfl)) hso hz h₁ h₂ ?_, fun j hj => ?_⟩
  · rw [e, heldAt_changeHeld_of_lt _ _ (by simpa using hp), ite_eq_left rfl,
      heldAt_changeHeld_of_lt _ _ (by simpa using hp), ite_eq_left rfl, heldAt_changeHeld,
      ite_eq_right fun h => hcp h.1.symm]
    rfl
  · have hh : ∀ c, Paged c → (k'.heldAt j).get c = (k.heldAt j).get c := fun c hc => by
      rw [e, heldAt_changeHeld, ite_eq_right fun h => hj h.1, held_slots (Or.inl rfl) hc,
        held_slots (Or.inl rfl) hc]
      rfl
    have hsj := (hs j).trans (ite_eq_right hj)
    by_cases hc : j = creator.slot.toNat
    · exact kept_record (x := cs) (hc ▸ hsl) (hsj.trans (ite_eq_left hc)) rfl hr hh
    · exact kept_slot (hsj.trans (ite_eq_right hc)) hh

/-- The reap of a process frees its slot, whose record counted no page of the two items, and keeps
the others. -/
theorem reap_effect {target thread : ObjectRef} {cls : AllocClass} {a : Bool} (hk : k.WellFormed)
    (h : k.apply (.reap target thread cls a) = some (.ok k')) :
    let i := target.slot.toNat
    k.booted = true ∧ Stable k k' ∧ (ownerIn k i).isSome = true ∧ ownerIn k' i = none ∧
      recordIn k' i = .zero ∧ k'.heldAt i = k.heldAt i ∧
      (∀ c, Paged c → ((recordIn k i).get c.item).ordinary = 0 ∧
        ((recordIn k i).get c.item).control = 0) ∧ ∀ j, j ≠ i → Kept k k' j := by
  have hw := reap_wellFormed hk h
  obtain ⟨hb, h⟩ := apply_reap_ok.1 h
  obtain ⟨ps, ts, sp, sq, cp, cq, o, D, r₁, r₂, r, T, a, hp, hpo, hrp, hq, -, hrq, -, hDp, hm, hcr,
    hstep, rfl⟩ := reap_ok hk h
  obtain ⟨hwf, -, hso, hsz, -, -⟩ := release_table hk.1 hp hrp
  have hR := pair_slots (q := thread.slot.toNat) hp sp sq cp cq
  have hwR := (release_table hwf (p := .thread) (j := thread.slot.toNat) (r := thread) (x := ts)
    (s' := sq) (c' := cq) (by rw [slot?_setCounts, slot?_setSlot_ne _ (Or.inl (by simp)), hq])
    (by rw [counts_setCounts, ite_eq_right (by simp), counts_setSlot, hrq])).1
  have hi := (hR target.slot.toNat).trans (ite_eq_left rfl)
  refine ⟨hb, ⟨hw, hstep.1.trans (by simp), hb⟩, by rw [owner_slot hp, hpo]; rfl, ?_⟩
  rcases owner_step hwR hstep target.slot.toNat with ⟨h₁, -⟩ | ⟨x, y, h₁, h₂, ho, hc⟩
  · rw [hi] at h₁; cases h₁
  · cases hi.symm.trans h₁
    refine ⟨(owner_slot h₂).trans (ho.trans hso),
      (record_slot h₂).trans ((hc.resolve_right fun h => hDp h.1).trans hsz), rfl,
      fun c hc => ?_, fun j hj => owner_kept hwR hstep
        ((same_merge hm).1.trans (same_credit hcr other_child))
        ((hR j).trans (ite_eq_right hj)) rfl⟩
    rw [record_slot hp]
    obtain ⟨z₁, z₂⟩ := (same_merge hm).2 c hc
    exact ⟨z₁.symm.trans (by rw [quota_get_zero]; rfl), z₂.symm.trans (by rw [quota_get_zero]; rfl)⟩

/-! ## The other steps -/

/-- The creation of an endpoint or a notification keeps every process slot. -/
theorem create_effect {caller : ObjectRef} {s : SimpleKind} {cls : AllocClass} {a : Bool}
    (hk : k.WellFormed) (h : k.apply (.create caller s cls a) = some (.ok k')) :
    k.booted = true ∧ Stable k k' ∧ ∀ j, Kept k k' j := by
  have hw := create_wellFormed hk h
  obtain ⟨hb, h⟩ := apply_create_ok.1 h
  obtain ⟨cs, i, x, sj, cP, r₁, r₂, a, hsl, -, -, -, -, -, h₁, h₂, -, e⟩ := create_ok hk.1 h
  have hR := simple_slots k.table s i sj cP
  have ht := congrArg Kernel.table e
  simp only [changeHeld_table] at ht
  have hs := set_slots ((hR _).trans hsl) { cs with record := r₂ }
  rw [← ht] at hs
  refine ⟨hb, ⟨hw, by rw [ht]; simp, by rw [e]; exact hb⟩, fun j => ?_⟩
  have hh : ∀ c, Paged c → (k'.heldAt j).get c = (k.heldAt j).get c := fun c hc => by
    rw [e, held_slots (Or.inl rfl) hc]; rfl
  by_cases hj : j = caller.slot.toNat
  · exact kept_record (x := cs) (hj ▸ hsl) ((hs j).trans (ite_eq_left hj)) rfl
      ((same_charge h₁ (other_simple s)).trans (same_charge h₂ other_slots)) hh
  · exact kept_slot ((hs j).trans ((ite_eq_right hj).trans (hR j))) hh

/-- The release of an endpoint or a notification keeps every process slot. -/
theorem releaseObject_effect {r : ObjectRef} {s : SimpleKind} {cls : AllocClass}
    {holder : Option ObjectRef} {a : Bool} (hk : k.WellFormed)
    (h : k.apply (.releaseObject r s cls holder a) = some (.ok k')) :
    k.booted = true ∧ Stable k k' ∧ ∀ j, Kept k k' j := by
  have hw := releaseObject_wellFormed hk h
  obtain ⟨hb, h⟩ := apply_releaseObject_ok.1 h
  obtain ⟨x, s₂, c₂, o, D, r', T, a, hsl, -, hrc, -, hcr, hstep, e⟩ := releaseObject_ok hk h
  have hwR := (release_table hk.1 hsl hrc).1
  have hT : ∀ j, Kept k { k with table := T, audit := a } j := fun j =>
    owner_kept hwR hstep (same_credit hcr (other_simple s)) (simple_slots ..) rfl
  have hc : T.caps = k.table.caps := hstep.1.trans (by simp)
  cases holder with
  | none => exact e ▸ ⟨hb, ⟨e ▸ hw, hc, hb⟩, hT⟩
  | some hd =>
    obtain ⟨y, r'', hy, hyo, hcr', e⟩ := e
    obtain ⟨-, -, o₁, o₂, o₃, o₄⟩ := set_record (k := { k with table := T, audit := a })
      (k' := k') (r := r'') (hstep.2.1 hwR) hy hyo (by rw [e, changeHeld_table])
    refine ⟨hb, ⟨hw, by rw [e]; simpa using hc, by rw [e]; exact hb⟩, fun j =>
      (hT j).trans (kept_of (o₁ j) ?_ fun c hc => ?_)⟩
    · by_cases hj : j = hd.slot.toNat
      · rw [hj, o₃, o₄]; exact same_credit hcr' other_slots
      · rw [o₂ j hj]; exact .refl _
    · rw [e, held_slots (Or.inr rfl) hc]; rfl

/-- A count of capability slots keeps every process slot. -/
theorem countSlots_effect {p : ObjectRef} {n : UInt64} {d : Direction} {a : Bool}
    (hk : k.WellFormed) (h : k.apply (.count p .capabilitySlots n d a) = some (.ok k')) :
    k.booted = true ∧ Stable k k' ∧ ∀ j, Kept k k' j := by
  obtain ⟨hb, h⟩ := apply_count_ok.1 h
  have ha : a = false := by
    have h' := h
    simp only [Kernel.count, except_bind_ok] at h'
    obtain ⟨_, -, _, -, _, -, _, hs, -⟩ := h'
    exact (commitWith_ok hs).1
  subst ha
  obtain ⟨w, hc, hb', ho, hr, hi⟩ := count_effect hk h
  refine ⟨hb, ⟨w, hc, hb'.trans hb⟩, fun j => ?_⟩
  by_cases hj : j = p.slot.toNat
  · subst hj
    have hne : ∀ c, Paged c → c ≠ .capabilitySlots := by rintro _ (rfl | rfl) <;> decide
    exact kept_of (ho _) (fun c hc => (hi.2.2.1 c (hne c hc)).1 ▸ ⟨rfl, rfl⟩)
      fun c hc => (hi.2.2.1 c (hne c hc)).2
  · exact kept_of (ho j) ((hr j hj).1 ▸ .refl _) fun c _ => by rw [(hr j hj).2]

end Krepi.Proofs.Vm.KernelLemmas
