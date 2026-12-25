module

public import Krepi.Proofs.Creation.InstallEffectLemmas
public import Krepi.SpecProperties.Creation.FirstCaps
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Objects.TableLemmas
import Krepi.Proofs.Objects.QuotaLemmas
import Krepi.Proofs.Capabilities.CapTableLemmas

/-!
# Creation: the usage of capability slots

The three invariants of the quota records in the layer of the first capabilities, `SlotsExact`,
`SlotLimits` and `OrdinaryOnly`, and the two kinds of steps of a creation that keep them:

- the writes of an occupation, each a `TableStep`: every process slot keeps its capability slots, or
  was free and starts with none used (`exact_occupied`);
- the filling of entries, each with the charge of one capability slot (`exact_filled`).

They make a charge succeed: capability slots fit for as many entries of a table as are vacant
(`fits_of_vacant`). Nothing here asks that the object table is well-formed, which the invariants of
the layer do not give; `OrdinaryOnly` reads the whole list of the process pool, so `TableStep`
speaks of that list.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Creation.ExactLemmas

open Krepi.Spec.Creation.FirstCaps
open Krepi.Spec.Capabilities (Capability Composed Entry State)
open Krepi.Spec.Objects (Counts Kernel ObjectRef ObjectTable Pool QuotaRecord Slot)
open Krepi.Proofs.Objects
open Krepi.Proofs.Capabilities.CapTableLemmas
open Krepi.Proofs.Capabilities.PlaceLemmas (alive_lt alive_slot placeFill)
open Krepi.Proofs.Creation.InstallEffectLemmas

/-- The three invariants of the quota records together. -/
abbrev Exact (c : Composed) : Prop := SlotsExact c ∧ SlotLimits c ∧ OrdinaryOnly c

/-- What a write of an occupation does to a process slot `x`, for tables of `m` entries: it keeps
whether the slot has an owner, its capability slots and whether its record is `ordinaryOnly`; or
it takes a slot without an owner for a process with an `ordinaryOnly` record and the limit of `m`
capability slots, none of them used. -/
def SlotStep (m : Nat) (x y : Slot) : Prop :=
  y.owner?.isSome = x.owner?.isSome ∧
      y.record.get .capabilitySlots = x.record.get .capabilitySlots ∧
      ordinaryOnly y.record = ordinaryOnly x.record ∨
    x.owner? = none ∧ y.owner?.isSome = true ∧
      (y.record.get .capabilitySlots).ordinary = 0 ∧
      (y.record.get .capabilitySlots).limit.toNat = m ∧ ordinaryOnly y.record = true

/-- What the writes of an occupation do to an object table. -/
structure TableStep (t t' : ObjectTable) : Prop where
  caps : t'.caps = t.caps
  kernel : ordinaryOnly t'.kernel = ordinaryOnly t.kernel
  slots : ∀ i : Nat, t.pools.process.slots[i]? = none ∧ t'.pools.process.slots[i]? = none ∨
    ∃ x y, t.pools.process.slots[i]? = some x ∧ t'.pools.process.slots[i]? = some y ∧
      SlotStep t.caps.record.capabilitySlots.toNat x y

namespace TableStep

variable {t t' t'' : ObjectTable}

/-- No write. -/
theorem refl (t : ObjectTable) : TableStep t t := by
  refine ⟨rfl, rfl, fun i => ?_⟩
  cases h : t.pools.process.slots[i]? with
  | none => exact .inl ⟨rfl, rfl⟩
  | some x => exact .inr ⟨x, x, rfl, rfl, .inl ⟨rfl, rfl, rfl⟩⟩

/-- One write after another. -/
theorem trans (h : TableStep t t') (h' : TableStep t' t'') : TableStep t t'' := by
  refine ⟨h'.caps.trans h.caps, h'.kernel.trans h.kernel, fun i => ?_⟩
  rcases h.slots i with ⟨h1, h2⟩ | ⟨x, y, h1, h2, hs⟩ <;>
    rcases h'.slots i with ⟨g1, g2⟩ | ⟨y', z, g1, g2, gs⟩ <;> rw [h2] at g1
  · exact .inl ⟨h1, g2⟩
  · cases g1
  · cases g1
  cases g1
  rw [h.caps] at gs
  refine .inr ⟨x, z, h1, g2, ?_⟩
  rcases hs with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3, a4, a5⟩ <;>
    rcases gs with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3, b4, b5⟩
  · exact .inl ⟨b1.trans a1, b2.trans a2, b3.trans a3⟩
  · exact .inr ⟨by simpa [b1] using a1.symm, b2, b3, b4, b5⟩
  · exact .inr ⟨a1, b1.trans a2, b2 ▸ a3, b2 ▸ a4, b3.trans a5⟩
  · simp [b1] at a2

/-- The write of a process slot. -/
theorem setProcess {i : Nat} {x y : Slot} (hx : t.slot? .process i = some x)
    (h : SlotStep t.caps.record.capabilitySlots.toNat x y) :
    TableStep t (t.setSlot .process i y) := by
  obtain ⟨hi, hx⟩ := slot?_eq_some_iff.1 hx
  refine ⟨setSlot_caps .., by rw [setSlot_kernel], fun j => ?_⟩
  by_cases hj : j = i
  · subst hj
    refine .inr ⟨x, y, hx, ?_, h⟩
    change ((t.setSlot .process j y).pools.get .process).slots[j]? = _
    rw [slots_setSlot, ite_eq_left ⟨rfl, hi⟩,
      List.getElem?_set_self (List.getElem?_eq_some_iff.1 hx).1]
  · have e : (t.setSlot .process i y).pools.process.slots[j]? = t.pools.process.slots[j]? := by
      change ((t.setSlot .process i y).pools.get .process).slots[j]? = _
      rw [slots_setSlot, ite_eq_left ⟨rfl, hi⟩, List.getElem?_set_ne (Ne.symm hj)]; rfl
    simpa only [e] using (refl t).slots j

/-- The write of a slot of another pool. -/
theorem setOther {q : Pool} (hq : q ≠ .process) (i : Nat) (y : Slot) :
    TableStep t (t.setSlot q i y) := by
  refine ⟨setSlot_caps .., by rw [setSlot_kernel], ?_⟩
  have e : (t.setSlot q i y).pools.process.slots = t.pools.process.slots :=
    (slots_setSlot t q i y .process).trans (ite_eq_right fun h => hq h.1.symm)
  simpa only [e] using (refl t).slots

/-- The write of the counts of a pool. -/
theorem setCounts (q : Pool) (n : Counts) : TableStep t (t.setCounts q n) := by
  refine ⟨rfl, rfl, ?_⟩
  have e : (t.setCounts q n).pools.process.slots = t.pools.process.slots :=
    slots_setCounts t q n .process
  simpa only [e] using (refl t).slots

/-- The write of the record of the kernel domain. -/
theorem setKernel {r : QuotaRecord} (h : ordinaryOnly r = ordinaryOnly t.kernel) :
    TableStep t { t with kernel := r } :=
  ⟨rfl, h, (refl t).slots⟩

end TableStep

variable {c : Composed}

/-! ## The invariants on the object table -/

/-- What the three invariants ask of a process slot, for tables of `m` entries of which `n` are
filled in that of the process. -/
def SlotExact (m n : Nat) (sl : Slot) : Prop :=
  (sl.record.get .capabilitySlots).ordinary.toNat = n ∧
    (sl.owner?.isSome = true ∨ n = 0) ∧
    (sl.owner?.isSome = true → (sl.record.get .capabilitySlots).limit.toNat = m) ∧
    (sl.owner?.isSome = true → ordinaryOnly sl.record = true)

/-- What the three invariants ask of the object table `t`, for tables of `m` entries of which
`F p` are filled in that of process slot `p`. -/
def TableExact (m : Nat) (F : Nat → Nat) (t : ObjectTable) : Prop :=
  ordinaryOnly t.kernel = true ∧
    (∀ sl ∈ t.pools.process.slots, sl.owner?.isSome = true → ordinaryOnly sl.record = true) ∧
    ∀ p sl, t.slot? .process p = some sl → SlotExact m (F p) sl

/-- The three invariants give what they ask of the object table. -/
theorem tableExact (hc : c.WellFormed) (h : Exact c) :
    TableExact c.state.slots c.state.filledIn c.kernel.table := by
  obtain ⟨hS, hL, hO⟩ := h
  refine ⟨hO.1, hO.2, fun p sl hs => ?_⟩
  have hp : p < c.tables.length := by
    rw [show c.tables.length = _ from hc.1.2.1]; exact (slot?_eq_some_iff.1 hs).1
  have h1 := hS p hp
  have h2 := hL p hp
  simp only [slotsExactAt, hs, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h1
  simp only [slotLimitAt, hs, Bool.or_eq_true, beq_iff_eq] at h2
  refine ⟨h1.1, h1.2, fun ho => h2.resolve_left ?_, fun ho =>
    hO.2 sl (List.mem_of_getElem? (slot?_eq_some_iff.1 hs).2) ho⟩
  cases h : sl.owner? <;> simp [h] at ho ⊢

/-- The three invariants hold when the object table is as they ask and the table of a process
slot that the pool does not have holds no filled entry. -/
theorem exact_of_table (h : TableExact c.state.slots c.state.filledIn c.kernel.table)
    (hn : ∀ p < c.tables.length, c.kernel.table.slot? .process p = none →
      c.state.filledIn p = 0) : Exact c := by
  refine ⟨fun p hp => ?_, fun p hp => ?_, h.1, h.2.1⟩
  · unfold slotsExactAt
    cases hs : c.kernel.table.slot? .process p with
    | none => simp [hn p hp hs]
    | some sl =>
      obtain ⟨h1, h2, -⟩ := h.2.2 p sl hs
      simpa [h1] using h2
  · unfold slotLimitAt
    cases hs : c.kernel.table.slot? .process p with
    | none => rfl
    | some sl =>
      have := (h.2.2 p sl hs).2.2.1
      cases ho : sl.owner? <;> simp_all

/-- They give the second premise of `exact_of_table`. -/
theorem filledIn_of_none (h : Exact c) {p : Nat} (hp : p < c.tables.length)
    (hs : c.kernel.table.slot? .process p = none) : c.state.filledIn p = 0 := by
  simpa [slotsExactAt, hs] using h.1 p hp

/-- The object table after the writes of an occupation. -/
theorem TableExact.step {m : Nat} {F : Nat → Nat} {t t' : ObjectTable} (h : TableExact m F t)
    (ht : TableStep t t') (hm : t.caps.record.capabilitySlots.toNat = m) : TableExact m F t' := by
  subst hm
  refine ⟨ht.kernel.trans h.1, fun sl hsl ho => ?_, fun p sl hs => ?_⟩
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hsl
    rcases ht.slots i with ⟨-, h2⟩ | ⟨x, y, h1, h2, hs⟩ <;> rw [hi] at h2 <;> cases h2
    rcases hs with ⟨a1, -, a3⟩ | ⟨-, -, -, -, a5⟩
    · exact a3.trans (h.2.1 x (List.mem_of_getElem? h1) (a1 ▸ ho))
    · exact a5
  · obtain ⟨hp, hi⟩ := slot?_eq_some_iff.1 hs
    have hi : t'.pools.process.slots[p]? = some sl := hi
    have hp : p < t.capacity .process := by simpa only [ObjectTable.capacity, ht.caps] using hp
    rcases ht.slots p with ⟨-, h2⟩ | ⟨x, y, h1, h2, hs⟩ <;> rw [hi] at h2 <;> cases h2
    have hx := h.2.2 p x (slot?_eq_some_iff.2 ⟨hp, h1⟩)
    rcases hs with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3, a4, a5⟩
    · simpa only [SlotExact, a1, a2, a3] using hx
    · have h0 := hx.2.1
      rw [a1] at h0
      exact ⟨by rw [a3]; exact (h0.resolve_left nofun).symm, .inl a2, fun _ => a4, fun _ => a5⟩

/-- A new process slot that is exact, for the filled entries of its table after the step. -/
theorem TableExact.setSlot {m : Nat} {F F' : Nat → Nat} {t : ObjectTable} {i : Nat} {y : Slot}
    (h : TableExact m F t) (hF : ∀ q, q ≠ i → F' q = F q) (hy : SlotExact m (F' i) y) :
    TableExact m F' (t.setSlot .process i y) := by
  refine ⟨by rw [setSlot_kernel]; exact h.1, fun sl hsl => ?_, fun p sl hs => ?_⟩
  · change sl ∈ ((t.setSlot .process i y).pools.get .process).slots at hsl
    rw [slots_setSlot] at hsl
    split at hsl
    · rcases List.mem_or_eq_of_mem_set hsl with hsl | rfl
      · exact h.2.1 sl hsl
      · exact hy.2.2.2
    · exact h.2.1 sl hsl
  · rw [slot?_setSlot] at hs
    split at hs
    · rename_i hp; cases hs; rw [hp.2.1]; exact hy
    · rename_i hp
      by_cases hi : p = i
      · subst hi; exact absurd ⟨rfl, rfl, by rw [hs]; rfl⟩ hp
      · rw [hF p hi]; exact h.2.2 p sl hs

/-- The object table after the charge of the `n` capability slots of `n` new entries in the table
of a live process. -/
theorem TableExact.charged {s s' : State} {p : ObjectRef} {n : Nat}
    (h : TableExact s.slots s.filledIn s.objects) (ha : s.alive p)
    (hs : Charged s s' p.slot.toNat n) (hn : n < 2 ^ 64)
    (hf : ∀ q, s'.filledIn q = s.filledIn q + if q = p.slot.toNat then n else 0) :
    TableExact s'.slots s'.filledIn s'.objects := by
  obtain ⟨sl, r, hsl, hr, ho⟩ := hs
  obtain ⟨sl', hsl', hl⟩ := alive_slot ha
  rw [hsl, Option.some.injEq] at hsl'; subst hsl'
  have hown := ((liveAt_iff _ _).1 hl).1
  obtain ⟨h1, -, h2, h3⟩ := h.2.2 _ _ hsl
  obtain ⟨g1, -, g2⟩ := charge_get hr .capabilitySlots
  have hm : s'.slots = s.slots := by unfold State.slots; rw [ho, setSlot_caps]
  rw [hm, ho]
  refine h.setSlot (fun q hq => by rw [hf, ite_eq_right hq, Nat.add_zero])
    (⟨?_, .inl hown, fun _ => (congrArg _ g1).trans (h2 hown), fun _ => ?_⟩)
  · simp only [and_self, ite_true, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hn] at g2
    rw [hf, ite_eq_left rfl, ← h1]; exact g2
  · rw [(charge_ordinary_ok.1 hr).2]
    exact h3 hown

/-! ## The invariants of a state -/

/-- An occupation keeps the invariants. -/
theorem exact_occupied {k' : Kernel} (hc : c.WellFormed) (h : Exact c)
    (ht : TableStep c.kernel.table k'.table) : Exact { c with kernel := k' } := by
  have hm : ({ c with kernel := k' } : Composed).state.slots = c.state.slots :=
    congrArg (·.record.capabilitySlots.toNat) ht.caps
  refine exact_of_table (by rw [hm]; exact (tableExact hc h).step ht rfl) fun p hp hs => ?_
  refine filledIn_of_none h hp (Option.eq_none_iff_forall_ne_some.2 fun x hx => ?_)
  obtain ⟨hi, hx⟩ := slot?_eq_some_iff.1 hx
  rcases ht.slots p with ⟨h1, -⟩ | ⟨-, y, -, h2, -⟩
  · rw [show c.kernel.table.pools.process.slots[p]? = some x from hx] at h1; cases h1
  · rw [slot?_eq_some_iff.2 ⟨by simpa only [ObjectTable.capacity, ht.caps] using hi, h2⟩] at hs
    cases hs

private theorem filled_lt {s s' : State} {i n : Nat} (hw : s'.WellFormed)
    (hf : ∀ q, s'.filledIn q = s.filledIn q + if q = i then n else 0) : n < 2 ^ 64 := by
  have h1 := hf i
  have h2 := filledIn_eq s' i
  have h3 : (s'.tables.getD i []).countP Entry.filled ≤ (s'.tables.getD i []).length :=
    List.countP_le_length
  have h4 : (s'.tables.getD i []).length ≤ s'.slots := by
    rw [List.getD_eq_getElem?_getD]
    cases h : s'.tables[i]? with
    | none => exact Nat.zero_le _
    | some l => exact Nat.le_of_eq (hw.2.2.1 l (List.mem_of_getElem? h))
  have := slots_le hw
  rw [ite_eq_left rfl] at h1
  omega

/-- The filling of `n` entries of the table of the live process `p`, with the charge of `n`
capability slots, keeps the invariants. -/
theorem exact_filled {s' : State} {p : ObjectRef} {n : Nat} (hc : c.WellFormed)
    (hc' : (c.after s').WellFormed) (h : Exact c) (ha : c.state.alive p)
    (hs : Charged c.state s' p.slot.toNat n)
    (hf : ∀ q, s'.filledIn q = c.state.filledIn q + if q = p.slot.toNat then n else 0) :
    Exact (c.after s') := by
  refine exact_of_table (c := c.after s')
    ((tableExact hc h).charged ha hs (filled_lt hc'.1 hf) hf) fun q hq hn => ?_
  obtain ⟨sl, r, hsl, -, ho⟩ := hs
  change s'.objects.slot? .process q = none at hn
  rw [ho, slot?_setSlot] at hn
  split at hn
  · cases hn
  rename_i hne
  have hq' : q ≠ p.slot.toNat := fun e => hne ⟨rfl, e, by rw [hsl]; rfl⟩
  change s'.filledIn q = 0
  rw [hf, ite_eq_right hq', Nat.add_zero]
  refine filledIn_of_none h ?_ hn
  have h1 : s'.tables.length = s'.objects.capacity .process := hc'.1.2.1
  have h2 : c.state.tables.length = c.state.objects.capacity .process := hc.1.2.1
  rw [ho, capacity_setSlot, ← h2] at h1
  exact h1 ▸ hq

/-! ## Room for the vacant entries -/

private theorem count_vacant : ∀ (l : List Nat) (t : List Entry), l.Nodup →
    (∀ i ∈ l, ∃ e, t[i]? = some e ∧ e.filled = false) → t.countP Entry.filled + l.length ≤ t.length
  | [], _, _, _ => List.countP_le_length
  | i :: l, t, hl, hv => by
    obtain ⟨hi, hl⟩ := List.nodup_cons.1 hl
    obtain ⟨e, he, hf⟩ := hv i List.mem_cons_self
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.1 he
    have := count_vacant l (t.set i { t[i] with state := .usable }) hl fun j hj => by
      rw [List.getElem?_set_ne (ne_of_mem_of_not_mem hj hi).symm]
      exact hv j (List.mem_cons_of_mem _ hj)
    rw [List.countP_set hlt, List.length_set, hf] at this
    simp only [Entry.filled] at this ⊢
    simp only [List.length_cons]
    simpa [Nat.add_assoc, Nat.add_comm 1] using this

private theorem vacant_le {s : State} {p : ObjectRef} (hw : s.WellFormed) (he : s.EpochsMatch)
    (ha : s.alive p) {l : List Nat} (hl : l.Nodup) (hv : ∀ i ∈ l, s.checkTarget p i = .ok ()) :
    s.filledIn p.slot.toNat + l.length ≤ s.slots := by
  have hp := alive_lt hw ha
  have hlen : (s.tables.getD p.slot.toNat []).length = s.slots := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]
    exact hw.2.2.1 _ (List.getElem_mem hp)
  rw [filledIn_eq, ← hlen]
  refine count_vacant l _ hl fun i hi => ?_
  obtain ⟨e, h1, h2, -⟩ := (placeFill hw he ha (target_lt hw (hv i hi)) (hv i hi)
    (c := { (default : Capability) with state := .usable }) (.inl rfl) .none).old
  exact ⟨e, by rw [← entry?_eq]; exact h1, h2⟩

/-- Capability slots fit for as many entries of the table of a live process as are vacant. -/
theorem fits_of_vacant {p : ObjectRef} (hc : c.WellFormed) (hh : c.Holds) (h : Exact c)
    (ha : c.state.alive p) {l : List Nat} (hl : l.Nodup)
    (hv : ∀ i ∈ l, c.state.checkTarget p i = .ok ()) : Fits c.state p.slot.toNat l.length := by
  obtain ⟨sl, hsl, ho⟩ := alive_slot ha
  obtain ⟨h1, -, h2, -⟩ := (tableExact hc h).2.2 _ _ hsl
  exact ⟨sl, hsl, by rw [h1, h2 ((liveAt_iff _ _).1 ho).1]; exact vacant_le hc.1 hh.1.1 ha hl hv⟩

end Krepi.Proofs.Creation.ExactLemmas
