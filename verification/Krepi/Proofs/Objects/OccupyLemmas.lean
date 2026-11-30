module

public import Krepi.SpecProperties.Objects.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Objects.TableLemmas
import Krepi.Proofs.Objects.HoldsLemmas

/-!
# Objects: lemmas about tables after a slot is occupied or a record changes

Lemmas, for general tables and states, about the two kinds of change that the
transitions which create objects make to the object table: a free slot
occupied by an owner, and a new quota record in an allocated process slot.
The proofs of the boot of the root, of `create` and of `spawn` share them:

- the owners of a pool after either change (`mem_ownersIn_setSlot`,
  `ownedIn_setSlot_free`, `allocatedIn_setSlot_free`,
  `ownersIn_setSlot_record`);
- the live domains after either change: membership, the owners and sums
  over them (`mem_domains_setRecord`, `map_owner_setRecord`,
  `sum_domains_setRecord`, `mem_domains_occupy`, `sum_domains_occupy`);
- sums over the live domains of a function of their slot numbers
  (`sum_slotElim_update`, `sum_slotElim_free`, `sum_slotElim_congr`);
- what a domain owns, per domain (`owned_congr`), and the fields of a state
  whose table and audit counters are replaced (`heldAt_with`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Objects

open Krepi.Spec.Objects Krepi.SpecProperties.Objects

/-! ## Owners of the pools -/

/-- An owner of a pool after a slot is replaced was an owner of it before or
is the owner of the new slot. -/
theorem mem_ownersIn_setSlot {t : ObjectTable} {p q : Pool} {i : Nat} {s : Slot} {o : Owner}
    (h : o ∈ (t.setSlot p i s).ownersIn q) : o ∈ t.ownersIn q ∨ s.owner? = some o := by
  rw [ownersIn_setSlot] at h
  split at h
  · rename_i hq
    obtain ⟨rfl, -⟩ := hq
    obtain ⟨x, hx, hxo⟩ := List.mem_filterMap.1 h
    rcases List.mem_or_eq_of_mem_set hx with hx | rfl
    · exact Or.inl (List.mem_filterMap.2 ⟨x, hx, hxo⟩)
    · exact Or.inr hxo
  · exact Or.inl h

/-- A free slot occupied: the owner of the new slot owns one more slot of its
pool, and every other count is unchanged. -/
theorem ownedIn_setSlot_free {t : ObjectTable} {p : Pool} {i : Nat} {s₀ : Slot}
    (hs : t.slot? p i = some s₀) (hf : s₀.isFree = true) (s : Slot) (q : Pool) (o : Owner) :
    (t.setSlot p i s).ownedIn q o =
      t.ownedIn q o + (if q = p ∧ s.owner? = some o then 1 else 0) := by
  by_cases hq : q = p
  · subst hq
    rw [ownedIn_setSlot hs, owner?_none_of_isFree hf]
    by_cases ho : s.owner? = some o <;> simp [ho]
  · simp only [ObjectTable.ownedIn, ownersIn_setSlot_ne t i s hq, hq, false_and, ite_false,
      Nat.add_zero]

/-- A free slot occupied: its pool has one more allocated slot when the new
slot is allocated, and every other pool as many as before. -/
theorem allocatedIn_setSlot_free {t : ObjectTable} {p : Pool} {i : Nat} {s₀ : Slot}
    (hs : t.slot? p i = some s₀) (hf : s₀.isFree = true) (s : Slot) (q : Pool) :
    (t.setSlot p i s).allocatedIn q =
      t.allocatedIn q + (if q = p ∧ s.owner?.isSome = true then 1 else 0) := by
  by_cases hq : q = p
  · subst hq
    rw [allocatedIn_setSlot hs, owner?_none_of_isFree hf]
    by_cases ho : s.owner?.isSome = true <;> simp [ho]
  · simp only [allocatedIn_eq_length, ownersIn_setSlot_ne t i s hq, hq, false_and, ite_false,
      Nat.add_zero]

/-- A new record in a slot keeps the owners of every pool. -/
theorem ownersIn_setSlot_record {t : ObjectTable} {p : Pool} {i : Nat} {x : Slot}
    (hs : t.slot? p i = some x) (r : QuotaRecord) (q : Pool) :
    (t.setSlot p i { x with record := r }).ownersIn q = t.ownersIn q :=
  ownersIn_setSlot_of_owner (s := { x with record := r }) hs rfl q

theorem ownedIn_setSlot_record {t : ObjectTable} {p : Pool} {i : Nat} {x : Slot}
    (hs : t.slot? p i = some x) (r : QuotaRecord) (q : Pool) (o : Owner) :
    (t.setSlot p i { x with record := r }).ownedIn q o = t.ownedIn q o := by
  simp only [ObjectTable.ownedIn, ownersIn_setSlot_record hs]

theorem allocatedIn_setSlot_record {t : ObjectTable} {p : Pool} {i : Nat} {x : Slot}
    (hs : t.slot? p i = some x) (r : QuotaRecord) (q : Pool) :
    (t.setSlot p i { x with record := r }).allocatedIn q = t.allocatedIn q := by
  simp only [allocatedIn_eq_length, ownersIn_setSlot_record hs]

@[simp] theorem ownedIn_setCounts (t : ObjectTable) (p : Pool) (c : Counts) (q : Pool) (o : Owner) :
    (t.setCounts p c).ownedIn q o = t.ownedIn q o := by
  simp [ObjectTable.ownedIn]

@[simp] theorem allocatedIn_setCounts (t : ObjectTable) (p : Pool) (c : Counts) (q : Pool) :
    (t.setCounts p c).allocatedIn q = t.allocatedIn q := by
  simp [allocatedIn_eq_length]

/-! ## Live domains after a new record -/

/-- The live domains after a new record in an allocated process slot: those
of the other slots, and the domain of the slot with the new record. -/
theorem mem_domains_setRecord {t : ObjectTable} {i : Nat} {x : Slot}
    (hs : t.slot? .process i = some x) (ho : x.owner?.isSome = true) (r : QuotaRecord)
    {d : Domain} :
    d ∈ (t.setSlot .process i { x with record := r }).domains ↔
      (d ∈ t.domains ∧ d.slot ≠ some i) ∨ d = ⟨.process (t.processRef i x), r, some i⟩ := by
  rw [mem_domains_setSlot_process hs]
  have e : t.processRef i { x with record := r } = t.processRef i x := rfl
  simp only [e]
  constructor
  · rintro (h | ⟨-, h⟩)
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr ⟨ho, h⟩

/-- A new record in an allocated process slot keeps the owners of the live
domains. -/
theorem map_owner_setRecord {t : ObjectTable} {i : Nat} {x : Slot}
    (hs : t.slot? .process i = some x) (r : QuotaRecord) :
    (t.setSlot .process i { x with record := r }).domains.map (·.owner) =
      t.domains.map (·.owner) :=
  map_domains_setSlot_process (·.owner) (s := { x with record := r }) hs rfl (fun _ => rfl)

/-- A new record in an allocated process slot keeps the slot numbers of the
live domains. -/
theorem map_slot_setRecord {t : ObjectTable} {i : Nat} {x : Slot}
    (hs : t.slot? .process i = some x) (r : QuotaRecord) :
    (t.setSlot .process i { x with record := r }).domains.map (·.slot) =
      t.domains.map (·.slot) :=
  map_domains_setSlot_process (·.slot) (s := { x with record := r }) hs rfl (fun _ => rfl)

/-- A sum over the live domains after a new record in an allocated process
slot: the domain of the slot with the old record is replaced by the one with
the new record. -/
theorem sum_domains_setRecord {t : ObjectTable} {i : Nat} {x : Slot}
    (hs : t.slot? .process i = some x) (ho : x.owner?.isSome = true) (r : QuotaRecord)
    (g : Domain → Nat) :
    ((t.setSlot .process i { x with record := r }).domains.map g).sum +
        g ⟨.process (t.processRef i x), x.record, some i⟩ =
      (t.domains.map g).sum + g ⟨.process (t.processRef i x), r, some i⟩ := by
  have := sum_domains_setSlot_process hs { x with record := r } g
  have ho' : ({ x with record := r } : Slot).owner?.isSome = true := ho
  simp only [ho, ho', ite_true] at this
  exact this

/-- On a well-formed table, a live domain of another slot than an allocated
process slot `c` has another owner than the process of `c`. -/
theorem owner_ne_of_slot_ne {t : ObjectTable} (ht : t.WellFormed) {c : Nat} {cs : Slot}
    (hsl : t.slot? .process c = some cs) {d : Domain} (hd : d ∈ t.domains) (hne : d.slot ≠ some c) :
    d.owner ≠ .process (t.processRef c cs) := by
  rcases (wf_mem_domains ht).1 hd with rfl | ⟨m, y, hy, -, rfl⟩
  · simp
  · intro e
    simp only [Owner.process.injEq] at e
    obtain ⟨rfl, -⟩ := processRef_inj (slot?_eq_some_iff.1 hy).1 (slot?_eq_some_iff.1 hsl).1 e
    exact hne rfl

/-! ## Live domains after an occupation of a process slot -/

/-- A live domain of a well-formed table is not that of a free slot. -/
theorem slot_ne_of_free {t : ObjectTable} (ht : t.WellFormed) {i : Nat} {x : Slot}
    (hs : t.slot? .process i = some x) (hf : x.isFree = true) {d : Domain} (hd : d ∈ t.domains) :
    d.slot ≠ some i := by
  rcases (wf_mem_domains ht).1 hd with rfl | ⟨j, y, hy, ho, rfl⟩
  · simp
  · intro h
    simp only [Option.some.injEq] at h
    subst h
    rw [hs] at hy
    cases hy
    rw [owner?_none_of_isFree hf] at ho
    cases ho

/-- The live domains after a free process slot is occupied: those before, and
the domain of the new process. -/
theorem mem_domains_occupy {t : ObjectTable} (ht : t.WellFormed) {i : Nat} {x : Slot}
    (hs : t.slot? .process i = some x) (hf : x.isFree = true) {y : Slot}
    (hy : y.owner?.isSome = true) {d : Domain} :
    d ∈ (t.setSlot .process i y).domains ↔
      d ∈ t.domains ∨ d = ⟨.process (t.processRef i y), y.record, some i⟩ := by
  rw [mem_domains_setSlot_process hs]
  constructor
  · rintro (⟨h, -⟩ | ⟨-, h⟩)
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl ⟨h, slot_ne_of_free ht hs hf h⟩
    · exact Or.inr ⟨hy, h⟩

/-- A sum over the live domains after a free process slot is occupied: the
domain of the new process is added. -/
theorem sum_domains_occupy {t : ObjectTable} {i : Nat} {x : Slot}
    (hs : t.slot? .process i = some x) (hf : x.isFree = true) {y : Slot}
    (hy : y.owner?.isSome = true) (g : Domain → Nat) :
    ((t.setSlot .process i y).domains.map g).sum =
      (t.domains.map g).sum + g ⟨.process (t.processRef i y), y.record, some i⟩ := by
  have := sum_domains_setSlot_process hs y g
  have hx : x.owner?.isSome = false := by rw [owner?_none_of_isFree hf]; rfl
  simp only [hx, hy, ite_true, Bool.false_eq_true, ite_false, Nat.add_zero] at this
  exact this

/-- An occupation of a free process slot keeps every owner of a live domain. -/
theorem owner_mem_occupy {t : ObjectTable} (ht : t.WellFormed) {i : Nat} {x : Slot}
    (hs : t.slot? .process i = some x) (hf : x.isFree = true) {y : Slot}
    (hy : y.owner?.isSome = true) {o : Owner} (h : o ∈ t.domains.map (·.owner)) :
    o ∈ (t.setSlot .process i y).domains.map (·.owner) := by
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h
  exact List.mem_map.2 ⟨d, (mem_domains_occupy ht hs hf hy).2 (Or.inl hd), rfl⟩

/-! ## Sums of a function of the slot numbers -/

/-- A sum over the live domains of a function of their slot numbers that
changes at an allocated process slot `k` alone. -/
theorem sum_slotElim_update {t : ObjectTable} (f g : Nat → Nat) {k : Nat} {x : Slot}
    (hfg : ∀ j, j ≠ k → f j = g j) (hs : t.slot? .process k = some x)
    (ho : x.owner?.isSome = true) :
    (t.domains.map fun d => d.slot.elim 0 f).sum + g k =
      (t.domains.map fun d => d.slot.elim 0 g).sum + f k := by
  have := sum_domains_slot_update t f g k hfg
  rw [(slot?_eq_some_iff.1 hs).2] at this
  simp only [Option.any_some, ho, ite_true] at this
  exact this

/-- A sum over the live domains of a function of their slot numbers that
changes at a free process slot alone is unchanged. -/
theorem sum_slotElim_free {t : ObjectTable} (f g : Nat → Nat) {k : Nat} {x : Slot}
    (hfg : ∀ j, j ≠ k → f j = g j) (hs : t.slot? .process k = some x) (hf : x.isFree = true) :
    (t.domains.map fun d => d.slot.elim 0 f).sum = (t.domains.map fun d => d.slot.elim 0 g).sum := by
  have := sum_domains_slot_update t f g k hfg
  have ho : x.owner?.isSome = false := by rw [owner?_none_of_isFree hf]; rfl
  rw [(slot?_eq_some_iff.1 hs).2] at this
  simp only [Option.any_some, ho, Bool.false_eq_true, ite_false, Nat.add_zero] at this
  exact this

/-- A sum over the live domains of a function of their slot numbers reads
only the slot numbers. -/
theorem sum_slotElim_congr {t t' : ObjectTable} (f : Nat → Nat)
    (h : t'.domains.map (·.slot) = t.domains.map (·.slot)) :
    (t'.domains.map fun d => d.slot.elim 0 f).sum = (t.domains.map fun d => d.slot.elim 0 f).sum := by
  have e : ∀ u : ObjectTable, (u.domains.map fun d => d.slot.elim 0 f) =
      (u.domains.map (·.slot)).map fun o => o.elim 0 f := fun u => by
    simp [List.map_map, Function.comp_def]
  rw [e, h, ← e]

/-! ## What a domain owns, and states with a new table -/

/-- What one domain owns reads the slots its owner owns, the abstract counts
of its slot and the pages of a table pool. -/
theorem owned_congr {s s' : Kernel} {d : Domain}
    (ho : ∀ p, s'.table.ownedIn p d.owner = s.table.ownedIn p d.owner)
    (hh : ∀ m, d.slot = some m → s'.heldAt m = s.heldAt m)
    (htp : s'.table.caps.tablePool = s.table.caps.tablePool) (i : Item) :
    s'.owned d i = s.owned d i := by
  rcases d with ⟨o, r, _ | m⟩
  · cases i <;> simp_all [Kernel.owned]
  · have e := hh m rfl
    cases i <;> simp_all [Kernel.owned]

/-- The abstract counts of a state whose table and audit counters are
replaced. -/
theorem heldAt_with (s : Kernel) (t : ObjectTable) (a : Audit) (m : Nat) :
    ({ s with table := t, audit := a } : Kernel).heldAt m = s.heldAt m := rfl

/-- The abstract counts after `changeHeld` of a slot that has counts. -/
theorem heldAt_changeHeld_of_lt (s : Kernel) {i : Nat} (f : Held → Held) (hi : i < s.held.length)
    (j : Nat) : (s.changeHeld i f).heldAt j = if j = i then f (s.heldAt i) else s.heldAt j := by
  rw [heldAt_changeHeld]
  by_cases hj : j = i
  · simp [hj, hi]
  · simp [hj]

end Krepi.Proofs.Objects
