module

public import Krepi.SpecProperties.Objects.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Objects.TableLemmas
import Krepi.Proofs.Objects.WriteSetLemmas

/-!
# Objects: lemmas of the entries on the copies of a buffer

Facts of the specification of the `objects` component that the refinement
proofs of `ObjectTable::occupy`, `ObjectTable::release` and
`WriteSet::stage` need, for general tables and buffers. The module imports
no generated definitions and no refinement statement, so it is built once
and not again for every mutant of the code.

- The counts that a buffer copies: `buffer_counts_lt`, each count of the
  copy of the counts of a pool in a well-formed buffer whose copies fit the
  table is below $2^{32}$, since the counts tally the slots of the pool.
- Quota records: `buffer_start_eq` (the starting record of a process as its
  seven items), `buffer_onlyTables_eq` (the test of the release of a process
  slot as six tests of usages).
- `ObjectTable.occupy` by its outcome: `buffer_occupy_wrongPool`,
  `buffer_occupy_noSlot`, `buffer_occupy_noCounts`,
  `buffer_occupy_refused` and `buffer_occupy_ok`.
- `ObjectTable.release` by its outcome: `buffer_release_noPool`,
  `buffer_release_wrongNumber`, `buffer_release_beyond`,
  `buffer_release_noSlot`, `buffer_release_noCounts` and
  `buffer_release_copy` (the release of the two copies); `releaseCopy` by
  its outcome: `buffer_releaseCopy_stale`, `buffer_releaseCopy_directory`,
  `buffer_releaseCopy_busy`, `buffer_releaseCopy_free` and
  `buffer_releaseCopy_retire`.
-/

@[expose] public section

open Krepi.Spec.Objects

namespace Krepi.Proofs.Objects.Refinement

/-! ## The counts that a buffer copies -/

/-- The copy of the counts of a pool in a well-formed buffer whose copies fit
the table: its counts tally the slots of the pool in the table that the
copies give, so each is at most the capacity, below $2^{32}$. -/
theorem buffer_counts_lt {T : ObjectTable} {B : WriteSet} (hw : B.WellFormed T)
    (hf : B.Fits T) {p : Pool} {c : Counts} (h : B.counts? p = some c) :
    c.free < 2 ^ 32 ∧ c.allocated < 2 ^ 32 ∧ c.retired < 2 ^ 32 := by
  have hi := item_result hw (ws_counts?_eq_some.1 h)
  simp only [ObjectTable.item, ObjectTable.counts, Copy.counts.injEq] at hi
  have ht := wf_counts hf p
  have hl := wf_slots_length hf p
  have hcap := capacity_lt (B.result T) p
  rw [ObjectTable.counts, hi] at ht
  subst ht
  simp only [Counts.tally]
  have h1 := List.countP_le_length (p := fun s : Slot => s.isFree)
    (l := ((B.result T).pools.get p).slots)
  have h2 := List.countP_le_length (p := fun s : Slot => s.owner?.isSome)
    (l := ((B.result T).pools.get p).slots)
  have h3 := List.countP_le_length (p := fun s : Slot => s.isRetired)
    (l := ((B.result T).pools.get p).slots)
  omega

/-! ## Quota records -/

/-- The starting record of a process as its seven items. -/
theorem buffer_start_eq (cs tp : UInt64) :
    QuotaRecord.start cs tp =
      ⟨⟨.zero, .zero, .zero, ⟨cs, 0, 0⟩, .zero, .zero, ⟨tp, tp, 0⟩⟩⟩ := rfl

/-- The test of the release of a process slot: no usage of the six items
other than the page-table pages. -/
theorem buffer_onlyTables_eq (r : QuotaRecord) :
    r.onlyTables =
      ((r.get .childProcesses).used == 0 && (r.get .endpoints).used == 0 &&
        (r.get .notifications).used == 0 && (r.get .capabilitySlots).used == 0 &&
        (r.get .committedPages).used == 0 && (r.get .loadedPages).used == 0) := by
  have h0 : (Item.childProcesses == Item.pageTables) = false := by decide
  have h1 : (Item.endpoints == Item.pageTables) = false := by decide
  have h2 : (Item.notifications == Item.pageTables) = false := by decide
  have h3 : (Item.capabilitySlots == Item.pageTables) = false := by decide
  have h4 : (Item.committedPages == Item.pageTables) = false := by decide
  have h5 : (Item.loadedPages == Item.pageTables) = false := by decide
  have h6 : (Item.pageTables == Item.pageTables) = true := by decide
  simp only [QuotaRecord.onlyTables, Item.all, List.all_cons, List.all_nil, h0, h1, h2, h3, h4,
    h5, h6, Bool.false_or, Bool.true_or, Bool.and_true, Bool.and_assoc]

/-! ## `ObjectTable.occupy` by its outcome -/

section Occupy

variable {T : ObjectTable} {B : WriteSet} {n : UInt64} {i : UInt32} {o : Owner} {p : Pool}

theorem buffer_occupy_wrongPool (hp : T.poolOf? n = none) :
    T.occupy B n i o = .error .wrongPool := by
  simp only [ObjectTable.occupy, hp]

theorem buffer_occupy_noSlot (hp : T.poolOf? n = some p) (hs : B.slot? p i.toNat = none) :
    T.occupy B n i o = .error .invalidState := by
  simp only [ObjectTable.occupy, hp, hs]

theorem buffer_occupy_noCounts (hp : T.poolOf? n = some p) (hc : B.counts? p = none) :
    T.occupy B n i o = .error .invalidState := by
  simp only [ObjectTable.occupy, hp, hc]
  cases B.slot? p i.toNat <;> rfl

/-- A slot beyond the capacity of its pool, or a slot that is not free. -/
theorem buffer_occupy_refused {s : Slot} {c : Counts} (hp : T.poolOf? n = some p)
    (hs : B.slot? p i.toNat = some s) (hc : B.counts? p = some c)
    (hr : ¬ (i.toNat < T.capacity p ∧ s.isFree = true)) :
    T.occupy B n i o = .error .invalidState := by
  have h : (!(decide (i.toNat < T.capacity p) && s.isFree)) = true := by
    by_cases h1 : i.toNat < T.capacity p
    · have h2 : s.isFree = false := by simpa [h1] using hr
      simp [h1, h2]
    · simp [h1]
  simp only [ObjectTable.occupy, hp, hs, hc, ObjectTable.occupyCopy, h, ↓reduceIte]
  rfl

/-- The success: the copy of the slot allocated, its counts moved, and the
reference of the new object, whose pool number is `n`. -/
theorem buffer_occupy_ok {s : Slot} {c : Counts} (hp : T.poolOf? n = some p)
    (hs : B.slot? p i.toNat = some s) (hc : B.counts? p = some c)
    (hi : i.toNat < T.capacity p) (hfree : s.isFree = true) :
    T.occupy B n i o =
      .ok (((B.update (.slot p i.toNat) (.slot ⟨.allocated o, s.generation,
          if p = .process then
            QuotaRecord.start (UInt64.ofNat T.caps.record.capabilitySlots.toNat) T.caps.tablePool
          else s.record⟩)).update (.counts p)
          (.counts { c with free := c.free - 1, allocated := c.allocated + 1 })),
        ⟨n, i, s.generation⟩) := by
  have hn : T.number p = n := by
    rw [ObjectTable.number, poolOf?_eq_some_iff.1 hp, UInt64.ofNat_toNat]
  have h : (!(decide (i.toNat < T.capacity p) && s.isFree)) = false := by
    simp [hi, hfree]
  simp only [ObjectTable.occupy, hp, hs, hc, ObjectTable.occupyCopy, h, Bool.false_eq_true,
    ↓reduceIte, hn, UInt32.ofNat_toNat]
  rfl

end Occupy

/-! ## `ObjectTable.release` by its outcome -/

section Release

variable {T : ObjectTable} {B : WriteSet} {r : ObjectRef} {k : Kind} {p : Pool}

theorem buffer_release_noPool (hk : k.pool? = none) : T.release B r k = .error .wrongPool := by
  simp only [ObjectTable.release, hk]

theorem buffer_release_wrongNumber (hk : k.pool? = some p) (hn : T.numberNat p ≠ r.pool.toNat) :
    T.release B r k = .error .wrongPool := by
  simp only [ObjectTable.release, hk, hn, ne_eq, not_false_eq_true, ↓reduceIte]

theorem buffer_release_beyond (hk : k.pool? = some p) (hn : T.numberNat p = r.pool.toNat)
    (hcap : T.capacity p ≤ r.slot.toNat) : T.release B r k = .error .staleReference := by
  simp only [ObjectTable.release, hk, hn, ne_eq, not_true_eq_false, ↓reduceIte, hcap]

theorem buffer_release_noSlot (hk : k.pool? = some p) (hn : T.numberNat p = r.pool.toNat)
    (hcap : r.slot.toNat < T.capacity p) (hs : B.slot? p r.slot.toNat = none) :
    T.release B r k = .error .invalidState := by
  simp only [ObjectTable.release, hk, hn, ne_eq, not_true_eq_false, ↓reduceIte,
    Nat.not_le.2 hcap, hs]

theorem buffer_release_noCounts (hk : k.pool? = some p) (hn : T.numberNat p = r.pool.toNat)
    (hcap : r.slot.toNat < T.capacity p) (hc : B.counts? p = none) :
    T.release B r k = .error .invalidState := by
  simp only [ObjectTable.release, hk, hn, ne_eq, not_true_eq_false, ↓reduceIte,
    Nat.not_le.2 hcap, hc]
  cases B.slot? p r.slot.toNat <;> rfl

/-- The release of the two copies, once the pool number and the slot number
have passed and the buffer holds both copies. -/
theorem buffer_release_copy {s : Slot} {c : Counts} (hk : k.pool? = some p)
    (hn : T.numberNat p = r.pool.toNat) (hcap : r.slot.toNat < T.capacity p)
    (hs : B.slot? p r.slot.toNat = some s) (hc : B.counts? p = some c) :
    T.release B r k = (ObjectTable.releaseCopy p r s c).map fun x =>
      (B.update (.slot p r.slot.toNat) (.slot x.1)).update (.counts p) (.counts x.2) := by
  simp only [ObjectTable.release, hk, hn, ne_eq, not_true_eq_false, ↓reduceIte,
    Nat.not_le.2 hcap, hs, hc]
  cases ObjectTable.releaseCopy p r s c <;> rfl

variable {s : Slot} {c : Counts}

theorem buffer_releaseCopy_stale (hl : s.liveAt r.generation = false) :
    ObjectTable.releaseCopy p r s c = .error .staleReference := by
  simp only [ObjectTable.releaseCopy, hl, Bool.not_false, ↓reduceIte]

theorem buffer_releaseCopy_directory (hl : s.liveAt r.generation = true)
    (hp : p = .deviceDirectory) : ObjectTable.releaseCopy p r s c = .error .invalidState := by
  simp only [ObjectTable.releaseCopy, hl, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hp]

theorem buffer_releaseCopy_busy (hl : s.liveAt r.generation = true) (hp : p = .process)
    (ho : s.record.onlyTables = false) :
    ObjectTable.releaseCopy p r s c = .error .invalidState := by
  subst hp
  simp only [ObjectTable.releaseCopy, hl, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ho,
    reduceCtorEq, decide_true, Bool.not_false, Bool.and_self]

theorem buffer_releaseCopy_free (hl : s.liveAt r.generation = true) (hd : p ≠ .deviceDirectory)
    (ho : p = .process → s.record.onlyTables = true) (hg : s.generation.toNat < GENERATION_MAX) :
    ObjectTable.releaseCopy p r s c =
      .ok (⟨.free, s.generation + 1, .zero⟩,
        { c with allocated := c.allocated - 1, free := c.free + 1 }) := by
  have hb : (decide (p = .process) && !s.record.onlyTables) = false := by
    by_cases hp : p = .process <;> simp [hp, ho]
  simp only [ObjectTable.releaseCopy, hl, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hd, hb,
    hg]

theorem buffer_releaseCopy_retire (hl : s.liveAt r.generation = true) (hd : p ≠ .deviceDirectory)
    (ho : p = .process → s.record.onlyTables = true) (hg : ¬ s.generation.toNat < GENERATION_MAX) :
    ObjectTable.releaseCopy p r s c =
      .ok (⟨.retired, s.generation, .zero⟩,
        { c with allocated := c.allocated - 1, retired := c.retired + 1 }) := by
  have hb : (decide (p = .process) && !s.record.onlyTables) = false := by
    by_cases hp : p = .process <;> simp [hp, ho]
  simp only [ObjectTable.releaseCopy, hl, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hd, hb,
    hg]

end Release

end Krepi.Proofs.Objects.Refinement
