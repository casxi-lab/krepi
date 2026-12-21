module

public import Krepi.Statements.Objects.Representation
public import Krepi.SpecProperties.Objects.Invariants
public import Krepi.Proofs.Objects.Refinement.AccessLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Objects.WriteSetLemmas
import Krepi.Proofs.Objects.Refinement.BufferSpecLemmas

/-!
# Objects: refinement of the entries that write the copies of a buffer

The triples of the generated functions of `ObjectTable::occupy` and
`ObjectTable::release`, which change the copies of a slot and of the counts
of its pool in a write-set buffer, each stated as the refinement of its
counterpart in the specification, so that a mutant of a callee fails the
proof of the callee alone. The triples whose buffer of the specification
appears in a premise only are plain theorems, not `@[step]`.

- Copies: `slot_copy_spec`, `counts_copy_spec` (`@[step]`: the slot or the
  counts in a copy); `copies_find?`, `copies_find?_none`, `copies_slot?`,
  `copies_counts?` (the copy of the buffer of the specification at the place
  that `position` found for a key); `copies_set_two` (two copies replaced at
  the places of their keys stand for the two updates), `copies_occupy_set`
  and `copies_release_set` (the copies that `occupy` and `release` write).
- Records and counts (`@[step]`): `table_start_spec`
  (`QuotaRecord.start`), `less_one_spec` (the truncated `- 1`),
  `table_unused_spec` (no usage of an item), `only_tables_spec`
  (`QuotaRecord.onlyTables`).
- `occupy`: `occupy_copies_spec` and `occupy_spec` (`ObjectTable.occupy`,
  the statement `ObjectTableOccupy` without its first premise).
- `release`: `release_write_spec` (the write once the checks have passed,
  `ObjectTable.releaseCopy`), `release_live_spec` (the checks on the copy of
  the slot), `release_copies_spec` and `release_spec`
  (`ObjectTable.release`, the statement `ObjectTableRelease` without its
  first premise).

The entries take `WriteSetRepr`, `WriteSet.WellFormed` and `WriteSet.Fits`
of the buffer over the table: the keys are distinct, so a copy replaced at
the place of its key is the update of that key, and the counts of a pool
tally its slots, so an increase of a count fits 64 bits.
-/
@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Objects Krepi.Spec.Objects Krepi.Statements Krepi.Statements.Objects

namespace Krepi.Proofs.Objects.Refinement

/-! ## Copies -/

@[step] theorem slot_copy_spec (c : objects.WriteCopy) :
    objects.table.slot_copy c ⦃ o => ∀ s, o = some s ↔ c = .Slot s ⦄ := by
  unfold objects.table.slot_copy
  cases c <;> simp

@[step] theorem counts_copy_spec (c : objects.WriteCopy) :
    objects.table.counts_copy c ⦃ o => ∀ n, o = some n ↔ c = .Counts n ⦄ := by
  unfold objects.table.counts_copy
  cases c <;> simp

section Copies

variable {buffer : objects.WriteSet} {B : WriteSet}

/-- The copy at the place that `position` found for a key is the copy of the
key in the buffer of the specification. -/
theorem copies_find? (hB : WriteSetRepr buffer B) {key : objects.WriteKey} {o : Option Usize}
    {a : Usize} (ho : o.map (·.val) = (keyList buffer).findIdx? (· == keyOf key))
    (h : o = some a) {wc : objects.WriteCopy} {hlt : a.val < buffer.copies.val.length}
    (hwc : wc = buffer.copies.val[a.val]) : B.find? (keyOf key) = some (copyOf wc) := by
  have hj : (keyList buffer).findIdx? (· == keyOf key) = some a.val := by
    rw [← ho, h]; rfl
  rw [(writeSetRepr_find?_some hB hj).2, List.getElem?_eq_getElem hlt, ← hwc]
  rfl

/-- A key that `position` does not find has no copy. -/
theorem copies_find?_none (hB : WriteSetRepr buffer B) {key : objects.WriteKey}
    {o : Option Usize} (ho : o.map (·.val) = (keyList buffer).findIdx? (· == keyOf key))
    (h : o = none) : B.find? (keyOf key) = none := by
  refine writeSetRepr_find?_none hB ?_
  rw [← ho, h]; rfl

/-- The slot that `slot_copy` finds in the copy at the place of the key of a
slot is the copy of that slot in the buffer of the specification. -/
theorem copies_slot? (hB : WriteSetRepr buffer B) {which : objects.Pool} {slot : U32}
    {o : Option Usize} {a : Usize}
    (ho : o.map (·.val) = (keyList buffer).findIdx? (· == keyOf (.Slot which slot)))
    (h : o = some a) {wc : objects.WriteCopy} {hlt : a.val < buffer.copies.val.length}
    (hwc : wc = buffer.copies.val[a.val]) {o3 : Option objects.Slot}
    (h3 : ∀ s, o3 = some s ↔ wc = .Slot s) :
    B.slot? (poolOf which) slot.val = o3.map slotOf := by
  have hf := copies_find? hB ho h hwc
  simp only [keyOf] at hf
  simp only [WriteSet.slot?, hf]
  cases wc with
  | Slot s => rw [(h3 s).2 rfl]; rfl
  | Counts n =>
    cases o3 with
    | none => rfl
    | some s => exact absurd ((h3 s).1 rfl) (by simp)
  | Record r =>
    cases o3 with
    | none => rfl
    | some s => exact absurd ((h3 s).1 rfl) (by simp)
  | None =>
    cases o3 with
    | none => rfl
    | some s => exact absurd ((h3 s).1 rfl) (by simp)
  | Entry e =>
    cases o3 with
    | none => rfl
    | some s => exact absurd ((h3 s).1 rfl) (by simp)

/-- The counts that `counts_copy` finds in the copy at the place of the key of
the counts of a pool are the copy of those counts in the buffer of the
specification. -/
theorem copies_counts? (hB : WriteSetRepr buffer B) {which : objects.Pool} {o : Option Usize}
    {a : Usize} (ho : o.map (·.val) = (keyList buffer).findIdx? (· == keyOf (.Counts which)))
    (h : o = some a) {wc : objects.WriteCopy} {hlt : a.val < buffer.copies.val.length}
    (hwc : wc = buffer.copies.val[a.val]) {o4 : Option objects.Counts}
    (h4 : ∀ n, o4 = some n ↔ wc = .Counts n) :
    B.counts? (poolOf which) = o4.map countsOf := by
  have hf := copies_find? hB ho h hwc
  simp only [keyOf] at hf
  simp only [WriteSet.counts?, hf]
  cases wc with
  | Counts n => rw [(h4 n).2 rfl]; rfl
  | Slot s =>
    cases o4 with
    | none => rfl
    | some n => exact absurd ((h4 n).1 rfl) (by simp)
  | Record r =>
    cases o4 with
    | none => rfl
    | some n => exact absurd ((h4 n).1 rfl) (by simp)
  | None =>
    cases o4 with
    | none => rfl
    | some n => exact absurd ((h4 n).1 rfl) (by simp)
  | Entry e =>
    cases o4 with
    | none => rfl
    | some n => exact absurd ((h4 n).1 rfl) (by simp)

/-- Two copies replaced at the places that `position` found for their keys
stand for the two updates of the buffer, the keys being distinct. -/
theorem copies_set_two (hB : WriteSetRepr buffer B) (hn : B.keys.Nodup)
    {k₁ k₂ : objects.WriteKey} {o₁ o₂ : Option Usize} {a₁ a₂ : Usize}
    (ho₁ : o₁.map (·.val) = (keyList buffer).findIdx? (· == keyOf k₁)) (h₁ : o₁ = some a₁)
    (ho₂ : o₂.map (·.val) = (keyList buffer).findIdx? (· == keyOf k₂)) (h₂ : o₂ = some a₂)
    (c₁ c₂ : objects.WriteCopy) :
    WriteSetRepr { buffer with copies := (buffer.copies.set a₁ c₁).set a₂ c₂ }
      ((B.update (keyOf k₁) (copyOf c₁)).update (keyOf k₂) (copyOf c₂)) := by
  have hj₁ : (keyList buffer).findIdx? (· == keyOf k₁) = some a₁.val := by
    rw [← ho₁, h₁]; rfl
  have hj₂ : (keyList buffer).findIdx? (· == keyOf k₂) = some a₂.val := by
    rw [← ho₂, h₂]; rfl
  have h1 := writeSetRepr_set_of_findIdx? hB hn hj₁ c₁
  have hn' : (B.update (keyOf k₁) (copyOf c₁)).keys.Nodup := by rw [keys_update]; exact hn
  exact writeSetRepr_set_of_findIdx? h1 hn' hj₂ c₂

end Copies

/-! ## Records and counts -/

@[step] theorem table_start_spec (cs tp : U64) :
    objects.table.start cs tp ⦃ r => recordOf r = QuotaRecord.start (word64 cs) (word64 tp) ⦄ := by
  unfold objects.table.start objects.NO_ITEM_USAGE
  simp only [spec_ok, buffer_start_eq, recordOf_eq, Array.make, itemQuotaOf]
  rfl

@[step] theorem less_one_spec (n : U64) :
    objects.table.less_one n ⦃ m => m.val = n.val - 1 ⦄ := by
  unfold objects.table.less_one
  step*

/-! ## `occupy` -/

/-- The copies that the success of `occupy_copies` writes stand for the two
updates of `ObjectTable.occupy`: the slot allocated with the record `R` and
the counts moved from free to allocated. -/
theorem copies_occupy_set {buffer : objects.WriteSet} {B : WriteSet} (hB : WriteSetRepr buffer B)
    (hn : B.keys.Nodup) {which : objects.Pool} {slot : U32} {o₁ o₂ : Option Usize}
    {a₁ a₂ : Usize}
    (ho₁ : o₁.map (·.val) = (keyList buffer).findIdx? (· == keyOf (.Slot which slot)))
    (h₁ : o₁ = some a₁)
    (ho₂ : o₂.map (·.val) = (keyList buffer).findIdx? (· == keyOf (.Counts which)))
    (h₂ : o₂ = some a₂) (owner : objects.ObjectOwner) (copy : objects.Slot)
    (record : objects.QuotaRecord) (counts : objects.Counts) {i₁ i₂ : U64} {R : QuotaRecord}
    (hr : recordOf record = R) (hi₁ : i₁.val = counts.free.val - 1)
    (hi₂ : i₂.val = counts.allocated.val + 1) :
    WriteSetRepr { buffer with
        copies := (buffer.copies.set a₁ (.Slot ⟨.Allocated owner, copy.generation, record⟩)).set
          a₂ (.Counts ⟨i₁, i₂, counts.retired⟩) }
      ((B.update (.slot (poolOf which) slot.val)
          (.slot ⟨.allocated (ownerOf owner), (slotOf copy).generation, R⟩)).update
        (.counts (poolOf which))
        (.counts ⟨(countsOf counts).free - 1, (countsOf counts).allocated + 1,
          (countsOf counts).retired⟩)) := by
  have h := copies_set_two hB hn ho₁ h₁ ho₂ h₂
    (.Slot ⟨.Allocated owner, copy.generation, record⟩) (.Counts ⟨i₁, i₂, counts.retired⟩)
  simp only [keyOf, copyOf, slotOf, stateOf, countsOf, hr, hi₁, hi₂] at h
  exact h

/-- `occupy_copies` on the copies of a buffer that stands for `B`, for a
table `T` of its capacities and first pool number: `ObjectTable.occupy`. -/
theorem occupy_copies_spec {T : ObjectTable} (c : objects.Capacities) (first : U64)
    (buffer : objects.WriteSet) {B : WriteSet} (pool : U64) (slot : U32)
    (owner : objects.ObjectOwner) (hcaps : T.caps = capsOf c) (hf : T.first = word64 first)
    (hB : WriteSetRepr buffer B) (hw : B.WellFormed T) (hfit : B.Fits T) :
    objects.table.occupy_copies c first buffer pool slot owner ⦃ r buffer' =>
      Writes WriteSetRepr (fun r R => refOf r = R) (errorOf · = ·) buffer r buffer'
        (T.occupy B (word64 pool) (word32 slot) (ownerOf owner)) ⦄ := by
  unfold objects.table.occupy_copies
  step*
  · -- no pool of the number
    have hp : T.poolOf? (word64 pool) = none := by
      rw [poolOf?_eq_poolNumbered, hf, ← o_post, ‹o = none›]; rfl
    rw [buffer_occupy_wrongPool hp]
    simp only [writes_err_error, errorOf, and_self]
  all_goals
    have hp : T.poolOf? (word64 pool) = some (poolOf which) := by
      rw [poolOf?_eq_poolNumbered, hf, ← o_post, ‹o = some which›]; rfl
  · -- no copy of the slot
    have hs : B.slot? (poolOf which) (word32 slot).toNat = none := by
      have h := copies_find?_none hB o1_post ‹_›
      simp only [keyOf] at h
      simp only [word32_toNat, WriteSet.slot?, h]
    rw [buffer_occupy_noSlot hp hs]
    simp only [writes_err_error, errorOf, and_self]
  · -- no copy of the counts
    have hc : B.counts? (poolOf which) = none := by
      have h := copies_find?_none hB o2_post ‹_›
      simp only [keyOf] at h
      simp only [WriteSet.counts?, h]
    rw [buffer_occupy_noCounts hp hc]
    simp only [writes_err_error, errorOf, and_self]
  · exact position_lt_copies o1_post ‹_›
  · -- the copy of the slot is not a slot
    have hs : B.slot? (poolOf which) (word32 slot).toNat = none := by
      rw [word32_toNat, copies_slot? hB o1_post ‹_› wc_post o3_post, ‹o3 = none›]; rfl
    rw [buffer_occupy_noSlot hp hs]
    simp only [writes_err_error, errorOf, and_self]
  · exact position_lt_copies o2_post ‹_›
  all_goals
    have hs : B.slot? (poolOf which) (word32 slot).toNat = some (slotOf copy) := by
      rw [word32_toNat, copies_slot? hB o1_post ‹_› wc_post o3_post, ‹o3 = some copy›]; rfl
  · -- the copy at the place of the counts holds no counts
    have hc : B.counts? (poolOf which) = none := by
      rw [copies_counts? hB o2_post ‹_› wc1_post o4_post, ‹o4 = none›]; rfl
    rw [buffer_occupy_noCounts hp hc]
    simp only [writes_err_error, errorOf, and_self]
  all_goals
    have hc : B.counts? (poolOf which) = some (countsOf counts) := by
      rw [copies_counts? hB o2_post ‹_› wc1_post o4_post, ‹o4 = some counts›]; rfl
    have hcap : T.capacity (poolOf which) = i.val := by
      rw [ObjectTable.capacity, hcaps, i_post]
  · -- the slot number at or beyond the capacity
    have hr :
        ¬ ((word32 slot).toNat < T.capacity (poolOf which) ∧ (slotOf copy).isFree = true) := by
      rw [word32_toNat, hcap]
      have : slot.val ≥ i.val := ‹slot ≥ i›
      omega
    rw [buffer_occupy_refused hp hs hc hr]
    simp only [writes_err_error, errorOf, and_self]
  · -- the slot is free: the success
    have hlt := (buffer_counts_lt hw hfit hc).2.1
    simp only [countsOf] at hlt
    have hi : (word32 slot).toNat < T.capacity (poolOf which) := by
      rw [word32_toNat, hcap]
      have : ¬ slot.val ≥ i.val := ‹¬ slot ≥ i›
      omega
    have hfree : (slotOf copy).isFree = true := by
      rw [isFree_eq_freeState, slotOf_state, ← b_post]; exact ‹b = true›
    rw [buffer_occupy_ok hp hs hc hi hfree]
    split
    all_goals step*
    · -- a process slot: the starting record
      subst a_post a1_post
      have hpw : poolOf which = .process := by
        have hb := ‹b1 = true›
        rw [b1_post] at hb
        exact of_decide_eq_true hb
      simp only [writes_ok_ok, word32_toNat]
      refine ⟨rfl, copies_occupy_set hB hw.2.1 o1_post ‹_› o2_post ‹_› owner copy record counts
        ?_ i1_post i2_post⟩
      have hx : x.val = c.capability_slots.val := by rw [x_post]; simp
      rw [hcaps, record_post]
      simp only [hpw, ↓reduceIte, capsOf, capacityRecordOf, word32_toNat]
      simp only [word64, hx]
    · -- another slot: its record
      subst a_post a1_post
      have hpw : poolOf which ≠ .process := by
        have hb : b1 = false := by simpa using ‹¬b1 = true›
        rw [b1_post] at hb
        exact of_decide_eq_false hb
      simp only [writes_ok_ok, word32_toNat]
      refine ⟨rfl, copies_occupy_set hB hw.2.1 o1_post ‹_› o2_post ‹_› owner copy copy.record
        counts ?_ i1_post i2_post⟩
      simp only [hpw, ↓reduceIte, slotOf_record]
  · -- the slot is not free
    have hr :
        ¬ ((word32 slot).toNat < T.capacity (poolOf which) ∧ (slotOf copy).isFree = true) := by
      have hb : b = false := by simpa using ‹¬b = true›
      rw [isFree_eq_freeState, slotOf_state, ← b_post, hb]
      simp
    rw [buffer_occupy_refused hp hs hc hr]
    simp only [writes_err_error, errorOf, and_self]

/-- `ObjectTable::occupy`: the statement `ObjectTableOccupy` without its
first premise. -/
theorem occupy_spec (t : objects.ObjectTable) (buffer : objects.WriteSet) {B : WriteSet}
    (pool : U64) (slot : U32) (owner : objects.ObjectOwner) (hB : WriteSetRepr buffer B)
    (hw : B.WellFormed (tableOf t)) (hfit : B.Fits (tableOf t)) :
    objects.table.ObjectTable.occupy t buffer pool slot owner ⦃ r buffer' =>
      Writes WriteSetRepr (fun r R => refOf r = R) (errorOf · = ·) buffer r buffer'
        ((tableOf t).occupy B (word64 pool) (word32 slot) (ownerOf owner)) ⦄ := by
  unfold objects.table.ObjectTable.occupy
  exact occupy_copies_spec t.capacities t.first buffer pool slot owner rfl rfl hB hw hfit

/-! ## `release` -/

/-- The copies that the success of `release_copies` writes stand for the two
updates of `ObjectTable.release`: the slot `S` with the record of 0 and the
counts `C`. -/
theorem copies_release_set {buffer : objects.WriteSet} {B : WriteSet}
    (hB : WriteSetRepr buffer B) (hn : B.keys.Nodup) {which : objects.Pool} {slot : U32}
    {o₁ o₂ : Option Usize} {a₁ a₂ : Usize}
    (ho₁ : o₁.map (·.val) = (keyList buffer).findIdx? (· == keyOf (.Slot which slot)))
    (h₁ : o₁ = some a₁)
    (ho₂ : o₂.map (·.val) = (keyList buffer).findIdx? (· == keyOf (.Counts which)))
    (h₂ : o₂ = some a₂) (ss : objects.SlotState) (g i₂ i₃ i₄ : U64) {S : Slot} {C : Counts}
    (hs : (⟨stateOf ss, word64 g, .zero⟩ : Slot) = S)
    (hc : (⟨i₂.val, i₃.val, i₄.val⟩ : Counts) = C) :
    WriteSetRepr { buffer with
        copies := (buffer.copies.set a₁ (.Slot ⟨ss, g, objects.NO_USAGE⟩)).set
          a₂ (.Counts ⟨i₂, i₃, i₄⟩) }
      ((B.update (.slot (poolOf which) slot.val) (.slot S)).update (.counts (poolOf which))
        (.counts C)) := by
  have h := copies_set_two hB hn ho₁ h₁ ho₂ h₂ (.Slot ⟨ss, g, objects.NO_USAGE⟩)
    (.Counts ⟨i₂, i₃, i₄⟩)
  simp only [keyOf, copyOf, slotOf, countsOf, recordOf_no_usage, hs, hc] at h
  exact h

@[step] theorem table_unused_spec (q : objects.ItemQuota) :
    objects.table.unused q ⦃ b => b = ((itemQuotaOf q).used == 0) ⦄ := by
  unfold objects.table.unused
  step*
  · have h0 : q.ordinary.val = 0 := by rw [‹q.ordinary = 0#u64›]; rfl
    rw [Bool.eq_iff_iff, decide_eq_true_eq, beq_iff_eq, ItemQuota.used]
    simp only [itemQuotaOf, word64_toNat, h0, Nat.zero_add]
    constructor
    · intro h; rw [h]; rfl
    · intro h; exact UScalar.eq_of_val_eq (by simpa using h)
  · have h0 : q.ordinary.val ≠ 0 := fun h =>
      ‹¬q.ordinary = 0#u64› (UScalar.eq_of_val_eq (by simpa using h))
    simp only [ItemQuota.used, itemQuotaOf, word64_toNat]
    rw [eq_comm, beq_eq_false_iff_ne]
    omega

@[step] theorem only_tables_spec (r : objects.QuotaRecord) :
    objects.table.only_tables r ⦃ b => b = (recordOf r).onlyTables ⦄ := by
  unfold objects.table.only_tables objects.ITEM_CHILD_PROCESSES objects.ITEM_ENDPOINTS
    objects.ITEM_NOTIFICATIONS objects.ITEM_CAPABILITY_SLOTS objects.ITEM_COMMITTED_PAGES
    objects.ITEM_LOADED_PAGES
  rw [buffer_onlyTables_eq, recordOf_eq]
  simp only [QuotaRecord.get, PerItem.get]
  step*

/-- The write of `release_copies` once its checks have passed: the copy of
the slot free at the next generation, or retired at the last, with the
record of 0, and the counts moved from allocated to free or to retired, as
`ObjectTable.releaseCopy` gives. -/
theorem release_write_spec {buffer : objects.WriteSet} {B : WriteSet}
    (hB : WriteSetRepr buffer B) (hn : B.keys.Nodup) {pool : objects.Pool}
    {reference : objects.ObjectRef} {o₁ o₂ : Option Usize} {a₁ a₂ : Usize}
    (ho₁ : o₁.map (·.val) = (keyList buffer).findIdx? (· == keyOf (.Slot pool reference.slot)))
    (h₁ : o₁ = some a₁)
    (ho₂ : o₂.map (·.val) = (keyList buffer).findIdx? (· == keyOf (.Counts pool)))
    (h₂ : o₂ = some a₂) (copy : objects.Slot) (counts : objects.Counts)
    (hl : (slotOf copy).liveAt (refOf reference).generation = true)
    (hd : poolOf pool ≠ .deviceDirectory)
    (ho : poolOf pool = .process → (slotOf copy).record.onlyTables = true)
    (hfree : counts.free.val < 2 ^ 32) (hretired : counts.retired.val < 2 ^ 32) :
    (do
      let o5 ← lift (Aeneas.Std.U64.checked_add copy.generation 1#u64)
      let (ss, i1, i2, i3, i4) ←
        match o5 with
        | none => do
          let i5 ← objects.table.less_one counts.allocated
          let i6 ← counts.retired + 1#u64
          ok (objects.SlotState.Retired, copy.generation, counts.free, i5, i6)
        | some next => do
          let i5 ← counts.free + 1#u64
          let i6 ← objects.table.less_one counts.allocated
          ok (objects.SlotState.Free, next, i5, i6, counts.retired)
      let a ← Aeneas.Std.Array.update buffer.copies a₁
        (objects.WriteCopy.Slot { state := ss, generation := i1, record := objects.NO_USAGE })
      let a1 ← Aeneas.Std.Array.update a a₂
        (objects.WriteCopy.Counts { free := i2, allocated := i3, retired := i4 })
      ok (core.result.Result.Ok (), { buffer with copies := a1 }) :
        Result ((core.result.Result Unit objects.ObjectError) × objects.WriteSet)) ⦃ res buffer' =>
      Writes WriteSetRepr (fun _ _ => True) (errorOf · = ·) buffer res buffer'
        (((ObjectTable.releaseCopy (poolOf pool) (refOf reference) (slotOf copy)
          (countsOf counts)).map fun x =>
            (B.update (.slot (poolOf pool) (refOf reference).slot.toNat) (.slot x.1)).update
              (.counts (poolOf pool)) (.counts x.2)).map (·, ())) ⦄ := by
  have _hlt₁ := position_lt_copies ho₁ h₁
  have _hlt₂ := position_lt_copies ho₂ h₂
  step*
  split
  · -- the last generation: the slot retired
    dsimp only at o5_post
    step*
    have hg : ¬ (slotOf copy).generation.toNat < GENERATION_MAX := by
      rw [U64.max_eq] at o5_post
      simp only [slotOf_generation, word64_toNat, GENERATION_MAX, Nat.reducePow, Nat.reduceSub]
      omega
    rw [buffer_releaseCopy_retire hl hd ho hg]
    subst a_post a1_post
    simp only [Except.map, writes_ok_ok, true_and, refOf_slot_toNat]
    exact copies_release_set hB hn ho₁ h₁ ho₂ h₂ _ _ _ _ _ rfl
      (by simp only [countsOf, Counts.mk.injEq, true_and]; exact ⟨‹_›, ‹_›⟩)
  · -- the next generation: the slot free
    dsimp only at o5_post
    obtain ⟨hmax, hnext, -⟩ := o5_post
    step*
    have hg : (slotOf copy).generation.toNat < GENERATION_MAX := by
      rw [U64.max_eq] at hmax
      simp only [slotOf_generation, word64_toNat, GENERATION_MAX, Nat.reducePow, Nat.reduceSub]
      omega
    rw [buffer_releaseCopy_free hl hd ho hg]
    subst a_post a1_post
    simp only [Except.map, writes_ok_ok, true_and, refOf_slot_toNat]
    refine copies_release_set hB hn ho₁ h₁ ho₂ h₂ _ _ _ _ _ ?_
      (by simp only [countsOf, Counts.mk.injEq, and_true]; exact ⟨‹_›, ‹_›⟩)
    simp only [stateOf, slotOf_generation, word64, hnext, UInt64.ofNat_add]
    rfl

/-- The checks of `release_copies` on the copy of the slot, in their order:
the slot live at the generation of the reference (`StaleReference`), not
the device directory and, for a process slot, a record that counts no usage
other than its page-table pages (`InvalidState`); `write` when they pass. -/
theorem release_live_spec {buffer : objects.WriteSet} (pool : objects.Pool)
    (reference : objects.ObjectRef) (copy : objects.Slot) (C : Counts)
    (g : Slot × Counts → WriteSet)
    (write : Result ((core.result.Result Unit objects.ObjectError) × objects.WriteSet))
    (hwrite : (slotOf copy).liveAt (refOf reference).generation = true →
      poolOf pool ≠ .deviceDirectory →
      (poolOf pool = .process → (slotOf copy).record.onlyTables = true) →
      write ⦃ res buffer' =>
        Writes WriteSetRepr (fun _ _ => True) (errorOf · = ·) buffer res buffer'
          (((ObjectTable.releaseCopy (poolOf pool) (refOf reference) (slotOf copy) C).map g).map
            (·, ())) ⦄) :
    (do
      let b1 ← objects.table.live_at copy reference.generation
      if b1 then
        let b2 ← objects.same_pool pool objects.Pool.DeviceDirectory
        if b2 then ok (core.result.Result.Err objects.ObjectError.InvalidState, buffer)
        else
          let b3 ← objects.same_pool pool objects.Pool.Process
          if b3 then
            let b4 ← objects.table.only_tables copy.record
            if b4 then write
            else ok (core.result.Result.Err objects.ObjectError.InvalidState, buffer)
          else write
      else ok (core.result.Result.Err objects.ObjectError.StaleReference, buffer)) ⦃ res buffer' =>
      Writes WriteSetRepr (fun _ _ => True) (errorOf · = ·) buffer res buffer'
        (((ObjectTable.releaseCopy (poolOf pool) (refOf reference) (slotOf copy) C).map g).map
          (·, ())) ⦄ := by
  step*
  · -- the device directory
    have hl : (slotOf copy).liveAt (refOf reference).generation = true := by
      rw [refOf_generation, ← b1_post]; exact ‹b1 = true›
    have hd : poolOf pool = .deviceDirectory := by
      have hb := ‹b2 = true›
      rw [b2_post] at hb
      exact of_decide_eq_true hb
    rw [buffer_releaseCopy_directory hl hd]
    simp only [Except.map, writes_err_error, errorOf, and_self]
  · rw [refOf_generation, ← b1_post]; exact ‹b1 = true›
  · have hb : b2 = false := by simpa using ‹¬b2 = true›
    rw [b2_post] at hb
    exact of_decide_eq_false hb
  · intro _
    rw [slotOf_record, ← b4_post]; exact ‹b4 = true›
  · -- a process slot whose record counts a usage
    have hl : (slotOf copy).liveAt (refOf reference).generation = true := by
      rw [refOf_generation, ← b1_post]; exact ‹b1 = true›
    have hp : poolOf pool = .process := by
      have hb := ‹b3 = true›
      rw [b3_post] at hb
      exact of_decide_eq_true hb
    have ho : (slotOf copy).record.onlyTables = false := by
      rw [slotOf_record, ← b4_post]; simpa using ‹¬b4 = true›
    rw [buffer_releaseCopy_busy hl hp ho]
    simp only [Except.map, writes_err_error, errorOf, and_self]
  · rw [refOf_generation, ← b1_post]; exact ‹b1 = true›
  · have hb : b2 = false := by simpa using ‹¬b2 = true›
    rw [b2_post] at hb
    exact of_decide_eq_false hb
  · intro h
    have hb : b3 = false := by simpa using ‹¬b3 = true›
    rw [b3_post] at hb
    exact absurd h (of_decide_eq_false hb)
  · -- the slot is not live at the generation
    have hl : (slotOf copy).liveAt (refOf reference).generation = false := by
      rw [refOf_generation, ← b1_post]; simpa using ‹¬b1 = true›
    rw [buffer_releaseCopy_stale hl]
    simp only [Except.map, writes_err_error, errorOf, and_self]

theorem release_copies_spec {T : ObjectTable} (c : objects.Capacities) (first : U64)
    (buffer : objects.WriteSet) {B : WriteSet} (reference : objects.ObjectRef)
    (kind : objects.ObjectKind) (hcaps : T.caps = capsOf c) (hf : T.first = word64 first)
    (hB : WriteSetRepr buffer B) (hw : B.WellFormed T) (hfit : B.Fits T) :
    objects.table.release_copies c first buffer reference kind ⦃ r buffer' =>
      Writes WriteSetRepr (fun _ _ => True) (errorOf · = ·) buffer r buffer'
        ((T.release B (refOf reference) (kindOf kind)).map (·, ())) ⦄ := by
  unfold objects.table.release_copies
  -- stop before the checks on the copy of the slot: `release_live_spec`
  step* 16
  · -- a kind without a pool
    have hk : (kindOf kind).pool? = none := by rw [← o_post, ‹o = none›]; rfl
    rw [buffer_release_noPool hk]
    simp only [Except.map, writes_err_error, errorOf, and_self]
  all_goals
    have hk : (kindOf kind).pool? = some (poolOf pool) := by rw [← o_post, ‹o = some pool›]; rfl
    have hnum : T.numberNat (poolOf pool) = first.val + (poolOf pool).offset := by
      rw [ObjectTable.numberNat, hf, word64_toNat]
  rotate_right
  · -- the pool number of another pool
    have hn : T.numberNat (poolOf pool) ≠ (refOf reference).pool.toNat := by
      rw [hnum, refOf_pool_toNat]
      have hb : b = false := by simpa using ‹¬b = true›
      rw [b_post] at hb
      exact of_decide_eq_false hb
    rw [buffer_release_wrongNumber hk hn]
    simp only [Except.map, writes_err_error, errorOf, and_self]
  all_goals
    have hn : T.numberNat (poolOf pool) = (refOf reference).pool.toNat := by
      rw [hnum, refOf_pool_toNat]
      have hb := ‹b = true›
      rw [b_post] at hb
      exact of_decide_eq_true hb
    have hcap : T.capacity (poolOf pool) = i.val := by
      rw [ObjectTable.capacity, hcaps, i_post]
  · -- the slot number at or beyond the capacity
    have h : T.capacity (poolOf pool) ≤ (refOf reference).slot.toNat := by
      rw [hcap, refOf_slot_toNat]
      have : reference.slot.val ≥ i.val := ‹reference.slot ≥ i›
      omega
    rw [buffer_release_beyond hk hn h]
    simp only [Except.map, writes_err_error, errorOf, and_self]
  all_goals
    have hlt : (refOf reference).slot.toNat < T.capacity (poolOf pool) := by
      rw [hcap, refOf_slot_toNat]
      have : ¬ reference.slot.val ≥ i.val := ‹¬ reference.slot ≥ i›
      omega
  · -- no copy of the slot
    have hs : B.slot? (poolOf pool) (refOf reference).slot.toNat = none := by
      have h := copies_find?_none hB o1_post ‹_›
      simp only [keyOf] at h
      simp only [refOf_slot_toNat, WriteSet.slot?, h]
    rw [buffer_release_noSlot hk hn hlt hs]
    simp only [Except.map, writes_err_error, errorOf, and_self]
  · -- no copy of the counts
    have hc : B.counts? (poolOf pool) = none := by
      have h := copies_find?_none hB o2_post ‹_›
      simp only [keyOf] at h
      simp only [WriteSet.counts?, h]
    rw [buffer_release_noCounts hk hn hlt hc]
    simp only [Except.map, writes_err_error, errorOf, and_self]
  · exact position_lt_copies o1_post ‹_›
  · -- the copy of the slot is not a slot
    have hs : B.slot? (poolOf pool) (refOf reference).slot.toNat = none := by
      rw [refOf_slot_toNat, copies_slot? hB o1_post ‹_› wc_post o3_post, ‹o3 = none›]; rfl
    rw [buffer_release_noSlot hk hn hlt hs]
    simp only [Except.map, writes_err_error, errorOf, and_self]
  · exact position_lt_copies o2_post ‹_›
  all_goals
    have hs : B.slot? (poolOf pool) (refOf reference).slot.toNat = some (slotOf copy) := by
      rw [refOf_slot_toNat, copies_slot? hB o1_post ‹_› wc_post o3_post, ‹o3 = some copy›]; rfl
  · -- the copy at the place of the counts holds no counts
    have hc : B.counts? (poolOf pool) = none := by
      rw [copies_counts? hB o2_post ‹_› wc1_post o4_post, ‹o4 = none›]; rfl
    step*
    rw [buffer_release_noCounts hk hn hlt hc]
    simp only [Except.map, writes_err_error, errorOf, and_self]
  · -- both copies: the checks on the copy of the slot
    have hc : B.counts? (poolOf pool) = some (countsOf counts) := by
      rw [copies_counts? hB o2_post ‹_› wc1_post o4_post, ‹o4 = some counts›]; rfl
    have hlt' := buffer_counts_lt hw hfit hc
    simp only [countsOf] at hlt'
    rw [buffer_release_copy hk hn hlt hs hc]
    exact release_live_spec pool reference copy (countsOf counts) _ _ fun hl hd ho =>
      release_write_spec hB hw.2.1 o1_post ‹_› o2_post ‹_› copy counts hl hd ho hlt'.1 hlt'.2.2

/-- `ObjectTable::release`: the statement `ObjectTableRelease` without its
first premise. -/
theorem release_spec (t : objects.ObjectTable) (buffer : objects.WriteSet) {B : WriteSet}
    (reference : objects.ObjectRef) (kind : objects.ObjectKind) (hB : WriteSetRepr buffer B)
    (hw : B.WellFormed (tableOf t)) (hfit : B.Fits (tableOf t)) :
    objects.table.ObjectTable.release t buffer reference kind ⦃ r buffer' =>
      Writes WriteSetRepr (fun _ _ => True) (errorOf · = ·) buffer r buffer'
        (((tableOf t).release B (refOf reference) (kindOf kind)).map (·, ())) ⦄ := by
  unfold objects.table.ObjectTable.release
  exact release_copies_spec t.capacities t.first buffer reference kind rfl rfl hB hw hfit

end Krepi.Proofs.Objects.Refinement
