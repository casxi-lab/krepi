module

public import Krepi.Statements.Objects.Capacities
public import Krepi.Proofs.Objects.Refinement.CapacitiesSpecLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Objects: refinement of the capacity record

The triples of the generated functions of `objects::capacities` and of
`objects::validate_capacities`, each a `@[step]` lemma, so that the proof of
a caller steps over the call with the triple of the callee and a mutant of a
callee fails the proof of the callee alone. None needs the premise
`Usize64`.

- Machine values: `caps_u32_size` (the size of a 32-bit value),
  `caps_byte_toNat`, `caps_word32_toNat`,
  `caps_word64_toNat`, `caps_word64_cast` (the word of a 32-bit value cast to
  64 bits), `caps_getElem?` and `caps_getD_byte` (a byte that a slice read
  returns, as the specification reads it), `caps_checked_add` and
  `caps_mul_post` (a checked sum and the post of a checked product as
  `capsFit`), `caps_cast_mul_le` (the product of two 32-bit values fits 64
  bits).
- Constants of the code: `caps_page_size_eq`, `caps_record_bytes_eq`,
  `caps_max_capability_slots_eq`, `caps_max_regions_eq`, the item sizes
  `caps_process_slot_bytes_eq` to `caps_write_set_bytes_eq`, and `sizes_eq`,
  the sizes of the specification as numbers.
- Facts of the capacities of the code: `capsOf_valid` (checks 2 to 4 as one
  condition on the fields), `caps_check5` (check 5 on the numbers of the
  code), `caps_validated_lt` (the pages of the eight allocations of
  capacities that `validate_capacities` gave fit 64 bits), and
  `ownerIds_valid` (the eight owner identities are nonzero and distinct).
- Triples: `capacities_le32_spec` (`le32` of the specification),
  `capacities_decode_spec` (`Record.decode`), `capacities_valid_spec`
  (`Capacities.valid`, checks 2 to 4, for any capacities),
  `capacities_pages_of_spec` and `capacities_pages_or_all_spec` (`pagesOf`
  with pages of 4096 bytes, for an item below `2 ^ 16` bytes),
  `capacities_add_spec`, `capacities_add_pages_spec`,
  `capacities_required_pages_spec` (the sum of check 5, or none when it
  leaves 64 bits), `validate_capacities_spec` (the statement
  `ValidateCapacities` without its premise), `capacities_allocations_spec`
  (`Capacities.allocations`, for capacities that `validate_capacities`
  gave), `capacities_ordinary_spec` (the capacity less the reserve, 0 below
  it) and `capacities_root_limits_spec` (`Capacities.rootLimits`).
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Objects Krepi.Spec.Objects Krepi.Statements Krepi.Statements.Objects

namespace Krepi.Proofs.Objects.Refinement

/-! ## Machine values -/

@[simp] theorem caps_byte_toNat (x : U8) : (byte x).toNat = x.val := by
  simp only [byte, UInt8.toNat_ofNat']
  exact Nat.mod_eq_of_lt x.hmax

@[simp] theorem caps_word32_toNat (x : U32) : (word32 x).toNat = x.val := by
  simp only [word32, UInt32.toNat_ofNat']
  exact Nat.mod_eq_of_lt x.hmax

@[simp] theorem caps_word64_toNat (x : U64) : (word64 x).toNat = x.val := by
  simp only [word64, UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt x.hmax

theorem caps_word64_cast (x : U32) : word64 (UScalar.cast .U64 x) = UInt64.ofNat x.val := by
  rw [word64, U32.cast_U64_val_eq]

theorem caps_u32_size : U32.size = 2 ^ 32 := by rw [U32.size, U32.numBits]; rfl

/-- The byte that a read of a slice at an index returns. -/
theorem caps_getElem? {l : List U8} {k : Nat} {h : k < l.length} {x : U8} (hx : x = l[k]) :
    l[k]? = some x := by
  rw [hx, List.getElem?_eq_getElem h]

/-- A byte of the slice as the specification reads it from the bytes of the
slice. -/
theorem caps_getD_byte {l : List U8} {j : Nat} {x : U8} (h : l[j]? = some x) :
    ((l.map byte).getD j 0).toNat = x.val := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, h]
  simp

/-- A checked sum of the code is the sum when it fits 64 bits, none
otherwise. -/
theorem caps_checked_add (a b : U64) :
    (U64.checked_add a b).map (·.val) = capsFit (a.val + b.val) := by
  have h := U64.checked_add_bv_spec a b
  rw [U64.max_eq] at h
  cases hc : U64.checked_add a b with
  | none => rw [hc] at h; rw [Option.map_none, capsFit_of_le (by omega)]
  | some z => rw [hc] at h; rw [Option.map_some, capsFit_of_lt (by omega), h.2.1]

/-- The postcondition that a step over a checked product gives, as
`capsFit`. -/
theorem caps_mul_post {o : Option U64} {a b : U64}
    (h : match o with
      | some z => a.val * b.val ≤ U64.max ∧ z.val = a.val * b.val ∧ z.bv = a.bv * b.bv
      | none => U64.max < a.val * b.val) :
    o.map (·.val) = capsFit (a.val * b.val) := by
  rw [U64.max_eq] at h
  cases o with
  | none => rw [Option.map_none, capsFit_of_le (by omega)]
  | some z => rw [Option.map_some, capsFit_of_lt (by omega), h.2.1]

/-- The product of two 32-bit values cast to 64 bits fits 64 bits. -/
theorem caps_cast_mul_le (a b : U32) :
    (UScalar.cast .U64 a).val * (UScalar.cast .U64 b).val ≤ U64.max := by
  rw [U32.cast_U64_val_eq, U32.cast_U64_val_eq, U64.max_eq]
  have ha : a.val ≤ 2 ^ 32 - 1 := Nat.le_sub_one_of_lt a.hmax
  have hb : b.val ≤ 2 ^ 32 - 1 := Nat.le_sub_one_of_lt b.hmax
  exact Nat.le_trans (Nat.mul_le_mul ha hb) (by decide)

/-! ## Constants of the code -/

theorem caps_page_size_eq : objects.PAGE_SIZE = 4096#u64 := by
  unfold objects.PAGE_SIZE; rfl

theorem caps_record_bytes_eq : objects.RECORD_BYTES = 48#usize := by
  unfold objects.RECORD_BYTES; rfl

theorem caps_max_capability_slots_eq : objects.MAX_CAPABILITY_SLOTS = 65536#u32 := by
  unfold objects.MAX_CAPABILITY_SLOTS; rfl

theorem caps_max_regions_eq : objects.MAX_REGIONS = 256#u32 := by
  unfold objects.MAX_REGIONS; rfl

theorem caps_process_slot_bytes_eq : objects.PROCESS_SLOT_BYTES = 224#u64 := by
  unfold objects.PROCESS_SLOT_BYTES; rfl

theorem caps_thread_slot_bytes_eq : objects.THREAD_SLOT_BYTES = 56#u64 := by
  unfold objects.THREAD_SLOT_BYTES; rfl

theorem caps_endpoint_slot_bytes_eq : objects.ENDPOINT_SLOT_BYTES = 56#u64 := by
  unfold objects.ENDPOINT_SLOT_BYTES; rfl

theorem caps_notification_slot_bytes_eq : objects.NOTIFICATION_SLOT_BYTES = 56#u64 := by
  unfold objects.NOTIFICATION_SLOT_BYTES; rfl

theorem caps_device_grant_slot_bytes_eq : objects.DEVICE_GRANT_SLOT_BYTES = 56#u64 := by
  unfold objects.DEVICE_GRANT_SLOT_BYTES; rfl

theorem caps_capability_entry_bytes_eq : objects.CAPABILITY_ENTRY_BYTES = 736#u64 := by
  unfold objects.CAPABILITY_ENTRY_BYTES; rfl

theorem caps_region_row_bytes_eq : objects.REGION_ROW_BYTES = 64#u64 := by
  unfold objects.REGION_ROW_BYTES; rfl

theorem caps_write_set_bytes_eq : objects.WRITE_SET_BYTES = 48648#u64 := by
  unfold objects.WRITE_SET_BYTES; rfl

/-- The sizes of the specification are the numbers of the constants of the
code. -/
theorem sizes_eq : sizes = ⟨224, 56, 56, 56, 56, 736, 64, 48648, 4096⟩ := by
  simp only [sizes, caps_process_slot_bytes_eq, caps_thread_slot_bytes_eq,
    caps_endpoint_slot_bytes_eq, caps_notification_slot_bytes_eq,
    caps_device_grant_slot_bytes_eq, caps_capability_entry_bytes_eq, caps_region_row_bytes_eq,
    caps_write_set_bytes_eq, caps_page_size_eq]
  rfl

/-! ## The capacities of the code -/

/-- Checks 2 to 4 of the capacities of the code as one condition on their
fields. -/
theorem capsOf_valid (c : objects.Capacities) :
    (capsOf c).valid = (decide (1 ≤ c.processes.val ∧ 1 ≤ c.threads.val ∧ 1 ≤ c.endpoints.val ∧
      1 ≤ c.notifications.val ∧ 1 ≤ c.device_grants.val ∧ 1 ≤ c.capability_slots.val ∧
      1 ≤ c.vm_regions.val ∧ c.capability_slots.val ≤ 65536 ∧ c.vm_regions.val ≤ 256 ∧
      c.processes.val ≤ c.threads.val ∧ c.reserved_processes.val ≤ c.processes.val ∧
      c.reserved_threads.val ≤ c.threads.val ∧ c.reserved_endpoints.val ≤ c.endpoints.val ∧
      c.reserved_notifications.val ≤ c.notifications.val ∧
      c.reserved_device_grants.val ≤ c.device_grants.val)) := by
  simp only [capsOf, Capacities.valid, Record.check2, Record.check3, Record.check4,
    capacityRecordOf, caps_word32_toNat, MAX_CAPABILITY_SLOTS, MAX_REGIONS, Bool.decide_and,
    Bool.and_assoc]

/-- Check 5 of the capacities of the code on the numbers of the code. -/
theorem caps_check5 (c : objects.Capacities) (free others : U64) :
    (capsOf c).check5 sizes (word64 free) (word64 others) =
      decide ((capsOf c).storagePages sizes + c.table_pool.val * c.processes.val + others.val ≤
        free.val) := by
  unfold Capacities.check5
  rw [show (capsOf c).tablePool = word64 c.table_pool from rfl,
    show (capsOf c).record.processes = word32 c.processes from rfl, caps_word64_toNat,
    caps_word32_toNat, caps_word64_toNat, caps_word64_toNat]

/-- The pages of the eight allocations of capacities that
`validate_capacities` gave fit 64 bits. -/
theorem caps_validated_lt {c : objects.Capacities} (h : Validated c) :
    (capsOf c).storagePages sizes < 2 ^ 64 := by
  obtain ⟨bytes, free, others, hv⟩ := h
  have h5 := validateCapacities_check5 hv
  have hf := free.toNat_lt
  omega

/-- The eight owner identities of the code are nonzero and distinct. -/
theorem ownerIds_valid : ownerIds.Valid := by decide +kernel

/-! ## Decoding the record -/

/-- `le32(bytes, at)`: the little-endian 32-bit value of `le32`, for four
bytes at `at` that lie in the slice. -/
@[step] theorem capacities_le32_spec (bytes : Slice U8) (off : Usize)
    (h : off.val + 4 ≤ bytes.length) :
    objects.capacities.le32 bytes off ⦃ v => word32 v = le32 (bytes.val.map byte) off.val ⦄ := by
  unfold objects.capacities.le32
  step*
  have g0 := caps_getElem? i_post
  have g1 := caps_getElem? i3_post
  have g2 := caps_getElem? i8_post
  have g3 := caps_getElem? i13_post
  rw [i2_post] at g1
  rw [i7_post] at g2
  rw [i12_post] at g3
  rw [le32, ← UInt32.toNat_inj, caps_word32_toNat, UInt32.toNat_ofNat', caps_getD_byte g0,
    caps_getD_byte g1, caps_getD_byte g2, caps_getD_byte g3]
  have b0 : i.val < 2 ^ 8 := i.hmax
  have b1 : i3.val < 2 ^ 8 := i3.hmax
  have b2 : i8.val < 2 ^ 8 := i8.hmax
  have b3 : i13.val < 2 ^ 8 := i13.hmax
  have e5 : i5.val = i3.val * 2 ^ 8 := by
    rw [i5_post, i4_post, U8.cast_U32_val_eq, Nat.shiftLeft_eq, caps_u32_size]
    exact Nat.mod_eq_of_lt (by omega)
  have e6 : i6.val = i3.val * 2 ^ 8 + i.val := by
    rw [i6_post, UScalar.val_or, e5, i1_post, U8.cast_U32_val_eq, caps_or_add 8 b0]
  have e10 : i10.val = i8.val * 2 ^ 16 := by
    rw [i10_post, i9_post, U8.cast_U32_val_eq, Nat.shiftLeft_eq, caps_u32_size]
    exact Nat.mod_eq_of_lt (by omega)
  have e11 : i11.val = i8.val * 2 ^ 16 + (i3.val * 2 ^ 8 + i.val) := by
    rw [i11_post, UScalar.val_or, e6, e10, caps_or_add 16 (by omega)]
  have e15 : i15.val = i13.val * 2 ^ 24 := by
    rw [i15_post, i14_post, U8.cast_U32_val_eq, Nat.shiftLeft_eq, caps_u32_size]
    exact Nat.mod_eq_of_lt (by omega)
  rw [UScalar.val_or, e11, e15, caps_or_add 24 (by omega)]
  omega

/-- `decode(bytes, table_pool, cpus)`: the object part of `Record.decode` of
the bytes of a record of at least 48 bytes, with the pages of one table pool
and the number of CPUs. -/
@[step] theorem capacities_decode_spec (bytes : Slice U8) (tablePool cpus : U64)
    (h : 48 ≤ bytes.length) :
    objects.capacities.decode bytes tablePool cpus ⦃ c =>
      Record.decode (bytes.val.map byte) = some (capacityRecordOf c) ∧ c.table_pool = tablePool ∧
        c.cpus = cpus ⦄ := by
  unfold objects.capacities.decode
  step*
  have hl : ¬(bytes.val.map byte).length < RECORD_BYTES := by
    rw [List.length_map, RECORD_BYTES]; exact Nat.not_lt.mpr h
  simp only [Record.decode, hl, ↓reduceIte, capacityRecordOf, i_post, i1_post, i2_post, i3_post,
    i4_post, i5_post, i6_post, i7_post, i8_post, i9_post, i10_post, i11_post]

/-! ## Checks 2 to 4 -/

/-- `Capacities::valid()`: checks 2 to 4 of `Capacities.valid`, for any
capacities. -/
@[step] theorem capacities_valid_spec (c : objects.Capacities) :
    objects.capacities.Capacities.valid c ⦃ b => b = (capsOf c).valid ⦄ := by
  unfold objects.capacities.Capacities.valid
  rw [capsOf_valid, caps_max_capability_slots_eq, caps_max_regions_eq]
  step*
  rw [decide_eq_decide]; scalar_tac

/-! ## Pages -/

/-- `pages_of(items, bytes)`: the pages of `items` items of `bytes` bytes,
rounded up to pages of 4096 bytes, or none when they do not fit 64 bits, for
an item below `2 ^ 16` bytes. -/
@[step] theorem capacities_pages_of_spec (items bytes : U64) (hb : bytes.val < 2 ^ 16) :
    objects.capacities.pages_of items bytes ⦃ o =>
      o.map (·.val) = capsFit (pagesOf 4096 items.val bytes.val) ⦄ := by
  unfold objects.capacities.pages_of
  rw [caps_page_size_eq]
  step*
  have hP := pagesOf_split items.val bytes.val
  rw [← i_post, ← rest_post, ← i1_post, ← i2_post] at hP
  split
  · have hz : i2.val = 0 := by rw [‹i2 = 0#u64›]; rfl
    simp only [hz, ↓reduceIte] at hP
    step*
    · simp only [‹o = none›, U64.max_eq] at o_post
      rw [Option.map_none, capsFit_of_le (by rw [hP, ← i4_post]; omega)]
    · simp only [‹o = some whole›] at o_post
      rw [caps_checked_add, hP, o_post.2.1, rest_pages_post, i4_post]
  · have hz : ¬i2.val = 0 := fun h => ‹¬i2 = 0#u64› (UScalar.eq_of_val_eq h)
    simp only [hz, ↓reduceIte] at hP
    step*
    · simp only [‹o = none›, U64.max_eq] at o_post
      rw [Option.map_none, capsFit_of_le (by rw [hP, ← i4_post]; omega)]
    · simp only [‹o = some whole›] at o_post
      rw [caps_checked_add, hP, o_post.2.1, rest_pages_post, i4_post]

/-- `pages_or_all(items, bytes)`: the pages of `pages_of`, or `2 ^ 64 - 1`
when they do not fit 64 bits. -/
@[step] theorem capacities_pages_or_all_spec (items bytes : U64) (hb : bytes.val < 2 ^ 16) :
    objects.capacities.pages_or_all items bytes ⦃ v =>
      v.val = min (pagesOf 4096 items.val bytes.val) (2 ^ 64 - 1) ⦄ := by
  unfold objects.capacities.pages_or_all
  step*
  · simp only [‹o = none›, Option.map_none] at o_post
    have h := capsFit_eq_none.mp o_post.symm
    show core.num.U64.MAX.val = _
    rw [show core.num.U64.MAX.val = 2 ^ 64 - 1 from rfl]
    omega
  · simp only [‹o = some pages›, Option.map_some] at o_post
    have h := capsFit_eq_some.mp o_post.symm
    omega

/-- `add(pages, more)`: a checked sum of pages plus `more`. -/
@[step] theorem capacities_add_spec (pages : Option U64) (more : U64) :
    objects.capacities.add pages more ⦃ o =>
      ∀ n, pages.map (·.val) = capsFit n → o.map (·.val) = capsFit (n + more.val) ⦄ := by
  unfold objects.capacities.add
  step*
  · intro n h
    rw [Option.map_none, eq_comm, capsFit_eq_none] at h ⊢
    omega
  · intro n h
    rw [Option.map_some, eq_comm, capsFit_eq_some] at h
    rw [caps_checked_add, h.2]

/-- `add_pages(total, pages)`: the checked sum of two checked sums of
pages. -/
@[step] theorem capacities_add_pages_spec (total pages : Option U64) :
    objects.capacities.add_pages total pages ⦃ o =>
      ∀ n m, total.map (·.val) = capsFit n → pages.map (·.val) = capsFit m →
        o.map (·.val) = capsFit (n + m) ⦄ := by
  unfold objects.capacities.add_pages
  step*
  · intro n m _ h
    rw [Option.map_none, eq_comm, capsFit_eq_none] at h ⊢
    omega
  · rw [Option.map_some, eq_comm, capsFit_eq_some] at o_post2
    rw [o_post2.2]
    exact o_post n o_post1

/-- `Capacities::required_pages(others)`: the sum of check 5, the pages of
the eight allocations, of a table pool for each slot of the process pool
and `others`, or none when it does not fit 64 bits. -/
@[step] theorem capacities_required_pages_spec (c : objects.Capacities) (others : U64) :
    objects.capacities.Capacities.required_pages c others ⦃ o =>
      o.map (·.val) = capsFit ((capsOf c).storagePages sizes + c.table_pool.val * c.processes.val +
        others.val) ⦄ := by
  unfold objects.capacities.Capacities.required_pages
  simp only [caps_process_slot_bytes_eq, caps_thread_slot_bytes_eq, caps_endpoint_slot_bytes_eq,
    caps_notification_slot_bytes_eq, caps_device_grant_slot_bytes_eq,
    caps_capability_entry_bytes_eq, caps_region_row_bytes_eq, caps_write_set_bytes_eq]
  step*
  · rw [processes_post, i4_post]; exact caps_cast_mul_le _ _
  · rw [processes_post, i6_post]; exact caps_cast_mul_le _ _
  have h0 := total_post _ (by assumption)
  rw [processes_post, U32.cast_U64_val_eq] at h0 i5_post i7_post
  rw [i_post, U32.cast_U64_val_eq] at o1_post
  rw [i1_post, U32.cast_U64_val_eq] at o2_post
  rw [i2_post, U32.cast_U64_val_eq] at o3_post
  rw [i3_post, U32.cast_U64_val_eq] at o4_post
  rw [i5_post, i4_post, U32.cast_U64_val_eq] at o5_post
  rw [i7_post, i6_post, U32.cast_U64_val_eq] at o6_post
  have h8 := caps_mul_post o8_post
  rw [processes_post, U32.cast_U64_val_eq] at h8
  rw [o_post _ _ (total7_post _ _ (total6_post _ _ (total5_post _ _ (total4_post _ _
    (total3_post _ _ (total2_post _ _ (total1_post _ _ h0 o1_post) o2_post)
    o3_post) o4_post) o5_post) o6_post) o7_post) h8, storagePages_eq, sizes_eq]
  simp only [capsOf, capacityRecordOf, caps_word32_toNat, caps_word64_toNat]
  congr 1
  omega

/-! ## The roots -/

/-- `validate_capacities(bytes, free, table_pool, cpus, others)`: the
statement `ValidateCapacities` without its premise. -/
@[step] theorem validate_capacities_spec (bytes : Slice U8) (free tablePool cpus others : U64) :
    objects.validate_capacities bytes free tablePool cpus others ⦃ r =>
      Agrees (fun c C => capsOf c = C) errorOf r
        (validateCapacities sizes (bytes.val.map byte) (word64 free) (word64 tablePool)
          (word64 cpus) (word64 others)) ⦄ := by
  unfold objects.validate_capacities
  rw [caps_record_bytes_eq]
  step*
  · have hl : (bytes.val.map byte).length < RECORD_BYTES := by
      rw [List.length_map, RECORD_BYTES]; scalar_tac
    simp only [validateCapacities, Record.decode, hl, ↓reduceIte]
    exact rfl
  · have hv : ((capacityRecordOf capacities).check2 && (capacityRecordOf capacities).check3 &&
        (capacityRecordOf capacities).check4) = true := by rw [← ‹b = true›, b_post]; rfl
    have hc : (⟨capacityRecordOf capacities, word64 tablePool, word64 cpus⟩ : Capacities) =
        capsOf capacities := by rw [← tablePool_post, ← cpus_post]; rfl
    simp only [‹o = none›, Option.map_none] at o_post
    have h := capsFit_eq_none.mp o_post.symm
    have h5 : ¬((capsOf capacities).storagePages sizes + capacities.table_pool.val *
        capacities.processes.val + others.val ≤ free.val) := by
      have hf : free.val < 2 ^ 64 := free.hmax
      omega
    simp only [validateCapacities, capacities_post, hv, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, hc, caps_check5, h5, decide_false]
    exact rfl
  · have hv : ((capacityRecordOf capacities).check2 && (capacityRecordOf capacities).check3 &&
        (capacityRecordOf capacities).check4) = true := by rw [← ‹b = true›, b_post]; rfl
    have hc : (⟨capacityRecordOf capacities, word64 tablePool, word64 cpus⟩ : Capacities) =
        capsOf capacities := by rw [← tablePool_post, ← cpus_post]; rfl
    simp only [‹o = some pages›, Option.map_some] at o_post
    have h := capsFit_eq_some.mp o_post.symm
    have h5 : (capsOf capacities).storagePages sizes + capacities.table_pool.val *
        capacities.processes.val + others.val ≤ free.val := by
      have hp : pages.val ≤ free.val := ‹pages ≤ free›
      omega
    simp only [validateCapacities, capacities_post, hv, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, hc, caps_check5, h5, decide_true]
    exact rfl
  · have hv : ((capacityRecordOf capacities).check2 && (capacityRecordOf capacities).check3 &&
        (capacityRecordOf capacities).check4) = true := by rw [← ‹b = true›, b_post]; rfl
    have hc : (⟨capacityRecordOf capacities, word64 tablePool, word64 cpus⟩ : Capacities) =
        capsOf capacities := by rw [← tablePool_post, ← cpus_post]; rfl
    simp only [‹o = some pages›, Option.map_some] at o_post
    have h := capsFit_eq_some.mp o_post.symm
    have h5 : ¬((capsOf capacities).storagePages sizes + capacities.table_pool.val *
        capacities.processes.val + others.val ≤ free.val) := by
      have hp : ¬pages.val ≤ free.val := ‹¬pages ≤ free›
      omega
    simp only [validateCapacities, capacities_post, hv, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, hc, caps_check5, h5, decide_false]
    exact rfl
  · have hv : ((capacityRecordOf capacities).check2 && (capacityRecordOf capacities).check3 &&
        (capacityRecordOf capacities).check4) = false := by
      have h := ‹¬b = true›
      rw [b_post] at h
      exact (Bool.not_eq_true _).mp h
    simp only [validateCapacities, capacities_post, hv, Bool.not_false, ↓reduceIte]
    exact rfl

/-- `Capacities::allocations()`: the eight allocations of
`Capacities.allocations`, for capacities that `validate_capacities` gave. -/
@[step] theorem capacities_allocations_spec (c : objects.Capacities) (h : Validated c) :
    objects.capacities.Capacities.allocations c ⦃ a =>
      a.val.map allocationOf = (capsOf c).allocations sizes ownerIds ⦄ := by
  unfold objects.capacities.Capacities.allocations
  simp only [caps_process_slot_bytes_eq, caps_thread_slot_bytes_eq, caps_endpoint_slot_bytes_eq,
    caps_notification_slot_bytes_eq, caps_device_grant_slot_bytes_eq,
    caps_capability_entry_bytes_eq, caps_region_row_bytes_eq, caps_write_set_bytes_eq]
  step*
  have hs := caps_validated_lt h
  rw [storagePages_eq, sizes_eq] at hs
  simp only [capsOf, capacityRecordOf, caps_word32_toNat, caps_word64_toNat] at hs
  have e0 : i.val = pagesOf 4096 c.processes.val 224 := by
    rw [i_post, processes_post, U32.cast_U64_val_eq]; exact Nat.min_eq_left (by omega)
  have e1 : i2.val = pagesOf 4096 c.threads.val 56 := by
    rw [i2_post, i1_post, U32.cast_U64_val_eq]; exact Nat.min_eq_left (by omega)
  have e2 : i4.val = pagesOf 4096 c.endpoints.val 56 := by
    rw [i4_post, i3_post, U32.cast_U64_val_eq]; exact Nat.min_eq_left (by omega)
  have e3 : i6.val = pagesOf 4096 c.notifications.val 56 := by
    rw [i6_post, i5_post, U32.cast_U64_val_eq]; exact Nat.min_eq_left (by omega)
  have e4 : i8.val = pagesOf 4096 c.device_grants.val 56 := by
    rw [i8_post, i7_post, U32.cast_U64_val_eq]; exact Nat.min_eq_left (by omega)
  have e5 : i11.val = pagesOf 4096 (c.processes.val * c.capability_slots.val) 736 := by
    rw [i11_post, i10_post, processes_post, i9_post, U32.cast_U64_val_eq, U32.cast_U64_val_eq]
    exact Nat.min_eq_left (by omega)
  have e6 : i14.val = pagesOf 4096 (c.processes.val * c.vm_regions.val) 64 := by
    rw [i14_post, i13_post, processes_post, i12_post, U32.cast_U64_val_eq, U32.cast_U64_val_eq]
    exact Nat.min_eq_left (by omega)
  have e7 : i15.val = pagesOf 4096 c.cpus.val 48648 := by
    rw [i15_post]; exact Nat.min_eq_left (by omega)
  simp only [Array.make_val, List.map_cons, List.map_nil, allocationOf, Capacities.allocations,
    sizes_eq, capsOf, capacityRecordOf, caps_word32_toNat, caps_word64_toNat, ownerIds, e0, e1,
    e2, e3, e4, e5, e6, e7]

/-- `ordinary(capacity, reserve)`: the capacity less the reserve, 0 below
it. -/
@[step] theorem capacities_ordinary_spec (capacity reserve : U32) :
    objects.capacities.ordinary capacity reserve ⦃ v => v.val = capacity.val - reserve.val ⦄ := by
  unfold objects.capacities.ordinary
  step*

/-- `Capacities::root_limits(committed, loaded)`: the root's starting limits
of `Capacities.rootLimits`. -/
@[step] theorem capacities_root_limits_spec (c : objects.Capacities) (committed loaded : U64) :
    objects.capacities.Capacities.root_limits c committed loaded ⦃ l =>
      limitsOf l = (capsOf c).rootLimits (word64 committed) (word64 loaded) ⦄ := by
  unfold objects.capacities.Capacities.root_limits
  step*
  split <;> step*
  · have hm : processes.val = min (c.processes.val - c.reserved_processes.val)
        (c.threads.val - c.reserved_threads.val) := by
      have : processes.val ≤ threads.val := ‹processes ≤ threads›
      omega
    simp only [limitsOf, Capacities.rootLimits, Capacities.ordinary, Capacities.capacity,
      Capacities.reserve, capsOf, capacityRecordOf, caps_word32_toNat, i_post, i2_post, i4_post,
      caps_word64_cast, hm, i1_post, i3_post]
  · have hm : threads.val = min (c.processes.val - c.reserved_processes.val)
        (c.threads.val - c.reserved_threads.val) := by
      have : ¬processes.val ≤ threads.val := ‹¬processes ≤ threads›
      omega
    simp only [limitsOf, Capacities.rootLimits, Capacities.ordinary, Capacities.capacity,
      Capacities.reserve, capsOf, capacityRecordOf, caps_word32_toNat, i_post, i2_post, i4_post,
      caps_word64_cast, hm, i1_post, i3_post]

end Krepi.Proofs.Objects.Refinement
