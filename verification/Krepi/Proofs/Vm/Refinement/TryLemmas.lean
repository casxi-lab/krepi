module

public import Krepi.Statements.Vm.WriteSets
public import Krepi.Proofs.Objects.Refinement.BasicLemmas
import Mathlib.Util.CountHeartbeats

/-!
# VM: results, constants and borrows of the code

What the proofs of every part of the target `vm` use of the generated code beside its own
functions:

- the operator `?` on a result: `branch_ok`, `branch_err`, `from_residual_err`, by which `simp`
  takes a body past a check;
- `eq_ok_of_spec`, the equation that a triple gives, and the accesses of a slice as equations;
- the constants of the module `vm` as literals;
- the backward functions that the translation gives an entry for the object table and the page
  pool that it borrows: `InPlace` and `PoolInPlace` of a function that borrows nothing, of one
  that hands its borrow on, and of two such functions in a row.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Vm
open Krepi.Statements Krepi.Statements.Vm
open Krepi.Statements.Vm.Objects (InPlace)
open Krepi.Proofs.Objects.Refinement (spec_iff)

namespace Krepi.Proofs.Vm.Refinement.TryLemmas

/-! ## The operator `?` on a result -/

section Try

variable {T E : Type}

theorem branch_ok (v : T) :
    core.result.Result.Insts.CoreOpsTry.branch (.Ok v : core.result.Result T E) =
      ok (.Continue v) := rfl

theorem branch_err (e : E) :
    core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result T E) =
      ok (.Break (.Err e)) := rfl

/-- The error of a check leaves the function as it is. -/
theorem from_residual_err (e : E) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      (core.convert.FromSame E) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

end Try

/-! ## Computations that return -/

section Returns

variable {α : Type}

/-- The equation of a triple that fixes the value. -/
theorem eq_ok_of_spec {m : Result α} {v : α} (h : m ⦃ r => r = v ⦄) : m = ok v := by
  obtain ⟨a, ha, rfl⟩ := spec_iff.mp h
  exact ha

/-- An access to an array within its length. -/
theorem index_usize_eq {n : Usize} (v : Array α n) (i : Usize) (h : i.val < v.val.length) :
    Array.index_usize v i = ok v.val[i.val] :=
  eq_ok_of_spec (Array.index_usize_spec v i h)

/-- An access to a slice within its length. -/
theorem slice_index_eq (v : Slice α) (i : Usize) (h : i.val < v.val.length) :
    Slice.index_usize v i = ok v.val[i.val] :=
  eq_ok_of_spec (Slice.index_usize_spec v i h)

/-- A write into a slice within its length. -/
theorem slice_update_eq (v : Slice α) (i : Usize) (x : α) (h : i.val < v.val.length) :
    Slice.update v i x = ok (v.set i x) :=
  eq_ok_of_spec (Slice.update_spec v i x h)

/-- The offset of an address in its page. -/
theorem and_4095 (a : U64) : (a &&& 4095#u64).val = a.val % 4096 := by
  rw [UScalar.val_and]
  exact Nat.and_two_pow_sub_one_eq_mod a.val 12

end Returns

/-! ## The constants -/

theorem vm_start_eq : vm.VM_START = 275951648768#u64 := by rw [vm.VM_START]
theorem vm_end_eq : vm.VM_END = 277025390592#u64 := by rw [vm.VM_END]
theorem page_size_eq : vm.PAGE_SIZE = 4096#u64 := by rw [vm.PAGE_SIZE]
theorem max_regions_eq : vm.MAX_REGIONS = 256#usize := by rw [vm.MAX_REGIONS]
theorem max_call_pages_eq : vm.MAX_CALL_PAGES = 512#u64 := by rw [vm.MAX_CALL_PAGES]
theorem release_batch_eq : vm.RELEASE_BATCH = 64#u64 := by rw [vm.RELEASE_BATCH]
theorem max_pool_pages_eq : vm.MAX_POOL_PAGES = 4194304#u32 := by rw [vm.MAX_POOL_PAGES]
theorem record_end_eq : vm.RECORD_END = 64#usize := by rw [vm.RECORD_END]
theorem frame_words_eq : vm.FRAME_WORDS = 4#usize := by rw [vm.FRAME_WORDS]
theorem head_words_eq : vm.HEAD_WORDS = 2#usize := by rw [vm.HEAD_WORDS]
theorem word_bytes_eq : vm.WORD_BYTES = 4#u64 := by rw [vm.WORD_BYTES]
theorem no_row_eq : vm.regions.NO_ROW = 0#u32 := by rw [vm.regions.NO_ROW]
theorem keys_eq : vm.regions.KEYS = 6218717117971365888#u64 := by rw [vm.regions.KEYS]
theorem slot_pages_eq : vm.checks.SLOT_PAGES = 512#u64 := by rw [vm.checks.SLOT_PAGES]
theorem frame_bits_eq : vm.checks.FRAME_BITS = 281474976706560#u64 := by
  rw [vm.checks.FRAME_BITS]
theorem read_eq : vm.checks.READ = 1#u64 := by rw [vm.checks.READ]
theorem write_eq : vm.checks.WRITE = 2#u64 := by rw [vm.checks.WRITE]
theorem execute_eq : vm.checks.EXECUTE = 4#u64 := by rw [vm.checks.EXECUTE]
theorem free_eq : vm.pool.FREE = 0#u32 := by rw [vm.pool.FREE]
theorem committed_eq : vm.pool.COMMITTED = 1#u32 := by rw [vm.pool.COMMITTED]
theorem loaded_eq : vm.pool.LOADED = 2#u32 := by rw [vm.pool.LOADED]
theorem next_eq : vm.pool.NEXT = 0#usize := by rw [vm.pool.NEXT]
theorem previous_eq : vm.pool.PREVIOUS = 1#usize := by rw [vm.pool.PREVIOUS]
theorem kind_eq : vm.pool.KIND = 2#usize := by rw [vm.pool.KIND]
theorem unused_eq : vm.pool.UNUSED = 3#usize := by rw [vm.pool.UNUSED]
theorem none_val : vm.pool.NONE.val = NO_FRAME := by
  rw [vm.pool.NONE]; rfl
theorem tables_per_space_eq : address_space.TABLES_PER_SPACE = 32#u64 := by
  rw [address_space.TABLES_PER_SPACE]
theorem write_set_capacity_eq : objects.WRITE_SET_CAPACITY = 64#usize := by
  rw [objects.WRITE_SET_CAPACITY]
theorem table_keys_eq : vm.regions.TABLE_KEYS = ok 257#u64 := by
  have cast : UScalar.cast .U64 256#usize = 256#u64 :=
    UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; rfl)
  rw [vm.regions.TABLE_KEYS, max_regions_eq]
  simp only [lift, bind_ok, cast]
  obtain ⟨n, e, v⟩ := spec_iff.mp (U64.add_spec (x := 256#u64) (y := 1#u64) (by scalar_tac))
  rw [e]
  exact congrArg ok (UScalar.eq_of_val_eq v)
theorem head_val : vm.operations.HEAD.val = [0#u32, 0#u32, 0#u32, 0#u32] := by
  rw [vm.operations.HEAD, no_row_eq]; rfl
/-- The point of every entry of the kernel is not armed. -/
theorem none_armed : objects.FaultPoint.NONE.armed = false := by rw [objects.FaultPoint.NONE]

/-! ## The object table that an entry borrows -/

section Borrow

variable {t u : objects.ObjectTable} {f g : objects.ObjectTable → objects.ObjectTable}

/-- The backward function of a function that hands the borrow of the table on. -/
abbrev handed (t : objects.ObjectTable) (f : objects.ObjectTable → objects.ObjectTable) :
    objects.ObjectTable → objects.ObjectTable := fun x =>
  { f x with
    capacities := t.capacities, first := t.first, directory := t.directory,
    counts := t.counts, kernel := t.kernel }

/-- That of a function that writes nothing. -/
theorem inPlace_refl (t : objects.ObjectTable) : InPlace t fun x =>
    { x with
      capacities := t.capacities, first := t.first, directory := t.directory,
      counts := t.counts, kernel := t.kernel } := fun _ => rfl

theorem inPlace_handed (h : InPlace t f) : InPlace t (handed t f) := fun x => by
  simp only [handed, h x]

/-- That of two functions in a row, the first of which leaves the table `u`. -/
theorem inPlace_seq (h : InPlace t f) (k : InPlace u g) :
    InPlace t (handed t fun x => f (handed u g x)) := fun x => by
  simp only [handed]
  rw [h, k x]

/-- That of two functions in a row whose last step gives the whole table on. -/
theorem inPlace_then (h : InPlace t f) (k : InPlace u g) :
    InPlace t fun x => f (handed u g x) := fun x => by
  simp only [handed]
  rw [h, k x]

/-- That of a function that takes the six slices of the table apart. -/
theorem inPlace_fields (h : InPlace t f) (u : objects.ObjectTable) : InPlace t fun x =>
    let y := f { x with
      capacities := u.capacities, first := u.first, directory := u.directory,
      counts := u.counts, kernel := u.kernel }
    { t with
      processes := y.processes, threads := y.threads, endpoints := y.endpoints,
      notifications := y.notifications, device_grants := y.device_grants,
      capability_tables := y.capability_tables } := fun x => by
  simp only
  rw [h]

end Borrow

/-! ## The page pool that an entry borrows -/

section PoolBorrow

variable {p q r : vm.Pool} {f g : vm.Pool → vm.Pool}

theorem poolInPlace_refl (p : vm.Pool) :
    PoolInPlace p p fun x => { p with metadata := x.metadata } := ⟨rfl, fun _ => rfl⟩

theorem poolInPlace_handed (h : PoolInPlace p q f) :
    PoolInPlace p q fun x => { p with metadata := (f x).metadata } :=
  ⟨h.1, fun x => by simp only [h.2]⟩

/-- Two functions in a row, the first of which leaves the pool `q`. -/
theorem poolInPlace_seq (h : PoolInPlace p q f) (k : PoolInPlace q r g) :
    PoolInPlace p r fun x =>
      { p with metadata := (f { q with metadata := (g x).metadata }).metadata } :=
  ⟨k.1.trans h.1, fun x => by simp only [h.2, k.2]⟩

/-- A function that is given the words of a pool in the record of another one. -/
theorem poolInPlace_given (h : PoolInPlace p q f) (r : vm.Pool) :
    PoolInPlace p q fun x => f { r with metadata := x.metadata } :=
  ⟨h.1, fun x => by simp only [h.2]⟩

end PoolBorrow

end Krepi.Proofs.Vm.Refinement.TryLemmas
