module

public import Krepi.Statements.Vm.PageTablesRepresentation
public import Krepi.Proofs.PageTables.Refinement.WalkSpecLemmas
import Mathlib.Util.CountHeartbeats

/-!
# VM: the encodings and the walk of a table set

The functions of `page_tables` that the entries of `vm` reach, but for those of `WriteLemmas`: the
descriptors, the indices of an address, the walk to the level 2 entry, the checks of an entry and
the record of the tables in use. Each is stated against its function of `Krepi.Spec.PageTables`, or
by its value where that has none (`in_use_spec`, `child_index_spec`, `free_tables_spec`). They are
the theorems that the target `page-tables` has for the same code, over the types of `KrepiGen.Vm`.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Vm Krepi.Spec.PageTables Krepi.Statements Krepi.Statements.Vm.PageTables
open Krepi.Proofs.Fdt.Refinement Krepi.Proofs.PageTables.Refinement

namespace Krepi.Proofs.Vm.Refinement.TablesLemmas

/-- The table set of a process, in the types of the code. The modules that declare a variable of
this type name it: the proof inside the literal `32#usize` of a `variable` command would be a
constant that the modules importing them do not see. -/
abbrev LowerTables := page_tables.Tables 32#usize false

/-! ## The errors -/

/-- An error of a table set of the code as the error of the specification of the same name. -/
def tableErrorOf : page_tables.TableError → TableError
  | .Alignment => .alignment
  | .AddressWidth => .addressWidth
  | .TableBacking => .tableBacking
  | .OutOfTables => .outOfTables
  | .AlreadyMapped => .alreadyMapped
  | .NotMapped => .notMapped
  | .InvalidDescriptor => .invalidDescriptor

/-! ## Constants of the code -/

theorem read_only_eq : page_tables.encoding.READ_ONLY = ok 128#u64 := by
  unfold page_tables.encoding.READ_ONLY; rfl

theorem el0_eq : page_tables.encoding.EL0 = ok 64#u64 := by
  unfold page_tables.encoding.EL0; rfl

theorem inner_shareable_eq : page_tables.encoding.INNER_SHAREABLE = ok 768#u64 := by
  unfold page_tables.encoding.INNER_SHAREABLE; rfl

theorem normal_eq : page_tables.encoding.NORMAL = ok 4#u64 := by
  unfold page_tables.encoding.NORMAL; rfl

theorem access_eq : page_tables.encoding.ACCESS = ok 1024#u64 := by
  unfold page_tables.encoding.ACCESS; rfl

theorem not_global_eq : page_tables.encoding.NOT_GLOBAL = ok 2048#u64 := by
  unfold page_tables.encoding.NOT_GLOBAL; rfl

theorem pxn_eq : page_tables.encoding.PXN = ok 9007199254740992#u64 := by
  unfold page_tables.encoding.PXN; rfl

theorem uxn_eq : page_tables.encoding.UXN = ok 18014398509481984#u64 := by
  unfold page_tables.encoding.UXN; rfl

theorem va_limit_eq : page_tables.VA_LIMIT = ok 549755813888#u64 := by
  unfold page_tables.VA_LIMIT; rfl

theorem page_size_eq : page_tables.PAGE_SIZE = 4096#u64 := by
  unfold page_tables.PAGE_SIZE; rfl

theorem word64_block : word64 page_tables.encoding.BLOCK = BLOCK := by
  unfold page_tables.encoding.BLOCK; rfl

theorem word64_address_mask : word64 page_tables.encoding.ADDRESS_MASK = ADDRESS_MASK := by
  unfold page_tables.encoding.ADDRESS_MASK; rfl

theorem word64_table_or_page : word64 page_tables.encoding.TABLE_OR_PAGE = TABLE_OR_PAGE := by
  unfold page_tables.encoding.TABLE_OR_PAGE; rfl

theorem direct_base_val : page_tables.DIRECT_BASE.val = 18446743523953737728 := by
  unfold page_tables.DIRECT_BASE; rfl

/-! ## Encodings -/

/-- `Kind::bits()`: the bits of the attributes of the kind. -/
@[step] theorem kind_bits_spec (k : page_tables.Kind) :
    page_tables.encoding.Kind.bits k ⦃ b => word64 b = (kindOf k).attributes.bits ⦄ := by
  cases k <;>
    simp only [page_tables.encoding.Kind.bits, read_only_eq, el0_eq, inner_shareable_eq,
      normal_eq, access_eq, not_global_eq, pxn_eq, uxn_eq, bind_ok, lift] <;>
    exact spec_of_eq rfl (by decide)

/-- `descriptor(kind, address)`: the page descriptor of `descriptor`. -/
@[step] theorem descriptor_spec (k : page_tables.Kind) (address : U64) :
    page_tables.descriptor k address ⦃ d =>
      word64 d = descriptor (kindOf k) (word64 address) ⦄ := by
  unfold page_tables.descriptor
  step*
  rw [word64_or, word64_congr i2_post, word64_or, word64_congr i_post, word64_and, i1_post,
    word64_address_mask, word64_table_or_page]
  rfl

/-- `table_descriptor(address)`: the table descriptor of `tableDescriptor`. -/
@[step] theorem table_descriptor_spec (address : U64) :
    page_tables.encoding.table_descriptor address ⦃ d =>
      word64 d = tableDescriptor (word64 address) ⦄ := by
  unfold page_tables.encoding.table_descriptor
  step*
  rw [word64_or, word64_congr i_post, word64_and, word64_address_mask, word64_table_or_page]
  rfl

/-- `output_address(d)`: bits 12 to 47, `outputAddress`. -/
@[step] theorem output_address_spec (d : U64) :
    page_tables.encoding.output_address d ⦃ a => word64 a = outputAddress (word64 d) ⦄ := by
  unfold page_tables.encoding.output_address
  exact spec_of_eq rfl (by rw [word64_and, word64_address_mask]; rfl)

/-- `type_bits(d)`: bits 1 and 0, `typeBits`. -/
@[step] theorem type_bits_spec (d : U64) :
    page_tables.encoding.type_bits d ⦃ t => word64 t = typeBits (word64 d) ⦄ := by
  unfold page_tables.encoding.type_bits
  exact spec_of_eq rfl (by rw [word64_and]; rfl)

/-- `is_valid(d)`: `isValid`. -/
@[step] theorem is_valid_spec (d : U64) :
    page_tables.encoding.is_valid d ⦃ b => b = isValid (word64 d) ⦄ := by
  unfold page_tables.encoding.is_valid
  step*
  rw [isValid, ← i_post, word64_bne_zero]

/-! ## Indices -/

/-- `index1(va)`: the root index of `index1`. -/
@[step] theorem index1_spec (va : U64) :
    page_tables.walk.index1 va ⦃ i => i.val = index1 (word64 va) ∧ i.val < 512 ⦄ := by
  unfold page_tables.walk.index1
  step*
  have h1 : i1.val = va.val / 2 ^ 30 % 512 := by
    rw [i1_post, UScalar.val_and, i_post]; exact shiftRight_and_511 _ _
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (lt_usize_pow (by omega)), h1, index1_eq,
    word64_toNat]
  exact ⟨rfl, Nat.mod_lt _ (by decide)⟩

/-- `index2(va)`: the level 2 index of `index2`. -/
@[step] theorem index2_spec (va : U64) :
    page_tables.walk.index2 va ⦃ i => i.val = index2 (word64 va) ∧ i.val < 512 ⦄ := by
  unfold page_tables.walk.index2
  step*
  have h1 : i1.val = va.val / 2 ^ 21 % 512 := by
    rw [i1_post, UScalar.val_and, i_post]; exact shiftRight_and_511 _ _
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (lt_usize_pow (by omega)), h1, index2_eq,
    word64_toNat]
  exact ⟨rfl, Nat.mod_lt _ (by decide)⟩

/-- `index3(va)`: the level 3 index of `index3`. -/
@[step] theorem index3_spec (va : U64) :
    page_tables.walk.index3 va ⦃ i => i.val = index3 (word64 va) ∧ i.val < 512 ⦄ := by
  unfold page_tables.walk.index3
  step*
  have h1 : i1.val = va.val / 2 ^ 12 % 512 := by
    rw [i1_post, UScalar.val_and, i_post]; exact shiftRight_and_511 _ _
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (lt_usize_pow (by omega)), h1, index3_eq,
    word64_toNat]
  exact ⟨rfl, Nat.mod_lt _ (by decide)⟩

/-! ## Sets of tables -/

theorem tablesOf_used {N : Usize} {upper : Bool} (s : page_tables.Tables N upper) :
    (tablesOf s).used = s.used.val := rfl

theorem tablesOf_pool {N : Usize} {upper : Bool} (s : page_tables.Tables N upper) :
    (tablesOf s).pool = poolOf s.pool := rfl

attribute [local simp] tablesOf_used tablesOf_pool

/-- A set whose record of the tables in use changes. -/
theorem tablesOf_with_used {N : Usize} {upper : Bool} (s : page_tables.Tables N upper)
    (used : Usize) :
    tablesOf ({ s with used } : page_tables.Tables N upper) =
      ({ tablesOf s with used := used.val } : Tables (regionOf upper) N.val) := rfl

/-- An entry of the set of the code: the word of its descriptor. -/
theorem tablesOf_entry {N : Usize} {upper : Bool} (s : page_tables.Tables N upper) {t i : Nat}
    (ht : t < s.pool.val.length) (hi : i < (s.pool.val[t]'ht).val.length) :
    (tablesOf s).entry t i = word64 ((s.pool.val[t]'ht).val[i]'hi) :=
  entry_poolView s.pool s.used.val ht hi

/-- A write plan with no `Zero` steps: the first `len` of its steps. -/
theorem planOf_steps (steps : Aeneas.Std.Array page_tables.Step 7#usize) (len : Usize) :
    planOf { zero_tables := 0#usize, steps, len } = (steps.val.take len.val).map stepOf := by
  simp only [planOf]; rfl

/-! ## The walk -/

/-- `Tables::in_use()`: the tables in use, at most `N`. -/
@[step] theorem in_use_spec {N : Usize} {upper : Bool} (s : page_tables.Tables N upper) :
    page_tables.walk.Tables.in_use s ⦃ n => n.val = min s.used.val N.val ⦄ := by
  unfold page_tables.walk.Tables.in_use
  step*

/-- `child_index(entry, base, limit)`: the index of the table that the
descriptor points at, among the first `limit` tables of the pool at `base`. -/
@[step] theorem child_index_spec (entry base : U64) (limit : Usize) :
    page_tables.walk.child_index entry base limit ⦃ o =>
      o.map (·.val) = childIndex (outputAddress (word64 entry)).toNat base.val limit.val ⦄ := by
  unfold page_tables.walk.child_index
  simp only [page_size_eq]
  step*
  all_goals
    have ha : (outputAddress (word64 entry)).toNat = address.val := by
      rw [← address_post, word64_toNat]
    unfold childIndex
    rw [ha]
    simp only [PAGE_SIZE]
  · have hc : ¬ (base.val ≤ address.val ∧ (address.val - base.val) / 4096 < limit.val) := by
      have : address.val < base.val := ‹address < base›
      omega
    simp only [hc, ↓reduceIte, Option.map_none]
  · have hi1 : i1.val = limit.val := by rw [i1_post, usize_cast_u64_val]
    have hlim : index.val < limit.val := by rw [← hi1]; exact ‹index < i1›
    have hi2 : i2.val = index.val := by
      rw [i2_post]
      exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by have := limit.hmax; omega)
    have hc : base.val ≤ address.val ∧ (address.val - base.val) / 4096 < limit.val := by
      omega
    simp only [hc, and_self, ↓reduceIte, Option.map_some, hi2, index_post, i_post]
  · have hi1 : i1.val = limit.val := by rw [i1_post, usize_cast_u64_val]
    have hlim : ¬ index.val < limit.val := by rw [← hi1]; exact ‹¬index < i1›
    have hc : ¬ (base.val ≤ address.val ∧ (address.val - base.val) / 4096 < limit.val) := by
      omega
    simp only [hc, ↓reduceIte, Option.map_none]

/-- `Tables::child(entry, base)`: the table in use that the descriptor points
at, `Tables.child?`. -/
@[step] theorem child_spec {N : Usize} {upper : Bool} (s : page_tables.Tables N upper)
    (entry base : U64) :
    page_tables.walk.Tables.child s entry base ⦃ o =>
      o.map (·.val) = (tablesOf s).child? (word64 base) (word64 entry) ⦄ := by
  unfold page_tables.walk.Tables.child
  step*
  rw [o_post, child?_eq, word64_toNat, i_post]
  rfl

/-- `Tables::walk_level2(va, base)` on a pool of at least one table: the level
2 step of the walk, `Tables.walk2`. -/
@[step] theorem walk_level2_spec {N : Usize} {upper : Bool} (s : page_tables.Tables N upper)
    (va base : U64) (hN : 0 < N.val) :
    page_tables.walk.Tables.walk_level2 s va base ⦃ r =>
      Agrees (fun o O => o.map (fun p => (p.1.val, word64 p.2)) = O) tableErrorOf r
        ((tablesOf s).walk2 (word64 base) (word64 va)) ⦄ := by
  unfold page_tables.walk.Tables.walk_level2
  step*
  · subst a_post root_post
    have hv : isValid ((tablesOf s).entry 0 (index1 (word64 va))) = true := by
      rw [← i_post, tablesOf_entry s (by scalar_tac) (by scalar_tac), ← b_post]; exact ‹b = true›
    have hc : (tablesOf s).child? (word64 base) ((tablesOf s).entry 0 (index1 (word64 va))) =
        none := by
      rw [← i_post, tablesOf_entry s (by scalar_tac) (by scalar_tac), ← o_post, ‹o = none›]; rfl
    rw [walk2_backing hv hc]; rfl
  · have hc := o_post
    rw [‹o = some table›, Option.map_some] at hc
    have h1 : table.val < N.val := child?_lt hc.symm
    scalar_tac
  · subst a_post root_post a1_post i2_post
    have hv : isValid ((tablesOf s).entry 0 (index1 (word64 va))) = true := by
      rw [← i_post, tablesOf_entry s (by scalar_tac) (by scalar_tac), ← b_post]; exact ‹b = true›
    have hc : (tablesOf s).child? (word64 base) ((tablesOf s).entry 0 (index1 (word64 va))) =
        some table.val := by
      rw [← i_post, tablesOf_entry s (by scalar_tac) (by scalar_tac), ← o_post, ‹o = some table›]
      rfl
    rw [walk2_some hv hc, agrees_ok_ok, Option.map_some, ← i1_post,
      tablesOf_entry s (by scalar_tac) (by scalar_tac)]
  · subst a_post root_post
    have hv : isValid ((tablesOf s).entry 0 (index1 (word64 va))) = false := by
      rw [← i_post, tablesOf_entry s (by scalar_tac) (by scalar_tac), ← b_post]
      simpa using ‹¬b = true›
    rw [walk2_invalid hv]; rfl

/-! ## The checks of an entry -/

/-- `width_ok(bits)`: whether `bits` is a physical width, `widthOk`. -/
@[step] theorem width_ok_spec (bits : U8) :
    page_tables.walk.width_ok bits ⦃ b => b = widthOk (byte bits) ⦄ := by
  unfold page_tables.walk.width_ok
  step*
  all_goals
    rw [widthOk_eq, byte_toNat, Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, Bool.and_eq_true, Bool.false_eq_true, false_iff]
    scalar_tac

/-- `pool_fits(count, base, bits)` for a width below 64: whether the pool of
`count` tables at `base` holds a table and ends at or below
$2^{\mathrm{bits}}$, `poolFits`. -/
@[step] theorem pool_fits_spec (count : Usize) (base : U64) (bits : U8) (hb : bits.val < 64) :
    page_tables.walk.pool_fits count base bits ⦃ b =>
      b = poolFits count.val (word64 base) (byte bits) ⦄ := by
  unfold page_tables.walk.pool_fits
  simp only [page_size_eq]
  step*
  all_goals
    have hl : limit.val = 2 ^ bits.val := by rw [limit_post, u64_size]; exact one_shiftLeft hb
    have h64 : 2 ^ bits.val < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hb
    rw [Bool.eq_iff_iff, poolFits_iff, word64_toNat, byte_toNat]
    simp only [PAGE_SIZE, ne_eq, decide_eq_true_eq, Bool.false_eq_true, false_iff, not_and]
  · intro h; exact absurd h (by scalar_tac)
  · have hi : i.val = count.val := by rw [i_post, usize_cast_u64_val]
    intro _; scalar_tac
  · have hi : i2.val = count.val := by rw [i2_post, usize_cast_u64_val]
    simp only [‹o = none›] at o_post
    rw [u64_max_eq] at o_post
    intro _; omega
  · have hi : i2.val = count.val := by rw [i2_post, usize_cast_u64_val]
    simp only [‹o = some «end»›] at o_post
    have := ‹¬count = 0#usize›
    constructor
    · intro h; constructor <;> scalar_tac
    · intro h; scalar_tac

/-- `in_region(upper, va)`: whether the address lies in the region, `holds`. -/
@[step] theorem in_region_spec (upper : Bool) (va : U64) :
    page_tables.walk.in_region upper va ⦃ b => b = (regionOf upper).holds (word64 va) ⦄ := by
  unfold page_tables.walk.in_region
  simp only [va_limit_eq]
  cases upper <;> step*
  · show _ = Region.holds .lower (word64 va)
    rw [holds_lower, word64_toNat, Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    scalar_tac
  · show _ = Region.holds .upper (word64 va)
    have := direct_base_val
    rw [holds_upper, word64_toNat, Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    scalar_tac

/-- `check_entry(upper, count, va, align, base, bits)` for a nonzero
alignment: the first checks of an entry on a set, `checkEntry`. -/
@[step] theorem check_entry_spec (upper : Bool) (count : Usize) (va align base : U64) (bits : U8)
    (ha : align.val ≠ 0) :
    page_tables.walk.check_entry upper count va align base bits ⦃ r =>
      Agrees (fun _ _ => True) tableErrorOf r
        (checkEntry (regionOf upper) count.val (word64 va) align.val (word64 base)
          (byte bits)) ⦄ := by
  unfold page_tables.walk.check_entry
  simp only [page_size_eq]
  step*
  · have hA : va.val % align.val ≠ 0 := by rw [← i_post]; exact bne_zero_iff.1 ‹_›
    simp only [checkEntry_eq, word64_toNat, hA, ne_eq, not_false_eq_true, true_or, ↓reduceIte,
      agrees_err_error, tableErrorOf]
  · have hA : va.val % align.val = 0 := by rw [← i_post]; exact not_bne_zero_iff.1 ‹_›
    have hB : base.val % 4096 ≠ 0 := by rw [← i1_post]; exact bne_zero_iff.1 ‹_›
    simp only [checkEntry_eq, word64_toNat, PAGE_SIZE, hA, hB, ne_eq, not_true_eq_false,
      not_false_eq_true, or_true, ↓reduceIte, agrees_err_error, tableErrorOf]
  · exact lt_64_of_widthOk (by rw [← b1_post]; exact ‹b1 = true›)
  · have hA : va.val % align.val = 0 := by rw [← i_post]; exact not_bne_zero_iff.1 ‹_›
    have hB : base.val % 4096 = 0 := by rw [← i1_post]; exact not_bne_zero_iff.1 ‹_›
    have hC : (regionOf upper).holds (word64 va) = true := by rw [← b_post]; exact ‹b = true›
    have hD : widthOk (byte bits) = true := by rw [← b1_post]; exact ‹b1 = true›
    have hE : poolFits count.val (word64 base) (byte bits) = true := by
      rw [← b2_post]; exact ‹b2 = true›
    simp only [checkEntry_eq, word64_toNat, PAGE_SIZE, hA, hB, hC, hD, hE, ne_eq,
      not_true_eq_false, or_self, Bool.true_eq_false, ↓reduceIte, agrees_ok_ok]
  · have hA : va.val % align.val = 0 := by rw [← i_post]; exact not_bne_zero_iff.1 ‹_›
    have hB : base.val % 4096 = 0 := by rw [← i1_post]; exact not_bne_zero_iff.1 ‹_›
    have hC : (regionOf upper).holds (word64 va) = true := by rw [← b_post]; exact ‹b = true›
    have hD : widthOk (byte bits) = true := by rw [← b1_post]; exact ‹b1 = true›
    have hE : poolFits count.val (word64 base) (byte bits) = false := by
      rw [← b2_post]; simpa using ‹¬b2 = true›
    simp only [checkEntry_eq, word64_toNat, PAGE_SIZE, hA, hB, hC, hD, hE, ne_eq,
      not_true_eq_false, or_self, Bool.true_eq_false, ↓reduceIte, agrees_err_error, tableErrorOf]
  · have hA : va.val % align.val = 0 := by rw [← i_post]; exact not_bne_zero_iff.1 ‹_›
    have hB : base.val % 4096 = 0 := by rw [← i1_post]; exact not_bne_zero_iff.1 ‹_›
    have hC : (regionOf upper).holds (word64 va) = true := by rw [← b_post]; exact ‹b = true›
    have hD : widthOk (byte bits) = false := by rw [← b1_post]; simpa using ‹¬b1 = true›
    simp only [checkEntry_eq, word64_toNat, PAGE_SIZE, hA, hB, hC, hD, ne_eq,
      not_true_eq_false, or_self, Bool.true_eq_false, or_true, ↓reduceIte, agrees_err_error,
      tableErrorOf]
  · have hA : va.val % align.val = 0 := by rw [← i_post]; exact not_bne_zero_iff.1 ‹_›
    have hB : base.val % 4096 = 0 := by rw [← i1_post]; exact not_bne_zero_iff.1 ‹_›
    have hC : (regionOf upper).holds (word64 va) = false := by
      rw [← b_post]; simpa using ‹¬b = true›
    simp only [checkEntry_eq, word64_toNat, PAGE_SIZE, hA, hB, hC, ne_eq,
      not_true_eq_false, or_self, true_or, ↓reduceIte, agrees_err_error, tableErrorOf]

/-- `check_physical(pa, align, bits)` for a nonzero alignment and a width
below 64: the checks of a physical address, `checkPhysical`. -/
@[step] theorem check_physical_spec (pa align : U64) (bits : U8) (ha : align.val ≠ 0)
    (hb : bits.val < 64) :
    page_tables.walk.check_physical pa align bits ⦃ r =>
      Agrees (fun _ _ => True) tableErrorOf r
        (checkPhysical (word64 pa) align.val (byte bits)) ⦄ := by
  unfold page_tables.walk.check_physical
  step*
  · have hA : pa.val % align.val ≠ 0 := by rw [← i_post]; exact bne_zero_iff.1 ‹_›
    simp only [checkPhysical_eq, word64_toNat, hA, ne_eq, not_false_eq_true, ↓reduceIte,
      agrees_err_error, tableErrorOf]
  · have hA : pa.val % align.val = 0 := by rw [← i_post]; exact not_bne_zero_iff.1 ‹_›
    have hl : i1.val = 2 ^ bits.val := by rw [i1_post, u64_size]; exact one_shiftLeft hb
    have hW : 2 ^ bits.val ≤ pa.val := by have := ‹pa ≥ i1›; scalar_tac
    simp only [checkPhysical_eq, word64_toNat, byte_toNat, hA, hW, ne_eq, not_true_eq_false,
      ↓reduceIte, agrees_err_error, tableErrorOf]
  · have hA : pa.val % align.val = 0 := by rw [← i_post]; exact not_bne_zero_iff.1 ‹_›
    have hl : i1.val = 2 ^ bits.val := by rw [i1_post, u64_size]; exact one_shiftLeft hb
    have hW : ¬ 2 ^ bits.val ≤ pa.val := by have := ‹¬pa ≥ i1›; scalar_tac
    simp only [checkPhysical_eq, word64_toNat, byte_toNat, hA, hW, ne_eq, not_true_eq_false,
      ↓reduceIte, agrees_ok_ok]

/-- `table_address(base, table)` when the address fits in 64 bits:
`tableAddress`. -/
@[step] theorem table_address_spec (base : U64) (table : Usize)
    (h : base.val + 4096 * table.val < 2 ^ 64) :
    page_tables.walk.table_address base table ⦃ a =>
      a.val = base.val + 4096 * table.val ∧ word64 a = tableAddress (word64 base) table.val ⦄ := by
  unfold page_tables.walk.table_address
  simp only [page_size_eq]
  step*
  have hi : i.val = table.val := by rw [i_post, usize_cast_u64_val]
  have ha : a.val = base.val + 4096 * table.val := by rw [a_post, i1_post, hi]
  refine ⟨ha, ?_⟩
  rw [tableAddress, word64_ofNat_iff, word64_toNat, ha, show PAGE_SIZE = 4096 from rfl,
    Nat.mod_eq_of_lt h]

/-! ## Records -/

/-- `Tables::free_tables()`: the tables of the pool not in use. -/
@[step] theorem free_tables_spec {N : Usize} {upper : Bool} (s : page_tables.Tables N upper) :
    page_tables.write.Tables.free_tables s ⦃ n => n.val = N.val - s.used.val ⦄ := by
  unfold page_tables.write.Tables.free_tables
  step*
  have := ‹¬s.used < N›
  scalar_tac

/-- `Tables::used()`: the number of tables in use, `Tables.usedTables`. -/
@[step] theorem used_spec {N : Usize} {upper : Bool} (s : page_tables.Tables N upper) :
    page_tables.walk.Tables.used s ⦃ n => n.val = (tablesOf s).usedTables ⦄ := by
  unfold page_tables.walk.Tables.used
  exact spec_of_eq rfl rfl

end Krepi.Proofs.Vm.Refinement.TablesLemmas
