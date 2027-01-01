module

public import Krepi.Proofs.Vm.Refinement.TryLemmas
import Mathlib.Util.CountHeartbeats

/-!
# VM: the sets of the VM head

The VM head holds two sets of numbers, a bit for each: the rows in use and the 2 MiB slots with a
table. What `holds`, `added`, `removed` and `is_empty` give is stated by `bitAt` of the
representation, for sets of any number of words but in `is_empty`, which takes the eight words of
the slots. `free_row` gives the link of the lowest row that is not in the set, among the first
`count` rows and at most 256, or 0 when there is none, and its theorem says so without a premise.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Vm
open Krepi.Statements Krepi.Statements.Vm
open Krepi.Proofs.Objects.Refinement (spec_iff u64_size u64_lt)
open Krepi.Proofs.Vm.Refinement.TryLemmas

namespace Krepi.Proofs.Vm.Refinement.RowsLemmas

/-- A step of a body by the equation of its computation. -/
theorem bind_of_eq {α β : Type} {m : Result α} {a : α} {f : α → Result β} {r : Result β}
    (h : m = ok a) (hf : f a = r) : Std.bind m f = r := by
  rw [h]; exact (bind_ok a f).trans hf

/-! ## Words and bits -/

section Words

variable {n : Usize} (v : Std.Array U64 n)

/-- The read of a word. -/
private theorem read_word {i : Usize} {k : Nat} (hi : i.val = k) (h : k < n.val) :
    Array.index_usize v i = ok (v.val.getD k 0#u64) := by
  subst hi
  have hl : i.val < v.val.length := by rw [v.property]; exact h
  rw [index_usize_eq v i hl, List.getD_eq_getElem _ _ hl]

private theorem write_word {i : Usize} (h : i.val < n.val) (w : U64) :
    Array.update v i w = ok (v.set i w) :=
  eq_ok_of_spec (Array.update_spec v i w (by rw [Array.length, v.property]; exact h))

/-- A set with one of its words written. -/
theorem bitAt_set (i : Usize) (hi : i.val < n.val) (w : U64) (k : Nat) :
    bitAt (v.set i w) k = if k / 64 = i.val then w.val.testBit (k % 64) else bitAt v k := by
  have hl : i.val < v.val.length := by rw [v.property]; exact hi
  unfold bitAt
  rw [Array.set_val_eq, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases hk : k / 64 = i.val
  · rw [ite_eq_left hk.symm, ite_eq_left hl, ite_eq_left hk, Option.getD_some]
  · rw [ite_eq_right (Ne.symm hk), ite_eq_right hk, List.getD_eq_getElem?_getD]

private theorem word_of (e : Usize) : ∃ i : Usize, e / 64#usize = ok i ∧ i.val = e.val / 64 := by
  have h : (e / 64#usize : Result Usize) ⦃ i => i.val = e.val / 64 ⦄ := by
    step as ⟨i, hi⟩
    exact hi
  exact spec_iff.1 h

private theorem place_of (e : Usize) : ∃ i : Usize, e % 64#usize = ok i ∧ i.val = e.val % 64 := by
  have h : (e % 64#usize : Result Usize) ⦃ i => i.val = e.val % 64 ⦄ := by
    step as ⟨i, hi⟩
    exact hi
  exact spec_iff.1 h

private theorem shifted_down (w : U64) {i : Usize} (h : i.val < 64) :
    ∃ z : U64, w >>> i = ok z ∧ z.val = w.val >>> i.val := by
  have h : (w >>> i : Result U64) ⦃ z => z.val = w.val >>> i.val ⦄ := by
    step as ⟨z, hz, _⟩
    exact hz
  exact spec_iff.1 h

private theorem shifted_up {i : Usize} (h : i.val < 64) :
    ∃ z : U64, 1#u64 <<< i = ok z ∧ z.val = 2 ^ i.val := by
  have k : (1 <<< i.val) % 2 ^ 64 = 2 ^ i.val := by
    rw [Nat.one_shiftLeft]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) h)
  have h : (1#u64 <<< i : Result U64) ⦃ z => z.val = 2 ^ i.val ⦄ := by
    step as ⟨z, hz, _⟩
    rw [hz, u64_size]
    exact k
  exact spec_iff.1 h

private theorem testBit_eq (m k : Nat) : m.testBit k = decide ((m >>> k) % 2 ≠ 0) := by
  rw [Nat.testBit, Nat.one_and_eq_mod_two]
  by_cases h : (m >>> k) % 2 = 0
  · simp [h]
  · simp [h]; omega

/-! ## Membership, one more and one less -/

/-- `holds`: whether a number below the bits of the words is in the set. -/
theorem holds_eq (e : Usize) (h : e.val < 64 * n.val) :
    vm.regions.holds v e = ok (bitAt v e.val) := by
  obtain ⟨i, hi, hiv⟩ := word_of e
  obtain ⟨j, hj, hjv⟩ := place_of e
  obtain ⟨z, hz, hzv⟩ := shifted_down (v.val.getD (e.val / 64) 0#u64) (show j.val < 64 by omega)
  have hv : (z &&& 1#u64).val = (v.val.getD (e.val / 64) 0#u64).val >>> (e.val % 64) % 2 := by
    rw [UScalar.val_and, hzv, hjv]
    exact Nat.and_one_is_mod _
  have hb : (z &&& 1#u64 != 0#u64) = bitAt v e.val := by
    have k : (z &&& 1#u64) ≠ 0#u64 ↔ (z &&& 1#u64).val ≠ 0 :=
      not_congr ⟨fun o => congrArg UScalar.val o, fun o => UScalar.eq_of_val_eq o⟩
    rw [bitAt, testBit_eq, ← hv]
    exact Bool.eq_iff_iff.2 (bne_iff_ne.trans (k.trans decide_eq_true_iff.symm))
  rw [vm.regions.holds, hi, bind_ok, read_word v hiv (by omega), bind_ok, hj, bind_ok, hz, bind_ok,
    lift, bind_ok, hb]

/-- `added`: the set with a number below the bits of the words. -/
theorem added_spec (e : Usize) (h : e.val < 64 * n.val) :
    vm.regions.added v e ⦃ v' => ∀ k, bitAt v' k = (bitAt v k || decide (k = e.val)) ⦄ := by
  obtain ⟨i, hi, hiv⟩ := word_of e
  obtain ⟨j, hj, hjv⟩ := place_of e
  obtain ⟨z, hz, hzv⟩ := shifted_up (show j.val < 64 by omega)
  have hw : i.val < n.val := by omega
  refine spec_iff.2 ⟨v.set i (v.val.getD i.val 0#u64 ||| z), ?_, fun k => ?_⟩
  · rw [vm.regions.added, hi, bind_ok, read_word v rfl hw, bind_ok, hj, bind_ok, hz, bind_ok, lift,
      bind_ok, write_word v hw]
  · rw [bitAt_set v i hw]
    by_cases hk : k / 64 = i.val
    · rw [ite_eq_left hk, UScalar.val_or, Nat.testBit_or, hzv, Nat.testBit_two_pow, bitAt, hk,
        show decide (j.val = k % 64) = decide (k = e.val) from
          decide_eq_decide.2 ⟨fun _ => by omega, fun _ => by omega⟩]
    · rw [ite_eq_right hk, decide_eq_false (show ¬ k = e.val by omega), Bool.or_false]

/-- `removed`: the set without a number that it holds, and with one that it does not hold. -/
theorem removed_spec (e : Usize) (h : e.val < 64 * n.val) :
    vm.regions.removed v e ⦃ v' => ∀ k, bitAt v' k = (bitAt v k ^^ decide (k = e.val)) ⦄ := by
  obtain ⟨i, hi, hiv⟩ := word_of e
  obtain ⟨j, hj, hjv⟩ := place_of e
  obtain ⟨z, hz, hzv⟩ := shifted_up (show j.val < 64 by omega)
  have hw : i.val < n.val := by omega
  refine spec_iff.2 ⟨v.set i (v.val.getD i.val 0#u64 ^^^ z), ?_, fun k => ?_⟩
  · rw [vm.regions.removed, hi, bind_ok, read_word v rfl hw, bind_ok, hj, bind_ok, hz, bind_ok,
      lift, bind_ok, write_word v hw]
  · rw [bitAt_set v i hw]
    by_cases hk : k / 64 = i.val
    · rw [ite_eq_left hk, UScalar.val_xor, Nat.testBit_xor, hzv, Nat.testBit_two_pow, bitAt, hk,
        show decide (j.val = k % 64) = decide (k = e.val) from
          decide_eq_decide.2 ⟨fun _ => by omega, fun _ => by omega⟩]
    · rw [ite_eq_right hk, decide_eq_false (show ¬ k = e.val by omega), Bool.xor_false]

end Words

/-! ## The empty set -/

private theorem eq_zero_iff {x : U64} : x = 0#u64 ↔ ∀ m < 64, x.val.testBit m = false := by
  constructor
  · rintro rfl m -
    exact Nat.zero_testBit m
  · intro h
    refine UScalar.eq_of_val_eq (Nat.eq_of_testBit_eq fun m => ?_)
    refine Eq.trans ?_ (Nat.zero_testBit m).symm
    by_cases hm : m < 64
    · exact h m hm
    · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (u64_lt x)
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hm)))

private theorem or_eq_zero {a b : U64} : a ||| b = 0#u64 ↔ a = 0#u64 ∧ b = 0#u64 := by
  rw [eq_zero_iff, eq_zero_iff, eq_zero_iff, UScalar.val_or]
  simp only [Nat.testBit_or, Bool.or_eq_false_iff]
  exact ⟨fun h => ⟨fun m hm => (h m hm).1, fun m hm => (h m hm).2⟩,
    fun h m hm => ⟨h.1 m hm, h.2 m hm⟩⟩

/-- `is_empty`: whether no number is in the set. -/
theorem is_empty_spec (v : Std.Array U64 8#usize) :
    vm.checks.is_empty v ⦃ b => b = true ↔ ∀ k, bitAt v k = false ⦄ := by
  have hl : v.val.length = 8 := v.property
  have hz : (∀ k, bitAt v k = false) ↔ ∀ i, v.val.getD i 0#u64 = 0#u64 := by
    constructor
    · intro h i
      refine eq_zero_iff.2 fun m hm => ?_
      have := h (64 * i + m)
      rwa [bitAt, show (64 * i + m) / 64 = i by omega, show (64 * i + m) % 64 = m by omega] at this
    · intro h k
      rw [bitAt, h]
      exact Nat.zero_testBit _
  have hr : ∀ (i : Usize) (k : Nat), i.val = k → k < 8 →
      Array.index_usize v i = ok (v.val.getD k 0#u64) := fun _ _ hi h => read_word v hi h
  rw [vm.checks.is_empty, hr 0#usize 0 rfl (by decide), bind_ok, hr 1#usize 1 rfl (by decide),
    bind_ok, lift, bind_ok, hr 2#usize 2 rfl (by decide), bind_ok, lift, bind_ok,
    hr 3#usize 3 rfl (by decide), bind_ok, lift, bind_ok, hr 4#usize 4 rfl (by decide), bind_ok,
    hr 5#usize 5 rfl (by decide), bind_ok, lift, bind_ok, hr 6#usize 6 rfl (by decide), bind_ok,
    lift, bind_ok, hr 7#usize 7 rfl (by decide), bind_ok, lift, bind_ok, lift, bind_ok, spec_ok,
    decide_eq_true_eq, hz]
  simp only [or_eq_zero]
  constructor
  · rintro ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, ⟨⟨h4, h5⟩, h6⟩, h7⟩ i
    match i with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2
    | 3 => exact h3
    | 4 => exact h4
    | 5 => exact h5
    | 6 => exact h6
    | 7 => exact h7
    | i + 8 =>
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show v.val.length ≤ i + 8 by omega),
        Option.getD_none]
  · exact fun h => ⟨⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩, ⟨⟨h 4, h 5⟩, h 6⟩, h 7⟩

/-! ## The lowest free number -/

/-- `o` is 1 more than the lowest number below `count` and 256 that is not in the set, or 0 when
all of them are. -/
abbrev Lowest (used : Std.Array U64 4#usize) (count o : Nat) : Prop :=
  (o = 0 ∧ ∀ k, k < count → k < 256 → bitAt used k = true) ∨
    (0 < o ∧ o - 1 < count ∧ o - 1 < 256 ∧ bitAt used (o - 1) = false ∧
      ∀ k < o - 1, bitAt used k = true)

/-- The loop from `row`, below which every number is in the set. -/
theorem free_row_loop_spec (used : Std.Array U64 4#usize) (count : Usize) :
    ∀ (m : Nat) (row : Usize), row.val + m = 256 → (∀ k < row.val, bitAt used k = true) →
      vm.regions.free_row_loop used count row ⦃ o => Lowest used count.val o.val ⦄ := by
  intro m
  induction m with
  | zero =>
    intro row hm hu
    have h2 : ¬ row < 256#usize := by scalar_tac
    have hb : vm.regions.free_row_loop.body used count row = ok (.done 0#u32) := by
      rw [vm.regions.free_row_loop.body, max_regions_eq, no_row_eq]
      by_cases h1 : row < count
      · rw [ite_eq_left h1, ite_eq_right h2]
      · rw [ite_eq_right h1]
    refine spec_iff.2 ⟨0#u32, ?_, .inl ⟨rfl, fun k _ hk => hu k (by omega)⟩⟩
    rw [vm.regions.free_row_loop, loop]
    exact bind_of_eq hb rfl
  | succ m ih =>
    intro row hm hu
    by_cases h1 : row < count
    · have h2 : row < 256#usize := by scalar_tac
      have hh := holds_eq used row (by scalar_tac)
      cases hv : bitAt used row.val with
      | true =>
        obtain ⟨n, hn, hnv⟩ :=
          spec_iff.1 (Usize.add_spec (x := row) (y := 1#usize) (by scalar_tac))
        have hnv : n.val = row.val + 1 := hnv
        have hb : vm.regions.free_row_loop.body used count row = ok (.cont n) := by
          rw [vm.regions.free_row_loop.body, max_regions_eq, ite_eq_left h1, ite_eq_left h2, hh,
            bind_ok, hv, ite_eq_left (show true = true from rfl), hn, bind_ok]
        obtain ⟨o, ho, hq⟩ := spec_iff.1 (ih n (by omega) fun k hk =>
          (Nat.lt_or_ge k row.val).elim (hu k) fun _ => by
            rw [show k = row.val by omega]; exact hv)
        refine spec_iff.2 ⟨o, ?_, hq⟩
        rw [vm.regions.free_row_loop, loop]
        exact bind_of_eq hb ho
      | false =>
        have hc : (UScalar.cast .U32 row).val = row.val := (UScalar.cast_val_eq .U32 row).trans
          (Nat.mod_eq_of_lt (show row.val < 2 ^ 32 by omega))
        obtain ⟨n, hn, hnv⟩ := spec_iff.1 (U32.add_spec (x := UScalar.cast .U32 row) (y := 1#u32)
          (by rw [hc]; scalar_tac))
        have hnv : n.val = row.val + 1 := hnv.trans (congrArg (· + 1) hc)
        have hb : vm.regions.free_row_loop.body used count row = ok (.done n) := by
          rw [vm.regions.free_row_loop.body, max_regions_eq, ite_eq_left h1, ite_eq_left h2, hh,
            bind_ok, hv, ite_eq_right Bool.false_ne_true, lift, bind_ok, hn, bind_ok]
        refine spec_iff.2 ⟨n, ?_, .inr ?_⟩
        · rw [vm.regions.free_row_loop, loop]
          exact bind_of_eq hb rfl
        · rw [show n.val - 1 = row.val by omega]
          exact ⟨by omega, h1, by omega, hv, hu⟩
    · have hb : vm.regions.free_row_loop.body used count row = ok (.done 0#u32) := by
        rw [vm.regions.free_row_loop.body, ite_eq_right h1, no_row_eq]
      have h1 : count.val ≤ row.val := Nat.le_of_not_lt h1
      refine spec_iff.2 ⟨0#u32, ?_, .inl ⟨rfl, fun k hk _ => hu k (by omega)⟩⟩
      rw [vm.regions.free_row_loop, loop]
      exact bind_of_eq hb rfl

/-- `free_row`: the link of the lowest row that is not in use, below `count` and 256, or 0. -/
theorem free_row_spec (used : Std.Array U64 4#usize) (count : Usize) :
    vm.regions.free_row used count ⦃ o => Lowest used count.val o.val ⦄ :=
  free_row_loop_spec used count 256 0#usize rfl fun _ hk => absurd hk (Nat.not_lt_zero _)

end Krepi.Proofs.Vm.Refinement.RowsLemmas
