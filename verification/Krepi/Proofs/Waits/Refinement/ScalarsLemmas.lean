module

public import Krepi.Statements.Waits.CapabilitiesRepresentation
public import Krepi.Proofs.Objects.Refinement.BasicLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Waits: words and tests of the code

What the proofs of the records and of the capabilities use of the values of the code beside the
lemmas of `Krepi.Proofs.Objects.Refinement.BasicLemmas`: two tests in a row, the comparison of two
words, and that the representation of a word and of an entry reference is injective.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Waits
open Krepi.Spec.Capabilities (EntryRef)
open Krepi.Statements Krepi.Statements.Waits.Caps
open Krepi.Proofs.Objects.Refinement

namespace Krepi.Proofs.Waits.Refinement.ObjectsLemmas

/-! ## Computations that return -/

section Returns

/-- A test that must hold before another one is made. -/
theorem ite_ok_false (p : Prop) [Decidable p] (c : Bool) :
    (if p then ok c else ok false) = ok (decide p && c) := by
  by_cases h : p <;> simp only [h, ↓reduceIte, decide_true, decide_false, Bool.true_and,
    Bool.false_and]

/-- A test that must fail before another one is made. -/
theorem ite_false_ok (p : Prop) [Decidable p] (c : Bool) :
    (if p then ok false else ok c) = ok (!decide p && c) := by
  by_cases h : p <;> simp only [h, ↓reduceIte, decide_true, decide_false, Bool.not_true,
    Bool.not_false, Bool.true_and, Bool.false_and]

end Returns

/-! ## Words -/

section Words

theorem word16_toNat (x : U16) : (word16 x).toNat = x.val := by
  rw [word16, UInt16.toNat_ofNat']
  exact Nat.mod_eq_of_lt x.hmax

theorem word16_inj {x y : U16} : word16 x = word16 y ↔ x = y := by
  rw [← UInt16.toNat_inj, word16_toNat, word16_toNat]
  exact ⟨UScalar.eq_of_val_eq, fun h => h ▸ rfl⟩

/-- The comparison of two words of the code as that of the specification. -/
theorem word64_beq (x y : U64) : (word64 x == word64 y) = decide (x = y) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, word64_inj]

theorem word64_beq_zero (x : U64) : (word64 x == 0) = decide (x = 0#u64) := word64_beq x 0#u64

end Words

/-! ## References -/

section References

theorem entryRefOf_inj {a b : capabilities.EntryRef} : entryRefOf a = entryRefOf b ↔ a = b := by
  obtain ⟨p, e, s, g⟩ := a; obtain ⟨p', e', s', g'⟩ := b
  simp only [entryRefOf, EntryRef.mk.injEq, capabilities.EntryRef.mk.injEq, word32_inj,
    word64_inj, word16_inj]

end References

end Krepi.Proofs.Waits.Refinement.ObjectsLemmas
