module

public import Krepi.Statements.Basic
public import Krepi.Spec.Objects.WriteSet
import Mathlib.Util.CountHeartbeats

/-!
# Objects: lemmas about the vocabulary of the refinement statements

Lemmas about the shared vocabulary of the refinement statements
(`Krepi.Statements.Basic`), about machine words and about lists, for the
proofs below `Krepi.Proofs.Objects.Refinement`. The module imports no
generated definitions and no statement of a target, so it is built once and
not again for every mutant of the code.

- Triples: `spec_iff` (a triple holds exactly when the computation returns
  a value that satisfies the postcondition), `spec_of_eq` and `eq_of_spec`.
- Results: `agrees_ok_ok`, `agrees_err_error`, `agrees_ok_error`,
  `agrees_err_ok`, `agrees_ok_iff`, `agrees_err_iff`, `agrees_of_eq`; and
  `writes_ok_ok`, `writes_err_error`, `writes_ok_error`, `writes_err_ok`,
  `writes_of_eq`, the cases of `Writes`.
- Machine words: `word32_toNat`, `word64_toNat`, `word32_eq_iff`,
  `word64_eq_iff`, `word32_inj`, `word64_inj`, `word32_ofNat_iff`,
  `word64_ofNat_iff`, `u32_lt`, `u64_lt`, `u32_size`, `u64_size`, and
  `u32_cast_usize_val` (a 32-bit word read as a `usize` keeps its value,
  on every platform).
- The platform: `usize_numBits`, `usize_lt`, `usize_size`, what `Usize64`
  gives about the bounds of `usize`, and `usize_entry_le` (the place of a
  capability entry fits a `usize`).
- Lists: `findIdx?_some_of`, `findIdx?_none_of` (the answer of a search
  loop from its exit), `getElem?_map_take` and `take_length_le`.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Aeneas.Data.Coinductive
open Krepi.Statements

namespace Krepi.Proofs.Objects.Refinement

/-! ## Triples -/

unseal Result in
/-- A triple holds exactly when the computation returns a value, neither
failing nor diverging, that satisfies the postcondition. -/
theorem spec_iff {α : Type} {m : Result α} {p : α → Prop} :
    m ⦃ p ⦄ ↔ ∃ a, m = .ok a ∧ p a := by
  constructor
  · intro h
    unfold spec at h
    refine DWP.induction (P := fun (m : ITree RustEffect α) _ => ∃ a, m = Result.ok a ∧ p a)
      ?_ ?_ h
    · intro v s hv; exact ⟨v, rfl, hv⟩
    · intro e k s hw; cases e; exact hw.elim
  · rintro ⟨a, rfl, h⟩; simpa using h

/-- A computation that returns `a` satisfies a postcondition that `a` does. -/
theorem spec_of_eq {α : Type} {m : Result α} {p : α → Prop} {a : α} (h : m = .ok a)
    (hp : p a) : m ⦃ p ⦄ := by
  subst h; simpa using hp

/-- The value of a computation that returns `a` satisfies every postcondition
of a triple that holds. -/
theorem eq_of_spec {α : Type} {m : Result α} {p : α → Prop} {a : α} (h : m = .ok a)
    (hs : m ⦃ p ⦄) : p a := by
  subst h; simpa using hs

/-! ## Results -/

section Agrees

variable {α β ε ε' : Type} {rel : α → β → Prop} {err : ε → ε'}

@[simp] theorem agrees_ok_ok {a : α} {b : β} :
    Agrees rel err (.Ok a) (.ok b) ↔ rel a b := Iff.rfl

@[simp] theorem agrees_err_error {x : ε} {y : ε'} :
    Agrees rel err (.Err x) (.error y) ↔ err x = y := Iff.rfl

@[simp] theorem agrees_ok_error {a : α} {y : ε'} :
    Agrees rel err (.Ok a) (.error y) ↔ False := Iff.rfl

@[simp] theorem agrees_err_ok {x : ε} {b : β} :
    Agrees rel err (.Err x) (.ok b) ↔ False := Iff.rfl

/-- A success agrees exactly with a success of a related value. -/
theorem agrees_ok_iff {a : α} {e : Except ε' β} :
    Agrees rel err (.Ok a) e ↔ ∃ b, e = .ok b ∧ rel a b := by
  cases e <;> simp

/-- A failure agrees exactly with the failure of the mapped error. -/
theorem agrees_err_iff {x : ε} {e : Except ε' β} :
    Agrees rel err (.Err x) e ↔ e = .error (err x) := by
  cases e <;> simp [eq_comm]

/-- Agreement through equal specification results. -/
theorem agrees_of_eq {r : core.result.Result α ε} {e e' : Except ε' β} (he : e = e')
    (h : Agrees rel err r e') : Agrees rel err r e := he ▸ h

end Agrees

section Writes

variable {σ τ α β ε ε' : Type} {repr : σ → τ → Prop} {rel : α → β → Prop}
  {err : ε → ε' → Prop} {s s' : σ}

@[simp] theorem writes_ok_ok {a : α} {t : τ} {b : β} :
    Writes repr rel err s (.Ok a) s' (.ok (t, b)) ↔ rel a b ∧ repr s' t := Iff.rfl

@[simp] theorem writes_err_error {x : ε} {y : ε'} :
    Writes repr rel err s (.Err x) s' (.error y) ↔ err x y ∧ s' = s := Iff.rfl

@[simp] theorem writes_ok_error {a : α} {y : ε'} :
    Writes repr rel err s (.Ok a) s' (.error y) ↔ False := Iff.rfl

@[simp] theorem writes_err_ok {x : ε} {t : τ} {b : β} :
    Writes repr rel err s (.Err x) s' (.ok (t, b)) ↔ False := Iff.rfl

/-- `Writes` through equal specification results. -/
theorem writes_of_eq {r : core.result.Result α ε} {e e' : Except ε' (τ × β)} (he : e = e')
    (h : Writes repr rel err s r s' e') : Writes repr rel err s r s' e := he ▸ h

end Writes

/-! ## Machine words -/

@[simp] theorem word32_toNat (x : U32) : (word32 x).toNat = x.val := by
  simp only [word32, UInt32.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by scalar_tac)

@[simp] theorem word64_toNat (x : U64) : (word64 x).toNat = x.val := by
  simp only [word64, UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by scalar_tac)

theorem word32_eq_iff {x : U32} {n : UInt32} : word32 x = n ↔ x.val = n.toNat := by
  rw [← UInt32.toNat_inj, word32_toNat]

theorem word64_eq_iff {x : U64} {n : UInt64} : word64 x = n ↔ x.val = n.toNat := by
  rw [← UInt64.toNat_inj, word64_toNat]

theorem word32_inj {x y : U32} : word32 x = word32 y ↔ x = y := by
  rw [word32_eq_iff, word32_toNat]
  exact ⟨fun h => UScalar.eq_of_val_eq h, fun h => h ▸ rfl⟩

theorem word64_inj {x y : U64} : word64 x = word64 y ↔ x = y := by
  rw [word64_eq_iff, word64_toNat]
  exact ⟨fun h => UScalar.eq_of_val_eq h, fun h => h ▸ rfl⟩

theorem word32_ofNat_iff {x : U32} {n : Nat} :
    word32 x = UInt32.ofNat n ↔ x.val = n % 2 ^ 32 := by
  rw [word32_eq_iff, UInt32.toNat_ofNat']

theorem word64_ofNat_iff {x : U64} {n : Nat} :
    word64 x = UInt64.ofNat n ↔ x.val = n % 2 ^ 64 := by
  rw [word64_eq_iff, UInt64.toNat_ofNat']

theorem u32_size : U32.size = 2 ^ 32 := by rw [U32.size, U32.numBits]; rfl

theorem u64_size : U64.size = 2 ^ 64 := by rw [U64.size, U64.numBits]; rfl

theorem u32_lt (x : U32) : x.val < 2 ^ 32 := x.hmax

theorem u64_lt (x : U64) : x.val < 2 ^ 64 := x.hmax

/-- A 32-bit word read as a `usize` keeps its value: `usize` has at least 32
bits on every platform. -/
@[simp] theorem u32_cast_usize_val (x : U32) : (UScalar.cast .Usize x).val = x.val :=
  U32.cast_Usize_val_eq x

/-! ## The platform -/

section Platform

variable (h : Usize64)
include h

theorem usize_numBits : Usize.numBits = 64 := by
  rw [Usize.numBits]; exact h

theorem usize_size : Usize.size = 2 ^ 64 := by
  rw [Usize.size, usize_numBits h]

theorem usize_lt (x : Usize) : x.val < 2 ^ 64 := by
  have hx := x.hmax
  have h' : System.Platform.numBits = 64 := h
  rw [UScalarTy.Usize_numBits_eq, h'] at hx; exact hx

/-- The place `p * c + s` of a capability entry, for `p`, `c` and `s` below
`2 ^ 32`, fits a `usize`. -/
theorem usize_entry_le {p c s : Nat} (hp : p < 2 ^ 32) (hc : c < 2 ^ 32) (hs : s < 2 ^ 32) :
    p * c + s ≤ Usize.max := by
  have hm := Nat.mul_le_mul (Nat.le_sub_one_of_lt hp) (Nat.le_sub_one_of_lt hc)
  rw [Usize.max_def, usize_numBits h]
  omega

end Platform

/-! ## Lists -/

/-- The answer of a search that stops at index `i`, the first that holds the
item. -/
theorem findIdx?_some_of {α : Type} {l : List α} {p : α → Bool} {i : Nat} (hi : i < l.length)
    (hp : p l[i] = true) (hbefore : ∀ j (hl : j < l.length), j < i → p l[j] = false) :
    l.findIdx? p = some i := by
  rw [List.findIdx?_eq_some_iff_getElem]
  exact ⟨hi, hp, fun j hj => by simp [hbefore j (by omega) hj]⟩

/-- The answer of a search that passes every index of the list without
finding the item. -/
theorem findIdx?_none_of {α : Type} {l : List α} {p : α → Bool} {i : Nat} (hi : l.length ≤ i)
    (hbefore : ∀ j (hl : j < l.length), j < i → p l[j] = false) :
    l.findIdx? p = none := by
  rw [List.findIdx?_eq_none_iff]
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  simp [hbefore j hj (by omega)]

/-- An item of a prefix of a mapped list. -/
theorem getElem?_map_take {α β : Type} (f : α → β) (l : List α) (n i : Nat) (h : i < n) :
    ((l.take n).map f)[i]? = (l[i]?).map f := by
  rw [List.getElem?_map, List.getElem?_take_of_lt h]

/-- A prefix of a list at least as long as the list is the list. -/
theorem take_length_le {α : Type} {l : List α} {n : Nat} (h : l.length ≤ n) : l.take n = l :=
  List.take_of_length_le h

end Krepi.Proofs.Objects.Refinement
