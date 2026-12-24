module

public import Krepi.Spec.Dispatch.Syscall
import Mathlib.Util.CountHeartbeats

/-!
# Dispatch: the results of the dispatch function

What `syscall` gives, by the row that the table has for the version 1 and the
number of a call:

- `syscall_noRow`: with the immediate 0 and the version 1, a call whose number
  has no row, or is 0 or above `0xFFFF`, is refused;
- `syscall_row`: with a row in a well-formed table, a call is accepted when `x6`
  and the argument registers that the row does not use are 0, and refused
  otherwise;
- `syscall_ok`: a call that is accepted reaches the operation of the row that the
  search finds for the version 1 and its number.

The search of a row (`Table.row?`) and the list of unused registers
(`Row.unused`) are unfolded here only. Mathlib is imported so that the gate
counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Dispatch

open Krepi.Spec.Dispatch

/-- When no two rows have the same key, the search finds a row of the table by its
version and its number. -/
private theorem row?_of_mem {t : Table α} (hk : (t.map fun r => (r.version, r.number)).Nodup)
    {row : Row α} (hm : row ∈ t) : t.row? row.version row.number = some row := by
  induction t with
  | nil => cases hm
  | cons a t ih =>
    rw [List.map_cons, List.nodup_cons] at hk
    rw [Table.row?, List.find?_cons]
    rcases List.mem_cons.1 hm with rfl | hm
    · simp
    · split
      · next h =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        exact (hk.1 (List.mem_map.2 ⟨row, hm, by rw [h.1, h.2]⟩)).elim
      · exact ih hk.2 hm

/-- With the immediate 0 and the version 1, a call whose number is above `0xFFFF`, is
0 or has no row of the version 1 is refused with `UNSUPPORTED_OPERATION`. -/
theorem syscall_noRow {t : Table α} {r : Registers} (h7 : r.x7 = 1)
    (h : 0xFFFF < r.x8 ∨ r.x8 = 0 ∨ ∀ row ∈ t, row.version = 1 → row.number ≠ r.x8) :
    syscall t 0 r = .error .unsupportedOperation := by
  rw [syscall, VERSION, ite_eq_right (not_not_intro rfl), ite_eq_right (not_not_intro h7)]
  split
  · rfl
  · next h8 =>
    have hr : t.row? r.x7 r.x8 = none := by
      simpa [Table.row?, h7] using (or_assoc.2 h).resolve_left h8
    simp only [hr]

/-- In a well-formed table, with the immediate 0, the version 1 and the number of a
row of the version 1, the call reaches the operation of the row with the values of
the registers that it uses when `x6` and the registers that it does not use are 0,
and is refused with `INVALID_ARGUMENT` otherwise. -/
theorem syscall_row {t : Table α} (hw : t.WellFormed) {r : Registers} (h7 : r.x7 = 1)
    {row : Row α} (hm : row ∈ t) (hv : row.version = 1) (hn : row.number = r.x8) :
    syscall t 0 r = if r.x6 = 0 ∧ ∀ i : Fin 6, i ∉ row.uses → r.args[i] = 0
      then .ok ⟨row.operation, row.uses.map fun i => r.args[i]⟩ else .error .invalidArgument := by
  have hr : t.row? r.x7 r.x8 = some row := by
    simpa only [hv, hn, h7] using row?_of_mem hw.1 hm
  have h8 : ¬ (0xFFFF < r.x8 ∨ r.x8 = 0) := by
    obtain ⟨h₁, h₂⟩ := hw.2.1 row hm
    rw [hn] at h₁ h₂
    rintro (h | h)
    · exact UInt64.not_lt.2 h₂ h
    · rw [h] at h₁
      exact absurd h₁ (by decide)
  have hu : (row.unused.any fun i => r.args[i] != 0) = true ↔
      ¬ ∀ i : Fin 6, i ∉ row.uses → r.args[i] = 0 := by simp [Row.unused]
  rw [syscall, VERSION, ite_eq_right (not_not_intro rfl), ite_eq_right (not_not_intro h7),
    ite_eq_right h8, hr]
  dsimp only
  by_cases h6 : r.x6 = 0
  · rw [ite_eq_right (not_not_intro h6)]
    by_cases ha : ∀ i : Fin 6, i ∉ row.uses → r.args[i] = 0
    · rw [ite_eq_right (mt hu.1 (not_not_intro ha)), ite_eq_left (And.intro h6 ha)]
    · rw [ite_eq_left (hu.2 ha), ite_eq_right (mt And.right ha)]
  · rw [ite_eq_left h6, ite_eq_right (mt And.left h6)]

/-- For a call that is accepted, the search with the version 1 and its number finds a
row, which is in the table and has that version, that number and the operation of the
decoded call. -/
theorem syscall_ok {t : Table α} {immediate : UInt16} {r : Registers} {c : Call α}
    (h : syscall t immediate r = .ok c) :
    ∃ row, t.row? 1 r.x8 = some row ∧ (row ∈ t ∧ row.version = 1 ∧ row.number = r.x8) ∧
      row.operation = c.operation := by
  rw [syscall] at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i h7
  split at h
  · cases h
  split at h
  · cases h
  rename_i row hr
  split at h
  · cases h
  split at h
  · cases h
  cases h
  rw [show r.x7 = 1 from Decidable.of_not_not h7] at hr
  exact ⟨row, hr, ⟨List.mem_of_find?_eq_some hr, by simpa using List.find?_some hr⟩, rfl⟩

end Krepi.Proofs.Dispatch
