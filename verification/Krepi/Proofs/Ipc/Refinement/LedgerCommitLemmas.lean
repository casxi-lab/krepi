module

public import Krepi.Proofs.Ipc.Refinement.LedgerCopiesLemmas
public import Krepi.Proofs.Ipc.Refinement.PlacesLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Ipc.Refinement.LedgerValuesLemmas

/-!
# IPC: the write-back of the ledger

The functions that write the copies of the ledger back into its record table,
each as one equation `f l = ok v` on every path: `write_back_eq`,
`copies_commit_eq` and `ledger_commit_eq`, the value of a commit being
`written l`. For shaped copies the committed ledger reads as before
(`readRecord_written`), holds no copy (`atOf_written`) and stands for the same
state (`stateRepr_written`); a ledger at rest stays as it is (`written_rest`).
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open KrepiGen.Ipc Krepi.Spec.BudgetLedger
open Krepi.Statements.Ipc (placeOf rawAt)
open Krepi.Statements.Ipc.Ledger
open Krepi.Statements.Ipc.Objects (tableOf)
open Krepi.Proofs.Ipc.Refinement.CopiesLemmas

namespace Krepi.Proofs.Ipc.Refinement.LedgerLemmas

/-- The ledger with its copies written back. -/
def written (l : ledger.Ledger) : ledger.Ledger :=
  { l with
    classes := l.copies.classes
    unallocated := l.copies.unallocated
    root := l.copies.root
    records := stored l.records
      ((l.copies.slots.val.zip l.copies.records.val).take l.copies.len.val)
    copies := { l.copies with
      «at» := zeroed l.copies.at (l.copies.slots.val.take l.copies.len.val)
      len := 0#usize } }

/-- The write of one copy, behind the test of its slot. -/
theorem write_copy (R : Std.Array ledger.Record 256#usize) (A : Std.Array U8 256#usize)
    (c : Std.Array ledger.Record 64#usize) {i : Usize} (h : i < 64#usize) (j : Usize) :
    (if j < 256#usize then do
      let r ← Array.index_usize c i
      let a ← Array.update R j r
      let b ← Array.update A j 0#u8
      ok (a, b)
    else ok (R, A)) = ok (R.set j (c.val.getD i.val ledger.CLEARED), A.set j 0#u8) := by
  by_cases hj : j < 256#usize
  · simp only [hj, ↓reduceIte, read_getD c h ledger.CLEARED, update_eq _ hj, bind_ok]
  · simp only [hj, ↓reduceIte, set_beyond _ hj]

/-- `write_back`: the table takes the copies, and their index forgets them. -/
theorem write_back_eq (l : ledger.Ledger) : ledger.copies.write_back l = ok { l with
    records := stored l.records
      ((l.copies.slots.val.zip l.copies.records.val).take l.copies.len.val)
    copies := { l.copies with
      «at» := zeroed l.copies.at (l.copies.slots.val.take l.copies.len.val) } } := by
  have h := loop_places (body := ledger.copies.write_back_loop.body)
    (fun k => { l with
      records := stored l.records ((l.copies.slots.val.zip l.copies.records.val).take k)
      copies := { l.copies with «at» := zeroed l.copies.at (l.copies.slots.val.take k) } })
    (fun l => (l.epoch, l.period, l.caps, l.margin, l.classes, l.unallocated, l.root, l.records,
      l.copies.classes, l.copies.unallocated, l.copies.root, l.copies.at, l.copies.slots,
      l.copies.records, l.copies.len)) l.copies.len ledger_stage_eq (fun _ _ => rfl) fun i h => by
      have hl : ∀ {α : Type} (v : Std.Array α 64#usize), i.val < v.val.length := fun v => by
        rw [v.property]; exact h
      simp only [records_eq, read_getD _ h 0#u32, lift, bind_ok, write_copy _ _ _ h,
        uncurry_apply_pair, next_eq h, zeroed_succ _ (hl _) 0#u32,
        stored_succ _ (hl _) (hl _) 0#u32 ledger.CLEARED]
  rw [take_steps l.copies.slots.property, take_steps (by simp)] at h
  exact bind_of_eq h rfl

theorem copies_commit_eq (l : ledger.Ledger) : ledger.copies.commit l = ok (written l) := by
  unfold ledger.copies.commit
  exact bind_of_eq (write_back_eq _) rfl

/-- `Ledger::commit`: the ledger with its copies written back. -/
theorem ledger_commit_eq (l : ledger.Ledger) : ledger.Ledger.commit l = ok (written l) := by
  unfold ledger.Ledger.commit
  exact copies_commit_eq l

/-! ## What the committed ledger stands for -/

variable {l : ledger.Ledger} {t : objects.ObjectTable} {s : State}

/-- The copies of a committed ledger hold no slot. -/
theorem atOf_written (h : Shaped l.copies) (i : Nat) : atOf (written l).copies i = 0 :=
  zeroed_rest h l.copies.slots.property i

theorem readRecord_raw (l : ledger.Ledger) (i : Nat) : readRecord l i =
    recordOf (rawAt (placeOf l.copies.at i) l.records.val l.copies.records.val i
      ledger.CLEARED) := by
  have h := rawAt_map recordOf (placeOf l.copies.at i) l.records.val l.copies.records.val i
    ledger.CLEARED
  rw [cleared_eq] at h
  exact h

theorem readRecord_written (h : Shaped l.copies) (i : Nat) :
    readRecord (written l) i = readRecord l i := by
  rw [readRecord_raw, readRecord_raw]
  exact congrArg recordOf
    (raw_written h l.copies.slots.property l.records l.copies.records _ i _)

theorem stateRepr_written (hs : StateRepr l t s) : StateRepr (written l) t s where
  table_eq := hs.table_eq
  ledger_eq := hs.ledger_eq
  length_eq := hs.length_eq
  capacity_le := hs.capacity_le
  record_eq i := (readRecord_written hs.shaped i).trans (hs.record_eq i)
  shaped := rest_shaped (atOf_written hs.shaped) _

/-- A ledger without copies, whose totals are those of the last write-back,
is as its write-back leaves it. -/
theorem written_rest (h : l.copies.len.val = 0) (hc : l.copies.classes = l.classes)
    (hu : l.copies.unallocated = l.unallocated) (hr : l.copies.root = l.root) :
    written l = l := by
  unfold written
  rw [h, List.take_zero, List.take_zero]
  obtain ⟨e, p, c, m, cl, un, ro, re, ⟨cl', un', ro', a, sl, re', len⟩⟩ := l
  obtain rfl : len = 0#usize := UScalar.eq_of_val_eq h
  cases hc; cases hu; cases hr
  rfl

/-- The relation of the ledger on another object table with as many threads. -/
theorem stateRepr_table {t' : objects.ObjectTable} (hs : StateRepr l t s)
    (hc : (tableOf t').capacity .thread = s.table.capacity .thread) :
    StateRepr l t' { s with table := tableOf t' } where
  table_eq := rfl
  ledger_eq := hs.ledger_eq
  length_eq := hs.length_eq.trans hc.symm
  capacity_le := hc.symm ▸ hs.capacity_le
  record_eq := hs.record_eq
  shaped := hs.shaped

end Krepi.Proofs.Ipc.Refinement.LedgerLemmas
