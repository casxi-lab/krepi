module

public import Krepi.Proofs.Vm.Refinement.OutcomeLemmas
public import Krepi.Proofs.Vm.Refinement.WalkLemmas
import Krepi.Proofs.Vm.Refinement.TryLemmas
import Mathlib.Util.CountHeartbeats

/-!
# VM: the parts of an acknowledgement

The functions of `vm/acknowledge.rs` below `check`, `write_settled` and `acknowledge`, each on every
path on which it returns, but for `credit`, whose theorems are in `StageLemmas`. What the code
decides without a write is a function of its values: `zeroedRow`, `zeroedFrame`, `endingOf`,
`returnedOf`. The next cursor is `Follows`, by the results of the functions that read the table set
and the chain. Of the functions that write, `write_row` does nothing for the link of no row, writes
the row of a region that stays, and is `leave` for one that is released; `return_frame` is
`give_back`, or nothing without a frame.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Vm
open Krepi.Statements.Vm
open Krepi.Proofs.Objects.Refinement (spec_iff spec_of_eq)
open Krepi.Proofs.Vm.Refinement.RowsLemmas Krepi.Proofs.Vm.Refinement.TryLemmas
open Krepi.Proofs.Vm.Refinement.TablesLemmas (LowerTables)

namespace Krepi.Proofs.Vm.Refinement.EntryLemmas

variable {tables : LowerTables} {base : U64} {bits : U8} {pool : vm.Pool}
  {regions : vm.Regions} {rows : Slice vm.Row}

/-! ## The step -/

/-- `step_of`: the plan of the cursor, or the result of the outcome. -/
theorem step_of_eq (tables : LowerTables) (base : U64) (bits : U8)
    (cursor : vm.Cursor) (outcome : vm.checks.Outcome) :
    vm.acknowledge.step_of tables base bits cursor outcome = match outcome with
      | .Planned => vm.operations.plan tables base bits cursor
      | .Stopped => ok (.Ok .Again, tables)
      | _ => ok (.Ok .Done, tables) := by
  cases outcome <;> rfl

/-! ## The page whose frame returns -/

theorem no_row_iff (link : U32) : link = vm.regions.NO_ROW ↔ link.val = 0 := by
  rw [no_row_eq]
  exact ⟨fun h => congrArg UScalar.val h, fun h => UScalar.eq_of_val_eq h⟩

theorem count_less (x : U64) (h : 1 ≤ x.val) : ∃ y, x - 1#u64 = ok y ∧ y.val + 1 = x.val := by
  obtain ⟨y, hy, hv⟩ := spec_iff.1 (UScalar.sub_spec (x := x) (y := 1#u64) h)
  refine ⟨y, hy, ?_⟩
  have := hv.1
  scalar_tac

/-- The row that counts the page whose zero plan was in flight, or no row. -/
def zeroedRow : vm.Cursor → U32
  | .Decommit work true | .Release work true => work.row
  | _ => vm.regions.NO_ROW

/-- The frame whose zero plan was in flight. -/
def zeroedFrame : vm.Cursor → Option U64
  | .Decommit work true | .Release work true => some work.frame
  | .Revoke frame _ => some frame
  | _ => none

/-- `zeroed_page`: the row and the frame of a page whose zero plan was in flight. -/
theorem zeroed_page_eq (work : vm.Work) (zeroing : Bool) :
    vm.acknowledge.zeroed_page work zeroing =
      ok (if zeroing then (work.row, some work.frame) else (vm.regions.NO_ROW, none)) := by
  cases zeroing <;> rfl

/-- `zeroed`: the row and the frame of the cursor. -/
theorem zeroed_eq (executed : vm.Cursor) :
    vm.acknowledge.zeroed executed = ok (zeroedRow executed, zeroedFrame executed) := by
  cases executed with
  | Decommit work zeroing => cases zeroing <;> rfl
  | Release work zeroing => cases zeroing <;> rfl
  | _ => rfl

/-- `with_page_less` for the link of no row: an empty row. -/
theorem with_page_less_none {link : U32} (h : link = vm.regions.NO_ROW) :
    vm.acknowledge.with_page_less rows link = ok vm.regions.Row.EMPTY := by
  rw [vm.acknowledge.with_page_less, ite_eq_left h]

/-- `with_page_less` for the link of a row whose count is not 0: the row with a page less. -/
theorem with_page_less_row {link : U32} {row : vm.Row} (h : rowAt rows link.val = some row)
    (hc : 1 ≤ row.count.val) : ∃ n, vm.acknowledge.with_page_less rows link =
      ok { row with count := n } ∧ n.val + 1 = row.count.val := by
  obtain ⟨n, hn, hv⟩ := count_less row.count hc
  have h0 : ¬ link = vm.regions.NO_ROW := fun o =>
    Nat.ne_of_gt (rowAt_some h).1 ((no_row_iff link).1 o)
  refine ⟨n, ?_, hv⟩
  rw [vm.acknowledge.with_page_less, ite_eq_right h0]
  exact (read_row h _).trans (by simp only [hn, bind_ok])

/-! ## The outcome -/

/-- `planned_or`: another plan is in flight, or the outcome. -/
theorem planned_or_eq (cursor : vm.Cursor) (outcome : vm.checks.Outcome) :
    vm.acknowledge.planned_or cursor outcome =
      ok (match cursor with | .None => outcome | _ => .Planned) := by
  cases cursor <;>
    simp only [vm.acknowledge.planned_or, in_flight_eq, bind_ok, Bool.false_eq_true, ↓reduceIte]

/-- What becomes of the region without a next plan, by the cursor that was in flight. -/
def endOf (executed : vm.Cursor) (region : vm.Row) : vm.checks.Outcome :=
  match executed with
  | .Release .. =>
    if region.pages.val ≤ region.progress.val ∨ region.count.val = 0 then .Released else .Stopped
  | .Revoke .. => .Stopped
  | _ => .Done

/-- What becomes of the region, by the next cursor. -/
def endingOf (executed next : vm.Cursor) (region : vm.Row) : vm.checks.Outcome :=
  match next with
  | .None => endOf executed region
  | _ => .Planned

/-- `ending`: the outcome by the two cursors. -/
theorem ending_eq (executed next : vm.Cursor) (region : vm.Row) :
    vm.acknowledge.ending executed next region = ok (endingOf executed next region) := by
  cases executed <;> simp only [vm.acknowledge.ending, planned_or_eq, outcome_of_eq] <;>
    cases next <;> rfl

/-- An outcome that keeps the region keeps the set of the rows in use. -/
theorem used_after_same {outcome : vm.checks.Outcome} (h : outcome ≠ .Released)
    (used : Std.Array U64 4#usize) (link : U32) :
    vm.checks.used_after used link outcome = ok used := by
  cases outcome <;> first | exact absurd rfl h | rfl

/-- An outcome that keeps the region writes its row, and no neighbour. -/
theorem linksOf_same {outcome : vm.checks.Outcome} (h : outcome ≠ .Released) (link : U32)
    (region : vm.Row) :
    (linksOf link region outcome).map (·.val) = [0, link.val, link.val, link.val] := by
  cases outcome <;> first | exact absurd rfl h | rfl

/-! ## The rows -/

/-- `write_row` for the link of no row: nothing. -/
theorem write_row_none {link : U32} (h : link = vm.regions.NO_ROW) (region : vm.Row)
    (outcome : vm.checks.Outcome) :
    vm.acknowledge.write_row regions rows link region outcome = ok (regions, rows) := by
  rw [vm.acknowledge.write_row.eq_def, ite_eq_left h]

/-- `write_row` for a region that stays: its row. -/
theorem write_row_same {link : U32} {outcome : vm.checks.Outcome} (h : outcome ≠ .Released)
    (hk : 0 < link.val ∧ link.val ≤ rows.val.length) (region : vm.Row) :
    ∃ i : Usize, i.val + 1 = link.val ∧
      vm.acknowledge.write_row regions rows link region outcome =
        ok (regions, rows.set i region) := by
  obtain ⟨i, hi, hv⟩ := spec_iff.1 (index_spec link hk.1)
  have hu := slice_update_eq rows i region (show i.val < rows.val.length by omega)
  have h0 : ¬ link = vm.regions.NO_ROW := fun o => Nat.ne_of_gt hk.1 ((no_row_iff link).1 o)
  refine ⟨i, hv, ?_⟩
  rw [vm.acknowledge.write_row.eq_def, ite_eq_right h0]
  cases outcome with
  | Released => exact absurd rfl h
  | _ => simp only [hi, hu, bind_ok]

/-- `write_row` for a region that is released: it leaves the table. -/
theorem write_row_released {link : U32} (h : 0 < link.val) (region : vm.Row) :
    vm.acknowledge.write_row regions rows link region .Released =
      vm.regions.leave regions rows link region := by
  have h0 : ¬ link = vm.regions.NO_ROW := fun o => Nat.ne_of_gt h ((no_row_iff link).1 o)
  simp only [vm.acknowledge.write_row, ite_eq_right h0]

/-! ## The frame -/

/-- What `returned` gives for the word `w` of the kind of the frame: 1 for a committed frame and 2
for a loaded one. -/
def returnedOf (w : U32) :
    Option U64 → core.result.Result (Option vm.acknowledge.Returned) vm.Error
  | none => .Ok none
  | some frame =>
    if w = vm.pool.COMMITTED then .Ok (some ⟨frame, .CommittedPages⟩)
    else if w = vm.pool.LOADED then .Ok (some ⟨frame, .LoadedPages⟩)
    else .Err .InvalidState

/-- `returned`: the frame with the item of its kind, or the refusal. -/
theorem returned_spec {frame : Option U64} {w : U32}
    (h : ∀ a, frame = some a → vm.pool.Pool.kind pool a = ok w) :
    vm.acknowledge.returned pool frame ⦃ r pool' back =>
      r = returnedOf w frame ∧ pool' = pool ∧ PoolInPlace pool pool back ⦄ := by
  have hp := poolInPlace_refl pool
  cases frame with
  | none => exact spec_of_eq rfl ⟨rfl, rfl, hp⟩
  | some a =>
    have hk := h a rfl
    by_cases h1 : w = vm.pool.COMMITTED
    · simp only [vm.acknowledge.returned, hk, bind_ok, returnedOf, ite_eq_left h1]
      exact spec_of_eq rfl ⟨rfl, rfl, hp⟩
    · by_cases h2 : w = vm.pool.LOADED
      · simp only [vm.acknowledge.returned, hk, bind_ok, returnedOf, ite_eq_right h1,
          ite_eq_left h2]
        exact spec_of_eq rfl ⟨rfl, rfl, hp⟩
      · simp only [vm.acknowledge.returned, hk, bind_ok, returnedOf, ite_eq_right h1,
          ite_eq_right h2]
        exact spec_of_eq rfl ⟨rfl, rfl, hp⟩

/-- `return_frame`: the pool as it was, or that of `give_back`, with any fact `R` of it. -/
theorem return_frame_spec {slot : U32} {frame : Option vm.acknowledge.Returned}
    {R : vm.Pool → Prop} (h : match frame with
      | none => R pool
      | some b => vm.pool.Pool.give_back pool slot b.frame ⦃ pool' back =>
          PoolInPlace pool pool' back ∧ R pool' ⦄) :
    vm.acknowledge.return_frame pool slot frame ⦃ pool' back =>
      PoolInPlace pool pool' back ∧ R pool' ⦄ := by
  cases frame with
  | none => exact spec_of_eq rfl ⟨poolInPlace_refl pool, h⟩
  | some b =>
    have h : vm.pool.Pool.give_back pool slot b.frame ⦃ pool' back =>
      PoolInPlace pool pool' back ∧ R pool' ⦄ := h
    obtain ⟨⟨pool', back⟩, hx, hb, hr⟩ := spec_iff.1 h
    simp only [vm.acknowledge.return_frame, hx, bind_ok, uncurry_apply_pair]
    exact spec_of_eq rfl ⟨poolInPlace_handed (poolInPlace_given hb pool'), hr⟩

/-! ## The next cursor -/

/-- What follows the cursor in flight, by the results of `find`, `previous` and `next`: the cursor
of the next plan, none at the end, or a refusal. -/
def Follows (tables : LowerTables) (base : U64) (bits : U8)
    (pool : vm.Pool) : vm.Cursor → core.result.Result vm.Cursor vm.Error → Prop
  | .None, r => r = .Err .InvalidState
  | .Commit work, r => (work.stop.val ≤ work.next.val ∧ r = .Ok .None) ∨
      (work.next.val < work.stop.val ∧ ∃ o, vm.pool.Pool.previous pool work.frame = ok o ∧
        match o with
        | none => r = .Err .InvalidState
        | some frame => ∃ n : U64, n.val = work.next.val + 1 ∧
            r = .Ok (.Commit { work with next := n, frame := frame }))
  | .Decommit work true, r => ∃ o, vm.checks.find tables base bits work none = ok o ∧
      r = .Ok (o.elim .None (.Decommit · false))
  | .Decommit work false, r => r = .Ok (.Decommit work true)
  | .Mprotect work kind true, r =>
      ∃ o, vm.checks.find tables base bits work (some kind) = ok o ∧
        r = .Ok (o.elim .None (.Mprotect · kind false))
  | .Mprotect work kind false, r => r = .Ok (.Mprotect work kind true)
  | .Release work true, r => ∃ o, vm.checks.find tables base bits work none = ok o ∧
      r = .Ok (o.elim .None (.Release · false))
  | .Release work false, r => r = .Ok (.Release work true)
  | .Revoke frame left, r => ∃ o, vm.pool.Pool.next pool frame = ok o ∧ match o with
      | none => r = .Ok .None
      | some g => (left.val ≤ 1 ∧ r = .Ok .None) ∨
          ∃ n : U64, n.val + 1 = left.val ∧ 1 ≤ n.val ∧ r = .Ok (.Revoke g n)

/-- `after_map`: the next page of a commit, with the frame linked before that of the page. -/
theorem after_map_spec {work : vm.Work} {r : core.result.Result vm.Cursor vm.Error}
    (h : Follows tables base bits pool (.Commit work) r) :
    vm.acknowledge.after_map pool work ⦃ r' pool' back =>
      r' = r ∧ pool' = pool ∧ PoolInPlace pool pool back ⦄ := by
  have hp := poolInPlace_refl pool
  rcases h with ⟨le, rfl⟩ | ⟨lt, o, ho, k⟩
  · rw [vm.acknowledge.after_map, ite_eq_left (show work.next ≥ work.stop from le)]
    exact spec_of_eq rfl ⟨rfl, rfl, hp⟩
  · rw [vm.acknowledge.after_map,
      ite_eq_right (show ¬ work.next ≥ work.stop from Nat.not_le.2 lt), ho, bind_ok]
    cases o with
    | none =>
      obtain rfl : r = .Err .InvalidState := k
      exact spec_of_eq rfl ⟨rfl, rfl, hp⟩
    | some frame =>
      obtain ⟨n, hn, rfl⟩ := k
      obtain ⟨m, hm, hv⟩ := spec_iff.1 (U64.add_spec (x := work.next) (y := 1#u64) (by scalar_tac))
      have hv : m.val = work.next.val + 1 := hv
      obtain rfl : n = m := UScalar.eq_of_val_eq (hn.trans hv.symm)
      simp only [hm, bind_ok]
      exact spec_of_eq rfl ⟨rfl, rfl, hp⟩

/-- `after_zeroing`: the next frame of a step of a revocation, the one linked after the frame. -/
theorem after_zeroing_spec {frame left : U64} {r : core.result.Result vm.Cursor vm.Error}
    (h : Follows tables base bits pool (.Revoke frame left) r) :
    vm.acknowledge.after_zeroing pool frame left ⦃ cursor pool' back =>
      r = .Ok cursor ∧ pool' = pool ∧ PoolInPlace pool pool back ⦄ := by
  have hp := poolInPlace_refl pool
  obtain ⟨o, ho, k⟩ := h
  rw [vm.acknowledge.after_zeroing, ho, bind_ok]
  cases o with
  | none =>
    obtain rfl : r = .Ok .None := k
    exact spec_of_eq rfl ⟨rfl, rfl, hp⟩
  | some g =>
    rcases k with ⟨le, rfl⟩ | ⟨n, hn, h1, rfl⟩
    · simp only [ite_eq_right (show ¬ left > 1#u64 from Nat.not_lt.2 le)]
      exact spec_of_eq rfl ⟨rfl, rfl, hp⟩
    · obtain ⟨m, hm, hv⟩ := count_less left (by omega)
      obtain rfl : n = m := UScalar.eq_of_val_eq (by omega)
      simp only [ite_eq_left (show left > 1#u64 from (show 1 < left.val by omega)), hm, bind_ok]
      exact spec_of_eq rfl ⟨rfl, rfl, hp⟩

/-- `following`: what `Follows` says, for the cursor in flight. -/
theorem following_spec {cursor : vm.Cursor} {r : core.result.Result vm.Cursor vm.Error}
    (h : Follows tables base bits pool cursor r) :
    vm.acknowledge.following tables base bits pool cursor ⦃ r' pool' back =>
      r' = r ∧ pool' = pool ∧ PoolInPlace pool pool back ⦄ := by
  have hp := poolInPlace_refl pool
  cases cursor with
  | None =>
    obtain rfl : r = .Err .InvalidState := h
    exact spec_of_eq rfl ⟨rfl, rfl, hp⟩
  | Commit work =>
    obtain ⟨⟨r', pool', back⟩, hx, e1, e2, hb⟩ := spec_iff.1 (after_map_spec h)
    simp only [vm.acknowledge.following, hx, bind_ok, uncurry_apply_pair]
    exact spec_of_eq rfl ⟨e1, e2, poolInPlace_handed hb⟩
  | Decommit work zeroing =>
    cases zeroing with
    | false =>
      obtain rfl : r = .Ok (.Decommit work true) := h
      exact spec_of_eq rfl ⟨rfl, rfl, hp⟩
    | true =>
      obtain ⟨o, ho, rfl⟩ := h
      simp only [vm.acknowledge.following, ↓reduceIte, ho, bind_ok]
      cases o <;> exact spec_of_eq rfl ⟨rfl, rfl, hp⟩
  | Mprotect work kind mapping =>
    cases mapping with
    | false =>
      obtain rfl : r = .Ok (.Mprotect work kind true) := h
      exact spec_of_eq rfl ⟨rfl, rfl, hp⟩
    | true =>
      obtain ⟨o, ho, rfl⟩ := h
      simp only [vm.acknowledge.following, ↓reduceIte, ho, bind_ok]
      cases o <;> exact spec_of_eq rfl ⟨rfl, rfl, hp⟩
  | Release work zeroing =>
    cases zeroing with
    | false =>
      obtain rfl : r = .Ok (.Release work true) := h
      exact spec_of_eq rfl ⟨rfl, rfl, hp⟩
    | true =>
      obtain ⟨o, ho, rfl⟩ := h
      simp only [vm.acknowledge.following, ↓reduceIte, ho, bind_ok]
      cases o <;> exact spec_of_eq rfl ⟨rfl, rfl, hp⟩
  | Revoke frame left =>
    obtain ⟨⟨cursor, pool', back⟩, hx, e1, e2, hb⟩ := spec_iff.1 (after_zeroing_spec h)
    simp only [vm.acknowledge.following, hx, bind_ok, uncurry_apply_pair]
    exact spec_of_eq rfl ⟨e1.symm, e2, poolInPlace_handed hb⟩

end Krepi.Proofs.Vm.Refinement.EntryLemmas
