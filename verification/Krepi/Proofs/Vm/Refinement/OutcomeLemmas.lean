module

public import Krepi.Proofs.Vm.Refinement.RowsLemmas
import Krepi.Proofs.Vm.Refinement.TryLemmas
import Mathlib.Util.CountHeartbeats

/-!
# VM: the outcome of a step

How a step of `release` or of `acknowledge` goes on: `outcome_of_eq`, with a plan in flight, with
the end of the region or with a further call; and what follows from the outcome, the set of the rows
in use (`used_after_spec`) and the links of the items that are written (`links_of_eq`).
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Vm Krepi.Spec.Vm
open Krepi.Statements Krepi.Statements.Vm
open Krepi.Proofs.Objects.Refinement (spec_iff)
open Krepi.Proofs.Vm.Refinement.TryLemmas

namespace Krepi.Proofs.Vm.Refinement.RowsLemmas

/-- `outcome_of`: a plan is in flight, or the region is released, or the call stops. -/
theorem outcome_of_eq (c : vm.Cursor) (row : vm.Row) : vm.checks.outcome_of c row =
    ok (match c with
      | .None => if row.pages.val ≤ row.progress.val ∨ row.count.val = 0 then .Released
          else .Stopped
      | _ => .Planned) := by
  cases c <;> simp only [vm.checks.outcome_of, in_flight_eq, is_released_eq, bind_ok,
    Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
  split <;> rfl

/-- `used_after`: the set of the rows in use, without that of a released region. -/
theorem used_after_spec (used : Array U64 4#usize) {link : U32} (h0 : 0 < link.val)
    (h : link.val ≤ 256) (outcome : vm.checks.Outcome) :
    vm.checks.used_after used link outcome ⦃ v => match outcome with
      | .Released => ∀ k, bitAt v k = (bitAt used k ^^ decide (k = link.val - 1))
      | _ => v = used ⦄ := by
  cases outcome with
  | Released =>
    obtain ⟨i, hi, vi⟩ := spec_iff.1 (index_spec link h0)
    obtain ⟨v, hv, k⟩ := spec_iff.1 (removed_spec used i (show i.val < 64 * 4 by omega))
    refine spec_iff.2 ⟨v, ?_, fun j => ?_⟩
    · rw [vm.checks.used_after, hi, bind_ok, hv]
    · rw [k j, show i.val = link.val - 1 by omega]
  | _ => exact spec_iff.2 ⟨used, rfl, rfl⟩

/-- The links that `links_of` gives: the VM head and the row, and the neighbours of the row of a
released region. -/
def linksOf (link : U32) (row : vm.Row) : vm.checks.Outcome → List U32
  | .Released => [0#u32, link, row.previous, row.next]
  | _ => [0#u32, link, link, link]

theorem links_of_eq (link : U32) (row : vm.Row) (outcome : vm.checks.Outcome) :
    ∃ v, vm.operations.links_of link row outcome = ok v ∧ v.val = linksOf link row outcome := by
  cases outcome <;> refine ⟨_, rfl, ?_⟩ <;> rw [no_row_eq] <;> rfl

end Krepi.Proofs.Vm.Refinement.RowsLemmas
