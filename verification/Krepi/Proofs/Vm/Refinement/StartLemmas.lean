module

public import Krepi.Proofs.Vm.Refinement.PlanLemmas
public import Krepi.Proofs.Vm.Refinement.RowsLemmas
public import Krepi.Proofs.Vm.Refinement.StageLemmas
import Krepi.Proofs.Vm.Refinement.TryLemmas
import Mathlib.Util.CountHeartbeats

/-!
# VM: the start of an operation

`operations.start` writes the VM head with the cursor of an operation and gives its first plan:
`start_cases` for any cursor, by the result of `operations.plan`, and `start_spec` for the cursor of
an operation that the specification starts, the whole success of a `decommit` and of an `mprotect`
that changes a page. `operations_start_refused` has the write-back that is refused, with any buffer.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Vm Krepi.Spec.Vm
open Krepi.Spec.Objects (WriteSet)
open Krepi.SpecProperties.Vm (Represents)
open Krepi.Statements Krepi.Statements.Vm Krepi.Statements.Vm.Objects Krepi.Statements.Vm.PageTables
open Krepi.Proofs.Objects.Refinement (spec_iff)
open Krepi.Proofs.Vm.FitsLemmas (withCursor)
open Krepi.Proofs.Vm.OperationLemmas (spaceAt_self)
open Krepi.Proofs.Vm.Refinement.ObjectsLemmas Krepi.Proofs.Vm.Refinement.RowsLemmas
open Krepi.Proofs.Vm.Refinement.TablesLemmas Krepi.Proofs.Vm.Refinement.TryLemmas

namespace Krepi.Proofs.Vm.Refinement.EntryLemmas

variable {t : objects.ObjectTable} {regions : vm.Regions} {rows : Slice vm.Row}
  {tables tables₁ : LowerTables} {base : U64} {bits : U8}
  {buffer : objects.WriteSet} {process : objects.ObjectRef} {cursor : vm.Cursor}

/-- `start` with any buffer, when the write-back is refused, as by a full buffer: that error, the VM
head and the tables as they were, and the buffer emptied. -/
theorem operations_start_refused {t₁ : objects.ObjectTable}
    {b₁ : objects.ObjectTable → objects.ObjectTable} {ws : objects.WriteSet}
    {audit au : objects.Audit} {point : objects.FaultPoint} {e : vm.Error}
    (h : vm.operations.write t buffer audit process.slot vm.operations.HEAD point =
      ok (.Err e, t₁, b₁, ws, au)) (hb : InPlace t b₁) :
    ∃ back, vm.operations.start t regions tables base bits buffer audit process cursor point =
      ok (.Err e, t₁, back, regions, tables, { ws with len := 0#usize }, au) ∧ InPlace t back :=
  ⟨_, by simp only [vm.operations.start, h, bind_ok, uncurry_apply_pair, kept_err, branch_err,
    from_residual_err], inPlace_handed hb⟩

/-- `start` with the plan `q` of the cursor and an empty buffer: an armed point refuses, otherwise
the VM head has the cursor and the step is the plan, or its failure. -/
theorem start_cases (hU : Usize64) (audit : objects.Audit) (point : objects.FaultPoint)
    (h0 : WriteSetRepr buffer .empty) {q : core.result.Result vm.Step vm.Error}
    (hq : vm.operations.plan tables base bits cursor = ok (q, tables₁)) :
    vm.operations.start t regions tables base bits buffer audit process cursor point ⦃
      r t' back regions' tables' buffer' audit' =>
      (ObjectsKept t t' back buffer' audit audit' ∧
        Staged buffer buffer' 0 [itemKey process.slot.val 0]) ∧
      (point.armed = true →
        r = .Err .InjectedFault ∧ t' = t ∧ regions' = regions ∧ tables' = tables) ∧
      (point.armed = false →
        r = .Ok (match (generalizing := false) q with
            | .Ok step => step
            | .Err e => .Failed e) ∧
          tableOf t' = tableOf t ∧ regions' = { regions with cursor } ∧
          tables' = tables₁) ⦄ := by
  obtain ⟨⟨r, t', back, ws', au⟩, hx, ⟨k, hs⟩, ha, hn⟩ := spec_iff.1
    (write_empty hU t audit process.slot vm.operations.HEAD point h0)
  have hs : Staged buffer ws' 0 [itemKey process.slot.val 0] := by
    have e : (vm.operations.HEAD.val.map (·.val)).eraseDups.map (itemKey process.slot.val) =
        [itemKey process.slot.val 0] := by rw [head_val]; rfl
    exact e ▸ hs
  cases hp : point.armed with
  | true =>
    obtain ⟨rfl, rfl⟩ := ha hp
    simp only [vm.operations.start, hx, bind_ok, uncurry_apply_pair, kept_err, branch_err,
      from_residual_err]
    rw [spec_ok]
    show (_ ∧ _) ∧ _ ∧ _
    exact ⟨⟨⟨repr_emptied ws', inPlace_handed k.in_place, k.counts_eq, k.entries_eq,
      k.audit_eq⟩, hs⟩, fun _ => ⟨rfl, rfl, rfl, rfl⟩, nofun⟩
  | false =>
    obtain ⟨rfl, ht⟩ := hn hp
    simp only [vm.operations.start, hx, bind_ok, uncurry_apply_pair, kept_ok, branch_ok, hq,
      given_eq]
    rw [spec_ok]
    show (_ ∧ _) ∧ _ ∧ _
    exact ⟨⟨⟨k.emptied, inPlace_handed k.in_place, k.counts_eq, k.entries_eq, k.audit_eq⟩,
      hs⟩, nofun, fun _ => ⟨rfl, ht, rfl, rfl⟩⟩

/-- `start` of the operation that gives the process the cursor `cu`, when no commit is in progress
in its slot: at a point that is not armed it has the step and the state of the specification. -/
theorem start_spec (hU : Usize64) {s : State} {i : Nat} {cu : Cursor} (audit : objects.Audit)
    (point : objects.FaultPoint) (hH : HeadRepr regions rows s i)
    (h0 : WriteSetRepr buffer .empty) (hi : process.slot.val = i) (hl : i < s.spaces.length)
    (hc : ∀ w, (s.spaceAt i).head.cursor ≠ some (.commit w))
    (H : Represents (lowerOf tables) (word64 base) (byte bits) s i)
    (hr : CursorRepr regions rows s.pool cursor (some cu))
    (h' : (s.changeSpace i (withCursor · (some cu))).Holds) :
    vm.operations.start t regions tables base bits buffer audit process cursor point ⦃
      r t' back regions' tables' buffer' audit' =>
      let s' := s.changeSpace i (withCursor · (some cu))
      (ObjectsKept t t' back buffer' audit audit' ∧ Staged buffer buffer' 0 [itemKey i 0]) ∧
      (point.armed = true →
        r = .Err .InjectedFault ∧ t' = t ∧ regions' = regions ∧ tables' = tables) ∧
      (point.armed = false → ∃ o, r = .Ok o ∧
        TableStep tables tables' base bits s'.pool o (.plan cu.plan) ∧ tableOf t' = tableOf t ∧
        HeadRepr regions' rows s' i ∧ TablesBetween tables' base bits s' i ∧
        RowsKept i regions regions' rows rows (s'.spaceAt i).head [itemKey i 0]) ⦄ := by
  subst hi
  have e := spaceAt_self (s := s) hl (withCursor · (some cu))
  have H' := represents_changeSpace (f := (withCursor · (some cu))) H hl hc rfl rfl rfl rfl
  obtain ⟨o, tables₁, hq, hs, hb⟩ := plan_ready h' H' (by rw [e]; rfl) hr
  obtain ⟨⟨r, t', back, regions', tables', ws', au⟩, hx, k, ha, hn⟩ := spec_iff.1
    (start_cases (t := t) (regions := regions) (process := process) hU audit point h0 hq)
  refine spec_iff.2 ⟨_, hx, k, ha, fun hp => ?_⟩
  obtain ⟨rfl, ht, rfl, rfl⟩ := hn hp
  exact ⟨o, rfl, hs, ht, headRepr_cursor hH rfl (by rw [e]; rfl) hr, hb,
    rowsKept_head List.mem_cons_self fun _ _ _ x => x⟩

end Krepi.Proofs.Vm.Refinement.EntryLemmas
