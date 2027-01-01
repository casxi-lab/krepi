module

public import Krepi.Statements.Vm.Premises
public import Krepi.Spec.Vm.Acknowledge

/-!
# VM: refinement of the acknowledgement and of the revocation

The statements that relate `acknowledge` and `revoke_step` to their functions of
`Krepi.Spec.Vm.Acknowledge`. The relation of the state is that of
`Krepi.Statements.Vm.Representation`, the premises are those of
`Krepi.Statements.Vm.Premises`, and the words for the write set and for what stays those of
`Krepi.Statements.Vm.WriteSets`. A success and a refusal are those of
`Krepi.Statements.Vm.Operations`. Neither entry has a fault-injection point.
-/

@[expose] public section

open Aeneas
open Aeneas.Std (Slice U8 U32 U64)
open KrepiGen.Vm
open Krepi.Spec.Vm
open Krepi.Spec.Objects (WriteSet)
open Krepi.Statements.Vm.Objects (auditOf refOf tableOf CapsFrame InPlace WriteSetRepr)

namespace Krepi.Statements.Vm

/-- `vm::acknowledge(process)`: the step that follows the plan in flight, which has been
executed, for that of `State.acknowledge`, with its state, or its error with nothing
changed. The specification writes the effect of the plan into its leaves here, and the
code finds it in the table set, which stands for the state again after the call. That holds
for a process whose tables have not been reset; for one in a revocation the table set is
left as it is (`TableStep`), since no plan but a zero plan is given. The state is that
after the return of a frame, which follows the write-back. The write set is that of
`acknowledgeKeys`, for the row of the region of the operation. Without the quota record in it
no frame is returned, and the pool is as it was.

The statement does not say that the plan in flight was that which the caller has
executed: the premise says so. Nor does it say that the frame reads 0.
Feature: `krepi.kernel.private-memory`. -/
def Acknowledge : Prop :=
  Usize64 →
  ∀ (t : objects.ObjectTable) (regions : vm.Regions) (rows : Slice vm.Row)
    (tables : page_tables.Tables 32#usize false) (base : U64) (bits : U8) (pool : vm.Pool)
    (buffer : objects.WriteSet) (audit : objects.Audit) (s : State)
    (process : objects.ObjectRef),
    let i := (refOf process).slot.toNat
    s.Holds → tableOf t = s.kernel.table → HeadRepr regions rows s i → PoolRepr pool s.pool →
    WriteSetRepr buffer .empty → TablesExecuted tables base bits s (refOf process) →
    vm.acknowledge t regions rows tables base bits pool buffer audit process ⦃
      r t' back regions' rows' tables' pool' poolBack buffer' audit' =>
      (ObjectsKept t t' back buffer' audit audit' ∧ PoolInPlace pool pool' poolBack) ∧
        match r, s.acknowledge (refOf process) with
        | .Ok o, .ok (s', step) =>
          TableStep tables tables' base bits s'.pool o step ∧
            tableOf t' = s'.kernel.table ∧ HeadRepr regions' rows' s' i ∧
            PoolRepr pool' s'.pool ∧
            ((s.spaceAt i).reset = false → TablesBetween tables' base bits s' i) ∧
            ∃ c link, (s.spaceAt i).head.cursor = some c ∧
              (∀ start, c.region = some start → InRow regions rows start link) ∧
              let keys := acknowledgeKeys i rows link c step
              Staged buffer buffer' 0 keys ∧
                RowsKept i regions regions' rows rows' (s'.spaceAt i).head keys ∧
                (recordKey i ∉ keys → pool' = pool)
        | .Err e, .error y =>
          errorOf e = y ∧ t' = t ∧ regions' = regions ∧ rows' = rows ∧ tables' = tables ∧
            pool' = pool
        | _, _ => False ⦄

/-- `vm::revoke_step(process)`: the zero plan of the frame at the head of the chain, or the
result for an empty chain, for the step of `State.revokeStep`, with its state, or its error
with nothing changed. The entry takes the VM head without the rows. The statement takes
rows that the VM head stands for a region table with, and says that the new VM head stands
for that of the state after the call with the same rows, each region in its row: at the
completion it has none in use. The entry only reads the pool, which is as it was.

The buffer comes with the write set `B` of the composer, which the entry writes back with
its own item, the VM head, or discards. So on a success the object table and the audit
counters are those of the commit of `B`, and not those of the state after the call, which
knows nothing of `B`; the counts of capabilities follow it (`CapsFrame`). On a refusal both
are unchanged. The capability tables, which are outside the representation, stay as they
were when the buffer comes without a capability entry; the statement does not say what an
entry in it leaves in them.
Feature: `krepi.kernel.private-memory`. -/
def RevokeStep : Prop :=
  Usize64 →
  ∀ (t : objects.ObjectTable) (regions : vm.Regions) (rows : Slice vm.Row) (pool : vm.Pool)
    (buffer : objects.WriteSet) (B : WriteSet) (audit : objects.Audit) (s : State)
    (process : objects.ObjectRef),
    let i := (refOf process).slot.toNat
    s.Holds → tableOf t = s.kernel.table → HeadRepr regions rows s i → PoolRepr pool s.pool →
    StagedBefore buffer B t i →
    vm.revoke_step t regions pool buffer audit process ⦃
      r t' back regions' pool' poolBack buffer' audit' =>
      (WriteSetRepr buffer' .empty ∧ InPlace t back ∧ PoolInPlace pool pool' poolBack) ∧
        match r, s.revokeStep (refOf process) with
        | .Ok o, .ok (s', step) =>
          FrameStep s'.pool o step ∧
            (B.commit (tableOf t) (auditOf audit) false = .ok (tableOf t', auditOf audit') ∧
              CapsFrame t B t' ∧
              (NoEntry buffer → t'.capability_tables = t.capability_tables)) ∧
            HeadRepr regions' rows s' i ∧ PoolRepr pool' s'.pool ∧ pool' = pool ∧
            Staged buffer buffer' B.entries.length [itemKey i 0] ∧
            RowsKept i regions regions' rows rows (s'.spaceAt i).head [itemKey i 0]
        | .Err e, .error y =>
          errorOf e = y ∧ t' = t ∧ auditOf audit' = auditOf audit ∧ regions' = regions ∧
            pool' = pool
        | _, _ => False ⦄

end Krepi.Statements.Vm
