module

public import Krepi.Statements.Vm.Premises
public import Krepi.Spec.Vm.Operations

/-!
# VM: refinement of the operations

The statements that relate `Regions::new` and the five operations to their functions of
`Krepi.Spec.Vm`. The dispatch of a system call calls the operations, and the creation of a
process `Regions::new`. The relation of the state is that of
`Krepi.Statements.Vm.Representation`, the premises are those of
`Krepi.Statements.Vm.Premises`, and the words for the write set and for what stays those of
`Krepi.Statements.Vm.WriteSets`.

Each operation is related to that of the specification without an armed fault-injection
point: the entries of the kernel pass `FaultPoint::NONE`, so no statement speaks of an
injected fault. After a success the arguments stand for the state of the specification,
and the step for its step; `Failed`, an error after the write-back, stands for none, so it
does not occur. A success writes no row and no VM head but those of its write set, and leaves
each region in its row (`RowsKept`). A refusal has the error of the specification, in its
order, and leaves the object table, the VM head, the rows, the tables and the pool as they
were. In both outcomes the buffer is empty and the storage of the table is written in place
(`ObjectsKept`).

A state after an operation whose plan is in flight is one from which `acknowledge` goes on.
That an operation completes is a statement of the specification.
-/

@[expose] public section

open Aeneas
open Aeneas.Std (Slice U8 U32 U64)
open KrepiGen.Vm
open Krepi.Spec.Vm
open Krepi.Statements.Vm.Objects (refOf tableOf WriteSetRepr)

namespace Krepi.Statements.Vm

/-- `Regions::new()`: a VM head that stands for `Regions.new` with any rows, since none of
them is in use, and with any pool.
Feature: `krepi.kernel.private-memory`. -/
def RegionsNew : Prop :=
  Usize64 →
  vm.regions.Regions.new ⦃ regions =>
    ∀ (rows : Slice vm.Row) (p : Pool), RegionsRepr regions rows .new p ⦄

/-- `vm::reserve(address, pages)`: the start of the region that `State.reserve` gives, with
its state, or its error with nothing changed. The new region is in the lowest row that was
not in use, which the specification, whose regions have no rows, cannot say; and the write
set is that row, its neighbours in address order and the VM head. The entry takes no table
set, so the statement says nothing of one.
Feature: `krepi.kernel.private-memory`. -/
def Reserve : Prop :=
  Usize64 →
  ∀ (t : objects.ObjectTable) (regions : vm.Regions) (rows : Slice vm.Row)
    (buffer : objects.WriteSet) (audit : objects.Audit) (s : State)
    (process : objects.ObjectRef) (address pages : U64),
    let i := (refOf process).slot.toNat
    s.Holds → tableOf t = s.kernel.table → HeadRepr regions rows s i →
    WriteSetRepr buffer .empty →
    vm.reserve t regions rows buffer audit process address pages ⦃
      r t' back regions' rows' buffer' audit' =>
      ObjectsKept t t' back buffer' audit audit' ∧
        match r, s.reserve (refOf process) (word64 address) (word64 pages) false with
        | .Ok a, .ok (s', start) =>
          word64 a = start ∧ tableOf t' = s'.kernel.table ∧ HeadRepr regions' rows' s' i ∧
            ∃ n, (bitAt regions.used n = false ∧ ∀ k < n, bitAt regions.used k = true) ∧
              InRow regions' rows' a.val (n + 1) ∧
              let keys := borderKeys i rows' (n + 1)
              Staged buffer buffer' 0 keys ∧
                RowsKept i regions regions' rows rows' (s'.spaceAt i).head keys
        | .Err e, .error y => errorOf e = y ∧ t' = t ∧ regions' = regions ∧ rows' = rows
        | _, _ => False ⦄

/-- `vm::commit(address, pages)`: the write plan of the first page, for the step of
`State.commit`, with its state, or its error with nothing changed. The state is that after
the takes of the frames, which follow the write-back; the plan has not been executed, and
the table set is that which `Tables::map_page` has given with it. The write set is the
process slot, the VM head and the row of the region of the address.
Feature: `krepi.kernel.private-memory`. -/
def Commit : Prop :=
  Usize64 →
  ∀ (t : objects.ObjectTable) (regions : vm.Regions) (rows : Slice vm.Row)
    (tables : page_tables.Tables 32#usize false) (base : U64) (bits : U8) (pool : vm.Pool)
    (cap : U32) (buffer : objects.WriteSet) (audit : objects.Audit) (s : State)
    (process : objects.ObjectRef) (address pages : U64),
    let i := (refOf process).slot.toNat
    s.Holds → tableOf t = s.kernel.table → HeadRepr regions rows s i → PoolRepr pool s.pool →
    CapGiven cap s → WriteSetRepr buffer .empty →
    TablesGiven tables base bits s (refOf process) →
    vm.commit t regions rows tables base bits pool cap buffer audit process address pages ⦃
      r t' back regions' rows' tables' pool' poolBack buffer' audit' =>
      (ObjectsKept t t' back buffer' audit audit' ∧ PoolInPlace pool pool' poolBack) ∧
        match r, s.commit (refOf process) (word64 address) (word64 pages) false with
        | .Ok o, .ok (s', step) =>
          TableStep tables tables' base bits s'.pool o step ∧
            tableOf t' = s'.kernel.table ∧ HeadRepr regions' rows' s' i ∧
            PoolRepr pool' s'.pool ∧ TablesBetween tables' base bits s' i ∧
            ∃ x link, (s.spaceAt i).head.regionAt address.val = some x ∧
              InRow regions rows x.start link ∧
              let keys := [recordKey i, itemKey i 0, itemKey i link]
              Staged buffer buffer' 0 keys ∧
                RowsKept i regions regions' rows rows' (s'.spaceAt i).head keys
        | .Err e, .error y =>
          errorOf e = y ∧ t' = t ∧ regions' = regions ∧ rows' = rows ∧ tables' = tables ∧
            pool' = pool
        | _, _ => False ⦄

/-- `vm::decommit(address, pages)`: the write plan that unmaps the first page, for the step
of `State.decommit`, with its state, or its error with nothing changed. The write set is
the VM head.
Feature: `krepi.kernel.private-memory`. -/
def Decommit : Prop :=
  Usize64 →
  ∀ (t : objects.ObjectTable) (regions : vm.Regions) (rows : Slice vm.Row)
    (tables : page_tables.Tables 32#usize false) (base : U64) (bits : U8)
    (buffer : objects.WriteSet) (audit : objects.Audit) (s : State)
    (process : objects.ObjectRef) (address pages : U64),
    let i := (refOf process).slot.toNat
    s.Holds → tableOf t = s.kernel.table → HeadRepr regions rows s i →
    WriteSetRepr buffer .empty → TablesGiven tables base bits s (refOf process) →
    vm.decommit t regions rows tables base bits buffer audit process address pages ⦃
      r t' back regions' rows' tables' buffer' audit' =>
      ObjectsKept t t' back buffer' audit audit' ∧
        match r, s.decommit (refOf process) (word64 address) (word64 pages) false with
        | .Ok o, .ok (s', step) =>
          TableStep tables tables' base bits s'.pool o step ∧
            tableOf t' = s'.kernel.table ∧ HeadRepr regions' rows' s' i ∧
            TablesBetween tables' base bits s' i ∧ Staged buffer buffer' 0 [itemKey i 0] ∧
            RowsKept i regions regions' rows rows' (s'.spaceAt i).head [itemKey i 0]
        | .Err e, .error y =>
          errorOf e = y ∧ t' = t ∧ regions' = regions ∧ rows' = rows ∧ tables' = tables
        | _, _ => False ⦄

/-- `vm::mprotect(address, pages, protection)`: the write plan that unmaps the first page
of another kind, or the result when every page has the kind, for the step of
`State.mprotect`, with its state, or its error with nothing changed. The write set is the
VM head, and empty when no page changes: nothing is written then.
Feature: `krepi.kernel.private-memory`. -/
def Mprotect : Prop :=
  Usize64 →
  ∀ (t : objects.ObjectTable) (regions : vm.Regions) (rows : Slice vm.Row)
    (tables : page_tables.Tables 32#usize false) (base : U64) (bits : U8)
    (buffer : objects.WriteSet) (audit : objects.Audit) (s : State)
    (process : objects.ObjectRef) (address pages protection : U64),
    let i := (refOf process).slot.toNat
    s.Holds → tableOf t = s.kernel.table → HeadRepr regions rows s i →
    WriteSetRepr buffer .empty → TablesGiven tables base bits s (refOf process) →
    vm.mprotect t regions rows tables base bits buffer audit process address pages protection ⦃
      r t' back regions' rows' tables' buffer' audit' =>
      ObjectsKept t t' back buffer' audit audit' ∧
        match r, s.mprotect (refOf process) (word64 address) (word64 pages) (word64 protection)
          false with
        | .Ok o, .ok (s', step) =>
          TableStep tables tables' base bits s'.pool o step ∧
            tableOf t' = s'.kernel.table ∧ HeadRepr regions' rows' s' i ∧
            TablesBetween tables' base bits s' i ∧
            let keys := if step = .done then [] else [itemKey i 0]
            Staged buffer buffer' 0 keys ∧
              RowsKept i regions regions' rows rows' (s'.spaceAt i).head keys
        | .Err e, .error y =>
          errorOf e = y ∧ t' = t ∧ regions' = regions ∧ rows' = rows ∧ tables' = tables
        | _, _ => False ⦄

/-- `vm::release(address)`: the step of `State.release`, one step of the release of the
region that starts at the address, with its state, or its error with nothing changed: the
write plan that unmaps the first committed page of the step; `Again`, at the end of a step
without one; or the result, when the region is gone, whose row is then not in use. The
write set is that of `releaseKeys`.
Feature: `krepi.kernel.private-memory`. -/
def Release : Prop :=
  Usize64 →
  ∀ (t : objects.ObjectTable) (regions : vm.Regions) (rows : Slice vm.Row)
    (tables : page_tables.Tables 32#usize false) (base : U64) (bits : U8)
    (buffer : objects.WriteSet) (audit : objects.Audit) (s : State)
    (process : objects.ObjectRef) (address : U64),
    let i := (refOf process).slot.toNat
    s.Holds → tableOf t = s.kernel.table → HeadRepr regions rows s i →
    WriteSetRepr buffer .empty → TablesGiven tables base bits s (refOf process) →
    vm.release t regions rows tables base bits buffer audit process address ⦃
      r t' back regions' rows' tables' buffer' audit' =>
      ObjectsKept t t' back buffer' audit audit' ∧
        match r, s.release (refOf process) (word64 address) false with
        | .Ok o, .ok (s', step) =>
          TableStep tables tables' base bits s'.pool o step ∧
            tableOf t' = s'.kernel.table ∧ HeadRepr regions' rows' s' i ∧
            TablesBetween tables' base bits s' i ∧
            ∃ link, InRow regions rows address.val link ∧
              let keys := releaseKeys i rows link step
              Staged buffer buffer' 0 keys ∧
                RowsKept i regions regions' rows rows' (s'.spaceAt i).head keys
        | .Err e, .error y =>
          errorOf e = y ∧ t' = t ∧ regions' = regions ∧ rows' = rows ∧ tables' = tables
        | _, _ => False ⦄

end Krepi.Statements.Vm
