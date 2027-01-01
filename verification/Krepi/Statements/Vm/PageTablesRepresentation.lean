module

public import KrepiGen.Vm.Funs
public import Krepi.Statements.Basic
public import Krepi.Spec.PageTables.Plan

/-!
# VM: the representation of the values of the page-tables component

The entries of the module `vm` read the lower tables of a process through
`Tables::lookup_page` and form their write plans through `Tables::map_page`
and `Tables::unmap_page`, so the target `vm` extracts the types of the
`page_tables` component that they reach a further time, into `KrepiGen.Vm`.
This module states how those values stand for the values of
`Krepi.Spec.PageTables`.

It is a copy of the part of `Krepi.Statements.PageTables.Representation` that
the statements of this target need, the kinds, the sets of tables and the write
plans: each definition is that of the same name there, docstring included, and
they differ in the namespace of the generated types that they read. A change of
one is a change of the other. The copy is necessary because a module of
statements imports the generated definitions of one target alone
(`Krepi.Statements.Basic`), and the types of `KrepiGen.PageTables` are not those
of this target. The errors of a set of tables are left out, since the entries of
this component give none of them. `lowerOf` alone is not of that module: the
set of a process is always one of 32 tables of the lower region, and it reads
such a set at the type of the specification.

The names follow `Krepi.Statements.Vm.ObjectsRepresentation`, with the component
`PageTables`.
-/

@[expose] public section

open Aeneas
open Aeneas.Std (U64 Usize)
open KrepiGen.Vm
open Krepi.Spec.PageTables

namespace Krepi.Statements.Vm

/-! ## Enumerations -/

/-- A kind of the code as the kind of the specification of the same name. -/
def PageTables.kindOf : page_tables.Kind → Kind
  | .ReadExecute => .readExecute
  | .ReadOnly => .readOnly
  | .ReadWrite => .readWrite
  | .KernelPrivateReadWrite => .kernelPrivateReadWrite
  | .Device => .device
  | .UserReadExecute => .userReadExecute
  | .UserReadOnly => .userReadOnly
  | .UserReadWrite => .userReadWrite
  | .UserDevice => .userDevice

/-- The region of a set of the code: the upper region when `UPPER` is true. -/
def PageTables.regionOf (upper : Bool) : Region := cond upper .upper .lower

/-- A step of the code as the step of the specification. -/
def PageTables.stepOf : page_tables.Step → Step
  | .Zero t => .zero t.val
  | .Store t i d => .store t.val i.val (word64 d)
  | .Fence => .fence
  | .Sync => .sync
  | .Invalidate v => .invalidate (word64 v)

/-! ## Table sets and plans -/

/-- The pool of a set of the code: its `N` tables of 512 descriptors each. -/
def PageTables.poolOf {N : Usize} (pool : Aeneas.Std.Array (Aeneas.Std.Array U64 512#usize) N) :
    Pool N.val :=
  Vector.ofFn fun t => Vector.ofFn fun i =>
    word64 ((pool.val[t.val]?.bind fun table => table.val[i.val]?).getD 0#u64)

/-- A set of tables of the code as the set of the specification of its
region and capacity, with its pool and its record of the tables in use. -/
def PageTables.tablesOf {N : Usize} {upper : Bool} (s : page_tables.Tables N upper) :
    Tables (regionOf upper) N.val :=
  ⟨poolOf s.pool, s.used.val⟩

/-- The set of the 32 lower tables of a process, as `tablesOf` gives it. -/
def PageTables.lowerOf (s : page_tables.Tables 32#usize false) : Tables .lower 32 := tablesOf s

/-- The steps of a write plan of the code: `Zero(0)` to
`Zero(zero_tables - 1)`, then the first `len` of its steps. -/
def PageTables.planOf (p : page_tables.WritePlan) : Plan :=
  (List.range p.zero_tables.val).map Step.zero ++ (p.steps.val.take p.len.val).map stepOf

/-- A write plan of the code stands for the plan of the specification of its
steps, with `len` within its array of steps. -/
def PageTables.WritePlanRepr (p : page_tables.WritePlan) (P : Plan) : Prop :=
  p.len.val ≤ p.steps.val.length ∧ planOf p = P

end Krepi.Statements.Vm
