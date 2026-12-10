module

public import Krepi.Statements.Objects.Representation
public import Krepi.SpecProperties.Objects.Invariants

/-!
# Objects: refinement of the object table

One statement for each function of lines 94 to 97 and of `counts` of line
100 of the entry table of the contract
(`docs/domains/objects-capabilities/objects/contract.md`): `ObjectTable::new`,
`resolve`, `choose`, `occupy`, `release` and `counts`. For every input of
its machine widths, under the premises that its arguments need, the function
returns, and its result agrees with that of its function of
`Krepi.Spec.Objects` through the representation of
`Krepi.Statements.Objects.Representation`, the same error with the same
priority included.

- `ObjectTable::new` returns a table that stands for the table of its
  specification on the lengths of the storage, and lends it the slices of
  the storage, which its backward function gives back when the table ends;
  on a failure it gives back the storage unchanged. Every count of
  capabilities of the table it returns is 0 (`CapsZero`), a field of the
  capabilities component outside the representation.
- `resolve`, `choose` and `counts` write nothing. `resolve` and `choose`
  compare a slot number with the capacity of its pool and with the length of
  its slice before they read the slot, and the specification gives no slot
  where the list of a pool holds none; `counts` reads only the counts of its
  pool. So the three take no invariant of the table.
- `occupy` and `release` write only the copies of a write-set buffer, which
  stands for the buffer that their specification gives, and on a failure
  they return the buffer unchanged. They take `WriteSet.WellFormed` and
  `WriteSet.Fits` of the buffer over the table, premises of the proof path:
  the keys of the buffer are distinct, so the copy that they change is the
  one copy of its key, and the counts that they change tally the slots of
  their pool, so they fit 64 bits.

The theorems below `Krepi.Proofs.Objects.Refinement` prove them.
-/

@[expose] public section

open Aeneas
open Aeneas.Std (U32 U64)
open KrepiGen.Objects
open Krepi.Spec.Objects

namespace Krepi.Statements.Objects

/-- `ObjectTable::new(capacities, first, storage)`: a table that stands for
that of `ObjectTable.new` of the lengths of the storage, whose counts of
capabilities are all 0 and whose slices the backward function gives back to
the storage when the table ends, or its error with the storage given back
unchanged.
Feature: `krepi.kernel.object-table`. -/
def ObjectTableNew : Prop :=
  Usize64 →
  ∀ (c : objects.Capacities) (first : U64) (st : objects.Storage),
    objects.table.ObjectTable.new c first st ⦃ r back =>
      match r, ObjectTable.new (capsOf c) (word64 first) (storageOf st) with
      | .Ok t, .ok T => tableOf t = T ∧ CapsZero t ∧ ∀ t', back (.Ok t') = storageIn t'
      | .Err e, .error E => errorOf e = E ∧ ∀ r', back r' = st
      | _, _ => False ⦄

/-- `ObjectTable::resolve(reference, kind)`: the slot of `ObjectTable.resolve`,
or its error.
Feature: `krepi.kernel.object-table`. -/
def ObjectTableResolve : Prop :=
  Usize64 →
  ∀ (t : objects.ObjectTable) (reference : objects.ObjectRef) (kind : objects.ObjectKind),
    objects.table.ObjectTable.resolve t reference kind ⦃ r =>
      Agrees (fun s S => slotOf s = S) errorOf r
        ((tableOf t).resolve (refOf reference) (kindOf kind)) ⦄

/-- `ObjectTable::choose(pool, class)`: the slot number of
`ObjectTable.choose`, or its error.
Feature: `krepi.kernel.object-table`. -/
def ObjectTableChoose : Prop :=
  Usize64 →
  ∀ (t : objects.ObjectTable) (pool : U64) (cls : objects.AllocClass),
    objects.table.ObjectTable.choose t pool cls ⦃ r =>
      Agrees (fun i I => word32 i = I) errorOf r
        ((tableOf t).choose (word64 pool) (classOf cls)) ⦄

/-- `ObjectTable::occupy(pool, slot, owner)`: the buffer and the reference of
`ObjectTable.occupy` on the copies of a well-formed buffer whose copies fit
the table, or its error with the buffer unchanged.
Feature: `krepi.kernel.object-table`. -/
def ObjectTableOccupy : Prop :=
  Usize64 →
  ∀ (t : objects.ObjectTable) (buffer : objects.WriteSet) (B : WriteSet) (pool : U64)
    (slot : U32) (owner : objects.ObjectOwner),
    WriteSetRepr buffer B → B.WellFormed (tableOf t) → B.Fits (tableOf t) →
    objects.table.ObjectTable.occupy t buffer pool slot owner ⦃ r buffer' =>
      Writes WriteSetRepr (fun r R => refOf r = R) (errorOf · = ·) buffer r buffer'
        ((tableOf t).occupy B (word64 pool) (word32 slot) (ownerOf owner)) ⦄

/-- `ObjectTable::release(reference, kind)`: the buffer of
`ObjectTable.release` on the copies of a well-formed buffer whose copies fit
the table, or its error with the buffer unchanged.
Feature: `krepi.kernel.object-table`. -/
def ObjectTableRelease : Prop :=
  Usize64 →
  ∀ (t : objects.ObjectTable) (buffer : objects.WriteSet) (B : WriteSet)
    (reference : objects.ObjectRef) (kind : objects.ObjectKind),
    WriteSetRepr buffer B → B.WellFormed (tableOf t) → B.Fits (tableOf t) →
    objects.table.ObjectTable.release t buffer reference kind ⦃ r buffer' =>
      Writes WriteSetRepr (fun _ _ => True) (errorOf · = ·) buffer r buffer'
        (((tableOf t).release B (refOf reference) (kindOf kind)).map (·, ())) ⦄

/-- `ObjectTable::counts(pool)`: the counts of `ObjectTable.counts`.
Feature: `krepi.kernel.object-table`. -/
def ObjectTableCounts : Prop :=
  Usize64 →
  ∀ (t : objects.ObjectTable) (pool : objects.Pool),
    objects.table.ObjectTable.counts t pool ⦃ c =>
      countsOf c = (tableOf t).counts (poolOf pool) ⦄

end Krepi.Statements.Objects
