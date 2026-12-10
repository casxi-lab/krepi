module

public import Krepi.Statements.Objects.Representation
public import Krepi.SpecProperties.Objects.Invariants

/-!
# Objects: refinement of the write-set buffer

One statement for each function of line 99 of the entry table of the
contract (`docs/domains/objects-capabilities/objects/contract.md`):
`WriteSet::stage`, `commit` and `discard`. For every input of its machine
widths, under the premises that its arguments need, the function returns,
and its result agrees with that of its function of `Krepi.Spec.Objects`
through the representation of `Krepi.Statements.Objects.Representation`,
the same error with the same priority included.

- `stage` returns a buffer that stands for the buffer of its specification,
  and on a failure the buffer unchanged. It finds a key among the first
  `len` keys and counts the room by `len`, which the representation bounds
  by $W$, and copies an item of the table as `resolve` reads a slot, so it
  takes no invariant.
- `commit` returns the table and the audit counters that stand for those of
  its specification, and on a failure, at an armed fault-injection point,
  the table and the counters unchanged; in both outcomes it empties the
  buffer, and it writes the pools in place, so that the storage that the
  table borrows gets the slots of the table. On a success the counts of
  capabilities, a field of the capabilities component outside the
  representation, follow `CapsFrame`: a slot that the buffer writes back not
  allocated gets the count 0, and every other count is unchanged. It takes
  `WriteSet.WellFormed` and `WriteSet.Fits` of the buffer over the table,
  premises of the proof path: the keys are distinct, so each slot is
  compared with its slot in the table before the commit, and the copies
  written back give a well-formed table, so a copy of a slot that the code
  holds without a record has the record of 0. The statement holds at every
  point: a production build passes the unarmed point, `FaultPoint::NONE`.
- `discard` returns the empty buffer.

The theorems below `Krepi.Proofs.Objects.Refinement` prove them.
-/

@[expose] public section

open Aeneas
open KrepiGen.Objects
open Krepi.Spec.Objects

namespace Krepi.Statements.Objects

/-- `WriteSet::stage(table, key)`: the buffer of `WriteSet.stage`, or its
error with the buffer unchanged.
Feature: `krepi.kernel.object-table`. -/
def WriteSetStage : Prop :=
  Usize64 →
  ∀ (buffer : objects.WriteSet) (B : WriteSet) (t : objects.ObjectTable)
    (key : objects.WriteKey),
    WriteSetRepr buffer B →
    objects.write_set.WriteSet.stage buffer t key ⦃ r buffer' =>
      Writes WriteSetRepr (fun _ _ => True) (errorOf · = ·) buffer r buffer'
        ((B.stage (tableOf t) (keyOf key)).map (·, ())) ⦄

/-- `WriteSet::commit(table, audit, point)`: the table and the audit counters
of `WriteSet.commit` of a well-formed buffer whose copies fit the table, or
its error with both unchanged; the buffer empty in both outcomes, the pools of
the table written in place, and on a success the counts of capabilities of
`CapsFrame`.
Feature: `krepi.kernel.object-table`. -/
def WriteSetCommit : Prop :=
  Usize64 →
  ∀ (buffer : objects.WriteSet) (B : WriteSet) (t : objects.ObjectTable)
    (audit : objects.Audit) (point : objects.FaultPoint),
    WriteSetRepr buffer B → B.WellFormed (tableOf t) → B.Fits (tableOf t) →
    objects.write_set.WriteSet.commit buffer t audit point ⦃ r buffer' t' back audit' =>
      WriteSetRepr buffer' .empty ∧ InPlace t back ∧ (r = .Ok () → CapsFrame t B t') ∧
        Writes (fun (t, a) (T, A) => tableOf t = T ∧ auditOf a = A) (fun _ _ => True)
          (errorOf · = ·) (t, audit) r (t', audit')
          ((B.commit (tableOf t) (auditOf audit) point.armed).map (·, ())) ⦄

/-- `WriteSet::discard()`: the empty buffer of `WriteSet.discard`.
Feature: `krepi.kernel.object-table`. -/
def WriteSetDiscard : Prop :=
  Usize64 →
  ∀ (buffer : objects.WriteSet) (B : WriteSet),
    objects.write_set.WriteSet.discard buffer ⦃ buffer' => WriteSetRepr buffer' B.discard ⦄

end Krepi.Statements.Objects
