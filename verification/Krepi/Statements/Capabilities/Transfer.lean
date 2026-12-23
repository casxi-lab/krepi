module

public import Krepi.Statements.Capabilities.WriteEntries
public import Krepi.Spec.Capabilities.Transfer

/-!
# Capabilities: refinement of the table side of a transfer

The statements of lines 93 and 94 of the entry table of the contract
(`docs/domains/objects-capabilities/capabilities/contract.md`):
`Tables::reserve`, `Tables::commit` and `Tables::abort`, three write entries
on the copies of a write set. On tables, an object table and a buffer that
stand for a state of the specification (`StateRepr`), each returns, and it
leaves the tables and the buffer as `Wrote` states for its function of
`Krepi.Spec.Capabilities` and its write set. Each statement covers both modes
of a transfer, and that of `abort` a reservation that is gone, on which it
changes nothing and stages the process slot of its table alone.

Each takes room in the buffer for its write set and a well-formed state. The
other premises:

- `reserve` takes those of `derive` (`Krepi.Statements.Capabilities.Derivation`)
  and that the receiver is live. The lookup of the source gives that the
  sender is, and nothing gives it of the receiver: to a process that occupied
  the slot earlier the entries of the present one look empty, so its
  reservation could take the slot of the source itself.
- `commit` takes the invariants under which the deletion of the source of a
  move, which follows the write that makes the reservation usable, cannot fail
  and is that of the specification: `State.UsageCovers`, for the credit;
  `State.Counted` and `State.Attenuated`, by which the received capability
  still counts for the object, so that nothing is released; `State.PathsMatch`,
  since the code takes the nearest live ancestor of the source from the path
  of the reservation; and `State.LinksMatch` and a well-formed object table,
  as `close` does, whose first pool number keeps the release that every
  deletion calls from naming an object where none is to be released.
- `abort` takes the premises of `close`
  (`Krepi.Statements.Capabilities.Deletion`).

The theorems below `Krepi.Proofs.Capabilities.Refinement` prove them.
-/

@[expose] public section

open Aeneas
open Aeneas.Std (U64)
open KrepiGen.Capabilities
open Krepi.Spec.Capabilities
open Krepi.Spec.Objects (WriteSet)
open Krepi.Statements.Capabilities.Objects (refOf)

namespace Krepi.Statements.Capabilities

/-- `Tables::reserve(table, buffer, sender, source, rights, mode, receiver,
slot)`: the state and the entry reference of `State.reserve`, or its error with
nothing changed.
Feature: `krepi.kernel.capabilities`. -/
def TablesReserve : Prop :=
  Usize64 →
  ∀ (T : capabilities.Tables) (t : objects.ObjectTable) (ws : objects.WriteSet) (B : WriteSet)
    (s : State) (sender : objects.ObjectRef) (source : capabilities.Handle) (rights : U64)
    (mode : capabilities.TransferMode) (receiver : objects.ObjectRef) (slot : U64),
    let keys := s.reserveKeys (refOf sender) (word64 source) (refOf receiver) (word64 slot)
    StateRepr T t ws B s → Room B receiver.slot.val keys → s.WellFormed → s.Counted →
    s.EpochsMatch → s.alive (refOf receiver) →
    capabilities.Tables.reserve T t ws sender source rights mode receiver slot ⦃ r T' ws' =>
      Wrote (entryRefOf · = ·) T t ws s receiver.slot.val keys
        (s.reserve (refOf sender) (word64 source) (word64 rights) (modeOf mode) (refOf receiver)
          (word64 slot)) r T' ws' ⦄

/-- `Tables::commit(table, buffer, reservation)`: the state and the handle of
`State.commit`, or its error with nothing changed.
Feature: `krepi.kernel.capabilities`. -/
def TablesCommit : Prop :=
  Usize64 →
  ∀ (T : capabilities.Tables) (t : objects.ObjectTable) (ws : objects.WriteSet) (B : WriteSet)
    (s : State) (reservation : capabilities.EntryRef),
    let keys := s.commitKeys (entryRefOf reservation)
    StateRepr T t ws B s → Room B reservation.process.val keys → s.WellFormed → s.Counted →
    s.LinksMatch → s.PathsMatch → s.UsageCovers → s.Attenuated → s.objects.WellFormed →
    capabilities.Tables.commit T t ws reservation ⦃ r T' ws' =>
      Wrote (word64 · = ·) T t ws s reservation.process.val keys
        (s.commit (entryRefOf reservation)) r T' ws' ⦄

/-- `Tables::abort(table, buffer, reservation)`: the state and the result of
`State.abort`, or its error with nothing changed.
Feature: `krepi.kernel.capabilities`. -/
def TablesAbort : Prop :=
  Usize64 →
  ∀ (T : capabilities.Tables) (t : objects.ObjectTable) (ws : objects.WriteSet) (B : WriteSet)
    (s : State) (reservation : capabilities.EntryRef),
    let keys := s.abortKeys (entryRefOf reservation)
    StateRepr T t ws B s → Room B reservation.process.val keys → s.WellFormed → s.LinksMatch →
    s.UsageCovers → s.objects.WellFormed → ReleaseCovers s.objects →
    capabilities.Tables.abort T t ws reservation ⦃ r T' ws' =>
      Wrote (abortResultOf · = ·) T t ws s reservation.process.val keys
        (s.abort (entryRefOf reservation)) r T' ws' ⦄

end Krepi.Statements.Capabilities
