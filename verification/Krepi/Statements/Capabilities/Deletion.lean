module

public import Krepi.Statements.Capabilities.WriteEntries
public import Krepi.Spec.Capabilities.Teardown

/-!
# Capabilities: refinement of the close, the revocation and the teardown

The statements of lines 90, 91 and 95 of the entry table of the contract
(`docs/domains/objects-capabilities/capabilities/contract.md`):
`Tables::close`, `Tables::revoke` and `Tables::teardown_step`, three write
entries on the copies of a write set. On tables, an object table and a buffer
that stand for a state of the specification (`StateRepr`), each returns, and
it leaves the tables and the buffer as `Wrote` states for its function of
`Krepi.Spec.Capabilities` and its write set.

`revoke` refines `State.revoke` call by call: the completion at once, the
pending transition or one step; and `teardown_step` refines
`State.teardownStep` step by step. That a revocation and a teardown end is
stated of the specification (`RevokeTerminates`, `TeardownTerminates`), not
here.

Each takes room in the buffer for its write set and a well-formed state. The
other premises:

- `close` takes `State.LinksMatch`, by which the first and the last child of
  the closed entry are both none or both live. The two sides differ on an
  entry with one of them live alone: the code joins each child that is live
  to the siblings, and the specification both or neither, by the first, with
  the reference of the last as the entry holds it.
- `revoke` and `teardown_step` take `State.Holds`, the functional invariants
  together. They choose every entry that the call deletes, with its nearest
  live ancestor, on the state before the call, while the specification walks
  again after each deletion. The two agree when every state between two
  deletions keeps the invariants, which keep each other.
- All three take a well-formed object table. Each deletion calls the release
  of the objects component, and one that releases no object calls it with a
  reference of the pool 0: with the first pool number 0, which a well-formed
  table does not have, that reference could name the process of slot 0, and
  the call would release it.
- `close` and `teardown_step` release an object at its last capability, after
  their first write. The counts of free slots of a well-formed table have room
  for one more, and by `ReleaseCovers` the credit of the owner does not fail;
  `teardown_step` also takes `OwnersLive`. A step of a revocation releases
  none, since the target still counts for the object.
- `close` takes `State.UsageCovers`. When the owner of the object is not live
  the code fails with the error of its reference before its first write, and
  the specification after the credit of the capability slot, which must not
  fail before it with another error.

The process of the call need not be live. A process that does not occupy its
slot at its generation sees no filled entry there under `State.EpochsMatch`,
and `close` reads the generation of the process in the lookup alone; what it
changes of the process is the record in its slot.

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

/-- `Tables::close(table, buffer, caller, handle)`: the state of `State.close`,
or its error with nothing changed.
Feature: `krepi.kernel.capabilities`. -/
def TablesClose : Prop :=
  Usize64 →
  ∀ (T : capabilities.Tables) (t : objects.ObjectTable) (ws : objects.WriteSet) (B : WriteSet)
    (s : State) (caller : objects.ObjectRef) (handle : capabilities.Handle),
    let keys := s.closeKeys (refOf caller) (word64 handle)
    StateRepr T t ws B s → Room B caller.slot.val keys → s.WellFormed → s.LinksMatch →
    s.UsageCovers → s.objects.WellFormed → ReleaseCovers s.objects →
    capabilities.Tables.close T t ws caller handle ⦃ r T' ws' =>
      Wrote (fun _ _ => True) T t ws s caller.slot.val keys
        ((s.close (refOf caller) (word64 handle)).map (·, ())) r T' ws' ⦄

/-- `Tables::revoke(table, buffer, caller, handle)`: the state and the result of
one call of `State.revoke`, or its error with nothing changed.
Feature: `krepi.kernel.capabilities`. -/
def TablesRevoke : Prop :=
  Usize64 →
  ∀ (T : capabilities.Tables) (t : objects.ObjectTable) (ws : objects.WriteSet) (B : WriteSet)
    (s : State) (caller : objects.ObjectRef) (handle : capabilities.Handle),
    let keys := s.revokeKeys (refOf caller) (word64 handle)
    StateRepr T t ws B s → Room B caller.slot.val keys → s.WellFormed → s.Holds →
    s.objects.WellFormed →
    capabilities.Tables.revoke T t ws caller handle ⦃ r T' ws' =>
      Wrote (revokeResultOf · = ·) T t ws s caller.slot.val keys
        (s.revoke (refOf caller) (word64 handle)) r T' ws' ⦄

/-- `Tables::teardown_step(table, buffer, process, next)`: the state and the
result of one step of `State.teardownStep`, or its error with nothing changed.
Feature: `krepi.kernel.capabilities`. -/
def TablesTeardownStep : Prop :=
  Usize64 →
  ∀ (T : capabilities.Tables) (t : objects.ObjectTable) (ws : objects.WriteSet) (B : WriteSet)
    (s : State) (process : objects.ObjectRef) (next : U64),
    let keys := s.teardownKeys (refOf process) (word64 next)
    StateRepr T t ws B s → Room B process.slot.val keys → s.WellFormed → s.Holds →
    s.objects.WellFormed → ReleaseCovers s.objects → OwnersLive s.objects →
    capabilities.Tables.teardown_step T t ws process next ⦃ r T' ws' =>
      Wrote (teardownResultOf · = ·) T t ws s process.slot.val keys
        (s.teardownStep (refOf process) (word64 next)) r T' ws' ⦄

end Krepi.Statements.Capabilities
