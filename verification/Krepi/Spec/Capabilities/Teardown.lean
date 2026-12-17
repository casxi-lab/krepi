module

public import Krepi.Spec.Capabilities.Revoke

/-!
# Capabilities: the teardown of a table

`Tables::teardown_step` of the contract's entry table
(`docs/domains/objects-capabilities/capabilities/contract.md`), with the rules
of `Teardown of a table`, `Check and execute` and `Work bounds`.

`teardown_step(root, buffer, process, next)` closes the table of a process
that is destroyed, in steps, for the lifecycle component, which stores the
progress `next`, a slot number, in the dying process, starts it from 0 and
orders the steps among the other steps of the destruction; that ordering and
the checks of the destruction are the lifecycle component's. A step checks its
progress, which is below `capability_slots` (`InvalidSlot`), before its first
write, and takes the slots from `next` up to, but not including,
`next + REVOKE_BATCH`, within the table, as the dying process sees them:

- when one of them is the target of a pending revocation, a usable entry
  whose mark is set, the step instead makes one step of the revocation of the
  lowest such slot and gives `next` unchanged, so that a later step closes the
  slots once that revocation is complete;
- otherwise, in ascending order, it deletes each usable entry as `close`
  does, without its refusals for a pending revocation or a pending move, and
  each reservation as `abort` does, passes the empty and retired slots, and
  gives `next + REVOKE_BATCH`, or completion after the last slot.

Deleting an entry moves its children into its place, so the capabilities that
the dying process gave to other processes keep their rights and their
ancestors in other tables, and an entry that is in the subtree of a
revocation pending elsewhere is closed all the same. The contract has every
slot of the table empty or retired after the last step, and the capability
slots of the process count no usage; the specification states that a step
whose batch holds no pending target leaves no capability in its batch, and
that the steps end. That the table stays empty rests on the composers, which
fill no entry of a dying table, and that the usage is 0 on the alignment of
the first capabilities of a process by the creation component.

Write sets: the items of the deletions of at most `REVOKE_BATCH` entries, with
the process slot of the dying table once, or the items of one step of a
revocation, at most 37 items (`Check and execute`).
-/

@[expose] public section

namespace Krepi.Spec.Capabilities

open Krepi.Spec.Objects (ObjectRef)

/-- The slots that a step from the progress `n` takes: from `n` up to
`n + REVOKE_BATCH`, within the table. -/
def State.batch (s : State) (n : Nat) : List Nat := List.range' n (min REVOKE_BATCH (s.slots - n))

/-- The lowest slot of the batch whose entry is the target of a pending
revocation: usable, with its mark set, as `process` sees it. -/
def State.pendingTarget? (s : State) (process : ObjectRef) (n : Nat) : Option Nat :=
  (s.batch n).find? fun i =>
    let e := s.view process i
    e.state == .usable && e.revocation == .removing

/-- The deletion of the filled entries of the batch, in ascending order, each
on the state that the one before leaves, with the keys of their deletions. -/
def State.closeBatch (s : State) (process : ObjectRef) :
    List Nat → Except CapabilityError (State × List Key)
  | [] => .ok (s, [])
  | i :: is =>
    if (s.view process i).filled then do
      let keys := s.removeKeys process.slot.toNat i
      let s' ← s.remove process.slot.toNat i
      let (s'', ks) ← s'.closeBatch process is
      pure (s'', keys ++ ks)
    else s.closeBatch process is

/-- One step of the teardown of the table of `process` from the progress
`next`, with the keys of its write set. -/
def State.teardownStepKeyed (s : State) (process : ObjectRef) (next : UInt64) :
    Except CapabilityError (State × TeardownResult × List Key) := do
  let n := next.toNat
  if s.slots ≤ n then throw .invalidSlot
  match s.pendingTarget? process n with
  | some i =>
    let (s', _, keys) ← s.revokeStepKeyed (refAt process i (s.view process i).generation)
    pure (s', .next next, keys)
  | none =>
    let (s', keys) ← s.closeBatch process (s.batch n)
    let r :=
      if n + REVOKE_BATCH < s.slots then TeardownResult.next (UInt64.ofNat (n + REVOKE_BATCH))
      else .complete
    pure (s', r, keys)

/-- `Tables::teardown_step(root, buffer, process, next)`: one step of the
teardown of the table of `process` from the progress `next`. -/
def State.teardownStep (s : State) (process : ObjectRef) (next : UInt64) :
    Except CapabilityError (State × TeardownResult) :=
  (s.teardownStepKeyed process next).map fun (s', r, _) => (s', r)

/-- The keys of the write set of a step of the teardown. -/
def State.teardownKeys (s : State) (process : ObjectRef) (next : UInt64) : List Key :=
  match s.teardownStepKeyed process next with
  | .ok (_, _, keys) => keys
  | .error _ => []

end Krepi.Spec.Capabilities
