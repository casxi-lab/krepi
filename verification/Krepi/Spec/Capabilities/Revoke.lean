module

public import Krepi.Spec.Capabilities.Close

/-!
# Capabilities: revocation in two phases

`Tables::revoke` of the contract's entry table
(`docs/domains/objects-capabilities/capabilities/contract.md`), with the rules
of `Revocation`, `Check and execute` and `Work bounds`.

`revoke(root, buffer, caller, handle)` makes checks 1 to 3 and 6 to 8 of
`Lookup` with REVOKE: a capability whose object has gone can be revoked, and
check 7 lets a `revoke` of the marked entry itself continue, while a mark on a
live ancestor refuses it, so a revocation inside the subtree of another is
taken over by the outer one. The subtree of the revocation is the
descendants of the target, which is not part of it. Each call is one
transaction:

- the target has no child and is not marked: the revocation completes at
  once, without a write;
- the target has a child and is not marked: the pending transition sets its
  mark to removing and ends the call with `Again`;
- the target is marked: one step removes at most `REVOKE_BATCH`
  capabilities, each time walking from the target by `first_child` down to
  an entry without children and deleting that leaf as `close` does, a
  reservation as `abort` does; so the subtree goes in post-order. The step
  that leaves the target without a child, or that finds it so, clears the
  mark in its write set and reports completion; every other step ends the
  call with `Again`.

Every step ends the call with `Again` unless it completes the revocation,
whether an interrupt is pending or not, as the dispatch contract reads the
preemption points of a long operation: the call reads no interrupt, and the
progress is the mark of the target and the subtree that remains, in the
tables (`Revocation`, Continuation and progress). The result is completion
and no count. The walk from the target follows at most `MAX_DEPTH` first
children, the bound of a path. The drains of device grants, the settlement of
the waits through the subtree and the end of the transfers of its
reservations in the IPC component are parts of the composing operations.

Write sets: the pending transition writes the target, 1 item; a step, for
each removed capability, the items of its deletion, and the target.
-/

@[expose] public section

namespace Krepi.Spec.Capabilities

open Krepi.Spec.Objects (ObjectRef)

/-- The entry reached from `r` by following live first children, at most `n`
times: from a target, the leaf that a step removes next. -/
def State.leafFrom (s : State) (r : EntryRef) : Nat → EntryRef
  | 0 => r
  | n + 1 =>
    match s.deref? r with
    | some e => if s.live e.firstChild then s.leafFrom e.firstChild n else r
    | none => r

/-- Whether the entry that `r` names has a live first child, a child. -/
def State.hasChild (s : State) (r : EntryRef) : Bool :=
  (s.deref? r).any fun e => s.live e.firstChild

/-- The removal of at most `n` leaves below the target `r`, one after the
other, each on the state that the one before leaves, with the keys of their
deletions. -/
def State.removeLeaves (s : State) (r : EntryRef) : Nat → Except CapabilityError (State × List Key)
  | 0 => .ok (s, [])
  | n + 1 =>
    if s.hasChild r then do
      let l := s.leafFrom r MAX_DEPTH
      let keys := s.removeKeys l.process.toNat l.slot.toNat
      let s' ← s.remove l.process.toNat l.slot.toNat
      let (s'', ks) ← s'.removeLeaves r n
      pure (s'', keys ++ ks)
    else .ok (s, [])

/-- One step of the revocation whose target is `r`, with the keys of its
write set: at most `REVOKE_BATCH` leaves removed, then the mark cleared and
completion when the target has no child left, or `Again`. -/
def State.revokeStepKeyed (s : State) (r : EntryRef) :
    Except CapabilityError (State × RevokeResult × List Key) := do
  let (s', keys) ← s.removeLeaves r REVOKE_BATCH
  if s'.hasChild r then pure (s', .again, keys)
  else pure (s'.update r ({ · with revocation := .clear }), .complete, r.key :: keys)

/-- One step of the revocation whose target is `r`. -/
def State.revokeStep (s : State) (r : EntryRef) : Except CapabilityError (State × RevokeResult) :=
  (s.revokeStepKeyed r).map fun (s', v, _) => (s', v)

/-- `Tables::revoke(root, buffer, caller, handle)`: checks 1 to 3 and 6 to 8
of the lookup of `handle` with REVOKE; then completion at once for a target
without a child, the pending transition for an unmarked target with a child,
or a step of the revocation of a marked target. -/
def State.revoke (s : State) (caller : ObjectRef) (h : UInt64) :
    Except CapabilityError (State × RevokeResult) := do
  let (i, e) ← s.resolveHandle caller h .revoke
  let r := refAt caller i e.generation
  if e.revocation == .removing then s.revokeStep r
  else if s.hasChild r then pure (s.update r ({ · with revocation := .removing }), .again)
  else pure (s, .complete)

/-- The keys of the write set of `revoke`: the target for the pending
transition, the keys of a step, and none for a completion at once. -/
def State.revokeKeys (s : State) (caller : ObjectRef) (h : UInt64) : List Key :=
  match s.resolveHandle caller h .revoke with
  | .ok (i, e) =>
    let r := refAt caller i e.generation
    if e.revocation == .removing then
      match s.revokeStepKeyed r with
      | .ok (_, _, keys) => keys
      | .error _ => []
    else if s.hasChild r then [r.key] else []
  | .error _ => []

end Krepi.Spec.Capabilities
