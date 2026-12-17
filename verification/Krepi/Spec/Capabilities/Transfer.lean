module

public import Krepi.Spec.Capabilities.Close

/-!
# Capabilities: the table side of a transfer

`Tables::reserve`, `Tables::commit` and `Tables::abort` of the contract's entry
table (`docs/domains/objects-capabilities/capabilities/contract.md`), with the
rules of `Transfer`, `Capability counts` and `Check and execute`. The IPC
component composes them with its message, and the creation component reserves
and commits each initial capability of a child, as a copy, in the write set of
the commit that creates the child, in a slot that its rules fix or that the
creator names; this page states the three entries alone.

- `reserve(root, buffer, sender, source, rights, mode, receiver, slot)` checks
  its rights mask (`InvalidRights`) and the range of the receive slot
  (`InvalidSlot`); then the source of the sender's table, as `Lookup` states,
  with GRANT and the requested rights; then `SlotOccupied` and
  `GenerationExhausted` of the receive slot of the receiver's table; and last
  `DepthExceeded`. The reserved entry is a child of the source with the
  requested rights and the badge of the source, counted for its object and
  charged to the receiver; its `state` records the mode, and a move records
  the reservation in the `moving` of the source, which hides the source from
  every lookup (`TransferPending`). No lookup reaches a reserved entry
  (`NoCapability`), and its slot is not free (`SlotOccupied`). The
  reservation is named by its entry reference, never by a handle.
- `commit(root, buffer, reservation)` refuses a reservation whose entry is no
  longer reserved at both generations of its reference, or one for a move
  whose source, the entry of the first reference of its path, is no longer
  live with the reservation in its `moving` (`TransferGone`), and then one in
  the subtree of a pending revocation, a live ancestor of which is marked
  (`RevocationPending`). It makes the entry usable and gives the receiver's
  handle of it; for a move it then deletes the source as `close` does, so the
  received capability takes its place among its siblings. A commit of a copy
  changes no count; a copy whose source has been closed commits below the
  nearest live ancestor that it then has.
- `abort(root, buffer, reservation)` deletes a reservation that is still
  reserved at both generations of its reference, crediting the receiver,
  taking it from the count of its object and clearing the `moving` of a live
  source of a move, and gives `aborted`; otherwise it gives `gone` and changes
  nothing. It has no error of the error table, and never restores a deleted
  source or touches a slot that another capability has taken since.

Write sets: `reserve` 5 items, as `derive`; `commit` the reservation and, for a
move, the items of the deletion of the source; `abort` the items of the
deletion of the reservation (`Check and execute`).
-/

@[expose] public section

namespace Krepi.Spec.Capabilities

open Krepi.Spec.Objects (ObjectRef)

/-! ## `Tables::reserve` -/

/-- `Tables::reserve(root, buffer, sender, source, rights, mode, receiver,
slot)`: the reservation in slot `slot` of the receiver's table, a child of the
source with the requested rights and the badge of the source, reserved for a
copy or a move; for a move, the reservation in the `moving` of the source. It
gives the entry reference of the reservation. -/
def State.reserve (s : State) (sender : ObjectRef) (source rights : UInt64) (mode : TransferMode)
    (receiver : ObjectRef) (slot : UInt64) : Except CapabilityError (State × EntryRef) := do
  if !Rights.wellFormed rights.toNat then throw .invalidRights
  if s.slots ≤ slot.toNat then throw .invalidSlot
  let (si, se) ← s.resolveHandle sender source (.source rights.toNat)
  s.checkTarget receiver slot.toNat
  let (src, path) ← s.newPath sender si se
  let st := match mode with
    | .copy => EntryState.reservedCopy
    | .move => .reservedMove
  let c : Capability := ⟨st, se.kind, UInt8.ofNat rights.toNat, se.object, se.badge, path⟩
  let (s', r) ← s.place receiver slot.toNat c src
  match mode with
  | .copy => pure (s', r)
  | .move => pure (s'.update src ({ · with moving := r }), r)

/-- The keys of the write set of `reserve`: the reservation, the source, its
former last child, the object slot and the process slot of the receiver's
table. -/
def State.reserveKeys (s : State) (sender : ObjectRef) (source : UInt64) (receiver : ObjectRef)
    (slot : UInt64) : List Key :=
  match s.childOf sender source with
  | some (src, se) => s.placeKeys receiver slot.toNat ⟨.usable, se.kind, 0, se.object, 0, []⟩ src
  | none => []

/-! ## `Tables::commit` -/

/-- The checks of `commit` on the reservation `r`, in their order: its entry
reserved at both generations, and for a move its source live with `r` in its
`moving` (`TransferGone`); no live ancestor marked (`RevocationPending`). It
gives the entry of the reservation. -/
def State.checkCommit (s : State) (r : EntryRef) : Except CapabilityError Entry :=
  match s.deref? r with
  | some e =>
    let src := e.path.headD .none
    if !s.reservedAt r then .error .transferGone
    else if e.state == .reservedMove &&
        !(s.live src && (s.deref? src).any (·.moving == r)) then .error .transferGone
    else if s.markedAncestor e.path then .error .revocationPending
    else .ok e
  | none => .error .transferGone

/-- `Tables::commit(root, buffer, reservation)`: the reservation usable, and
for a move the deletion of its source; it gives the receiver's handle of the
received capability. -/
def State.commit (s : State) (r : EntryRef) : Except CapabilityError (State × UInt64) := do
  let e ← s.checkCommit r
  let s1 := s.setEntry r.process.toNat r.slot.toNat { e with state := .usable }
  let h := Handle.make r.slot.toNat r.generation.toNat
  if e.state == .reservedMove then
    let src := e.path.headD .none
    let s2 ← s1.remove src.process.toNat src.slot.toNat
    pure (s2, h)
  else pure (s1, h)

/-- The keys of the write set of `commit`: the reservation and, for a move,
the keys of the deletion of the source. -/
def State.commitKeys (s : State) (r : EntryRef) : List Key :=
  match s.checkCommit r with
  | .ok e =>
    if e.state == .reservedMove then
      let src := e.path.headD .none
      let s1 := s.setEntry r.process.toNat r.slot.toNat { e with state := .usable }
      r.key :: s1.removeKeys src.process.toNat src.slot.toNat
    else [r.key]
  | .error _ => []

/-! ## `Tables::abort` -/

/-- `Tables::abort(root, buffer, reservation)`: the deletion of a reservation
still reserved at both generations of its reference, `aborted`; or `gone`
without a change. -/
def State.abort (s : State) (r : EntryRef) : Except CapabilityError (State × AbortResult) :=
  if s.reservedAt r then
    (s.remove r.process.toNat r.slot.toNat).map fun s' => (s', .aborted)
  else .ok (s, .gone)

/-- The keys of the write set of `abort`: the items of the deletion of the
reservation, none when it is gone. -/
def State.abortKeys (s : State) (r : EntryRef) : List Key :=
  if s.reservedAt r then s.removeKeys r.process.toNat r.slot.toNat else []

end Krepi.Spec.Capabilities
