module

public import Krepi.Spec.Capabilities.Derive

/-!
# Capabilities: close and the deletion of an entry

`Tables::close` of the contract's entry table
(`docs/domains/objects-capabilities/capabilities/contract.md`), with the rules
of `Close`, `Derivation links`, `Capability counts` and `Check and execute`,
and the deletion of a filled entry that `close`, the steps of a revocation
and of a teardown, `abort` and the commit of a move share.

`close(root, buffer, caller, handle)` makes checks 1 to 3, 7 and 8 of
`Lookup`: it needs no right, and a capability whose object has gone can be
closed. The deletion of a filled entry then, in one write set:

- unlinks it from its sibling chain, its children taking its place in their
  order: the previous sibling, or the nearest live ancestor as the end of the
  chain, then points to the first child, and the last child to the next
  sibling; without children the neighbours point to each other. The paths of
  the children are not rewritten: the reference of the deleted entry in them
  goes stale (`Close`, Descendants stay; Order of siblings);
- for a reservation of a move, clears the `moving` of its source, the entry
  that the first reference of its path names, while that source is live with
  this reservation in its `moving` (`Transfer`, Abort);
- empties the entry at its next generation, or retires it at
  $2^{48} - 1$ (`Handles`, Generations);
- credits the process of the table one capability slot;
- for an entry that is not a reply and whose reference is live, takes one
  from the count of its object; when that count reaches 0 for an endpoint or a
  notification, releases the object with `release` of the objects component
  on its slot and the counts of its pool and credits its owner one endpoint or
  notification, of the ordinary class, in which the creation component
  allocates them (`Capability counts`, Release at the last capability).

Its write set: the entry; its previous and next siblings; its first and last
children; its nearest live ancestor; the object slot; the process slot of the
table; and, for the last capability of an endpoint or a notification, the
counts of its pool and the process slot of its owner, 10 items.
-/

@[expose] public section

namespace Krepi.Spec.Capabilities

open Krepi.Spec.Objects (Kind ObjectRef ObjectTable Pool Item Owner)

/-! ## Unlinking -/

/-- The reference itself when it is live, none otherwise. -/
def State.liveOr (s : State) (r : EntryRef) : EntryRef := if s.live r then r else .none

/-- The state with the entry `e` unlinked from its sibling chain and its
children in its place, in their order (`Close`, Descendants stay). Only link
fields change, so the liveness of every reference stays. -/
def State.unlink (s : State) (e : Entry) : State :=
  let a := s.nearest e.path
  let prev := s.liveOr e.previous
  let next := s.liveOr e.next
  let (head, tail) := if s.live e.firstChild then (e.firstChild, e.lastChild) else (next, prev)
  let s1 := if s.live prev then s.update prev ({ · with next := head })
    else s.update a ({ · with firstChild := head })
  let s2 := if s.live e.firstChild then
      (s1.update e.firstChild ({ · with previous := prev })).update e.lastChild
        ({ · with next := next })
    else s1
  if s.live next then s2.update next ({ · with previous := tail })
  else s2.update a ({ · with lastChild := tail })

/-! ## The release at the last capability -/

/-- The quota item that counts the kind released at its last capability: the
endpoints and the notifications. -/
def releasedItem? : Kind → Option Item
  | .endpoint => some .endpoints
  | .notification => some .notifications
  | _ => none

/-- The release of the object `r` of pool `q` at its last capability: the
effect of `release` of the objects component on its slot and the counts of
its pool, written back, and the credit of one item to its owner, the kernel
domain or a live process, ordinary. -/
def State.release (s : State) (q : Pool) (r : ObjectRef) (item : Item) :
    Except CapabilityError State :=
  match s.objects.slot? q r.slot.toNat with
  | none => .error .staleReference
  | some sl =>
    match ObjectTable.releaseCopy q r sl (s.objects.counts q) with
    | .error e => .error (.ofObject e)
    | .ok (sl', c') =>
      let s1 := { s with objects := (s.objects.setSlot q r.slot.toNat sl').setCounts q c' }
      match sl.owner? with
      | some .kernel =>
        match s1.objects.kernel.credit item 1 .ordinary with
        | .ok k => .ok { s1 with objects := { s1.objects with kernel := k } }
        | .error e => .error (.ofObject e)
      | some (.process o) =>
        match s1.objects.resolve o .process with
        | .ok _ => s1.withRecord o.slot.toNat (·.credit item 1 .ordinary)
        | .error e => .error (.ofObject e)
      | none => .error .staleReference

/-- The count of the object of the deleted entry `e` with one less, and the
release of an endpoint or a notification whose count that makes 0: nothing for
a reply or a reference that is not live (`Capability counts`, Changes). -/
def State.dropCount (s : State) (e : Entry) : Except CapabilityError State :=
  match e.kind, e.kind.pool? with
  | .reply, _ => .ok s
  | k, some q =>
    match s.objects.resolve e.object k with
    | .ok _ =>
      let n := s.countAt q e.object.slot.toNat
      let s1 := s.setCount q e.object.slot.toNat (n - 1)
      match releasedItem? k with
      | some item => if n ≤ 1 then s1.release q e.object item else .ok s1
      | none => .ok s1
    | .error _ => .ok s
  | _, none => .ok s

/-- The keys of the release that the deletion of `e` makes: the counts of the
pool and the record of the owner, when `e` is the last capability of a live
endpoint or notification; none otherwise. -/
def State.releaseKeys (s : State) (e : Entry) : List Key :=
  match e.kind.pool?, releasedItem? e.kind, s.objects.resolve e.object e.kind with
  | some q, some _, .ok sl =>
    if s.countAt q e.object.slot.toNat ≤ 1 then
      .counts q :: match sl.owner? with
        | some (.process o) => [.record o.slot.toNat]
        | _ => [.kernel]
    else []
  | _, _, _ => []

/-! ## The deletion of an entry -/

/-- The deletion of the filled entry of slot `i` of the table of process slot
`p`, as `close` makes it without its checks: unlinked, the `moving` of the
source of a reservation for a move cleared, emptied or retired, the credit of
one capability slot to the process of the table, and the count of its object
with the release at the last capability. Nothing changes for a slot that
holds no filled entry. -/
def State.remove (s : State) (p i : Nat) : Except CapabilityError State :=
  match s.entry? p i with
  | some e =>
    if !e.filled then .ok s
    else
      let s1 := s.unlink e
      let src := e.path.headD .none
      let s2 := if e.state == .reservedMove && (s1.deref? src).any (·.moving == e.ref p i) then
          s1.update src ({ · with moving := .none })
        else s1
      do
        let s3 ← (s2.setEntry p i e.deleted).credit p
        s3.dropCount e
  | none => .ok s

/-- The keys of the deletion of the entry of slot `i` of the table of process
slot `p`: the entry; its live previous and next siblings, first and last
children and nearest live ancestor; the object slot; the process slot of the
table; and the keys of the release. -/
def State.removeKeys (s : State) (p i : Nat) : List Key :=
  match s.entry? p i with
  | some e =>
    if !e.filled then []
    else
      .entry p i :: ([e.previous, e.next, e.firstChild, e.lastChild, s.nearest e.path].filter
          s.live).map (·.key) ++
        objectKey e.object e.kind ++ .record p :: s.releaseKeys e
  | none => []

/-! ## `Tables::close` -/

/-- `Tables::close(root, buffer, caller, handle)`: checks 1 to 3, 7 and 8 of
the lookup of `handle`, then the deletion of its entry. -/
def State.close (s : State) (caller : ObjectRef) (h : UInt64) : Except CapabilityError State := do
  let (i, _) ← s.resolveHandle caller h .close
  s.remove caller.slot.toNat i

/-- The keys of the write set of `close`. -/
def State.closeKeys (s : State) (caller : ObjectRef) (h : UInt64) : List Key :=
  s.removeKeys caller.slot.toNat (Handle.slot h)

end Krepi.Spec.Capabilities
