module

public import Krepi.Spec.Capabilities.Table

/-!
# Capabilities: lookup and the rights of operations

`Tables::lookup` of the contract's entry table
(`docs/domains/objects-capabilities/capabilities/contract.md`), with the rules
of `Lookup`, `Rights` and `Errors`, and the resolution of a handle that every
entry which takes a handle makes with the checks that its operation needs.

The eight checks, in their order, each with its error:

1. the slot number of the handle is below `capability_slots`
   (`InvalidHandle`);
2. the slot, as the caller sees it, holds a usable capability: it is not
   empty, reserved or retired (`NoCapability`);
3. the generation of the slot equals that of the handle (`StaleHandle`);
4. the kind of the entry is the kind that the operation needs (`WrongType`);
5. the reference of the entry is live, as `resolve` of the objects component
   gives it, and for a reply the reference of the calling thread
   (`StaleReference`);
6. the entry holds every right that the operation needs
   (`PermissionDenied`);
7. neither the entry nor any live ancestor that its path names is marked for
   revocation, except that `revoke` of the marked entry itself continues
   (`RevocationPending`);
8. the entry is not the source of a pending move, its `moving` is none
   (`TransferPending`).

`close` and `revoke` skip checks 4 and 5, and `close` skips check 6 as well;
`derive`, `copy` and `reserve` take a source of any kind, so check 4 passes
for them, and check 6 with GRANT and the requested rights. A resolution writes
nothing.

The rights that each operation of the other components needs on its handle
are constants of the operation (`Rights`, Rights of an operation; Control and
observation of a process): `Use` lists them with their kinds.
-/

@[expose] public section

namespace Krepi.Spec.Capabilities

open Krepi.Spec.Objects (Kind ObjectRef)

/-! ## The checks of an operation -/

/-- The checks of a handle that an operation makes (`Lookup`): the kind that
check 4 requires, none for an operation that takes any kind or skips it;
whether it makes check 5; the rights of check 6, 0 for an operation that
skips it; and whether it is a `revoke`, which check 7 lets continue on its
own mark. -/
structure Checks where
  kind : Option Kind
  object : Bool
  rights : Nat
  continuing : Bool
  deriving DecidableEq, Repr

/-- The resolution of handle `h` of the caller's table with the checks `c`:
the slot number and the entry, or the error of the first check that fails.
It writes nothing. -/
def State.resolveHandle (s : State) (caller : ObjectRef) (h : UInt64) (c : Checks) :
    Except CapabilityError (Nat × Entry) := do
  let i := Handle.slot h
  if s.slots ≤ i then throw .invalidHandle
  let e := s.view caller i
  if e.state != .usable then throw .noCapability
  if e.generation.toNat != Handle.generation h then throw .staleHandle
  if c.kind.any (· != e.kind) then throw .wrongType
  if c.object then
    match s.objects.resolve e.object (objectKind e.kind) with
    | .ok _ => pure ()
    | .error _ => throw .staleReference
  if !Rights.holds e.rights.toNat c.rights then throw .permissionDenied
  if (e.revocation == .removing && !c.continuing) || s.markedAncestor e.path then
    throw .revocationPending
  if !e.moving.isNone then throw .transferPending
  pure (i, e)

/-- The checks of `lookup` for an operation that needs the kind `k` and the
rights `r`: all eight. -/
def Checks.lookup (k : Kind) (r : Nat) : Checks := ⟨some k, true, r, false⟩

/-- The checks of the source of `derive`, `copy` and `reserve`: any kind,
check 5, and GRANT with the requested rights. -/
def Checks.source (requested : Nat) : Checks := ⟨none, true, GRANT ||| requested, false⟩

/-- The checks of `close`: checks 1 to 3, 7 and 8. -/
def Checks.close : Checks := ⟨none, false, 0, false⟩

/-- The checks of `revoke`: checks 1 to 3 and 6 to 8, with REVOKE, and the
continuation of its own revocation. -/
def Checks.revoke : Checks := ⟨none, false, REVOKE, true⟩

/-! ## `Tables::lookup` -/

/-- What a lookup gives: the reference of the entry of a usable capability of
the caller's table, the reference of its object and its badge (`Lookup`). -/
structure Found where
  entry : EntryRef
  object : ObjectRef
  badge : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- `Tables::lookup(root, caller, handle, kind, rights)`: the eight checks in
their order for an operation that needs the kind and the rights, and the
entry of the capability with its object and badge. It writes nothing. -/
def State.lookup (s : State) (caller : ObjectRef) (h : UInt64) (k : Kind) (rights : UInt8) :
    Except CapabilityError Found := do
  let (i, e) ← s.resolveHandle caller h (.lookup k rights.toNat)
  pure ⟨refAt caller i e.generation, e.object, e.badge⟩

/-- The keys of the items that the resolution of handle `h` reads: its entry,
the entries that the live references of its path name, and the slot of its
object (`Work bounds`, at most 17 entries and one slot). -/
def State.resolveKeys (s : State) (caller : ObjectRef) (h : UInt64) : List Key :=
  let i := Handle.slot h
  let e := s.view caller i
  .entry caller.slot.toNat i :: (e.path.filter s.live).map (·.key) ++ objectKey e.object e.kind

/-! ## The rights of operations -/

/-- The operations of other components that look up a handle, with the right
that each needs (`Rights`): the IPC component's call, receive and reply; the
signal of and the wait on a notification; the forced kill, the reaping by the
owner, the queries and the subscription to the death notification of a
process; the binding of a thread as the receive thread of an endpoint; the
creation right on a process; the query of a device directory and the
creation of a device grant from it; and the mapping of the window and the
binding of the interrupt of a device grant. That the reaping is by the owner
is a rule of the lifecycle component. -/
inductive Use where
  | call
  | receive
  | reply
  | signal
  | wait
  | kill
  | reap
  | query
  | subscribe
  | bindReceiver
  | create
  | queryDevices
  | issueGrant
  | mapWindow
  | bindInterrupt
  deriving DecidableEq, Repr, Inhabited

/-- The kind of the capability that an operation looks up. -/
def Use.kind : Use → Kind
  | .call | .receive => .endpoint
  | .reply => .reply
  | .signal | .wait => .notification
  | .kill | .reap | .query | .subscribe | .create => .process
  | .bindReceiver => .thread
  | .queryDevices | .issueGrant => .deviceDirectory
  | .mapWindow | .bindInterrupt => .deviceGrant

/-- The right that an operation needs: CONTROL authorizes the kill and the
reaping of a process and the binding of a thread, and OBSERVE the queries and
the subscription of a process; no other right authorizes them. -/
def Use.right : Use → Nat
  | .call => SEND
  | .receive => RECEIVE
  | .reply => REPLY
  | .signal => SIGNAL
  | .wait => WAIT
  | .kill | .reap | .bindReceiver => CONTROL
  | .query | .subscribe => OBSERVE
  | .create => CREATE
  | .queryDevices => OBSERVE
  | .issueGrant => ISSUE
  | .mapWindow => MAP
  | .bindInterrupt => INTERRUPT

/-- The lookup of handle `h` for the operation `u`. -/
def State.lookupFor (s : State) (caller : ObjectRef) (h : UInt64) (u : Use) :
    Except CapabilityError Found :=
  s.lookup caller h u.kind (UInt8.ofNat u.right)

end Krepi.Spec.Capabilities
