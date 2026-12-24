module

public import Krepi.Spec.Creation.Checks

/-!
# Creation: `create_endpoint` and `create_notification`

The two operations that create one object with its first capability
(`docs/domains/objects-capabilities/creation/contract.md`, `Endpoints` and
`Notifications`). Each makes its checks in the order of its section, before its
first write, and then one transaction: the occupation of the slot of the object
with the caller as its owner, the charge of the object to its item, and the
entry of the first capability with the charge of its capability slot
(`Krepi.Spec.Creation.FirstCaps`). `create_endpoint` writes the bound thread of
the endpoint in the same write set. A new notification has the word 0 and empty
queues without a write, since the waits component reads what an earlier occupant
of the slot left as cleared, so `create_notification` writes no field of that
component. The result is the handle of the new capability alone.

The caller is the process of the calling thread, whose reference the dispatch
gives. The entries make no check of it: a lookup of `create` that names the
caller's own process shows that it is live. `armed` is whether a fault-injection
point of the write phase is armed in a test build: the call then fails exactly
where it would have succeeded, and changes nothing.
-/

@[expose] public section

namespace Krepi.Spec.Creation

open Krepi.Spec.Objects (ObjectRef SimpleKind)
open Krepi.Spec.Capabilities (Found)

/-! ## The checks and the transaction of a new object -/

/-- The checks of a creation that come after the object state of its handles:
slot `slot` of the caller's table, one object more of the caller's item of the
kind, and a free slot of its pool in the ordinary class (`Endpoints`, Checks, 3
to 5; `Notifications`, Checks). -/
def Core.checkObject (c : Core) (caller : ObjectRef) (kind : SimpleKind) (slot : UInt64) :
    Except Error Unit := do
  c.checkTarget caller slot
  c.checkItem caller kind.item
  let _ ← c.choosePool kind.pool

/-- The transaction of a new object: the state with its slot, its charge and its
first capability, the reference of the object and the handle of the capability.
After the checks of a creation it does not fail (`Errors`, Totality). -/
def Core.makeObject (c : Core) (caller : ObjectRef) (kind : SimpleKind) (slot : UInt64) :
    Except Error (Core × ObjectRef × UInt64) := do
  let (caps, r, h) ← (FirstCaps.createObject c.caps caller kind slot).mapError .capability
  pure ({ c with caps }, r, h)

/-! ## `create_endpoint` -/

/-- The checks of `create_endpoint` in their order; it gives the thread that the
lookup of `thread` found. -/
def Core.createEndpointChecks (c : Core) (caller : ObjectRef) (create thread slot : UInt64) :
    Except Error Found := do
  c.checkSlot slot
  let (own, bound) ← both (c.lookupCreate caller create) (c.lookupThread caller thread)
  checkOwn caller own
  c.checkThreadAlive bound
  c.checkObject caller .endpoint slot
  pure bound

/-- `creation::create_endpoint(create, thread, slot)`: an endpoint owned by the
caller and bound to the thread of the capability `thread`, by the reference that
the lookup gave, with its first capability in slot `slot` of the caller's table
with every right of an endpoint. It gives the handle of that capability. -/
def Core.createEndpoint (c : Core) (caller : ObjectRef) (create thread slot : UInt64)
    (armed : Bool) : Except Error (Core × UInt64) := do
  let bound ← c.createEndpointChecks caller create thread slot
  let (c', r, h) ← c.makeObject caller .endpoint slot
  if armed then throw .injectedFault
  pure ({ c' with bound := c'.bound.set r.slot.toNat (some bound.object) }, h)

/-! ## `create_notification` -/

/-- The checks of `create_notification` in their order. -/
def Core.createNotificationChecks (c : Core) (caller : ObjectRef) (create slot : UInt64) :
    Except Error Unit := do
  c.checkSlot slot
  let own ← c.lookupCreate caller create
  checkOwn caller own
  c.checkObject caller .notification slot

/-- `creation::create_notification(create, slot)`: a notification owned by the
caller, with its first capability in slot `slot` of the caller's table with every
right of a notification. It gives the handle of that capability. -/
def Core.createNotification (c : Core) (caller : ObjectRef) (create slot : UInt64)
    (armed : Bool) : Except Error (Core × UInt64) := do
  c.createNotificationChecks caller create slot
  let (c', _, h) ← c.makeObject caller .notification slot
  if armed then throw .injectedFault
  pure (c', h)

/-! ## The items of the write sets -/

/-- The items of the write set of a creation of an object of the kind `kind` into
slot `slot` (`Check and execute`): the slot of the object, the lowest free one of
the ordinary range; the counts of its pool; the process slot of the caller, whose
quota record takes the two charges; and the new entry. -/
def Core.createKeys (c : Core) (caller : ObjectRef) (kind : SimpleKind) (slot : UInt64) :
    List Key :=
  match c.choosePool kind.pool with
  | .ok i =>
    [.slot kind.pool i.toNat, .counts kind.pool, .slot .process caller.slot.toNat,
      .entry caller.slot.toNat slot.toNat]
  | .error _ => []

end Krepi.Spec.Creation
