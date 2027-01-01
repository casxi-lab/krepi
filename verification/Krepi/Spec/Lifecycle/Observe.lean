module

public import Krepi.Spec.Lifecycle.Leave

/-!
# Lifecycle: a new process and what others learn of one

The entries `init`, `is_alive`, `query` and `watch`
(`docs/domains/objects-capabilities/lifecycle/contract.md`, `States and exit reasons`,
`Children`, `Queries and CPU time` and `Death notifications`).

`init` writes the record of a new process and links it at the end of the chain of its
owner. It checks nothing and does not fail. The slots, the process of the new thread, its
ASID and the rest of the creation are written by the other parts of the commit that calls
it. `is_alive` and `query` write nothing. `query` takes no time here: it reads the CPU
time as the ledger has it, without the time of the current dispatch.

`watch` registers a notification with an alive process, and signals it at once when the
process has left Alive. That signal follows no phase 0: it is the one transaction of its
call, so an injected fault takes its place, as it takes that of a registration (`Check and
execute`).
-/

@[expose] public section

namespace Krepi.Spec.Lifecycle

open Krepi.Spec.Objects (ObjectRef Owner)

/-! ## `init` and `is_alive` -/

/-- The chain of the children of process slot `owner` with process slot `child` at its end
(`Children`, The chain): the former last child before it, and the owner with it as its
last child, and as its first when the chain was empty. -/
def State.link (s : State) (child owner : Nat) : State :=
  let last := (s.recordAt owner).lastChild
  let s1 := s.modifyRecord child ({ · with previousSibling := last })
  let s2 := match last with
    | some l => s1.modifyRecord l ({ · with nextSibling := some child })
    | none => s1.modifyRecord owner ({ · with firstChild := some child })
  s2.modifyRecord owner ({ · with lastChild := some child })

/-- `lifecycle::init(process, owner)`: the record of the new process `process`, and its
link in the chain of its owner when that is a process; the kernel domain, which owns the
root, has no chain. -/
def State.init (s : State) (process : ObjectRef) (owner : Owner) : State :=
  let i := process.slot.toNat
  let s1 := s.modifyRecord i fun _ => .new
  match owner with
  | .process o => s1.link i o.slot.toNat
  | .kernel => s1

/-- `lifecycle::is_alive(process)`: whether `process` is the live reference of a process
whose state is Alive. Total: false for every other reference. -/
def State.isAlive (s : State) (process : ObjectRef) : Bool := s.alive process

/-! ## `query` -/

/-- The two selectors of `query`. -/
inductive Selector where
  | state
  | fault
  deriving DecidableEq, Repr, Inhabited

/-- The selector that a register names, 0 or 1 (`InvalidSelector`). -/
def selector (x : UInt64) : Except Error Selector :=
  if x = 0 then .ok .state else if x = 1 then .ok .fault else .error .invalidSelector

/-- The results of `query` for the process of slot `i`: its state, its reason, its exit
code and the CPU time that the budget ledger holds for its thread; or its fault record. -/
def State.status (s : State) (i : Nat) : Selector → Except Error Status
  | .state => do
    let r := s.recordAt i
    let t ← s.thread (s.processRef i)
    pure (.state r.state.value (Reason.value r.reason) r.code.toUInt64
      (s.ledger.state.recordAt t).cpu)
  | .fault => .ok (.ofRecord (s.recordAt i).fault)

/-- `lifecycle::query(caller, process, selector)`: it checks the form of the selector
(`InvalidSelector`), and then looks up `process` for the kind process with OBSERVE (the
errors of the lookup). It writes nothing. -/
def State.query (s : State) (caller : Ipc.Party) (process x : UInt64) : Except Error Status := do
  let sel ← selector x
  let target ← s.lookup caller.process process .query
  s.status target.slot.toNat sel

/-! ## `watch` -/

/-- Whether a position of the registrations is free: without a registration, or with one
whose notification is no longer live. -/
def State.freeWatch (s : State) (w : Option Registration) : Bool :=
  w.all fun r => !s.liveNotification r.notification

/-- The position that a new registration of a process takes, whose registrations are
`watches` (`Death notifications`, The call): slot 0 for the owner of the process when that
is free, and otherwise the lowest free one of the slots 1 to `WATCH_SLOTS` - 1. -/
def State.watchSlot (s : State) (watches : List (Option Registration)) (byOwner : Bool) :
    Option Nat :=
  let free := fun j => s.freeWatch (watches.getD j none)
  if byOwner && free 0 then some 0 else (List.range' 1 (WATCH_SLOTS - 1)).find? free

/-- The registrations `watches` of a process with that of `n` with `bits`: the bits joined
to those of the registration that holds `n`, or a new registration (`WatchCapacity`
without a free position). -/
def State.register (s : State) (watches : List (Option Registration)) (n : ObjectRef)
    (bits : UInt64) (byOwner : Bool) : Except Error (List (Option Registration)) :=
  match watches.findIdx? (·.any (·.notification == n)) with
  | some j => .ok (watches.modify j (·.map fun r => { r with bits := r.bits ||| bits }))
  | none =>
    match s.watchSlot watches byOwner with
    | some j => .ok (watches.set j (some ⟨n, bits⟩))
    | none => .error .watchCapacity

/-- `lifecycle::watch(caller, process, notification, bits, now)`: it checks the form of
`bits`, not 0 (`InvalidBits`), and makes the two lookups; then, for a target that is
alive, the registration (`WatchCapacity`), and for one that has left Alive, the signal of
the notification with `bits`. An injected fault gives `InjectedFault` where it would
succeed. The time is that of the enqueue of a thread that the signal completes, whose
queue is not modelled, so the definition does not take it. -/
def State.watch (s : State) (caller : Ipc.Party) (process notification bits : UInt64)
    (armed : Bool) : Except Error State := do
  if bits = 0 then throw .invalidBits
  let (target, n) ← s.lookupBoth caller.process process notification
  let i := target.slot.toNat
  let r := s.recordAt i
  if r.state = .alive then
    let byOwner := s.ownerAt .process i == some (.process caller.process)
    let watches ← s.register r.watches n bits byOwner
    inject armed
    pure (s.modifyRecord i ({ · with watches := watches }))
  else injected armed (s.signal n bits)

end Krepi.Spec.Lifecycle
