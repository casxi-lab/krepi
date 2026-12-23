module

public import Krepi.Spec.Waits.WaitSet

/-!
# Waits: ready sources, releases, revocations and kills

`waits::source_ready`, `waits::drain`, `waits::revoked`, `waits::unpause` and
`waits::cancel` of the contract's entry table
(`docs/domains/ipc-waits/waits/contract.md`), with the rules of `Wait sets`,
`Single winner`, `Revocation and release`, `Cancellation` and `Check and
execute`.

`source_ready(endpoint, thread)`, when a call joins the queue of an endpoint,
resolves the thread that the endpoint is bound to (`WrongPool`,
`StaleReference`) and completes its wait when it waits on its wait set with
that endpoint registered, with the position as ready; otherwise it gives none
and changes nothing.

`drain(target)`, before the release of an object by the destruction of its
owner, completes one wait on it and gives its thread, or none when no wait on
it remains. For a notification, whose reference it resolves, it takes the first
thread of the waiter queue: a direct waiter ends with `PeerClosed` and a
wait-set waiter with the position reported removed. For an endpoint it resolves
the thread that the endpoint is bound to and completes its wait when it waits
on its wait set with that endpoint registered, with the position reported
removed. The process of a bound thread may have been reaped before the owner
of the endpoint is destroyed, which leaves the binding stale: a reference of a
thread that is not live has no wait on the endpoint, so `drain` gives none
for it.

`revoked(thread, target)`, in the pending transition of a revocation, resolves
the thread and gives the first entry of its pending wait, in the order of its
entries and then of the positions of its registrations, that lies in the
subtree of the target, with the positions of a wait set whose entries lie in
it and the generation of the wait; none otherwise. It writes nothing.

`unpause(thread, entry)` resolves the thread and, when its pause names the
entry, clears the pause and gives the thread; none otherwise.

`cancel(thread)`, the part of this page in the kill of a thread, resolves it
and ends a wait of this page without a result, or clears a pause; it does
nothing for a wait of the IPC component, which `ipc::settle` ends, and for a
thread without a wait or a pause.
-/

@[expose] public section

namespace Krepi.Spec.Waits

open Krepi.Spec.Objects (ObjectRef)
open Krepi.Spec.Capabilities (EntryRef)

/-! ## `waits::source_ready` -/

/-- The position at which thread slot `t` registers the endpoint `ep` while it
waits on its wait set, none otherwise. -/
def State.waitsOnEndpoint (s : State) (t : Nat) (ep : ObjectRef) : Option Nat :=
  if (s.waitAt t).kind == .waitSet then
    (s.positionsWith t fun x => x.kind == .endpoint && x.object == ep).head?
  else none

/-- `waits::source_ready(endpoint, thread)`: the resolution of the bound
thread, then the end of its wait on its wait set with the position of the
endpoint ready, or none. -/
def State.sourceReady (s : State) (ep bound : ObjectRef) :
    Except WaitsError (State × Option ObjectRef) := do
  let t ← s.resolveThread bound
  match s.waitsOnEndpoint t ep with
  | some p =>
    pure (s.endWait t (some ⟨.success, .report (s.reportOf t [p] [])⟩) none [], some bound)
  | none => pure (s, none)

/-- The keys of the write set of `source_ready`: those of the end of the wait,
none without one. -/
def State.sourceReadyKeys (s : State) (ep bound : ObjectRef) : List Key :=
  match s.resolveThread bound with
  | .ok t => if (s.waitsOnEndpoint t ep).isSome then s.endKeys t else []
  | .error _ => []

/-! ## `waits::drain` -/

/-- The end of the wait on a wait set of thread slot `t` whose source at
position `p` is released: the report with that position removed, and its
registration cleared. -/
def State.endRemoved (s : State) (t p : Nat) : State :=
  s.endWait t (some ⟨.success, .report (s.reportOf t [] [p])⟩) none [p]

/-- The wait that `drain` ends, with the position of a wait set that it reports
removed, none for a direct waiter: the first of the waiter queue of a
notification, or that of the bound thread of an endpoint on its wait set.
None when no wait on the object remains; `StaleReference` for a bound thread
that is not live is none as well. -/
def State.drained (s : State) : DrainTarget → Except WaitsError (Option (Nat × Option Nat))
  | .notification r => do
    let i ← s.resolveNotification r
    pure ((s.notificationAt i).waiters.first.map fun t =>
      (t, if (s.waitAt t).kind == .waitSet then s.positionOf t i else none))
  | .endpoint ep bound =>
    match s.resolveThread bound with
    | .ok t => .ok ((s.waitsOnEndpoint t ep).map fun p => (t, some p))
    | .error .staleReference => .ok none
    | .error e => .error e

/-- `waits::drain(target)`: the end of one wait on the object, a direct wait
with `PeerClosed` and a wait on a wait set with the position reported removed,
with the thread to make ready; or none. -/
def State.drain (s : State) (target : DrainTarget) :
    Except WaitsError (State × Option ObjectRef) := do
  match ← s.drained target with
  | some (t, some p) => pure (s.endRemoved t p, some (s.threadRef t))
  | some (t, none) =>
    pure (s.endWait t (some (.only .peerClosed)) none [], some (s.threadRef t))
  | none => pure (s, none)

/-- The keys of the write set of `drain`: those of the end of the wait, none
without one. -/
def State.drainKeys (s : State) (target : DrainTarget) : List Key :=
  match s.drained target with
  | .ok (some (t, _)) => s.endKeys t
  | _ => []

/-! ## `waits::revoked` and `waits::unpause` -/

/-- Whether an entry lies in the subtree of a revocation of `target`: it is
live, and the reference of the target is among the references of its path
(`Revocation and release`, The scan). -/
def State.inSubtree (s : State) (target e : EntryRef) : Bool :=
  s.caps.live e && (s.caps.deref? e).any (·.path.contains target)

/-- The entries of the pending wait of thread slot `t` in the order of the
scan: the entries of its record and, for a wait set, those of its
registrations by position. -/
def State.waitEntries (s : State) (t : Nat) : List EntryRef :=
  let w := s.waitAt t
  match w.kind with
  | .none => []
  | .waitSet => w.entries ++ positions.filterMap fun p =>
      (s.registrationAt t p).map (·.source.entry)
  | _ => w.entries

/-- `waits::revoked(thread, target)`: the resolution of the thread, then the
first entry of its pending wait in the subtree of `target`, with the
generation of the wait and the positions of a wait set in the subtree; or
none. -/
def State.revoked (s : State) (t : ObjectRef) (target : EntryRef) :
    Except WaitsError (Option Revocation) := do
  let i ← s.resolveThread t
  let removed := if (s.waitAt i).kind == .waitSet then
      s.positionsWith i (s.inSubtree target ·.entry)
    else []
  pure (((s.waitEntries i).find? (s.inSubtree target)).map fun e =>
    ⟨(s.waitAt i).generation, e, removed⟩)

/-- The outcome with which the composer completes a wait that `revoked`
names. -/
def Revocation.outcome (r : Revocation) : Outcome := .revoked r.entry r.positions

/-- `waits::unpause(thread, entry)`: the resolution of the thread, then its
pause cleared when it names the entry, with the thread to make ready; or
none. -/
def State.unpause (s : State) (t : ObjectRef) (e : EntryRef) :
    Except WaitsError (State × Option ObjectRef) := do
  let i ← s.resolveThread t
  if (s.waitAt i).pause == some e then
    pure (s.modifyWait i ({ · with pause := none }), some t)
  else pure (s, none)

/-- The keys of the write set of `unpause`: the slot of the thread when its
pause ends, none otherwise. -/
def State.unpauseKeys (s : State) (t : ObjectRef) (e : EntryRef) : List Key :=
  match s.unpause t e with
  | .ok (_, some _) => [.thread t.slot.toNat]
  | _ => []

/-! ## `waits::cancel` -/

/-- `waits::cancel(thread)`: the resolution of the thread, then the end of a
wait of this page without a result, or the pause cleared; no change for a wait
of the IPC component and for a thread without a wait or a pause. -/
def State.cancel (s : State) (t : ObjectRef) : Except WaitsError State := do
  let i ← s.resolveThread t
  let w := s.waitAt i
  match w.kind with
  | .call | .receive => pure s
  | .none => pure (if w.pause.isSome then s.modifyWait i ({ · with pause := none }) else s)
  | _ => pure (s.endWait i none none [])

/-- The keys of the write set of `cancel`: those of the end of the wait, the
slot of a paused thread, or none. -/
def State.cancelKeys (s : State) (t : ObjectRef) : List Key :=
  match s.resolveThread t with
  | .ok i =>
    match (s.waitAt i).kind with
    | .call | .receive => []
    | .none => if (s.waitAt i).pause.isSome then [.thread i] else []
    | _ => s.endKeys i
  | .error _ => []

end Krepi.Spec.Waits
