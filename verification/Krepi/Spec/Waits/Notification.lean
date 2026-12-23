module

public import Krepi.Spec.Waits.Record

/-!
# Waits: signals and waits on a notification

`waits::signal` and `waits::wait` of the contract's entry table
(`docs/domains/ipc-waits/waits/contract.md`), with the rules of
`Notifications`, `Deadlines and sleep`, `Single winner` and `Check and
execute`.

`signal(target, bits)` checks that the bits are not 0 (`InvalidBits`) and then
looks up the handle of the caller for a notification with SIGNAL or, for the
signals of the kernel, resolves the reference of a notification
(`WrongPool`, `StaleReference`). It ORs the bits into the word and completes at
most one wait: the first direct waiter, with success and the whole word, which
becomes 0; without one, the first thread of the waiter queue, which is then a
wait-set waiter, with its report, the word kept; without a waiter, none. It
gives the thread to make ready.

`wait(caller, handle, deadline, now)` looks up the handle for a notification
with WAIT. Then a deadline that has passed ends the call at once with
`Timeout`, consuming nothing; a word that is not 0 ends it at once with the
whole word, which becomes 0; and otherwise the wait blocks, unless the
generation of the thread is $2^{64} - 1$ (`GenerationExhausted`): the thread
joins the tails of the waiter queue and of the direct queue and, with a
deadline, the deadline table.
-/

@[expose] public section

namespace Krepi.Spec.Waits

open Krepi.Spec.Objects (ObjectRef)
open Krepi.Spec.Capabilities (Found)

/-! ## `waits::signal` -/

/-- The notification slot that a signal names: that of the object of the
caller's handle, looked up for a notification with SIGNAL, or that of the
reference, resolved. -/
def State.resolveSignal (s : State) : SignalTarget → Except WaitsError Nat
  | .handle p h =>
    match s.caps.lookupFor p.process h .signal with
    | .ok f => .ok f.object.slot.toNat
    | .error e => .error (.ofCapability e)
  | .reference r => s.resolveNotification r

/-- The state with the bits of a signal in the word of notification slot
`i`. -/
def State.addBits (s : State) (i : Nat) (bits : UInt64) : State :=
  s.modifyNotification i fun n => { n with word := n.word ||| bits }

/-- The wait that an event of notification slot `i` completes (`Single winner`,
Consumers first and The first registered wins): the first direct waiter, or
without one the first thread of the waiter queue. -/
def State.winner (s : State) (i : Nat) : Option Nat :=
  (s.notificationAt i).direct.first.or (s.notificationAt i).waiters.first

/-- `waits::signal(target, bits)`: the checks of the bits and of the target,
then the bits in the word and the completion of at most one wait. -/
def State.signal (s : State) (target : SignalTarget) (bits : UInt64) :
    Except WaitsError (State × Option ObjectRef) := do
  if bits == 0 then throw .invalidBits
  let i ← s.resolveSignal target
  let s1 := s.addBits i bits
  match (s.notificationAt i).direct.first, (s.notificationAt i).waiters.first with
  | some t, _ =>
    let r : Results := ⟨.success, .bits (s1.notificationAt i).word⟩
    let s2 := (s1.endWait t (some r) none []).modifyNotification i fun n => { n with word := 0 }
    pure (s2, some (s.threadRef t))
  | none, some t =>
    let r : Results := ⟨.success, .report (s1.reportOf t [] [])⟩
    pure (s1.endWait t (some r) none [], some (s.threadRef t))
  | none, none => pure (s1, none)

/-- The keys of the write set of `signal`: none for a signal that it refuses;
the notification slot and, with a completion, the items of the end of that
wait. -/
def State.signalKeys (s : State) (target : SignalTarget) (bits : UInt64) : List Key :=
  match s.signal target bits, s.resolveSignal target with
  | .ok _, .ok i => .notification i :: ((s.winner i).map s.endKeys).getD []
  | _, _ => []

/-! ## `waits::wait` -/

/-- The block of the wait of thread slot `t` on the notification that the
lookup `f` gives: its wait begun with the entry of the capability, and the
thread at the tails of both queues of the notification. -/
def State.blockWait (s : State) (t : Nat) (f : Found) (deadline : UInt64) : State :=
  let i := f.object.slot.toNat
  ((s.startWait t .notification (some f.object) [f.entry] deadline).append (.waiters i)
    t).append (.direct i) t

/-- The keys of the block of a wait: the slot of the caller with its neighbours
in the deadline table, the notification slot and the last thread of each of
its queues. -/
def State.blockWaitKeys (s : State) (t i : Nat) (deadline : UInt64) : List Key :=
  s.startKeys t deadline ++ s.appendKeys (.waiters i) ++ s.appendKeys (.direct i)

/-- `waits::wait(caller, handle, deadline, now)`: the lookup, then `Timeout` at
once, the bits at once, or the block of the caller. -/
def State.wait (s : State) (p : Party) (h deadline now : UInt64) :
    Except WaitsError (State × WaitReturn) := do
  let f ← (s.caps.lookupFor p.process h .wait).mapError .ofCapability
  let i := f.object.slot.toNat
  let word := (s.notificationAt i).word
  if passed deadline now then return (s, .results (.only .timeout))
  if word != 0 then
    return (s.modifyNotification i fun n => { n with word := 0 },
      .results ⟨.success, .bits word⟩)
  let t := p.thread.slot.toNat
  if (s.waitAt t).generation.toNat == GENERATION_LIMIT then throw .generationExhausted
  pure (s.blockWait t f deadline, .blocked)

/-- The keys of the write set of `wait`: none for a wait that it refuses or that
times out at once; the notification slot for one that takes the word at once;
and the items of its block. -/
def State.waitKeys (s : State) (p : Party) (h deadline now : UInt64) : List Key :=
  match s.wait p h deadline now, s.caps.lookupFor p.process h .wait with
  | .ok (_, r), .ok f =>
    if r == .blocked then s.blockWaitKeys p.thread.slot.toNat f.object.slot.toNat deadline
    else if passed deadline now then []
    else [.notification f.object.slot.toNat]
  | _, _ => []

end Krepi.Spec.Waits
