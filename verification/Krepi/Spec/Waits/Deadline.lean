module

public import Krepi.Spec.Waits.Record

/-!
# Waits: sleeps, the deadline table and the expiry

`waits::sleep` and `waits::first_deadline` of the contract's entry table
(`docs/domains/ipc-waits/waits/contract.md`), and the expiry of the waits
whose deadlines have passed, with the rules of `Deadlines and sleep`,
`Determinism` and `Check and execute`.

`sleep(caller, deadline, now)` is a wait on no object whose deadline is the
time to wake. A time that is not later than `now`, 0 among them, ends the
call at once with success; otherwise it blocks, unless the generation of the
thread is $2^{64} - 1$ (`GenerationExhausted`), and joins the deadline table.

`first_deadline()` gives the first wait of the deadline table with its thread,
its generation, its deadline and its kind, or none, and writes nothing.

**The expiry.** `State.expire` is not an entry but the composition of the
entries that the dispatch makes at the start of every transition, before its
operation: while the deadline of the first wait of the table has passed, that
wait is completed with `Timeout`, or a sleep with success, each completion a
transaction of its own; at most the thread capacity of them. It gives the
threads that the completions make ready, in their order. For a wait of the IPC
component the composer calls `ipc::settle`, which composes the same
`complete`; the expiry here makes the part of this page alone.
-/

@[expose] public section

namespace Krepi.Spec.Waits

open Krepi.Spec.Objects (ObjectRef)

/-! ## `waits::sleep` -/

/-- `waits::sleep(caller, deadline, now)`: success at once for a time that is
not later than `now`, or the block of the caller until it. -/
def State.sleep (s : State) (p : Party) (deadline now : UInt64) :
    Except WaitsError (State × WaitReturn) := do
  if deadline.toNat ≤ now.toNat then return (s, .results (.only .success))
  let t := p.thread.slot.toNat
  if (s.waitAt t).generation.toNat == GENERATION_LIMIT then throw .generationExhausted
  pure (s.startWait t .sleep none [] deadline, .blocked)

/-- The keys of the write set of `sleep`: none for a sleep that it refuses or
that returns at once; the slot of the caller and its neighbours in the
deadline table. -/
def State.sleepKeys (s : State) (p : Party) (deadline now : UInt64) : List Key :=
  match s.sleep p deadline now with
  | .ok (_, .blocked) => s.startKeys p.thread.slot.toNat deadline
  | _ => []

/-! ## `waits::first_deadline` -/

/-- `waits::first_deadline()`: the first wait of the deadline table, none for
an empty table. -/
def State.firstDeadline (s : State) : Option Expiry :=
  s.deadlines.first.map fun t =>
    let w := s.waitAt t
    ⟨s.threadRef t, w.generation, w.deadline, w.kind⟩

/-! ## The expiry -/

/-- The outcome with which the expiry completes a wait: success for a sleep,
whose end is no timeout, and `Timeout` for every other wait. -/
def Expiry.outcome (e : Expiry) : Outcome :=
  if e.kind == .sleep then .success .none else .timeout

/-- One transaction of the expiry at `now`: the completion of the first wait of
the deadline table when its deadline has passed, with the thread to make
ready; none when no deadline has passed. -/
def State.expireOne (s : State) (now : UInt64) : Option (State × Option ObjectRef) :=
  match s.firstDeadline with
  | some e =>
    if passed e.deadline now then (s.complete e.thread e.generation e.outcome).toOption else none
  | none => none

/-- At most `n` transactions of the expiry at `now`, with the threads to make
ready in the order of the completions. -/
def State.expireFrom (s : State) (now : UInt64) : Nat → State × List ObjectRef
  | 0 => (s, [])
  | n + 1 =>
    match s.expireOne now with
    | some (s', t) =>
      let (s'', ts) := s'.expireFrom now n
      (s'', t.toList ++ ts)
    | none => (s, [])

/-- The expiry at `now` of every wait whose deadline has passed, at most the
thread capacity of waits (`Deadlines and sleep`, Expiry first and Several
deadlines). -/
def State.expire (s : State) (now : UInt64) : State × List ObjectRef :=
  s.expireFrom now s.threadCapacity

end Krepi.Spec.Waits
