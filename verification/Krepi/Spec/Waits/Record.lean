module

public import Krepi.Spec.Waits.State

/-!
# Waits: the beginning and the end of a wait

`waits::begin`, `waits::deliver` and `waits::complete` of the contract's entry
table (`docs/domains/ipc-waits/waits/contract.md`), with the rules of `Wait
records`, `Deadlines and sleep`, `Wait sets` and `Check and execute`; the
beginning of a wait, which `begin`, `wait`, `sleep` and `wait_set_wait` share;
and the end of a wait of this page, which `complete`, `signal`,
`source_ready`, `drain` and `cancel` share.

**The beginning.** A wait that blocks writes the record of its thread: its
kind, its source, its entries, the next generation, its deadline and the form
of its results, without a pause; and with a deadline it joins the deadline
table. A wait on a notification or on a wait set then joins the queues of its
sources.

**The end.** The end of a wait takes its thread out of the queues of this page
and of the deadline table, writes its results into the saved context, and
sets the kind to none. The source, the entries, the generation, the deadline
and the form of the record keep their values: a record of the kind none has
no meaning but in its generation and its pause. The links of a queued call in
the queue of its endpoint are the IPC component's, which takes the call out of
that queue in the same transaction. When `validate` refuses the saved
context, the completer writes no register, and the wait ends as otherwise.

`begin(thread, kind, endpoint, entry, transfer, deadline, now)` makes these
checks in this order and returns the first error, writing nothing: the
reference of the thread (`WrongPool`, `StaleReference`); no pending wait, no
pause and a deadline that has not passed (`InvalidState`); and the generation
below $2^{64} - 1$ (`GenerationExhausted`).

`deliver(thread)` resolves the thread and finds it waiting in a call
(`InvalidState`); it removes the source of the transfer from the entries of
the wait.

`complete(thread, generation, outcome)` resolves the thread and, when a wait
with that generation is pending, ends it with the outcome and gives the thread
to make ready, none for `Revoked`, which records its entry as the pause, and
for `Cancelled`, which writes no result. For a wait that has ended or that
has another generation it changes nothing and gives none, without an error.
-/

@[expose] public section

namespace Krepi.Spec.Waits

open Krepi.Spec.Objects (ObjectRef)
open Krepi.Spec.Capabilities (EntryRef)

/-! ## The beginning of a wait -/

/-- The beginning of a wait of thread slot `t` that blocks: its record at the
next generation, without a pause and in no queue, and the thread in the
deadline table when the wait has a deadline (`Wait records`, Beginning). The
checks of the generation and of the deadline are the entries'. -/
def State.startWait (s : State) (t : Nat) (k : WaitKind) (src : Option ObjectRef)
    (entries : List EntryRef) (deadline : UInt64) : State :=
  (s.modifyWait t fun w =>
    { kind := k, source := src, entries := entries, generation := w.generation + 1,
      deadline := deadline, form := k.form, pause := none, queue := .none, direct := .none,
      deadlines := .none }).joinDeadlines t deadline

/-- The keys of the beginning of a wait: the slot of its thread and its
neighbours in the deadline table. -/
def State.startKeys (s : State) (t : Nat) (deadline : UInt64) : List Key :=
  .thread t :: s.joinKeys deadline

/-! ## The end of a wait -/

/-- The queues of this page that hold thread slot `t` while its wait is
pending (`Single winner`, Leaving the queues): both queues of its
notification, or the waiter queue of each notification source of its wait
set, and the deadline table for a wait with a deadline. -/
def State.queuesOf (s : State) (t : Nat) : List Queue :=
  let w := s.waitAt t
  let sources := match w.kind with
    | .notification =>
      let i := (w.source.map (·.slot.toNat)).getD 0
      [.waiters i, .direct i]
    | .waitSet => (s.sourceSlots t).map .waiters
    | _ => []
  if w.kind == .none || w.deadline == 0 then sources else sources ++ [.deadlines]

/-- Thread slot `t` out of every queue of this page that holds it. -/
def State.leaveQueues (s : State) (t : Nat) : State :=
  (s.queuesOf t).foldl (fun s q => s.unlink q t) s

/-- Whether the word of a notification source is not 0. -/
def State.signalled (s : State) (x : Source) : Bool :=
  x.kind == .notification && (s.notificationAt x.object.slot.toNat).word != 0

/-- The report of the wait set of thread slot `t` (`Wait sets`, The report of a
completion): of its registered positions, those among `removed` as removed,
and as ready those among `ready` and every other notification source whose
word is not 0. -/
def State.reportOf (s : State) (t : Nat) (ready removed : List Nat) : Report :=
  let registered := positions.filter fun p => (s.registrationAt t p).isSome
  ⟨registered.filter fun p => !removed.contains p &&
      (ready.contains p || (s.registrationAt t p).any fun r => s.signalled r.source),
    registered.filter removed.contains⟩

/-- The registrations of the positions `removed` of thread slot `t`
cleared. -/
def State.clearPositions (s : State) (t : Nat) (removed : List Nat) : State :=
  removed.foldl (fun s p => s.setRegistration t p none) s

/-- The result registers of thread slot `t` after a completion with the results
`r`, in the form of its wait: as they were for no results, and when
`validate` refuses its saved context with the bounds of the EL0 window (`Wait
records`, The result registers). -/
def State.writeResults (s : State) (t : Nat) (r : Option Results) : Option Written :=
  let x := s.threadAt t
  match r with
  | some r => if isOk (x.context.validate s.bounds) then some ⟨x.wait.form, r⟩ else x.results
  | none => x.results

/-- The end of the pending wait of thread slot `t` with the results `r`, none
for a wait that ends without a result, the pause `p` and the positions
`removed` of its wait set reported removed: out of its queues, those
registrations cleared, its results written, and its kind none (`Wait
records`, Completion). -/
def State.endWait (s : State) (t : Nat) (r : Option Results) (p : Option EntryRef)
    (removed : List Nat) : State :=
  ((s.leaveQueues t).clearPositions t removed).modifyThread t fun x =>
    { x with wait := { x.wait with kind := .none, pause := p }, results := s.writeResults t r }

/-- The keys of the end of the wait of thread slot `t`: its slot, and its
neighbours in each queue that holds it. -/
def State.endKeys (s : State) (t : Nat) : List Key :=
  .thread t :: (s.queuesOf t).flatMap (s.unlinkKeys · t)

/-! ## `waits::begin` and `waits::deliver` -/

/-- `waits::begin(thread, kind, endpoint, entry, transfer, deadline, now)`: the
checks of a wait of the IPC component that blocks its caller, and its
beginning with the endpoint as its source, the entry of its capability, for a
queued call with a transfer also the source of that transfer. -/
def State.begin (s : State) (t : ObjectRef) (k : IpcWait) (endpoint : ObjectRef)
    (entry : EntryRef) (transfer : Option EntryRef) (deadline now : UInt64) :
    Except WaitsError State := do
  let i ← s.resolveThread t
  let w := s.waitAt i
  if w.kind != .none || w.pause.isSome || passed deadline now then throw .invalidState
  if w.generation.toNat == GENERATION_LIMIT then throw .generationExhausted
  pure (s.startWait i k.kind (some endpoint) (entry :: transfer.toList) deadline)

/-- The keys of the write set of `begin`: none for a call that it refuses. -/
def State.beginKeys (s : State) (t : ObjectRef) (k : IpcWait) (endpoint : ObjectRef)
    (entry : EntryRef) (transfer : Option EntryRef) (deadline now : UInt64) : List Key :=
  match s.begin t k endpoint entry transfer deadline now with
  | .ok _ => s.startKeys t.slot.toNat deadline
  | .error _ => []

/-- `waits::deliver(thread)`: for a thread that waits in a call, its wait
without the source of its transfer, which the delivery of the call has
committed. -/
def State.deliver (s : State) (t : ObjectRef) : Except WaitsError State := do
  let i ← s.resolveThread t
  if (s.waitAt i).kind != .call then throw .invalidState
  pure (s.modifyWait i fun w => { w with entries := w.entries.take 1 })

/-- The keys of the write set of `deliver`: the slot of the caller, none for a
call that it refuses. -/
def State.deliverKeys (s : State) (t : ObjectRef) : List Key :=
  match s.deliver t with
  | .ok _ => [.thread t.slot.toNat]
  | .error _ => []

/-! ## `waits::complete` -/

/-- The results with which a completion with the outcome `o` ends the wait of
thread slot `t`: for `Revoked`, a wait set reports the positions of the
subtree as removed, with success; `Cancelled` has none. -/
def State.resultsOf (s : State) (t : Nat) : Outcome → Option Results
  | .success v => some ⟨.success, v⟩
  | .timeout => some (.only .timeout)
  | .peerClosed => some (.only .peerClosed)
  | .refused e => some (.only (.refused e))
  | .revoked _ removed =>
    if (s.waitAt t).kind == .waitSet then some ⟨.success, .report (s.reportOf t [] removed)⟩
    else some (.only .revoked)
  | .cancelled => none

/-- The positions of the wait set of thread slot `t` that a completion with the
outcome `o` reports removed: those of `Revoked` for a wait on the wait set,
none otherwise. -/
def State.removedOf (s : State) (t : Nat) : Outcome → List Nat
  | .revoked _ removed => if (s.waitAt t).kind == .waitSet then removed else []
  | _ => []

/-- Whether the wait of thread slot `t` is pending with the generation `g`. -/
def State.pending (s : State) (t : Nat) (g : UInt64) : Bool :=
  (s.waitAt t).kind != .none && (s.waitAt t).generation == g

/-- `waits::complete(thread, generation, outcome)`: the resolution of the
thread; the end of its wait with the outcome when it is pending with that
generation, with the thread to make ready; otherwise none and no change. -/
def State.complete (s : State) (t : ObjectRef) (g : UInt64) (o : Outcome) :
    Except WaitsError (State × Option ObjectRef) := do
  let i ← s.resolveThread t
  if s.pending i g then
    pure (s.endWait i (s.resultsOf i o) o.pause (s.removedOf i o), if o.wakes then some t else none)
  else pure (s, none)

/-- The keys of the write set of `complete`: those of the end of the wait, none
for a completion without an effect. -/
def State.completeKeys (s : State) (t : ObjectRef) (g : UInt64) : List Key :=
  match s.resolveThread t with
  | .ok i => if s.pending i g then s.endKeys i else []
  | .error _ => []

end Krepi.Spec.Waits
