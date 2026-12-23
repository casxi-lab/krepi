module

public import Krepi.SpecProperties.Waits.Invariants

/-!
# Waits: properties

The cross-cutting properties of the `waits` component, each a proposition that
a theorem below `Krepi.Proofs.Waits` proves, drawn from its requirements
(`docs/domains/ipc-waits/waits/requirements.md`) and the sentences of its
contract that they restate:

1. `OneResult`: the first completion of a wait decides its result, no entry
   changes the result of a wait that has ended, a pending wait stays the same
   wait until it ends, each wait that begins takes the next generation, and the
   registrations stay across waits (WAIT-R01, WAIT-R02, WAIT-R06; `Wait
   records`, `Wait sets`).
2. `SingleWinner`: each step of a write entry ends at most one wait; a signal
   ends that of the first direct waiter or, without one, of the first wait-set
   waiter; `source_ready` ends only that of the bound thread; and the other
   waiters keep their order, a wait that blocks behind them (WAIT-R08; `Single
   winner`).
3. `ExpiryFirst`: after the expiry no wait is pending whose deadline has passed,
   the other waits and every word are as they were, and a call whose deadline
   has passed ends at once and changes nothing (WAIT-R04, WAIT-R05; `Deadlines
   and sleep`).
4. `ExpiryOrdered`: the expiry takes the waits whose deadlines have passed in
   the order of the deadline table and leaves none, and a wait that begins
   joins the table after every wait whose deadline is not later (WAIT-R04;
   `Deadlines and sleep`, `Determinism`).
5. `BitsDeliveredOnce`: the bits of the signals stay in the word until one wait
   takes the whole word (WAIT-R03, WAIT-R07; `Notifications`, `Wait sets`).
6. `DrainInOrder`: a drain ends the waits on its object one at a time, those on
   a notification in the order of its waiter queue, until none is left
   (WAIT-R11; `Revocation and release`).
7. `PausesNamed`: a pause begins only with a completion that names its entry and
   ends only with an `unpause` of that entry or a `cancel` of its thread, which
   leaves it no pause and no wait of this page (WAIT-R09, WAIT-R10;
   `Cancellation`, `Revocation and release`).
8. `WritesWithinKeys`: each write entry that succeeds leaves every item outside
   the keys of its write set as it was (WAIT-R13; `Check and execute`).

That a refused entry changes nothing holds by the types: an entry that fails
gives its error and no state, and the read entries give no state at all, so
the caller keeps the state that it had (WAIT-R13). That a result depends on
the time only through the argument `now` holds by the types too: each entry is
a function of its state and its arguments (WAIT-R12). A property that reads the
steps of every write entry takes them with the premises that their composers
check (`State.Step`), on a well-formed state where the invariants hold, as the
statements of preservation do: on such a state every queue holds exactly the
threads that wait on it, so the thread that an entry takes from a queue waits,
is live and is in the slot that its reference names.

The expiry is that of this component, `State.expire`: the composer makes it at
the start of every transition, and for a wait of the IPC component it calls
`ipc::settle`, of which `complete` is the part here. That the composer makes it
before each operation, and that it makes the thread that an entry gives ready,
are the composer's to state.
-/

@[expose] public section

namespace Krepi.SpecProperties.Waits

open Krepi.Spec
open Krepi.Spec.Waits
open Krepi.Spec.Objects (ObjectRef)

/-! ## Waits between two states -/

/-- Whether the wait of thread slot `t` that is pending in `s` has ended in
`s'`. -/
def Ended (s s' : State) (t : Nat) : Prop :=
  (s.waitAt t).kind ≠ .none ∧ (s'.waitAt t).kind = .none

/-- Whether a wait of thread slot `t` that is pending in `s'` has begun since
`s`. -/
def Begun (s s' : State) (t : Nat) : Prop :=
  (s.waitAt t).kind = .none ∧ (s'.waitAt t).kind ≠ .none

/-- Whether thread slot `t` has in `s'` the wait that it had in `s`, or none as
in `s`: the kind, the source, the generation, the deadline, the form and the
pause of its record, the sources of its registrations and the results of its
last wait. The links of its queues change with its neighbours, and `deliver`
removes the source of a transfer from the entries of a call. -/
def Keeps (s s' : State) (t : Nat) : Prop :=
  (s'.waitAt t).kind = (s.waitAt t).kind ∧ (s'.waitAt t).source = (s.waitAt t).source ∧
    (s'.waitAt t).generation = (s.waitAt t).generation ∧
    (s'.waitAt t).deadline = (s.waitAt t).deadline ∧ (s'.waitAt t).form = (s.waitAt t).form ∧
    (s'.waitAt t).pause = (s.waitAt t).pause ∧
    (∀ p, (s'.registrationAt t p).map (·.source) = (s.registrationAt t p).map (·.source)) ∧
    (s'.threadAt t).results = (s.threadAt t).results

/-- Whether `validate` accepts the saved context of thread slot `t`, so that a
completer writes its results. -/
def accepted (s : State) (t : Nat) : Bool := isOk ((s.threadAt t).context.validate s.bounds)

/-- The thread slot of the thread that an entry gives to its composer to make
ready, none when it gives none. -/
def slotOf (r : Option ObjectRef) : Option Nat := r.map (·.slot.toNat)

/-- Whether the wait of thread slot `t` on its wait set has ended, from `s` to
`s'`, with success and a report without a removed position whose ready set has
a position with a source that satisfies `f`, when `validate` accepts its saved
context. -/
def Reported (s s' : State) (t : Nat) (f : Source → Bool) : Prop :=
  accepted s t = true → ∃ ready p, p ∈ ready ∧
    (s.registrationAt t p).any (fun r => f r.source) = true ∧
    (s'.threadAt t).results = some ⟨(s.waitAt t).form, .success, .report ⟨ready, []⟩⟩

/-! ## The properties -/

/-- **One result** (WAIT-R01: "The first completion of the wait writes its
outcome into the saved context of the thread and makes the thread ready, or
pauses it, in one transaction; every later completion of that wait, and every
completion of an earlier wait of the thread, has no effect and no error, and
the outcome never changes. A completion leaves every other thread, process and
field of the slot as it was"; `Wait records`). A completion of a wait that is
pending with its generation ends it with the results of its outcome, which it
writes when `validate` accepts the saved context, records the pause of
`Revoked`, gives the thread unless the outcome is `Revoked` or `Cancelled`, and
keeps the registrations but those of the positions that it reports removed; one
of a wait that has ended or has another generation changes nothing and gives
none; and after either, a completion with the same generation and any outcome
changes nothing and gives none. A step of any write entry leaves the results of
a thread as they were when it has no pending wait or `validate` refuses its
saved context, and `cancel` leaves those of every thread. A wait that is
pending before the step and after it is the same wait. Each wait that begins
has the form of six registers, so its completion writes the result registers that
the dispatch writes for a call that returns at once, and has the generation after
the last one of its thread, exactly, so an earlier generation never matches a
later wait (WAIT-R02: "Each wait that blocks takes the next generation of its
thread"). A registration keeps its source across all
of them until `wait_set_remove`, a report or a completion clears it, and
`wait_set_add` writes one only at a free position (WAIT-R06). -/
def OneResult : Prop :=
  (∀ (s s' : State) t g o r, s.complete t g o = .ok (s', r) →
      (s.pending t.slot.toNat g = false → s' = s ∧ r = none) ∧
        (s.pending t.slot.toNat g = true →
          (s'.waitAt t.slot.toNat).kind = .none ∧ (s'.waitAt t.slot.toNat).pause = o.pause ∧
            r = (if o.wakes then some t else none) ∧
            (∀ p, (s'.registrationAt t.slot.toNat p).map (·.source) =
              if p ∈ s.removedOf t.slot.toNat o then none
              else (s.registrationAt t.slot.toNat p).map (·.source)) ∧
            (s'.threadAt t.slot.toNat).results =
              match s.resultsOf t.slot.toNat o with
              | some res =>
                if accepted s t.slot.toNat then some ⟨(s.waitAt t.slot.toNat).form, res⟩
                else (s.threadAt t.slot.toNat).results
              | none => (s.threadAt t.slot.toNat).results) ∧
        ∀ o', s'.complete t g o' = .ok (s', none)) ∧
    ∀ (e : WriteEntry) (s s' : State), s.WellFormed → s.Holds → State.Step e s s' → ∀ t,
      ((s.waitAt t).kind = .none ∨ accepted s t = false ∨ e = .cancel →
          (s'.threadAt t).results = (s.threadAt t).results) ∧
        ((s.waitAt t).kind ≠ .none → (s'.waitAt t).kind ≠ .none → Keeps s s' t) ∧
        (Begun s s' t → (s'.waitAt t).form = .six ∧
          (s'.waitAt t).generation.toNat = (s.waitAt t).generation.toNat + 1) ∧
        (¬ Begun s s' t → (s'.waitAt t).generation = (s.waitAt t).generation) ∧
        ∀ p, (s'.registrationAt t p).map (·.source) = (s.registrationAt t p).map (·.source) ∨
          (e = .waitSetAdd ∧ s.registrationAt t p = none) ∨
          (e ∈ [WriteEntry.waitSetRemove, .waitSetWait, .complete, .drain] ∧
            s'.registrationAt t p = none)

/-- **Single winner** (WAIT-R08: "Each event completes at most one waiter: of
the waiters of a notification, the first that began to wait directly, and only
when no thread waits on it directly the first of its wait-set waiters; of a
call queued on an endpoint, its bound thread when that waits on its wait set.
The other waiters keep waiting"; `Single winner`). A step of any write entry
ends at most one wait. A signal ends exactly the wait of the thread that it
gives: the first of the direct queue of its notification or, when that is
empty, the first of its waiter queue. `source_ready` gives its bound thread
exactly when that waits on its wait set with the endpoint registered, whose
position is then in the ready set of its report, and ends no other wait. And a
step of any write entry keeps the order of the threads of each queue of a
notification that keep waiting and puts at most one behind them, a thread whose
wait has begun in the step, so both queues hold their threads in the order in
which their waits began. -/
def SingleWinner : Prop :=
  (∀ (e : WriteEntry) (s s' : State), s.WellFormed → s.Holds → State.Step e s s' →
      ∀ t u, Ended s s' t → Ended s s' u → t = u) ∧
    (∀ (s s' : State) target bits r i, s.WellFormed → s.Holds →
      s.resolveSignal target = .ok i → s.signal target bits = .ok (s', r) →
        slotOf r = (s.queue (.direct i)).head?.or (s.queue (.waiters i)).head? ∧
          ∀ t, Ended s s' t ↔ slotOf r = some t) ∧
    (∀ (s s' : State) ep b r, s.WellFormed → s.Holds → s.sourceReady ep b = .ok (s', r) →
        (r = some b ↔ (s.waitAt b.slot.toNat).kind = .waitSet ∧
          ∃ p < WAIT_SET_SOURCES, (s.registrationAt b.slot.toNat p).any (fun x =>
            x.source.kind == .endpoint && x.source.object == ep) = true) ∧
          (r = some b → Reported s s' b.slot.toNat fun x =>
            x.kind == .endpoint && x.object == ep) ∧
          ∀ t, Ended s s' t → r = some b ∧ t = b.slot.toNat) ∧
    ∀ (e : WriteEntry) (s s' : State), s.WellFormed → s.Holds → State.Step e s s' →
      ∀ i < s.table.capacity .notification, ∀ q ∈ [Queue.waiters i, .direct i],
        ∃ new, s'.queue q =
            (s.queue q).filter (fun t => (s'.waitAt t).kind != .none) ++ new ∧
          new.length ≤ 1 ∧ ∀ t ∈ new, Begun s s' t

/-- Whether thread slot `t` has a pending wait whose deadline has passed at
`now`. -/
def due (s : State) (now : UInt64) (t : Nat) : Bool :=
  (s.waitAt t).kind != .none && passed (s.waitAt t).deadline now

/-- **Expiry first** (WAIT-R04: "Every wait whose deadline is not later than the
time of a transition settles as a timeout, a sleep with success [...], before
the operation of that transition [...] so an event at the same time finds the
wait settled; a wait whose deadline has passed when it is made times out at once
and consumes nothing"; WAIT-R05; `Deadlines and sleep`). After the expiry at
`now`, no thread has a pending wait whose deadline has passed: each such wait has
ended, with `Timeout` or, for a sleep, with success, and every other thread has
the wait that it had, or none. No word changes, so the bits of a signal at that
time are left for the next wait. At its own call, a wait on a notification or on
a wait set whose deadline has passed gives `Timeout`, and a sleep whose time has
come success, each on the state as it was. -/
def ExpiryFirst : Prop :=
  (∀ (s s' : State) now ts, s.WellFormed → s.Holds → s.expire now = (s', ts) →
      (∀ t, due s' now t = false) ∧
        (∀ t, due s now t = true → (s'.waitAt t).kind = .none ∧
          (accepted s t = true → (s'.threadAt t).results =
            some ⟨(s.waitAt t).form,
              .only (if (s.waitAt t).kind = .sleep then .success else .timeout)⟩)) ∧
        (∀ t, due s now t = false → Keeps s s' t) ∧
        ∀ i, (s'.notificationAt i).word = (s.notificationAt i).word) ∧
    (∀ (s : State) p h d now f, s.caps.lookupFor p.process h .wait = .ok f →
      passed d now = true → s.wait p h d now = .ok (s, .results (.only .timeout))) ∧
    (∀ (s : State) p d queued now, (s.positionsWith p.thread.slot.toNat fun _ => true) ≠ [] →
      passed d now = true →
        s.waitSetWait p d queued now = .ok (s, .results (.only .timeout))) ∧
    ∀ (s : State) p d now, d.toNat ≤ now.toNat →
      s.sleep p d now = .ok (s, .results (.only .success))

/-- **Expiry in order** (WAIT-R04: "the earliest deadline first and equal
deadlines in the order of registration"; `Deadlines and sleep`, Several
deadlines and The deadline table; `Determinism`, Several wake-ups). The expiry
at `now` gives the threads of the deadline table whose deadlines have passed,
in the order of the table, and leaves the others in their order, so within the
thread capacity of transactions none is left. A step of any write entry in
which a wait with a deadline begins puts its thread after every wait of the
table whose deadline is not later and before every other, so the order of the
table is that of the deadlines and, for equal deadlines, that in which the
waits joined it. -/
def ExpiryOrdered : Prop :=
  (∀ (s s' : State) now ts, s.WellFormed → s.Holds → s.expire now = (s', ts) →
      ts.map (·.slot.toNat) = (s.queue .deadlines).filter (due s now) ∧
        s'.queue .deadlines = (s.queue .deadlines).filter (fun t => !due s now t) ∧
        s'.expireOne now = none) ∧
    ∀ (e : WriteEntry) (s s' : State), s.WellFormed → s.Holds → State.Step e s s' → ∀ t,
      Begun s s' t → (s'.waitAt t).deadline ≠ 0 →
        let d := (s'.waitAt t).deadline.toNat
        s'.queue .deadlines =
          (s.queue .deadlines).filter (fun u => (s.waitAt u).deadline.toNat ≤ d) ++
            t :: (s.queue .deadlines).filter fun u => d < (s.waitAt u).deadline.toNat

/-- **Bits are delivered once** (WAIT-R03: "repeated signals coalesce. A wait
through a capability with WAIT returns the whole word at once when it is not 0
and clears it, and otherwise blocks until a signal, which completes it with the
whole word"; WAIT-R07: a wait set "consumes nothing"; `Notifications`,
Coalescing and consumption). A signal ORs its bits into the word of its
notification and leaves them there, unless a thread waits on it directly: then
the first such thread gets the whole word and the word is 0. Without one, the
first wait-set waiter, if any, gets a report with the position of the
notification ready, and the word stays. A wait that finds a word that is not 0
gives the whole word, which becomes 0; a wait that times out or blocks leaves
it. Neither changes another word, and no other write entry changes any: the
report of a wait set, a completion, a drain and a kill consume no bits. So
every bit is in the word until one wait takes it. -/
def BitsDeliveredOnce : Prop :=
  (∀ (s s' : State) target bits r i, s.WellFormed → s.Holds →
      s.resolveSignal target = .ok i → s.signal target bits = .ok (s', r) →
        let word := (s.notificationAt i).word ||| bits
        (match (s.queue (.direct i)).head? with
          | some t => (s'.notificationAt i).word = 0 ∧
              (accepted s t = true →
                (s'.threadAt t).results = some ⟨(s.waitAt t).form, .success, .bits word⟩)
          | none => (s'.notificationAt i).word = word ∧
              ∀ t, (s.queue (.waiters i)).head? = some t → Reported s s' t (·.names i)) ∧
          ∀ j, j ≠ i → (s'.notificationAt j).word = (s.notificationAt j).word) ∧
    (∀ (s s' : State) p h d now r f, s.caps.lookupFor p.process h .wait = .ok f →
      s.wait p h d now = .ok (s', r) →
        let i := f.object.slot.toNat
        let word := (s.notificationAt i).word
        (word ≠ 0 ∧ r = .results ⟨.success, .bits word⟩ ∧ (s'.notificationAt i).word = 0 ∨
          (r = .results (.only .timeout) ∨ word = 0 ∧ r = .blocked) ∧
            (s'.notificationAt i).word = word) ∧
          ∀ j, j ≠ i → (s'.notificationAt j).word = (s.notificationAt j).word) ∧
    ∀ (e : WriteEntry) (s s' : State), e ≠ .signal → e ≠ .wait → State.Step e s s' →
      ∀ i, (s'.notificationAt i).word = (s.notificationAt i).word

/-- **Drains in order** (WAIT-R11: "every wait on it completes first, in the
order of registration: a direct wait on a notification with peer closed, a wait
set with the position of the source reported removed"; `Revocation and
release`, Release by the destruction of the owner). A drain of a notification
gives the first thread of its waiter queue and leaves the rest, so calls until
it gives none, at most the thread capacity of them, end every wait on it in the
order of the queue. A direct waiter gets `PeerClosed`; a wait-set waiter gets
success with a report whose removed set is the position of the notification,
whose registration is cleared. A drain that gives none changes nothing. For an
endpoint, whose only waiter here is its bound thread, a second drain gives
none. -/
def DrainInOrder : Prop :=
  (∀ (s s' : State) n r i, s.WellFormed → s.Holds → s.resolveNotification n = .ok i →
      s.drain (.notification n) = .ok (s', r) →
        slotOf r = (s.queue (.waiters i)).head? ∧
          s'.queue (.waiters i) = (s.queue (.waiters i)).tail ∧
          (s.queue (.waiters i)).length ≤ s.threadCapacity ∧ (r = none → s' = s) ∧
          ∀ t, slotOf r = some t →
            ((s.waitAt t).kind = .notification ∧
              (accepted s t = true →
                (s'.threadAt t).results = some ⟨(s.waitAt t).form, .only .peerClosed⟩)) ∨
            ((s.waitAt t).kind = .waitSet ∧
              ∃ p, (s.registrationAt t p).any (·.source.names i) = true ∧
                s'.registrationAt t p = none ∧
                (accepted s t = true → ∃ ready, p ∉ ready ∧
                  (s'.threadAt t).results =
                    some ⟨(s.waitAt t).form, .success, .report ⟨ready, [p]⟩⟩))) ∧
    ∀ (s s' : State) ep b r, s.WellFormed → s.Holds →
      s.drain (.endpoint ep b) = .ok (s', r) →
        (r = none → s' = s) ∧ s'.drain (.endpoint ep b) = .ok (s', none)

/-- **Pauses are named** (WAIT-R10: "its thread is paused, in no run queue,
until the step of the revocation that removes that capability, which makes it
ready"; `Revocation and release`, The scan and The pause). A wait that `revoked`
names goes through the entry that it gives, the first of its entries in the
subtree of the target, and a completion with that outcome ends it, pauses its
thread with that entry and gives no thread. A step of any write entry sets a
pause only by such a completion, and ends one only by an `unpause` that names
its entry, which gives the thread, or by a `cancel` of its thread. An `unpause`
with any other entry changes nothing and gives none; and a `cancel`, the part
of this page in a kill, leaves its thread no pause and no wait but one of the
IPC component (WAIT-R09: the kill "leaves no pending wait"). -/
def PausesNamed : Prop :=
  (∀ (s : State) t target v, s.revoked t target = .ok (some v) →
      (∃ before after, s.waitEntries t.slot.toNat = before ++ v.entry :: after ∧
          s.inSubtree target v.entry = true ∧ ∀ x ∈ before, s.inSubtree target x = false) ∧
        ∃ s', s.complete t v.generation v.outcome = .ok (s', none) ∧
          (s'.waitAt t.slot.toNat).kind = .none ∧
          (s'.waitAt t.slot.toNat).pause = some v.entry) ∧
    (∀ (e : WriteEntry) (s s' : State), s.WellFormed → s.Holds → State.Step e s s' → ∀ t x,
      ((s.waitAt t).pause = some x → (s'.waitAt t).pause = some x ∨
          ∃ r, r.slot.toNat = t ∧
            (s.unpause r x = .ok (s', some r) ∨ s.cancel r = .ok s')) ∧
        ((s.waitAt t).pause ≠ some x → (s'.waitAt t).pause = some x →
          ∃ r g ps, r.slot.toNat = t ∧ s.complete r g (.revoked x ps) = .ok (s', none))) ∧
    (∀ (s s' : State) t x r, s.unpause t x = .ok (s', r) →
      ((s.waitAt t.slot.toNat).pause = some x →
          (s'.waitAt t.slot.toNat).pause = none ∧ r = some t) ∧
        ((s.waitAt t.slot.toNat).pause ≠ some x → s' = s ∧ r = none)) ∧
    ∀ (s s' : State) t, s.WellFormed → s.Holds → s.cancel t = .ok s' →
      (s'.waitAt t.slot.toNat).pause = none ∧
        (s'.waitAt t.slot.toNat).kind ∈ [WaitKind.none, .call, .receive]

/-- **Writes within their keys** (WAIT-R13; `Check and execute`, "Every write
entry of this page makes all its checks before its first write, then changes
only the copies in the write set of its caller"). On a well-formed state where
the invariants hold, each write entry that succeeds leaves every item outside
the keys of its write set as it was, with the state of the capabilities
component, the bounds of the EL0 window and every saved context but for its
result registers. The keys are read on the state before the entry: that the
neighbours of a thread in one queue are those that it has when it leaves or
joins the next, and that the thread that begins a wait is itself no neighbour,
rest on the invariants and, for `wait`, `sleep` and `wait_set_wait`, on the
premise that their caller runs. -/
def WritesWithinKeys : Prop :=
  (∀ (s s' : State) target bits r, s.WellFormed → s.Holds →
      s.signal target bits = .ok (s', r) →
        State.SameOutside (s.signalKeys target bits) s s') ∧
    (∀ (s s' : State) p h d now r, s.WellFormed → s.Holds → s.PartyRuns p →
      s.wait p h d now = .ok (s', r) → State.SameOutside (s.waitKeys p h d now) s s') ∧
    (∀ (s s' : State) p d now r, s.WellFormed → s.Holds → s.PartyRuns p →
      s.sleep p d now = .ok (s', r) → State.SameOutside (s.sleepKeys p d now) s s') ∧
    (∀ (s s' : State) p i x, s.WellFormed → s.Holds → s.waitSetAdd p i x = .ok s' →
      State.SameOutside (s.waitSetAddKeys p i x) s s') ∧
    (∀ (s s' : State) p i, s.WellFormed → s.Holds → s.waitSetRemove p i = .ok s' →
      State.SameOutside (s.waitSetRemoveKeys p i) s s') ∧
    (∀ (s s' : State) p d queued now r, s.WellFormed → s.Holds → s.PartyRuns p →
      s.waitSetWait p d queued now = .ok (s', r) →
        State.SameOutside (s.waitSetWaitKeys p d queued now) s s') ∧
    (∀ (s s' : State) t k ep e x d now, s.WellFormed → s.Holds →
      s.begin t k ep e x d now = .ok s' →
        State.SameOutside (s.beginKeys t k ep e x d now) s s') ∧
    (∀ (s s' : State) t, s.WellFormed → s.Holds → s.deliver t = .ok s' →
      State.SameOutside (s.deliverKeys t) s s') ∧
    (∀ (s s' : State) t g o r, s.WellFormed → s.Holds → s.complete t g o = .ok (s', r) →
      State.SameOutside (s.completeKeys t g) s s') ∧
    (∀ (s s' : State) ep b r, s.WellFormed → s.Holds → s.sourceReady ep b = .ok (s', r) →
      State.SameOutside (s.sourceReadyKeys ep b) s s') ∧
    (∀ (s s' : State) target r, s.WellFormed → s.Holds → s.drain target = .ok (s', r) →
      State.SameOutside (s.drainKeys target) s s') ∧
    (∀ (s s' : State) t e r, s.WellFormed → s.Holds → s.unpause t e = .ok (s', r) →
      State.SameOutside (s.unpauseKeys t e) s s') ∧
    ∀ (s s' : State) t, s.WellFormed → s.Holds → s.cancel t = .ok s' →
      State.SameOutside (s.cancelKeys t) s s'

end Krepi.SpecProperties.Waits
