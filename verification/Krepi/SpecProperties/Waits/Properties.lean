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
   wait until it ends, a call begins a wait exactly when it blocks, each wait
   that begins takes the kind, the source and the entries of its operation, the
   next generation and the form of six registers, a source is registered exactly
   through a capability with its right, a wait on a wait set returns at once
   exactly with the ready and the removed positions that it finds, and a
   registration stays until it is removed or reported removed (WAIT-R01,
   WAIT-R02, WAIT-R06, WAIT-R07; `Wait records`, `Wait sets`).
2. `SingleWinner`: each step of a write entry ends at most one wait; a signal
   ends that of the first direct waiter or, without one, of the first wait-set
   waiter; `source_ready` ends only that of the bound thread; and the other
   waiters keep their order, a wait that blocks behind them (WAIT-R08; `Single
   winner`).
3. `ExpiryFirst`: after the expiry no wait is pending whose deadline has passed,
   the other waits and every word are as they were, and a call whose deadline
   has passed ends at once and changes nothing (WAIT-R04, WAIT-R05; `Deadlines
   and sleep`).
4. `ExpiryOrdered`: `first_deadline` gives the first wait of the deadline table,
   the expiry takes the waits whose deadlines have passed in the order of the
   table and leaves none, and a wait that begins joins it after every wait whose
   deadline is not later (WAIT-R04; `Deadlines and sleep`, `Determinism`).
5. `BitsDeliveredOnce`: the bits of the signals stay in the word until one wait
   takes the whole word (WAIT-R03, WAIT-R07; `Notifications`, `Wait sets`).
6. `DrainInOrder`: a drain ends the waits on its object one at a time, those on
   a notification in the order of its waiter queue and that of the bound thread
   of an endpoint on its wait set, until none is left (WAIT-R11; `Revocation and
   release`).
7. `PausesNamed`: `revoked` names a wait exactly when it goes through the
   subtree, with every position in it; a pause begins only with a `complete`
   that names its entry and ends only with an `unpause` of that entry or a
   `cancel` of its thread, which leaves it no pause and no wait of this page
   (WAIT-R09, WAIT-R10; `Cancellation`, `Revocation and release`).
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
open Krepi.Spec.Capabilities (EntryRef)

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

/-- Whether `r` is the report of a completion of the wait of thread slot `t` on
its wait set in `s` by an event of the sources that satisfy `f`, with the
positions `gone` removed (`Wait sets`, The report of a completion): two sets of
registered positions in ascending order, the removed ones exactly those of
`gone`, and the ready ones exactly the others whose source satisfies `f` or is a
notification whose word is not 0. -/
def Reports (s : State) (t : Nat) (f : Source → Bool) (gone : List Nat) (r : Report) : Prop :=
  r.ready.Pairwise (· < ·) ∧ r.removed.Pairwise (· < ·) ∧
    (∀ p, p ∈ r.removed ↔
      p < WAIT_SET_SOURCES ∧ p ∈ gone ∧ (s.registrationAt t p).isSome = true) ∧
    ∀ p, p ∈ r.ready ↔ p < WAIT_SET_SOURCES ∧ p ∉ gone ∧
      (s.registrationAt t p).any (fun x => f x.source || x.source.kind == .notification &&
        (s.notificationAt x.source.object.slot.toNat).word != 0) = true

/-- Whether the wait of thread slot `t` on its wait set has ended, from `s` to
`s'`, by an event of the sources that satisfy `f`, with the positions `gone`
removed: their registrations alone are cleared, and its result is success with
the report (`Reports`) in the form of the wait when `validate` accepts the saved
context, and as it was otherwise. -/
def Reported (s s' : State) (t : Nat) (f : Source → Bool) (gone : List Nat) : Prop :=
  Ended s s' t ∧
    (∀ p, (s'.registrationAt t p).map (·.source) =
      if p ∈ gone then none else (s.registrationAt t p).map (·.source)) ∧
    (accepted s t = true → ∃ r, Reports s t f gone r ∧
      (s'.threadAt t).results = some ⟨(s.waitAt t).form, .success, .report r⟩) ∧
    (accepted s t = false → (s'.threadAt t).results = (s.threadAt t).results)

/-- Whether the wait of thread slot `t` has ended, from `s` to `s'`, with the
results `res`, none for an end without a result: its registrations are kept, and
its results are `res` in the form of the wait when `validate` accepts the saved
context, and as they were otherwise. -/
def EndedWith (s s' : State) (t : Nat) (res : Option Results) : Prop :=
  Ended s s' t ∧
    (∀ p, (s'.registrationAt t p).map (·.source) = (s.registrationAt t p).map (·.source)) ∧
    (s'.threadAt t).results =
      match accepted s t, res with
      | true, some r => some ⟨(s.waitAt t).form, r⟩
      | _, _ => (s.threadAt t).results

/-- Whether `r` is what a wait of `p` on its wait set finds in `s`, with the
answers `queued` about its endpoints (`Wait sets`, Wait): two sets of registered
positions in ascending order, the removed ones exactly those whose capability
fails its lookup with the kind and the right of the registration, and the ready
ones exactly the others with a notification whose word is not 0 or an endpoint on
which a call is queued. -/
def Finds (s : State) (p : Party) (queued : List Bool) (r : Report) : Prop :=
  let live (x : Source) : Bool := isOk (s.caps.lookupFor p.process
    (Capabilities.Handle.make x.entry.slot.toNat x.entry.generation.toNat) x.kind.use)
  let at' (i : Nat) (f : Source → Bool) : Prop := i < WAIT_SET_SOURCES ∧
    (s.registrationAt p.thread.slot.toNat i).any (fun x => f x.source) = true
  r.ready.Pairwise (· < ·) ∧ r.removed.Pairwise (· < ·) ∧
    ∀ i, (i ∈ r.removed ↔ at' i (!live ·)) ∧
      (i ∈ r.ready ↔ at' i fun x => live x &&
        if x.kind == .notification then (s.notificationAt x.object.slot.toNat).word != 0
        else queued.getD i false)

/-- Whether thread slot `t` registers the endpoint `ep` at the position `p` of
its wait set and waits on that. -/
def WaitsAt (s : State) (t : Nat) (ep : ObjectRef) (p : Nat) : Prop :=
  (s.waitAt t).kind = .waitSet ∧ (s.registrationAt t p).any (fun x =>
    x.source.kind == .endpoint && x.source.object == ep) = true

/-- Whether the pending wait of thread slot `t` goes through the entry `x`
(`Terms`, Entries of a wait): one of the entries of its record or, for a wait on
its wait set, that of a registration. -/
def GoesThrough (s : State) (t : Nat) (x : EntryRef) : Prop :=
  (s.waitAt t).kind ≠ .none ∧ (x ∈ (s.waitAt t).entries ∨ (s.waitAt t).kind = .waitSet ∧
    ∃ p < WAIT_SET_SOURCES, (s.registrationAt t p).any (·.source.entry == x) = true)

/-- The entries through which the pending wait of thread slot `t` goes, in the
order of the scan (`Revocation and release`, The scan): those of its record and
then, for a wait on its wait set, those of its registrations by position. -/
def scanOf (s : State) (t : Nat) : List EntryRef :=
  (s.waitAt t).entries ++ if (s.waitAt t).kind = .waitSet then
    (List.range WAIT_SET_SOURCES).filterMap fun p => (s.registrationAt t p).map (·.source.entry)
  else []

/-! ## The properties -/

/-- **One result** (WAIT-R01: "The first completion of the wait writes its
outcome into the saved context of the thread and makes the thread ready, or
pauses it, in one transaction; every later completion of that wait, and every
completion of an earlier wait of the thread, has no effect and no error, and
the outcome never changes. A completion leaves every other thread, process and
field of the slot as it was"; `Wait records`). A completion of a wait that is
pending with its generation ends it with the results of its outcome, which it
writes when `validate` accepts the saved context: success with the values that
its composer passes, the status of `Timeout`, `PeerClosed`, a refused delivery or
`Revoked`, and none for `Cancelled`. It records the pause of `Revoked`, gives the
thread unless the outcome is `Revoked` or `Cancelled`, and keeps the
registrations but for a wait on a wait set that `Revoked` ends: that one ends with
success and reports removed exactly the registered positions that the outcome
names, whose registrations alone are cleared, and ready every other notification
source whose word is not 0. A completion of a wait that has ended or has another
generation changes nothing and gives none; and after either, a completion with
the same generation and any outcome changes nothing and gives none. `complete`,
`source_ready`, `drain`, `revoked`, `unpause` and `cancel` have no error for a
live thread, and `drain` none for a live notification (`Errors`, Totality).
`wait`, `sleep` and `wait_set_wait` begin a wait, with their deadline, exactly
when they block; the record of that wait has the kind notification with the object
and the entry that the lookup of the handle gives, the kind sleep, or the kind
wait set, the last two without a source and an entry. `check_source` gives a
source exactly for a position below `WAIT_SET_SOURCES` and a handle whose lookup,
for a notification with WAIT or for an endpoint with RECEIVE, gives its object and
its entry (WAIT-R06: "a notification through a capability with WAIT, or an
endpoint through a capability with RECEIVE"), and `sources` gives, by position,
exactly the registered endpoints that are live. A wait on a wait set whose
deadline has not passed returns at once with the positions whose lookup fails
removed, their registrations alone cleared, and the others with pending bits or a
queued call ready, and blocks, with every registration kept, when there is no such
position (WAIT-R07). A step of any write entry leaves the results of a thread as
they were when it has no pending wait or `validate` refuses its saved context, and
`cancel` leaves those of every thread. A wait that is pending before the step and
after it is the same wait, its entries changed by `deliver` alone. Each wait that
begins has the form of six registers, so its completion writes the result
registers that the dispatch writes for a call that returns at once, and has the
generation after the last one of its thread, exactly, so an earlier generation
never matches a later wait (WAIT-R02: "Each wait that blocks takes the next
generation of its thread"). `wait_set_add` writes its source at its position, a
free one, `wait_set_remove` clears its position, and both keep the others; and a
registration keeps its source across every other entry but a report, a completion
and a drain, each of which clears exactly the positions that it reports removed
(WAIT-R06; `DrainInOrder` for a drain).
Feature: `krepi.kernel.waits`. -/
def OneResult : Prop :=
  (∀ (s s' : State) t g o r, s.complete t g o = .ok (s', r) →
      let i := t.slot.toNat
      let pending : Prop := (s.waitAt i).kind ≠ .none ∧ (s.waitAt i).generation = g
      let gives (p : Option EntryRef) (x : Option ObjectRef) : Prop :=
        (s'.waitAt i).pause = p ∧ r = x
      (¬ pending → s' = s ∧ r = none) ∧
        (pending → match o with
          | .success v => gives none (some t) ∧ EndedWith s s' i (some ⟨.success, v⟩)
          | .timeout => gives none (some t) ∧ EndedWith s s' i (some (.only .timeout))
          | .peerClosed => gives none (some t) ∧ EndedWith s s' i (some (.only .peerClosed))
          | .refused e => gives none (some t) ∧ EndedWith s s' i (some (.only (.refused e)))
          | .revoked x gone => gives (some x) none ∧
            if (s.waitAt i).kind = .waitSet then Reported s s' i (fun _ => false) gone
            else EndedWith s s' i (some (.only .revoked))
          | .cancelled => gives none none ∧ EndedWith s s' i none) ∧
        ∀ o', s'.complete t g o' = .ok (s', none)) ∧
    (∀ (s : State) t, isOk (s.resolveThread t) = true →
      (∀ g o, isOk (s.complete t g o) = true) ∧
        (∀ ep, isOk (s.sourceReady ep t) = true ∧ isOk (s.drain (.endpoint ep t)) = true) ∧
        (∀ x, isOk (s.revoked t x) = true ∧ isOk (s.unpause t x) = true) ∧
        isOk (s.cancel t) = true) ∧
    (∀ (s : State) n, isOk (s.resolveNotification n) = true →
      isOk (s.drain (.notification n)) = true) ∧
    (∀ (s s' : State) p d now r, s.WellFormed → s.Holds → s.PartyRuns p →
      ((∃ h, s.wait p h d now = .ok (s', r)) ∨ s.sleep p d now = .ok (s', r) ∨
          ∃ queued, s.waitSetWait p d queued now = .ok (s', r)) →
        (r = .blocked ↔ Begun s s' p.thread.slot.toNat) ∧
          (r = .blocked → (s'.waitAt p.thread.slot.toNat).deadline = d)) ∧
    (∀ (s s' : State) p d now, s.WellFormed → s.PartyRuns p →
      let w := s'.waitAt p.thread.slot.toNat
      (∀ h f, s.caps.lookupFor p.process h .wait = .ok f → s.wait p h d now = .ok (s', .blocked) →
          w.kind = .notification ∧ w.source = some f.object ∧ w.entries = [f.entry]) ∧
        (s.sleep p d now = .ok (s', .blocked) →
          w.kind = .sleep ∧ w.source = none ∧ w.entries = []) ∧
        ∀ queued, s.waitSetWait p d queued now = .ok (s', .blocked) →
          w.kind = .waitSet ∧ w.source = none ∧ w.entries = []) ∧
    (∀ (s : State) p i h x, s.checkSource p i h = .ok x ↔ i.toNat < WAIT_SET_SOURCES ∧
      ∃ f, s.caps.lookupFor p.process h
          (match x.kind with | .notification => .wait | .endpoint => .receive) = .ok f ∧
        x.object = f.object ∧ x.entry = f.entry) ∧
    (∀ (s : State) p, (s.sources p).length = WAIT_SET_SOURCES ∧
      ∀ i ep, (s.sources p)[i]? = some (some ep) ↔ i < WAIT_SET_SOURCES ∧
        isOk (s.table.resolve ep .endpoint) = true ∧
        (s.registrationAt p.thread.slot.toNat i).any (fun x =>
          x.source.kind == .endpoint && x.source.object == ep) = true) ∧
    (∀ (s s' : State) p d queued now r, passed d now = false →
      s.waitSetWait p d queued now = .ok (s', r) → ∃ rep, Finds s p queued rep ∧
        if rep = ⟨[], []⟩ then r = .blocked ∧
          ∀ i, (s'.registrationAt p.thread.slot.toNat i).map (·.source) =
            (s.registrationAt p.thread.slot.toNat i).map (·.source)
        else r = .results ⟨.success, .report rep⟩ ∧
          ∀ i, s'.registrationAt p.thread.slot.toNat i =
            if i ∈ rep.removed then none else s.registrationAt p.thread.slot.toNat i) ∧
    (∀ (s s' : State) p i x, s.WellFormed → s.PartyRuns p → s.waitSetAdd p i x = .ok s' →
      ∀ q, (s'.registrationAt p.thread.slot.toNat q).map (·.source) =
        if q = i.toNat then some x
        else (s.registrationAt p.thread.slot.toNat q).map (·.source)) ∧
    (∀ (s s' : State) p i, s.waitSetRemove p i = .ok s' →
      ∀ q, s'.registrationAt p.thread.slot.toNat q =
        if q = i.toNat then none else s.registrationAt p.thread.slot.toNat q) ∧
    ∀ (e : WriteEntry) (s s' : State), s.WellFormed → s.Holds → State.Step e s s' → ∀ t,
      ((s.waitAt t).kind = .none ∨ accepted s t = false ∨ e = .cancel →
          (s'.threadAt t).results = (s.threadAt t).results) ∧
        ((s.waitAt t).kind ≠ .none → (s'.waitAt t).kind ≠ .none → Keeps s s' t ∧
          ((s'.waitAt t).entries = (s.waitAt t).entries ∨
            e = .deliver ∧ (s'.waitAt t).entries = (s.waitAt t).entries.take 1)) ∧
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
gives, by its live reference: the first of the direct queue of its notification
or, when that is empty, the first of its waiter queue. `source_ready` gives its
bound thread exactly when that waits on its wait set with the endpoint registered,
and none otherwise; the report of the thread then has no position removed and has
ready that of the endpoint and every notification source whose word is not 0; and
no other wait ends. And a step of any write entry keeps the order of the threads
of each queue of a notification that keep waiting and puts at most one behind
them, a thread whose wait has begun in the step, so both queues hold their threads
in the order in which their waits began.
Feature: `krepi.kernel.waits`. -/
def SingleWinner : Prop :=
  (∀ (e : WriteEntry) (s s' : State), s.WellFormed → s.Holds → State.Step e s s' →
      ∀ t u, Ended s s' t → Ended s s' u → t = u) ∧
    (∀ (s s' : State) target bits r i, s.WellFormed → s.Holds →
      s.resolveSignal target = .ok i → s.signal target bits = .ok (s', r) →
        slotOf r = (s.queue (.direct i)).head?.or (s.queue (.waiters i)).head? ∧
          (∀ x ∈ r, isOk (s.resolveThread x) = true) ∧
          ∀ t, Ended s s' t ↔ slotOf r = some t) ∧
    (∀ (s s' : State) ep b r, s.WellFormed → s.Holds → s.sourceReady ep b = .ok (s', r) →
        (r = none ∨ r = some b) ∧ (r = some b ↔ ∃ p, WaitsAt s b.slot.toNat ep p) ∧
          (r = some b → Reported s s' b.slot.toNat
            (fun x => x.kind == .endpoint && x.object == ep) []) ∧
          ∀ t, Ended s s' t ↔ r = some b ∧ t = b.slot.toNat) ∧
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
ended, with `Timeout` or, for a sleep, with success, and its thread keeps its
registrations; every other thread has the wait that it had, or none. No word
changes, so the bits of a signal at that time are left for the next wait. At its
own call, a wait on a notification or on a wait set whose deadline has passed
gives `Timeout`, and a sleep whose time has come success, each on the state as it
was; a sleep until a later time blocks.
Feature: `krepi.kernel.waits`. -/
def ExpiryFirst : Prop :=
  (∀ (s s' : State) now ts, s.WellFormed → s.Holds → s.expire now = (s', ts) →
      (∀ t, due s' now t = false) ∧
        (∀ t, due s now t = true → EndedWith s s' t
          (some (.only (if (s.waitAt t).kind = .sleep then .success else .timeout)))) ∧
        (∀ t, due s now t = false → Keeps s s' t) ∧
        ∀ i, (s'.notificationAt i).word = (s.notificationAt i).word) ∧
    (∀ (s : State) p h d now f, s.caps.lookupFor p.process h .wait = .ok f →
      passed d now = true → s.wait p h d now = .ok (s, .results (.only .timeout))) ∧
    (∀ (s : State) p d queued now, (s.positionsWith p.thread.slot.toNat fun _ => true) ≠ [] →
      passed d now = true →
        s.waitSetWait p d queued now = .ok (s, .results (.only .timeout))) ∧
    (∀ (s : State) p d now, d.toNat ≤ now.toNat →
      s.sleep p d now = .ok (s, .results (.only .success))) ∧
    ∀ (s s' : State) p d now r, now.toNat < d.toNat → s.sleep p d now = .ok (s', r) → r = .blocked

/-- **Expiry in order** (WAIT-R04: "the earliest deadline first and equal
deadlines in the order of registration"; `Deadlines and sleep`, Several
deadlines and The deadline table; `Determinism`, Several wake-ups).
`first_deadline` gives the first wait of the deadline table: the live reference of
its thread, its generation, its deadline and its kind; and none for an empty
table. The expiry at `now` gives the threads of the table whose deadlines have
passed, by their live references, in its order, and leaves the others in their
order, so within the thread capacity of transactions none is left. A step of any
write entry in which a wait with a deadline begins puts its thread after every
wait of the table whose deadline is not later and before every other, so the order
of the table is that of the deadlines and, for equal deadlines, that in which the
waits joined it.
Feature: `krepi.kernel.waits`. -/
def ExpiryOrdered : Prop :=
  (∀ s : State, s.WellFormed → s.Holds → match s.firstDeadline with
      | none => s.queue .deadlines = []
      | some e => ∃ t, (s.queue .deadlines).head? = some t ∧ s.resolveThread e.thread = .ok t ∧
          e.generation = (s.waitAt t).generation ∧ e.deadline = (s.waitAt t).deadline ∧
          e.kind = (s.waitAt t).kind) ∧
    (∀ (s s' : State) now ts, s.WellFormed → s.Holds → s.expire now = (s', ts) →
      ts.map (·.slot.toNat) = (s.queue .deadlines).filter (due s now) ∧
        (∀ x ∈ ts, isOk (s.resolveThread x) = true) ∧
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
first wait-set waiter, if any, gets the report of its ready sources, the position
of the notification and those of every other notification whose word is not 0,
and the word stays. A wait that finds a word that is not 0 gives the whole word,
which becomes 0; a wait whose deadline has passed times out and one on the word 0
blocks, and both leave it. Neither changes another word, and no other write entry
changes any: the report of a wait set, a completion, a drain and a kill consume
no bits. So every bit is in the word until one wait takes it.
Feature: `krepi.kernel.waits`. -/
def BitsDeliveredOnce : Prop :=
  (∀ (s s' : State) target bits r i, s.WellFormed → s.Holds →
      s.resolveSignal target = .ok i → s.signal target bits = .ok (s', r) →
        let word := (s.notificationAt i).word ||| bits
        (match (s.queue (.direct i)).head? with
          | some t => (s'.notificationAt i).word = 0 ∧
              EndedWith s s' t (some ⟨.success, .bits word⟩)
          | none => (s'.notificationAt i).word = word ∧
              ∀ t, (s.queue (.waiters i)).head? = some t → Reported s s' t (·.names i) []) ∧
          ∀ j, j ≠ i → (s'.notificationAt j).word = (s.notificationAt j).word) ∧
    (∀ (s s' : State) p h d now r f, s.caps.lookupFor p.process h .wait = .ok f →
      s.wait p h d now = .ok (s', r) →
        let i := f.object.slot.toNat
        let word := (s.notificationAt i).word
        (word ≠ 0 ∧ r = .results ⟨.success, .bits word⟩ ∧ (s'.notificationAt i).word = 0 ∨
          (passed d now = true ∧ r = .results (.only .timeout) ∨ word = 0 ∧ r = .blocked) ∧
            (s'.notificationAt i).word = word) ∧
          ∀ j, j ≠ i → (s'.notificationAt j).word = (s.notificationAt j).word) ∧
    ∀ (e : WriteEntry) (s s' : State), e ≠ .signal → e ≠ .wait → State.Step e s s' →
      ∀ i, (s'.notificationAt i).word = (s.notificationAt i).word

/-- **Drains in order** (WAIT-R11: "every wait on it completes first, in the
order of registration: a direct wait on a notification with peer closed, a wait
set with the position of the source reported removed"; `Revocation and
release`, Release by the destruction of the owner). A drain of a notification
gives the first thread of its waiter queue, by its live reference, and leaves the
rest, so calls until it gives none, at most the thread capacity of them, end every
wait on it in the order of the queue. A direct waiter gets `PeerClosed` and keeps
its registrations; a wait-set waiter gets success with the report of that position
alone removed and of every other notification source whose word is not 0 ready,
and the registration at that position alone is cleared. A drain that gives none
changes nothing. For an endpoint, whose only waiter here is its bound thread, a
drain gives that thread, with the report of the position of the endpoint in the
same way, exactly when it is live and waits on its wait set with the endpoint
registered; it gives none and changes nothing otherwise; and a second drain gives
none.
Feature: `krepi.kernel.waits`. -/
def DrainInOrder : Prop :=
  (∀ (s s' : State) n r i, s.WellFormed → s.Holds → s.resolveNotification n = .ok i →
      s.drain (.notification n) = .ok (s', r) →
        slotOf r = (s.queue (.waiters i)).head? ∧ (∀ x ∈ r, isOk (s.resolveThread x) = true) ∧
          s'.queue (.waiters i) = (s.queue (.waiters i)).tail ∧
          (s.queue (.waiters i)).length ≤ s.threadCapacity ∧ (r = none → s' = s) ∧
          ∀ t, slotOf r = some t →
            ((s.waitAt t).kind = .notification ∧
              EndedWith s s' t (some (.only .peerClosed))) ∨
            ((s.waitAt t).kind = .waitSet ∧
              ∃ p, (s.registrationAt t p).any (·.source.names i) = true ∧
                Reported s s' t (fun _ => false) [p])) ∧
    ∀ (s s' : State) ep b r, s.WellFormed → s.Holds →
      s.drain (.endpoint ep b) = .ok (s', r) →
        ((r = some b ∧ isOk (s.resolveThread b) = true ∧
              ∃ p, WaitsAt s b.slot.toNat ep p ∧
                Reported s s' b.slot.toNat (fun _ => false) [p]) ∨
            (r = none ∧ s' = s ∧
              (isOk (s.resolveThread b) = true → ¬ ∃ p, WaitsAt s b.slot.toNat ep p))) ∧
          s'.drain (.endpoint ep b) = .ok (s', none)

/-- **Pauses are named** (WAIT-R10: "its thread is paused, in no run queue,
until the step of the revocation that removes that capability, which makes it
ready"; `Revocation and release`, The scan and The pause). `revoked` gives none
only when no entry of the pending wait of the thread, of whichever kind it is,
lies in the subtree of the target. A wait that it names goes through the entry
that it gives, the first in the subtree of the entries of its record and then of
its registrations by position, with exactly the positions of a wait set whose
entries lie in it, and a completion with `Revoked`, that entry and those positions
ends it, pauses its thread with that entry and gives no thread. A step of
any write entry sets a pause only when it is `complete`, by such a completion, and
ends one only by an `unpause` that names its entry, which gives the thread, or by
a `cancel` of its thread. An `unpause` with any other entry changes nothing and
gives none; and a `cancel`, the part of this page in a kill, leaves its thread no
pause and no wait but one of the IPC component (WAIT-R09: the kill "leaves no
pending wait").
Feature: `krepi.kernel.waits`. -/
def PausesNamed : Prop :=
  (∀ (s : State) t target, s.revoked t target = .ok none →
      ∀ x, GoesThrough s t.slot.toNat x → s.inSubtree target x = false) ∧
    (∀ (s : State) t target v, s.revoked t target = .ok (some v) →
      GoesThrough s t.slot.toNat v.entry ∧
        (∀ p, p ∈ v.positions ↔ (s.waitAt t.slot.toNat).kind = .waitSet ∧ p < WAIT_SET_SOURCES ∧
          (s.registrationAt t.slot.toNat p).any (s.inSubtree target ·.source.entry) = true) ∧
        (scanOf s t.slot.toNat).find? (s.inSubtree target) = some v.entry ∧
        ∃ s', s.complete t v.generation (.revoked v.entry v.positions) = .ok (s', none) ∧
          (s'.waitAt t.slot.toNat).kind = .none ∧
          (s'.waitAt t.slot.toNat).pause = some v.entry) ∧
    (∀ (e : WriteEntry) (s s' : State), s.WellFormed → s.Holds → State.Step e s s' → ∀ t x,
      ((s.waitAt t).pause = some x → (s'.waitAt t).pause = some x ∨
          ∃ r, r.slot.toNat = t ∧
            (s.unpause r x = .ok (s', some r) ∨ s.cancel r = .ok s')) ∧
        ((s.waitAt t).pause ≠ some x → (s'.waitAt t).pause = some x →
          e = .complete ∧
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
premise that their caller runs.
Feature: `krepi.kernel.waits`. -/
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
