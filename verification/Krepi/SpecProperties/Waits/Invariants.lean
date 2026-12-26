module

public import Krepi.Spec.Waits.Notification
public import Krepi.Spec.Waits.Deadline
public import Krepi.Spec.Waits.Release

/-!
# Waits: invariants

The invariants of the state of the `waits` component and the statements that
the boot establishes them and that the write entries preserve them
(`docs/domains/ipc-waits/waits/contract.md`). The state is the state of the
capabilities component with its object table, the fields of each notification
slot, the thread slots with their wait records and registrations, and the ends
of the deadline table.

The invariants are of two kinds:

- **Structural**, the shape of the values that the entries write: a
  well-formed state (`State.WellFormed`), with at most $2^{16}$ slots in a
  capability table, one notification slot for each slot of the notification
  pool, one thread slot for each slot of the thread pool, the links and the
  ends of every queue below the thread capacity, `WAIT_SET_SOURCES` positions
  and at most two entries in every thread slot.
- **Functional**, what the state means: the waiter queues linked
  (`State.WaiterQueuesLinked`); the direct queues linked, each the direct
  waiters of its waiter queue in the same order (`State.DirectQueuesLinked`);
  the deadline table linked, in the order of its deadlines
  (`State.DeadlinesLinked`); the registrations linked only while their thread
  waits on its wait set, each naming the object of its capability
  (`State.RegistrationsLinked`); the fields of every record matching its kind,
  its thread live while it waits (`State.KindsMatch`); the sources of every
  wait set distinct (`State.SourcesDistinct`); no direct waiter beside a word
  that is not 0 (`State.DirectWaitsOnZero`); and no pause beside a pending wait
  (`State.PausesSettled`).

A wait-set waiter may wait beside a word that is not 0: a signal that
completes the first wait-set waiter keeps the word for the thread that takes
it, and the other waiters of its queue keep waiting. That is no invariant
here.

Each invariant names the transitions that establish it, those that preserve
it, the steps that read it and whether the kernel can check it at boot or at
any time on the state of this component (Boot check). Every invariant
quantifies over the slots of the pools, so it is decidable in the
specification; the definitions are reducible, so that `decide` finds the
instances of their quantifiers. A walk of a queue takes at most the thread
capacity of links, so a queue of every thread is walked to its end.

The statements are propositions that theorems below `Krepi.Proofs.Waits`
prove, in two groups: the establishment of the invariants by the boot, one
statement for each invariant; and for each of the thirteen write entries one
statement that it keeps the state well-formed and one for each functional
invariant that it keeps it, each on a well-formed state where all of them
hold, from a call with the premises that its composer checks (`State.Step`). A
refused entry gives an error and no state, and the read entries
`check_source`, `sources`, `first_deadline` and `revoked` give no state at all,
so none of them needs a statement: the caller keeps the state that it had. The
expiry of the deadline table composes completions, so the statements of
`complete` cover each of its transactions.

The invariants are those of this component. The transitions of the other
components on the same state are their composers' to state: the occupation and
the release of object slots, the entries of the capabilities component, the
clearing of a notification slot and of a thread slot at its release, and the
links that the IPC component writes into the `queue` field of a queued call.
The definitions of the invariants extend the namespace of the specification,
so that they read as fields of its values; the statements are in
`Krepi.SpecProperties.Waits`.
-/

@[expose] public section

namespace Krepi.Spec.Waits

open Krepi.Spec.Objects (ObjectTable)

/-! ## Structural invariant -/

/-- Whether links name thread slots below `n`. -/
def Links.shaped (n : Nat) (l : Links) : Bool := l.prev.all (· < n) && l.next.all (· < n)

/-- Whether the ends of a queue are thread slots below `n`. -/
def Ends.shaped (n : Nat) (e : Ends) : Bool := e.first.all (· < n) && e.last.all (· < n)

/-- Whether the ends of both queues of a notification slot are thread slots
below `n`. -/
def Notification.shaped (n : Nat) (x : Notification) : Bool :=
  x.waiters.shaped n && x.direct.shaped n

/-- Whether a registration is shaped for `n` thread slots: its links below `n`,
and an entry whose generation a handle holds, at most $2^{48} - 1$. -/
def Registration.shaped (n : Nat) (r : Registration) : Bool :=
  r.links.shaped n && r.source.entry.generation.toNat ≤ Capabilities.TABLE_GENERATION_MAX

/-- Whether a thread slot is shaped for `n` thread slots: at most two entries
in its wait record; the three links of the record below `n`; and
`WAIT_SET_SOURCES` positions, each free or with a shaped registration. -/
def ThreadSlot.shaped (n : Nat) (x : ThreadSlot) : Bool :=
  x.wait.entries.length ≤ 2 && x.wait.queue.shaped n && x.wait.direct.shaped n &&
    x.wait.deadlines.shaped n && x.registrations.length == WAIT_SET_SOURCES &&
    x.registrations.all (·.all (·.shaped n))

/-- **Structural invariant.** At most $2^{16}$ slots in a capability table, as
the capabilities component has it, so that the slot numbers of handles and
entry references name them all; one notification slot for each slot of the
notification pool and one thread slot for each slot of the thread pool, each
shaped; and the ends of the deadline table thread slots.

Established by the boot (`BootWellFormed`), whose capacities hold at most
$2^{16}$ slots for a table; preserved by each write entry (`SignalWellFormed`
to `CancelWellFormed`), none of which writes the capacities; read by every
entry that writes a slot by its number, whose write then takes effect, by
`wait_set_wait`, which looks the entries of the registrations up by their
handles, and by the functional invariants. The source of a wait is not bounded
here: that of a direct waiter is by `State.WaiterQueuesLinked`, and that of a
wait of the IPC component is an argument of `begin`. Boot check: yes, on the
capacities and the slots of this component. -/
abbrev State.WellFormed (s : State) : Prop :=
  s.caps.slots ≤ Capabilities.HANDLE_SLOTS ∧
    s.notifications.length = s.table.capacity .notification ∧
    s.threads.length = s.threadCapacity ∧
    (∀ x ∈ s.notifications, x.shaped s.threadCapacity = true) ∧
    (∀ x ∈ s.threads, x.shaped s.threadCapacity = true) ∧
    s.deadlines.shaped s.threadCapacity = true

/-! ## Functional invariants -/

/-- Whether a queue is linked: its threads, from its first along `next`, are
distinct and end at its last with no `next`, both none for an empty queue; each
has the thread before it in the queue as `prev`, none for the first; and it
holds exactly the threads whose pending wait has it among its queues
(`State.queuesOf`). -/
def State.linked (s : State) (q : Queue) : Bool :=
  let l := s.queue q
  let e := s.ends q
  decide l.Nodup && l.head? == e.first && l.getLast? == e.last &&
    (l.getLast?.bind fun t => (s.links q t).next).isNone &&
    (l.zip (none :: l.map some)).all (fun (t, p) => (s.links q t).prev == p) &&
    (List.range s.threadCapacity).all fun t => l.contains t == (s.queuesOf t).contains q

/-- Whether a queue is the deadline table or a queue of a notification slot
below `n`. -/
def Queue.within (n : Nat) : Queue → Bool
  | .waiters i | .direct i => i < n
  | .deadlines => true

/-- **Waiter queues linked.** The waiter queue of every notification slot is
linked (`State.linked`): it holds exactly the threads that wait on it, the
direct waiters and the wait-set waiters with a registration of it; and every
wait of this page is on notification slots of the pool.

Established by the boot (`BootWaiterQueuesLinked`); preserved by each write
entry, `wait` and `wait_set_wait` appending to the tail and the end of a wait
unlinking wherever the thread is; read by `signal` and `drain`, which take the
first thread, and by the end of a wait, which unlinks it between its
neighbours. The links in the `queue` field of a thread that waits on no
notification are the IPC component's, and this invariant says nothing of them.
Boot check: yes, on the slots of this component, quadratic in the thread
slots. -/
abbrev State.WaiterQueuesLinked (s : State) : Prop :=
  (∀ i < s.table.capacity .notification, s.linked (.waiters i) = true) ∧
    ∀ t < s.threadCapacity, ∀ q ∈ s.queuesOf t,
      q.within (s.table.capacity .notification) = true

/-- **Direct queues linked.** The direct queue of every notification slot is
linked and holds the direct waiters of its waiter queue in the same order; and
a thread that is no direct waiter has no `direct` links.

Established by the boot (`BootDirectQueuesLinked`); preserved by each write
entry, `wait` appending to both queues and the end of a direct wait unlinking
from both; read by `signal`, whose winner is then the direct waiter that began
first. Boot check: yes, on the slots of this component, quadratic in the
thread slots. -/
abbrev State.DirectQueuesLinked (s : State) : Prop :=
  (∀ i < s.table.capacity .notification, s.linked (.direct i) = true ∧
      s.queue (.direct i) =
        (s.queue (.waiters i)).filter fun t => (s.waitAt t).kind == .notification) ∧
    ∀ t < s.threadCapacity, (s.waitAt t).kind ≠ .notification → (s.waitAt t).direct = .none

/-- **Deadlines linked.** The deadline table is linked, so it holds exactly the
pending waits with a deadline, those of the IPC component among them; their
deadlines do not fall along it; and a thread that is not in it has no
`deadlines` links.

Established by the boot (`BootDeadlinesLinked`); preserved by each write entry,
the beginning of a wait inserting it after every wait whose deadline is not
later and the end of a wait unlinking it; read by `first_deadline`, whose wait
is then one with the earliest deadline, by the place of a new wait, and by the
end of a wait. Boot check: yes, on the thread slots, quadratic in them. -/
abbrev State.DeadlinesLinked (s : State) : Prop :=
  s.linked .deadlines = true ∧
    (s.queue .deadlines).Pairwise
      (fun t u => (s.waitAt t).deadline.toNat ≤ (s.waitAt u).deadline.toNat) ∧
    ∀ t < s.threadCapacity, .deadlines ∉ s.queuesOf t → (s.waitAt t).deadlines = .none

/-- Whether the entry of a source, as long as its table holds a capability at
both of its generations, is a capability to the object of the source, of the
kind of the source. -/
def State.sourceNamed (s : State) (x : Source) : Bool :=
  (s.caps.deref? x.entry).all fun e =>
    !(e.filled && e.epoch == x.entry.epoch && e.generation == x.entry.generation) ||
      e.kind == x.kind.use.kind && e.object == x.object

/-- **Registrations linked.** A registration has links only while its thread
waits on its wait set, and then only a registration of a notification, whose
waiter queue they link; and its object is that of its capability
(`State.sourceNamed`).

Established by the boot, where every position is free
(`BootRegistrationsLinked`); preserved by each write entry, `wait_set_add`
writing the source that `check_source` gave without links, `wait_set_wait`
linking it as it blocks and the end of the wait unlinking it; read by
`wait_set_wait`, whose lookup finds the capability of a registration and whose
queues are those of its object. Boot check: yes, on the thread slots and the
capability tables. -/
abbrev State.RegistrationsLinked (s : State) : Prop :=
  ∀ t < s.threadCapacity, ∀ p < WAIT_SET_SOURCES,
    (s.registrationAt t p).all (fun r =>
      (r.links == .none ||
          (s.waitAt t).kind == .waitSet && r.source.kind == .notification) &&
        s.sourceNamed r.source) = true

/-- Whether the record of thread slot `t` matches its kind: without a wait,
always; with one, its thread is live, its results have the form of its kind,
and its source, its entries and its links are those of the kind. A wait on a
notification names it and goes through one entry; a wait of the IPC component
names its endpoint and goes through one entry or more; a wait on a wait set and
a sleep have no source and no entry of their own, and a sleep has a deadline.
Only the record of a wait on a notification or of a call has `queue` links. -/
def State.kindMatches (s : State) (t : Nat) : Bool :=
  let w := s.waitAt t
  w.kind == .none ||
    isOk (s.resolveThread (s.threadRef t)) && w.form == w.kind.form &&
      match w.kind with
      | .none => true
      | .notification => w.source.isSome && w.entries.length == 1
      | .call => w.source.isSome && !w.entries.isEmpty
      | .receive => w.source.isSome && !w.entries.isEmpty && w.queue == .none
      | .waitSet => w.source.isNone && w.entries.isEmpty && w.queue == .none
      | .sleep => w.source.isNone && w.entries.isEmpty && w.queue == .none && w.deadline != 0

/-- **Kinds match.** The record of every thread matches the kind of its wait
(`State.kindMatches`), and a thread that waits is live.

Established by the boot, where no thread waits (`BootKindsMatch`); preserved by
each write entry, the beginning of a wait writing the whole record of a thread
that its composer or `begin` finds live, and `deliver` keeping the first entry
of a call; read by the expiry, whose completions resolve the thread of the
first wait of the deadline table, by the end of a direct wait, which leaves the
queues of its source, and by the completion, which writes the result in the
form of the record. Boot check: yes, on the thread slots and the thread
pool. -/
abbrev State.KindsMatch (s : State) : Prop :=
  ∀ t < s.threadCapacity, s.kindMatches t = true

/-- **Sources distinct.** No two positions of the wait set of a thread register
the same object, and those of a thread that waits on its wait set are of
different notification slots.

The second part is more than the first: a registration of a thread that does
not wait may name an object that has been released, beside one that names a
later object of the same slot. Established by the boot
(`BootSourcesDistinct`); preserved by each write entry, `wait_set_add` refusing
an object that another position registers and `wait_set_wait` blocking only when
every source is live; read by the links of a wait-set waiter in the queue of a
notification, which are those of the one position that registers it, and by the
end of its wait, which leaves each queue once. Boot check: yes, on the thread
slots. -/
abbrev State.SourcesDistinct (s : State) : Prop :=
  ∀ t < s.threadCapacity,
    (positions.filterMap fun p => (s.registrationAt t p).map (·.source.object)).Nodup ∧
      ((s.waitAt t).kind = .waitSet → (s.sourceSlots t).Nodup)

/-- **Direct waits on zero.** The word of a notification with a direct waiter
is 0.

Established by the boot, where every word is 0 (`BootDirectWaitsOnZero`);
preserved by each write entry, `wait` blocking only on the word 0 and `signal`
giving the whole word to the first direct waiter; read by no other statement: it
is the rule of WAIT-R08 that a direct waiter never blocks while the word is not
0, by which `signal` gives a direct waiter exactly its own bits. Boot check: yes,
on the notification slots. -/
abbrev State.DirectWaitsOnZero (s : State) : Prop :=
  ∀ i < s.table.capacity .notification,
    (s.notificationAt i).direct.first ≠ none → (s.notificationAt i).word = 0

/-- **Pauses settled.** A paused thread has no pending wait.

Established by the boot, where no thread is paused (`BootPausesSettled`);
preserved by each write entry, a completion with `Revoked` recording the pause
as it ends the wait, and the beginning of a wait finding no pause; read by
`unpause` and `cancel`, whose pause is then that of a thread that has left
every queue. Boot check: yes, on the thread slots. -/
abbrev State.PausesSettled (s : State) : Prop :=
  ∀ t < s.threadCapacity, (s.waitAt t).pause ≠ none → (s.waitAt t).kind = .none

/-- The functional invariants together, the hypothesis of their preservation by
the write entries. Each is decidable, and so is their conjunction. -/
abbrev State.Holds (s : State) : Prop :=
  s.WaiterQueuesLinked ∧ s.DirectQueuesLinked ∧ s.DeadlinesLinked ∧ s.RegistrationsLinked ∧
    s.KindsMatch ∧ s.SourcesDistinct ∧ s.DirectWaitsOnZero ∧ s.PausesSettled

/-! ## The boot and the write entries -/

/-- The states after the boot: `ObjectTable::new`, `Tables::new` and
`State.init` with the bounds of the EL0 window. The boot of the root then
occupies the slots of its process and of its thread, a transition of the
objects component that leaves the fields of this one as they are. -/
def State.Boot (s : State) : Prop :=
  ∃ (c : Objects.Capacities) (first : UInt64) (st : Objects.Storage) (t : ObjectTable) (n : Nat)
    (tables : List (List Capabilities.Entry)) (b : Context.Bounds),
    ObjectTable.new c first st = .ok t ∧ Capabilities.Tables.new c n = .ok tables ∧
      s = State.init (Capabilities.State.init t tables) b

/-- The thirteen write entries. -/
inductive WriteEntry where
  | signal
  | wait
  | sleep
  | waitSetAdd
  | waitSetRemove
  | waitSetWait
  | begin
  | deliver
  | complete
  | sourceReady
  | drain
  | unpause
  | cancel
  deriving DecidableEq, Repr

/-- The premise of an entry by the party `p`, which the dispatch of its system
call gives: the thread of `p` runs, so it is live and has no pending wait and
no pause; and its registrations were made through the table of `p`'s process,
the one process of the thread, so their entries are of that table. No field of
the state of this specification holds the process of a thread: the owner of a
thread slot in the object table is the process that created the thread. So the
second part is a premise here and not an invariant. -/
def State.PartyRuns (s : State) (p : Party) : Prop :=
  isOk (s.resolveThread p.thread) = true ∧ (s.waitAt p.thread.slot.toNat).kind = .none ∧
    (s.waitAt p.thread.slot.toNat).pause = none ∧
    ∀ i < WAIT_SET_SOURCES, (s.registrationAt p.thread.slot.toNat i).all (fun r =>
      r.source.entry.process == p.process.slot &&
        r.source.entry.epoch == p.process.generation) = true

/-- A successful call of a write entry from `s` to `s'`, with any arguments and
any answers of `ipc::has_call`, with the premises that its composer checks: the
party of a system call that begins a wait or changes a registration runs, and
the source of `wait_set_add` is that which `check_source` gave on the same
state. -/
def State.Step : WriteEntry → State → State → Prop
  | .signal, s, s' => ∃ target bits r, s.signal target bits = .ok (s', r)
  | .wait, s, s' => ∃ p h d now r, s.PartyRuns p ∧ s.wait p h d now = .ok (s', r)
  | .sleep, s, s' => ∃ p d now r, s.PartyRuns p ∧ s.sleep p d now = .ok (s', r)
  | .waitSetAdd, s, s' =>
    ∃ p i h x, s.PartyRuns p ∧ s.checkSource p i h = .ok x ∧ s.waitSetAdd p i x = .ok s'
  | .waitSetRemove, s, s' => ∃ p i, s.PartyRuns p ∧ s.waitSetRemove p i = .ok s'
  | .waitSetWait, s, s' =>
    ∃ p d queued now r, s.PartyRuns p ∧ s.waitSetWait p d queued now = .ok (s', r)
  | .begin, s, s' => ∃ t k ep e x d now, s.begin t k ep e x d now = .ok s'
  | .deliver, s, s' => ∃ t, s.deliver t = .ok s'
  | .complete, s, s' => ∃ t g o r, s.complete t g o = .ok (s', r)
  | .sourceReady, s, s' => ∃ ep b r, s.sourceReady ep b = .ok (s', r)
  | .drain, s, s' => ∃ target r, s.drain target = .ok (s', r)
  | .unpause, s, s' => ∃ t e r, s.unpause t e = .ok (s', r)
  | .cancel, s, s' => ∃ t, s.cancel t = .ok s'

end Krepi.Spec.Waits

namespace Krepi.SpecProperties.Waits

open Krepi.Spec
open Krepi.Spec.Waits

/-! ## Establishment

The state after the boot establishes the invariants: the structural one, and
each functional invariant in a statement of its own. -/

/-- After the boot the state is well-formed.
Feature: `krepi.kernel.waits`. -/
def BootWellFormed : Prop := ∀ s : State, s.Boot → s.WellFormed

/-- After the boot every waiter queue is empty.
Feature: `krepi.kernel.waits`. -/
def BootWaiterQueuesLinked : Prop := ∀ s : State, s.Boot → s.WaiterQueuesLinked

/-- After the boot every direct queue is empty.
Feature: `krepi.kernel.waits`. -/
def BootDirectQueuesLinked : Prop := ∀ s : State, s.Boot → s.DirectQueuesLinked

/-- After the boot the deadline table is empty.
Feature: `krepi.kernel.waits`. -/
def BootDeadlinesLinked : Prop := ∀ s : State, s.Boot → s.DeadlinesLinked

/-- After the boot no thread has a registration.
Feature: `krepi.kernel.waits`. -/
def BootRegistrationsLinked : Prop := ∀ s : State, s.Boot → s.RegistrationsLinked

/-- After the boot no thread waits.
Feature: `krepi.kernel.waits`. -/
def BootKindsMatch : Prop := ∀ s : State, s.Boot → s.KindsMatch

/-- After the boot no thread has a source.
Feature: `krepi.kernel.waits`. -/
def BootSourcesDistinct : Prop := ∀ s : State, s.Boot → s.SourcesDistinct

/-- After the boot every word is 0.
Feature: `krepi.kernel.waits`. -/
def BootDirectWaitsOnZero : Prop := ∀ s : State, s.Boot → s.DirectWaitsOnZero

/-- After the boot no thread is paused.
Feature: `krepi.kernel.waits`. -/
def BootPausesSettled : Prop := ∀ s : State, s.Boot → s.PausesSettled

/-! ## The write entries

For each write entry, one statement that it keeps the state well-formed, and
one statement for each functional invariant that it keeps it, each on a
well-formed state where all of them hold, from a call with the premises that
its composer checks (`State.Step`). -/

/-- `signal` keeps the state well-formed.
Feature: `krepi.kernel.waits`. -/
def SignalWellFormed : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .signal s s' → s'.WellFormed

/-- `signal` keeps the waiter queues linked.
Feature: `krepi.kernel.waits`. -/
def SignalWaiterQueuesLinked : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .signal s s' → s'.WaiterQueuesLinked

/-- `signal` keeps the direct queues linked.
Feature: `krepi.kernel.waits`. -/
def SignalDirectQueuesLinked : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .signal s s' → s'.DirectQueuesLinked

/-- `signal` keeps the deadline table linked and in its order.
Feature: `krepi.kernel.waits`. -/
def SignalDeadlinesLinked : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .signal s s' → s'.DeadlinesLinked

/-- `signal` keeps the registrations linked.
Feature: `krepi.kernel.waits`. -/
def SignalRegistrationsLinked : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .signal s s' → s'.RegistrationsLinked

/-- `signal` keeps the wait records matching their kinds.
Feature: `krepi.kernel.waits`. -/
def SignalKindsMatch : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .signal s s' → s'.KindsMatch

/-- `signal` keeps the sources of every wait set distinct.
Feature: `krepi.kernel.waits`. -/
def SignalSourcesDistinct : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .signal s s' → s'.SourcesDistinct

/-- `signal` keeps every direct wait on the word 0.
Feature: `krepi.kernel.waits`. -/
def SignalDirectWaitsOnZero : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .signal s s' → s'.DirectWaitsOnZero

/-- `signal` keeps every paused thread without a wait.
Feature: `krepi.kernel.waits`. -/
def SignalPausesSettled : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .signal s s' → s'.PausesSettled

/-- `wait` keeps the state well-formed.
Feature: `krepi.kernel.waits`. -/
def WaitWellFormed : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .wait s s' → s'.WellFormed

/-- `wait` keeps the waiter queues linked.
Feature: `krepi.kernel.waits`. -/
def WaitWaiterQueuesLinked : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .wait s s' → s'.WaiterQueuesLinked

/-- `wait` keeps the direct queues linked.
Feature: `krepi.kernel.waits`. -/
def WaitDirectQueuesLinked : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .wait s s' → s'.DirectQueuesLinked

/-- `wait` keeps the deadline table linked and in its order.
Feature: `krepi.kernel.waits`. -/
def WaitDeadlinesLinked : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .wait s s' → s'.DeadlinesLinked

/-- `wait` keeps the registrations linked.
Feature: `krepi.kernel.waits`. -/
def WaitRegistrationsLinked : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .wait s s' → s'.RegistrationsLinked

/-- `wait` keeps the wait records matching their kinds.
Feature: `krepi.kernel.waits`. -/
def WaitKindsMatch : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .wait s s' → s'.KindsMatch

/-- `wait` keeps the sources of every wait set distinct.
Feature: `krepi.kernel.waits`. -/
def WaitSourcesDistinct : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .wait s s' → s'.SourcesDistinct

/-- `wait` keeps every direct wait on the word 0.
Feature: `krepi.kernel.waits`. -/
def WaitDirectWaitsOnZero : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .wait s s' → s'.DirectWaitsOnZero

/-- `wait` keeps every paused thread without a wait.
Feature: `krepi.kernel.waits`. -/
def WaitPausesSettled : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .wait s s' → s'.PausesSettled

/-- `sleep` keeps the state well-formed.
Feature: `krepi.kernel.waits`. -/
def SleepWellFormed : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .sleep s s' → s'.WellFormed

/-- `sleep` keeps the waiter queues linked.
Feature: `krepi.kernel.waits`. -/
def SleepWaiterQueuesLinked : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .sleep s s' → s'.WaiterQueuesLinked

/-- `sleep` keeps the direct queues linked.
Feature: `krepi.kernel.waits`. -/
def SleepDirectQueuesLinked : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .sleep s s' → s'.DirectQueuesLinked

/-- `sleep` keeps the deadline table linked and in its order.
Feature: `krepi.kernel.waits`. -/
def SleepDeadlinesLinked : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .sleep s s' → s'.DeadlinesLinked

/-- `sleep` keeps the registrations linked.
Feature: `krepi.kernel.waits`. -/
def SleepRegistrationsLinked : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .sleep s s' → s'.RegistrationsLinked

/-- `sleep` keeps the wait records matching their kinds.
Feature: `krepi.kernel.waits`. -/
def SleepKindsMatch : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .sleep s s' → s'.KindsMatch

/-- `sleep` keeps the sources of every wait set distinct.
Feature: `krepi.kernel.waits`. -/
def SleepSourcesDistinct : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .sleep s s' → s'.SourcesDistinct

/-- `sleep` keeps every direct wait on the word 0.
Feature: `krepi.kernel.waits`. -/
def SleepDirectWaitsOnZero : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .sleep s s' → s'.DirectWaitsOnZero

/-- `sleep` keeps every paused thread without a wait.
Feature: `krepi.kernel.waits`. -/
def SleepPausesSettled : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .sleep s s' → s'.PausesSettled

/-- `wait_set_add` keeps the state well-formed.
Feature: `krepi.kernel.waits`. -/
def WaitSetAddWellFormed : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .waitSetAdd s s' → s'.WellFormed

/-- `wait_set_add` keeps the waiter queues linked.
Feature: `krepi.kernel.waits`. -/
def WaitSetAddWaiterQueuesLinked : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .waitSetAdd s s' → s'.WaiterQueuesLinked

/-- `wait_set_add` keeps the direct queues linked.
Feature: `krepi.kernel.waits`. -/
def WaitSetAddDirectQueuesLinked : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .waitSetAdd s s' → s'.DirectQueuesLinked

/-- `wait_set_add` keeps the deadline table linked and in its order.
Feature: `krepi.kernel.waits`. -/
def WaitSetAddDeadlinesLinked : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .waitSetAdd s s' → s'.DeadlinesLinked

/-- `wait_set_add` keeps the registrations linked.
Feature: `krepi.kernel.waits`. -/
def WaitSetAddRegistrationsLinked : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .waitSetAdd s s' → s'.RegistrationsLinked

/-- `wait_set_add` keeps the wait records matching their kinds.
Feature: `krepi.kernel.waits`. -/
def WaitSetAddKindsMatch : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .waitSetAdd s s' → s'.KindsMatch

/-- `wait_set_add` keeps the sources of every wait set distinct.
Feature: `krepi.kernel.waits`. -/
def WaitSetAddSourcesDistinct : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .waitSetAdd s s' → s'.SourcesDistinct

/-- `wait_set_add` keeps every direct wait on the word 0.
Feature: `krepi.kernel.waits`. -/
def WaitSetAddDirectWaitsOnZero : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .waitSetAdd s s' → s'.DirectWaitsOnZero

/-- `wait_set_add` keeps every paused thread without a wait.
Feature: `krepi.kernel.waits`. -/
def WaitSetAddPausesSettled : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .waitSetAdd s s' → s'.PausesSettled

/-- `wait_set_remove` keeps the state well-formed.
Feature: `krepi.kernel.waits`. -/
def WaitSetRemoveWellFormed : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .waitSetRemove s s' → s'.WellFormed

/-- `wait_set_remove` keeps the waiter queues linked.
Feature: `krepi.kernel.waits`. -/
def WaitSetRemoveWaiterQueuesLinked : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .waitSetRemove s s' → s'.WaiterQueuesLinked

/-- `wait_set_remove` keeps the direct queues linked.
Feature: `krepi.kernel.waits`. -/
def WaitSetRemoveDirectQueuesLinked : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .waitSetRemove s s' → s'.DirectQueuesLinked

/-- `wait_set_remove` keeps the deadline table linked and in its order.
Feature: `krepi.kernel.waits`. -/
def WaitSetRemoveDeadlinesLinked : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .waitSetRemove s s' → s'.DeadlinesLinked

/-- `wait_set_remove` keeps the registrations linked.
Feature: `krepi.kernel.waits`. -/
def WaitSetRemoveRegistrationsLinked : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .waitSetRemove s s' → s'.RegistrationsLinked

/-- `wait_set_remove` keeps the wait records matching their kinds.
Feature: `krepi.kernel.waits`. -/
def WaitSetRemoveKindsMatch : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .waitSetRemove s s' → s'.KindsMatch

/-- `wait_set_remove` keeps the sources of every wait set distinct.
Feature: `krepi.kernel.waits`. -/
def WaitSetRemoveSourcesDistinct : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .waitSetRemove s s' → s'.SourcesDistinct

/-- `wait_set_remove` keeps every direct wait on the word 0.
Feature: `krepi.kernel.waits`. -/
def WaitSetRemoveDirectWaitsOnZero : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .waitSetRemove s s' → s'.DirectWaitsOnZero

/-- `wait_set_remove` keeps every paused thread without a wait.
Feature: `krepi.kernel.waits`. -/
def WaitSetRemovePausesSettled : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .waitSetRemove s s' → s'.PausesSettled

/-- `wait_set_wait` keeps the state well-formed.
Feature: `krepi.kernel.waits`. -/
def WaitSetWaitWellFormed : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .waitSetWait s s' → s'.WellFormed

/-- `wait_set_wait` keeps the waiter queues linked.
Feature: `krepi.kernel.waits`. -/
def WaitSetWaitWaiterQueuesLinked : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .waitSetWait s s' → s'.WaiterQueuesLinked

/-- `wait_set_wait` keeps the direct queues linked.
Feature: `krepi.kernel.waits`. -/
def WaitSetWaitDirectQueuesLinked : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .waitSetWait s s' → s'.DirectQueuesLinked

/-- `wait_set_wait` keeps the deadline table linked and in its order.
Feature: `krepi.kernel.waits`. -/
def WaitSetWaitDeadlinesLinked : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .waitSetWait s s' → s'.DeadlinesLinked

/-- `wait_set_wait` keeps the registrations linked.
Feature: `krepi.kernel.waits`. -/
def WaitSetWaitRegistrationsLinked : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .waitSetWait s s' → s'.RegistrationsLinked

/-- `wait_set_wait` keeps the wait records matching their kinds.
Feature: `krepi.kernel.waits`. -/
def WaitSetWaitKindsMatch : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .waitSetWait s s' → s'.KindsMatch

/-- `wait_set_wait` keeps the sources of every wait set distinct.
Feature: `krepi.kernel.waits`. -/
def WaitSetWaitSourcesDistinct : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .waitSetWait s s' → s'.SourcesDistinct

/-- `wait_set_wait` keeps every direct wait on the word 0.
Feature: `krepi.kernel.waits`. -/
def WaitSetWaitDirectWaitsOnZero : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .waitSetWait s s' → s'.DirectWaitsOnZero

/-- `wait_set_wait` keeps every paused thread without a wait.
Feature: `krepi.kernel.waits`. -/
def WaitSetWaitPausesSettled : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .waitSetWait s s' → s'.PausesSettled

/-- `begin` keeps the state well-formed.
Feature: `krepi.kernel.waits`. -/
def BeginWellFormed : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .begin s s' → s'.WellFormed

/-- `begin` keeps the waiter queues linked.
Feature: `krepi.kernel.waits`. -/
def BeginWaiterQueuesLinked : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .begin s s' → s'.WaiterQueuesLinked

/-- `begin` keeps the direct queues linked.
Feature: `krepi.kernel.waits`. -/
def BeginDirectQueuesLinked : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .begin s s' → s'.DirectQueuesLinked

/-- `begin` keeps the deadline table linked and in its order.
Feature: `krepi.kernel.waits`. -/
def BeginDeadlinesLinked : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .begin s s' → s'.DeadlinesLinked

/-- `begin` keeps the registrations linked.
Feature: `krepi.kernel.waits`. -/
def BeginRegistrationsLinked : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .begin s s' → s'.RegistrationsLinked

/-- `begin` keeps the wait records matching their kinds.
Feature: `krepi.kernel.waits`. -/
def BeginKindsMatch : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .begin s s' → s'.KindsMatch

/-- `begin` keeps the sources of every wait set distinct.
Feature: `krepi.kernel.waits`. -/
def BeginSourcesDistinct : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .begin s s' → s'.SourcesDistinct

/-- `begin` keeps every direct wait on the word 0.
Feature: `krepi.kernel.waits`. -/
def BeginDirectWaitsOnZero : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .begin s s' → s'.DirectWaitsOnZero

/-- `begin` keeps every paused thread without a wait.
Feature: `krepi.kernel.waits`. -/
def BeginPausesSettled : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .begin s s' → s'.PausesSettled

/-- `deliver` keeps the state well-formed.
Feature: `krepi.kernel.waits`. -/
def DeliverWellFormed : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .deliver s s' → s'.WellFormed

/-- `deliver` keeps the waiter queues linked.
Feature: `krepi.kernel.waits`. -/
def DeliverWaiterQueuesLinked : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .deliver s s' → s'.WaiterQueuesLinked

/-- `deliver` keeps the direct queues linked.
Feature: `krepi.kernel.waits`. -/
def DeliverDirectQueuesLinked : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .deliver s s' → s'.DirectQueuesLinked

/-- `deliver` keeps the deadline table linked and in its order.
Feature: `krepi.kernel.waits`. -/
def DeliverDeadlinesLinked : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .deliver s s' → s'.DeadlinesLinked

/-- `deliver` keeps the registrations linked.
Feature: `krepi.kernel.waits`. -/
def DeliverRegistrationsLinked : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .deliver s s' → s'.RegistrationsLinked

/-- `deliver` keeps the wait records matching their kinds.
Feature: `krepi.kernel.waits`. -/
def DeliverKindsMatch : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .deliver s s' → s'.KindsMatch

/-- `deliver` keeps the sources of every wait set distinct.
Feature: `krepi.kernel.waits`. -/
def DeliverSourcesDistinct : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .deliver s s' → s'.SourcesDistinct

/-- `deliver` keeps every direct wait on the word 0.
Feature: `krepi.kernel.waits`. -/
def DeliverDirectWaitsOnZero : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .deliver s s' → s'.DirectWaitsOnZero

/-- `deliver` keeps every paused thread without a wait.
Feature: `krepi.kernel.waits`. -/
def DeliverPausesSettled : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .deliver s s' → s'.PausesSettled

/-- `complete` keeps the state well-formed.
Feature: `krepi.kernel.waits`. -/
def CompleteWellFormed : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .complete s s' → s'.WellFormed

/-- `complete` keeps the waiter queues linked.
Feature: `krepi.kernel.waits`. -/
def CompleteWaiterQueuesLinked : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .complete s s' → s'.WaiterQueuesLinked

/-- `complete` keeps the direct queues linked.
Feature: `krepi.kernel.waits`. -/
def CompleteDirectQueuesLinked : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .complete s s' → s'.DirectQueuesLinked

/-- `complete` keeps the deadline table linked and in its order.
Feature: `krepi.kernel.waits`. -/
def CompleteDeadlinesLinked : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .complete s s' → s'.DeadlinesLinked

/-- `complete` keeps the registrations linked.
Feature: `krepi.kernel.waits`. -/
def CompleteRegistrationsLinked : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .complete s s' → s'.RegistrationsLinked

/-- `complete` keeps the wait records matching their kinds.
Feature: `krepi.kernel.waits`. -/
def CompleteKindsMatch : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .complete s s' → s'.KindsMatch

/-- `complete` keeps the sources of every wait set distinct.
Feature: `krepi.kernel.waits`. -/
def CompleteSourcesDistinct : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .complete s s' → s'.SourcesDistinct

/-- `complete` keeps every direct wait on the word 0.
Feature: `krepi.kernel.waits`. -/
def CompleteDirectWaitsOnZero : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .complete s s' → s'.DirectWaitsOnZero

/-- `complete` keeps every paused thread without a wait.
Feature: `krepi.kernel.waits`. -/
def CompletePausesSettled : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .complete s s' → s'.PausesSettled

/-- `source_ready` keeps the state well-formed.
Feature: `krepi.kernel.waits`. -/
def SourceReadyWellFormed : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .sourceReady s s' → s'.WellFormed

/-- `source_ready` keeps the waiter queues linked.
Feature: `krepi.kernel.waits`. -/
def SourceReadyWaiterQueuesLinked : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .sourceReady s s' → s'.WaiterQueuesLinked

/-- `source_ready` keeps the direct queues linked.
Feature: `krepi.kernel.waits`. -/
def SourceReadyDirectQueuesLinked : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .sourceReady s s' → s'.DirectQueuesLinked

/-- `source_ready` keeps the deadline table linked and in its order.
Feature: `krepi.kernel.waits`. -/
def SourceReadyDeadlinesLinked : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .sourceReady s s' → s'.DeadlinesLinked

/-- `source_ready` keeps the registrations linked.
Feature: `krepi.kernel.waits`. -/
def SourceReadyRegistrationsLinked : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .sourceReady s s' → s'.RegistrationsLinked

/-- `source_ready` keeps the wait records matching their kinds.
Feature: `krepi.kernel.waits`. -/
def SourceReadyKindsMatch : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .sourceReady s s' → s'.KindsMatch

/-- `source_ready` keeps the sources of every wait set distinct.
Feature: `krepi.kernel.waits`. -/
def SourceReadySourcesDistinct : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .sourceReady s s' → s'.SourcesDistinct

/-- `source_ready` keeps every direct wait on the word 0.
Feature: `krepi.kernel.waits`. -/
def SourceReadyDirectWaitsOnZero : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .sourceReady s s' → s'.DirectWaitsOnZero

/-- `source_ready` keeps every paused thread without a wait.
Feature: `krepi.kernel.waits`. -/
def SourceReadyPausesSettled : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .sourceReady s s' → s'.PausesSettled

/-- `drain` keeps the state well-formed.
Feature: `krepi.kernel.waits`. -/
def DrainWellFormed : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .drain s s' → s'.WellFormed

/-- `drain` keeps the waiter queues linked.
Feature: `krepi.kernel.waits`. -/
def DrainWaiterQueuesLinked : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .drain s s' → s'.WaiterQueuesLinked

/-- `drain` keeps the direct queues linked.
Feature: `krepi.kernel.waits`. -/
def DrainDirectQueuesLinked : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .drain s s' → s'.DirectQueuesLinked

/-- `drain` keeps the deadline table linked and in its order.
Feature: `krepi.kernel.waits`. -/
def DrainDeadlinesLinked : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .drain s s' → s'.DeadlinesLinked

/-- `drain` keeps the registrations linked.
Feature: `krepi.kernel.waits`. -/
def DrainRegistrationsLinked : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .drain s s' → s'.RegistrationsLinked

/-- `drain` keeps the wait records matching their kinds.
Feature: `krepi.kernel.waits`. -/
def DrainKindsMatch : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .drain s s' → s'.KindsMatch

/-- `drain` keeps the sources of every wait set distinct.
Feature: `krepi.kernel.waits`. -/
def DrainSourcesDistinct : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .drain s s' → s'.SourcesDistinct

/-- `drain` keeps every direct wait on the word 0.
Feature: `krepi.kernel.waits`. -/
def DrainDirectWaitsOnZero : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .drain s s' → s'.DirectWaitsOnZero

/-- `drain` keeps every paused thread without a wait.
Feature: `krepi.kernel.waits`. -/
def DrainPausesSettled : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .drain s s' → s'.PausesSettled

/-- `unpause` keeps the state well-formed.
Feature: `krepi.kernel.waits`. -/
def UnpauseWellFormed : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .unpause s s' → s'.WellFormed

/-- `unpause` keeps the waiter queues linked.
Feature: `krepi.kernel.waits`. -/
def UnpauseWaiterQueuesLinked : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .unpause s s' → s'.WaiterQueuesLinked

/-- `unpause` keeps the direct queues linked.
Feature: `krepi.kernel.waits`. -/
def UnpauseDirectQueuesLinked : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .unpause s s' → s'.DirectQueuesLinked

/-- `unpause` keeps the deadline table linked and in its order.
Feature: `krepi.kernel.waits`. -/
def UnpauseDeadlinesLinked : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .unpause s s' → s'.DeadlinesLinked

/-- `unpause` keeps the registrations linked.
Feature: `krepi.kernel.waits`. -/
def UnpauseRegistrationsLinked : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .unpause s s' → s'.RegistrationsLinked

/-- `unpause` keeps the wait records matching their kinds.
Feature: `krepi.kernel.waits`. -/
def UnpauseKindsMatch : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .unpause s s' → s'.KindsMatch

/-- `unpause` keeps the sources of every wait set distinct.
Feature: `krepi.kernel.waits`. -/
def UnpauseSourcesDistinct : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .unpause s s' → s'.SourcesDistinct

/-- `unpause` keeps every direct wait on the word 0.
Feature: `krepi.kernel.waits`. -/
def UnpauseDirectWaitsOnZero : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .unpause s s' → s'.DirectWaitsOnZero

/-- `unpause` keeps every paused thread without a wait.
Feature: `krepi.kernel.waits`. -/
def UnpausePausesSettled : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .unpause s s' → s'.PausesSettled

/-- `cancel` keeps the state well-formed.
Feature: `krepi.kernel.waits`. -/
def CancelWellFormed : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .cancel s s' → s'.WellFormed

/-- `cancel` keeps the waiter queues linked.
Feature: `krepi.kernel.waits`. -/
def CancelWaiterQueuesLinked : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .cancel s s' → s'.WaiterQueuesLinked

/-- `cancel` keeps the direct queues linked.
Feature: `krepi.kernel.waits`. -/
def CancelDirectQueuesLinked : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .cancel s s' → s'.DirectQueuesLinked

/-- `cancel` keeps the deadline table linked and in its order.
Feature: `krepi.kernel.waits`. -/
def CancelDeadlinesLinked : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .cancel s s' → s'.DeadlinesLinked

/-- `cancel` keeps the registrations linked.
Feature: `krepi.kernel.waits`. -/
def CancelRegistrationsLinked : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .cancel s s' → s'.RegistrationsLinked

/-- `cancel` keeps the wait records matching their kinds.
Feature: `krepi.kernel.waits`. -/
def CancelKindsMatch : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .cancel s s' → s'.KindsMatch

/-- `cancel` keeps the sources of every wait set distinct.
Feature: `krepi.kernel.waits`. -/
def CancelSourcesDistinct : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .cancel s s' → s'.SourcesDistinct

/-- `cancel` keeps every direct wait on the word 0.
Feature: `krepi.kernel.waits`. -/
def CancelDirectWaitsOnZero : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .cancel s s' → s'.DirectWaitsOnZero

/-- `cancel` keeps every paused thread without a wait.
Feature: `krepi.kernel.waits`. -/
def CancelPausesSettled : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .cancel s s' → s'.PausesSettled

end Krepi.SpecProperties.Waits
