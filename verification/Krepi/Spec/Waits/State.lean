module

public import Krepi.Spec.Waits.Basic
public import Krepi.Spec.Capabilities.Lookup
public import Krepi.Spec.Context.Validate

/-!
# Waits: notifications, wait records, the state and its queues

The fields of a notification slot (`Notifications`, The object), the wait
record and the registrations of each thread (`Wait records`, `Wait sets`),
the state on which the entries of the component act, its three kinds of
queue, the waiter queue and the direct queue of a notification and the
deadline table (`Terms`; `Deadlines and sleep`, The deadline table), and the
keys of the items that the write entries change (`Check and execute`).

The state is the state of the capabilities component, whose object table is
the one on which every reference resolves and whose capability tables hold
the handles and the entries of the waits; the fields of this component in
each notification slot and in each thread slot, by slot number; the first and
the last wait of the deadline table, which the kernel root holds; and the
bounds of the EL0 window, with which a completer checks a saved context. The
specifications of the capabilities and context components are imported and
not changed. Whether a thread runs, is ready or is blocked is not in the
state: an entry gives the thread that a completion makes ready, or that its
caller blocks, and the composer calls the scheduler.

**Queues.** Each queue is a chain through the slots of its threads: its ends
name the first and the last thread, and the links of a thread its neighbours,
by thread slot. A direct waiter is linked into the waiter queue through the
`queue` links of its wait record and into the direct queue through its
`direct` links; a wait-set waiter is linked into the waiter queue of a source
through the links of the registration of that source; and a wait with a
deadline is linked into the deadline table through its `deadlines` links. A
walk of a queue follows at most the thread capacity of links.

A list of slots is an input as its type admits it: a slot number beyond its
length holds the cleared notification or the fresh thread slot, and a write
there changes nothing; on the state that `State.init` builds every list holds
the capacity of its pool. The entries take the references of threads and
notifications, and read and write their slots by the slot numbers of those
references.
-/

@[expose] public section

namespace Krepi.Spec.Waits

open Krepi.Spec.Objects (ObjectRef ObjectTable)
open Krepi.Spec.Capabilities (EntryRef)
open Krepi.Spec.Context (Context Bounds)

/-! ## Queue fields -/

/-- The links of a thread in one queue: the thread before it and the thread
after it, by thread slot, none at the ends of the queue. -/
structure Links where
  prev : Option Nat
  next : Option Nat
  deriving DecidableEq, Repr, Inhabited

/-- The links of a thread that is in no queue. -/
def Links.none : Links := ⟨.none, .none⟩

/-- The ends of a queue: its first and its last thread, by thread slot, none
for an empty queue. -/
structure Ends where
  first : Option Nat
  last : Option Nat
  deriving DecidableEq, Repr, Inhabited

/-- The ends of an empty queue. -/
def Ends.none : Ends := ⟨.none, .none⟩

/-! ## Notifications -/

/-- The fields of this component in the slot of a notification
(`Notifications`, The object): its word, the ends of its waiter queue and
those of its direct queue. -/
structure Notification where
  word : UInt64
  waiters : Ends
  direct : Ends
  deriving DecidableEq, Repr, Inhabited

/-- The fields of a new notification, and of a slot without one: the word 0
and empty queues. -/
def Notification.cleared : Notification := ⟨0, .none, .none⟩

/-! ## Wait records and registrations -/

/-- The wait record of a thread with its ten fields (`Wait records`, One
record): the kind; the source, the notification or the endpoint, none for a
wait set, for a sleep and before the first wait; the entries of the wait, at
most two; the generation of its last wait that blocked; the deadline, 0 for
none; the form of the result registers; the entry whose removal ends its
pause; the links in the waiter queue of its notification or in the queue of
calls of its endpoint, which the IPC component writes; the links in the
direct queue; and the links in the deadline table. -/
structure WaitRecord where
  kind : WaitKind
  source : Option ObjectRef
  entries : List EntryRef
  generation : UInt64
  deadline : UInt64
  form : Form
  pause : Option EntryRef
  queue : Links
  direct : Links
  deadlines : Links
  deriving DecidableEq, Repr, Inhabited

/-- The wait record of a new thread: no wait, the generation 0, the deadline
0 and no pause (`Wait records`, A new thread). -/
def WaitRecord.fresh : WaitRecord :=
  ⟨.none, none, [], 0, 0, .two, none, .none, .none, .none⟩

/-- A registration at a position of the wait set of a thread (`Wait sets`,
Registrations): its source, and the links of the thread in the waiter queue
of a notification source while the thread waits on its wait set. -/
structure Registration where
  source : Source
  links : Links
  deriving DecidableEq, Repr, Inhabited

/-- The result registers that a completion has written into the saved context
of its thread (`Wait records`, The result registers): the form, two registers
with `Context::set_return_values` or six with
`Context::set_return_registers`, and the results. -/
structure Written where
  form : Form
  results : Results
  deriving DecidableEq, Repr, Inhabited

/-- The fields of a thread slot that this component reads or writes: the wait
record; the registrations by position, none at a free position; the saved
context as the thread entered the kernel with it; and the result registers
that the last completion that wrote its result wrote into that context, none
before the first. The registers of the context that the results do not cover
keep the values of `context`. -/
structure ThreadSlot where
  wait : WaitRecord
  registrations : List (Option Registration)
  context : Context
  results : Option Written
  deriving DecidableEq, Repr, Inhabited

/-- A thread slot of no thread, and of a new thread but for its saved context,
which the component that creates the thread writes: a fresh wait record and
`WAIT_SET_SOURCES` free positions. -/
def ThreadSlot.fresh : ThreadSlot :=
  ⟨.fresh, List.replicate WAIT_SET_SOURCES none, .new 0 0, none⟩

/-! ## The state -/

/-- The state of the component: the state of the capabilities component with
its object table; the notification fields and the thread slots by slot
number; the ends of the deadline table; and the bounds of the EL0 window. -/
structure State where
  caps : Capabilities.State
  notifications : List Notification
  threads : List ThreadSlot
  deadlines : Ends
  bounds : Bounds
  deriving DecidableEq, Repr, Inhabited

/-- The state after `ObjectTable::new` and `Tables::new`: every notification
slot cleared, every thread slot fresh and the deadline table empty. -/
def State.init (caps : Capabilities.State) (bounds : Bounds) : State :=
  ⟨caps, List.replicate (caps.objects.capacity .notification) .cleared,
    List.replicate (caps.objects.capacity .thread) .fresh, .none, bounds⟩

/-- The object table on which the references resolve. -/
def State.table (s : State) : ObjectTable := s.caps.objects

/-- The thread capacity of the capacity record. -/
def State.threadCapacity (s : State) : Nat := s.table.capacity .thread

/-- The fields of notification slot `i`. -/
def State.notificationAt (s : State) (i : Nat) : Notification := s.notifications.getD i .cleared

/-- Thread slot `t`. -/
def State.threadAt (s : State) (t : Nat) : ThreadSlot := s.threads.getD t .fresh

/-- The wait record of thread slot `t`. -/
def State.waitAt (s : State) (t : Nat) : WaitRecord := (s.threadAt t).wait

/-- The registration at position `p` of thread slot `t`, none at a free
position. -/
def State.registrationAt (s : State) (t p : Nat) : Option Registration :=
  (s.threadAt t).registrations.getD p none

/-- The state with notification slot `i` changed by `f`. -/
def State.modifyNotification (s : State) (i : Nat) (f : Notification → Notification) : State :=
  { s with notifications := s.notifications.set i (f (s.notificationAt i)) }

/-- The state with thread slot `t` changed by `f`. -/
def State.modifyThread (s : State) (t : Nat) (f : ThreadSlot → ThreadSlot) : State :=
  { s with threads := s.threads.set t (f (s.threadAt t)) }

/-- The state with the wait record of thread slot `t` changed by `f`. -/
def State.modifyWait (s : State) (t : Nat) (f : WaitRecord → WaitRecord) : State :=
  s.modifyThread t fun x => { x with wait := f x.wait }

/-- The state with position `p` of thread slot `t` holding `r`. -/
def State.setRegistration (s : State) (t p : Nat) (r : Option Registration) : State :=
  s.modifyThread t fun x => { x with registrations := x.registrations.set p r }

/-! ## References -/

/-- The reference of thread slot `t` at the generation of its slot. -/
def State.threadRef (s : State) (t : Nat) : ObjectRef :=
  ⟨s.table.number .thread, UInt32.ofNat t,
    ((s.table.slot? .thread t).map (·.generation)).getD 0⟩

/-- The resolution of a thread reference: its slot number, or the error of
`resolve` of the objects component, `WrongPool` or `StaleReference`. -/
def State.resolveThread (s : State) (r : ObjectRef) : Except WaitsError Nat :=
  match s.table.resolve r .thread with
  | .ok _ => .ok r.slot.toNat
  | .error e => .error (.ofObject e)

/-- The resolution of the reference of a notification: its slot number, or
the error of `resolve` of the objects component. -/
def State.resolveNotification (s : State) (r : ObjectRef) : Except WaitsError Nat :=
  match s.table.resolve r .notification with
  | .ok _ => .ok r.slot.toNat
  | .error e => .error (.ofObject e)

/-- The handle of the entry that an entry reference names, in the table of its
process. -/
def handleOf (r : EntryRef) : UInt64 := Capabilities.Handle.make r.slot.toNat r.generation.toNat

/-- The operation whose lookup a source passes: a notification with WAIT, an
endpoint with RECEIVE (`Wait sets`, Add). -/
def SourceKind.use : SourceKind → Capabilities.Use
  | .notification => .wait
  | .endpoint => .receive

/-! ## Registrations -/

/-- The positions of thread slot `t` that hold a registration whose source
satisfies `f`, in ascending order. -/
def State.positionsWith (s : State) (t : Nat) (f : Source → Bool) : List Nat :=
  positions.filter fun p => (s.registrationAt t p).any fun r => f r.source

/-- Whether a source is the notification of slot `i`. -/
def Source.names (x : Source) (i : Nat) : Bool :=
  x.kind == .notification && x.object.slot.toNat == i

/-- The position of thread slot `t` that registers the notification of slot
`i`, the first one, none without one. While the thread waits on its wait set
its notification sources are of different slots (`State.SourcesDistinct`), so at
most one position does. No invariant says that they are live. -/
def State.positionOf (s : State) (t i : Nat) : Option Nat :=
  (s.positionsWith t (·.names i)).head?

/-- The notification slots of the notification sources of thread slot `t`, in
the order of their positions. -/
def State.sourceSlots (s : State) (t : Nat) : List Nat :=
  (s.positionsWith t (·.kind == .notification)).filterMap fun p =>
    (s.registrationAt t p).map (·.source.object.slot.toNat)

/-! ## Queues -/

/-- The queues of this component: the waiter queue and the direct queue of a
notification slot, and the deadline table. -/
inductive Queue where
  | waiters (i : Nat)
  | direct (i : Nat)
  | deadlines
  deriving DecidableEq, Repr, Inhabited

/-- The ends of a queue. -/
def State.ends (s : State) : Queue → Ends
  | .waiters i => (s.notificationAt i).waiters
  | .direct i => (s.notificationAt i).direct
  | .deadlines => s.deadlines

/-- The state with the ends of a queue changed by `f`. -/
def State.modifyEnds (s : State) (q : Queue) (f : Ends → Ends) : State :=
  match q with
  | .waiters i => s.modifyNotification i fun n => { n with waiters := f n.waiters }
  | .direct i => s.modifyNotification i fun n => { n with direct := f n.direct }
  | .deadlines => { s with deadlines := f s.deadlines }

/-- The links of thread slot `t` in a queue: in a waiter queue, those of the
registration of the notification for a wait-set waiter and the `queue` links
of its record for a direct waiter. -/
def State.links (s : State) (q : Queue) (t : Nat) : Links :=
  let w := s.waitAt t
  match q with
  | .waiters i =>
    if w.kind == .waitSet then
      (((s.positionOf t i).bind (s.registrationAt t)).map (·.links)).getD .none
    else w.queue
  | .direct _ => w.direct
  | .deadlines => w.deadlines

/-- The state with the links of thread slot `t` in a queue changed by `f`. -/
def State.modifyLinks (s : State) (q : Queue) (t : Nat) (f : Links → Links) : State :=
  match q with
  | .waiters i =>
    if (s.waitAt t).kind == .waitSet then
      match s.positionOf t i with
      | some p => s.setRegistration t p
          ((s.registrationAt t p).map fun r => { r with links := f r.links })
      | none => s
    else s.modifyWait t fun w => { w with queue := f w.queue }
  | .direct _ => s.modifyWait t fun w => { w with direct := f w.direct }
  | .deadlines => s.modifyWait t fun w => { w with deadlines := f w.deadlines }

/-- The threads of a queue from thread slot `t`, following the `next` links,
at most `n`. -/
def State.queueFrom (s : State) (q : Queue) : Nat → Option Nat → List Nat
  | 0, _ => []
  | _, none => []
  | n + 1, some t => t :: s.queueFrom q n (s.links q t).next

/-- The threads of a queue in its order, at most the thread capacity. -/
def State.queue (s : State) (q : Queue) : List Nat :=
  s.queueFrom q s.threadCapacity (s.ends q).first

/-- Thread slot `t` put into a queue after the thread `prev`, at its front for
none: its links, those of its two neighbours, and the ends of the queue where
it has none. -/
def State.insertAfter (s : State) (q : Queue) (prev : Option Nat) (t : Nat) : State :=
  let next := match prev with
    | some p => (s.links q p).next
    | none => (s.ends q).first
  let s1 := match prev with
    | some p => s.modifyLinks q p ({ · with next := some t })
    | none => s.modifyEnds q ({ · with first := some t })
  let s2 := match next with
    | some n => s1.modifyLinks q n ({ · with prev := some t })
    | none => s1.modifyEnds q ({ · with last := some t })
  s2.modifyLinks q t fun _ => ⟨prev, next⟩

/-- Thread slot `t` at the tail of a queue. -/
def State.append (s : State) (q : Queue) (t : Nat) : State := s.insertAfter q (s.ends q).last t

/-- Thread slot `t` taken out of a queue, wherever it is: the links of its
neighbours, or the ends of the queue, and its own links cleared. -/
def State.unlink (s : State) (q : Queue) (t : Nat) : State :=
  let l := s.links q t
  let s1 := match l.prev with
    | some p => s.modifyLinks q p ({ · with next := l.next })
    | none => s.modifyEnds q ({ · with first := l.next })
  let s2 := match l.next with
    | some n => s1.modifyLinks q n ({ · with prev := l.prev })
    | none => s1.modifyEnds q ({ · with last := l.prev })
  s2.modifyLinks q t fun _ => .none

/-! ## The deadline table -/

/-- The wait after which a wait with the deadline `d` joins the deadline table:
the last one whose deadline is not later, none when every deadline of the
table is later (`Deadlines and sleep`, The deadline table). The table is in
the order of its deadlines, so this fixes one place, whichever way a walk
looks for it. -/
def State.placeOf (s : State) (d : UInt64) : Option Nat :=
  ((s.queue .deadlines).filter fun t => (s.waitAt t).deadline.toNat ≤ d.toNat).getLast?

/-- Thread slot `t` joins the deadline table for the deadline `d`: after every
wait whose deadline is not later, and not at all without a deadline. -/
def State.joinDeadlines (s : State) (t : Nat) (d : UInt64) : State :=
  if d == 0 then s else s.insertAfter .deadlines (s.placeOf d) t

/-! ## Keys of the items that the write entries change -/

/-- The items of a write set of this page (`Check and execute`): a thread
slot, with its wait record, its registrations and its saved context; a
notification slot, with its word and its queues; and the deadline table. The
result registers of a call that returns at once are not among the writes: the
composer writes them. -/
inductive Key where
  | thread (t : Nat)
  | notification (i : Nat)
  | deadlines
  deriving DecidableEq, Repr, Inhabited

/-- The key of the item that holds the ends of a queue. -/
def Queue.key : Queue → Key
  | .waiters i | .direct i => .notification i
  | .deadlines => .deadlines

/-- The key of a neighbour in a queue: the thread slot, or the item of the
ends of the queue where there is none. -/
def Queue.neighbour (q : Queue) : Option Nat → Key
  | some t => .thread t
  | none => q.key

/-- The keys of `insertAfter` beside the slot of the thread: its two
neighbours. -/
def State.insertKeys (s : State) (q : Queue) (prev : Option Nat) : List Key :=
  [q.neighbour prev,
    q.neighbour (match prev with
      | some p => (s.links q p).next
      | none => (s.ends q).first)]

/-- The keys of `append` beside the slot of the thread: the last thread of the
queue and the item of its ends. -/
def State.appendKeys (s : State) (q : Queue) : List Key := s.insertKeys q (s.ends q).last

/-- The keys of `unlink` beside the slot of the thread: its two neighbours. -/
def State.unlinkKeys (s : State) (q : Queue) (t : Nat) : List Key :=
  [q.neighbour (s.links q t).prev, q.neighbour (s.links q t).next]

/-- The keys of `joinDeadlines` beside the slot of the thread. -/
def State.joinKeys (s : State) (d : UInt64) : List Key :=
  if d == 0 then [] else s.insertKeys .deadlines (s.placeOf d)

/-- Whether `s'` equals `s` outside the items of `keys`: the state of the
capabilities component, the bounds of the EL0 window and the saved context of
every thread but for the result registers, which no entry writes; the number
of notification and thread slots; every notification slot and thread slot
outside `keys`; and the ends of the deadline table unless it is among
them. -/
def State.SameOutside (keys : List Key) (s s' : State) : Prop :=
  s'.caps = s.caps ∧ s'.bounds = s.bounds ∧
    (∀ t, (s'.threadAt t).context = (s.threadAt t).context) ∧
    s'.notifications.length = s.notifications.length ∧ s'.threads.length = s.threads.length ∧
    (∀ i, Key.notification i ∉ keys → s'.notificationAt i = s.notificationAt i) ∧
    (∀ t, Key.thread t ∉ keys → s'.threadAt t = s.threadAt t) ∧
    (Key.deadlines ∉ keys → s'.deadlines = s.deadlines)

end Krepi.Spec.Waits
