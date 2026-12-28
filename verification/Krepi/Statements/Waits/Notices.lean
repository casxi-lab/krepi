module

public import Krepi.SpecProperties.Waits.Invariants

/-!
# Waits: the notifications that threads wait on

`NoticesCurrent`, a premise of the refinement statements of the entries that
follow the queues of a notification, and four statements of the specification
alone: the boot gives it; every write entry keeps it; and so do the release of a
notification whose waiter queue is empty and the occupation of a free notification
slot. The module imports no definition of the code.

**Why it is a premise.** While a thread waits on a notification, its wait record
or its wait set holds the reference of the notification. The code finds the
record of the notification by that reference and reads the record of another
notification of the slot as a new one; the specification finds it by the slot
number. The two differ when the record of the slot is that of a later notification
and its queue holds a thread whose reference is of an earlier one. No invariant of
`State.Holds` excludes that state: those on the queues compare slot numbers and say
that the notification slot of a wait is within the pool, neither that it is
allocated nor that it holds the notification of the reference.

**What gives it.** The lookup of `wait` gives it for the notification of a new
wait, and `wait_set_wait` blocks only once every lookup of its sources has
succeeded. No entry of this component writes the object table. A notification is
released by the destruction of its owner, which drains it first (`drain`), or with
its last capability, when no thread waits on it any more
(`docs/domains/ipc-waits/waits/contract.md`, Revocation and release). Both leave the
waiter queue of the notification empty, the premise of `ReleaseKeepsNotices`. That the
queue is empty when the notification is released is for the component that composes the
entries with the release to keep: no theorem gives it.
-/

@[expose] public section

open Krepi.Spec.Waits
open Krepi.Spec.Objects (Counts ObjectRef ObjectTable Owner Slot)

namespace Krepi.Statements.Waits

/-- Every notification that a waiting thread waits on is live, and the reference
that the thread holds is its present one: that of the source of a direct wait,
and that of each notification registered in the wait set of a thread that waits on
its wait set. It says nothing of a thread that does not wait, whose record and
registrations may name a notification that has been released, nor of the
endpoints that a wait set registers. -/
def NoticesCurrent (s : State) : Prop :=
  ∀ t < s.threadCapacity,
    ((s.waitAt t).kind = .notification → ∀ r, (s.waitAt t).source = some r →
      isOk (s.table.resolve r .notification) = true) ∧
    ((s.waitAt t).kind = .waitSet → ∀ p < WAIT_SET_SOURCES, ∀ x,
      s.registrationAt t p = some x → x.source.kind = .notification →
        isOk (s.table.resolve x.source.object .notification) = true)

/-- After the boot every notification that a thread waits on is live: no thread
waits. It says nothing of any later state.
Feature: `krepi.kernel.waits`. -/
def BootNoticesCurrent : Prop :=
  ∀ s : State, s.Boot → NoticesCurrent s

/-- Every write entry keeps `NoticesCurrent`, on a state that is well formed and
in which the invariants of the component hold. A step is a call of one of the
thirteen entries that the specification does not refuse, on the premises that
`State.Step` has for it, those on the caller among them. It says nothing of the
components that share the object table: a release and an occupation of a
notification slot are no steps, and a release while a thread waits on the
notification ends `NoticesCurrent`.
Feature: `krepi.kernel.waits`. -/
def StepNoticesCurrent : Prop :=
  ∀ (e : WriteEntry) (s s' : State), s.WellFormed → s.Holds → NoticesCurrent s →
    State.Step e s s' → NoticesCurrent s'

/-- `s'` is `s` after a write set of another component that puts `x` into slot `i` of
the notification pool: every other slot of the pool, the capacities, the first pool
number and the threads are as they were. The rest is free: the counts, the quota record
of the owner, the capability tables and the notification record of the slot, which no
part of `NoticesCurrent` reads. -/
def NoticeSlotSet (s s' : State) (i : Nat) (x : Slot) : Prop :=
  s'.threads = s.threads ∧ s'.table.caps = s.table.caps ∧ s'.table.first = s.table.first ∧
    ∀ j, s'.table.slot? .notification j = if j = i then some x else s.table.slot? .notification j

/-- The release of the notification `r` keeps `NoticesCurrent` when the waiter queue of
its slot is empty and the waiter queues are linked. That queue holds the direct waiters
and the threads that wait on a wait set with the notification registered; an empty
direct queue alone is not enough. It says nothing of who empties the queue, and nothing
of a release while a thread is in it.
Feature: `krepi.kernel.waits`. -/
def ReleaseKeepsNotices : Prop :=
  ∀ (s s' : State) (r : ObjectRef) (x x' : Slot) (c c' : Counts),
    let i := r.slot.toNat
    NoticesCurrent s → s.WaiterQueuesLinked → s.queue (.waiters i) = [] →
    i < s.table.capacity .notification → s.table.slot? .notification i = some x →
    ObjectTable.releaseCopy .notification r x c = .ok (x', c') → NoticeSlotSet s s' i x' →
    NoticesCurrent s'

/-- The occupation of a slot of the notification pool keeps `NoticesCurrent`. An
occupation succeeds on a free slot alone (`ObjectTable.occupyCopy`), whose notification
no waiting thread names while `NoticesCurrent` holds. It says nothing of the record of
the new notification, which is to be that of one with empty queues.
Feature: `krepi.kernel.waits`. -/
def OccupyKeepsNotices : Prop :=
  ∀ (s s' : State) (r : ObjectRef) (i : Nat) (owner : Owner) (x x' : Slot) (c c' : Counts),
    NoticesCurrent s → s.table.slot? .notification i = some x →
    s.table.occupyCopy .notification i owner x c = .ok (x', c', r) → NoticeSlotSet s s' i x' →
    NoticesCurrent s'

end Krepi.Statements.Waits
