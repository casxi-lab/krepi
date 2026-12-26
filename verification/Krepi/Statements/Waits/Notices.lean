module

public import Krepi.SpecProperties.Waits.Invariants

/-!
# Waits: the notifications that threads wait on

`NoticesCurrent`, a premise of the refinement statements of the entries that
follow the queues of a notification, and two statements of the specification
alone: the boot gives it and every write entry keeps it. The module imports no
definition of the code.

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
(`docs/domains/ipc-waits/waits/contract.md`, Revocation and release). Both are for
the component that composes the entries with the release to keep: no theorem gives
them, and the statements here say nothing of a release or an occupation.
-/

@[expose] public section

open Krepi.Spec.Waits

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

end Krepi.Statements.Waits
