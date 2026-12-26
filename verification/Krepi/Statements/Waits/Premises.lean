module

public import Krepi.Statements.Waits.Notices
public import Krepi.Statements.Waits.WriteSets

/-!
# Waits: the premises of the entries

The premises that the refinement statements take beside the representation of the
state (`StateRepr`). A statement lists the premises that it takes one by one; this
page says where each comes from and which entries read it. Two are defined here,
`SameLive` and `PartyLive`. The others are `Caps.Stored`, the room in the buffer
(`Room`), `NoticesCurrent`, and of the specification `State.PartyRuns` and the
invariants. Three premises of one entry each are explained at its statement: that
on the outcome of `complete`, on the target of `revoked` and on the bounds of
`Completion::write`.

**What they are for.** Without one of them there is a call on which the code and
the specification differ, but for the parts, named below, that an entry takes and
does not read. Without the room in the buffer an entry still gives a success and
has written, but the buffer lacks keys of what it has written; so a statement takes
`Room` before the call, whatever its result, and not only where it succeeds. No
statement says that the code undoes a write.

**The invariants.** Ten entries follow a queue or the deadline table: `signal`,
`wait`, `sleep`, `first_deadline`, `wait_set_wait`, `begin`, `complete`,
`source_ready`, `drain` and `cancel`. They take `State.WellFormed` and
`State.Holds` as they stand: these are proved to hold after the boot and to be kept
by the write entries, each under the whole of both. `deliver`, `unpause`,
`revoked`, `sources`, `wait_set_add`, `wait_set_remove`, `check_source` and
`Completion::write` read no queue, or no state, and take neither. Of the conjuncts
the entries read:

- `State.WellFormed`: that the links and the ends are within the pool, in `signal`,
  `wait`, `sleep`, `first_deadline`, `wait_set_wait`, `begin` and `drain` of a
  notification; the generations of the capability entries, in `wait_set_wait`;
- `State.WaiterQueuesLinked`: `signal`, `wait`, `wait_set_wait`, `complete`,
  `source_ready`, `drain` and `cancel`;
- `State.DirectQueuesLinked`, that each queue is linked: `signal`, `wait`,
  `complete`, `drain` of a notification and `cancel`;
- `State.DeadlinesLinked`, that the table is linked: all ten;
- `State.RegistrationsLinked`, that an entry names the object of its source:
  `wait_set_wait`;
- `State.KindsMatch`, that a wait on a notification has a source: `signal`,
  `complete`, `drain` of a notification and `cancel`;
- `State.SourcesDistinct`: `signal`, `complete`, `source_ready`, `drain` and
  `cancel`;
- `State.DirectWaitsOnZero` and `State.PausesSettled`: none.

**The caller.** `wait`, `sleep` and `wait_set_wait` take `State.PartyRuns` of the
caller, which the dispatch of a system call gives: the caller is live, does not
wait and has no pause, and its registrations are of the table of its process.
Neither the code nor the specification checks that the caller does not wait, and
on one that does they leave its earlier place in the deadline table differently.
None of the three needs that there is no pause, and only `wait_set_wait` what the
premise says of the registrations. `sources`, `wait_set_add` and `wait_set_remove` need only
that the caller is live (`PartyLive`), and `check_source` nothing of it.

**The capability tables.** `wait`, `wait_set_wait`, `check_source`, `revoked` and
`signal` of a handle take `Caps.Stored`: the capability tables and the object table
of the state are those of the last write-back, so the write set in progress has
changed neither. It is for the composer to keep, which calls none of these entries
after such a change in the same write set. The copies that the waits stage leave
both as they are.

**What no statement takes.** That no completion is handed over yet: an entry that
ends a wait replaces the one that the copies hold, and it is for the composer to
have written that one back before. That the source of `wait_set_add` is the one that
`check_source` gave: the entry records it as it is.
-/

@[expose] public section

open Aeneas
open KrepiGen.Waits
open Krepi.Spec.Waits
open Krepi.Spec.Objects (Kind)
open Krepi.Statements.Waits.Objects (tableOf)

namespace Krepi.Statements.Waits

/-- A reference to an object of the kind `k` resolves on the object table `t` of
the code exactly when it resolves on that of the state, which the write set in
progress would leave. The code reads the table alone, not the buffer; the two
agree while the write set has neither occupied nor released a slot of the pool.
Of threads `begin`, `deliver`, `complete`, `source_ready`, `unpause`, `cancel` and
`drain` of an endpoint take it, of notifications `signal` of a reference and
`drain` of a notification, and of endpoints `sources`; the entries that take
`Caps.Stored` have it from there. It is for the composer of the write set to
keep. -/
def SameLive (t : objects.ObjectTable) (s : State) (k : Kind) : Prop :=
  ∀ r, isOk ((tableOf t).resolve r k) = isOk (s.table.resolve r k)

/-- The thread of `p` is live. The premise of `sources`, `wait_set_add` and
`wait_set_remove`, which read or write the wait set of the caller without a
resolution of its reference: the wait set of another thread of the slot reads as
one without a registration, where the specification reads that of the slot. The
dispatch of the system call passes the running thread. -/
def PartyLive (s : State) (p : Party) : Prop := isOk (s.resolveThread p.thread) = true

end Krepi.Statements.Waits
