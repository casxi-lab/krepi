module

public import Krepi.Statements.Waits.Representation

/-!
# Waits: the write sets of the entries

What the statements of the write entries share beside the relation of the state:
the keys that an entry adds to the write-set buffer of the executing CPU, what
stays, what a call without an effect leaves, and the completed wait that an entry
hands over.

**The keys are those of the specification.** The functions `…Keys` of
`Krepi.Spec.Waits` list the items that an entry changes, and `itemKey` gives the
key under which the buffer holds each. The state of the specification has every
link of every queue, so these lists name the neighbours of a thread as well, and
a statement says that the keys added are exactly these (`Stages`). They are
compared as a set: an entry stages some keys more than once, in an order that no
refinement statement gives. The same lists bound the room that an entry needs
(`Krepi.Statements.Waits.Room`), a premise. A call that the specification refuses
and one that writes nothing have no keys, so that premise then says only that the
buffer holds no more than its limit.

**What stays.** An entry writes the copies alone, since it takes the tables by
`&`. The relation of the state after it says what the code reads of each current
record. `RecordsKept` says the rest: a record that is not current stays as it
was, unless the entry writes the record of the present object in its place. The
items that the buffer held stay at their places, key and copy (`Kept`).

**The completed wait.** An entry that ends a wait puts the thread, the outcome
and the form of the wait into `completion`, with which the write-back writes the
saved context (`Completion::write`). `Handed` says what that is. It is stated
of the code and not only of the state after the entry, for two reasons. The
`results` of the state stay as they were when the saved context is refused, so
they would not show which results the code hands over. And the thread that an
entry returns is the one to make ready, none for a wait that ended with `Revoked`
or `Cancelled`, so a statement does not read from it whether a wait has ended.
-/

@[expose] public section

open Aeneas
open KrepiGen.Waits
open Krepi.Spec.Waits
open Krepi.Spec.Objects (WriteSet)
open Krepi.Statements.Waits.Objects (refOf keyOf)

namespace Krepi.Statements.Waits

/-! ## Keys -/

/-- The key under which the buffer holds an item of a write set of the
specification: a thread slot, a notification slot, or the ends of the deadline
table. The wait record, the registrations and the saved context of a thread are
one item. -/
def itemKey : Krepi.Spec.Waits.Key → Krepi.Spec.Objects.Key
  | .thread i => T i
  | .notification i => .slot .notification i
  | .deadlines => TAB

/-- The items that a buffer holds, in their order: its first `len` keys, each
with its copy, as values of the code. -/
def itemsOf (ws : objects.WriteSet) : List (objects.WriteKey × objects.WriteCopy) :=
  (ws.keys.val.zip ws.copies.val).take ws.len.val

/-- The keys that a buffer of the code holds. -/
def keysOf (ws : objects.WriteSet) : List Krepi.Spec.Objects.Key :=
  (itemsOf ws).map (keyOf ·.1)

/-- The keys of the buffer `ws'` are those of `ws` and those of `added`, whatever
their order. -/
def Stages (ws ws' : objects.WriteSet) (added : List Krepi.Spec.Objects.Key) : Prop :=
  ∀ k, k ∈ keysOf ws' ↔ k ∈ keysOf ws ∨ k ∈ added

/-! ## What stays -/

/-- The buffer `ws'` holds the items of `ws` at their places, each with its key
and its copy, as values of the code. -/
def Kept (ws ws' : objects.WriteSet) : Prop :=
  ∀ (i : Nat) x, (itemsOf ws)[i]? = some x → (itemsOf ws')[i]? = some x

/-- An entry has written nothing: the copies, the completion among them, and the
buffer are as they were. -/
def Same (wc wc' : waits.WaitCopies) (ws ws' : objects.WriteSet) : Prop :=
  wc' = wc ∧ ws' = ws

/-- What the relation does not show of the records. At each slot number the wait
record, the wait set and the notification are each as they were, or that of the
object which the slot holds in `s`. The relation reads any other record as that
of a new object: without this, an entry could leave one that a later object of
the slot would take for its own, or one that `StateRepr.stale_sets` does not
allow. -/
def RecordsKept (w : waits.Waits) (wc wc' : waits.WaitCopies) (s : State) : Prop :=
  ∀ i, (rawWait w wc' i = rawWait w wc i ∨
      Current s .thread i (refOf (rawWait w wc' i).wait.thread) (s.threadRef i)) ∧
    (rawSet w wc' i = rawSet w wc i ∨
      Current s .thread i (refOf (rawSet w wc' i).thread) (s.threadRef i)) ∧
    (rawNotification w wc' i = rawNotification w wc i ∨
      Current s .notification i (refOf (rawNotification w wc' i).object) (noticeRef s i))

/-- An entry has written the keys `keys`: with the copies `wc'` and the buffer
`ws'` that it leaves, the records of the code stand for the state `s'`; what the
relation does not show stays; and the buffer holds the items that it held and
exactly the keys `keys` beside them. -/
def Wrote (w : waits.Waits) (wc wc' : waits.WaitCopies) (t : objects.ObjectTable)
    (ws ws' : objects.WriteSet) (s s' : State) (keys : List Krepi.Spec.Objects.Key) : Prop :=
  (∃ B', StateRepr w wc' t ws' B' s') ∧ RecordsKept w wc wc' s ∧ Kept ws ws' ∧
    Stages ws ws' keys

/-! ## The completed wait -/

/-- The completed wait `d` that an entry hands over is that of thread slot `i`
of the state `s` before the entry, with the results `r`: it names the present
thread of the slot, has the form of the wait that ended, and its outcome carries
the results. -/
def Handed (s : State) (i : Nat) (d : waits.Completion) (r : Results) : Prop :=
  refOf d.thread = s.threadRef i ∧ formOf d.form = (s.waitAt i).form ∧ Carries d.outcome r

end Krepi.Statements.Waits
