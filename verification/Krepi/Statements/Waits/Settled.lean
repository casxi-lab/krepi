module

public import Krepi.Statements.Waits.Provided
public import Krepi.Statements.Waits.Representation
public import Krepi.SpecProperties.Waits.Invariants

/-!
# Waits: what the representation gives of the raw records

Two statements about records of the code that stand for a state in which the
invariants hold. They call no function of the code. The IPC component reads the
records of the waits as the code holds them, through `rawWait` and `heldAt`, and
takes of them what the two conclusions say; each is written in the words that
`Krepi.Statements.Waits.Provided` shares with it.

`State.Holds` is the premise of both. Neither needs that the state is well formed
or that the notifications of the waiting threads are live.
-/

@[expose] public section

open KrepiGen.Waits
open Krepi.Spec.Waits
open Krepi.Spec.Objects (WriteSet)
open Krepi.Statements.Waits.Objects (refOf)

namespace Krepi.Statements.Waits

/-- The wait record of the slot of a thread that waits, in whatever kind of wait,
is that of the present thread of the slot, has the form of six result registers and
no pause. The statement says nothing of a thread that does not wait: its record may
be that of an earlier thread, have the form of two registers or name a pause.
Feature: `krepi.kernel.waits`. -/
def WaitersSettled : Prop :=
  ∀ (w : waits.Waits) (wc : waits.WaitCopies) (t : objects.ObjectTable) (ws : objects.WriteSet)
    (B : WriteSet) (s : State),
    StateRepr w wc t ws B s → s.Holds →
    ∀ i, (s.waitAt i).kind ≠ .none →
      let x := (rawWait w wc i).wait
      refOf x.thread = s.threadRef i ∧ x.form = .Six ∧ x.pause = none

/-- The wait set of every reference is linked in the waiter queues
(`WaitSetLinked`): that of a thread that waits on it or not, and that which the
code reads for a reference of no thread or of an earlier thread of a slot. The
statement gives the slot and the kind of each neighbour in a waiter queue, not that
the queue is complete.
Feature: `krepi.kernel.waits`. -/
def WaitSetsLinked : Prop :=
  ∀ (w : waits.Waits) (wc : waits.WaitCopies) (t : objects.ObjectTable) (ws : objects.WriteSet)
    (B : WriteSet) (s : State),
    StateRepr w wc t ws B s → s.Holds → ∀ r : objects.ObjectRef, WaitSetLinked w wc r

end Krepi.Statements.Waits
