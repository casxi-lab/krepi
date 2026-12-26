module

public import Krepi.SpecProperties.Waits.Invariants
public import Krepi.Spec.Waits.Align

/-!
# Waits: the statements of the alignment with the IPC specification

The specification of the `ipc` component holds a wait record of its own for
each thread and writes on it what the entries `begin`, `deliver`, `complete`
and `source_ready` of this component do to the record that this specification
holds (`Krepi.Spec.Ipc.State`, the functions of the waits component). Six
propositions, which theorems below `Krepi.Proofs.Waits` prove, state that the
two agree on the projection of the wait records (`State.Aligned`,
`Krepi.Spec.Waits.Align`):

1. `BeginAligned`, `DeliverAligned`, `CompleteAligned` and
   `SourceReadyAligned`: from aligned states, an entry here and the function
   there give aligned states;
2. `DeadlinesAligned`: both specifications decide alike whether a deadline has
   passed;
3. `OwnEntriesAligned`: no entry of this component but `begin`, `deliver` and
   `complete` changes the projection of a wait of the IPC component, and a
   completion of another wait does not either, so that the IPC specification
   may leave those entries out.

They hold for the wait records alone. The function `State.complete` of the IPC
specification writes the results of every completion, and `complete` here none
when `validate` refuses the saved context (`Wait records`, The result
registers); the statement of `complete` therefore says nothing of results. The
readiness of the thread that `source_ready` completes, which the IPC function
sets, is the scheduler's. An entry here that refuses a reference gives no
state, and the IPC function, which takes the slot number of a thread that its
caller has resolved, has no error.
-/

@[expose] public section

namespace Krepi.SpecProperties.Waits

open Krepi.Spec
open Krepi.Spec.Waits

/-- The kind of a wait of the IPC component as that specification has it. -/
def ipcKindOf : IpcWait → Ipc.WaitKind
  | .call => .call
  | .receive => .receive

/-- Whether thread slot `t` waits in a call or a receive. -/
def waitsInIpc (s : State) (t : Nat) : Prop :=
  (s.waitAt t).kind = .call ∨ (s.waitAt t).kind = .receive

/-- `begin` for a thread is, on the projection, the beginning of the wait with
its endpoint, its entries and its deadline there.
Feature: `krepi.kernel.waits`. -/
def BeginAligned : Prop :=
  ∀ (s s' : State) (i : Ipc.State) t k ep e x d now, s.Aligned i →
    s.begin t k ep e x d now = .ok s' →
      s'.Aligned (i.begin t.slot.toNat (ipcKindOf k) ep (e :: x.toList) d)

/-- `deliver` of a call is, on the projection, `State.deliverWait` there.
Feature: `krepi.kernel.waits`. -/
def DeliverAligned : Prop :=
  ∀ (s s' : State) (i : Ipc.State) t, s.Aligned i → s.deliver t = .ok s' →
    s'.Aligned (i.deliverWait t.slot.toNat)

/-- `complete` of a pending call or receive is, on the projection,
`State.complete` there with the pause of the outcome, for any results. A call
has left the queue of its endpoint: the IPC component takes a queued call out
of it, and a delivered call has left it, before the completion, which does not
write those links.
Feature: `krepi.kernel.waits`. -/
def CompleteAligned : Prop :=
  ∀ (s s' : State) (i : Ipc.State) t g o r res, s.WellFormed → s.Holds → s.Aligned i →
    s.pending t.slot.toNat g = true → waitsInIpc s t.slot.toNat →
    ((s.waitAt t.slot.toNat).kind = .call → (s.waitAt t.slot.toNat).queue = .none) →
    s.complete t g o = .ok (s', r) → s'.Aligned (i.complete t.slot.toNat res o.pause)

/-- `source_ready` is, on the projection, `State.sourceReady` there: it ends the
wait of the bound thread when that waits on its wait set with the endpoint
registered, and changes nothing otherwise.
Feature: `krepi.kernel.waits`. -/
def SourceReadyAligned : Prop :=
  ∀ (s s' : State) (i : Ipc.State) ep b r, s.WellFormed → s.Holds → s.Aligned i →
    s.sourceReady ep b = .ok (s', r) → s'.Aligned (i.sourceReady ep b.slot.toNat)

/-- Whether a deadline has passed at a time is the same in both
specifications.
Feature: `krepi.kernel.waits`. -/
def DeadlinesAligned : Prop := ∀ d now : UInt64, passed d now = Ipc.passed d now

/-- The entries of this component keep the waits of the IPC component. A step of
any write entry but `begin`, `deliver` and `complete` leaves the projection of
the wait of every thread that waits in a call or a receive before it or after
it as it was; and so does a completion for every such thread but that which it
completes.
Feature: `krepi.kernel.waits`. -/
def OwnEntriesAligned : Prop :=
  (∀ (e : WriteEntry) (s s' : State), e ∉ [.begin, .deliver, .complete] → s.WellFormed →
      s.Holds → State.Step e s s' → ∀ t, waitsInIpc s t ∨ waitsInIpc s' t →
        s'.ipcWait t = s.ipcWait t) ∧
    ∀ (s s' : State) c g o r, s.WellFormed → s.Holds → s.complete c g o = .ok (s', r) →
      ∀ t, t ≠ c.slot.toNat → waitsInIpc s t ∨ waitsInIpc s' t → s'.ipcWait t = s.ipcWait t

end Krepi.SpecProperties.Waits
