module

public import Krepi.Spec.Lifecycle.State
public import Krepi.Spec.Waits.Align
public import Krepi.SpecProperties.Ipc.Composition
public import Krepi.SpecProperties.Waits.Invariants

/-!
# Lifecycle: the premise on the waits and the calls

The entries of this component end waits, drain endpoints and notifications, delete capabilities and
withdraw lent contexts with the functions of the IPC and waits components
(`docs/domains/objects-capabilities/lifecycle/contract.md`, `Entry points`, `Destruction`). What
such a function does, and whether it can fail, rests on the invariants of its own component. These
are no invariants of this one. `State.PartsHold` joins them into one premise, by name:

- `State.CallsHold`: the IPC view of the state is well-formed, and its invariants hold from
  `HomesDistinct` to `ServersLive`, as `Krepi.SpecProperties.Ipc.Composition` lists them for the
  processes of the threads, which are `homes` here;
- `State.WaitsHold`: the waits view is well-formed, and its eight invariants hold;
- `State.RecordsAligned`: the two copies of the wait record of each thread agree;
- `State.NoneThroughMarked`: no pending wait goes through the subtree of a pending revocation;
- `State.WaitEntriesHeld`: the capabilities through which a thread waits on a notification or on its
  wait set are live, in the table of its own process, and to the object that it waits on, which is
  there;
- `State.DispatchOwned`: the owner of the context of the present dispatch is a live thread.

**What is not said.** That the entries of this component keep `State.PartsHold` is stated nowhere
here. A statement that takes it as a premise says so, and speaks of the states that satisfy it. The
first states do (`Krepi.SpecProperties.Lifecycle.BootPartsHold`). It is known not to be inductive,
with the twelve invariants or without: `State.DispatchOwned` asks for a live owner of the context of
the dispatch, not for one whose process is alive, so from a state where that owner is the thread of
a dead process the reap of the process breaks it. No run is known to reach such a state. The parts
of `State.Sound` of the IPC component that the invariants of this one already give, those of the
capabilities component and of the budget ledger with the agreement of the thread pools, are left out
of it. That a thread that has registered an endpoint in its wait set is the bound thread of that
endpoint is in none of them.
-/

@[expose] public section

namespace Krepi.Spec.Lifecycle

open Krepi.Spec.Capabilities (EntryRef)
open Krepi.Spec.Objects (Kind ObjectRef)

/-! ## The IPC component -/

/-- **The IPC component holds.** Its view of the state is well-formed; each process has one thread;
the queues of the endpoints are linked, a receiver waits in its receive and a queued or delivered
call in its call, and a thread that waits in a call or in a receive is blocked; the servers of the
delivered calls, their loans and their replies match, without a cycle; the waits in flight stand on
live capabilities of their own thread, the sources of the transfers among them, and the servers of
the delivered calls are live. The process of a thread is that of `homes`, not the owner of its
slot. -/
abbrev State.CallsHold (s : State) : Prop :=
  s.ipc.WellFormed ∧ s.ipc.HomesDistinct s.homeAt ∧ s.ipc.QueuesLinked ∧
    s.ipc.ReceiversWaitIn s.homeAt ∧ s.ipc.CallsWait ∧ s.ipc.WaitsBlock ∧
    s.ipc.ServingMatches ∧ s.ipc.LoansFollowCalls ∧ s.ipc.Acyclic ∧ s.ipc.RepliesHeldIn s.homeAt ∧
    s.ipc.InFlightHeld s.homeAt ∧ s.ipc.TransfersListed ∧ s.ipc.ServersLive

/-! ## The waits component -/

/-- **The waits component holds.** Its view of the state is well-formed, and its eight invariants
hold: the waiter queues, the direct queues and the deadline table are linked, the registrations and
the kinds of the waits match, the sources of a wait set are distinct, a direct wait is on the word
0, and a paused thread has no pending wait. -/
abbrev State.WaitsHold (s : State) : Prop := s.waits.WellFormed ∧ s.waits.Holds

/-- **The wait records are aligned.** The IPC view holds, for each thread, the projection of its
record in the waits view, so an end of a wait by either component ends the same wait. -/
abbrev State.RecordsAligned (s : State) : Prop := s.waits.Aligned s.ipc

/-- **No wait goes through a marked subtree.** No entry of a pending wait descends from an entry
that is marked for revocation: the transition that marks an entry ends the waits through its
subtree, and a lookup gives no capability of the subtree to a later wait. -/
abbrev State.NoneThroughMarked (s : State) : Prop :=
  ∀ t < s.table.capacity .thread, ∀ e ∈ s.waits.waitEntries t,
    (s.caps.state.deref? e).all (fun x => !s.caps.state.markedAncestor x.path) = true

/-- Whether the reference `e` names a live capability of the kind `kind` to `object` in the table of
the process of thread slot `t`, and `object` is there. -/
def State.entryHeld (s : State) (t : Nat) (e : EntryRef) (kind : Kind) (object : ObjectRef) :
    Bool :=
  Waits.isOk (s.table.resolve object kind) && s.caps.state.live e &&
    (s.homeAt t).any (fun p => p.slot == e.process && p.generation == e.epoch) &&
    (s.caps.state.deref? e).any fun x => x.kind == kind && x.object == object

/-- **The entries of the waits are held.** A thread that waits on a notification waits through a
live capability of its own process to that notification, and the registrations of one that waits on
its wait set are of live capabilities of its own process to their sources. The object of each is
there: it is released only when no thread waits on it (the waits contract, `Revocation and
release`). For a call and for a receive `State.CallsHold` says it. -/
abbrev State.WaitEntriesHeld (s : State) : Prop :=
  ∀ t < s.table.capacity .thread,
    ((s.waits.waitAt t).kind = .notification → ∀ n ∈ (s.waits.waitAt t).source,
      ∀ e ∈ (s.waits.waitAt t).entries, s.entryHeld t e .notification n = true) ∧
    ((s.waits.waitAt t).kind = .waitSet →
      ∀ i < Waits.WAIT_SET_SOURCES, ∀ r ∈ s.waits.registrationAt t i,
        s.entryHeld t r.source.entry r.source.kind.use.kind r.source.object = true)

/-! ## The dispatch -/

/-- **The dispatch is owned.** The owner of the context on which the current thread runs, as the
dispatch records it, is a live thread, so the time of the dispatch has a budget to be charged to. -/
abbrev State.DispatchOwned (s : State) : Prop :=
  s.dispatch.all (fun d => Waits.isOk (s.table.resolve d.owner .thread)) = true

/-! ## The premise -/

/-- **The parts hold.** The premise of the statements that rest on the IPC and waits components, on
the state before a step. -/
def State.PartsHold (s : State) : Prop :=
  s.CallsHold ∧ s.WaitsHold ∧ s.RecordsAligned ∧ s.NoneThroughMarked ∧ s.WaitEntriesHeld ∧
    s.DispatchOwned

end Krepi.Spec.Lifecycle
