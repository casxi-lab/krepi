module

public import Krepi.SpecProperties.Lifecycle.Properties
public import Krepi.Proofs.Ipc.HomesLemmas
public import Krepi.Proofs.Waits.WaitCoreLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Lifecycle: the relations between the states inside an entry

An entry of this component runs several functions of other components one after the other, and
writes the record of a process between them. Three relations say what such a step leaves, and one
structure what the next function needs.

- `Acts`: a step on one process slot writes no other record, keeps the links of that one, and leaves
  the process and thread slots (`SameRoles`), the creators and the object table of the ledger. The
  nine invariants that read no wait rest on it.
- `Fades`: waits, calls, loans and owners only end, and a thread is made ready only when its process
  is alive or when it was in a call or a receive before. No field asks for an invariant of the IPC
  or waits component: `fades_of_sheds` gives it for a step that writes no thread and no wait. For
  ends of waits `Ends.fades` gives it, between two states that are `Synced`.
- `Ends`: the waits of a list of threads end, each with its result, and no other thread changes but
  in its links and in the call that it serves. It holds from a state that is `Synced`.
- `Synced`: what the functions of the IPC and waits components need to succeed and keep, a part of
  the invariants and of `State.PartsHold` that holds again after each of them.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Lifecycle.RelationLemmas

open Krepi.Spec
open Krepi.Spec.Lifecycle
open Krepi.Spec.Objects (ObjectRef Pool)
open Krepi.Proofs.Ipc.HomesLemmas (HoldsFor ReceiversLive)
open Krepi.Proofs.Waits.WaitCoreLemmas (bare)

/-! ## Process and thread slots -/

/-- The capacities and the numbers of the pools are the same, process and thread slots keep their
state and generation, and no home changes. -/
structure SameRoles (s s' : State) : Prop where
  caps : s'.table.caps = s.table.caps
  first : s'.table.first = s.table.first
  slot : ∀ q, q = .process ∨ q = .thread → ∀ i,
    (s'.table.slot? q i).map (fun x => (x.state, x.generation)) =
      (s.table.slot? q i).map (fun x => (x.state, x.generation))
  homes : s'.homes = s.homes

/-- What a step on process slot `i` that releases no process leaves: the process and thread slots
and the homes; every record but that of slot `i`, and the links of that one; the creators and the
object table of the ledger; what is staged; and the generations of the notification slots, which do
not fall. It says nothing of the address spaces, of the ASIDs and of the VM component. -/
structure Acts (s s' : State) (i : Nat) : Prop where
  roles : SameRoles s s'
  records : ∀ j, j ≠ i → s'.recordAt j = s.recordAt j
  length : s'.processes.length = s.processes.length
  links : (s'.recordAt i).firstChild = (s.recordAt i).firstChild ∧
    (s'.recordAt i).lastChild = (s.recordAt i).lastChild ∧
    (s'.recordAt i).previousSibling = (s.recordAt i).previousSibling ∧
    (s'.recordAt i).nextSibling = (s.recordAt i).nextSibling
  creator : s'.ledger.creator = s.ledger.creator
  ledgerTable : s'.ledger.state.table = s.ledger.state.table
  staged : s'.staged = s.staged
  rises : ∀ k, (s.generationAt .notification k).toNat ≤ (s'.generationAt .notification k).toNat

/-! ## Ends without a premise -/

/-- `s'` comes from `s` by ends of waits, calls and loans, by releases of endpoints and of
notifications, and by wakes of threads that may be woken. -/
structure Fades (s s' : State) : Prop where
  roles : SameRoles s s'
  alive : ∀ p, s'.alive p = true → s.alive p = true
  lengths : s'.threads.length = s.threads.length ∧ s'.waiting.length = s.waiting.length ∧
    s'.endpoints.length = s.endpoints.length ∧ s'.notifications.length = s.notifications.length
  run : ∀ t, (s'.ipc.threadAt t).run = (s.ipc.threadAt t).run ∨
    (s'.ipc.threadAt t).run = .blocked ∨ s.schedulable t = true ∨
    (s.ipc.replyAt t).call ≠ .none ∨ ∃ k, (s.ipc.endpointAt k).receiver = some t
  current : ∀ t, s'.isCurrent t = true → s.isCurrent t = true
  waits : ∀ t, ((s.waits.waitAt t).kind = .none → (s'.waits.waitAt t).kind = .none) ∧
    ((s.waits.waitAt t).pause = none → (s'.waits.waitAt t).pause = none)
  ipcWaits : ∀ t, ((s.ipc.waitAt t).kind = .none → (s'.ipc.waitAt t).kind = .none) ∧
    ((s.ipc.waitAt t).pause = none → (s'.ipc.waitAt t).pause = none)
  calls : ∀ t, (s'.ipc.replyAt t).call = (s.ipc.replyAt t).call ∨
    (s'.ipc.replyAt t).call = .none
  through : ∀ t, inCall (s'.ipc.waitAt t).kind = true →
    (s'.ipc.waitAt t).kind = (s.ipc.waitAt t).kind ∧
      (s'.ipc.waitAt t).source = (s.ipc.waitAt t).source
  serving : ∀ t, (s.ipc.replyAt t).serving = none → (s'.ipc.replyAt t).serving = none
  source : ∀ t, (s.ledger.state.recordAt t).source = none →
    (s'.ledger.state.recordAt t).source = none
  lent : ∀ t, s.ledger.lentAt t = none → s'.ledger.lentAt t = none
  receiver : ∀ k t, (s'.ipc.endpointAt k).receiver = some t →
    (s.ipc.endpointAt k).receiver = some t
  first : ∀ k, (s.ipc.endpointAt k).first = none → (s'.ipc.endpointAt k).first = none
  queue : ∀ k t, t ∈ s'.ipc.queue k → t ∈ s.ipc.queue k
  bound : ∀ k, s'.occupied .endpoint k = true → s.occupied .endpoint k = true ∧
    s'.refAt .endpoint k = s.refAt .endpoint k ∧
      (s'.ipc.endpointAt k).bound = (s.ipc.endpointAt k).bound
  owners : ∀ q k o, s'.ownerAt q k = some o → s.ownerAt q k = some o

/-! ## What the functions of the two components need -/

/-- What the functions of the IPC and waits components that an entry runs need and keep: a
well-formed object table and lists of its sizes, the invariants of the two components but those on
the capabilities of the waits, the two wait records aligned, a budget to charge the dispatch to, one
thread pool, the ledger, and that a thread that waits has a process that is alive. -/
structure Synced (s : State) : Prop where
  table : s.table.WellFormed
  sizes : s.threads.length = s.table.capacity .thread ∧
    s.waiting.length = s.table.capacity .thread ∧
    s.endpoints.length = s.table.capacity .endpoint ∧
    s.notifications.length = s.table.capacity .notification
  calls : s.ipc.WellFormed ∧ HoldsFor s.homeAt s.ipc
  live : ReceiversLive s.ipc ∧ s.ipc.ServersLive
  waits : s.WaitsHold
  aligned : s.RecordsAligned
  owned : s.DispatchOwned
  pools : s.PoolsAgree
  ledger : s.ledger.WellFormed ∧ s.ledger.Holds
  alive : ∀ t, (s.waits.waitAt t).kind ≠ .none → s.schedulable t = true

/-! ## Ends of waits -/

/-- An end of a wait: the thread by its slot, the results that the completion writes, the positions
of its wait set that go, and whether the thread is made ready. -/
structure Ending where
  thread : Nat
  results : Option Waits.Results
  gone : List Nat
  woken : Bool

/-- The thread of slot `x` waits on as it did: nothing of it changes but its links and the call that
it serves. -/
structure SlotKept (s s' : State) (x : Nat) : Prop where
  record : bare (s'.waits.waitAt x) = bare (s.waits.waitAt x)
  context : (s'.waits.threadAt x).context = (s.waits.threadAt x).context
  results : (s'.waits.threadAt x).results = (s.waits.threadAt x).results
  sources : ∀ i, (s'.waits.registrationAt x i).map (·.source) =
    (s.waits.registrationAt x i).map (·.source)
  run : (s'.ipc.threadAt x).run = (s.ipc.threadAt x).run
  reply : { s'.ipc.replyAt x with serving := (s.ipc.replyAt x).serving } = s.ipc.replyAt x

/-- The wait of the thread of `e` has ended as `e` says. -/
structure SlotEnded (s s' : State) (e : Ending) : Prop where
  pending : (s.waits.waitAt e.thread).kind ≠ .none ∧ (s.waits.waitAt e.thread).pause = none
  record : bare (s'.waits.waitAt e.thread) = { bare (s.waits.waitAt e.thread) with kind := .none }
  context : (s'.waits.threadAt e.thread).context = (s.waits.threadAt e.thread).context
  results : (s'.waits.threadAt e.thread).results = s.waits.writeResults e.thread e.results
  sources : ∀ i, (s'.waits.registrationAt e.thread i).map (·.source) =
    if i ∈ e.gone then none else (s.waits.registrationAt e.thread i).map (·.source)
  onSet : e.gone ≠ [] → (s.waits.waitAt e.thread).kind = .waitSet
  run : (s'.ipc.threadAt e.thread).run =
    if e.woken then .ready else (s.ipc.threadAt e.thread).run
  call : (s'.ipc.replyAt e.thread).call = .none ∧
    (s'.ipc.replyAt e.thread).generation = if (s.ipc.replyAt e.thread).call = .delivered then
      (s.ipc.replyAt e.thread).generation + 1 else (s.ipc.replyAt e.thread).generation

/-- From `s` to `s'` the waits of the threads of `l` end, each once and as `l` says, and nothing
else happens to a thread, to an endpoint or to a queue; the words of the notifications, the ledger
and the dispatch are not spoken of. -/
structure Ends (s s' : State) (l : List Ending) : Prop where
  frame : { s' with
    ledger := s.ledger, endpoints := s.endpoints, threads := s.threads, dispatch := s.dispatch
    notifications := s.notifications, waiting := s.waiting, deadlines := s.deadlines } = s
  bound : ∀ k, (s'.ipc.endpointAt k).bound = (s.ipc.endpointAt k).bound
  once : (l.map (·.thread)).Nodup
  kept : ∀ x, x ∉ l.map (·.thread) → SlotKept s s' x
  ended : ∀ e ∈ l, SlotEnded s s' e
  serving : ∀ x, (s'.ipc.replyAt x).serving =
    (s.ipc.replyAt x).serving.filter fun c => (s'.ipc.replyAt c).call == .delivered
  queues : ∀ q, s'.waits.queue q =
    (s.waits.queue q).filter fun x => !(l.map (·.thread)).contains x
  calls : ∀ k, s'.ipc.queue k = (s.ipc.queue k).filter fun x => !(l.map (·.thread)).contains x
  receivers : ∀ k, (s'.ipc.endpointAt k).receiver =
    (s.ipc.endpointAt k).receiver.filter fun x => !(l.map (·.thread)).contains x

end Krepi.Proofs.Lifecycle.RelationLemmas
