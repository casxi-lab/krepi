module

public import Krepi.Spec.Ipc.Composed

/-!
# IPC: invariants

The invariants of the state of the `ipc` component and the statements that
the boot establishes them, that the write entries preserve them and that each
transaction of a write entry projects to steps of the composed layer of the
budget-ledger component (`docs/domains/ipc-waits/ipc/contract.md`). The state
is the state of the capabilities component with its object table, the state
of the composed layer of the budget-ledger component, the endpoint slots, the
thread slots with their reply records and the projection of their wait
records and scheduling states, and the dispatch of the executing CPU.

The invariants are of two kinds:

- **Structural**, the shape of the values that the entries write: a
  well-formed state (`State.WellFormed`), with at most $2^{16}$ slots in a
  capability table, one endpoint slot for each slot of the endpoint pool,
  one thread slot and one budget record, creator and loan for each slot of
  the thread pool, and the thread slot numbers that a slot holds below the
  thread capacity; the reference of the thread that an endpoint is bound to
  is not bounded.
- **Functional**, what the state means: the root of the ledger booted
  (`State.RootBooted`); the owners of the threads distinct
  (`State.OwnersDistinct`); the queues linked (`State.QueuesLinked`); every
  receiver waiting in its receive (`State.ReceiversWait`); every live call
  with its wait (`State.CallsWait`); every waiting thread blocked
  (`State.WaitsBlock`); the served calls matching their servers
  (`State.ServingMatches`); every loan along a delivered call
  (`State.LoansFollowCalls`); the calls without a cycle (`State.Acyclic`);
  the reply capabilities matching their calls (`State.RepliesHeld`); and
  every transfer committed in the write set that reserves it
  (`State.TransfersCommitted`), which no other statement reads, so it is
  not part of the hypothesis `State.Holds` of the others.

Each invariant names the transitions that establish it, those that preserve
it, the steps that read it and whether the kernel can check it at boot or at
any time on the state of this component (Boot check). Every invariant
quantifies over the slots of the pools and the entries of the tables, so it
is decidable in the specification; the definitions are reducible, so that
`decide` finds the instances of their quantifiers, and it decides the
invariants of `State.Holds` one at a time, since the instance of their
conjunction is not found by default.

The statements are propositions that theorems below `Krepi.Proofs.Ipc`
prove, in three groups: the establishment of the invariants by the boot, one
statement for each invariant; for each of the seven write entries,
`init_endpoint`, `call`, `receive`, `reply`, `settle`, `reply_deleted` and
`drain_step`, one statement that it keeps the state well-formed and one for
each functional invariant that it keeps it, each on a well-formed state
where all of them hold, from a call with the premises that its composer
checks; and for each write entry, that its transaction projects to steps
`deliver`, `finish` and `account` of the composed layer of the budget-ledger
component, with the statements that such steps keep the state of that layer
reachable and that the boot leaves it reachable. A
refused entry gives an error and no state, and the read entries
`check_receiver` and `has_call` give no state at all, so none of them needs a
statement: the caller keeps the state that it had.

The invariants are those of this component. The transitions of the other
components on the same state, the occupation and release of object slots,
the entries of the capabilities component, the creation and reap of threads
by the composed layer of the budget ledger and the choice of the thread
that runs, are their composers' to state, and the agreement of the object
tables of the two composed layers on the thread pool is not stated here.
The definitions of the invariants extend the namespace of the specification,
so that they read as fields of its values; the statements are in
`Krepi.SpecProperties.Ipc`.
-/

@[expose] public section

namespace Krepi.Spec.Ipc

open Krepi.Spec.Objects (ObjectRef ObjectTable)
open Krepi.Spec.Capabilities (Entry)

/-! ## Threads and their owners -/

/-- The owner of thread slot `i` in the object table: the process whose thread
the slot holds, none for a free slot or a thread of the kernel domain. -/
def State.ownerOf (s : State) (i : Nat) : Option ObjectRef :=
  match (s.table.slot? .thread i).bind Objects.Slot.owner? with
  | some (.process p) => some p
  | _ => none

/-- Whether thread slot `c` waits on endpoint slot `i`: its wait record names
the endpoint of that slot. -/
def State.waitsOn (s : State) (c i : Nat) : Bool := (s.waitAt c).source.slot.toNat == i

/-! ## Structural invariant -/

/-- Whether the thread slot numbers that an endpoint slot holds are below
`n`: its first and last call and its receiver, not the reference of its bound
thread. -/
def Endpoint.shaped (n : Nat) (e : Endpoint) : Bool :=
  e.first.all (· < n) && e.last.all (· < n) && e.receiver.all (· < n)

/-- Whether a thread slot is shaped for `n` thread slots: a reply generation of
at least 1, and the caller that it serves and its links in a queue thread
slots below `n`. -/
def ThreadSlot.shaped (n : Nat) (t : ThreadSlot) : Bool :=
  1 ≤ t.reply.generation.toNat && t.reply.serving.all (· < n) && t.wait.prev.all (· < n) &&
    t.wait.next.all (· < n)

/-- **Structural invariant.** At most $2^{16}$ slots in a capability table, as
the capabilities component has it, so that the slot numbers of handles and
entry references name them all; one endpoint slot for each slot of the
endpoint pool and one thread slot for each slot of the thread pool, each
shaped; one budget record, one creator and one loan of the composed layer of
the budget ledger for each slot of the thread pool; and the current thread a
thread slot.

Established by the boot (`BootWellFormed`), whose capacities hold at most
$2^{16}$ slots for a table; preserved by each write entry
(`InitEndpointWellFormed` to `DrainStepWellFormed`), none of which writes
the capacities; read by every entry that reads a slot by its number, by the
delivery, whose reservation of a transfer then names the slot that it
reserves and whose commit makes that reservation usable and no other, and
by the functional invariants. Boot check: yes, on the capacities, the slots
of this component and the records of the ledger. -/
abbrev State.WellFormed (s : State) : Prop :=
  s.caps.slots ≤ Capabilities.HANDLE_SLOTS ∧
  s.endpoints.length = s.table.capacity .endpoint ∧ s.threads.length = s.threadCapacity ∧
    s.ledger.state.records.length = s.threadCapacity ∧
    s.ledger.creator.length = s.threadCapacity ∧ s.ledger.lentTo.length = s.threadCapacity ∧
    (∀ e ∈ s.endpoints, e.shaped s.threadCapacity = true) ∧
    (∀ t ∈ s.threads, t.shaped s.threadCapacity = true) ∧
    s.dispatch.all (·.thread < s.threadCapacity) = true

/-! ## Functional invariants -/

/-- **The root booted.** The composed layer of the budget ledger has booted
the root, so that it enables the steps of every projection.

Established by the boot (`BootRootBooted`); preserved by each write entry,
none of which writes the root flag; read by the projections
(`<Entry>Projects`), whose steps `Composed.apply` enables only once the root
has booted. Boot check: yes, on the ledger. -/
abbrev State.RootBooted (s : State) : Prop := s.ledger.state.ledger.rootAdmitted = true

/-- **Owners distinct.** No two thread slots hold threads of processes in the
same process slot, the one thread of each process of this release. A
capability table is that of a process slot, and a lookup reads it by the
slot and the generation of the caller's process, so the threads are told
apart by the process slot of their owners.

Established by the boot, where no thread slot holds a thread of a process
(`BootOwnersDistinct`); preserved by each write entry, none of which writes
an object slot; read by `reply`, whose replier, a thread of the process
whose table holds the reply capability, is then the server of the call.
Boot check: yes, on the thread pool, quadratic in its slots. -/
abbrev State.OwnersDistinct (s : State) : Prop :=
  ∀ i < s.threadCapacity, ∀ j < s.threadCapacity, s.ownerOf i ≠ none →
    (s.ownerOf i).map (·.slot) = (s.ownerOf j).map (·.slot) → i = j

/-- Whether the queue of endpoint slot `i` is linked: its threads, from `first`
along `next`, are distinct and end at `last` with no `next`, both none for an
empty queue; each has a queued call and a wait of the kind call on the
endpoint, and the thread before it in the queue as `prev`, none for the
first; and every thread with a queued call on the endpoint is in it. -/
def State.queueLinked (s : State) (i : Nat) : Bool :=
  let q := s.queue i
  let e := s.endpointAt i
  decide q.Nodup && q.head? == e.first && q.getLast? == e.last &&
    (q.getLast?.bind fun c => (s.waitAt c).next).isNone &&
    (q.zip (none :: q.map some)).all (fun (c, p) =>
      (s.replyAt c).call == .queued && (s.waitAt c).kind == .call && s.waitsOn c i &&
        (s.waitAt c).prev == p) &&
    (List.range s.threadCapacity).all fun c =>
      !((s.replyAt c).call == .queued && s.waitsOn c i) || q.contains c

/-- **Queues linked.** The queue of every endpoint slot is linked
(`State.queueLinked`), and every queued call waits on an endpoint slot.

Established by the boot (`BootQueuesLinked`); preserved by each write entry,
`call` appending to the tail and `receive`, `settle` and `drain_step`
unlinking; read by `receive`, which takes the first call, by the end of a
queued call, which unlinks it between its neighbours, and by `has_call`.
Boot check: yes, on the slots of this component, quadratic in the thread
slots. -/
abbrev State.QueuesLinked (s : State) : Prop :=
  (∀ i < s.table.capacity .endpoint, s.queueLinked i = true) ∧
    ∀ c < s.threadCapacity, (s.replyAt c).call = .queued →
      (s.waitAt c).source.slot.toNat < s.table.capacity .endpoint

/-- Whether the receiver of endpoint slot `i`, if any, waits in its receive:
it is the bound thread, waits in a receive on the endpoint through an entry
of the table of its own process, the process slot and the generation of its
owner, with its two slots and without a served call, and the queue is
empty. -/
def State.receiverWaits (s : State) (i : Nat) : Bool :=
  let e := s.endpointAt i
  e.receiver.all fun r =>
    r == e.bound.slot.toNat && (s.waitAt r).kind == .receive && s.waitsOn r i &&
      (s.waitAt r).entries.head?.any (fun x => (s.ownerOf r).any fun o =>
        o.slot == x.process && o.generation == x.epoch) &&
      (s.replyAt r).slots.isSome && (s.replyAt r).serving.isNone && e.first.isNone

/-- **Receivers wait.** The receiver of every endpoint slot waits in its
receive (`State.receiverWaits`), and every thread that waits in a receive is
the receiver of the endpoint slot of its wait.

Established by the boot (`BootReceiversWait`); preserved by each write
entry, `receive` setting the receiver as it blocks and the delivery at once,
`settle` and `drain_step` clearing it; read by `call`, which delivers at
once to the receiver into the slots that it named and installs the reply
capability into the table of the process of its entry, the receiver's own.
Boot check: yes, on the slots of this component and the thread pool. -/
abbrev State.ReceiversWait (s : State) : Prop :=
  (∀ i < s.table.capacity .endpoint, s.receiverWaits i = true) ∧
    ∀ r < s.threadCapacity, (s.waitAt r).kind = .receive →
      (s.waitAt r).source.slot.toNat < s.table.capacity .endpoint ∧
        (s.endpointAt (s.waitAt r).source.slot.toNat).receiver = some r

/-- **Calls wait.** A thread has a live call, queued or delivered, exactly when
it waits in a call, and a live call has a reply generation below
$2^{64} - 1$, so that its end raises it without overflow.

Established by the boot (`BootCallsWait`); preserved by each write entry,
`call` beginning both and each end of a call completing both; read by
`settle` and `drain_step`, which end the call that the reply record names,
and by the end of a delivered call, which raises the generation. Boot check:
yes, on the thread slots. -/
abbrev State.CallsWait (s : State) : Prop :=
  ∀ c < s.threadCapacity, ((s.replyAt c).call ≠ .none ↔ (s.waitAt c).kind = .call) ∧
    ((s.replyAt c).call ≠ .none → (s.replyAt c).generation.toNat < GENERATION_LIMIT)

/-- **Waits block.** A thread that waits in a call or a receive is blocked.

Established by the boot (`BootWaitsBlock`); preserved by each write entry,
the beginning of a wait blocking its thread and only the end of a wait
making a thread ready; read by the premise of the entries by a thread, whose
running thread therefore has no wait. Boot check: yes, on the thread
slots. -/
abbrev State.WaitsBlock (s : State) : Prop :=
  ∀ i < s.threadCapacity, ((s.waitAt i).kind = .call ∨ (s.waitAt i).kind = .receive) →
    (s.threadAt i).run = .blocked

/-- **Serving matches.** A thread serves only a delivered call whose server it
is, the bound thread of the endpoint of the call, and the server of every
delivered call serves it.

Established by the boot (`BootServingMatches`); preserved by each write
entry, the delivery setting both and each end of a delivered call clearing
both; read by `receive` (`ReplyPending`), by `reply`, which withdraws from
the replier, and by `drain_step`, which ends the call that the bound thread
serves. Boot check: yes, on the thread and endpoint slots. -/
abbrev State.ServingMatches (s : State) : Prop :=
  ∀ c < s.threadCapacity,
    (s.replyAt c).serving.all (fun d =>
      (s.replyAt d).call == .delivered && s.serverOf d == c) = true ∧
    ((s.replyAt c).call = .delivered → (s.replyAt (s.serverOf c)).serving = some c)

/-- **Loans follow calls.** A thread that has lent its context has a delivered
call, and lent it to the server of that call.

Established by the boot, where no thread has lent (`BootLoansFollowCalls`);
preserved by each write entry, the delivery making the loan and the
withdrawals of the composed layer ending it; read by the withdrawal at the
end of a delivered call, which starts at its server. Boot check: yes, on the
loans of the ledger and the thread slots. -/
abbrev State.LoansFollowCalls (s : State) : Prop :=
  ∀ c < s.threadCapacity,
    (s.ledger.lentAt c).all (fun r => (s.replyAt c).call == .delivered && s.serverOf c == r) =
      true

/-- **Acyclic.** The walk from every thread along the live calls and the bound
threads of their endpoints ends within the thread capacity steps, so the
calls form no cycle: the threads from which a walk steps are live and
distinct, at most the thread capacity, and its last step may reach a bound
thread that is not live, whose binding has gone stale.

Established by the boot, where no thread has a call (`BootAcyclic`);
preserved by each write entry, `call` adding an edge only after its check of
the cycle and the ends of calls removing edges; read by the check of the
cycle of `call`, whose walk from the bound thread reaches the caller, which
runs and has no call, within the thread capacity less one steps if it
reaches it at all, and by the bound of a chain of loans. Boot check: yes,
on the thread and endpoint slots, quadratic in the thread slots. -/
abbrev State.Acyclic (s : State) : Prop :=
  ∀ i < s.threadCapacity, s.walkEnds s.threadCapacity (s.threadRef i) = true

/-- Whether the entry `e` of the table of process slot `p` keeps the rule of
replies: a filled reply capability holds no right but REPLY, the rights that
its kind defines, so no lookup of a source finds it with GRANT and no
transfer copies or moves it; and a usable reply capability to the thread of
slot `c` at its generation has a badge at most the reply generation of `c`,
and one at that generation names a delivered call and lies in the table of
the owner of the server of that call, at the generation of that owner. -/
def State.replyHeld (s : State) (p : Nat) (e : Entry) : Bool :=
  let c := e.object.slot.toNat
  let x := s.replyAt c
  (!(e.kind == .reply && e.filled) ||
      Capabilities.Rights.holds (Capabilities.kindRights .reply) e.rights.toNat) &&
    (!(e.state == .usable && e.kind == .reply && e.object == s.threadRef c) ||
      e.badge.toNat ≤ x.generation.toNat &&
        (e.badge != x.generation ||
          x.call == .delivered && (s.ownerOf (s.serverOf c)).any fun o =>
            o.slot.toNat == p && o.generation == e.epoch))

/-- **Replies held.** Every entry of every table keeps the rule of replies
(`State.replyHeld`): a reply capability holds REPLY alone, so it is never the
source of a transfer, an old reply capability never completes a later call,
and the current one is the server's.

Established by the boot, where no entry is filled (`BootRepliesHeld`);
preserved by each write entry, the delivery installing the reply capability
with REPLY alone at the generation of the call, a transfer refusing a source
without GRANT, and every end of a delivered call raising the generation;
read by `reply`, whose check of the generation (`ReplyGone`) and whose
replier, the server, rest on it, and by the transfer of `call` and
`receive`, whose source is then never a reply capability. Boot check: yes,
on the tables and the thread slots. -/
abbrev State.RepliesHeld (s : State) : Prop :=
  ∀ p < s.caps.tables.length, ∀ e ∈ s.caps.tables.getD p [], s.replyHeld p e = true

/-- The functional invariants that the others read, the hypothesis of their
preservation by the write entries. Each is decidable; `decide` takes them
one at a time, since the instance of the conjunction of ten is not found
by default. -/
abbrev State.Holds (s : State) : Prop :=
  s.RootBooted ∧ s.OwnersDistinct ∧ s.QueuesLinked ∧ s.ReceiversWait ∧ s.CallsWait ∧
    s.WaitsBlock ∧ s.ServingMatches ∧ s.LoansFollowCalls ∧ s.Acyclic ∧ s.RepliesHeld

/-- **Transfers committed.** No entry of any table is reserved: the delivery
of a transfer commits the reservation that it makes in the write set that
makes it, and no reservation outlives that write set. On a well-formed
state the reference of a reservation names the slot that it reserves, a
table having at most $2^{16}$ slots (`State.WellFormed`).

Established by the boot, where every entry is empty
(`BootTransfersCommitted`); preserved by each write entry, the delivery
reserving and committing in one write set and no other entry reserving;
read by no other statement, so it is not part of `State.Holds`, and its
statements of preservation take it beside it. Boot check: yes, on the
tables. -/
abbrev State.TransfersCommitted (s : State) : Prop :=
  ∀ p < s.caps.tables.length, ∀ e ∈ s.caps.tables.getD p [], e.reserved = false

/-! ## The boot and the write entries -/

/-- The states after the boot: `ObjectTable::new`, `Tables::new`, `Ledger::new`,
the boot of the root by the composed layer of the budget ledger on the same
object table, and `State.init` with the capabilities state on the table that
holds the root's thread, the table of that layer. -/
def State.Boot (s : State) : Prop :=
  ∃ (caps : Objects.Capacities) (first : UInt64) (st : Objects.Storage) (t : ObjectTable)
    (n : Nat) (tables : List (List Entry)) (p : BudgetLedger.Parameters) (f now : UInt64)
    (l : BudgetLedger.Ledger) (i : UInt32) (c : BudgetLedger.Composed),
    ObjectTable.new caps first st = .ok t ∧ Capabilities.Tables.new caps n = .ok tables ∧
      BudgetLedger.Ledger.new p f now = .ok l ∧
      (BudgetLedger.Composed.init t l).bootRoot i now = .ok c ∧
      s = State.init (Capabilities.State.init c.state.table tables) c

/-- The seven write entries. -/
inductive WriteEntry where
  | initEndpoint
  | call
  | receive
  | reply
  | settle
  | replyDeleted
  | drainStep
  deriving DecidableEq, Repr

/-- The premise of an entry by the party `p`, which the dispatch of its system
call gives: the thread of `p` is live, the current thread and running, and
`p`'s process owns it. -/
def State.PartyRuns (s : State) (p : Party) : Prop :=
  s.liveThread p.thread = true ∧ s.dispatch.map (·.thread) = some p.thread.slot.toNat ∧
    (s.threadAt p.thread.slot.toNat).run = .running ∧
    s.ownerOf p.thread.slot.toNat = some p.process

/-- The premise of `init_endpoint`, which the creation of the endpoint gives:
no thread has a call or a receive on the endpoint slot. -/
def State.EndpointUnused (s : State) (i : Nat) : Prop :=
  ∀ c < s.threadCapacity, s.waitsOn c i = true →
    (s.replyAt c).call = .none ∧ (s.waitAt c).kind ≠ .receive

/-- A successful call of a write entry from `s` to `s'`, with any arguments and
any value of `served`, with the premises that its composer checks. -/
def State.Step : WriteEntry → State → State → Prop
  | .initEndpoint, s, s' =>
    ∃ ep t, s.EndpointUnused ep.slot.toNat ∧ s.initEndpoint ep t = .ok s'
  | .call, s, s' =>
    ∃ p hd w d x sv now r, s.PartyRuns p ∧ s.call p hd w d x sv now = .ok (s', r)
  | .receive, s, s' =>
    ∃ p hd d rs ts sv now r, s.PartyRuns p ∧ s.receive p hd d rs ts sv now = .ok (s', r)
  | .reply, s, s' => ∃ p hd w now r, s.PartyRuns p ∧ s.reply p hd w now = .ok (s', r)
  | .settle, s, s' => ∃ t o now r, s.settle t o now = .ok (s', r)
  | .replyDeleted, s, s' => ∃ c g now r, s.replyDeleted c g now = .ok (s', r)
  | .drainStep, s, s' => ∃ ep now r, s.drainStep ep now = .ok (s', r)

end Krepi.Spec.Ipc

namespace Krepi.SpecProperties.Ipc

open Krepi.Spec
open Krepi.Spec.Ipc

/-! ## Establishment

The state after the boot establishes the invariants: the structural one,
and each functional invariant in a statement of its own. -/

/-- After the boot the state is well-formed.
Feature: `krepi.kernel.ipc`. -/
def BootWellFormed : Prop := ∀ s : State, s.Boot → s.WellFormed

/-- After the boot the root of the ledger is booted.
Feature: `krepi.kernel.ipc`. -/
def BootRootBooted : Prop := ∀ s : State, s.Boot → s.RootBooted

/-- After the boot no thread slot holds a thread of a process, the root's
thread being of the kernel domain, so the owners are distinct.
Feature: `krepi.kernel.ipc`. -/
def BootOwnersDistinct : Prop := ∀ s : State, s.Boot → s.OwnersDistinct

/-- After the boot every queue is empty and no thread has a call.
Feature: `krepi.kernel.ipc`. -/
def BootQueuesLinked : Prop := ∀ s : State, s.Boot → s.QueuesLinked

/-- After the boot no endpoint has a receiver and no thread waits.
Feature: `krepi.kernel.ipc`. -/
def BootReceiversWait : Prop := ∀ s : State, s.Boot → s.ReceiversWait

/-- After the boot no thread has a call or a wait.
Feature: `krepi.kernel.ipc`. -/
def BootCallsWait : Prop := ∀ s : State, s.Boot → s.CallsWait

/-- After the boot no thread waits.
Feature: `krepi.kernel.ipc`. -/
def BootWaitsBlock : Prop := ∀ s : State, s.Boot → s.WaitsBlock

/-- After the boot no thread serves a call or has one.
Feature: `krepi.kernel.ipc`. -/
def BootServingMatches : Prop := ∀ s : State, s.Boot → s.ServingMatches

/-- After the boot no thread has lent its context.
Feature: `krepi.kernel.ipc`. -/
def BootLoansFollowCalls : Prop := ∀ s : State, s.Boot → s.LoansFollowCalls

/-- After the boot no thread has a call, so every walk ends at once.
Feature: `krepi.kernel.ipc`. -/
def BootAcyclic : Prop := ∀ s : State, s.Boot → s.Acyclic

/-- After the boot no entry is filled.
Feature: `krepi.kernel.ipc`. -/
def BootRepliesHeld : Prop := ∀ s : State, s.Boot → s.RepliesHeld

/-- After the boot no entry is reserved.
Feature: `krepi.kernel.ipc`. -/
def BootTransfersCommitted : Prop := ∀ s : State, s.Boot → s.TransfersCommitted

/-! ## The write entries

For each write entry, one statement that it keeps the state well-formed,
and one statement for each functional invariant that it keeps it, each on a
well-formed state where all of them hold, from a call with the premises
that its composer checks (`State.Step`). The structural statement takes the
functional invariants too: the end of a delivered call raises the reply
generation, which stays at least 1 only below $2^{64} - 1$ (`CallsWait`).
The statement of `State.TransfersCommitted` takes it beside `State.Holds`. -/

/-- `init_endpoint` keeps the state well-formed.
Feature: `krepi.kernel.ipc`. -/
def InitEndpointWellFormed : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .initEndpoint s s' → s'.WellFormed

/-- `init_endpoint` keeps the root of the ledger booted.
Feature: `krepi.kernel.ipc`. -/
def InitEndpointRootBooted : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .initEndpoint s s' → s'.RootBooted

/-- `init_endpoint` keeps the owners of the threads distinct.
Feature: `krepi.kernel.ipc`. -/
def InitEndpointOwnersDistinct : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .initEndpoint s s' → s'.OwnersDistinct

/-- `init_endpoint` keeps the queues linked.
Feature: `krepi.kernel.ipc`. -/
def InitEndpointQueuesLinked : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .initEndpoint s s' → s'.QueuesLinked

/-- `init_endpoint` keeps every receiver waiting in its receive.
Feature: `krepi.kernel.ipc`. -/
def InitEndpointReceiversWait : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .initEndpoint s s' → s'.ReceiversWait

/-- `init_endpoint` keeps every live call with its wait.
Feature: `krepi.kernel.ipc`. -/
def InitEndpointCallsWait : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .initEndpoint s s' → s'.CallsWait

/-- `init_endpoint` keeps every waiting thread blocked.
Feature: `krepi.kernel.ipc`. -/
def InitEndpointWaitsBlock : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .initEndpoint s s' → s'.WaitsBlock

/-- `init_endpoint` keeps the served calls matching their servers.
Feature: `krepi.kernel.ipc`. -/
def InitEndpointServingMatches : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .initEndpoint s s' → s'.ServingMatches

/-- `init_endpoint` keeps every loan along a delivered call.
Feature: `krepi.kernel.ipc`. -/
def InitEndpointLoansFollowCalls : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .initEndpoint s s' → s'.LoansFollowCalls

/-- `init_endpoint` keeps the calls without a cycle.
Feature: `krepi.kernel.ipc`. -/
def InitEndpointAcyclic : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .initEndpoint s s' → s'.Acyclic

/-- `init_endpoint` keeps the reply capabilities matching their calls.
Feature: `krepi.kernel.ipc`. -/
def InitEndpointRepliesHeld : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .initEndpoint s s' → s'.RepliesHeld

/-- `init_endpoint` keeps every transfer committed.
Feature: `krepi.kernel.ipc`. -/
def InitEndpointTransfersCommitted : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → s.TransfersCommitted →
    State.Step .initEndpoint s s' → s'.TransfersCommitted

/-- `call` keeps the state well-formed.
Feature: `krepi.kernel.ipc`. -/
def CallWellFormed : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .call s s' → s'.WellFormed

/-- `call` keeps the root of the ledger booted.
Feature: `krepi.kernel.ipc`. -/
def CallRootBooted : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .call s s' → s'.RootBooted

/-- `call` keeps the owners of the threads distinct.
Feature: `krepi.kernel.ipc`. -/
def CallOwnersDistinct : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .call s s' → s'.OwnersDistinct

/-- `call` keeps the queues linked.
Feature: `krepi.kernel.ipc`. -/
def CallQueuesLinked : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .call s s' → s'.QueuesLinked

/-- `call` keeps every receiver waiting in its receive.
Feature: `krepi.kernel.ipc`. -/
def CallReceiversWait : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .call s s' → s'.ReceiversWait

/-- `call` keeps every live call with its wait.
Feature: `krepi.kernel.ipc`. -/
def CallCallsWait : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .call s s' → s'.CallsWait

/-- `call` keeps every waiting thread blocked.
Feature: `krepi.kernel.ipc`. -/
def CallWaitsBlock : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .call s s' → s'.WaitsBlock

/-- `call` keeps the served calls matching their servers.
Feature: `krepi.kernel.ipc`. -/
def CallServingMatches : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .call s s' → s'.ServingMatches

/-- `call` keeps every loan along a delivered call.
Feature: `krepi.kernel.ipc`. -/
def CallLoansFollowCalls : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .call s s' → s'.LoansFollowCalls

/-- `call` keeps the calls without a cycle.
Feature: `krepi.kernel.ipc`. -/
def CallAcyclic : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .call s s' → s'.Acyclic

/-- `call` keeps the reply capabilities matching their calls.
Feature: `krepi.kernel.ipc`. -/
def CallRepliesHeld : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .call s s' → s'.RepliesHeld

/-- `call` keeps every transfer committed.
Feature: `krepi.kernel.ipc`. -/
def CallTransfersCommitted : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → s.TransfersCommitted →
    State.Step .call s s' → s'.TransfersCommitted

/-- `receive` keeps the state well-formed.
Feature: `krepi.kernel.ipc`. -/
def ReceiveWellFormed : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .receive s s' → s'.WellFormed

/-- `receive` keeps the root of the ledger booted.
Feature: `krepi.kernel.ipc`. -/
def ReceiveRootBooted : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .receive s s' → s'.RootBooted

/-- `receive` keeps the owners of the threads distinct.
Feature: `krepi.kernel.ipc`. -/
def ReceiveOwnersDistinct : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .receive s s' → s'.OwnersDistinct

/-- `receive` keeps the queues linked.
Feature: `krepi.kernel.ipc`. -/
def ReceiveQueuesLinked : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .receive s s' → s'.QueuesLinked

/-- `receive` keeps every receiver waiting in its receive.
Feature: `krepi.kernel.ipc`. -/
def ReceiveReceiversWait : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .receive s s' → s'.ReceiversWait

/-- `receive` keeps every live call with its wait.
Feature: `krepi.kernel.ipc`. -/
def ReceiveCallsWait : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .receive s s' → s'.CallsWait

/-- `receive` keeps every waiting thread blocked.
Feature: `krepi.kernel.ipc`. -/
def ReceiveWaitsBlock : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .receive s s' → s'.WaitsBlock

/-- `receive` keeps the served calls matching their servers.
Feature: `krepi.kernel.ipc`. -/
def ReceiveServingMatches : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .receive s s' → s'.ServingMatches

/-- `receive` keeps every loan along a delivered call.
Feature: `krepi.kernel.ipc`. -/
def ReceiveLoansFollowCalls : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .receive s s' → s'.LoansFollowCalls

/-- `receive` keeps the calls without a cycle.
Feature: `krepi.kernel.ipc`. -/
def ReceiveAcyclic : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .receive s s' → s'.Acyclic

/-- `receive` keeps the reply capabilities matching their calls.
Feature: `krepi.kernel.ipc`. -/
def ReceiveRepliesHeld : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .receive s s' → s'.RepliesHeld

/-- `receive` keeps every transfer committed.
Feature: `krepi.kernel.ipc`. -/
def ReceiveTransfersCommitted : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → s.TransfersCommitted →
    State.Step .receive s s' → s'.TransfersCommitted

/-- `reply` keeps the state well-formed.
Feature: `krepi.kernel.ipc`. -/
def ReplyWellFormed : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .reply s s' → s'.WellFormed

/-- `reply` keeps the root of the ledger booted.
Feature: `krepi.kernel.ipc`. -/
def ReplyRootBooted : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .reply s s' → s'.RootBooted

/-- `reply` keeps the owners of the threads distinct.
Feature: `krepi.kernel.ipc`. -/
def ReplyOwnersDistinct : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .reply s s' → s'.OwnersDistinct

/-- `reply` keeps the queues linked.
Feature: `krepi.kernel.ipc`. -/
def ReplyQueuesLinked : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .reply s s' → s'.QueuesLinked

/-- `reply` keeps every receiver waiting in its receive.
Feature: `krepi.kernel.ipc`. -/
def ReplyReceiversWait : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .reply s s' → s'.ReceiversWait

/-- `reply` keeps every live call with its wait.
Feature: `krepi.kernel.ipc`. -/
def ReplyCallsWait : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .reply s s' → s'.CallsWait

/-- `reply` keeps every waiting thread blocked.
Feature: `krepi.kernel.ipc`. -/
def ReplyWaitsBlock : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .reply s s' → s'.WaitsBlock

/-- `reply` keeps the served calls matching their servers.
Feature: `krepi.kernel.ipc`. -/
def ReplyServingMatches : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .reply s s' → s'.ServingMatches

/-- `reply` keeps every loan along a delivered call.
Feature: `krepi.kernel.ipc`. -/
def ReplyLoansFollowCalls : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .reply s s' → s'.LoansFollowCalls

/-- `reply` keeps the calls without a cycle.
Feature: `krepi.kernel.ipc`. -/
def ReplyAcyclic : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .reply s s' → s'.Acyclic

/-- `reply` keeps the reply capabilities matching their calls.
Feature: `krepi.kernel.ipc`. -/
def ReplyRepliesHeld : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .reply s s' → s'.RepliesHeld

/-- `reply` keeps every transfer committed.
Feature: `krepi.kernel.ipc`. -/
def ReplyTransfersCommitted : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → s.TransfersCommitted →
    State.Step .reply s s' → s'.TransfersCommitted

/-- `settle` keeps the state well-formed.
Feature: `krepi.kernel.ipc`. -/
def SettleWellFormed : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .settle s s' → s'.WellFormed

/-- `settle` keeps the root of the ledger booted.
Feature: `krepi.kernel.ipc`. -/
def SettleRootBooted : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .settle s s' → s'.RootBooted

/-- `settle` keeps the owners of the threads distinct.
Feature: `krepi.kernel.ipc`. -/
def SettleOwnersDistinct : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .settle s s' → s'.OwnersDistinct

/-- `settle` keeps the queues linked.
Feature: `krepi.kernel.ipc`. -/
def SettleQueuesLinked : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .settle s s' → s'.QueuesLinked

/-- `settle` keeps every receiver waiting in its receive.
Feature: `krepi.kernel.ipc`. -/
def SettleReceiversWait : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .settle s s' → s'.ReceiversWait

/-- `settle` keeps every live call with its wait.
Feature: `krepi.kernel.ipc`. -/
def SettleCallsWait : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .settle s s' → s'.CallsWait

/-- `settle` keeps every waiting thread blocked.
Feature: `krepi.kernel.ipc`. -/
def SettleWaitsBlock : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .settle s s' → s'.WaitsBlock

/-- `settle` keeps the served calls matching their servers.
Feature: `krepi.kernel.ipc`. -/
def SettleServingMatches : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .settle s s' → s'.ServingMatches

/-- `settle` keeps every loan along a delivered call.
Feature: `krepi.kernel.ipc`. -/
def SettleLoansFollowCalls : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .settle s s' → s'.LoansFollowCalls

/-- `settle` keeps the calls without a cycle.
Feature: `krepi.kernel.ipc`. -/
def SettleAcyclic : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .settle s s' → s'.Acyclic

/-- `settle` keeps the reply capabilities matching their calls.
Feature: `krepi.kernel.ipc`. -/
def SettleRepliesHeld : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .settle s s' → s'.RepliesHeld

/-- `settle` keeps every transfer committed.
Feature: `krepi.kernel.ipc`. -/
def SettleTransfersCommitted : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → s.TransfersCommitted →
    State.Step .settle s s' → s'.TransfersCommitted

/-- `reply_deleted` keeps the state well-formed.
Feature: `krepi.kernel.ipc`. -/
def ReplyDeletedWellFormed : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .replyDeleted s s' → s'.WellFormed

/-- `reply_deleted` keeps the root of the ledger booted.
Feature: `krepi.kernel.ipc`. -/
def ReplyDeletedRootBooted : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .replyDeleted s s' → s'.RootBooted

/-- `reply_deleted` keeps the owners of the threads distinct.
Feature: `krepi.kernel.ipc`. -/
def ReplyDeletedOwnersDistinct : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .replyDeleted s s' → s'.OwnersDistinct

/-- `reply_deleted` keeps the queues linked.
Feature: `krepi.kernel.ipc`. -/
def ReplyDeletedQueuesLinked : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .replyDeleted s s' → s'.QueuesLinked

/-- `reply_deleted` keeps every receiver waiting in its receive.
Feature: `krepi.kernel.ipc`. -/
def ReplyDeletedReceiversWait : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .replyDeleted s s' → s'.ReceiversWait

/-- `reply_deleted` keeps every live call with its wait.
Feature: `krepi.kernel.ipc`. -/
def ReplyDeletedCallsWait : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .replyDeleted s s' → s'.CallsWait

/-- `reply_deleted` keeps every waiting thread blocked.
Feature: `krepi.kernel.ipc`. -/
def ReplyDeletedWaitsBlock : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .replyDeleted s s' → s'.WaitsBlock

/-- `reply_deleted` keeps the served calls matching their servers.
Feature: `krepi.kernel.ipc`. -/
def ReplyDeletedServingMatches : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .replyDeleted s s' → s'.ServingMatches

/-- `reply_deleted` keeps every loan along a delivered call.
Feature: `krepi.kernel.ipc`. -/
def ReplyDeletedLoansFollowCalls : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .replyDeleted s s' → s'.LoansFollowCalls

/-- `reply_deleted` keeps the calls without a cycle.
Feature: `krepi.kernel.ipc`. -/
def ReplyDeletedAcyclic : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .replyDeleted s s' → s'.Acyclic

/-- `reply_deleted` keeps the reply capabilities matching their calls.
Feature: `krepi.kernel.ipc`. -/
def ReplyDeletedRepliesHeld : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .replyDeleted s s' → s'.RepliesHeld

/-- `reply_deleted` keeps every transfer committed.
Feature: `krepi.kernel.ipc`. -/
def ReplyDeletedTransfersCommitted : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → s.TransfersCommitted →
    State.Step .replyDeleted s s' → s'.TransfersCommitted

/-- `drain_step` keeps the state well-formed.
Feature: `krepi.kernel.ipc`. -/
def DrainStepWellFormed : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .drainStep s s' → s'.WellFormed

/-- `drain_step` keeps the root of the ledger booted.
Feature: `krepi.kernel.ipc`. -/
def DrainStepRootBooted : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .drainStep s s' → s'.RootBooted

/-- `drain_step` keeps the owners of the threads distinct.
Feature: `krepi.kernel.ipc`. -/
def DrainStepOwnersDistinct : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .drainStep s s' → s'.OwnersDistinct

/-- `drain_step` keeps the queues linked.
Feature: `krepi.kernel.ipc`. -/
def DrainStepQueuesLinked : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .drainStep s s' → s'.QueuesLinked

/-- `drain_step` keeps every receiver waiting in its receive.
Feature: `krepi.kernel.ipc`. -/
def DrainStepReceiversWait : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .drainStep s s' → s'.ReceiversWait

/-- `drain_step` keeps every live call with its wait.
Feature: `krepi.kernel.ipc`. -/
def DrainStepCallsWait : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .drainStep s s' → s'.CallsWait

/-- `drain_step` keeps every waiting thread blocked.
Feature: `krepi.kernel.ipc`. -/
def DrainStepWaitsBlock : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .drainStep s s' → s'.WaitsBlock

/-- `drain_step` keeps the served calls matching their servers.
Feature: `krepi.kernel.ipc`. -/
def DrainStepServingMatches : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .drainStep s s' → s'.ServingMatches

/-- `drain_step` keeps every loan along a delivered call.
Feature: `krepi.kernel.ipc`. -/
def DrainStepLoansFollowCalls : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .drainStep s s' → s'.LoansFollowCalls

/-- `drain_step` keeps the calls without a cycle.
Feature: `krepi.kernel.ipc`. -/
def DrainStepAcyclic : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .drainStep s s' → s'.Acyclic

/-- `drain_step` keeps the reply capabilities matching their calls.
Feature: `krepi.kernel.ipc`. -/
def DrainStepRepliesHeld : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .drainStep s s' → s'.RepliesHeld

/-- `drain_step` keeps every transfer committed.
Feature: `krepi.kernel.ipc`. -/
def DrainStepTransfersCommitted : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → s.TransfersCommitted →
    State.Step .drainStep s s' → s'.TransfersCommitted

/-! ## The composed layer

For each write entry, one statement that the transaction projects to a
finite sequence of steps `deliver`, `finish` and `account` of the composed
layer of the budget-ledger component, none included, on a well-formed
state where the invariants hold, whose root is booted so that the layer
enables those steps; one that such a projection keeps the state of that
layer reachable; and one that the state after the boot projects to a
reachable state of that layer, so that the two give a reachable state of
that layer for every state that the write entries reach from the boot. -/

/-- `init_endpoint` projects to steps of the composed layer of the budget ledger.
Feature: `krepi.kernel.ipc`. -/
def InitEndpointProjects : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .initEndpoint s s' → Projects s s'

/-- `call` projects to steps of the composed layer of the budget ledger.
Feature: `krepi.kernel.ipc`. -/
def CallProjects : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .call s s' → Projects s s'

/-- `receive` projects to steps of the composed layer of the budget ledger.
Feature: `krepi.kernel.ipc`. -/
def ReceiveProjects : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .receive s s' → Projects s s'

/-- `reply` projects to steps of the composed layer of the budget ledger.
Feature: `krepi.kernel.ipc`. -/
def ReplyProjects : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .reply s s' → Projects s s'

/-- `settle` projects to steps of the composed layer of the budget ledger.
Feature: `krepi.kernel.ipc`. -/
def SettleProjects : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .settle s s' → Projects s s'

/-- `reply_deleted` projects to steps of the composed layer of the budget ledger.
Feature: `krepi.kernel.ipc`. -/
def ReplyDeletedProjects : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .replyDeleted s s' → Projects s s'

/-- `drain_step` projects to steps of the composed layer of the budget ledger.
Feature: `krepi.kernel.ipc`. -/
def DrainStepProjects : Prop :=
  ∀ s s' : State, s.WellFormed → s.Holds → State.Step .drainStep s s' → Projects s s'

/-- A projection keeps the state of the composed layer of the budget ledger
reachable: each of its steps is a transition of that layer.
Feature: `krepi.kernel.ipc`. -/
def ProjectsReachable : Prop :=
  ∀ s s' : State, Projects s s' → BudgetLedger.Composed.Reachable s.ledger →
    BudgetLedger.Composed.Reachable s'.ledger

/-- After the boot the state of the composed layer of the budget ledger is
reachable: the layer after `ObjectTable::new` and `Ledger::new` and its step
that boots the root.
Feature: `krepi.kernel.ipc`. -/
def BootLedgerReachable : Prop :=
  ∀ s : State, s.Boot → BudgetLedger.Composed.Reachable s.ledger

end Krepi.SpecProperties.Ipc
