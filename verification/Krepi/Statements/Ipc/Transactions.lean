module

public import Krepi.Statements.Ipc.Receive
public import Krepi.Statements.Ipc.Ends
public import Krepi.Statements.Ipc.Finish
public import Krepi.SpecProperties.Ipc.Composition

/-!
# IPC: one transaction

The words of the composition statements of `ipc` (`Krepi.Statements.Ipc.Composition`):
what a transaction is, between which states it runs, what its composer has to give,
and how the wait and the saved context of a thread compare before and after it. The
module holds definitions alone.

**A transaction** is one of the six write entries of `ipc` other than `init_endpoint`,
`Op`, with its arguments, followed by `IpcCopies::finish` (`transact`): the two
functions as they are generated, the second on what the first returns. The composer
has two choices beside the arguments. `keep` is false when it abandons an entry that
succeeded, for a failure of its own; and `point` arms the fault-injection point of the
commit. `init_endpoint` is left out, since it runs in the write set in which the
creation occupies the slot of the endpoint.

**Between two transactions** the values of the code stand for a state, are at rest,
and the state is sound over the processes of the threads (`Rests`). This is what each
composition statement takes and gives back, so that it applies to the next transaction
again.

**What the composer gives** each time is `Given`, by cases on the entry. It is what the
refinement statement of that entry takes and `Rests` does not give, and two things
more: that the process of the party is that of its thread, without which a thread
could reply through the table of another; and for every entry the bounds that `finish`
needs. No case takes a premise of another entry: after a revocation has marked its
target, `TransfersKept` may be false until the last wait through the subtree has been
settled, and `settle` does not take it.

**What is left out.** A write set with items of other components is no transaction here:
`Rests` asks for an empty buffer. In the contracts three uses of the entries never have
a write set of their own: `settle` with `Cancelled`, of a kill; `drain_step`, of a
destruction; and `reply_deleted`, with the close of a reply capability or a step of a
teardown. `Finish` and the statements of these three entries take a buffer that holds
items. The backward functions of the object table, which tell what its storage holds
once the borrow of it ends, are dropped by `transact`: `Finish` and the statements of
the entries say that each writes it in place.
-/

@[expose] public section

open Aeneas Aeneas.Std
open KrepiGen.Ipc
open Krepi.Spec
open Krepi.Spec.Ipc
open Krepi.Spec.Objects (ObjectRef)
open Krepi.Statements.Ipc.Objects (refOf)
open Krepi.Statements.Ipc.Caps (entryRefOf)

namespace Krepi.Statements.Ipc

/-! ## The transaction -/

/-- The values that a composer lends to a transaction: the records of this module and
of the waits, the capability tables, the scheduler record and the ledger, each with
its copies; the object table; the buffer; the audit counters; and the saved contexts,
by the numbers of the thread slots. -/
structure Values where
  I : ipc.Ipc
  c : ipc.IpcCopies
  w : waits.Waits
  wc : waits.WaitCopies
  T : capabilities.Tables
  q : scheduler.RunQueues
  l : ledger.Ledger
  t : objects.ObjectTable
  ws : objects.WriteSet
  audit : objects.Audit
  contexts : Slice context.Context

/-- The constants that a composer passes: the bounds of the EL0 window and the codes
of the outcomes for `x0`. -/
structure Env where
  bounds : context.Bounds
  codes : ipc.Codes

/-- An entry with the arguments of its generated function beside the values. -/
inductive Op where
  | call (caller : ipc.Party) (endpoint : U64) (message : Std.Array U64 2#usize)
      (deadline : U64) (transfer : Option ipc.Transfer) (served : Bool) (now : U64)
  | receive (receiver : ipc.Party) (endpoint deadline replySlot transferSlot : U64)
      (served : Bool) (now : U64)
  | reply (replier : ipc.Party) (handle : U64) (message : Std.Array U64 2#usize) (now : U64)
  | settle (thread : objects.ObjectRef) (outcome : ipc.SettleOutcome) (now : U64)
  | replyDeleted (caller : objects.ObjectRef) (generation now : U64)
  | drainStep (endpoint : objects.ObjectRef) (now : U64)

/-- What an entry answers its composer: that of `call`, `receive` and `reply`, that of
`settle` and `reply_deleted`, or that of `drain_step`. -/
inductive Answer where
  | returned (r : core.result.Result ipc.Returned ipc.IpcError)
  | settled (r : core.result.Result ipc.SettleResult ipc.IpcError)
  | drained (r : core.result.Result ipc.DrainResult ipc.IpcError)

/-- Whether the entry succeeded. -/
def Answer.passed : Answer → Bool
  | .returned (.Ok _) | .settled (.Ok _) | .drained (.Ok _) => true
  | .returned (.Err _) | .settled (.Err _) | .drained (.Err _) => false

/-- The generated function of the entry on the values `x`: its answer and the values
that it leaves. All but `receive` borrow the records of this module and of the waits,
and return the others alone. -/
def Op.enter (o : Op) (env : Env) (x : Values) : Result (Answer × Values) :=
  match o with
  | .call caller endpoint message deadline transfer served now => do
    let (r, c, wc, T, q, l, t, _, ws) ← ipc.call x.I x.c x.w x.wc x.T x.q x.l x.t x.ws
      caller endpoint message deadline transfer served now
    .ok (.returned r, { x with c, wc, T, q, l, t, ws })
  | .receive receiver endpoint deadline replySlot transferSlot served now => do
    let (r, I, c, w, wc, T, q, l, t, _, ws, audit, contexts) ← ipc.receive x.I x.c x.w x.wc
      x.T x.q x.l x.t x.ws x.audit x.contexts env.bounds env.codes receiver endpoint deadline
      replySlot transferSlot served now
    .ok (.returned r, { I, c, w, wc, T, q, l, t, ws, audit, contexts })
  | .reply replier handle message now => do
    let (r, c, wc, T, q, l, t, _, ws) ← ipc.reply x.I x.c x.w x.wc x.T x.q x.l x.t x.ws
      replier handle message now
    .ok (.returned r, { x with c, wc, T, q, l, t, ws })
  | .settle thread outcome now => do
    let (r, c, wc, q, l, t, _, ws) ← ipc.settle x.I x.c x.w x.wc x.q x.l x.t x.ws
      thread outcome now
    .ok (.settled r, { x with c, wc, q, l, t, ws })
  | .replyDeleted caller generation now => do
    let (r, c, wc, q, l, t, _, ws) ← ipc.reply_deleted x.I x.c x.w x.wc x.q x.l x.t x.ws
      caller generation now
    .ok (.settled r, { x with c, wc, q, l, t, ws })
  | .drainStep endpoint now => do
    let (r, c, wc, q, l, t, _, ws) ← ipc.drain_step x.I x.c x.w x.wc x.q x.l x.t x.ws
      endpoint now
    .ok (.drained r, { x with c, wc, q, l, t, ws })

/-- One transaction: the generated function of the entry `o` on the values `x`, and
the generated `finish` on the values that it leaves, whose argument `passed` is that
the entry succeeded and the composer keeps it. It gives the answer of the entry;
whether the transaction is **done**, that the entry succeeded, the composer kept it and
`finish` gave no error; and the values after it. An entry that succeeds and changes
nothing, as a call that ends at once, is done on the same terms. -/
def transact (o : Op) (env : Env) (keep : Bool) (point : objects.FaultPoint) (x : Values) :
    Result (Answer × Bool × Values) := do
  let (a, y) ← o.enter env x
  let passed := a.passed && keep
  let (r, c, I, w, wc, T, q, l, t, _, ws, audit, contexts) ←
    ipc.transaction.IpcCopies.finish y.c y.I y.w y.wc y.T y.q y.l y.t y.ws y.audit y.contexts
      env.bounds env.codes passed point
  let written := match r with
    | .Ok _ => true
    | .Err _ => false
  .ok (a, passed && written, { I, c, w, wc, T, q, l, t, ws, audit, contexts })

/-! ## The state before and after -/

/-- The values `x` stand for the state `s` between two transactions: the relations hold
with an empty buffer, the buffer and every table of copies are empty, and `s` is sound
over the processes `own` of the threads. The relations do not read the saved contexts,
nor the results that `s` holds. That the thread of a wait is live is not in
`State.Sound`; the relation gives it, since it reads the record of a slot without a
live thread as that of a new one. -/
def Rests (own : Homes) (x : Values) (s : State) : Prop :=
  StateRepr x.I x.c x.w x.wc x.q x.l x.t x.ws .empty s ∧
    Caps.StateRepr x.T x.t x.ws .empty s.caps ∧ AtRest x.c x.wc x.T x.q x.l x.ws ∧ s.Sound own

/-- The state that the function of the specification for the entry gives from `s`, or
its error. -/
def Op.next (s : State) : Op → Except IpcError State
  | .call caller endpoint message deadline transfer served now =>
    (s.call (partyOf caller) (word64 endpoint) (wordsOf message) (word64 deadline)
      (transfer.map transferArgOf) served (word64 now)).map (·.1)
  | .receive receiver endpoint deadline replySlot transferSlot served now =>
    (s.receive (partyOf receiver) (word64 endpoint) (word64 deadline) (word64 replySlot)
      (word64 transferSlot) served (word64 now)).map (·.1)
  | .reply replier handle message now =>
    (s.reply (partyOf replier) (word64 handle) (wordsOf message) (word64 now)).map (·.1)
  | .settle thread outcome now =>
    (s.settle (refOf thread) (outcomeOf outcome) (word64 now)).map (·.1)
  | .replyDeleted caller generation now =>
    (s.replyDeleted (refOf caller) (word64 generation) (word64 now)).map (·.1)
  | .drainStep endpoint now => (s.drainStep (refOf endpoint) (word64 now)).map (·.1)

/-- The state that the entry leaves when its result is not written back: for a receive
that after the calls that it refused, each written back in a write set of its own
(`State.left`), and otherwise `s`. -/
def Op.left (s : State) : Op → State
  | .receive receiver endpoint deadline replySlot transferSlot served now =>
    s.left (partyOf receiver) (word64 endpoint) (word64 deadline) (word64 replySlot)
      (word64 transferSlot) served (word64 now)
  | .call .. | .reply .. | .settle .. | .replyDeleted .. | .drainStep .. => s

/-- Whether a transaction from `s` is `done`, and the state `s'` after it. Where the
specification succeeds, the transaction is done exactly when the composer keeps it and
the point is not armed, and leaves the state of the specification; otherwise it leaves
that of `Op.left`. Where the specification gives an error it is not done and leaves
`s`. -/
def After (o : Op) (keep : Bool) (point : objects.FaultPoint) (s : State) (done : Bool)
    (s' : State) : Prop :=
  match o.next s with
  | .ok next =>
    if keep && !point.armed then done = true ∧ s' = next else done = false ∧ s' = o.left s
  | .error _ => done = false ∧ s' = s

/-! ## What the composer gives -/

/-- The time that the composer passes. -/
def Op.now : Op → U64
  | .call _ _ _ _ _ _ now | .receive _ _ _ _ _ _ now | .reply _ _ _ now | .settle _ _ now
  | .replyDeleted _ _ now | .drainStep _ now => now

/-- What the composer gives for the entry `o` on values `x` that stand for `s`, beside
`Rests`. Every entry takes the bounds of the EL0 window well formed, which their
constructor gives; a live owner of the dispatch, which the scheduler keeps; and the
times (`Times`), from the clock, the boot of the ledger and the scheduler. Then, by
cases:

- `call`: its party runs and passes its own process, and is not paused, which the
  dispatch of the system call gives; the receiver of the endpoint, if any, can take the
  call (`ReceiverReady`), asked only once the lookups of the call have succeeded: its
  receive has checked the two slots, and nothing fills them while its process, which has
  one thread, waits; and the bound threads that wait on their wait sets are live and
  linked (`SetWaiterBound`, `WaitSetsLinked`), which the dispatch, by `check_receiver`,
  the waits component and the end of a thread keep;
- `receive`: its party as for `call`; the transfers of the queued calls as the calls
  left them (`TransfersKept`), which may be false between the mark of a revocation and
  the last settlement of a wait through its subtree, when no thread runs; and room in
  the quota of its process for the call that it takes, asked only once its checks have
  passed, and of every call in the queue;
- `reply`: its party runs and passes its own process;
- `settle`, `reply_deleted` and `drain_step`: a running thread is that of the dispatch,
  which the scheduler keeps.

Each condition is on the state before the transaction. No theorem gives any of them
from one transaction to the next. -/
def Given (own : Homes) (o : Op) (env : Env) (x : Values) (s : State) : Prop :=
  BoundsWellFormed env.bounds ∧ DispatchOwnerLive s ∧ Times s o.now.val ∧
    match o with
    | .call caller endpoint _ _ transfer _ _ =>
      let p := partyOf caller
      let t := transfer.map transferArgOf
      s.PartyRunsIn own p ∧ NoPause s p.thread.slot.toNat ∧
        (∀ f src, s.lookupCall p (word64 endpoint) t = .ok (f, src) →
          ReceiverReady s f.object.slot.toNat t.isSome) ∧
        SetWaiterBound s ∧ WaitSetsLinked x.I x.c x.w x.wc s
    | .receive receiver endpoint _ replySlot transferSlot _ _ =>
      let p := partyOf receiver
      s.PartyRunsIn own p ∧ NoPause s p.thread.slot.toNat ∧ TransfersKept s ∧
        ∀ f, s.receiveChecks p (word64 endpoint) (word64 replySlot) (word64 transferSlot) = .ok f →
          ∀ j ∈ s.queue f.object.slot.toNat,
            QuotaRoom s.caps p.process (if (s.replyAt j).transfer.isSome then 2 else 1)
    | .reply replier _ _ _ => s.PartyRunsIn own (partyOf replier)
    | .settle .. | .replyDeleted .. | .drainStep .. => RunningIsCurrent s

/-! ## The wait and the saved context of a thread -/

/-- The **ticket** of thread slot `i`: the reference of its thread, the kind of its wait
and the generation of the last wait that it began. Two states with one ticket hold the
same wait of the same thread, or both none. The rest of the record is no part of it: a
delivery takes the source of a transfer out of the entries of the caller, and the end
of a queued call changes the links of its neighbours. -/
def ticket (s : State) (i : Nat) : ObjectRef × WaitKind × UInt64 :=
  (s.threadRef i, (s.waitAt i).kind, (s.waitAt i).generation)

/-- The saved context of thread slot `i` after the outcome `o` has been written into it:
what `Completion::write` gives on the one before, for the present thread of the slot
of `s`, in the form of six registers and with the code of the outcome (`codeFor`).
When the context refuses the write, that is the context as it was. A slot at or beyond
the number of the contexts has none, and nothing is stated of it. That a saved context
holds results, below and in the composition statements, is meant so. -/
def Handed (env : Env) (x x' : Values) (s : State) (i : Nat) (o : waits.Outcome) : Prop :=
  ∀ y, x.contexts.val[i]? = some y → ∃ thread y', refOf thread = s.threadRef i ∧
    waits.records.Completion.write ⟨thread, o, .Six⟩ y env.bounds (codeFor env.codes o) = .ok y' ∧
      x'.contexts.val[i]? = some y'

/-- Thread slot `i` keeps its ticket and its saved context. -/
def Stays (x x' : Values) (s s' : State) (i : Nat) : Prop :=
  ticket s' i = ticket s i ∧ x'.contexts.val[i]? = x.contexts.val[i]?

/-- The thread of slot `i`, which did not wait, begins a call or a receive, at the next
generation; its saved context stays. -/
def Begins (x x' : Values) (s s' : State) (i : Nat) : Prop :=
  s'.threadRef i = s.threadRef i ∧ (s.waitAt i).kind = .none ∧ s'.InFlight i ∧
    (s'.waitAt i).generation.toNat = (s.waitAt i).generation.toNat + 1 ∧
    x'.contexts.val[i]? = x.contexts.val[i]?

/-- Whether the entry is a settlement with `Cancelled`, the one end of a wait without
results. -/
def Op.cancels : Op → Bool
  | .settle _ .Cancelled _ => true
  | _ => false

/-- The call or the receive in which the thread of slot `i` waits ends, and its
generation stays. Its saved context holds the results that the specification gives the
thread in this step, `s'` being the state of the specification; it stays when the
entry kills the thread. -/
def Ends (o : Op) (env : Env) (x x' : Values) (s s' : State) (i : Nat) : Prop :=
  s'.threadRef i = s.threadRef i ∧ s.InFlight i ∧ (s'.waitAt i).kind = .none ∧
    (s'.waitAt i).generation = (s.waitAt i).generation ∧
    if o.cancels then x'.contexts.val[i]? = x.contexts.val[i]?
    else ∃ outcome results, resultsOf outcome = some results ∧
      (s'.threadAt i).results = some results ∧ Handed env x x' s i outcome

/-- The endpoint that a call names, by its lookups; none for the other entries and for a
call whose lookups fail. -/
def Op.called (s : State) : Op → Option ObjectRef
  | .call caller endpoint _ _ transfer _ _ =>
    (s.lookupCall (partyOf caller) (word64 endpoint) (transfer.map transferArgOf)).toOption.map
      (·.1.object)
  | .receive .. | .reply .. | .settle .. | .replyDeleted .. | .drainStep .. => none

/-- A call wakes the thread of slot `i`, the bound thread of its endpoint, which waited
on its wait set with the endpoint registered: that wait ends, and its generation stays.
Its saved context holds a success whose report has the bit of the first position at
which it registered the endpoint; the other bits belong to the waits. -/
def Woken (o : Op) (env : Env) (x x' : Values) (s s' : State) (i : Nat) : Prop :=
  ∃ endpoint, o.called s = some endpoint ∧
    let bound := (s.endpointAt endpoint.slot.toNat).bound
    i = bound.slot.toNat ∧ wokenBySet s endpoint bound = true ∧
      s'.threadRef i = s.threadRef i ∧ (s'.waitAt i).kind = .none ∧
      (s'.waitAt i).generation = (s.waitAt i).generation ∧
      ∃ (thread registered : objects.ObjectRef) (p : Nat) (report : U64),
        refOf thread = bound ∧ refOf registered = endpoint ∧
          registeredAt x.w x.wc thread registered = some p ∧ report.val.testBit p ∧
          Handed env x x' s i
            (.Success (Std.Array.make 5#usize [report, 0#u64, 0#u64, 0#u64, 0#u64]))

end Krepi.Statements.Ipc
