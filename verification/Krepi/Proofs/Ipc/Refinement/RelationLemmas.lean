module

public import Krepi.Statements.Ipc.WriteSets
import Mathlib.Util.CountHeartbeats

/-!
# IPC: the relation in parts

What the proofs of the entries carry in the place of `StateRepr`. While an entry
runs, its records and those of the state do not agree, so a triple of its steps
says what the code reads (`View`, one replaced slot being `put`), that the copies
are held (`IpcHeld`, `WaitsHeld`, `RunHeld`, `LedgerHeld`) and how the buffer has
grown (`Grown`). The relation is split into predicates between a view and a state
(`EndpointsStand`, `ThreadsStand`, `PartiesStand`, `DispatchStands`,
`LedgerStands`), which are moved at the end, one slot after the other.
-/

@[expose] public section

open Aeneas
open Aeneas.Std (U8 U32 U64)
open KrepiGen.Ipc
open Krepi.Spec.Ipc
open Krepi.Spec.Objects (ObjectRef ObjectTable Pool WriteSet)
open Krepi.Statements (word32 word64)
open Krepi.Statements.Ipc
open Krepi.Statements.Ipc.Objects (refOf tableOf WriteSetRepr)
open Krepi.Statements.Ipc.Caps (entryRefOf Kept)

namespace Krepi.Proofs.Ipc.Refinement.RelationLemmas

/-! ## Views -/

/-- One slot replaced. A slot at or beyond 256 has no copy, so a write there is
lost. -/
def put {α : Type} (f : Nat → α) (i : Nat) (x : α) : Nat → α :=
  fun j => if j = i ∧ i < 256 then x else f j

/-- A wait record without its links in the deadline table, which the relation
does not read. -/
def bare (x : waits.WaitRecord) : waits.WaitRecord :=
  { x with wait := { x.wait with deadlines := UNLINKED } }

/-- What the relation reads of the wait records. -/
def waitView (w : waits.Waits) (wc : waits.WaitCopies) (i : Nat) : waits.WaitRecord :=
  bare (rawWait w wc i)

/-- What the relation reads of the scheduling states. -/
def runView (q : scheduler.RunQueues) (i : Nat) : objects.ObjectRef × scheduler.RunState :=
  ((rawState q i).thread, (rawState q i).state)

/-- What the relation reads of the threads. -/
structure View where
  reply : Nat → ipc.Reply
  wait : Nat → waits.WaitRecord
  run : Nat → objects.ObjectRef × scheduler.RunState
  sets : objects.ObjectRef → List ObjectRef

/-- The view of the records of the code. -/
def viewOf (I : ipc.Ipc) (c : ipc.IpcCopies) (w : waits.Waits) (wc : waits.WaitCopies)
    (q : scheduler.RunQueues) : View :=
  ⟨rawReply I c, waitView w wc, runView q, endpointsOf w wc⟩

/-- The links after `set_next`: the next one of slot `o`, when there is one. -/
def linkNext (f : Nat → waits.WaitRecord) (o n : Option U32) : Nat → waits.WaitRecord :=
  match o with
  | none => f
  | some p => put f p.val { f p.val with queue := { (f p.val).queue with next := n } }

/-- The links after `set_prev`: the previous one of slot `o`, when there is one. -/
def linkPrev (f : Nat → waits.WaitRecord) (o n : Option U32) : Nat → waits.WaitRecord :=
  match o with
  | none => f
  | some p => put f p.val { f p.val with queue := { (f p.val).queue with prev := n } }

/-! ## The buffer -/

/-- The buffer `ws` stands for `B`, whose items have the shape of the table. -/
structure Buffered (t : objects.ObjectTable) (ws : objects.WriteSet) (B : WriteSet) : Prop where
  repr : WriteSetRepr ws B
  formed : B.WellFormed (tableOf t)

/-- The buffer took exactly the keys `L`, some of which it may have held, and its
old items stay but for the copies of `changed`. -/
structure Grown (t : objects.ObjectTable) (ws ws' : objects.WriteSet) (B B' : WriteSet)
    (L changed : List Krepi.Spec.Objects.Key) : Prop where
  buffered : Buffered t ws' B'
  keys : ∀ k, k ∈ B'.keys ↔ k ∈ B.keys ∨ k ∈ L
  kept : Kept ws ws' changed

/-- The buffer took the keys `L`, and written back it leaves the same table. -/
structure Staging (t : objects.ObjectTable) (ws ws' : objects.WriteSet) (B B' : WriteSet)
    (L : List Krepi.Spec.Objects.Key) : Prop extends Grown t ws ws' B B' L [] where
  result : B'.result (tableOf t) = B.result (tableOf t)

/-! ## The copies, each held under a key -/

/-- The copies of this module keep their shape and have their keys in `K`. -/
structure IpcHeld (c : ipc.IpcCopies) (K : List Krepi.Spec.Objects.Key) : Prop where
  endpoints : PlacesShaped c.endpoint_places.index c.endpoint_places.slots.val
    c.endpoint_places.len.val
  replies : PlacesShaped c.reply_places.index c.reply_places.slots.val c.reply_places.len.val
  endpoint_key : ∀ i, placeOf c.endpoint_places.index i ≠ 0 → E i ∈ K
  reply_key : ∀ i, placeOf c.reply_places.index i ≠ 0 → T i ∈ K

/-- The copies of the waits keep their shape and have their keys in the buffer. -/
structure WaitsHeld (wc : waits.WaitCopies) (B : WriteSet) : Prop where
  shaped : WaitsShaped wc
  staged : WaitsStaged wc B

/-- The copies of the scheduling states keep their shape and have their keys in
the buffer. -/
structure RunHeld (q : scheduler.RunQueues) (B : WriteSet) : Prop where
  shaped : RunShaped q
  staged : RunStaged q B

/-- The copies of the budget records have their keys in the buffer. -/
def LedgerHeld (l : ledger.Ledger) (B : WriteSet) : Prop :=
  ∀ i, Ledger.atOf l.copies i ≠ 0 → T i ∈ B.keys

/-! ## The values of one slot -/

/-- An endpoint record as the state reads it. -/
def endpointVal (e : ipc.Endpoint) : Endpoint :=
  ⟨refOf e.bound, e.first.map (·.val), e.last.map (·.val), e.receiver.map (·.val)⟩

/-- A reply record as the state reads it. -/
def replyVal (x : ipc.Reply) : ReplyRecord :=
  { generation := word64 x.generation
    call := callOf x.call
    badge := word64 x.badge
    words := wordsOf x.message
    transfer := x.transfer.map queuedTransferOf
    slots := x.receive.map fun v => (word64 v.reply, word64 v.transfer)
    serving := x.serving.map (·.val) }

/-- The kind of a wait as the state reads it. -/
def kindVal (sets : objects.ObjectRef → List ObjectRef) (x : waits.Wait) : WaitKind :=
  match x.kind with
  | .None => .none
  | .Call => .call
  | .Receive => .receive
  | .WaitSet => .waitSet (sets x.thread)
  | .Notification => .other
  | .Sleep => .other

/-- A wait record as the state reads it. -/
def waitVal (sets : objects.ObjectRef → List ObjectRef) (y : waits.WaitRecord) : WaitRecord :=
  { kind := kindVal sets y.wait
    source := (y.wait.source.map refOf).getD ⟨0, 0, 0⟩
    entries := y.wait.entries.val.filterMap (·.map entryRefOf)
    generation := word64 y.wait.generation
    deadline := word64 y.wait.deadline
    pause := y.wait.pause.map entryRefOf
    prev := y.queue.prev.map (·.val)
    next := y.queue.next.map (·.val) }

/-- The reply record of the slot whose reference is `own`, fresh when the slot is
not live or the record is that of another thread. -/
def readReply (own : ObjectRef) (live : Bool) (x : ipc.Reply) : ReplyRecord :=
  if refOf x.thread = own ∧ live = true then replyVal x else .fresh

/-- The wait record of the slot, likewise. -/
def readWait (sets : objects.ObjectRef → List ObjectRef) (own : ObjectRef) (live : Bool)
    (y : waits.WaitRecord) : WaitRecord :=
  if refOf y.wait.thread = own ∧ live = true then waitVal sets y else .fresh

/-- The scheduling state of the slot, likewise. -/
def readRun (own : ObjectRef) (live : Bool) (z : objects.ObjectRef × scheduler.RunState) :
    RunState :=
  if refOf z.1 = own ∧ live = true then runOf z.2 else .blocked

/-- What the code holds of the reply record of a call that is not queued. -/
def clear (r : ReplyRecord) : ReplyRecord :=
  if r.call = .queued then r else { r with badge := 0, words := ⟨0, 0⟩, transfer := none }

/-- What the relation compares of a wait record, by the state of the call. -/
def dropLinks (c : CallState) (x : WaitRecord) : WaitRecord :=
  if c = .queued then x else { x with prev := none, next := none }

/-- The records `x`, `y` and `z` of the thread slot whose reference is `own`, and
which is allocated when `live`, stand for the slot `u` of the state. What the
receiver in the reply record has to do with the wait is `PartyRepr`. -/
structure SlotRepr (sets : objects.ObjectRef → List ObjectRef) (own : ObjectRef) (live : Bool)
    (x : ipc.Reply) (y : waits.WaitRecord) (z : objects.ObjectRef × scheduler.RunState)
    (u : ThreadSlot) : Prop where
  reply : readReply own live x = clear u.reply
  wait : dropLinks u.reply.call (readWait sets own live y) = dropLinks u.reply.call u.wait
  run : readRun own live z = u.run
  code : u.wait.kind ≠ .none →
    refOf z.1 = own ∧ z.2 = .Blocked ∧ y.wait.form = .Six ∧ u.wait.pause = none
  record : u.wait.kind = .call ∨ u.wait.kind = .receive →
    y.wait.source.isSome ∧ (y.wait.entries.val.getD 0 none).isSome

/-! ## The relation between a view and a state -/

/-- Whether thread slot `i` is allocated at the generation of its reference. -/
def threadLive (s : State) (i : Nat) : Bool :=
  (s.table.slot? .thread i).any (·.liveAt (s.threadRef i).generation)

/-- Whether endpoint slot `i` is allocated at the generation of its reference. -/
def endpointLive (s : State) (i : Nat) : Bool :=
  (s.table.slot? .endpoint i).any (·.liveAt (endpointRef s i).generation)

/-- An endpoint slot as the code reads it. -/
def readSlot (own : ObjectRef) (live : Bool) (e : ipc.Endpoint) : Endpoint :=
  if refOf e.endpoint = own ∧ live = true then endpointVal e else .cleared

/-- The endpoint records stand for those of the state. -/
structure EndpointsStand (V : Nat → ipc.Endpoint) (s : State) : Prop where
  le : s.table.capacity .endpoint ≤ 256
  len : s.endpoints.length = s.table.capacity .endpoint
  slot : ∀ i, readSlot (endpointRef s i) (endpointLive s i) (V i) = s.endpointAt i

/-- The records of the threads stand for the thread slots of the state. -/
structure ThreadsStand (V : View) (s : State) : Prop where
  le : s.table.capacity .thread ≤ 256
  len : s.threads.length = s.table.capacity .thread
  slot : ∀ i, SlotRepr V.sets (s.threadRef i) (threadLive s i) (V.reply i) (V.wait i) (V.run i)
    (s.threadAt i)

/-- The receiver that a reply record names, against the thread of the slot and
the first entry of its wait: the one clause of the relation that no other reads. -/
def PartyRepr (own : ObjectRef) (x : ipc.Reply) (u : ThreadSlot) : Prop :=
  ∀ v, u.reply.slots.isSome → x.receive = some v →
    refOf v.party.thread = own ∧
      ∃ e, u.wait.entries.head? = some e ∧ word32 v.party.process.slot = e.process ∧
        word64 v.party.process.generation = e.epoch

/-- `PartyRepr` at every slot. -/
def PartiesStand (V : Nat → ipc.Reply) (s : State) : Prop :=
  ∀ i, PartyRepr (s.threadRef i) (V i) (s.threadAt i)

/-- The dispatch of the scheduler stands for that of the state. -/
structure DispatchStands (cur : Option scheduler.Dispatch) (s : State) : Prop where
  eq : s.dispatch = cur.map fun d => ⟨d.thread.slot.val, word64 d.start, refOf d.owner⟩
  ref : ∀ d, cur = some d → refOf d.thread = s.threadRef d.thread.slot.val

/-- The ledger stands for that of the state. -/
structure LedgerStands (l : ledger.Ledger) (t : objects.ObjectTable) (s : State) : Prop where
  repr : Ledger.StateRepr l t { s.ledger.state with table := tableOf t }
  pools : ThreadPoolsAgree s.ledger.state.table s.caps.objects
  loans : s.ledger.lentTo.length = s.table.capacity .thread

/-- Two object tables agree on the two pools that the relation reads. -/
def PoolsKept (a b : ObjectTable) : Prop :=
  a.first = b.first ∧ ∀ p, p = .thread ∨ p = .endpoint →
    a.capacity p = b.capacity p ∧ ∀ i, a.slot? p i = b.slot? p i

/-- What the links of the queues need of the invariants on the calls. -/
def QueuedWait (s : State) : Prop :=
  ∀ i, (s.replyAt i).call = .queued → (s.waitAt i).kind ≠ .none

/-! ## What stays, slot by slot -/

/-- The record of slot `i` names the live thread of the slot. -/
def Own (s : State) (i : Nat) (r : objects.ObjectRef) : Prop :=
  refOf r = s.threadRef i ∧ s.liveThread (refOf r) = true

/-- The records of slot `i` changed only as `RecordsKept` and `RunKept` allow. -/
structure Moved (F F' : Nat → ipc.Endpoint) (V V' : View) (s s' : State) (i : Nat) : Prop where
  endpoint : F' i = F i ∨ Current s .endpoint i (refOf (F' i).endpoint) (endpointRef s i)
  reply : V'.reply i = V.reply i ∨ Own s i (V'.reply i).thread
  wait : (V'.wait i).wait = (V.wait i).wait ∨ Own s i (V'.wait i).wait.thread
  kind : (s'.waitAt i).kind = (s.waitAt i).kind →
    (V'.wait i).wait.kind = (V.wait i).wait.kind
  run : (s'.threadAt i).run = (s.threadAt i).run → V'.run i = V.run i

/-! ## The definitions agree with those of the statements -/

variable {I : ipc.Ipc} {c : ipc.IpcCopies} {w : waits.Waits} {wc : waits.WaitCopies}
  {q : scheduler.RunQueues} {s : State}

theorem readEndpoint_eq (i : Nat) :
    readEndpoint I c s i = readSlot (endpointRef s i) (endpointLive s i) (rawEndpoint I c i) :=
  rfl

theorem readThread_reply (i : Nat) :
    (readThread I c w wc q s i).reply =
      readReply (s.threadRef i) (threadLive s i) (rawReply I c i) :=
  rfl

theorem readThread_wait (i : Nat) :
    (readThread I c w wc q s i).wait =
      readWait (endpointsOf w wc) (s.threadRef i) (threadLive s i) (waitView w wc i) :=
  rfl

theorem readThread_run (i : Nat) :
    (readThread I c w wc q s i).run = readRun (s.threadRef i) (threadLive s i) (runView q i) :=
  rfl

end Krepi.Proofs.Ipc.Refinement.RelationLemmas
