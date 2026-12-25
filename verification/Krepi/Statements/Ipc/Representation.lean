module

public import Krepi.Statements.Ipc.CapabilitiesRepresentation
public import Krepi.Statements.Ipc.LedgerRepresentation
public import Krepi.Spec.Ipc.State

/-!
# IPC: the representation of the state of the code

How the values of the code of the `ipc` module, as Aeneas translates them
into `KrepiGen.Ipc`, stand for the values of `Krepi.Spec.Ipc`, and when the
records of this module, of the waits and of the scheduler, the ledger, the
capability tables, an object table and a write-set buffer stand for a state of
the specification. The refinement statements of the component relate each
entry to its specification through these definitions. The module reaches the
generated definitions of the target `ipc` alone; the values of the objects,
capabilities and budget-ledger components are those of
`Krepi.Statements.Ipc.ObjectsRepresentation`,
`Krepi.Statements.Ipc.CapabilitiesRepresentation` and
`Krepi.Statements.Ipc.LedgerRepresentation`.

**Reads.** The code holds each record twice while a write set is in progress,
in its table and as a copy, and reads the copy where there is one, whatever
the buffer holds (`rawAt`). A reference, though, resolves on the object table
alone, while the table of the specification is the one that the buffer would
leave, `B.result (tableOf t)`; the statements take that the two agree on the
references that an entry resolves as a premise of their own.

**Current records.** The specification reads a record by its slot number. The
code compares the reference in the record with the one that it looks for, and
reads the record of another object as that of a new one. The relation reads a
record only when its slot is allocated and the reference in it is that of the
present object of the slot (`Current`), and otherwise as the cleared endpoint
or the fresh thread slot. The generation alone would not do: a slot that
retires keeps its last generation.

**Three layers.** `init_endpoint`, `check_receiver` and `has_call` take
`EndpointsRepr`; `settle`, `reply_deleted` and `drain_step` take `StateRepr`;
and `call`, `receive` and `reply`, which take the capability tables, take
`Caps.StateRepr` of `s.caps` beside it, with the same buffer.

The relation differs from those of the other components in these points:

- `thread_eq` compares the badge, the words, the transfer and the links in the
  queue of an endpoint of a queued call alone (`norm`). Both sides clear the
  first three when a call is delivered and when a queued call ends, but at the
  end of a delivered call the code alone clears them again, and the
  specification leaves what its state holds there. So the relation states of the
  code that a call which is not queued has none of them (`call_cleared`). The
  specification clears the links at the end of a wait, where the code keeps them.
- `wait_code`, `wait_record` and `party` state what the code reads and the
  specification does not show, of a thread that waits: the code makes a thread
  ready only from the state `Blocked`, while the specification reads a new and
  a removed thread as blocked as well; the end of a wait on a wait set clears
  the pause, which the specification leaves; and the code finds the endpoint of
  a wait and the process of a receiver in options. `party` does not read the
  pool number of the process, which the caller of `receive` passes and no
  capability function reads.
- The object tables of the ledger layer and of the capabilities state of the
  specification agree on the thread pool alone (`ThreadPoolsAgree`), so the
  relation of the ledger is that of its state with the table of the code.
- `staged` and `copies_staged` state that the buffer holds the key of every
  copy. The copies are therefore never more than the items of the buffer, and
  room in the buffer is room in each table of copies: a write that finds the
  copies full is lost, or goes into the table.

The relation reads neither the results of a completed wait, which the code
holds in one place until its write-back (`Completed`), nor the creators and
the loans of the ledger layer, which the code does not hold: the premises on
the loans determine the loan of each thread slot, and the relation takes from
the state that there is none beyond these (`loans_len`). It does not read, and
the statements do not speak of, the ends and the links of the deadline table and
the mark that its copy has changed, the links of a thread in the two queues of a
notification that it waits on, the form of a record without a wait, the
capability and the positions that the outcome `Revoked` names, the run queues with
the class and the queue of a thread, the time slices left, the reschedule flag,
the timer, and the deadline and the class of the dispatch. Of the notifications
and of the wait sets it reads the endpoints that a thread which waits on its wait
set has registered; that an entry leaves the others alone is a conclusion of its
own (`SourcesKept`), and so is that it writes no record but of a live endpoint or
thread (`RecordsKept`).
-/

@[expose] public section

open Aeneas
open Aeneas.Std (U8 U32 U64)
open KrepiGen.Ipc
open Krepi.Spec.Ipc
open Krepi.Spec.Objects (ObjectRef ObjectTable Pool WriteSet)
open Krepi.Statements.Ipc.Objects (refOf tableOf WriteSetRepr)
open Krepi.Statements.Ipc.Caps (entryRefOf modeOf)

namespace Krepi.Statements.Ipc

/-! ## Records that hold nothing

The fields that the code reads beyond its tables and, but for the reference,
in a record of another object. They are literals here, not the constants of
the code, so that a change of one of those contradicts the statements. -/

/-- The reference that no object has, since no pool has the number 0. -/
def NOREF : objects.ObjectRef := ⟨0#u64, 0#u32, 0#u64⟩

/-- The links of a thread in no queue. -/
def UNLINKED : waits.Links := ⟨none, none⟩

/-- The fields of an endpoint that `init_endpoint` has not written. -/
def CLEARED : ipc.Endpoint := ⟨NOREF, NOREF, none, none, none⟩

/-- The fields of the reply record of a new thread. -/
def FRESH : ipc.Reply :=
  { thread := NOREF, generation := 1#u64, call := .None, badge := 0#u64,
    message := Std.Array.make 2#usize [0#u64, 0#u64], transfer := none, receive := none,
    serving := none }

/-- The fields of the wait record of a new thread. -/
def NEW : waits.Wait :=
  { thread := NOREF, kind := .None, source := none,
    entries := Std.Array.make 2#usize [none, none], generation := 0#u64, deadline := 0#u64,
    form := .Two, pause := none, direct := UNLINKED, deadlines := UNLINKED }

/-- A wait set without a registration. -/
def NO_SET : waits.WaitSet :=
  ⟨NOREF, Std.Array.make 4#usize [⟨none⟩, ⟨none⟩, ⟨none⟩, ⟨none⟩]⟩

/-- The scheduling state of a new thread. -/
def NEW_STATE : scheduler.ThreadState :=
  { thread := NOREF, state := .New, «class» := .Background, queue := .Background, next := none,
    left := 0#u64 }

/-! ## Reads through the copies -/

/-- The entry of slot `i` in the index of a table of copies: 0 when the copies
hold no record of the slot, one more than the place of its copy when they do,
and 0 at and beyond the 256 slots of the array. -/
def placeOf (index : Std.Array U8 256#usize) (i : Nat) : Nat := (index.val.getD i 0#u8).val

/-- What the code reads for slot `i`, whose entry in the index is `place`: its
copy when it has one, otherwise the item of the table, and `d` beyond it. -/
def rawAt {α : Type} (place : Nat) (table copies : List α) (i : Nat) (d : α) : α :=
  if place = 0 then table.getD i d else copies.getD (place - 1) d

/-- The fields of the record of endpoint slot `i`, whatever endpoint it
describes. -/
def rawEndpoint (I : ipc.Ipc) (c : ipc.IpcCopies) (i : Nat) : ipc.Endpoint :=
  rawAt (placeOf c.endpoint_places.index i) (I.endpoints.val.map (·.fields))
    (c.endpoints.val.map (·.fields)) i CLEARED

/-- The fields of the reply record of thread slot `i`, whatever thread it
describes. -/
def rawReply (I : ipc.Ipc) (c : ipc.IpcCopies) (i : Nat) : ipc.Reply :=
  rawAt (placeOf c.reply_places.index i) (I.replies.val.map (·.fields))
    (c.replies.val.map (·.fields)) i FRESH

/-- The wait record of thread slot `i` with its links in the queue of its
source, whatever thread it describes. -/
def rawWait (w : waits.Waits) (wc : waits.WaitCopies) (i : Nat) : waits.WaitRecord :=
  rawAt (placeOf wc.index i) w.records.val wc.records.val i ⟨NEW, UNLINKED⟩

/-- The wait set of thread slot `i`, whatever thread it describes. -/
def rawSet (w : waits.Waits) (wc : waits.WaitCopies) (i : Nat) : waits.WaitSet :=
  rawAt (placeOf wc.sets.index i) w.sets.val wc.sets.fields.val i NO_SET

/-- The scheduling state of thread slot `i`, whatever thread it describes. -/
def rawState (q : scheduler.RunQueues) (i : Nat) : scheduler.ThreadState :=
  rawAt (placeOf q.copies.at i) q.states.val q.copies.states.val i NEW_STATE

/-- What position `p` of the wait set of the thread `r` holds: its
registration, and none at a free position, beyond the four positions and when
the wait set of its slot is that of another thread. -/
def heldAt (w : waits.Waits) (wc : waits.WaitCopies) (r : objects.ObjectRef) (p : Nat) :
    Option waits.Registered :=
  let set := rawSet w wc r.slot.val
  if refOf set.thread = refOf r then set.positions.val[p]?.bind (·.held) else none

/-! ## Values -/

/-- The state of a call as that of the specification of the same name. -/
def callOf : ipc.CallState → CallState
  | .None => .none
  | .Queued => .queued
  | .Delivered => .delivered

/-- The two words of a message. -/
def wordsOf (a : Std.Array U64 2#usize) : Words :=
  ⟨word64 (a.val.getD 0 0#u64), word64 (a.val.getD 1 0#u64)⟩

/-- The transfer that a queued call keeps, by its three fields. -/
def queuedTransferOf (x : ipc.QueuedTransfer) : QueuedTransfer :=
  ⟨entryRefOf x.source, word64 x.rights, modeOf x.mode⟩

/-- The transfer that a call names, by its three fields. -/
def transferArgOf (x : ipc.Transfer) : TransferArg :=
  ⟨word64 x.source, word64 x.rights, modeOf x.mode⟩

/-- The running thread that makes a call, a receive or a reply. -/
def partyOf (p : ipc.Party) : Party := ⟨refOf p.thread, refOf p.process⟩

/-- A state of the scheduler as the specification reads it: a new and a
removed thread are blocked. -/
def runOf : scheduler.RunState → RunState
  | .Running => .running
  | .Ready => .ready
  | .New => .blocked
  | .Blocked => .blocked
  | .Removed => .blocked

/-- The endpoints that the thread `r` has registered in its wait set, in the
order of the positions. -/
def endpointsOf (w : waits.Waits) (wc : waits.WaitCopies) (r : objects.ObjectRef) :
    List ObjectRef :=
  (List.range 4).filterMap fun p => (heldAt w wc r p).bind fun x =>
    match x.source.kind with
    | .Endpoint => some (refOf x.source.object)
    | .Notification => none

/-- The kind of the wait `x` as the specification reads it: a wait on a
notification and a sleep are other waits. -/
def waitKindOf (w : waits.Waits) (wc : waits.WaitCopies) (x : waits.Wait) : WaitKind :=
  match x.kind with
  | .None => .none
  | .Call => .call
  | .Receive => .receive
  | .WaitSet => .waitSet (endpointsOf w wc x.thread)
  | .Notification => .other
  | .Sleep => .other

/-- The results that a completion with the outcome writes: a status with the
five values of a success and with 0 for the others, none for `Cancelled`. The
code of a status belongs to the write-back. -/
def resultsOf : waits.Outcome → Option Results
  | .Success v =>
    let x := fun i => word64 (v.val.getD i 0#u64)
    some ⟨.success, x 0, x 1, x 2, x 3, x 4⟩
  | .Timeout => some (.status .timeout)
  | .PeerClosed => some (.status .peerClosed)
  | .Revoked _ _ => some (.status .revoked)
  | .Refused .StaleReference => some (.status (.refused .staleReference))
  | .Refused .LoanDepth => some (.status (.refused .loanDepth))
  | .Cancelled => none

/-- The outcome that `settle` takes as that of the specification of the same
name. -/
def outcomeOf : ipc.SettleOutcome → SettleOutcome
  | .Timeout => .timeout
  | .Cancelled => .cancelled
  | .Revoked e => .revoked (entryRefOf e)

/-- An error of the code and one of the specification are the same: of one
name, or carried from the same error of the objects, the capabilities or the
budget-ledger component. The specification has no counterpart of an error
carried from the waits or from the scheduler, nor the code of an error of the
composed ledger layer that is not one of the ledger: neither is related to any
error, so a statement that relates the errors states that under its premises
the entry returns none of them. -/
def ErrRel : ipc.IpcError → IpcError → Prop
  | .InvalidRights, y => y = .invalidRights
  | .SelfTransfer, y => y = .selfTransfer
  | .InvalidSlot, y => y = .invalidSlot
  | .SameSlot, y => y = .sameSlot
  | .InvalidHandle, y => y = .invalidHandle
  | .NoCapability, y => y = .noCapability
  | .StaleHandle, y => y = .staleHandle
  | .WrongType, y => y = .wrongType
  | .WrongPool, y => y = .wrongPool
  | .StaleReference, y => y = .staleReference
  | .PermissionDenied, y => y = .permissionDenied
  | .RevocationPending, y => y = .revocationPending
  | .TransferPending, y => y = .transferPending
  | .NotReceiver, y => y = .notReceiver
  | .ReplyPending, y => y = .replyPending
  | .SlotOccupied, y => y = .slotOccupied
  | .SlotGenerationExhausted, y => y = .slotGenerationExhausted
  | .ReplyExhausted, y => y = .replyExhausted
  | .SelfCall, y => y = .selfCall
  | .Cycle, y => y = .cycle
  | .WaitGenerationExhausted, y => y = .waitGenerationExhausted
  | .ReplyGone, y => y = .replyGone
  | .DepthExceeded, y => y = .depthExceeded
  | .LoanDepth, y => y = .loanDepth
  | .Object e, y => y = .object (Objects.errorOf e)
  | .Capability e, y => y = .capability (Caps.errorOf e)
  | .Ledger e, y => y = .ledger (.ledger (Ledger.errorOf e))
  | .Waits _, _ => False
  | .Scheduler _, _ => False

/-! ## Current records -/

/-- The reference of endpoint slot `i` at the generation of its slot, as
`State.threadRef` is that of a thread slot. -/
def endpointRef (s : State) (i : Nat) : ObjectRef :=
  ⟨s.table.number .endpoint, .ofNat i,
    ((s.table.slot? .endpoint i).map (·.generation)).getD 0⟩

/-- A record of slot `i` of the pool `p` with the reference `r` is current:
the slot is allocated, and `r` is `own`, the reference of the slot at its
generation. -/
abbrev Current (s : State) (p : Pool) (i : Nat) (r own : ObjectRef) : Prop :=
  r = own ∧ (s.table.slot? p i).any (·.liveAt own.generation) = true

/-- Endpoint slot `i` as the code reads it for the present endpoint of the
slot: cleared when the record is not current. -/
def readEndpoint (I : ipc.Ipc) (c : ipc.IpcCopies) (s : State) (i : Nat) : Endpoint :=
  let e := rawEndpoint I c i
  if Current s .endpoint i (refOf e.endpoint) (endpointRef s i) then
    ⟨refOf e.bound, e.first.map (·.val), e.last.map (·.val), e.receiver.map (·.val)⟩
  else .cleared

/-- Thread slot `i` as the code reads it for the present thread of the slot:
of its reply record, its wait record and its scheduling state, each that is
not current is that of a fresh slot. The results are none: the code holds them
in the saved context alone. -/
def readThread (I : ipc.Ipc) (c : ipc.IpcCopies) (w : waits.Waits) (wc : waits.WaitCopies)
    (q : scheduler.RunQueues) (s : State) (i : Nat) : ThreadSlot where
  reply :=
    let x := rawReply I c i
    if Current s .thread i (refOf x.thread) (s.threadRef i) then
      { generation := word64 x.generation
        call := callOf x.call
        badge := word64 x.badge
        words := wordsOf x.message
        transfer := x.transfer.map queuedTransferOf
        slots := x.receive.map fun v => (word64 v.reply, word64 v.transfer)
        serving := x.serving.map (·.val) }
    else .fresh
  wait :=
    let x := rawWait w wc i
    if Current s .thread i (refOf x.wait.thread) (s.threadRef i) then
      { kind := waitKindOf w wc x.wait
        source := (x.wait.source.map refOf).getD ⟨0, 0, 0⟩
        entries := x.wait.entries.val.filterMap (·.map entryRefOf)
        generation := word64 x.wait.generation
        deadline := word64 x.wait.deadline
        pause := x.wait.pause.map entryRefOf
        prev := x.queue.prev.map (·.val)
        next := x.queue.next.map (·.val) }
    else .fresh
  run :=
    let x := rawState q i
    if Current s .thread i (refOf x.thread) (s.threadRef i) then runOf x.state else .blocked
  results := none

/-- What the relation compares of a thread slot: everything but its results
and, unless its call is queued, the badge, the words and the transfer of its
call and its links in the queue of an endpoint. -/
def norm (x : ThreadSlot) : ThreadSlot :=
  let x := { x with results := none }
  if x.reply.call = .queued then x
  else
    { x with
      reply := { x.reply with badge := 0, words := ⟨0, 0⟩, transfer := none }
      wait := { x.wait with prev := none, next := none } }

/-! ## The shape of the copies -/

/-- The shape of a table of copies: at most 64 of them, and `index` and
`slots`, the slot number of each copy, are the inverse of each other on the
places below `len`. -/
def PlacesShaped (index : Std.Array U8 256#usize) (slots : List U32) (len : Nat) : Prop :=
  len ≤ 64 ∧ (∀ j < len, placeOf index (slots.getD j 0#u32).val = j + 1) ∧
    ∀ i, placeOf index i ≠ 0 →
      placeOf index i ≤ len ∧ (slots.getD (placeOf index i - 1) 0#u32).val = i

/-- The three tables of copies of the waits keep their shape. Those of the wait
sets and of the notifications hold no slot numbers: the slot of a copy is that
of the reference in it. -/
def WaitsShaped (wc : waits.WaitCopies) : Prop :=
  PlacesShaped wc.index wc.slots.val wc.len.val ∧
    PlacesShaped wc.sets.index (wc.sets.fields.val.map (·.thread.slot)) wc.sets.len.val ∧
    PlacesShaped wc.notifications.index (wc.notifications.fields.val.map (·.object.slot))
      wc.notifications.len.val

/-- The copies of the scheduling states keep their shape. -/
def RunShaped (q : scheduler.RunQueues) : Prop :=
  PlacesShaped q.copies.at q.copies.slots.val q.copies.len.val

/-- The copies of the reply records, of the waits and of the scheduling states
keep their shape. The relation of the ledger states that of its records. -/
def CopiesShaped (c : ipc.IpcCopies) (wc : waits.WaitCopies) (q : scheduler.RunQueues) : Prop :=
  PlacesShaped c.reply_places.index c.reply_places.slots.val c.reply_places.len.val ∧
    WaitsShaped wc ∧ RunShaped q

/-- The buffer `B` holds the key of the slot of each copy of the waits: of a
wait record and of a wait set the thread slot, and of a notification its slot. -/
def WaitsStaged (wc : waits.WaitCopies) (B : WriteSet) : Prop :=
  (∀ i, placeOf wc.index i ≠ 0 ∨ placeOf wc.sets.index i ≠ 0 → .slot .thread i ∈ B.keys) ∧
    ∀ i, placeOf wc.notifications.index i ≠ 0 → .slot .notification i ∈ B.keys

/-- The buffer `B` holds the key of the slot of each copied scheduling state. -/
def RunStaged (q : scheduler.RunQueues) (B : WriteSet) : Prop :=
  ∀ i, placeOf q.copies.at i ≠ 0 → .slot .thread i ∈ B.keys

/-- The buffer `B` holds the key of the slot of each copy of a reply record, of
the waits, of a scheduling state and of a budget record. -/
def CopiesStaged (c : ipc.IpcCopies) (wc : waits.WaitCopies) (q : scheduler.RunQueues)
    (l : ledger.Ledger) (B : WriteSet) : Prop :=
  (∀ i, placeOf c.reply_places.index i ≠ 0 → .slot .thread i ∈ B.keys) ∧ WaitsStaged wc B ∧
    RunStaged q B ∧ ∀ i, Ledger.atOf l.copies i ≠ 0 → .slot .thread i ∈ B.keys

/-! ## The state -/

/-- The endpoint records `I` with the copies `c`, the object table `t` and the
write-set buffer `ws` of the code, which stands for `B`, stand for the
endpoints and the object table of the state `s` that the write set would leave
if it were written back. -/
structure EndpointsRepr (I : ipc.Ipc) (c : ipc.IpcCopies) (t : objects.ObjectTable)
    (ws : objects.WriteSet) (B : WriteSet) (s : State) : Prop where
  /-- The buffer of the code stands for `B`, -/
  buffer_eq : WriteSetRepr ws B
  /-- whose keys are distinct, each with a copy of its kind, -/
  buffer_shaped : B.WellFormed (tableOf t)
  /-- and which, written back, gives the object table of the state. -/
  objects_eq : B.result (tableOf t) = s.caps.objects
  /-- The endpoint pool has at most as many slots as the table of records, -/
  capacity_le : s.table.capacity .endpoint ≤ 256
  /-- and the state holds one endpoint for each slot. -/
  length_eq : s.endpoints.length = s.table.capacity .endpoint
  /-- The code reads at every slot number the endpoint of the state there. -/
  endpoint_eq : ∀ i, readEndpoint I c s i = s.endpointAt i
  /-- The copies of the endpoint records keep their shape, -/
  shaped : PlacesShaped c.endpoint_places.index c.endpoint_places.slots.val
    c.endpoint_places.len.val
  /-- and the buffer holds the key of each. -/
  staged : ∀ i, placeOf c.endpoint_places.index i ≠ 0 → .slot .endpoint i ∈ B.keys

/-- Two object tables agree on the thread pool: its number, by the number of
the first pool, its capacity and its slots. -/
def ThreadPoolsAgree (a b : ObjectTable) : Prop :=
  a.first = b.first ∧ a.capacity .thread = b.capacity .thread ∧
    ∀ i, a.slot? .thread i = b.slot? .thread i

/-- The records `I` and `w`, the scheduler record `q` and the ledger `l` with
their copies, the object table `t` and the write-set buffer `ws` of the code,
which stands for `B`, stand for the state `s` that the write set would leave
if it were written back, but for what the capability tables hold. -/
structure StateRepr (I : ipc.Ipc) (c : ipc.IpcCopies) (w : waits.Waits) (wc : waits.WaitCopies)
    (q : scheduler.RunQueues) (l : ledger.Ledger) (t : objects.ObjectTable)
    (ws : objects.WriteSet) (B : WriteSet) (s : State) : Prop extends
    EndpointsRepr I c t ws B s where
  /-- The thread pool has at most as many slots as each table of records, -/
  threads_le : s.table.capacity .thread ≤ 256
  /-- and the state holds one thread slot for each, -/
  threads_len : s.threads.length = s.table.capacity .thread
  /-- and one entry of the loans. The specification looks for a loan to a thread
  in the whole list, and would find one beyond the slots, of which neither the
  code nor an invariant on the loans speaks. -/
  loans_len : s.ledger.lentTo.length = s.table.capacity .thread
  /-- The code reads at every slot number the thread slot of the state there,
  as far as `norm` compares it. -/
  thread_eq : ∀ i, norm (readThread I c w wc q s i) = norm (s.threadAt i)
  /-- The reply record of a thread whose call is not queued has no badge, no
  words and no transfer: the delivery and the end of the call clear them. -/
  call_cleared : ∀ i, let x := (readThread I c w wc q s i).reply
    x.call ≠ .queued → x.badge = 0 ∧ x.words = ⟨0, 0⟩ ∧ x.transfer = none
  /-- A thread that waits, in whatever kind of wait, is `Blocked` for the
  scheduler, takes six result registers and is not paused. -/
  wait_code : ∀ i, (s.waitAt i).kind ≠ .none →
    refOf (rawState q i).thread = s.threadRef i ∧ (rawState q i).state = .Blocked ∧
      (rawWait w wc i).wait.form = .Six ∧ (s.waitAt i).pause = none
  /-- The wait of a call or of a receive has its endpoint and the entry of its
  capability. -/
  wait_record : ∀ i, (s.waitAt i).kind = .call ∨ (s.waitAt i).kind = .receive →
    (rawWait w wc i).wait.source.isSome ∧ ((rawWait w wc i).wait.entries.val.getD 0 none).isSome
  /-- While a thread waits in a receive, the receiver that its reply record
  names is that thread, and its process is that of the first entry of the wait,
  by its slot number and its generation. Of a thread that does not, the slots
  of a receive and the entry of a wait may be left of different waits. -/
  party : ∀ i v, (s.waitAt i).kind = .receive → (s.replyAt i).slots.isSome →
    (rawReply I c i).receive = some v → refOf v.party.thread = s.threadRef i ∧
      ∃ e, (s.waitAt i).entries.head? = some e ∧ word32 v.party.process.slot = e.process ∧
        word64 v.party.process.generation = e.epoch
  /-- The dispatch of the scheduler is that of the state, by its thread slot, its
  start and its owner, -/
  dispatch_eq : s.dispatch =
    q.copies.record.current.map fun d => ⟨d.thread.slot.val, word64 d.start, refOf d.owner⟩
  /-- and its thread is the present one of that slot. -/
  dispatch_ref : ∀ d, q.copies.record.current = some d →
    refOf d.thread = s.threadRef d.thread.slot.val
  /-- The ledger stands for that of the state, with the object table of the
  code, -/
  ledger_repr : Ledger.StateRepr l t { s.ledger.state with table := tableOf t }
  /-- and the table of the ledger layer agrees with that of the state on the
  thread pool. -/
  pools_agree : ThreadPoolsAgree s.ledger.state.table s.caps.objects
  /-- The other copies keep their shape, -/
  copies_shaped : CopiesShaped c wc q
  /-- and the buffer holds the key of each. -/
  copies_staged : CopiesStaged c wc q l B

/-! ## Between two write sets -/

/-- The buffer and every table of copies are empty, no wait has completed, and
the copies of the scheduler record and of the parts of the ledger that have no
slot are those of the last write-back: what a write-back leaves, and what
`receive` begins with. -/
def AtRest (c : ipc.IpcCopies) (wc : waits.WaitCopies) (T : capabilities.Tables)
    (q : scheduler.RunQueues) (l : ledger.Ledger) (ws : objects.WriteSet) : Prop :=
  ws.len.val = 0 ∧ c.endpoint_places.len.val = 0 ∧ c.reply_places.len.val = 0 ∧
    wc.len.val = 0 ∧ wc.sets.len.val = 0 ∧ wc.notifications.len.val = 0 ∧
    wc.changed = false ∧ wc.completion = none ∧ T.changes.len.val = 0 ∧
    q.copies.len.val = 0 ∧ q.copies.record = q.record ∧
    l.copies.len.val = 0 ∧ l.copies.classes = l.classes ∧
    l.copies.unallocated = l.unallocated ∧ l.copies.root = l.root

/-- The last write-back left the state `s`: with some copies at rest in the
place of the present ones, the tables stand for `s`. The present copies, which
the scheduler record and the ledger hold beside their tables, do not count. -/
def Written (I : ipc.Ipc) (w : waits.Waits) (T : capabilities.Tables) (q : scheduler.RunQueues)
    (l : ledger.Ledger) (t : objects.ObjectTable) (s : State) : Prop :=
  ∃ c₀ wc₀ T₀ cq cl ws₀, T₀.slots = T.slots ∧
    AtRest c₀ wc₀ T₀ { q with copies := cq } { l with copies := cl } ws₀ ∧
    StateRepr I c₀ w wc₀ { q with copies := cq } { l with copies := cl } t ws₀ .empty s ∧
    Caps.StateRepr T₀ t ws₀ .empty s.caps

/-- The results that a write set hands over with the completed wait `d`, which
the write-back passes to `Completion::write`: from `s` to `s'` the results of
the thread of `d` become those of its outcome, in the form of six registers,
and those of every other thread stay; without one those of every thread stay.
What the saved context then holds is not in it: the context may refuse the
write. -/
def Completed (s s' : State) : Option waits.Completion → Prop
  | none => ∀ i, (s'.threadAt i).results = (s.threadAt i).results
  | some d => d.form = .Six ∧ refOf d.thread = s.threadRef d.thread.slot.val ∧
    ∀ i, (s'.threadAt i).results =
      if i = d.thread.slot.val then resultsOf d.outcome else (s.threadAt i).results

end Krepi.Statements.Ipc
