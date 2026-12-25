module

public import Krepi.Statements.Ipc.Representation
public import Krepi.Spec.Ipc.Settle

/-!
# IPC: the write sets of the entries

The keys that each write entry adds to the write-set buffer of the executing
CPU, the room that it takes there, and what an entry that writes nothing back
leaves as it was. The statements of the write entries share:

- the keys of single items: a thread slot, an endpoint slot, the scheduler
  record, the ends of the deadline table and a class ledger;
- for each entry, and for each way in which it ends or begins a wait, the list
  of the keys that it stages, read from the state and from the wait records of
  the code at its call. The lists are compared as sets (`Stages`): an entry
  stages some keys more than once, and two items of a write set of the
  capabilities component can have one key;
- `Room`, their premise that the buffer holds these keys, and `Stages`, their
  conclusion that the keys added are these.

**Not the keys of the specification.** The functions `…Keys` of
`Krepi.Spec.Ipc` list the items that a function of the specification changes,
in its projection of the waits and of the scheduler, so they serve no
refinement: the code also stages the neighbours of a thread in the deadline
table, in the waiter queue of a notification and in a run queue, and the
server at which the withdrawal of a chain of loans finds none; and it stages
the items of a charge only where it charges.

**Exact keys and near ones.** The keys are stated exactly, but for the
neighbours of a thread in a run queue, which the relation does not read. Of
these the statements give the kind, a thread slot, and the largest number: 1
for a thread made ready, the last one of its queue; 2 for a ready thread that
changes its queue, the one before it and the last one of its new queue. Where
there is no such neighbour the code stages the scheduler record, which the
lists hold.

**The neighbours of a new wait.** The end of a wait reads its neighbours in the
deadline table from the record at the call. A wait that begins has them only
once it has joined the table, so its two keys are read from the record that the
entry returns: the lists of the entries that begin one take them as the argument
`begun`, which is `deadlineKeys` of that record in a conclusion and empty in a
premise of room, which counts them as two keys more.

`RunKept`, `RecordsKept`, `SourcesKept` and `Frame` state what the relation does
not show of a success: that the scheduling states of the threads whose state does
not change stay; that an entry writes no endpoint record but of a live endpoint,
and no reply record and no wait record but of a live thread; that the wait sets
and the notifications stay; and that the tables stay as the last write-back left
them, so that a discard of the copies restores them. The records `Ipc` and `Waits`
are borrowed by `&`, but for `receive`, and the translation does not return them.
-/

@[expose] public section

open Aeneas
open Aeneas.Std (U32 U64)
open KrepiGen.Ipc
open Krepi.Spec
open Krepi.Spec.Ipc
open Krepi.Spec.Objects (ObjectRef WriteSet W)
open Krepi.Statements.Ipc.Objects (refOf)
open Krepi.Statements.Ipc.Caps (keysOf)

namespace Krepi.Statements.Ipc

/-! ## The keys of single items -/

/-- The key of thread slot `i`, under which the buffer holds every record of
its thread: of this module, of the waits, of the scheduler and of the ledger. -/
abbrev T (i : Nat) : Objects.Key := .slot .thread i

/-- The key of endpoint slot `i`. -/
abbrev E (i : Nat) : Objects.Key := .slot .endpoint i

/-- The key of the scheduler record, an item of another component. Its number,
the ASCII bytes of `SCHEDU` above 16 bits, is a literal here, not the constant
of the code, as is that of `TAB`. -/
abbrev REC : Objects.Key := .other 0x5343_4845_4455_0000

/-- The key of the ends of the deadline table, the ASCII bytes of `WAITS` above
24 bits. -/
abbrev TAB : Objects.Key := .other 0x5741_4954_5300_0000

/-- The key of the class ledger of the class `k`. -/
def CLS (k : BudgetLedger.Class) : Objects.Key := Ledger.itemKey (.classLedger k)

/-- The keys of the items of a write set of the capabilities component. -/
def capsKeys (keys : List Capabilities.Key) : List Objects.Key := keys.map Caps.itemKey

/-- The key of a neighbour in the deadline table: its thread slot, or the ends
of the table where there is none. -/
def nbr : Option U32 → Objects.Key
  | some j => T j.val
  | none => TAB

/-- The keys of the two neighbours of the wait `x` in the deadline table, none
for a wait without a deadline. -/
def deadlineKeys (x : waits.Wait) : List Objects.Key :=
  if x.deadline.val = 0 then [] else [nbr x.deadlines.prev, nbr x.deadlines.next]

/-- The keys of the neighbours of the thread `r`, which waits on its wait set,
in the waiter queue of each notification that it has registered: the thread
slot of each, or the slot of the notification where there is none. -/
def noticeKeys (w : waits.Waits) (wc : waits.WaitCopies) (r : objects.ObjectRef) :
    List Objects.Key :=
  (List.range 4).flatMap fun p =>
    match heldAt w wc r p with
    | none => []
    | some x =>
      match x.source.kind with
      | .Endpoint => []
      | .Notification =>
        let key : Option U32 → Objects.Key := fun
          | some j => T j.val
          | none => .slot .notification x.source.object.slot.val
        [key x.links.prev, key x.links.next]

/-! ## Charges and withdrawals -/

/-- The keys of a stop or of a charge of the dispatch: the scheduler record,
and those of `ledger::charge`, the thread slots of the thread and of the owner
of its context and the class ledger of the class of the owner. -/
def chargeItems (s : State) : List Objects.Key :=
  match s.dispatch with
  | some d =>
    [REC, T d.thread, T d.owner.slot.toNat,
      CLS (s.ledger.state.recordAt d.owner.slot.toNat).cls]
  | none => [REC]

/-- The thread slots at which the withdrawal from thread slot `v` looks for a
loan, at most `n`: `v`, and after a thread that holds one and waits in a
delivered call the server of that call. The last of them may hold none. -/
def probed (s : State) (v : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 =>
    v :: if (s.ledger.state.recordAt v).source.isSome && (s.replyAt v).call == .delivered then
      probed s (s.serverOf v) n else []

/-- The last thread that the withdrawal from thread slot `v` withdraws, none
when `v` holds no loan. -/
def lastOf (s : State) (v : Nat) : Option Nat := (s.chainOf v).getLast?

/-- The exact keys of `scheduler::requeue` after the withdrawal from thread slot
`v`: none when nothing was withdrawn; otherwise the scheduler record, the slot
of the last thread withdrawn and, when that one runs, the keys of the charge. -/
def requeueKeys (s : State) (v : Nat) : List Objects.Key :=
  match lastOf s v with
  | none => []
  | some j => REC :: T j :: if (s.threadAt j).run = .running then chargeItems s else []

/-- The largest number of neighbours in the run queues beside `requeueKeys`: 2
when the last thread withdrawn is ready, and otherwise 0. -/
def requeueNear (s : State) (v : Nat) : Nat :=
  match lastOf s v with
  | none => 0
  | some j => if (s.threadAt j).run = .ready then 2 else 0

/-! ## The end of a wait -/

/-- The keys of the end of the delivered call of thread slot `c`, which thread
slot `v` serves: the two slots, those of the withdrawal and of its requeue, the
neighbours of the caller in the deadline table and, when it `wakes`, the
scheduler record. -/
def deliveredKeys (w : waits.Waits) (wc : waits.WaitCopies) (s : State) (c v : Nat)
    (wakes : Bool) : List Objects.Key :=
  T c :: T v :: (probed s v 8).map T ++ requeueKeys s v ++ deadlineKeys (rawWait w wc c).wait ++
    if wakes then [REC] else []

/-- The exact keys of the end of the call or of the receive of thread slot `i`,
and the largest number of neighbours in the run queues beside them. A queued
call has the slots of the caller, of its endpoint and of its neighbours in the
queue; a receive, which is the case without a call, those of the receiver and
of its endpoint; both have the neighbours in the deadline table and, when the
end `wakes` the thread, the scheduler record and one neighbour. -/
def endKeys (w : waits.Waits) (wc : waits.WaitCopies) (s : State) (i : Nat) (wakes : Bool) :
    List Objects.Key × Nat :=
  let x := s.waitAt i
  let rest := deadlineKeys (rawWait w wc i).wait ++ if wakes then [REC] else []
  let near := if wakes then 1 else 0
  match (s.replyAt i).call with
  | .queued =>
    (T i :: E x.source.slot.toNat :: (x.prev.toList ++ x.next.toList).map T ++ rest, near)
  | .delivered =>
    (deliveredKeys w wc s i (s.serverOf i) wakes, requeueNear s (s.serverOf i) + near)
  | .none => (T i :: E x.source.slot.toNat :: rest, near)

/-- The keys of a reply of the running thread of `p` through the handle `h`, for
which the lookup gives `f`: those of the end of the delivered call and of the
close of the reply capability. The replier runs, so it has no ready thread to
requeue, and the caller has one neighbour. -/
def replyKeys (w : waits.Waits) (wc : waits.WaitCopies) (s : State) (p : Party) (h : UInt64)
    (f : Capabilities.Found) : List Objects.Key :=
  deliveredKeys w wc s f.object.slot.toNat p.thread.slot.toNat true ++
    capsKeys (s.caps.closeKeys p.process h)

/-- The thread slot whose wait a step of the drain of the endpoint `ep` ends:
the receiver, else the first queued call, else the call to `ep` that the bound
thread serves; none when none of them remains. -/
def drained? (s : State) (ep : ObjectRef) : Option Nat :=
  let e := s.endpointAt ep.slot.toNat
  match e.receiver, e.first with
  | some r, _ => some r
  | none, some c => some c
  | none, none => s.servedCall? ep ep.slot.toNat

/-! ## Calls -/

/-- The transfer that a call keeps, whose source the lookup found as `src`;
none without one and where the check of its new path fails. -/
def heldTransfer (s : State) (p : Party) (src : Option (Nat × Capabilities.Entry))
    (x : Option TransferArg) : Option QueuedTransfer :=
  (s.transferOf p src x).toOption.join

/-- The items of the capabilities component of the delivery at once of a call
of `p` with the transfer `x` to the receiver in thread slot `v`, into the two
slots that its receive named. -/
def deliverKeysOf (s : State) (p : Party) (v : Nat) (x : Option QueuedTransfer) :
    List Capabilities.Key :=
  let rp := ((s.waitAt v).entries.head?.map s.processOf).getD default
  Key.capsKeys
    (s.deliverKeys p.thread.slot.toNat p.thread v rp ((s.replyAt v).slots.getD (0, 0)) x)

/-- The keys of a call of thread slot `c` that is delivered at once to the
receiver in thread slot `v` of endpoint slot `i`: the three slots, the keys
`caps` of the capabilities component, the end of the wait of the receiver with
its neighbours in the deadline table, the stop of the caller, and the
neighbours `begun` of the wait of the caller. The receiver, made ready, has one
neighbour in its run queue. -/
def directKeys (w : waits.Waits) (wc : waits.WaitCopies) (s : State) (c v i : Nat)
    (caps begun : List Objects.Key) : List Objects.Key :=
  T c :: T v :: E i :: caps ++ deadlineKeys (rawWait w wc v).wait ++ chargeItems s ++ begun

/-- The keys of a call of thread slot `c` that joins the queue of endpoint slot
`i`, without those of a bound thread that it wakes: the two slots, that of the
former last caller, the stop of the caller, and the neighbours `begun` of its
wait. -/
def queuedKeys (s : State) (c i : Nat) (begun : List Objects.Key) : List Objects.Key :=
  T c :: E i :: (s.endpointAt i).last.toList.map T ++ chargeItems s ++ begun

/-- Whether a call that joins the queue of the endpoint `ep` ends the wait of
its bound thread `b`, which waits on its wait set with `ep` registered: the
condition of `State.sourceReady`. -/
def wokenBySet (s : State) (ep b : ObjectRef) : Bool :=
  match (s.waitAt b.slot.toNat).kind with
  | .waitSet eps => eps.contains ep
  | _ => false

/-- The keys of the end of the wait of thread slot `b` on its wait set: its
slot, its neighbours in the deadline table and in the waiter queue of each
notification that it has registered, and the scheduler record. The thread, made
ready, has one neighbour in its run queue. -/
def wokenKeys (w : waits.Waits) (wc : waits.WaitCopies) (b : Nat) : List Objects.Key :=
  let x := (rawWait w wc b).wait
  T b :: REC :: deadlineKeys x ++ noticeKeys w wc x.thread

/-! ## Receives -/

/-- The keys of a receive of thread slot `r` that blocks at endpoint slot `i`:
the two slots, the stop of the receiver, and the neighbours `begun` of its
wait. -/
def blockKeys (s : State) (r i : Nat) (begun : List Objects.Key) : List Objects.Key :=
  T r :: E i :: chargeItems s ++ begun

/-- The keys of a receive of `p` that takes the call of thread slot `c`, the
first in the queue of endpoint slot `i`, into its two slots `slots`: the slots
of the caller, of the endpoint, of the next caller and of the receiver, the
items of the capabilities component, and the charge of the receiver, which goes
on running. -/
def takeKeys (s : State) (p : Party) (c i : Nat) (slots : UInt64 × UInt64) :
    List Objects.Key :=
  let r := p.thread.slot.toNat
  T c :: E i :: (s.waitAt c).next.toList.map T ++ T r ::
    capsKeys (Key.capsKeys
      (s.deliverKeys c (s.threadRef c) r p.process slots (s.replyAt c).transfer)) ++
    chargeItems s

/-! ## Room in the buffer and what a call adds -/

/-- The number of the keys `keys` that the buffer `B` does not hold, each
counted once. -/
def newKeys (B : WriteSet) (keys : List Objects.Key) : Nat :=
  ((keys.filter (· ∉ B.keys)).eraseDups).length

/-- The buffer `B` has room for the keys `keys` and for `n` more: its items,
those of `keys` that it does not hold, each once, and `n` are at most $W$. -/
def Room (B : WriteSet) (keys : List Objects.Key) (n : Nat) : Prop :=
  B.entries.length + newKeys B keys + n ≤ W

/-- The room that a call of `p` which blocks takes, for the endpoint that the
lookup `f` gives and the transfer `x` that it keeps: that of the delivery at
once when the endpoint has a receiver, and otherwise that of the queued call,
with that of the bound thread when the call wakes it. The wait of the caller
takes two keys more when it has a deadline, and a thread made ready one. -/
def CallRoom (w : waits.Waits) (wc : waits.WaitCopies) (s : State) (p : Party)
    (f : Capabilities.Found) (x : Option QueuedTransfer) (deadline : U64) (B : WriteSet) : Prop :=
  let c := p.thread.slot.toNat
  let i := f.object.slot.toNat
  let e := s.endpointAt i
  let n := if deadline.val = 0 then 0 else 2
  match e.receiver with
  | some v => Room B (directKeys w wc s c v i (capsKeys (deliverKeysOf s p v x)) []) (n + 1)
  | none =>
    if wokenBySet s f.object e.bound then
      Room B (queuedKeys s c i [] ++ wokenKeys w wc e.bound.slot.toNat) (n + 1)
    else Room B (queuedKeys s c i []) n

/-- The keys of the buffer `ws'` are those of `ws`, those of `exact`, and at
most `n` keys of thread slots, which the statement does not name. -/
def Stages (ws ws' : objects.WriteSet) (exact : List Objects.Key) (n : Nat) : Prop :=
  ∃ near : List Nat, near.length ≤ n ∧
    ∀ k, k ∈ keysOf ws' ↔ k ∈ keysOf ws ∨ k ∈ exact ∨ ∃ i ∈ near, k = T i

/-! ## What stays -/

/-- Of each thread slot whose scheduling state in the specification does not
change from `s` to `s'`, the reference and the state that the scheduler record
holds stay as they were, so that `New` and `Removed`, which the specification
reads as blocked, do not change unseen. -/
def RunKept (q q' : scheduler.RunQueues) (s s' : State) : Prop :=
  ∀ i, (s'.threadAt i).run = (s.threadAt i).run →
    (rawState q' i).thread = (rawState q i).thread ∧ (rawState q' i).state = (rawState q i).state

/-- The copies of the wait sets and of the notifications are as they were. With
the tables of the waits, which an entry borrows by `&`, what the code reads of
each stays, among it what the threads have registered. -/
def SourcesKept (wc wc' : waits.WaitCopies) : Prop :=
  wc'.sets = wc.sets ∧ wc'.notifications = wc.notifications

/-- What the relation does not show of the endpoint records, of the reply records
and of the wait records. At each endpoint slot the record is as it was, or it is
one of the endpoint of the slot in `s`, which is live; at each thread slot the
reply record likewise of its thread, and the wait record too, but for its links;
and where the kind of the wait does not change in the specification, it does not
change in the code, which tells a wait on a notification from a sleep. The
relation reads the record of any other endpoint as cleared and that of any other
thread as that of a new one: without this, an entry could leave one that a later
object of the slot would take for its own. `WaitSetsLinked`, a premise of `call`,
reads the kind. -/
def RecordsKept (I I' : ipc.Ipc) (c c' : ipc.IpcCopies) (w w' : waits.Waits)
    (wc wc' : waits.WaitCopies) (s s' : State) : Prop :=
  let own := fun (i : Nat) (r : objects.ObjectRef) =>
    refOf r = s.threadRef i ∧ s.liveThread (refOf r) = true
  ∀ i, (rawEndpoint I' c' i = rawEndpoint I c i ∨
      Current s .endpoint i (refOf (rawEndpoint I' c' i).endpoint) (endpointRef s i)) ∧
    (rawReply I' c' i = rawReply I c i ∨ own i (rawReply I' c' i).thread) ∧
    ((∃ links, (rawWait w' wc' i).wait = { (rawWait w wc i).wait with deadlines := links }) ∨
      own i (rawWait w' wc' i).wait.thread) ∧
    ((s'.waitAt i).kind = (s.waitAt i).kind →
      (rawWait w' wc' i).wait.kind = (rawWait w wc i).wait.kind)

/-- The scheduler record and the ledger outside their copies are unchanged: what
the last write-back left, the slice of the scheduler and the parameters of the
ledger. It is `Frame` for the entries that do not take `Tables`. -/
def Frame' (q q' : scheduler.RunQueues) (l l' : ledger.Ledger) : Prop :=
  q'.slice = q.slice ∧ q'.record = q.record ∧ q'.states = q.states ∧
    l'.epoch = l.epoch ∧ l'.period = l.period ∧ l'.caps = l.caps ∧ l'.margin = l.margin ∧
    l'.classes = l.classes ∧ l'.unallocated = l.unallocated ∧ l'.root = l.root ∧
    l'.records = l.records

/-- `Tables`, the scheduler record and the ledger outside their copies are
unchanged. -/
def Frame (T T' : capabilities.Tables) (q q' : scheduler.RunQueues) (l l' : ledger.Ledger) :
    Prop :=
  T'.slots = T.slots ∧ Frame' q q' l l'

end Krepi.Statements.Ipc
