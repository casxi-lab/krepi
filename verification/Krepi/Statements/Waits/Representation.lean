module

public import Krepi.Statements.Waits.CapabilitiesRepresentation
public import Krepi.Statements.Waits.Copies
public import Krepi.Spec.Waits.State
public import Krepi.SpecProperties.Objects.Invariants

/-!
# Waits: the representation of the state of the code

How the values of the code of the module `waits`, as Aeneas translates them
into `KrepiGen.Waits`, stand for the values of `Krepi.Spec.Waits`, and when its
records with their copies, an object table and a write-set buffer stand for a
state of the specification. The refinement statements of the component relate
each entry to its specification through these definitions. The module reaches
the generated definitions of the target `waits` alone; the values of the objects
and capabilities components are those of
`Krepi.Statements.Waits.ObjectsRepresentation` and
`Krepi.Statements.Waits.CapabilitiesRepresentation`, and the reads through the
copies are those of `Krepi.Statements.Waits.Copies`.

**The state after the write set.** While a write set is in progress the state is
the one that the write set would leave if it were written back: the records are
read through their copies, and the object table of the state is
`B.result (tableOf t)`. The code resolves a reference on the table `t` alone. The
statements take that the two agree on the references that an entry resolves as a
premise of their own (`Krepi.Statements.Waits.Premises`).

**Current records.** The specification reads a record by its slot number. The
code compares the reference in the record with the one that it looks for, and
reads the record of another object as that of a new one. The relation reads a
record only when its slot is allocated and the reference in it is that of the
present object of the slot (`Current`), and otherwise as the fresh wait record,
the four free positions or the cleared notification. A thread slot has two
records, the wait record and the wait set, and each is judged by the reference
that it holds itself: the code writes them apart, so a thread that has registered
a source and has not yet waited has a wait set of its own beside the wait record
of an earlier thread of its slot.

**What the relation does not read.**

- The capability tables. The entries that take them have
  `Caps.Stored` of `s.caps` as a premise beside the relation.
- The results of a completed wait, which the code holds in `completion` until its
  write-back, and with them the `results` and the `context` of a thread slot and
  the bounds of the EL0 window. The statements say what an entry leaves in
  `completion`, and `CompletionWrite` what the write-back does with it.
- What the invariants of the state say: that a thread which waits has no pause,
  and that the form and the source of a record fit its kind.
- Whether the notification that a thread waits on is live, a premise of the
  entries that need it (`NoticesCurrent`).
- The fields of a record that is not current, but for the links and the
  notifications of a wait set (`stale_sets`).
- The items of the tables that have a copy, the copies past the `len` of their array,
  and of the ends of the deadline table the pair that `changed` does not choose.
-/

@[expose] public section

open Aeneas
open KrepiGen.Waits
open Krepi.Spec.Waits
open Krepi.Spec.Objects (ObjectRef Pool WriteSet)
open Krepi.Statements.Waits.Objects (refOf tableOf WriteSetRepr)
open Krepi.Statements.Waits.Caps (entryRefOf)

namespace Krepi.Statements.Waits

/-! ## Errors and kinds -/

/-- An error of the code as the error of the specification of the same name,
with the error of the capabilities component that it carries. -/
def errorOf : waits.WaitsError → WaitsError
  | .InvalidBits => .invalidBits
  | .InvalidPosition => .invalidPosition
  | .InvalidHandle => .invalidHandle
  | .NoCapability => .noCapability
  | .StaleHandle => .staleHandle
  | .WrongType => .wrongType
  | .WrongPool => .wrongPool
  | .StaleReference => .staleReference
  | .PermissionDenied => .permissionDenied
  | .RevocationPending => .revocationPending
  | .TransferPending => .transferPending
  | .DuplicateSource => .duplicateSource
  | .PositionOccupied => .positionOccupied
  | .PositionEmpty => .positionEmpty
  | .EmptyWaitSet => .emptyWaitSet
  | .GenerationExhausted => .generationExhausted
  | .InvalidState => .invalidState
  | .Capability e => .capability (Caps.errorOf e)

/-- The kind of a wait as that of the specification of the same name. -/
def waitKindOf : waits.WaitKind → WaitKind
  | .None => .none
  | .Notification => .notification
  | .Call => .call
  | .Receive => .receive
  | .WaitSet => .waitSet
  | .Sleep => .sleep

/-- The kind of a wait of the IPC component that `begin` takes, as that of the
specification of the same name. -/
def ipcWaitOf : waits.IpcWait → IpcWait
  | .Call => .call
  | .Receive => .receive

/-- The form of the result registers as that of the specification of the same
name. -/
def formOf : waits.Form → Form
  | .Two => .two
  | .Six => .six

/-- The kind of a source as that of the specification of the same name. -/
def sourceKindOf : waits.SourceKind → SourceKind
  | .Notification => .notification
  | .Endpoint => .endpoint

/-! ## Links, ends and sources -/

/-- The links of a thread in a queue, by thread slot. -/
def linksOf (x : waits.Links) : Links := ⟨x.prev.map (·.val), x.next.map (·.val)⟩

/-- The ends of a queue, by thread slot. -/
def endsOf (x : waits.Ends) : Ends := ⟨x.first.map (·.val), x.last.map (·.val)⟩

/-- A source by its three fields. -/
def sourceOf (x : waits.Source) : Source :=
  ⟨sourceKindOf x.kind, refOf x.object, entryRefOf x.entry⟩

/-- A registration by its source and its links. -/
def registrationOf (x : waits.Registered) : Registration := ⟨sourceOf x.source, linksOf x.links⟩

/-! ## Callers, targets and what the reads give -/

/-- The running thread that calls an operation, by its two references. -/
def partyOf (p : waits.Party) : Party := ⟨refOf p.thread, refOf p.process⟩

/-- The target of a signal as that of the specification of the same name. -/
def signalTargetOf : waits.SignalTarget → SignalTarget
  | .Handle p h => .handle (partyOf p) (word64 h)
  | .Reference r => .reference (refOf r)

/-- The target of a drain as that of the specification of the same name. -/
def drainTargetOf : waits.DrainTarget → DrainTarget
  | .Notification r => .notification (refOf r)
  | .Endpoint r bound => .endpoint (refOf r) (refOf bound)

/-- The first wait of the deadline table, by its four fields. -/
def expiryOf (x : waits.Expiry) : Expiry :=
  ⟨refOf x.thread, word64 x.generation, word64 x.deadline, waitKindOf x.kind⟩

/-- The positions that an array of four marks, in ascending order. -/
def positionsOf (a : Std.Array Bool 4#usize) : List Nat :=
  (List.range 4).filter (a.val.getD · false)

/-- What `revoked` gives for a wait, by its three fields. -/
def revocationOf (x : waits.Revocation) : Revocation :=
  ⟨word64 x.generation, entryRefOf x.entry, positionsOf x.positions⟩

/-! ## Results

The registers `x1` to `x5` of a success are five words in the code, while the
specification names what they hold. The bits of a set of positions are literals
here, not a function of the code. -/

/-- The error of a refused delivery as that of the specification of the same
name. -/
def deliveryErrorOf : waits.DeliveryError → DeliveryError
  | .StaleReference => .staleReference
  | .LoanDepth => .loanDepth

/-- A set of positions of a wait set as a word: the bit $2^p$ for the position
`p`, for the positions 0 to 3. -/
def maskOf (l : List Nat) : UInt64 :=
  (if 0 ∈ l then 1 else 0) ||| (if 1 ∈ l then 2 else 0) |||
    (if 2 ∈ l then 4 else 0) ||| (if 3 ∈ l then 8 else 0)

/-- The values of a result as the registers `x1` to `x5`: 0 for none; the bits in
`x1`; the ready set in `x1` and the removed set in `x2`; the five values of the
IPC component as they are; and 0 in every register that the values do not
use. -/
def valueWords : Values → List UInt64
  | .none => [0, 0, 0, 0, 0]
  | .bits b => [b, 0, 0, 0, 0]
  | .report r => [maskOf r.ready, maskOf r.removed, 0, 0, 0]
  | .registers x1 x2 x3 x4 x5 => [x1, x2, x3, x4, x5]

/-- The outcome of the code carries the results of the specification: a success
the five registers of the values, and every other outcome that writes a result
the status of its name without values. Of `Revoked` the entry and the positions
are not compared, since a result has neither. `Cancelled` carries no results. -/
def Carries : waits.Outcome → Results → Prop
  | .Success v, r => r.status = .success ∧ v.val.map word64 = valueWords r.values
  | .Timeout, r => r = .only .timeout
  | .PeerClosed, r => r = .only .peerClosed
  | .Refused e, r => r = .only (.refused (deliveryErrorOf e))
  | .Revoked _ _, r => r = .only .revoked
  | .Cancelled, _ => False

/-- An outcome that a composer passes to `complete` stands for one of the
specification. It is a relation and not a function of the outcome: a success
stands for each of the values that have its five registers, and the positions of
`Revoked` for each list with the same positions, in whatever order. -/
def OutcomeRel : waits.Outcome → Outcome → Prop
  | .Success v, .success a => v.val.map word64 = valueWords a
  | .Timeout, .timeout => True
  | .PeerClosed, .peerClosed => True
  | .Refused e, .refused e' => deliveryErrorOf e = e'
  | .Revoked e p, .revoked e' l => entryRefOf e = e' ∧ ∀ i, i ∈ l ↔ i ∈ positionsOf p
  | .Cancelled, .cancelled => True
  | _, _ => False

/-! ## Current records -/

/-- The reference of notification slot `i` at the generation of its slot, as
`State.threadRef` is that of a thread slot. -/
def noticeRef (s : State) (i : Nat) : ObjectRef :=
  ⟨s.table.number .notification, .ofNat i,
    ((s.table.slot? .notification i).map (·.generation)).getD 0⟩

/-- A record of slot `i` of the pool `p` with the reference `r` is current:
the slot is allocated, and `r` is `own`, the reference of the slot at its
generation. The generation alone would not do: a slot that retires keeps its last
generation. -/
abbrev Current (s : State) (p : Pool) (i : Nat) (r own : ObjectRef) : Prop :=
  r = own ∧ (s.table.slot? p i).any (·.liveAt own.generation) = true

/-- The wait record of thread slot `i` as the code reads it for the present
thread of the slot: fresh when the record is not current. The entries are those
of the two cells that hold one. -/
def readWait (w : waits.Waits) (wc : waits.WaitCopies) (s : State) (i : Nat) : WaitRecord :=
  let x := rawWait w wc i
  if Current s .thread i (refOf x.wait.thread) (s.threadRef i) then
    { kind := waitKindOf x.wait.kind
      source := x.wait.source.map refOf
      entries := x.wait.entries.val.filterMap (·.map entryRefOf)
      generation := word64 x.wait.generation
      deadline := word64 x.wait.deadline
      form := formOf x.wait.form
      pause := x.wait.pause.map entryRefOf
      queue := linksOf x.queue
      direct := linksOf x.wait.direct
      deadlines := linksOf x.wait.deadlines }
  else .fresh

/-- The registrations of thread slot `i`, by position, as the code reads them for
the present thread of the slot: four free positions when the wait set is not
current, whether or not the wait record is. -/
def readSet (w : waits.Waits) (wc : waits.WaitCopies) (s : State) (i : Nat) :
    List (Option Registration) :=
  let set := rawSet w wc i
  if Current s .thread i (refOf set.thread) (s.threadRef i) then
    set.positions.val.map (·.held.map registrationOf)
  else [none, none, none, none]

/-- Notification slot `i` as the code reads it for the present notification of
the slot: cleared when the record is not current. -/
def readNotification (w : waits.Waits) (wc : waits.WaitCopies) (s : State) (i : Nat) :
    Notification :=
  let n := rawNotification w wc i
  if Current s .notification i (refOf n.object) (noticeRef s i) then
    ⟨word64 n.word, endsOf n.waiters, endsOf n.direct⟩
  else .cleared

/-- The ends of the deadline table as the code reads them: those of the copies
once an entry of the write set has changed them, otherwise those of the table. -/
def readDeadlines (w : waits.Waits) (wc : waits.WaitCopies) : Ends :=
  let d := if wc.changed then wc.deadlines else w.deadlines
  ⟨d.first.map (·.val), d.last.map (·.val)⟩

/-! ## The state -/

/-- The records `w` with the copies `wc`, the object table `t` and the write-set
buffer `ws` of the code, which stands for `B`, stand for the state `s` that the
write set would leave if it were written back, but for the capability tables, the
saved contexts, the results and the bounds of the EL0 window. -/
structure StateRepr (w : waits.Waits) (wc : waits.WaitCopies) (t : objects.ObjectTable)
    (ws : objects.WriteSet) (B : WriteSet) (s : State) : Prop where
  /-- The buffer of the code stands for `B`, -/
  buffer_eq : WriteSetRepr ws B
  /-- whose keys are distinct, each with a copy of its kind, -/
  buffer_shaped : B.WellFormed (tableOf t)
  /-- and which, written back, gives the object table of the state. -/
  objects_eq : B.result (tableOf t) = s.table
  /-- The thread pool has at most as many slots as the tables of its records, -/
  threads_le : s.table.capacity .thread ≤ 256
  /-- and the state holds one thread slot for each. -/
  threads_len : s.threads.length = s.table.capacity .thread
  /-- The notification pool has at most as many slots as the table of its
  records, -/
  notifications_le : s.table.capacity .notification ≤ 256
  /-- and the state holds one notification slot for each. -/
  notifications_len : s.notifications.length = s.table.capacity .notification
  /-- The code reads at every slot number the wait record of the state there, -/
  wait_eq : ∀ i, readWait w wc s i = s.waitAt i
  /-- and holds the entries of a current one from the first cell on. The entries
  of the specification are a list, which does not show an empty first cell before
  a full one, while `deliver` keeps the first cell alone. -/
  entries_packed : ∀ i, let x := (rawWait w wc i).wait
    Current s .thread i (refOf x.thread) (s.threadRef i) →
      x.entries.val.getD 0 none = none → x.entries.val.getD 1 none = none
  /-- The code reads at every slot number the registrations of the state there, -/
  registrations_eq : ∀ i, readSet w wc s i = (s.threadAt i).registrations
  /-- the word and the two queues of the notification of the state there, -/
  notification_eq : ∀ i, readNotification w wc s i = s.notificationAt i
  /-- and the ends of the deadline table of the state. -/
  deadlines_eq : readDeadlines w wc = s.deadlines
  /-- The copies keep their shape, -/
  shaped : WaitsShaped wc
  /-- the buffer holds the key of each, so that they are never more than its items
  and room in the buffer is room for a copy, -/
  staged : WaitsStaged wc B
  /-- and it holds that of the ends of the deadline table once they have a
  copy. -/
  ends_staged : wc.changed = true → TAB ∈ B.keys
  /-- A wait set that is not current, that of a slot which is not allocated among
  them, registers no notification twice and has no links: a thread that has ended
  left the queues before its end. No entry reads the registrations of such a wait
  set; `WaitSetsLinked` speaks of them. -/
  stale_sets : ∀ i, let set := rawSet w wc i
    let held := fun (p : Nat) => set.positions.val[p]?.bind (·.held)
    ¬Current s .thread i (refOf set.thread) (s.threadRef i) →
      (∀ p q x y, held p = some x → held q = some y → x.source.kind = .Notification →
        y.source.kind = .Notification → x.source.object = y.source.object → p = q) ∧
      ∀ p x, held p = some x → x.links = UNLINKED

end Krepi.Statements.Waits
