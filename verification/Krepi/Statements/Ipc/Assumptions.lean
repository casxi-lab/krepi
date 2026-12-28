module

public import Krepi.Statements.Ipc.WriteSets
public import Krepi.SpecProperties.Context.Invariants

/-!
# IPC: the assumptions on the waits and on the scheduler

The entries of `ipc` call `begin`, `deliver`, `complete` and `source_ready` of
the module `waits` and `block`, `enqueue` and `requeue` of the module `scheduler`,
and `receive` calls `Completion::write` of the waits. The target `ipc` extracts all
eight, but no theorem of it states what they do: the target `waits` states the like
of its own generated definitions (`Krepi.Statements.Waits.Provided`), and the
scheduler has no specification. This module states of each what the entries need of
it, as a closed proposition on the generated definition, and the statement of an
entry takes those of the functions that the entry calls as its first premises. They
are assumptions, not statements: nothing here proves one, and a theorem of an entry
says no more than that the entry refines its specification if they hold.

The five on the waits are not the propositions of the same names in
`Krepi.Statements.Ipc.FromWaits`, which are those of the target `waits` word for
word and which the statements of a composition take. That each of those gives the
one here is for a theorem of this target to show.

**Why each has premises.** An assumption that is false makes every statement
that takes it empty, and each of these would be false without a premise: the
functions check the thread and its state, and give an error where the
specification of `ipc` has none. The documentation of each names what the code
does without its own premises. It does not repeat those that several share,
which exclude:

- `WaitsShaped` and `RunShaped`, an index of the copies that names a place
  beyond them, where the code fails;
- `WaitsStaged` and `RunStaged`, copies that are full without the key of the
  slot in the buffer: the code then loses the record, or writes it into the
  table;
- `Room`, a full buffer, which refuses a key while the code goes on and writes
  its copy, so that the buffer no longer holds the key of every copy;
- `WriteSetRepr`, a `B` that is not the buffer of the code;
- in `WaitsBegin` and `SchedulerBlock`, a slot number of 256 or more, whose
  record the code does not write. The others take the same bound of a thread
  whose record they change, which the entries give, though nothing shows that
  they need it.

**What they conclude.** The value returned, the records that the code reads
afterwards, and the keys staged, as a list in the order of the code
(`Ledger.Staged`), since the buffer of the specification keeps the order of its
items; the entries compare them as sets (`Stages`). The contracts of the two
components give the kinds of the keys and their largest number, not their order: a
change of the order in the code changes an assumption with it. Afterwards the
copies keep their shape and the buffer holds the key of each (`WaitsAfter`,
`RunAfter`), so that the next function finds the premises of the first.

**The ledger.** `block` and `requeue` charge the dispatch, and `enqueue` and
`requeue` read a credit. Their assumptions take as a premise that the function
of `ledger` succeeds, and name what it gives; `Krepi.Statements.Ipc.Ledger`
relates that to the specification, with the conditions on the times.

**What they leave open.** The run queues, with the class, the queue and the link
of a thread made ready or requeued; the slice left; the flag, the timer and the
deadline of a dispatch where a conclusion does not name them; the ends of the
deadline table, and the links in it but for those of a wait that begins, whose
keys are staged; and after `source_ready` the notifications, the links of the
registrations, and which positions beside that of the endpoint its report names.

The definitions compare references by the values that they stand for (`refOf`)
where they decide on them, since the generated types have no decidable equality;
two references that stand for one value are equal. The module does not import
`Krepi.Statements.Ipc.Premises`, which holds the premises of the entries, so
that the assumptions can be read, and refuted, alone.
-/

@[expose] public section

open Aeneas
open Aeneas.Std (U64)
open KrepiGen.Ipc
open Krepi.Spec
open Krepi.Spec.Ipc
open Krepi.Spec.Objects (WriteSet)
open Krepi.Statements.Ipc.Objects (refOf tableOf WriteSetRepr InPlace)

namespace Krepi.Statements.Ipc

/-! ## Threads and their records -/

/-- The reference `r` is that of a live thread of the object table `t`. For any
other the functions below that resolve their thread give `StaleReference` or
`WrongPool`. -/
def Live (t : objects.ObjectTable) (r : objects.ObjectRef) : Prop :=
  isOk ((tableOf t).resolve (refOf r) .thread) = true

/-- The wait of the thread `r` as the code reads it: that of the record of its
slot, or that of a new thread when the record is that of another thread. -/
def waitFor (w : waits.Waits) (wc : waits.WaitCopies) (r : objects.ObjectRef) : waits.Wait :=
  let x := (rawWait w wc r.slot.val).wait
  if refOf x.thread = refOf r then x else NEW

/-- The first position at which the thread `r` has registered the endpoint
`endpoint` in its wait set, none without one. -/
def registeredAt (w : waits.Waits) (wc : waits.WaitCopies) (r endpoint : objects.ObjectRef) :
    Option Nat :=
  (List.range 4).find? fun p => (heldAt w wc r p).any fun x =>
    match x.source.kind with
    | .Endpoint => refOf x.source.object == refOf endpoint
    | .Notification => false

/-- The wait set of the thread `r` is linked in the waiter queues: no two of its
positions register the same notification; and for each notification that it
registers, the thread before it and the one after it in the waiter queue,
where there is one, has a record that names its own slot and waits on a
notification or on its wait set. -/
def WaitSetLinked (w : waits.Waits) (wc : waits.WaitCopies) (r : objects.ObjectRef) : Prop :=
  (∀ p q x y, heldAt w wc r p = some x → heldAt w wc r q = some y →
    x.source.kind = .Notification → y.source.kind = .Notification →
    x.source.object = y.source.object → p = q) ∧
  ∀ p x j, heldAt w wc r p = some x → x.source.kind = .Notification →
    x.links.prev = some j ∨ x.links.next = some j →
    (rawWait w wc j.val).wait.thread.slot = j ∧
      ((rawWait w wc j.val).wait.kind = .Notification ∨
        (rawWait w wc j.val).wait.kind = .WaitSet)

/-! ## What stays and what is staged -/

/-- An entry that takes the object table by `&mut` leaves it: it returns the
table `t` itself, and a backward function that writes the storage in place. -/
def TableKept (t t' : objects.ObjectTable) (back : objects.ObjectTable → objects.ObjectTable) :
    Prop :=
  t' = t ∧ InPlace t back

/-- From the copies `wc` to `wc'` every wait record but that of slot `i` keeps
its links in the queue of its source and its wait, whose links in the deadline
table alone may change. -/
def LinksOnly (w : waits.Waits) (wc wc' : waits.WaitCopies) (i : Nat) : Prop :=
  ∀ j ≠ i, (rawWait w wc' j).queue = (rawWait w wc j).queue ∧
    ∃ links, (rawWait w wc' j).wait = { (rawWait w wc j).wait with deadlines := links }

/-- From the copies `wc` to `wc'` every wait set keeps its thread and, at each
position, whether it holds a registration and of which source. -/
def SetsKept (w : waits.Waits) (wc wc' : waits.WaitCopies) : Prop :=
  let sourceAt := fun (c : waits.WaitCopies) (j p : Nat) =>
    ((rawSet w c j).positions.val[p]?.bind (·.held)).map (·.source)
  ∀ j, (rawSet w wc' j).thread = (rawSet w wc j).thread ∧
    ∀ p, sourceAt wc' j p = sourceAt wc j p

/-- The scheduler record outside its copies is unchanged. -/
def RunRest (q q' : scheduler.RunQueues) : Prop :=
  q'.slice = q.slice ∧ q'.record = q.record ∧ q'.states = q.states

/-- The scheduling state of thread slot `i` keeps its reference and its state;
its class, its queue, its link and its slice left may change. -/
def RunSame (q q' : scheduler.RunQueues) (i : Nat) : Prop :=
  (rawState q' i).thread = (rawState q i).thread ∧ (rawState q' i).state = (rawState q i).state

/-- After a function of the waits that found the buffer `ws`, which stands for
`B`, and staged the keys `keys` in their order: `ws'` holds the items of `ws`
as they were and then the new ones, the copies `wc'` keep their shape, and the
buffer holds the key of each. -/
def WaitsAfter (ws ws' : objects.WriteSet) (B : WriteSet) (t : objects.ObjectTable)
    (keys : List Objects.Key) (wc' : waits.WaitCopies) : Prop :=
  Ledger.Staged ws ws' B (tableOf t) keys ∧ WaitsShaped wc' ∧
    WaitsStaged wc' (Ledger.stageEach B (tableOf t) keys)

/-- `WaitsAfter` for a function of the scheduler and its copies of the
scheduling states. -/
def RunAfter (ws ws' : objects.WriteSet) (B : WriteSet) (t : objects.ObjectTable)
    (keys : List Objects.Key) (q' : scheduler.RunQueues) : Prop :=
  Ledger.Staged ws ws' B (tableOf t) keys ∧ RunShaped q' ∧
    RunStaged q' (Ledger.stageEach B (tableOf t) keys)

/-! ## The waits -/

/-- The kind of the record of a wait that `begin` begins, of the same name. -/
def ipcKindOf : waits.IpcWait → waits.WaitKind
  | .Call => .Call
  | .Receive => .Receive

/-- `waits::begin(thread, kind, endpoint, entry, transfer, deadline, now)`, the
beginning of a wait: it succeeds; the record of the thread is a wait of the
kind on the endpoint, through the entry and the source of the transfer, at the
next generation, with the deadline, the form of six registers and no pause, in
no queue but, with a deadline, the deadline table; the other records change in
their links in that table alone; and the completion, the wait sets and the
notifications stay. It stages the thread slot and, with a deadline, the two
neighbours that the new record has in the table, the one before it first.

An assumption, for `call` and `receive`. It would be false of a thread that
waits or is paused, and with a deadline that is not later than `now`
(`InvalidState`); of a thread without a next generation
(`GenerationExhausted`); and of one that is not live. -/
def WaitsBegin : Prop :=
  Usize64 →
  ∀ (w : waits.Waits) (wc : waits.WaitCopies) (t : objects.ObjectTable) (ws : objects.WriteSet)
    (B : WriteSet) (thread : objects.ObjectRef) (kind : waits.IpcWait)
    (endpoint : objects.ObjectRef) (entry : capabilities.EntryRef)
    (transfer : Option capabilities.EntryRef) (deadline now : U64),
    let i := thread.slot.val
    let old := waitFor w wc thread
    WaitsShaped wc → WaitsStaged wc B → WriteSetRepr ws B → i < 256 → Live t thread →
    Room B [T i] (if deadline.val = 0 then 0 else 2) →
    old.kind = .None → old.pause = none → deadline.val = 0 ∨ now.val < deadline.val →
    old.generation.val < 2 ^ 64 - 1 →
    waits.begin w wc t ws thread kind endpoint entry transfer deadline now ⦃ r wc' t' back ws' =>
      r = .Ok () ∧ TableKept t t' back ∧ LinksOnly w wc wc' i ∧
        wc'.completion = wc.completion ∧ wc'.sets = wc.sets ∧
        wc'.notifications = wc.notifications ∧
        (∃ (generation : U64) (links : waits.Links),
          generation.val = old.generation.val + 1 ∧ (deadline.val = 0 → links = UNLINKED) ∧
          rawWait w wc' i =
            { wait :=
                { thread, kind := ipcKindOf kind, source := some endpoint,
                  entries := Std.Array.make 2#usize [some entry, transfer], generation, deadline,
                  form := .Six, pause := none, direct := UNLINKED, deadlines := links }
              queue := UNLINKED }) ∧
        WaitsAfter ws ws' B t (T i :: deadlineKeys (rawWait w wc' i).wait) wc' ⦄

/-- `waits::deliver(thread)`, the delivery of the queued call of the thread: it
succeeds, and takes the source of the transfer out of the entries of the wait.
The rest of the record, every other record, the completion, the wait sets and
the notifications stay. It stages the thread slot.

An assumption, for `receive`. It would be false of a thread that does not wait
in a call (`InvalidState`) and of one that is not live. -/
def WaitsDeliver : Prop :=
  Usize64 →
  ∀ (w : waits.Waits) (wc : waits.WaitCopies) (t : objects.ObjectTable) (ws : objects.WriteSet)
    (B : WriteSet) (thread : objects.ObjectRef),
    let i := thread.slot.val
    let x := waitFor w wc thread
    WaitsShaped wc → WaitsStaged wc B → WriteSetRepr ws B → i < 256 → Live t thread →
    Room B [T i] 0 → x.kind = .Call →
    waits.deliver w wc t ws thread ⦃ r wc' t' back ws' =>
      r = .Ok () ∧ TableKept t t' back ∧ (∀ j ≠ i, rawWait w wc' j = rawWait w wc j) ∧
        wc'.completion = wc.completion ∧ wc'.sets = wc.sets ∧
        wc'.notifications = wc.notifications ∧
        rawWait w wc' i =
          { rawWait w wc i with
            wait.entries := Std.Array.make 2#usize [x.entries.val.getD 0 none, none] } ∧
        WaitsAfter ws ws' B t [T i] wc' ⦄

/-- Whether the end of a wait of a call or of a receive with the outcome gives
the thread to make ready: not for a revocation, which pauses it, and not for a
kill. -/
def wakes : waits.Outcome → Bool
  | .Success _ => true
  | .Timeout => true
  | .PeerClosed => true
  | .Refused _ => true
  | .Revoked _ _ => false
  | .Cancelled => false

/-- The pause that the end of such a wait leaves: the entry of a revocation, and
none for any other outcome. -/
def pauseOf : waits.Outcome → Option capabilities.EntryRef
  | .Revoked entry _ => some entry
  | .Success _ => none
  | .Timeout => none
  | .PeerClosed => none
  | .Refused _ => none
  | .Cancelled => none

/-- The completion that the end of the wait `x` of `thread` leaves in the copies:
the outcome in the form of the wait, and none for a kill, which also takes away
a completion that they held. -/
def completionOf (thread : objects.ObjectRef) (x : waits.Wait) (outcome : waits.Outcome) :
    Option waits.Completion :=
  match outcome with
  | .Cancelled => none
  | .Success _ => some ⟨thread, outcome, x.form⟩
  | .Timeout => some ⟨thread, outcome, x.form⟩
  | .PeerClosed => some ⟨thread, outcome, x.form⟩
  | .Refused _ => some ⟨thread, outcome, x.form⟩
  | .Revoked _ _ => some ⟨thread, outcome, x.form⟩

/-- `waits::complete(thread, generation, outcome)`, the end of the wait of a
call or of a receive: it gives the thread when it is to be made ready; the
record keeps its fields but for the kind, now none, the pause of the outcome
and its links in the deadline table, and keeps its links in the queue of the
endpoint; the other records change in their links in the deadline table alone;
the copies hold the completion; and the wait sets and the notifications stay.
It stages the thread slot and the two neighbours of the wait in the deadline
table, none without a deadline.

An assumption, for every write entry but `init_endpoint`. It would be false of a
thread that does not wait, or whose wait has another generation, for which the
code writes nothing and gives none; of a wait on a notification or on a wait
set, whose end changes the links of other threads in the queue of their source
too; and of a thread that is not live. -/
def WaitsComplete : Prop :=
  Usize64 →
  ∀ (w : waits.Waits) (wc : waits.WaitCopies) (t : objects.ObjectTable) (ws : objects.WriteSet)
    (B : WriteSet) (thread : objects.ObjectRef) (generation : U64) (outcome : waits.Outcome),
    let i := thread.slot.val
    let x := waitFor w wc thread
    let keys := T i :: deadlineKeys x
    WaitsShaped wc → WaitsStaged wc B → WriteSetRepr ws B → i < 256 → Live t thread →
    Room B keys 0 → x.kind = .Call ∨ x.kind = .Receive → x.generation = generation →
    waits.complete w wc t ws thread generation outcome ⦃ r wc' t' back ws' =>
      r = .Ok (if wakes outcome then some thread else none) ∧ TableKept t t' back ∧
        LinksOnly w wc wc' i ∧ wc'.sets = wc.sets ∧ wc'.notifications = wc.notifications ∧
        (∃ links, rawWait w wc' i =
          { wait := { x with kind := .None, pause := pauseOf outcome, deadlines := links }
            queue := (rawWait w wc i).queue }) ∧
        wc'.completion = completionOf thread x outcome ∧ WaitsAfter ws ws' B t keys wc' ⦄

/-- `waits::source_ready(endpoint, thread)`, after a call has joined the queue
of the endpoint, whose bound thread is `thread`.

When the thread is live and waits on its wait set with the endpoint registered,
at the position `p` first, its wait ends: the entry gives the thread; its
record keeps its fields but for the kind, now none, the pause, now none, and
its links in the deadline table, and keeps its links in the queue of its source;
the completion is a success whose first value, the report, has the bit `p` and
whose other values are 0; every wait set keeps its thread and the sources of
its positions; and another record changes in its links in the deadline table
and, if it waits on a notification, in those in the queue of its source. It
stages the thread slot, then for each position in turn the two neighbours in
the waiter queue of the notification registered there, and last the two
neighbours in the deadline table (`noticeKeys`, `deadlineKeys`). Otherwise it
changes and stages nothing, and gives none or an error.

An assumption, for `call`. The first case would be false of a wait set that is
not linked (`WaitSetLinked`): a neighbour that waits in a call would lose its
links in the queue of its endpoint, a neighbour whose record names another slot
would have its registration written without a key, and a notification registered
twice would have its ends written without its key. The second case needs the
shape of the copies too, but is not known to need that the buffer holds their
keys. It takes no bound on the slot number: an endpoint may name as its bound
thread a reference to no thread, with any slot number. -/
def WaitsSourceReady : Prop :=
  Usize64 →
  ∀ (w : waits.Waits) (wc : waits.WaitCopies) (t : objects.ObjectTable) (ws : objects.WriteSet)
    (B : WriteSet) (endpoint thread : objects.ObjectRef),
    let i := thread.slot.val
    let x := waitFor w wc thread
    let keys := T i :: noticeKeys w wc thread ++ deadlineKeys x
    WaitsShaped wc → WaitsStaged wc B → WriteSetRepr ws B →
    (∀ p, i < 256 → Live t thread → x.kind = .WaitSet → registeredAt w wc thread endpoint = some p →
      WaitSetLinked w wc thread → Room B keys 0 →
      waits.source_ready w wc t ws endpoint thread ⦃ r wc' t' back ws' =>
        r = .Ok (some thread) ∧ TableKept t t' back ∧
          (∃ links, rawWait w wc' i =
            { wait := { x with kind := .None, pause := none, deadlines := links }
              queue := (rawWait w wc i).queue }) ∧
          (∃ report : U64, report.val.testBit p ∧ wc'.completion = some
            ⟨thread, .Success (Std.Array.make 5#usize [report, 0#u64, 0#u64, 0#u64, 0#u64]),
              x.form⟩) ∧
          SetsKept w wc wc' ∧
          (∀ j ≠ i,
            (∃ links, (rawWait w wc' j).wait =
              { (rawWait w wc j).wait with deadlines := links }) ∧
            ((rawWait w wc' j).queue = (rawWait w wc j).queue ∨
              (rawWait w wc j).wait.kind = .Notification)) ∧
          WaitsAfter ws ws' B t keys wc' ⦄) ∧
    (¬Live t thread ∨ x.kind ≠ .WaitSet ∨ registeredAt w wc thread endpoint = none →
      waits.source_ready w wc t ws endpoint thread ⦃ r wc' t' back ws' =>
        wc' = wc ∧ ws' = ws ∧ TableKept t t' back ∧ (r = .Ok none ∨ ∃ e, r = .Err e) ⦄)

/-! ## The scheduler -/

/-- `scheduler::block(now)`, the stop of the dispatch `d` by a call that blocks
its caller: with `l₁` and `ws₁` the ledger and the buffer that the charge of
`d` up to `now` leaves, it succeeds; the ledger is `l₁`; the state of the
thread of `d` is `Blocked`, without a link in a run queue; the scheduler record
has no dispatch and no timer, its flag is cleared, and its queues stay; and
every other scheduling state stays. Beside the keys of the charge, which `ws₁`
holds, it stages the slot of the thread and the scheduler record.

An assumption, for `call` and `receive`. It would be false without a dispatch
(`InvalidState`), and of a charge that gives an error, which the code returns,
or that does not return. -/
def SchedulerBlock : Prop :=
  Usize64 →
  ∀ (q : scheduler.RunQueues) (l : ledger.Ledger) (t : objects.ObjectTable)
    (ws : objects.WriteSet) (now : U64) (d : scheduler.Dispatch) (l₁ : ledger.Ledger)
    (ws₁ : objects.WriteSet) (B₁ : WriteSet),
    let i := d.thread.slot.val
    let keys := [T i, REC]
    RunShaped q → RunStaged q B₁ → q.copies.record.current = some d → i < 256 →
    WriteSetRepr ws₁ B₁ → Room B₁ keys 0 →
    ledger.charge_if l t ws (some ⟨d.thread, d.owner, d.start⟩) (.Slot .Thread d.thread.slot) now =
      .ok (.Ok (), l₁, ws₁) →
    scheduler.block q l t ws now ⦃ r q' l' ws' =>
      r = .Ok () ∧ l' = l₁ ∧ RunRest q q' ∧ (∀ j ≠ i, rawState q' j = rawState q j) ∧
        q'.copies.record =
          { q.copies.record with current := none, timer := none, flag := false } ∧
        (∃ left, rawState q' i =
          { rawState q i with state := .Blocked, next := none, left := left }) ∧
        RunAfter ws₁ ws' B₁ t keys q' ⦄

/-- `scheduler::enqueue(thread, now)`, the readiness of a blocked thread whose
wait has ended: it succeeds; the thread is `Ready`; every other scheduling
state keeps its reference and its state; and the dispatch and the timer stay.
It stages the slot of the thread, then a thread slot or the scheduler record,
and the scheduler record. The second is that of the last thread of the run
queue that the thread joins, or the record for an empty queue; the assumption
does not say which it is.

An assumption, for every write entry but `init_endpoint`. It would be false of a
thread in another state than `Blocked`, a new or a removed one among them, and
of a slot whose state is that of another thread (`InvalidState`); and of a
thread whose credit `ledger::available` does not give, since the thread is not
live or the code fails. -/
def SchedulerEnqueue : Prop :=
  Usize64 →
  ∀ (q : scheduler.RunQueues) (l : ledger.Ledger) (t : objects.ObjectTable)
    (ws : objects.WriteSet) (B : WriteSet) (thread : objects.ObjectRef) (now : U64)
    (credit : ledger.Available),
    let i := thread.slot.val
    RunShaped q → RunStaged q B → WriteSetRepr ws B → i < 256 → Room B [T i, REC] 1 →
    ledger.available l t thread now = .ok (.Ok credit) →
    (rawState q i).thread = thread → (rawState q i).state = .Blocked →
    scheduler.enqueue q l t ws thread now ⦃ r q' ws' =>
      r = .Ok () ∧ RunRest q q' ∧
        q'.copies.record.current = q.copies.record.current ∧
        q'.copies.record.timer = q.copies.record.timer ∧
        (rawState q' i).thread = thread ∧ (rawState q' i).state = .Ready ∧
        (∀ j ≠ i, RunSame q q' j) ∧
        ∃ last, (last = REC ∨ ∃ j, last = T j) ∧ RunAfter ws ws' B t [T i, last, REC] q' ⦄

/-- `scheduler::requeue(thread, now)`, after a loan or a withdrawal has changed
the context of the thread, whose credit `ledger::available` gives as `credit`.

- The thread runs, and `d` is its dispatch: with `l₁` and `ws₁` the ledger and
  the buffer that the charge of `d` up to `now` leaves, it succeeds; the ledger
  is `l₁`; the dispatch goes on from `now` with the owner and the class of
  `credit`, the flag is set, and the rest of the scheduler record stays; and
  every scheduling state keeps its reference and its state. Beside the keys of
  the charge it stages the slot of the thread and the scheduler record.
- The thread is ready: it succeeds; the ledger and the dispatch stay, and every
  scheduling state keeps its reference and its state. It stages the slot of the
  thread, then twice a thread slot or the scheduler record, and the scheduler
  record. The two are those of the thread before it in its queue and of the last
  thread of its new queue; the assumption does not say which they are.
- Any other state, or that of another thread: it gives `InvalidState`, and the
  scheduler record and the ledger stay. It stages the slot of the thread and the
  scheduler record all the same.

An assumption, for `receive`, `reply`, `settle`, `reply_deleted` and
`drain_step`. Without the success of `available` each case would be false: the
code reads the credit before it looks at the state, and fails on a period of 0
and on an end of the period beyond 64 bits; and a thread that is not live gives
its error. The first case would be false without a dispatch, and of a charge
that gives an error or does not return. That the dispatch of a thread that runs
is its own the entries give: the code charges the present dispatch without the
comparison, and the specification that of the thread alone. The room in the
third case, which writes no copy, is not known to be needed. -/
def SchedulerRequeue : Prop :=
  Usize64 →
  ∀ (q : scheduler.RunQueues) (l : ledger.Ledger) (t : objects.ObjectTable)
    (ws : objects.WriteSet) (thread : objects.ObjectRef) (now : U64) (credit : ledger.Available),
    let i := thread.slot.val
    let x := rawState q i
    let keys := [T i, REC]
    RunShaped q → i < 256 → ledger.available l t thread now = .ok (.Ok credit) →
    (∀ d l₁ ws₁ B₁, x.thread = thread → x.state = .Running →
      q.copies.record.current = some d → d.thread = thread → RunStaged q B₁ →
      WriteSetRepr ws₁ B₁ → Room B₁ keys 0 →
      ledger.charge_if l t ws (some ⟨d.thread, d.owner, d.start⟩) (.Slot .Thread thread.slot) now =
        .ok (.Ok (), l₁, ws₁) →
      scheduler.requeue q l t ws thread now ⦃ r q' l' ws' =>
        r = .Ok () ∧ l' = l₁ ∧ RunRest q q' ∧ (∀ j, RunSame q q' j) ∧
          q'.copies.record =
            { q.copies.record with
              flag := true
              current := some
                { d with owner := credit.owner, start := now, «class» := credit.effective } } ∧
          RunAfter ws₁ ws' B₁ t keys q' ⦄) ∧
    (∀ B, x.thread = thread → x.state = .Ready → RunStaged q B → WriteSetRepr ws B →
      Room B keys 2 →
      scheduler.requeue q l t ws thread now ⦃ r q' l' ws' =>
        r = .Ok () ∧ l' = l ∧ RunRest q q' ∧ (∀ j, RunSame q q' j) ∧
          q'.copies.record.current = q.copies.record.current ∧
          ∃ before last, (before = REC ∨ ∃ j, before = T j) ∧ (last = REC ∨ ∃ j, last = T j) ∧
            RunAfter ws ws' B t [T i, before, last, REC] q' ⦄) ∧
    (∀ B, x.thread ≠ thread ∨ x.state = .New ∨ x.state = .Blocked ∨ x.state = .Removed →
      WriteSetRepr ws B → Room B keys 0 →
      scheduler.requeue q l t ws thread now ⦃ r q' l' ws' =>
        r = .Err .InvalidState ∧ q' = q ∧ l' = l ∧ Ledger.Staged ws ws' B (tableOf t) keys ⦄)

/-! ## The write of a completion -/

/-- The bounds of the EL0 window as those of the specification of the context
component. -/
def boundsOf (b : context.Bounds) : Context.Bounds :=
  ⟨word64 b.code_start, word64 b.code_len, word64 b.stack_start, word64 b.stack_len⟩

/-- The bounds are well formed: neither range is empty, each is aligned, and
each ends within 64 bits. -/
def BoundsWellFormed (b : context.Bounds) : Prop := (boundsOf b).WellFormed

/-- `Completion::write(context, bounds, code)`, the write of the results of an
ended wait into the saved context of its thread: it returns. The assumption
does not say what it writes, nor that it writes: the code leaves a context that
it refuses as it is, and reports nothing.

An assumption, for `receive`. Without the premise it would be false: the check
of the context adds the start and the length of a range, and the code fails
where the sum leaves 64 bits. -/
def CompletionWriteReturns : Prop :=
  Usize64 →
  ∀ (d : waits.Completion) (c : context.Context) (bounds : context.Bounds) (code : U64),
    BoundsWellFormed bounds → waits.records.Completion.write d c bounds code ⦃ _ => True ⦄

end Krepi.Statements.Ipc
