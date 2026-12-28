module

public import Krepi.Statements.Waits.Copies
public import Krepi.Spec.Ipc.Call
public import Krepi.SpecProperties.Context.Invariants

/-!
# Waits: what the target `ipc` assumes of the waits

Five propositions about the generated definitions of this target, one for each
function of the waits that the entries of `ipc` call: `begin`, `deliver`,
`complete`, `source_ready` and `Completion::write`. The statements of the target
`ipc` take the propositions of the same names, in
`Krepi.Statements.Ipc.Assumptions`, as premises about its own generated
definitions of these functions. The text of each proposition here is that of its
namesake there, and the definitions below and in `Krepi.Statements.Waits.Copies`
are those of the same names of that target; the module documentation there says
why each has its premises. A change of one is a change of the other. The copy is
necessary because a module of statements imports the generated definitions of one
target alone (`Krepi.Statements.Basic`), so that a proof here is one about the
definitions of this target and proves no assumption of `ipc` by itself.

`Krepi.Statements.Ipc.FromWaits` holds a second copy, the text here word for word
over the definitions of the target `ipc`, for the statements of a composition. A
change here is a change of that copy too.

**Beside the refinement.** Each function has a refinement statement of its own as
well. The first four propositions do not follow from those: they take neither a
state of the specification nor an invariant, only that the copies keep their
shape, that the buffer holds their keys and what they say of the thread. They
give of the records of the code what `ipc` reads: the record of the thread, what
stays of every other record, the completion, and the keys in the order in which
they are staged. They do not give which error a refusal has, the ends of the
deadline table, the links that an insertion or a removal leaves at the other
threads and, of `source_ready`, the notifications and the other bits of the report:
the refinement statements do. The last proposition follows from the refinement of
`Completion::write`, and says only that the function returns.

The module imports of the specifications only what the propositions name, and
none of the waits component: it states what the code does to the records of the
code. The definitions compare references by the values that they stand for
(`refOf`) where they decide on them, since the generated types have no decidable
equality; two references that stand for one value are equal.
-/

@[expose] public section

open Aeneas
open Aeneas.Std (U64)
open KrepiGen.Waits
open Krepi.Spec
open Krepi.Spec.Ipc
open Krepi.Spec.Objects (WriteSet)
open Krepi.Statements.Waits.Objects (refOf tableOf WriteSetRepr InPlace)

namespace Krepi.Statements.Waits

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

/-- After a function of the waits that found the buffer `ws`, which stands for
`B`, and staged the keys `keys` in their order: `ws'` holds the items of `ws`
as they were and then the new ones, the copies `wc'` keep their shape, and the
buffer holds the key of each. -/
def WaitsAfter (ws ws' : objects.WriteSet) (B : WriteSet) (t : objects.ObjectTable)
    (keys : List Objects.Key) (wc' : waits.WaitCopies) : Prop :=
  Staged ws ws' B (tableOf t) keys ∧ WaitsShaped wc' ∧
    WaitsStaged wc' (stageEach B (tableOf t) keys)

/-! ## The four entries -/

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

The statements of `call` and `receive` assume it. Without its premises it would be
false of a thread that waits or is paused, and with a deadline that is not later
than `now` (`InvalidState`); of a thread without a next generation
(`GenerationExhausted`); and of one that is not live.
Feature: `krepi.kernel.waits`. -/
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

The statement of `receive` assumes it. Without its premises it would be false of a
thread that does not wait in a call (`InvalidState`) and of one that is not live.
Feature: `krepi.kernel.waits`. -/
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

The statements of `ipc` for every write entry but `init_endpoint` assume it. Without
its premises it would be false of a thread that does not wait, or whose wait has
another generation, for which the code writes nothing and gives none; of a wait on a
notification or on a wait set, whose end changes the links of other threads in the
queue of their source too; and of a thread that is not live.
Feature: `krepi.kernel.waits`. -/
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

The statement of `call` assumes it. Without its premises the first case would be
false of a wait set that is not linked (`WaitSetLinked`): a neighbour that waits in
a call would lose its links in the queue of its endpoint, a neighbour whose record
names another slot would have its registration written without a key, and a
notification registered twice would have its ends written without its key. The
second case needs the shape of the copies too, but is not known to need that the
buffer holds their keys. It takes no bound on the slot number: an endpoint may name
as its bound thread a reference to no thread, with any slot number.
Feature: `krepi.kernel.waits`. -/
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

/-! ## The write of a completion -/

/-- The bounds of the EL0 window as those of the specification of the context
component. -/
def boundsOf (b : context.Bounds) : Context.Bounds :=
  ⟨word64 b.code_start, word64 b.code_len, word64 b.stack_start, word64 b.stack_len⟩

/-- The bounds are well formed: neither range is empty, each is aligned, and
each ends within 64 bits. -/
def BoundsWellFormed (b : context.Bounds) : Prop := (boundsOf b).WellFormed

/-- `Completion::write(context, bounds, code)`, the write of the results of an
ended wait into the saved context of its thread: it returns. It does
not say what the function writes, nor that it writes: the code leaves a context that
it refuses as it is, and reports nothing. `CompletionWrite` of
`Krepi.Statements.Waits.Results` says both.

The statement of `receive` assumes it. Without the premise it would be false: the
check of the context adds the start and the length of a range, and the code fails
where the sum leaves 64 bits.
Feature: `krepi.kernel.waits`. -/
def CompletionWriteReturns : Prop :=
  Usize64 →
  ∀ (d : waits.Completion) (c : context.Context) (bounds : context.Bounds) (code : U64),
    BoundsWellFormed bounds → waits.records.Completion.write d c bounds code ⦃ _ => True ⦄

end Krepi.Statements.Waits
