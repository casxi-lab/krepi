module

public import Krepi.Spec.BudgetLedger.Ledger
public import Krepi.Spec.Creation.Plans

/-!
# Creation: `spawn_commit` and `acknowledge`

The commit of a staged creation and the round trip of its plans
(`docs/domains/objects-capabilities/creation/contract.md`, `Child processes`, The
commit; `Initial capabilities`; `Quotas and admission`).

The commit makes its checks on the state in which it runs, those of the staging
whose outcome can have changed among them, and composes them with those of the
step `Commit` of `loader::validate` by the places of the errors: a multiple of 4
with the form of the arguments; a staged creation, a segment and an entry in an RX
segment with the object state, after the process of `create`; and the limit of
private pages with the caller's quota, after the shares. Then one transaction
makes, in this order: the objects, the charges, the splits and the first
capabilities (`Krepi.Spec.Creation.FirstCaps`); the charge of the dispatch up to
`now`, a step of the composed layer of the budget-ledger component, when the
thread of the creator owns the context of the dispatch; the admission of the new
thread, the next step of that layer; the state of the new process, linked last
among the children of its creator; and the ASID, the address space and the frames,
whose takes follow the write-back and cannot fail. The record keeps what was
staged and gains the cursor, and the commit gives its first plan.

The transaction is one abstract step. Whether the occupation of the slots and the
admission of the thread share a write set is a matter of the implementation; the
items that the step may change are those of `State.commitKeys`.

Three process slots change their links: that of the creator, that of the child and
that of the former last child of the creator. They differ on the states of the
kernel: the slot of the child is free before the commit, and the two others are
allocated; and the former last child is owned by the creator, whose own owner is
the kernel domain or another process, so that no process is its own child.
-/

@[expose] public section

namespace Krepi.Spec.Creation

open Krepi.Spec.Objects (ObjectRef)
open Krepi.Spec.BudgetLedger (Class PerClass)
open Krepi.Spec.Context (Context)

/-! ## The errors of the composed components -/

/-- An error of the step `Commit` of `loader::validate` for the entry `entry` as
`spawn_commit` returns it: `Entry` by the place of its check, the form or the
object state, and `Capacity` as that of a plan without a segment. The step gives
none of the others. -/
def Error.ofCommit (entry : UInt64) : Loader.Error → Error
  | .entry => if entry.toNat % 4 ≠ 0 then .entryAlignment else .entrySegment
  | .capacity => .noSegment
  | e => .ofSegment e

/-- An error of a step of the composed layer of the budget-ledger component, which
none gives after the checks of a creation. -/
def Error.ofLedger : BudgetLedger.StepError → Error
  | .ledger e => .ledger e
  | .object e => .capability (.object e)
  | .classAboveCreator => .classRejected
  | .noCreator | .childrenLive | .contextLent | .noLoan => .invalidState

/-- The check of the loading component whose error is `e`, at its place among
those of a commit: it fails when `e` is the error that the step of `validate`
gives. A check that fails before it has stopped the commit at its own place. -/
def raise (step : Except Error α) (e : Error) : Except Error Unit :=
  match step with
  | .error f => if f = e then .error e else .ok ()
  | .ok _ => .ok ()

/-! ## The checks of the commit -/

/-- The arguments of `spawn_commit` in the order of its registers: the handle of
the creation right, the address of the first instruction of the child, the packed
class and ceiling, and the amounts of the classes control, interactive and
background. -/
structure CommitArguments where
  create : UInt64
  entry : UInt64
  classAndCeiling : UInt64
  amounts : PerClass UInt64
  deriving DecidableEq, Repr, Inhabited

/-- The lookups of the sources of the grants, in the order in which they were
staged: the slot and the entry of each source, or the error of the earliest place,
and at the same place that of the first of them. -/
def Core.lookupSources (c : Core) (creator : ObjectRef) :
    List Grant → Except Error (List (Nat × Capabilities.Entry))
  | [] => .ok []
  | g :: gs =>
    (both (c.lookupSource creator g.source g.rights) (c.lookupSources creator gs)).map
      fun (e, es) => e :: es

/-- What the checks of a commit fix: what was staged, the class and the ceiling of
the thread of the child, the private pages of its image and the index of its
ASID. -/
structure Checked where
  staged : Staged
  cls : Class
  ceiling : Class
  pages : Nat
  asid : Nat
  deriving DecidableEq, Repr, Inhabited

/-- The checks of `spawn_commit` in their order (`The commit`, Checks, 1 to 5), for
the creator `creator` whose thread `thread` makes the call. -/
def State.spawnCommitChecks (s : State) (decode : ClassDecoding) (creator thread : ObjectRef)
    (a : CommitArguments) : Except Error Checked := do
  let c := s.core
  let record := (s.recordAt creator).staging
  let loading :=
    (Loader.commitStep (record.map (·.plan)) a.entry s.limits).mapError (.ofCommit a.entry)
  -- 1. The form of the arguments.
  let some (cls, ceiling) := classAndCeiling decode a.classAndCeiling | throw .invalidClass
  if !BudgetLedger.amountsValid cls a.amounts then throw .invalidConfiguration
  raise loading .entryAlignment
  -- 2. The lookups of `create` and of the sources of the grants.
  let (own, sources) ← both (c.lookupCreate creator a.create)
    (c.lookupSources creator ((record.map (·.grants)).getD []))
  -- 3. Object state.
  checkOwn creator own
  let some staged := record | throw .notStaged
  raise loading .noSegment
  raise loading .entrySegment
  c.checkTargets creator staged.request.processSlot staged.request.threadSlot
  -- 4. The caller's quota. The limit of private pages is the last check of the step.
  c.checkShares creator staged.request.shares
  let pages ← loading
  if staged.request.shares.loadedPages.toNat < pages then throw .imageShare
  c.checkClasses thread cls ceiling
  c.checkAmounts thread a.amounts
  -- 5. Shared capacity.
  let _ ← c.choosePool .process
  let _ ← c.choosePool .thread
  let asid ← c.chooseAsid
  c.checkFrames pages
  sources.forM (c.checkDepth creator)
  pure ⟨staged, cls, ceiling, pages, asid⟩

/-! ## The state of a new process -/

/-- The links of `lifecycle::init` for the process of slot `child`, created by that
of slot `creator`: the child without a child, after the former last child; the
former last child, if any, before the child; and the creator with the child as its
last child, and as its first when it had none. -/
def Core.linkChild (c : Core) (creator child : Nat) : Core :=
  let own := c.linksAt creator
  let links := c.links.set child ⟨none, none, own.last, none⟩
  let links := match own.last with
    | some l => links.modify l ({ · with next := some child })
    | none => links
  { c with links := links.set creator { own with first := own.first.or (some child)
                                                 last := some child } }

/-- The state of the new process `p` and of its thread `t`, but for the links of
`p`: `p` alive, by `lifecycle::init`; `p` as the process of `t`, which the
occupation of the thread slot writes; `t` ready, by `scheduler::admit`; and the
address space of `p` with the ASID of the index `asid`, taken at its next
generation. -/
def Core.start (c : Core) (p t : ObjectRef) (asid : Nat) : Core :=
  let generation := (c.asids.getD asid default).generation + 1
  { c with
    alive := c.alive.set p.slot.toNat true
    processOf := c.processOf.set t.slot.toNat (some p)
    ready := c.ready.set t.slot.toNat true
    asids := c.asids.set asid ⟨true, generation⟩
    spaces := c.spaces.set p.slot.toNat (some ⟨asid + 1, generation⟩) }

/-- `scheduler::requeue` of the current thread at `now` when the thread `thread` of
the creator owns the context of the dispatch: the charge of the dispatch up to
`now` to its owner, a step of the composed layer of the budget-ledger component,
and the dispatch continued from `now`. Without such a dispatch nothing changes. -/
def Core.requeue (c : Core) (thread : ObjectRef) (now : UInt64) : Except Error Core :=
  match c.dispatch with
  | some d =>
    if d.owner = thread then do
      let ledger ← (c.ledger.account (.charge d.thread d.owner d.since now)).mapError .ofLedger
      pure { c with ledger, dispatch := some { d with since := now } }
    else pure c
  | none => pure c

/-- The transaction of a commit, on what its checks have fixed: the state, and the
references of the child and of its thread with the handles of the new capabilities
of the creator's table. After the checks it does not fail (`Errors`,
Totality). -/
def Core.makeChild (c : Core) (creator thread : ObjectRef) (k : Checked)
    (amounts : PerClass UInt64) (now : UInt64) : Except Error (Core × FirstCaps.Spawned) := do
  let r := k.staged.request
  let (caps, new) ← (FirstCaps.spawnCommit c.caps creator
    { processSlot := r.processSlot, threadSlot := r.threadSlot, processMask := r.processMask
      threadMask := r.threadMask, shares := r.shares, pages := UInt64.ofNat k.pages
      grants := k.staged.grants }).mapError .capability
  let c ← c.requeue thread now
  let ledger ← (c.ledger.spawn thread new.thread.slot (.process creator) k.cls amounts k.ceiling
    now).mapError .ofLedger
  let c := ({ c with caps, ledger }.linkChild creator.slot.toNat new.child.slot.toNat).start
    new.child new.thread k.asid
  pure ({ c with freeFrames := c.freeFrames - k.pages }, new)

/-! ## `spawn_commit` -/

/-- `creation::spawn_commit(create, entry, class_and_ceiling, amount_control,
amount_interactive, amount_background)` of the thread `thread` of the process
`creator`, at the time `now` that the dispatch read on entry: the child of the
staging record of the creator, and the first plan of the commit. The record keeps
what was staged and holds the cursor beside it. -/
def State.spawnCommit (s : State) (decode : ClassDecoding) (creator thread : ObjectRef)
    (a : CommitArguments) (now : UInt64) (armed : Bool) : Except Error (State × Step) := do
  let k ← s.spawnCommitChecks decode creator thread a
  let (core, new) ← s.core.makeChild creator thread k a.amounts now
  if armed then throw .injectedFault
  pure ({ s with core }.setRecord creator ⟨some k.staged, some ⟨new.child, a.entry, 0, none⟩⟩,
    .plan .cloneKernel)

/-! ## `acknowledge` -/

/-- `address_space::ROOT_STACK_TOP`, the end of the initial stack of the root. -/
def ROOT_STACK_TOP : UInt64 := 0x4000200000

/-- The thread of the process `p`, by its slot: the thread whose process is `p`.
A process has one thread, created with it. -/
def Core.threadOf (c : Core) (p : ObjectRef) : Option Nat := c.processOf.findIdx? (· == some p)

/-- The state with the saved context of the thread of the process `p` replaced. -/
def Core.setContext (c : Core) (p : ObjectRef) (context : Context) : Core :=
  match c.threadOf p with
  | some t => { c with contexts := c.contexts.set t (some context) }
  | none => c

/-- The handle of the capability in slot `slot` of the table of `p`. -/
def Core.handleAt (c : Core) (p : ObjectRef) (slot : UInt64) : UInt64 :=
  Capabilities.Handle.make slot.toNat (c.caps.state.view p slot.toNat).generation.toNat

/-- `creation::acknowledge(process)`, after the plan in flight has been executed,
for the process whose staging record holds the cursor: the caller of the commit, or
the root at its boot. It gives the next plan and advances the cursor; or, after the
last plan, it writes the initial context of the new thread, whose stack pointer is
the end of the initial stack, empties the whole record and gives the result, the
handles of the two capabilities of the creator's table for a commit. A process
without a cursor is refused (`InvalidState`), and so is a reference that is not
live, which names no cursor. It has no fault-injection point. -/
def State.acknowledge (s : State) (process : ObjectRef) : Except Error (State × Step) := do
  if !(s.core.table.resolve process .process).isOk then throw .invalidState
  let r := s.recordAt process
  let some cursor := r.cursor | throw .invalidState
  match r.next s.limits with
  | some p =>
    pure (s.setRecord process { r with cursor := some { cursor with step := cursor.step + 1 } },
      .plan p)
  | none =>
    let finish (top : UInt64) : State :=
      { s with core := s.core.setContext cursor.process (Context.new cursor.entry top) }.setRecord
        process .empty
    match cursor.root, r.staged with
    | some _, _ => pure (finish ROOT_STACK_TOP, .root)
    | none, some t =>
      pure (finish (UInt64.ofNat s.limits.top), .child
        (s.core.handleAt process t.request.processSlot)
        (s.core.handleAt process t.request.threadSlot))
    | none, none => throw .invalidState

/-! ## The items of the write set of a commit -/

/-- The items of the copy of a grant into the table of the process of slot `child`
(`The write set of a commit`): the new entry, its source, the entry last derived
from its source before it, and the object slot of its object. -/
def Core.grantKeys (c : Core) (creator : ObjectRef) (child : Nat) (g : Grant) : List Key :=
  match c.lookupSource creator g.source g.rights with
  | .ok (i, e) =>
    [.entry child g.slot.toNat, .entry creator.slot.toNat i] ++
      (if c.caps.state.live e.lastChild then
        [.entry e.lastChild.process.toNat e.lastChild.slot.toNat] else []) ++
      (e.kind.pool?.map (.slot · e.object.slot.toNat)).toList
  | .error _ => []

/-- The items of the write set of a commit, each once (`The write set of a
commit`), none when a check fails. The slot of the last thread of the queue of the
class of the new thread, which `scheduler::admit` changes when that queue is not
empty, is the item `queueTail`, since the state has no order of the queues. -/
def State.commitKeys (s : State) (decode : ClassDecoding) (creator thread : ObjectRef)
    (a : CommitArguments) : List Key :=
  let c := s.core
  match s.spawnCommitChecks decode creator thread a, c.choosePool .process,
      c.choosePool .thread with
  | .ok k, .ok p, .ok t =>
    let r := k.staged.request
    let ci := creator.slot.toNat
    let pi := p.toNat
    let charged : List Key := match c.dispatch with
      | some d => if d.owner = thread then
          [.classLedger (c.ledger.state.recordAt thread.slot.toNat).cls,
            .slot .thread d.thread.slot.toNat] else []
      | none => []
    let queued := (List.range c.ready.length).any fun i =>
      c.ready.getD i false && (c.ledger.state.recordAt i).effective == k.cls
    let keys : List Key :=
      [.slot .process ci, .slot .process pi, .slot .thread t.toNat, .counts .process,
        .counts .thread, .entry ci r.processSlot.toNat, .entry ci r.threadSlot.toNat] ++
      (if r.processMask ≠ 0 then [.entry pi PROCESS_SLOT.toNat] else []) ++
      (if r.threadMask ≠ 0 then [.entry pi THREAD_SLOT.toNat] else []) ++
      k.staged.grants.flatMap (c.grantKeys creator pi) ++
      [.slot .thread thread.slot.toNat, .scheduler, .vmHead pi] ++
      (if queued then [.queueTail k.cls] else []) ++ charged ++
      ((c.linksAt ci).last.map (Key.slot .process)).toList
    keys.eraseDups
  | _, _, _ => []

end Krepi.Spec.Creation
