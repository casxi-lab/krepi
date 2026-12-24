module

public import Krepi.SpecProperties.Creation.Invariants
public import Krepi.SpecProperties.Loader.Rules

/-!
# Creation: the order of errors

For each of the nine entries of the component, one table of its checks in their
order, each row a condition under which the check fails, stated on the state and the
arguments, and the error that it gives; and the property `ErrorsAsListed`, that an
entry gives an error exactly when it is that of the first row whose condition holds
(`docs/domains/objects-capabilities/creation/contract.md`, `Errors`, with the lists of
checks of `Endpoints`, `Notifications`, `Child processes`, `Initial capabilities` and
`The boot of the root`). So an entry succeeds exactly when no row holds.

The rows are written from the contract and use none of the check functions of the
specification of this component. The checks that belong to other components are their
functions: the lookup and the check of a target slot of the capabilities component,
whose errors a table lists one by one, at the place of each, and the rules of a segment
and of a commit of the loading component (`Krepi.SpecProperties.Loader.Rules`). Where
an entry makes several lookups, the errors of handle resolution of all of them come
first, then those of rights, and then those of object state, and at one place the
lookup of `create` first.

A row holds whatever the rows before it are, so a condition that reads the entry or
the process of an earlier lookup is stated for a lookup that fails as well; no such
value matters. The injected fault of a test build is in no table: the entries are
taken without it here, and `RefusalChangesNothing` states where it comes.

Beside the tables the module has the staging record as the contract gives it, which the
other properties take as well: what the record of a process stages (`stagedBy`), the state
with another record of a process (`staging`), and what `spawn_begin` stages (`begun`); and
what a commit makes of it: the child (`childOf`), the order of its initial capabilities
(`initialSlots`) and the fields that the commit writes (`unlinked`, `committed`).
-/

@[expose] public section

namespace Krepi.SpecProperties.Creation

open Krepi.Spec
open Krepi.Spec.Creation
open Krepi.Spec.Capabilities (CapabilityError Checks Entry)
open Krepi.Spec.BudgetLedger (Class)
open Krepi.Spec.Objects (Item ItemQuota ObjectRef Pool)

/-! ## The rows -/

/-- The error of the first row of a table whose condition holds, none when none does. -/
def firstBroken (table : List (Bool × Error)) : Option Error := (table.find? (·.1)).map (·.2)

/-- Whether a check of the capabilities component gives the error `e`. -/
def fails {α : Type} (r : Except CapabilityError α) (e : CapabilityError) : Bool :=
  match r with
  | .error f => f == e
  | .ok _ => false

/-- The rows of a lookup: at handle resolution, at rights and at object state. -/
def resolutionRows {α : Type} (r : Except CapabilityError α) : List (Bool × Error) :=
  [(fails r .invalidHandle, .invalidHandle), (fails r .noCapability, .noCapability),
    (fails r .staleHandle, .staleHandle), (fails r .wrongType, .wrongType),
    (fails r .staleReference, .staleReference)]
@[inherit_doc resolutionRows] def rightsRows {α : Type} (r : Except CapabilityError α) :
    List (Bool × Error) := [(fails r .permissionDenied, .permissionDenied)]
@[inherit_doc resolutionRows] def pendingRows {α : Type} (r : Except CapabilityError α) :
    List (Bool × Error) :=
  [(fails r .revocationPending, .revocationPending), (fails r .transferPending, .transferPending)]

/-- The rows of a slot of the table of `p` that a creation is to fill. -/
def targetRows (c : Core) (p : ObjectRef) (slot : Nat) : List (Bool × Error) :=
  let r := c.caps.state.checkTarget p slot
  [(fails r .slotOccupied, .slotOccupied), (fails r .generationExhausted, .slotGenerationExhausted)]

/-- The limit and the usages of item `i` of the record in the slot of the process `p`. -/
def quotaOf (c : Core) (p : ObjectRef) (i : Item) : ItemQuota :=
  ((c.table.slot? .process p.slot.toNat).map (·.record.get i)).getD .zero

/-- The rows of the caller's quota for amounts of items: each beyond the limit. -/
def quotaRows (c : Core) (p : ObjectRef) (amounts : List (Item × Nat)) : List (Bool × Error) :=
  amounts.map fun (i, n) =>
    ((quotaOf c p i).limit.toNat < (quotaOf c p i).ordinary.toNat + n, .quotaExceeded)

/-- The row of a pool: no slot of its ordinary range is free. -/
def poolRow (c : Core) (q : Pool) : Bool × Error :=
  ((List.range (c.table.capacity q - c.table.reserve q)).all
    fun i => !(c.table.slot? q i).any (·.isFree), .poolExhausted)

/-! ## The tables -/

/-- `create_endpoint` (`Endpoints`, Checks). -/
def createEndpointTable (s : State) (caller : ObjectRef) (create thread slot : UInt64) :
    List (Bool × Error) :=
  let c := s.core
  let own := c.caps.state.lookupFor caller create .create
  let bound := c.caps.state.lookupFor caller thread .bindReceiver
  let process := (bound.toOption.bind fun f => c.processOf[f.object.slot.toNat]?).join
  List.flatten [[(c.caps.state.slots ≤ slot.toNat, .invalidSlot)],
    resolutionRows own, resolutionRows bound, rightsRows own, rightsRows bound,
    pendingRows own, pendingRows bound,
    [(own.toOption.map (·.object) ≠ some caller, .notOwnProcess),
      (!process.any fun p => c.objectAt .process p.slot.toNat == some p &&
        c.alive[p.slot.toNat]? == some true, .processNotAlive)],
    targetRows c caller slot.toNat, quotaRows c caller [(.endpoints, 1)], [poolRow c .endpoint]]

/-- `create_notification` (`Notifications`, Checks). -/
def createNotificationTable (s : State) (caller : ObjectRef) (create slot : UInt64) :
    List (Bool × Error) :=
  let c := s.core
  let own := c.caps.state.lookupFor caller create .create
  List.flatten [[(c.caps.state.slots ≤ slot.toNat, .invalidSlot)],
    resolutionRows own, rightsRows own, pendingRows own,
    [(own.toOption.map (·.object) ≠ some caller, .notOwnProcess)],
    targetRows c caller slot.toNat, quotaRows c caller [(.notifications, 1)],
    [poolRow c .notification]]

/-- `spawn_begin` (`Child processes`, Staging, Checks). The fields are written by their bits;
the two rows of the fixed slots never decide. -/
def spawnBeginTable (s : State) (caller : ObjectRef)
    (create slotsAndMasks pageShares objectShares image : UInt64) : List (Bool × Error) :=
  let c := s.core
  let slots := c.caps.state.slots
  let own := c.caps.state.lookupFor caller create .create
  let r := slotsAndMasks.toNat
  let o := objectShares.toNat
  let processSlot := r % 2 ^ 16
  let threadSlot := r / 2 ^ 16 % 2 ^ 16
  List.flatten [[(2 ^ 42 ≤ r ∨ 2 ^ 63 ≤ o, .reservedBits),
      (slots ≤ processSlot, .invalidSlot), (slots ≤ threadSlot, .invalidSlot),
      (processSlot = threadSlot, .sameSlot), (16 ≤ r / 2 ^ 37 % 2 ^ 5, .invalidRights),
      (r / 2 ^ 32 % 2 ^ 5 ≠ 0 ∧ slots ≤ 0, .invalidSlot),
      (r / 2 ^ 37 % 2 ^ 5 ≠ 0 ∧ slots ≤ 1, .invalidSlot)],
    resolutionRows own,
    [((s.directory[image.toNat]?).map (·.kind) ≠ some .image, .noImage)],
    rightsRows own, pendingRows own,
    [(own.toOption.map (·.object) ≠ some caller, .notOwnProcess),
      (s.records[caller.slot.toNat]? ≠ some ⟨none, none⟩, .staged)],
    targetRows c caller processSlot, targetRows c caller threadSlot,
    quotaRows c caller [(.childProcesses, o % 2 ^ 21 + 1), (.endpoints, o / 2 ^ 21 % 2 ^ 21),
      (.notifications, o / 2 ^ 42 % 2 ^ 21), (.committedPages, pageShares.toNat % 2 ^ 32),
      (.loadedPages, pageShares.toNat / 2 ^ 32)]]

/-- What the record of the process `p` stages for the operations of a child: nothing while it
holds a cursor. -/
def stagedBy (s : State) (p : ObjectRef) : Option Staged :=
  match s.records[p.slot.toNat]? with
  | some ⟨t, none⟩ => t
  | _ => none

/-- The state with the record of the process `p` replaced by one that stages `t`, or nothing, and
holds no cursor. -/
def staging (s : State) (p : ObjectRef) (t : Option Staged) : State :=
  { s with records := s.records.set p.slot.toNat ⟨t, none⟩ }

/-- What a call of `spawn_begin` stages (`Child processes`, Staging) for the image of index `image`,
the entry `e` of the directory: the fields of its registers by their bits, the plan of the image
without a segment, and no grant. -/
def begun (slotsAndMasks pageShares objectShares image : UInt64) (e : DirectoryEntry) : Staged :=
  let r := slotsAndMasks.toNat
  let p := pageShares.toNat
  let o := objectShares.toNat
  let n := UInt64.ofNat
  ⟨⟨n (r % 2 ^ 16), n (r / 2 ^ 16 % 2 ^ 16), n (r / 2 ^ 32 % 2 ^ 5), n (r / 2 ^ 37 % 2 ^ 5),
      ⟨n (o % 2 ^ 21), n (o / 2 ^ 21 % 2 ^ 21), n (o / 2 ^ 42), n (p % 2 ^ 32), n (p / 2 ^ 32)⟩⟩,
    ⟨image, e.offset, e.fileBytes, []⟩, []⟩

/-- The child, and the slot of its thread, whose commit has its cursor in the record of the
process `creator`. -/
def childOf (s : State) (creator : ObjectRef) : Option (ObjectRef × Nat) := do
  let k ← (← s.records[creator.slot.toNat]?).cursor
  let j ← s.core.processOf.findIdx? (· == some k.process)
  pure (k.process, j)

/-- The initial capabilities of a child in the order in which a commit makes them (`Determinism`,
Order of steps): the slot of each source in the table of the creator, and its slot in that of the
child. -/
def initialSlots (t : Staged) : List (Nat × Nat) :=
  let r := t.request
  (if r.processMask = 0 then [] else [(r.processSlot.toNat, 0)]) ++
    (if r.threadMask = 0 then [] else [(r.threadSlot.toNat, 1)]) ++
    t.grants.map fun g => (g.source.toNat % 65536, g.slot.toNat)

/-- An entry without the three of its links that a copy of another entry can change: the ends of the
chain of its children, for the source, and its next sibling, for the former last child of that. -/
def unlinked (e : Entry) : Entry :=
  { e with next := .none, firstChild := .none, lastChild := .none }

/-- The state after a commit of `creator` from `s` to `s'`, whose child is `p` with its thread in
slot `j`, as `s` gives the fields that this component adds to its two layers: `p` is alive, with
the address space that it has in `s'`; the thread has the process `p` and is ready; the record of
`creator` is that of `s'`; and each of these fields of another slot, the bound threads and the
contexts are as they were. The two layers, the links, the dispatch, the ASIDs and the free frames
are those of `s'`, of which other statements speak. -/
def committed (s s' : State) (creator p : ObjectRef) (j : Nat) : State :=
  let i := p.slot.toNat
  { s with
    records := s.records.set creator.slot.toNat (s'.records.getD creator.slot.toNat .empty)
    core := { s'.core with
      alive := s.core.alive.set i true
      processOf := s.core.processOf.set j (some p)
      bound := s.core.bound
      ready := s.core.ready.set j true
      spaces := s.core.spaces.set i (s'.core.spaces.getD i none)
      contexts := s.core.contexts } }

/-- `spawn_segment` (`Child processes`, Segments): the rows of the step of a segment of the
loading component in its order, with the errors under the names of this one. -/
def spawnSegmentTable (s : State) (caller : ObjectRef) (segment : Loader.Segment) :
    List (Bool × Error) :=
  ((Loader.segmentTable ((stagedBy s caller).map (·.plan)) segment s.limits).map (·.1)).zip
    [.bounds, .alignment, .overflow, .permissions, .bounds, .bounds, .notStaged, .truncated,
      .overlap, .segmentsFull, .privatePages]

/-- `spawn_grant` (`Initial capabilities`, Grants). The lookup takes any kind, so its row
`WrongType` never holds. -/
def spawnGrantTable (s : State) (caller : ObjectRef) (source rights slot : UInt64) :
    List (Bool × Error) :=
  let c := s.core
  let found := c.caps.state.resolveHandle caller source (.source rights.toNat)
  let grants := ((stagedBy s caller).map (·.grants)).getD []
  List.flatten [[(rights = 0 ∨ 32 ≤ rights.toNat, .invalidRights),
      (c.caps.state.slots ≤ slot.toNat, .invalidSlot)],
    resolutionRows found, rightsRows found, pendingRows found,
    [(stagedBy s caller = none, .notStaged),
      (slot = 0 ∨ slot = 1 ∨ slot ∈ grants.map (·.slot), .slotTaken),
      (4 ≤ grants.length, .grantsFull),
      (found.toOption.any fun (_, e) => 16 ≤ (e.path.filter c.caps.state.live).length,
        .depthExceeded)]]

/-- `spawn_commit` (`Child processes`, The commit, Checks), for the thread `thread` of
`creator`. The lookups are those of `create` and of the sources of the grants in the order in
which they were staged; the rows of the loading component stand at their places among the
others, and the private pages are those of the RW segments and of the initial stack. -/
def spawnCommitTable (s : State) (decode : ClassDecoding) (creator thread : ObjectRef)
    (a : CommitArguments) : List (Bool × Error) :=
  let c := s.core
  let r := a.classAndCeiling.toNat
  let cls := decode (UInt64.ofNat (r % 2 ^ 8))
  let ceiling := decode (UInt64.ofNat (r / 2 ^ 8 % 2 ^ 8))
  let own := c.caps.state.lookupFor creator a.create .create
  let staged := stagedBy s creator
  let grants := (staged.map (·.grants)).getD []
  let sources := grants.map fun g =>
    c.caps.state.resolveHandle creator g.source (.source g.rights.toNat)
  let segments := (staged.map (·.plan.segments)).getD []
  let slots := (staged.map fun t => [t.request.processSlot, t.request.threadSlot]).getD []
  let share (f : Objects.Limits → UInt64) := ((staged.map (f ·.request.shares)).getD 0).toNat
  let pages := Loader.privatePagesOf segments + s.limits.imageStackPages.toNat
  let held := c.ledger.state.recordAt thread.slot.toNat
  let above (k : Option Class) := k.any fun k => held.cls.level < k.level
  List.flatten [[(2 ^ 16 ≤ r ∨ cls = none ∨ ceiling = none, .invalidClass),
      (cls.any fun k => a.amounts.get k = 0 ∨
        ∃ j ∈ Class.all, k.level < j.level ∧ a.amounts.get j ≠ 0, .invalidConfiguration),
      (a.entry.toNat % 4 ≠ 0, .entryAlignment)],
    resolutionRows own, sources.flatMap resolutionRows,
    rightsRows own, sources.flatMap rightsRows,
    pendingRows own, sources.flatMap pendingRows,
    [(own.toOption.map (·.object) ≠ some creator, .notOwnProcess), (staged = none, .notStaged),
      (segments = [], .noSegment),
      (¬ ∃ t ∈ segments, t.flags = 5 ∧ t.address.toNat ≤ a.entry.toNat ∧
        a.entry.toNat < t.address.toNat + t.memoryBytes.toNat, .entrySegment)],
    slots.flatMap (fun i => targetRows c creator i.toNat),
    quotaRows c creator [(.childProcesses, share (·.childProcesses) + 1),
      (.endpoints, share (·.endpoints)), (.notifications, share (·.notifications)),
      (.committedPages, share (·.committedPages)), (.loadedPages, share (·.loadedPages))],
    [(s.limits.imagePrivatePages.toNat < pages, .privatePages),
      (share (·.loadedPages) < pages, .imageShare), (above cls || above ceiling, .classRejected),
      (∃ j ∈ Class.all, held.holding j < (a.amounts.get j).toNat, .amountRejected),
      poolRow c .process, poolRow c .thread, (c.asids.all (·.held), .asidsExhausted),
      (c.asids.all fun a => a.held || a.generation.toNat == 2 ^ 64 - 1, .asidGenerationExhausted),
      (c.freeFrames < pages, .outOfPages),
      (sources.any (·.toOption.any fun (_, e) => 16 ≤ (e.path.filter c.caps.state.live).length),
        .depthExceeded)]]

/-- The private pages of the root that count (`The boot of the root`, Write): those of the mappings
of its plan that it may write. -/
def rootPages (p : RootPlan) : Nat :=
  ((p.mappings.filter (·.access = .readWrite)).map (·.pages.toNat)).sum

/-! ## The property -/

/-- **The first check that fails decides** (`Errors`). On every state that keeps the
invariants, each entry, called without an injected fault, gives an error exactly when it is that
of the first row of its table whose condition holds: `spawn_abort` refuses a record that stages
nothing (`NotStaged`), `acknowledge` a process that is not live or whose record holds no cursor
(`InvalidState`), and `boot_root` a table of fewer than 2 slots (`RootSlots`) and then a ledger
whose root is admitted (`AdmissionRejected`). The caller of an operation is any reference; for
`spawn_commit` the thread is that which the dispatch gives (`Core.CreatorRuns`), and for
`boot_root` the private pages of the plan of the root are within its limit, which the step
`Limits` of `loader::validate` has checked. -/
def ErrorsAsListed : Prop :=
  ∀ s : State, FirstCaps.Holds s.core.caps → s.Holds → ∀ e : Error,
    (∀ (caller : ObjectRef) (create thread slot : UInt64),
      s.createEndpoint caller create thread slot false = .error e ↔
        firstBroken (createEndpointTable s caller create thread slot) = some e) ∧
    (∀ (caller : ObjectRef) (create slot : UInt64),
      s.createNotification caller create slot false = .error e ↔
        firstBroken (createNotificationTable s caller create slot) = some e) ∧
    (∀ (caller : ObjectRef) (create slotsAndMasks pageShares objectShares image : UInt64),
      s.spawnBegin caller create slotsAndMasks pageShares objectShares image false = .error e ↔
        firstBroken (spawnBeginTable s caller create slotsAndMasks pageShares objectShares image) =
          some e) ∧
    (∀ (caller : ObjectRef) (segment : Spec.Loader.Segment),
      s.spawnSegment caller segment false = .error e ↔
        firstBroken (spawnSegmentTable s caller segment) = some e) ∧
    (∀ (caller : ObjectRef) (source rights slot : UInt64),
      s.spawnGrant caller source rights slot false = .error e ↔
        firstBroken (spawnGrantTable s caller source rights slot) = some e) ∧
    (∀ (decode : ClassDecoding) (creator thread : ObjectRef) (a : CommitArguments) (now : UInt64),
      s.core.CreatorRuns creator thread →
        (s.spawnCommit decode creator thread a now false = .error e ↔
          firstBroken (spawnCommitTable s decode creator thread a) = some e)) ∧
    (∀ caller : ObjectRef,
      s.spawnAbort caller false = .error e ↔ stagedBy s caller = none ∧ e = .notStaged) ∧
    (∀ process : ObjectRef,
      s.acknowledge process = .error e ↔
        (s.core.objectAt .process process.slot.toNat ≠ some process ∨
          (s.records[process.slot.toNat]?.bind (·.cursor)) = none) ∧ e = .invalidState) ∧
    (∀ (committed : UInt64) (plan : RootPlan) (now : UInt64),
      rootPages plan ≤ s.limits.rootPrivatePages.toNat →
        (s.bootRoot committed plan now false = .error e ↔
          firstBroken [(s.core.caps.state.slots < 2, .rootSlots),
            (s.core.ledger.state.ledger.rootAdmitted, .amountRejected)] = some e))

end Krepi.SpecProperties.Creation
