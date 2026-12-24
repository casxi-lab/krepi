module

public import Krepi.Spec.Creation.Boot
public import Krepi.SpecProperties.BudgetLedger.Invariants
public import Krepi.SpecProperties.Creation.FirstCaps
public import Krepi.SpecProperties.Loader.Invariants
public import Krepi.SpecProperties.Objects.Invariants

/-!
# Creation: the invariants of the state with the staging records

The invariants of the state on which the nine entries of the component act
(`Krepi.Spec.Creation.Boot`), and the statements that the states before the boot of
the root establish them and that each entry preserves them
(`docs/domains/objects-capabilities/creation/contract.md`). They stand on the four
invariants of the layer of the first capabilities
(`Krepi.SpecProperties.Creation.FirstCaps`), which hold of the field `caps`.

One is **structural**, the shape of the values that the entries write and the bounds
of the numbers that they convert: `State.WellFormed`. Seven are **functional**:

- `State.StagingOfLive`: a process slot without a process has the empty record;
- `State.GrantSlotsDistinct`: the slots that a staged creation names differ;
- `State.PlanWithin`: a staged plan is one that the loading component accepts, of an
  image of the directory;
- `State.CursorSettled`: a cursor names a plan of its creation, and the child or the
  root that this creation has made;
- `State.ChildrenLinked`: the chain of the children of a process lists the processes
  that it owns;
- `State.ThreadsPaired`: each thread is that of one live process with its owner;
- `State.PoolsAgree`: the layer of the budget ledger sees the thread pool of the
  object table, and the address spaces hold ASIDs of their own.

With the four of the layer below they make a write that follows its checks succeed
(`Errors`, Totality), the walk of the children of a process end, and `acknowledge`
find a plan or a result while there is a cursor. Each names the entries that
establish it and that preserve it, the ones that read it, and whether the kernel can
check it on its own state at the boot. Every invariant quantifies over the slots of
the pools, the ASIDs or the records, so it is decidable in the specification.

A statement of preservation takes the eight invariants and the four of the layer
below as its premises, and no reachability. The transitions are the entries of this
component: that the steps of the components above it on the links, the ASIDs, the
dispatch and the contexts keep these invariants belongs to their composition. The
statements are propositions that theorems below `Krepi.Proofs.Creation` prove; the
definitions of the invariants extend the namespace of the specification.
-/

@[expose] public section

namespace Krepi.Spec.Creation

open Krepi.Spec.Objects (Kind ObjectRef Owner Pool)

/-! ## The objects of the slots -/

/-- The reference of the object that slot `i` of the pool `q` holds, none for a slot
that holds none. -/
def Core.objectAt (c : Core) (q : Pool) (i : Nat) : Option ObjectRef :=
  (c.table.slot? q i).bind fun sl =>
    sl.owner?.map fun _ => ⟨c.table.number q, UInt32.ofNat i, sl.generation⟩

/-- The owner of the object that slot `i` of the pool `q` holds. The owner of a
thread is that of its process, and not the process of the thread. -/
def Core.ownerAt (c : Core) (q : Pool) (i : Nat) : Option Owner :=
  (c.table.slot? q i).bind (·.owner?)

/-- Whether slot `slot` of the table of `p` holds a usable capability of the kind `k` to
the object `r`. -/
def Core.names (c : Core) (p : ObjectRef) (slot : UInt64) (k : Kind) (r : ObjectRef) : Bool :=
  let e := c.caps.state.view p slot.toNat
  e.state == .usable && e.kind == k && e.object == r

/-! ## Structural invariant -/

/-- Whether what is staged has the shape that the staging operations write, for a table
of `slots` slots: the two slots of the creator's table and the slot of each grant in the
table; the masks of the fixed slots of 5 and of 4 bits; at most `SPAWN_GRANTS` grants,
each with a well-formed mask of rights; and a plan of at most `MAX_SEGMENTS` segments,
each of the form that `loader::validate` accepts. -/
def Staged.shaped (slots : Nat) (t : Staged) : Bool :=
  decide (t.request.processSlot.toNat < slots) && decide (t.request.threadSlot.toNat < slots) &&
    decide (t.request.processMask.toNat < 32) && decide (t.request.threadMask.toNat < 16) &&
    decide (t.grants.length ≤ SPAWN_GRANTS) &&
    t.grants.all (fun g =>
      decide (g.slot.toNat < slots) && Capabilities.Rights.wellFormed g.rights.toNat) &&
    t.plan.checkWellFormed

/-- **Structural invariant.** The object table and the state of the budget-ledger layer
are well-formed for their components; every field of the process slots, of the thread
slots and of the endpoint slots has one element for each slot of its pool, with one
staging record and one ASID for each process slot; the limits of the loading part are
compatible and the directory has at most `bundle_entries` entries; and what is staged is
shaped. With the bound of `capability_slots` of the layer below, these are the bounds of
every slot number, count and size that an entry converts to a machine width.

Established by `ObjectTable::new`, `Tables::new`, `Ledger::new` and the step `Limits` of
`loader::validate`; preserved by every entry, none of which changes a capacity or a limit;
read by every entry that reads or writes a slot by its number, and by the commit, whose
masks and rights a `Tables::reserve` takes. Boot check: yes, on the capacities, the limits
and the directory. -/
abbrev State.WellFormed (s : State) : Prop :=
  s.core.caps.kernel.WellFormed ∧ s.core.ledger.WellFormed ∧
    (∀ n ∈ [s.records.length, s.core.links.length, s.core.alive.length, s.core.asids.length,
      s.core.spaces.length], n = s.core.table.capacity .process) ∧
    (∀ n ∈ [s.core.processOf.length, s.core.ready.length, s.core.contexts.length],
      n = s.core.table.capacity .thread) ∧
    s.core.bound.length = s.core.table.capacity .endpoint ∧
    s.limits.checkCompatible = true ∧ s.directory.length ≤ s.limits.bundleEntries.toNat ∧
    ∀ r ∈ s.records, r.staged.all (·.shaped s.core.caps.state.slots) = true

/-! ## The staging records -/

/-- **A record belongs to a live process** (`Terms`, Staging record). A process slot that
holds no process has the empty record, so a new process finds nothing staged.

Established by the boot, which empties every record; preserved by `spawn_commit` and
`boot_root`, which write a record of a live process, and by the staging operations, whose
caller is one; read by `spawn_begin` of a new process and by the boot, which overwrites the
record of the root. Boot check: yes. -/
abbrev State.StagingOfLive (s : State) : Prop :=
  ∀ i < s.records.length,
    (s.core.objectAt .process i).isSome = true ∨ s.records[i]? = some .empty

/-- Whether the slots that a staged creation names differ: the two of the creator's
table from each other; and in the table of the child, the slots of the grants from each
other and from the two fixed slots. -/
def Staged.slotsDistinct (t : Staged) : Bool :=
  t.request.processSlot != t.request.threadSlot && decide (0 :: 1 :: t.grants.map (·.slot)).Nodup

/-- **The slots of a staged creation differ** (`Child processes`, Staging, Checks, 1;
`Initial capabilities`, Grants, 3).

Established by `spawn_begin`, which refuses two equal slots and stages no grant;
preserved by `spawn_grant`, which refuses a fixed slot and one that a staged grant has;
read by the commit, whose installations and copies each find their slot empty, and by the
statement of what a child starts with. Boot check: yes, no record holds anything. -/
abbrev State.GrantSlotsDistinct (s : State) : Prop :=
  ∀ r ∈ s.records, r.staged.all (·.slotsDistinct) = true

/-- Whether a plan is that of an image of the directory `d`, with segments that the
loading component accepts for the limits `l`. -/
def planWithin (d : List DirectoryEntry) (l : Loader.Limits) (p : Loader.Plan) : Bool :=
  d[p.image.toNat]? == some ⟨.image, p.offset, p.fileBytes⟩ && p.checkDisjoint &&
    p.checkInWindow l && p.checkInImage && p.checkSizesFit && p.checkSegmentsWithin l &&
    p.checkPrivateWithin l

/-- **A staged plan is within its image and its limits** (`Child processes`, Staging). The
image of each staged plan is an entry of the directory of the kind image, with its offset
and its bytes, and its segments keep the functional invariants of a plan of the loading
component: no two share a page, each lies in the segment range below the guard and its
bytes in the image, its sizes fit its access, and their number and the pages for writing are
within the limits.

Established by `spawn_begin`, with a plan of no segment; preserved by `spawn_segment`, by
the steps of `loader::validate`, and by every entry that keeps the plan; read by the commit,
whose private pages are the number that it charges, and by the plans that follow it, which
map pages of the image alone and none twice. Boot check: yes, no record holds anything. -/
abbrev State.PlanWithin (s : State) : Prop :=
  ∀ r ∈ s.records, r.staged.all (fun t => planWithin s.directory s.limits t.plan) = true

/-! ## The cursors -/

/-- Whether the cursor of the record of process slot `i` is settled. Its step is that of a
plan of its creation, and the thread of its process has no saved context yet. The cursor of
the boot is in the record of the root, which holds nothing staged, and names the root. That
of a commit is beside what was staged, and names the last child of the process of the slot,
whose entry lies in an RX segment of the staged plan, and the two staged slots of the
table of that process hold capabilities to the child and to its thread. -/
def State.cursorSettled (s : State) (i : Nat) : Bool :=
  let c := s.core
  let r := s.records.getD i .empty
  match r.cursor, c.objectAt .process i with
  | none, _ => true
  | some _, none => false
  | some k, some p =>
    let child := k.process
    decide (k.step < (r.plans s.limits).length) &&
      (c.threadOf child).any (fun j => (c.contexts.getD j none).isNone) &&
      match k.root, r.staged with
      | some _, none => child == p && c.ownerAt .process i == some .kernel
      | none, some t =>
        c.objectAt .process child.slot.toNat == some child &&
          c.ownerAt .process child.slot.toNat == some (.process p) &&
          (c.linksAt i).last == some child.slot.toNat && k.entry.toNat % 4 == 0 &&
          t.plan.segments.any (fun g => g.flags == 5 && g.contains k.entry.toNat) &&
          c.names p t.request.processSlot .process child &&
          (c.threadOf child).any fun j =>
            (c.objectAt .thread j).any (c.names p t.request.threadSlot .thread)
      | _, _ => false

/-- **The cursors are settled** (`Terms`, Cursor; `The round trip of plans`). Every cursor
is settled as `cursorSettled` states; and a thread without a saved context is that of the
process of a cursor. In the kernel no cursor exists between two transitions, so at most one
does; the entries of this layer take any caller, so here one creator can commit while the
plans of another are in flight, and the invariant is that of each record.

Established by the boot, whose records hold no cursor and which has no thread; preserved by
`spawn_commit` and `boot_root`, which write a cursor at step 0 for the process that they
have made, and by `acknowledge`, which advances it within the plans or writes the context and
empties the record; read by `acknowledge`, which finds a plan or the thread and the two
capabilities of its result. Boot check: yes, no record holds a cursor. -/
abbrev State.CursorSettled (s : State) : Prop :=
  (∀ i < s.records.length, s.cursorSettled i = true) ∧
    ∀ j < s.core.contexts.length,
      (s.core.objectAt .thread j).isNone = true ∨ (s.core.contexts.getD j none).isSome = true ∨
        s.records.any (fun r => r.cursor.any
          fun k => s.core.processOf.getD j none == some k.process) = true

/-! ## The processes and their threads -/

/-- The process slots from `i` on, each the next sibling of the one before, at most `n`. -/
def Core.siblingsFrom (c : Core) : Option Nat → Nat → List Nat
  | some i, n + 1 => i :: c.siblingsFrom (c.linksAt i).next n
  | _, _ => []

/-- The children of the process of slot `i` by its links: the siblings from its first child
on, at most as many as the process slots. -/
def Core.childrenAt (c : Core) (i : Nat) : List Nat :=
  c.siblingsFrom (c.linksAt i).first (c.table.capacity .process)

/-- Whether the links of process slot `i` match. A slot without a process has none, is not
alive and has no address space. Otherwise the children by its links are processes that its
process owns, each once; the previous sibling of each is the one before it, the last is the
last child and has no next sibling. The process of a process owner is one of the children of
that owner, which is live and another process; that of the kernel domain has no sibling. -/
def Core.linked (c : Core) (i : Nat) : Bool :=
  let l := c.linksAt i
  match c.objectAt .process i with
  | none => l == .none && !c.alive.getD i false && (c.spaces.getD i none).isNone
  | some p =>
    let children := c.childrenAt i
    decide children.Nodup && children.all (c.ownerAt .process · == some (.process p)) &&
      children.map (c.linksAt · |>.previous) == (none :: children.map some).dropLast &&
      children.getLast? == l.last && l.last.all (fun j => (c.linksAt j).next.isNone) &&
      match c.ownerAt .process i with
      | some (.process o) =>
        o != p && c.objectAt .process o.slot.toNat == some o &&
          (c.childrenAt o.slot.toNat).contains i
      | _ => l.previous.isNone && l.next.isNone

/-- **The children are linked** (`Child processes`, After the write-back, step 2; `State
fields`). The links of every process slot match: the children of a process by its links are
the live processes that it owns, each once and linked in both directions, and no process is
its own child. So the walk of the children of a process ends after at most as many steps as
there are other processes, and the creator, the child and the former last child of a commit
are three slots.

Established by the boot, without a process; preserved by `boot_root`, whose process has the
kernel domain as its owner, and by `spawn_commit`, which links the child after the former
last one; no other entry writes a link or an owner of a process. Read by the commit and by
the end of a process, which walks its children. Boot check: yes. -/
abbrev State.ChildrenLinked (s : State) : Prop :=
  ∀ i < s.core.links.length, s.core.linked i = true

/-- Whether thread slot `i` is paired: a slot without a thread names no process, is not
ready and has no context; a thread names a live process with its own owner, whose thread is
that of no other slot. -/
def Core.threadPaired (c : Core) (i : Nat) : Bool :=
  let process := c.processOf.getD i none
  if (c.objectAt .thread i).isSome then
    process.any fun p => c.objectAt .process p.slot.toNat == some p &&
      c.ownerAt .process p.slot.toNat == c.ownerAt .thread i && c.threadOf p == some i
  else process.isNone && !c.ready.getD i false && (c.contexts.getD i none).isNone

/-- **Threads are paired with processes** (`Quotas and admission`, The class of an
allocation; `State fields`). Every thread names a live process, that of no other thread,
and both have one owner, that of the creator; every process has a thread; a thread slot
without a thread holds nothing; and the thread of the dispatch and the owner of its context
are live threads.

Established by the boot, without a thread or a dispatch; preserved by `spawn_commit` and
`boot_root`, which occupy the two slots in one write set, and by the entries that write no
thread slot; read by `create_endpoint`, which reads whether the process of a thread is alive,
by the charge of the dispatch in a commit and by the last `acknowledge`, which writes the
context of the thread. Boot check: yes. -/
abbrev State.ThreadsPaired (s : State) : Prop :=
  (∀ i < s.core.processOf.length, s.core.threadPaired i = true) ∧
    (∀ i < s.core.links.length, (s.core.objectAt .process i).all
      (fun p => (s.core.threadOf p).isSome) = true) ∧
    s.core.dispatch.all (fun d => s.core.objectAt .thread d.thread.slot.toNat == some d.thread &&
      s.core.objectAt .thread d.owner.slot.toNat == some d.owner) = true

/-! ## The pools -/

/-- Whether process slot `i` has the address space of its process: one whose ASID is held
at the generation of its token and is that of no slot below `i`. -/
def Core.spaceHeld (c : Core) (i : Nat) : Bool :=
  (c.objectAt .process i).isNone || (c.spaces.getD i none).any fun a =>
    1 ≤ a.asid && c.asids[a.asid - 1]? == some ⟨true, a.generation⟩ &&
      (c.spaces.take i).all fun b => b.all (·.asid != a.asid)

/-- Whether nothing is allocated for a process: every slot of the pools of processes and of
threads is free, and so is every ASID, at generation 0; and the kernel domain has charged
no child process. -/
def Core.unused (c : Core) : Bool :=
  c.table.pools.process.slots.all (·.isFree) && c.table.pools.thread.slots.all (·.isFree) &&
    c.asids.all (· == ⟨false, 0⟩) && (c.table.kernel.get .childProcesses).control == 0

/-- **The pools agree.** The layer of the budget ledger holds its own invariants, and sees
the thread pool of the object table, its slots, their generations and its counts, with the
capacities and the first pool number; the root is booted in both layers or in neither, and
before its boot nothing is allocated for a process; and each process has an address space with
an ASID of its own.

Established by the boot, which builds both layers from one object table; preserved by
`spawn_commit` and `boot_root`, which occupy one thread slot in both and take a free ASID, and
by the entries that write no thread slot and no ASID; read by the admission of a thread, whose
slot the choice of the object table gives to the ledger, by the charge of the dispatch, and by
the boot, which finds free slots and the first ASID. Boot check: yes. -/
abbrev State.PoolsAgree (s : State) : Prop :=
  s.core.ledger.Holds ∧
    s.core.ledger.state.table.caps = s.core.table.caps ∧
    s.core.ledger.state.table.first = s.core.table.first ∧
    s.core.ledger.state.table.pools.thread = s.core.table.pools.thread ∧
    s.core.ledger.state.ledger.rootAdmitted = s.core.caps.kernel.booted ∧
    (s.core.caps.kernel.booted || s.core.unused) = true ∧
    ∀ i < s.core.spaces.length, s.core.spaceHeld i = true

/-- The eight invariants together. -/
abbrev State.Holds (s : State) : Prop :=
  s.WellFormed ∧ s.StagingOfLive ∧ s.GrantSlotsDistinct ∧ s.PlanWithin ∧ s.CursorSettled ∧
    s.ChildrenLinked ∧ s.ThreadsPaired ∧ s.PoolsAgree

/-- Whether `s'` equals `s` outside the items of `keys`: `Core.SameOutside`, and the staging
record of every process slot that is not among them; the two inputs never change. -/
def State.SameOutside (keys : List Key) (s s' : State) : Prop :=
  Core.SameOutside keys s.core s'.core ∧ s'.records.length = s.records.length ∧
    (∀ i, Key.slot .process i ∉ keys → s'.records[i]? = s.records[i]?) ∧
    s'.directory = s.directory ∧ s'.limits = s.limits

/-- What the dispatch of a system call gives `spawn_commit`: `thread` is the live thread of the
process `creator`, and the current thread. A state between two calls has no dispatch. -/
abbrev Core.CreatorRuns (c : Core) (creator thread : ObjectRef) : Prop :=
  c.objectAt .thread thread.slot.toNat = some thread ∧
    c.processOf[thread.slot.toNat]? = some (some creator) ∧
    c.dispatch.all (·.thread == thread) = true

end Krepi.Spec.Creation

namespace Krepi.SpecProperties.Creation

open Krepi.Spec.Creation

/-! ## Establishment

The states before the boot of the root, for any capacities, storage, parameters of the
ledger, free frames, directory and limits that the entries of the boot accept. -/

/-- The states before the boot of the root are well-formed.
Feature: `krepi.kernel.creation`. -/
def InitWellFormed : Prop := ∀ s : State, Initial s → s.WellFormed

/-- The states before the boot of the root have the empty record in every process slot.
Feature: `krepi.kernel.creation`. -/
def InitStagingOfLive : Prop := ∀ s : State, Initial s → s.StagingOfLive

/-- The states before the boot of the root have no staged creation whose slots are equal.
Feature: `krepi.kernel.creation`. -/
def InitGrantSlotsDistinct : Prop := ∀ s : State, Initial s → s.GrantSlotsDistinct

/-- The states before the boot of the root have no staged plan beyond its image or its limits.
Feature: `krepi.kernel.creation`. -/
def InitPlanWithin : Prop := ∀ s : State, Initial s → s.PlanWithin

/-- The states before the boot of the root have no cursor, and no thread without a context.
Feature: `krepi.kernel.creation`. -/
def InitCursorSettled : Prop := ∀ s : State, Initial s → s.CursorSettled

/-- The states before the boot of the root have no process, and no links in any slot.
Feature: `krepi.kernel.creation`. -/
def InitChildrenLinked : Prop := ∀ s : State, Initial s → s.ChildrenLinked

/-- The states before the boot of the root have no thread, and nothing in any thread slot.
Feature: `krepi.kernel.creation`. -/
def InitThreadsPaired : Prop := ∀ s : State, Initial s → s.ThreadsPaired

/-- The states before the boot of the root have the same thread pool in both layers, and nothing
allocated for a process.
Feature: `krepi.kernel.creation`. -/
def InitPoolsAgree : Prop := ∀ s : State, Initial s → s.PoolsAgree

/-! ## Preservation

A successful call of each entry, with any caller and any arguments, on a state where the
eight invariants and the four of the layer of the first capabilities hold, keeps each of
the eight. -/

/-! ### The creation of one object

The two entries write the slot of a new object, the charges and a first capability, and
no staging record, link, thread or ASID. -/

/-- `create_endpoint` keeps the state well-formed.
Feature: `krepi.kernel.creation`. -/
def CreateEndpointWellFormed : Prop :=
  ∀ s s' : State, FirstCaps.Holds s.core.caps → s.Holds → StepBy .createEndpoint s s' →
    s'.WellFormed

/-- `create_endpoint` keeps the record of every process slot without a process empty.
Feature: `krepi.kernel.creation`. -/
def CreateEndpointStagingOfLive : Prop :=
  ∀ s s' : State, FirstCaps.Holds s.core.caps → s.Holds → StepBy .createEndpoint s s' →
    s'.StagingOfLive

/-- `create_endpoint` keeps the slots that each staged creation names different.
Feature: `krepi.kernel.creation`. -/
def CreateEndpointGrantSlotsDistinct : Prop :=
  ∀ s s' : State, FirstCaps.Holds s.core.caps → s.Holds → StepBy .createEndpoint s s' →
    s'.GrantSlotsDistinct

/-- `create_endpoint` keeps each staged plan within its image and its limits.
Feature: `krepi.kernel.creation`. -/
def CreateEndpointPlanWithin : Prop :=
  ∀ s s' : State, FirstCaps.Holds s.core.caps → s.Holds → StepBy .createEndpoint s s' →
    s'.PlanWithin

/-- `create_endpoint` keeps the cursors settled.
Feature: `krepi.kernel.creation`. -/
def CreateEndpointCursorSettled : Prop :=
  ∀ s s' : State, FirstCaps.Holds s.core.caps → s.Holds → StepBy .createEndpoint s s' →
    s'.CursorSettled

/-- `create_endpoint` keeps the children of each process linked.
Feature: `krepi.kernel.creation`. -/
def CreateEndpointChildrenLinked : Prop :=
  ∀ s s' : State, FirstCaps.Holds s.core.caps → s.Holds → StepBy .createEndpoint s s' →
    s'.ChildrenLinked

/-- `create_endpoint` keeps the threads paired with the processes.
Feature: `krepi.kernel.creation`. -/
def CreateEndpointThreadsPaired : Prop :=
  ∀ s s' : State, FirstCaps.Holds s.core.caps → s.Holds → StepBy .createEndpoint s s' →
    s'.ThreadsPaired

/-- `create_endpoint` keeps the pools in agreement.
Feature: `krepi.kernel.creation`. -/
def CreateEndpointPoolsAgree : Prop :=
  ∀ s s' : State, FirstCaps.Holds s.core.caps → s.Holds → StepBy .createEndpoint s s' →
    s'.PoolsAgree

/-- `create_notification` keeps the state well-formed.
Feature: `krepi.kernel.creation`. -/
def CreateNotificationWellFormed : Prop :=
  ∀ s s' : State, FirstCaps.Holds s.core.caps → s.Holds → StepBy .createNotification s s' →
    s'.WellFormed

/-- `create_notification` keeps the record of every process slot without a process empty.
Feature: `krepi.kernel.creation`. -/
def CreateNotificationStagingOfLive : Prop :=
  ∀ s s' : State, FirstCaps.Holds s.core.caps → s.Holds → StepBy .createNotification s s' →
    s'.StagingOfLive

/-- `create_notification` keeps the slots that each staged creation names different.
Feature: `krepi.kernel.creation`. -/
def CreateNotificationGrantSlotsDistinct : Prop :=
  ∀ s s' : State, FirstCaps.Holds s.core.caps → s.Holds → StepBy .createNotification s s' →
    s'.GrantSlotsDistinct

/-- `create_notification` keeps each staged plan within its image and its limits.
Feature: `krepi.kernel.creation`. -/
def CreateNotificationPlanWithin : Prop :=
  ∀ s s' : State, FirstCaps.Holds s.core.caps → s.Holds → StepBy .createNotification s s' →
    s'.PlanWithin

/-- `create_notification` keeps the cursors settled.
Feature: `krepi.kernel.creation`. -/
def CreateNotificationCursorSettled : Prop :=
  ∀ s s' : State, FirstCaps.Holds s.core.caps → s.Holds → StepBy .createNotification s s' →
    s'.CursorSettled

/-- `create_notification` keeps the children of each process linked.
Feature: `krepi.kernel.creation`. -/
def CreateNotificationChildrenLinked : Prop :=
  ∀ s s' : State, FirstCaps.Holds s.core.caps → s.Holds → StepBy .createNotification s s' →
    s'.ChildrenLinked

/-- `create_notification` keeps the threads paired with the processes.
Feature: `krepi.kernel.creation`. -/
def CreateNotificationThreadsPaired : Prop :=
  ∀ s s' : State, FirstCaps.Holds s.core.caps → s.Holds → StepBy .createNotification s s' →
    s'.ThreadsPaired

/-- `create_notification` keeps the pools in agreement.
Feature: `krepi.kernel.creation`. -/
def CreateNotificationPoolsAgree : Prop :=
  ∀ s s' : State, FirstCaps.Holds s.core.caps → s.Holds → StepBy .createNotification s s' →
    s'.PoolsAgree

/-! ### The staging operations

These three and `spawn_abort` below write the record of their caller alone. -/

/-- `spawn_begin` keeps the state well-formed.
Feature: `krepi.kernel.creation`. -/
def SpawnBeginWellFormed : Prop :=
  ∀ s s' : State, FirstCaps.Holds s.core.caps → s.Holds → StepBy .spawnBegin s s' → s'.WellFormed

/-- `spawn_begin` keeps the record of every process slot without a process empty.
Feature: `krepi.kernel.creation`. -/
def SpawnBeginStagingOfLive : Prop :=
  ∀ s s' : State, FirstCaps.Holds s.core.caps → s.Holds → StepBy .spawnBegin s s' → s'.StagingOfLive

/-- `spawn_begin` keeps the slots that each staged creation names different.
Feature: `krepi.kernel.creation`. -/
def SpawnBeginGrantSlotsDistinct : Prop :=
  ∀ s s' : State, FirstCaps.Holds s.core.caps → s.Holds → StepBy .spawnBegin s s' →
    s'.GrantSlotsDistinct

/-- `spawn_begin` keeps each staged plan within its image and its limits.
Feature: `krepi.kernel.creation`. -/
def SpawnBeginPlanWithin : Prop :=
  ∀ s s' : State, FirstCaps.Holds s.core.caps → s.Holds → StepBy .spawnBegin s s' → s'.PlanWithin

/-- `spawn_begin` keeps the cursors settled.
Feature: `krepi.kernel.creation`. -/
def SpawnBeginCursorSettled : Prop :=
  ∀ s s' : State, FirstCaps.Holds s.core.caps → s.Holds → StepBy .spawnBegin s s' → s'.CursorSettled

/-- `spawn_begin` keeps the children of each process linked.
Feature: `krepi.kernel.creation`. -/
def SpawnBeginChildrenLinked : Prop :=
  ∀ s s' : State, FirstCaps.Holds s.core.caps → s.Holds → StepBy .spawnBegin s s' →
    s'.ChildrenLinked

/-- `spawn_begin` keeps the threads paired with the processes.
Feature: `krepi.kernel.creation`. -/
def SpawnBeginThreadsPaired : Prop :=
  ∀ s s' : State, FirstCaps.Holds s.core.caps → s.Holds → StepBy .spawnBegin s s' → s'.ThreadsPaired

/-- `spawn_begin` keeps the pools in agreement.
Feature: `krepi.kernel.creation`. -/
def SpawnBeginPoolsAgree : Prop :=
  ∀ s s' : State, FirstCaps.Holds s.core.caps → s.Holds → StepBy .spawnBegin s s' → s'.PoolsAgree

/-- `spawn_segment` keeps the state well-formed.
Feature: `krepi.kernel.creation`. -/
def SpawnSegmentWellFormed : Prop :=
  ∀ s s' : State, FirstCaps.Holds s.core.caps → s.Holds → StepBy .spawnSegment s s' → s'.WellFormed

/-- `spawn_segment` keeps the record of every process slot without a process empty.
Feature: `krepi.kernel.creation`. -/
def SpawnSegmentStagingOfLive : Prop :=
  ∀ s s' : State, FirstCaps.Holds s.core.caps → s.Holds → StepBy .spawnSegment s s' →
    s'.StagingOfLive

/-- `spawn_segment` keeps the slots that each staged creation names different.
Feature: `krepi.kernel.creation`. -/
def SpawnSegmentGrantSlotsDistinct : Prop :=
  ∀ s s' : State, FirstCaps.Holds s.core.caps → s.Holds → StepBy .spawnSegment s s' →
    s'.GrantSlotsDistinct

/-- `spawn_segment` keeps each staged plan within its image and its limits.
Feature: `krepi.kernel.creation`. -/
def SpawnSegmentPlanWithin : Prop :=
  ∀ s s' : State, FirstCaps.Holds s.core.caps → s.Holds → StepBy .spawnSegment s s' → s'.PlanWithin

/-- `spawn_segment` keeps the cursors settled.
Feature: `krepi.kernel.creation`. -/
def SpawnSegmentCursorSettled : Prop :=
  ∀ s s' : State, FirstCaps.Holds s.core.caps → s.Holds → StepBy .spawnSegment s s' →
    s'.CursorSettled

/-- `spawn_segment` keeps the children of each process linked.
Feature: `krepi.kernel.creation`. -/
def SpawnSegmentChildrenLinked : Prop :=
  ∀ s s' : State, FirstCaps.Holds s.core.caps → s.Holds → StepBy .spawnSegment s s' →
    s'.ChildrenLinked

/-- `spawn_segment` keeps the threads paired with the processes.
Feature: `krepi.kernel.creation`. -/
def SpawnSegmentThreadsPaired : Prop :=
  ∀ s s' : State, FirstCaps.Holds s.core.caps → s.Holds → StepBy .spawnSegment s s' →
    s'.ThreadsPaired

/-- `spawn_segment` keeps the pools in agreement.
Feature: `krepi.kernel.creation`. -/
def SpawnSegmentPoolsAgree : Prop :=
  ∀ s s' : State, FirstCaps.Holds s.core.caps → s.Holds → StepBy .spawnSegment s s' → s'.PoolsAgree

/-- `spawn_grant` keeps the state well-formed.
Feature: `krepi.kernel.creation`. -/
def SpawnGrantWellFormed : Prop :=
  ∀ s s' : State, FirstCaps.Holds s.core.caps → s.Holds → StepBy .spawnGrant s s' → s'.WellFormed

/-- `spawn_grant` keeps the record of every process slot without a process empty.
Feature: `krepi.kernel.creation`. -/
def SpawnGrantStagingOfLive : Prop :=
  ∀ s s' : State, FirstCaps.Holds s.core.caps → s.Holds → StepBy .spawnGrant s s' → s'.StagingOfLive

/-- `spawn_grant` keeps the slots that each staged creation names different.
Feature: `krepi.kernel.creation`. -/
def SpawnGrantGrantSlotsDistinct : Prop :=
  ∀ s s' : State, FirstCaps.Holds s.core.caps → s.Holds → StepBy .spawnGrant s s' →
    s'.GrantSlotsDistinct

/-- `spawn_grant` keeps each staged plan within its image and its limits.
Feature: `krepi.kernel.creation`. -/
def SpawnGrantPlanWithin : Prop :=
  ∀ s s' : State, FirstCaps.Holds s.core.caps → s.Holds → StepBy .spawnGrant s s' → s'.PlanWithin

/-- `spawn_grant` keeps the cursors settled.
Feature: `krepi.kernel.creation`. -/
def SpawnGrantCursorSettled : Prop :=
  ∀ s s' : State, FirstCaps.Holds s.core.caps → s.Holds → StepBy .spawnGrant s s' → s'.CursorSettled

/-- `spawn_grant` keeps the children of each process linked.
Feature: `krepi.kernel.creation`. -/
def SpawnGrantChildrenLinked : Prop :=
  ∀ s s' : State, FirstCaps.Holds s.core.caps → s.Holds → StepBy .spawnGrant s s' →
    s'.ChildrenLinked

/-- `spawn_grant` keeps the threads paired with the processes.
Feature: `krepi.kernel.creation`. -/
def SpawnGrantThreadsPaired : Prop :=
  ∀ s s' : State, FirstCaps.Holds s.core.caps → s.Holds → StepBy .spawnGrant s s' → s'.ThreadsPaired

/-- `spawn_grant` keeps the pools in agreement.
Feature: `krepi.kernel.creation`. -/
def SpawnGrantPoolsAgree : Prop :=
  ∀ s s' : State, FirstCaps.Holds s.core.caps → s.Holds → StepBy .spawnGrant s s' → s'.PoolsAgree

/-! ### The commit

The commit writes the slots of the child and of its thread, the links, the ASID and the
budget records, and gives the record of the creator its cursor. -/

/-- `spawn_commit` keeps the state well-formed.
Feature: `krepi.kernel.creation`. -/
def SpawnCommitWellFormed : Prop :=
  ∀ s s' : State, FirstCaps.Holds s.core.caps → s.Holds → StepBy .spawnCommit s s' → s'.WellFormed

/-- `spawn_commit` keeps the record of every process slot without a process empty.
Feature: `krepi.kernel.creation`. -/
def SpawnCommitStagingOfLive : Prop :=
  ∀ s s' : State, FirstCaps.Holds s.core.caps → s.Holds → StepBy .spawnCommit s s' →
    s'.StagingOfLive

/-- `spawn_commit` keeps the slots that each staged creation names different.
Feature: `krepi.kernel.creation`. -/
def SpawnCommitGrantSlotsDistinct : Prop :=
  ∀ s s' : State, FirstCaps.Holds s.core.caps → s.Holds → StepBy .spawnCommit s s' →
    s'.GrantSlotsDistinct

/-- `spawn_commit` keeps each staged plan within its image and its limits.
Feature: `krepi.kernel.creation`. -/
def SpawnCommitPlanWithin : Prop :=
  ∀ s s' : State, FirstCaps.Holds s.core.caps → s.Holds → StepBy .spawnCommit s s' → s'.PlanWithin

/-- `spawn_commit` keeps the cursors settled.
Feature: `krepi.kernel.creation`. -/
def SpawnCommitCursorSettled : Prop :=
  ∀ s s' : State, FirstCaps.Holds s.core.caps → s.Holds → StepBy .spawnCommit s s' →
    s'.CursorSettled

/-- `spawn_commit` keeps the children of each process linked.
Feature: `krepi.kernel.creation`. -/
def SpawnCommitChildrenLinked : Prop :=
  ∀ s s' : State, FirstCaps.Holds s.core.caps → s.Holds → StepBy .spawnCommit s s' →
    s'.ChildrenLinked

/-- `spawn_commit` keeps the threads paired with the processes.
Feature: `krepi.kernel.creation`. -/
def SpawnCommitThreadsPaired : Prop :=
  ∀ s s' : State, FirstCaps.Holds s.core.caps → s.Holds → StepBy .spawnCommit s s' →
    s'.ThreadsPaired

/-- `spawn_commit` keeps the pools in agreement.
Feature: `krepi.kernel.creation`. -/
def SpawnCommitPoolsAgree : Prop :=
  ∀ s s' : State, FirstCaps.Holds s.core.caps → s.Holds → StepBy .spawnCommit s s' → s'.PoolsAgree

/-! ### The abort and the acknowledgement -/

/-- `spawn_abort` keeps the state well-formed.
Feature: `krepi.kernel.creation`. -/
def SpawnAbortWellFormed : Prop :=
  ∀ s s' : State, FirstCaps.Holds s.core.caps → s.Holds → StepBy .spawnAbort s s' → s'.WellFormed

/-- `spawn_abort` keeps the record of every process slot without a process empty.
Feature: `krepi.kernel.creation`. -/
def SpawnAbortStagingOfLive : Prop :=
  ∀ s s' : State, FirstCaps.Holds s.core.caps → s.Holds → StepBy .spawnAbort s s' → s'.StagingOfLive

/-- `spawn_abort` keeps the slots that each staged creation names different.
Feature: `krepi.kernel.creation`. -/
def SpawnAbortGrantSlotsDistinct : Prop :=
  ∀ s s' : State, FirstCaps.Holds s.core.caps → s.Holds → StepBy .spawnAbort s s' →
    s'.GrantSlotsDistinct

/-- `spawn_abort` keeps each staged plan within its image and its limits.
Feature: `krepi.kernel.creation`. -/
def SpawnAbortPlanWithin : Prop :=
  ∀ s s' : State, FirstCaps.Holds s.core.caps → s.Holds → StepBy .spawnAbort s s' → s'.PlanWithin

/-- `spawn_abort` keeps the cursors settled.
Feature: `krepi.kernel.creation`. -/
def SpawnAbortCursorSettled : Prop :=
  ∀ s s' : State, FirstCaps.Holds s.core.caps → s.Holds → StepBy .spawnAbort s s' → s'.CursorSettled

/-- `spawn_abort` keeps the children of each process linked.
Feature: `krepi.kernel.creation`. -/
def SpawnAbortChildrenLinked : Prop :=
  ∀ s s' : State, FirstCaps.Holds s.core.caps → s.Holds → StepBy .spawnAbort s s' →
    s'.ChildrenLinked

/-- `spawn_abort` keeps the threads paired with the processes.
Feature: `krepi.kernel.creation`. -/
def SpawnAbortThreadsPaired : Prop :=
  ∀ s s' : State, FirstCaps.Holds s.core.caps → s.Holds → StepBy .spawnAbort s s' → s'.ThreadsPaired

/-- `spawn_abort` keeps the pools in agreement.
Feature: `krepi.kernel.creation`. -/
def SpawnAbortPoolsAgree : Prop :=
  ∀ s s' : State, FirstCaps.Holds s.core.caps → s.Holds → StepBy .spawnAbort s s' → s'.PoolsAgree

/-- `acknowledge` keeps the state well-formed.
Feature: `krepi.kernel.creation`. -/
def AcknowledgeWellFormed : Prop :=
  ∀ s s' : State, FirstCaps.Holds s.core.caps → s.Holds → StepBy .acknowledge s s' → s'.WellFormed

/-- `acknowledge` keeps the record of every process slot without a process empty.
Feature: `krepi.kernel.creation`. -/
def AcknowledgeStagingOfLive : Prop :=
  ∀ s s' : State, FirstCaps.Holds s.core.caps → s.Holds → StepBy .acknowledge s s' →
    s'.StagingOfLive

/-- `acknowledge` keeps the slots that each staged creation names different.
Feature: `krepi.kernel.creation`. -/
def AcknowledgeGrantSlotsDistinct : Prop :=
  ∀ s s' : State, FirstCaps.Holds s.core.caps → s.Holds → StepBy .acknowledge s s' →
    s'.GrantSlotsDistinct

/-- `acknowledge` keeps each staged plan within its image and its limits.
Feature: `krepi.kernel.creation`. -/
def AcknowledgePlanWithin : Prop :=
  ∀ s s' : State, FirstCaps.Holds s.core.caps → s.Holds → StepBy .acknowledge s s' → s'.PlanWithin

/-- `acknowledge` keeps the cursors settled.
Feature: `krepi.kernel.creation`. -/
def AcknowledgeCursorSettled : Prop :=
  ∀ s s' : State, FirstCaps.Holds s.core.caps → s.Holds → StepBy .acknowledge s s' →
    s'.CursorSettled

/-- `acknowledge` keeps the children of each process linked.
Feature: `krepi.kernel.creation`. -/
def AcknowledgeChildrenLinked : Prop :=
  ∀ s s' : State, FirstCaps.Holds s.core.caps → s.Holds → StepBy .acknowledge s s' →
    s'.ChildrenLinked

/-- `acknowledge` keeps the threads paired with the processes.
Feature: `krepi.kernel.creation`. -/
def AcknowledgeThreadsPaired : Prop :=
  ∀ s s' : State, FirstCaps.Holds s.core.caps → s.Holds → StepBy .acknowledge s s' →
    s'.ThreadsPaired

/-- `acknowledge` keeps the pools in agreement.
Feature: `krepi.kernel.creation`. -/
def AcknowledgePoolsAgree : Prop :=
  ∀ s s' : State, FirstCaps.Holds s.core.caps → s.Holds → StepBy .acknowledge s s' → s'.PoolsAgree

/-! ### The boot of the root -/

/-- `boot_root` keeps the state well-formed.
Feature: `krepi.kernel.creation`. -/
def BootRootWellFormed : Prop :=
  ∀ s s' : State, FirstCaps.Holds s.core.caps → s.Holds → StepBy .bootRoot s s' → s'.WellFormed

/-- `boot_root` keeps the record of every process slot without a process empty.
Feature: `krepi.kernel.creation`. -/
def BootRootStagingOfLive : Prop :=
  ∀ s s' : State, FirstCaps.Holds s.core.caps → s.Holds → StepBy .bootRoot s s' → s'.StagingOfLive

/-- `boot_root` keeps the slots that each staged creation names different.
Feature: `krepi.kernel.creation`. -/
def BootRootGrantSlotsDistinct : Prop :=
  ∀ s s' : State, FirstCaps.Holds s.core.caps → s.Holds → StepBy .bootRoot s s' →
    s'.GrantSlotsDistinct

/-- `boot_root` keeps each staged plan within its image and its limits.
Feature: `krepi.kernel.creation`. -/
def BootRootPlanWithin : Prop :=
  ∀ s s' : State, FirstCaps.Holds s.core.caps → s.Holds → StepBy .bootRoot s s' → s'.PlanWithin

/-- `boot_root` keeps the cursors settled.
Feature: `krepi.kernel.creation`. -/
def BootRootCursorSettled : Prop :=
  ∀ s s' : State, FirstCaps.Holds s.core.caps → s.Holds → StepBy .bootRoot s s' → s'.CursorSettled

/-- `boot_root` keeps the children of each process linked.
Feature: `krepi.kernel.creation`. -/
def BootRootChildrenLinked : Prop :=
  ∀ s s' : State, FirstCaps.Holds s.core.caps → s.Holds → StepBy .bootRoot s s' → s'.ChildrenLinked

/-- `boot_root` keeps the threads paired with the processes.
Feature: `krepi.kernel.creation`. -/
def BootRootThreadsPaired : Prop :=
  ∀ s s' : State, FirstCaps.Holds s.core.caps → s.Holds → StepBy .bootRoot s s' → s'.ThreadsPaired

/-- `boot_root` keeps the pools in agreement.
Feature: `krepi.kernel.creation`. -/
def BootRootPoolsAgree : Prop :=
  ∀ s s' : State, FirstCaps.Holds s.core.caps → s.Holds → StepBy .bootRoot s s' → s'.PoolsAgree

/-! ## Reachable states -/

/-- **The invariants on every reachable state.** Its first part is reachable in the layer of the
first capabilities, so the statements of that layer about its reachable states hold of it, the
four invariants among them; and the eight invariants of this module hold.
Feature: `krepi.kernel.creation`. -/
def ReachableHolds : Prop := ∀ s : State, Reachable s → FirstCaps.Reachable s.core.caps ∧ s.Holds

end Krepi.SpecProperties.Creation
