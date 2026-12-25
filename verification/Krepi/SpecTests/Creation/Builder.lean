module

public import Krepi.Spec.Creation.Boot
public import Krepi.SpecTests.Capabilities.Builder
public import Krepi.SpecTests.Objects.Builder
public meta import Krepi.Spec.Creation.Boot
public meta import Krepi.SpecTests.Capabilities.Builder
public meta import Krepi.SpecTests.Objects.Builder

/-!
# Creation: the builder of the specification tests

The inputs of the specification tests and of the replay of the frozen vectors
of the `creation` component, built as the contract's `Legacy test vectors`
section writes them (`docs/domains/objects-capabilities/creation/contract.md`,
The fixture and Notation). The entries of the specification make the fixture:
`start` is the state before the boot, as `ObjectTable::new`, `Tables::new` and
`Ledger::new` build it from the capacity record of the contract, `processes=4
threads=8 endpoints=8 notifications=8 capability_slots=16 reserved_processes=1
reserved_threads=1`, the other capacities 1 and the other reserves 0; `booted`
is the state after `boot_root` and each `acknowledge` of the boot; and `F` is
the state after `spawn_begin`, two `spawn_segment`, `spawn_commit` and each
`acknowledge` of the child P of the root R. The `#guard`s at the end compare
`F` with the fields that the contract writes, as literals.

The contract leaves the rest of the fixture to this module. The table pool has
32 pages and one CPU, and the first pool number is 1, so that the pools of
processes, threads, endpoints and notifications have the numbers 1 to 4. The
ledger has a frequency of 1,000,000 Hz, a period of 100 microseconds, the caps
20, 50 and 20 of control, interactive and background and a margin of 10; its
epoch and the time of every call are 1000. The page pool has 32 free frames
and `root_vm_pages` is 128. The boot bundle has 9 pages: its page 0, the image
of the root in the pages 1 and 2, the image of a child in the pages 3 to 6,
the capacity record and the service manifest, the entries 0 to 3 of its
directory. The window of an image has 512 pages, of which the stack takes the
last; an image has at most 4 segments and 8 private pages, and the root at
most 64. The root maps the page of the boot information, one page of
instructions, 3 pages for writing, 16 pages of its stack and the boot bundle.
P has the masks 31 and 15, the shares 0 child processes, 0 endpoints, 0
notifications, 16 committed pages and 2 private pages of loaded images, a page
of instructions and a page for writing with 100 bytes of the file, the entry
at the start of its instructions, the class and the ceiling interactive and
the amounts 0, 20 and 10.

A step of the capabilities component acts on the state of its layer, and the
fields that this component keeps for an endpoint are cleared when the step
releases it. What a test itself writes into the state is no step of any
component: a process that is no longer alive, the generations of the slots of
one pool, the number of the free frames, the slots of the ASID allocator and
the dispatch of the executing CPU.
-/

@[expose] public section

namespace Krepi.SpecTests.Creation

open Krepi.Spec
open Krepi.Spec.Objects (ObjectRef Pool Item ItemQuota)
open Krepi.Spec.BudgetLedger (PerClass)
open Krepi.Spec.Loader (Segment)
open Krepi.Spec.Creation

/-! ## The references -/

/-- The root's process and its thread, its child of the fixture and the thread
of that child, each at generation 1; and the first endpoint and the first
notification that a case creates. -/
def R : ObjectRef := ⟨1, 3, 1⟩
@[inherit_doc R] def RT : ObjectRef := ⟨2, 7, 1⟩
@[inherit_doc R] def P : ObjectRef := ⟨1, 0, 1⟩
@[inherit_doc R] def S : ObjectRef := ⟨2, 0, 1⟩
@[inherit_doc R] def E : ObjectRef := ⟨3, 0, 1⟩
@[inherit_doc R] def N : ObjectRef := ⟨4, 0, 1⟩

/-! ## The state before the boot -/

/-- The capacity record of the fixture, with tables of `slots` slots. -/
def recordWith (slots : UInt32) : Objects.Record :=
  { Capabilities.DEFAULT with
    processes := 4, threads := 8, endpoints := 8, notifications := 8
    capabilitySlots := slots, reservedProcesses := 1, reservedThreads := 1 }

/-- The directory of the boot bundle, and the limits of the loading part. -/
def DIRECTORY : List DirectoryEntry :=
  [⟨.rootSegment, 4096, 8192⟩, ⟨.image, 12288, 16384⟩, ⟨.capacityRecord, 28672, 92⟩,
    ⟨.serviceManifest, 32768, 100⟩]
@[inherit_doc DIRECTORY] def LIMITS : Loader.Limits := ⟨512, 4, 8, 1, 64, 9, 4⟩

/-- The state before the boot with tables of `slots` slots, as the entries of
the boot build it; none when one of them refuses. -/
def start (slots : UInt32 := 16) : Option State := do
  let r := recordWith slots
  let caps := Capabilities.capsOf r
  let t ← (Objects.ObjectTable.new caps 1 (Capabilities.storageOf r)).toOption
  let tables ← (Spec.Capabilities.Tables.new caps (4 * slots.toNat)).toOption
  let l ← (BudgetLedger.Ledger.new ⟨100, 20, 50, 20, 10⟩ 1000000 1000).toOption
  pure (State.init (.init t tables) (.init t l) 32 DIRECTORY LIMITS)

/-! ## Entries in sequence -/

/-- The calls of `acknowledge` for the process `p` after the first plan of a
commit or of the boot, until one gives a result, at most `n`: the state, every
plan in its order and the result, or the last plan when `n` calls give none. -/
def finish (p : ObjectRef) : Nat → State × Step → Except Error (State × List Plan × Step)
  | n + 1, (s, .plan q) => do
    let (s, plans, r) ← finish p n (← s.acknowledge p)
    pure (s, q :: plans, r)
  | _, (s, r) => .ok (s, [], r)

/-- The arguments of the calls that create a child: those of `spawn_begin`, of
each `spawn_segment` and `spawn_grant`, and of `spawn_commit`; the defaults
are those of the child P of the fixture. -/
structure Child where
  create : UInt64 := 0x1_0000
  slotsAndMasks : UInt64 := 0x1FF_0003_0002
  pageShares : UInt64 := 0x2_0000_0010
  objectShares : UInt64 := 0
  image : UInt64 := 1
  segments : List Segment := [⟨0, 4096, 0x4020000000, 4096, 5⟩, ⟨4096, 100, 0x4020001000, 4096, 6⟩]
  grants : List Grant := []
  entry : UInt64 := 0x4020000000
  classAndCeiling : UInt64 := 0x0101
  amounts : PerClass UInt64 := ⟨0, 20, 10⟩
  deriving DecidableEq, Repr, Inhabited

/-- The calls of `spawn_segment` by `p`, and those of `spawn_grant`. -/
def segments (p : ObjectRef) (s : State) (l : List Segment) : Except Error State :=
  l.foldlM (fun s t => s.spawnSegment p t false) s
@[inherit_doc segments] def grants (p : ObjectRef) (s : State) (l : List Grant) :
    Except Error State :=
  l.foldlM (fun s g => s.spawnGrant p g.source g.rights g.slot false) s

/-- The staging of the child `x` by `p`: `spawn_begin`, the segments and then
the grants. -/
def stage (s : State) (p : ObjectRef) (x : Child) : Except Error State := do
  let s ← s.spawnBegin p x.create x.slotsAndMasks x.pageShares x.objectShares x.image false
  grants p (← segments p s x.segments) x.grants

/-- `spawn_commit` of the child `x` by the thread `t` of `p`, at the time 1000,
and its calls of `acknowledge`; the commit alone, at a fault-injection point
when `armed`, is `commitOnly`. -/
def commitOnly (s : State) (p t : ObjectRef) (x : Child) (armed : Bool := false) :
    Except Error (State × Step) :=
  s.spawnCommit sampleClasses p t ⟨x.create, x.entry, x.classAndCeiling, x.amounts⟩ 1000 armed
@[inherit_doc commitOnly] def commit (s : State) (p t : ObjectRef) (x : Child) :
    Except Error (State × List Plan × Step) := do
  finish p 64 (← commitOnly s p t x)

/-- The creation of the child `x` by the thread `t` of `p`: the staging, the
commit and its calls of `acknowledge`. -/
def spawn (s : State) (p t : ObjectRef) (x : Child) : Except Error (State × List Plan × Step) := do
  commit (← stage s p x) p t x

/-! ## The boot and the fixture -/

/-- The plan of the root: the page of the boot information, the page of its
instructions, its 3 pages for writing, the 16 pages of its stack and the 9
pages of the boot bundle; its entry is the first address of its
instructions. -/
def ROOT_PLAN : RootPlan :=
  ⟨[⟨0x4000000000, 1, .privatePage 0, .readOnly⟩, ⟨0x4000001000, 1, .bundle 4096, .readExecute⟩,
    ⟨0x4000002000, 3, .privatePage 1, .readWrite⟩, ⟨0x40001F0000, 16, .privatePage 4, .readWrite⟩,
    ⟨0x4000200000, 9, .bundle 0, .readOnly⟩], 0x4000001000⟩

/-- `boot_root` with `root_vm_pages` 128, and its calls of `acknowledge`. -/
def boot (s : State) : Except Error (State × List Plan × Step) := do
  finish R 64 (← s.bootRoot 128 ROOT_PLAN 1000 false)

/-- The state after the boot of the root. -/
def booted : Option State := do (boot (← start)).toOption.map (·.1)

/-- The fixture, none when an entry refuses it. -/
def fixture : Option State := do (spawn (← booted) R RT {}).toOption.map (·.1)

/-- The fixture. -/
def F : State := fixture.getD default

/-! ## Steps of the capabilities component -/

/-- The state after a transition of the layer of the capabilities component,
or its error by the name of that component, `InvalidState` when it is not
enabled. The thread that an endpoint binds is cleared with its slot. -/
def onCaps (s : State) (a : Spec.Capabilities.Action) : Except Error State :=
  match s.core.caps.apply a with
  | some (.ok caps) =>
    let free (i : Nat) := ((caps.kernel.table.slot? .endpoint i).bind (·.owner?)).isNone
    .ok { s with core := { s.core with
      caps, bound := s.core.bound.mapIdx fun i t => if free i then none else t } }
  | some (.error e) => .error (.ofCapability e)
  | none => .error .invalidState

/-- The reaping of the process `p` with its thread `t`, which has `pages`
private pages, as far as this state holds it: the steps of the teardown of its
table, the return of its pages, and the release of the two slots. It writes the
layer of the capabilities component alone: the links, the pairs of threads and
processes and the pools of the upper layer stay as they were, so the state after
it does not keep the invariants of that layer, and no test commits from it. -/
def reap (s : State) (p t : ObjectRef) (pages : UInt64) : Except Error State :=
  ((List.range (s.core.caps.state.slots)).map fun i =>
      Spec.Capabilities.Action.teardownStep p (UInt64.ofNat i)).foldlM onCaps s >>= fun s => do
    let s ← onCaps s (.kernel (.count p .loadedPages pages .credit false))
    onCaps s (.kernel (.reap p t .ordinary false))

/-! ## The writes of the tests -/

/-- The state in which the process of slot `i` is no longer alive, as its kill
leaves the state of this component. -/
def leaveAlive (s : State) (i : Nat) : State :=
  { s with core.alive := s.core.alive.set i false }

/-- The state with every slot of the pool `q` at generation `g`. The slots of
the other pools keep theirs. -/
def setGenerations (s : State) (q : Pool) (g : UInt64) : State :=
  let set (t : Objects.ObjectTable) (i : Nat) := Objects.setGeneration t q i g
  { s with core.caps.kernel.table := (List.range (s.core.table.capacity q)).foldl set s.core.table }

/-- The state with `n` free frames. -/
def setFree (s : State) (n : Nat) : State := { s with core.freeFrames := n }

/-- The state with the slots `l` of the ASID allocator. -/
def setAsids (s : State) (l : List AsidSlot) : State := { s with core.asids := l }

/-- The state in which the thread `t` runs on its own context since 1000. -/
def running (s : State) (t : ObjectRef) : State := { s with core.dispatch := some ⟨t, t, 1000⟩ }

/-! ## The reads of the tests -/

/-- What an entry of a table holds: the generation of its slot, the kind and
the reference of its object, its rights and its badge. -/
structure Held where
  generation : UInt64
  kind : Objects.Kind
  object : ObjectRef
  rights : UInt8
  badge : UInt64
  deriving DecidableEq, Repr

/-- What slot `i` of the table of `p` holds; none when it holds no capability. -/
def heldAt (s : State) (p : ObjectRef) (i : Nat) : Option Held :=
  let e := s.core.caps.state.view p i
  if e.filled then some ⟨e.generation, e.kind, e.object, e.rights, e.badge⟩ else none

/-- The table of `p`: the slots that hold a capability, each with what it
holds. -/
def tableOf (s : State) (p : ObjectRef) : List (Nat × Held) :=
  (List.range s.core.caps.state.slots).filterMap fun i => (heldAt s p i).map (i, ·)

/-- An item of the quota record of `p`: the limit, the ordinary and the control
usage. -/
def itemOf (s : State) (p : ObjectRef) (i : Item) : Option ItemQuota :=
  (s.core.caps.state.record? p.slot.toNat).map (·.get i)

/-- A slot of the object table: its generation and its owner, none when it is
not allocated. -/
structure Owned where
  generation : UInt64
  owner : Option Objects.Owner
  deriving DecidableEq, Repr

/-- Slot `i` of the pool `q`. -/
def slotOf (s : State) (q : Pool) (i : Nat) : Option Owned :=
  (s.core.table.slot? q i).map fun x => ⟨x.generation, x.owner?⟩

/-! ## The fields of the contract

The fixture as the contract writes it: the four capabilities of R; its limits
of endpoints and of notifications, 8 each, and those of P, 0; the root in the
reserved tails and P with S in the first slots; and P alive. Beside them, the
values that the choices above give: the usage of the root, the shares and the
pages of P, the class of S and the context of each thread. -/

/-- The limits of the loading part are those that `loader::validate` accepts. -/
def limitsAccepted : Bool :=
  match Loader.limitsStep ⟨92, 32, 20, 9, 4⟩ LIMITS with
  | .ok l => l == LIMITS
  | .error _ => false

#guard fixture.isSome
#guard limitsAccepted
#guard tableOf F R == [(0, ⟨1, .process, R, 31, 0⟩), (1, ⟨1, .thread, RT, 15, 0⟩),
  (2, ⟨1, .process, P, 31, 0⟩), (3, ⟨1, .thread, S, 15, 0⟩)]
#guard tableOf F P == [(0, ⟨1, .process, P, 31, 0⟩), (1, ⟨1, .thread, S, 15, 0⟩)]
#guard itemOf F R .endpoints == some ⟨8, 0, 0⟩ && itemOf F R .notifications == some ⟨8, 0, 0⟩
#guard itemOf F P .endpoints == some ⟨0, 0, 0⟩ && itemOf F P .notifications == some ⟨0, 0, 0⟩
#guard slotOf F .process 3 == some ⟨1, some .kernel⟩ && slotOf F .thread 7 == some ⟨1, some .kernel⟩
#guard slotOf F .process 0 == some ⟨1, some (.process R)⟩ &&
  slotOf F .thread 0 == some ⟨1, some (.process R)⟩
#guard F.core.processOf == [some P, none, none, none, none, none, none, some R]
#guard F.core.alive == [true, false, false, true] && F.records == List.replicate 4 .empty
#guard F.core.table.counts .process == ⟨2, 2, 0⟩ && F.core.table.counts .thread == ⟨6, 2, 0⟩
#guard F.core.table.counts .endpoint == ⟨8, 0, 0⟩ && F.core.table.counts .notification == ⟨8, 0, 0⟩
#guard itemOf F R .childProcesses == some ⟨3, 1, 0⟩
#guard itemOf F R .capabilitySlots == some ⟨16, 4, 0⟩
#guard itemOf F R .committedPages == some ⟨112, 0, 0⟩ && itemOf F R .loadedPages == some ⟨62, 19, 0⟩
#guard itemOf F P .childProcesses == some ⟨0, 0, 0⟩
#guard itemOf F P .capabilitySlots == some ⟨16, 2, 0⟩
#guard itemOf F P .committedPages == some ⟨16, 0, 0⟩ && itemOf F P .loadedPages == some ⟨2, 2, 0⟩
#guard F.core.freeFrames == 30 && F.core.bound == List.replicate 8 none
#guard F.core.ready == [true, false, false, false, false, false, false, true]
#guard F.core.contexts == [some (Context.Context.new 0x4020000000 0x4020200000), none, none, none,
  none, none, none, some (Context.Context.new 0x4000001000 0x4000200000)]
#guard (F.core.ledger.state.recordAt 0).cls == .interactive &&
  (F.core.ledger.state.recordAt 0).holdings == ⟨0, 20, 10⟩ &&
  (F.core.ledger.state.recordAt 7).holdings == ⟨20, 30, 10⟩

end Krepi.SpecTests.Creation
