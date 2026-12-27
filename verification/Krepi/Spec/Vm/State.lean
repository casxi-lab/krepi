module

public import Krepi.Spec.Vm.Config
public import Krepi.Spec.Vm.Pool

/-!
# VM: the state

The state on which the entries of the `vm` component act
(`docs/domains/memory/vm/contract.md`, `State fields`), the resolution of the reference of
a process, which eight entries share, and `Pool::take`, the entry that only resolves and
takes. The state has five parts:

- `kernel`, the composed layer of the objects component (`Krepi.Spec.Objects.Kernel`): the
  object table with the quota record of each process and its abstract counts of committed
  VM pages and of private pages of loaded images. `vm_regions` is read from its
  capacities;
- `config`, the `Config` that `check_config` gave at the boot;
- `pool`, the page pool with the committed chain of each process slot;
- `contents`, the bytes of each frame of the pool;
- `spaces`, for each process slot its region table and what the rules of this component
  read or write of the address space of its process.

A region table is one value, `Regions`: the VM head with the rows in use. A row is keyed
by the start of its region, and the rows are in address order, as the contract links them;
the number of a row, an internal identifier that no output carries, is not in the state,
and that a new region takes the lowest free row is therefore not stated.

These fields are **local abstractions**: a value as wide as the rules of this component
need, of a state that belongs to another component, which that component or the proof
named here is to align with its own.

- `Space.leaves`, the leaves of the lower tables of the process that map a frame of the
  pool, among them every leaf of the VM window, and `Space.tables`, the tables of its
  segment in use: the page-tables component, on whose table set `Tables::map_page`,
  `unmap_page` and `lookup_page` act. Statements of this component state that alignment. A
  commit adds all the tables that it needs to the number at its write-back, while the
  table set takes each with the plan that needs it.
- `Space.reset`, whether the lower tables of the process have been reset: the lifecycle
  component, whose destruction resets them before the revocation of the frames.
- `Space.untaken`, the private pages that the creation of the process has charged and not
  yet taken: the creation component, whose commit charges them before its write-back and
  takes them after it.
- `Space.outside`, the private pages of loaded images that are not frames of the pool,
  those of the root in its private allocation: the creation component, whose boot of the
  root charges them.
- `contents`: the bytes of a frame are the memory of its holder and no field of the
  kernel. A frame plan and the holder of the frame write them, so the proof of the
  execution of the plans and of the user memory is to align them.

A plan takes effect in the state when it is acknowledged: a composer calls `acknowledge`
only once the architecture crate has executed the plan in flight, a premise of this
specification.
-/

@[expose] public section

namespace Krepi.Spec.Vm

open Krepi.Spec.Objects (Kernel ObjectRef QuotaRecord)
open Krepi.Spec.PageTables (Kind PAGE_SIZE)

/-! ## Regions -/

/-- The phase of a region (`Two-phase release`): live, or pending with its progress, the
number of its pages from its start that the steps of its release have examined. -/
inductive Phase where
  | live
  | pending (progress : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- A row of a region table (`Terms`, Row): the start of the region, a virtual address,
which names it; its pages; the count of its pages that hold a frame; and its phase. -/
structure Region where
  start : Nat
  pages : Nat
  count : Nat
  phase : Phase
  deriving DecidableEq, Repr, Inhabited

/-- The end of a region, exclusive. -/
def Region.stop (r : Region) : Nat := r.start + PAGE_SIZE * r.pages

/-- Whether a virtual address lies in the region. -/
def Region.contains (r : Region) (address : Nat) : Bool := r.start ≤ address && address < r.stop

/-- Whether the release of the region is pending. -/
def Region.isPending (r : Region) : Bool :=
  match r.phase with
  | .live => false
  | .pending _ => true

/-! ## The cursor -/

/-- What the cursor of an operation on a region holds of its progress: the start of the
region, which names its row; the page whose plans are in flight and the end, exclusive, of
the pages of the operation, or of the step of a release; and the frame of that page. -/
structure Work where
  region : Nat
  page : Nat
  stop : Nat
  frame : Nat
  deriving DecidableEq, Repr, Inhabited

/-- The cursor of a VM head (`Terms`, Cursor), by the operation in progress:

- a commit, whose page has one plan, its map;
- a decommit and a step of a release, whose page has two: its unmap, and the zero plan of
  its frame, which is in flight when `zeroing`;
- an `mprotect`, whose page has two as well: its unmap, and its map with the kind `kind`,
  which is in flight when `mapping`;
- a step of a revocation, with the frame of the zero plan in flight, the head of the
  chain, and the number `left` of the frames that the step may still take, that one among
  them. -/
inductive Cursor where
  | commit (work : Work)
  | decommit (work : Work) (zeroing : Bool)
  | mprotect (work : Work) (kind : Kind) (mapping : Bool)
  | release (work : Work) (zeroing : Bool)
  | revoke (frame left : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- The plan in flight of a cursor. -/
def Cursor.plan : Cursor → Plan
  | .commit w => .map (addressOf w.page) w.frame .userReadWrite
  | .decommit w false | .release w false | .mprotect w _ false => .unmap (addressOf w.page)
  | .decommit w true | .release w true => .zero w.frame
  | .mprotect w k true => .map (addressOf w.page) w.frame k
  | .revoke f _ => .zero f

/-! ## The region table -/

/-- `vm::Regions` with the rows of its table (`Terms`, VM head; Region table): the regions
of the process in address order; the 2 MiB slots of its VM window that hold a level 3
table (`slotOf`), each once, in the order in which commits first needed them, which no
rule reads; and the cursor of the operation in progress, none between transitions. -/
structure Regions where
  regions : List Region
  slots : List Nat
  cursor : Option Cursor
  deriving DecidableEq, Repr, Inhabited

/-- `Regions::new()`: no region, no slot with a table and no operation in progress. -/
def Regions.new : Regions := ⟨[], [], none⟩

/-- Whether a plan is in flight: whether there is a cursor. -/
def Regions.inFlight (h : Regions) : Bool := h.cursor.isSome

/-- The region in which a virtual address lies. -/
def Regions.regionAt (h : Regions) (address : Nat) : Option Region :=
  h.regions.find? (·.contains address)

/-- The region that starts at a virtual address. -/
def Regions.startingAt (h : Regions) (address : Nat) : Option Region :=
  h.regions.find? (·.start == address)

/-- The rows with a new one at its place in address order. -/
def insertRegion (r : Region) : List Region → List Region
  | [] => [r]
  | x :: rest => if r.start < x.start then r :: x :: rest else x :: insertRegion r rest

/-- The table with a new region. -/
def Regions.insert (h : Regions) (r : Region) : Regions :=
  { h with regions := insertRegion r h.regions }

/-- The table with the region that starts at `start` changed. -/
def Regions.change (h : Regions) (start : Nat) (f : Region → Region) : Regions :=
  { h with regions := h.regions.map fun r => if r.start = start then f r else r }

/-- The table without the region that starts at `start`. -/
def Regions.remove (h : Regions) (start : Nat) : Regions :=
  { h with regions := h.regions.filter (·.start != start) }

/-! ## The space of a process slot -/

/-- A leaf of the lower tables of a process that maps a frame of the pool: its page, the
frame and its kind. -/
structure Leaf where
  page : Nat
  frame : Nat
  kind : Kind
  deriving DecidableEq, Repr, Inhabited

/-- What the state holds for a process slot: the region table of its process and the local
abstractions of its address space. The leaves are a set of at most one leaf for a page:
the order of the list is that in which they were mapped, the last first, and no rule reads
it. -/
structure Space where
  head : Regions
  leaves : List Leaf
  tables : Nat
  reset : Bool
  untaken : Nat
  outside : Nat
  deriving DecidableEq, Repr, Inhabited

/-- The space of a slot that holds no process. -/
def Space.empty : Space := ⟨.new, [], 0, false, 0, 0⟩

/-- `Tables::lookup_page` as this component reads it: the leaf of a page, none when it is
not mapped. A page of a region is committed exactly when it has a leaf (`VM window and
regions`, The record of the pages). -/
def Space.leafAt (x : Space) (page : Nat) : Option Leaf := x.leaves.find? (·.page == page)

/-- Whether a page of a region is committed. -/
def Space.committed (x : Space) (page : Nat) : Bool := (x.leafAt page).isSome

/-- The space with a page mapped, after the write plan of `Tables::map_page`. -/
def Space.map (x : Space) (l : Leaf) : Space := { x with leaves := l :: x.leaves }

/-- The space with a page not mapped, after the write plan of `Tables::unmap_page`. -/
def Space.unmap (x : Space) (page : Nat) : Space :=
  { x with leaves := x.leaves.filter (·.page != page) }

/-! ## The state -/

/-- The state of the component. `spaces` has one element for each slot of the process pool
and `contents` one for each frame: a number that stands for the 4096 bytes of the frame, 0
when each of them is 0. -/
structure State where
  kernel : Kernel
  config : Config
  pool : Pool
  contents : List Nat
  spaces : List Space
  deriving DecidableEq, Repr, Inhabited

/-- The state before the boot of the root: the layer of the objects component as
`ObjectTable::new` builds it, the `Config` of the boot, the pool that `Pool::new` gives
for the frames from `base`, whose bytes are `contents`, and no process. -/
def State.init (kernel : Kernel) (config : Config) (base : UInt64) (contents : List Nat) : State :=
  let processes := kernel.table.capacity .process
  { kernel, config, contents
    pool := .new base config.poolPages.toNat processes
    spaces := List.replicate processes .empty }

/-- The space of process slot `i`. -/
def State.spaceAt (s : State) (i : Nat) : Space := s.spaces.getD i .empty

/-- The state with the space of process slot `i` changed. -/
def State.changeSpace (s : State) (i : Nat) (f : Space → Space) : State :=
  { s with spaces := s.spaces.modify i f }

/-- What stands for the bytes of frame `f`. -/
def State.contentAt (s : State) (f : Nat) : Nat := s.contents.getD f 0

/-- The rows of a region table, `vm_regions` of the capacity record. -/
def State.rows (s : State) : Nat := s.kernel.table.caps.record.vmRegions.toNat

/-- Whether process slot `i` holds a process, alive or not. -/
def State.occupied (s : State) (i : Nat) : Bool :=
  (s.kernel.table.slot? .process i).any (·.owner?.isSome)

/-- The quota record of process slot `i`. -/
def State.recordAt (s : State) (i : Nat) : QuotaRecord :=
  (s.kernel.table.slot? .process i).elim .zero (·.record)

/-! ## The reference of a process -/

/-- The process slot that a reference names (`Errors`, Order): `WrongPool` for one of
another pool than the process pool, and then `StaleReference` for one whose slot number
the pool does not have, or whose slot is not allocated or has another generation. It asks
whether the reference resolves, not whether the process is Alive, a state of the lifecycle
component: `revoke_step` takes the reference of a process that has left Alive. -/
def State.resolve (s : State) (process : ObjectRef) : Except Error Nat :=
  match s.kernel.table.resolve process .process with
  | .ok _ => .ok process.slot.toNat
  | .error e => .error (.ofObject e)

/-! ## The premises of the entries

The entries do not check what their composers guarantee; the steps of the component take
it as a premise, by these names. -/

/-- The premise of the five operations: the reference resolves and the tables of its
process have not been reset. The dispatch guarantees it, since only the running thread of
a live process calls them (`Extractability`), and the lifecycle component removes that
thread before it resets the tables. -/
abbrev State.Running (s : State) (process : ObjectRef) : Prop :=
  (s.resolve process).isOk = true ∧ (s.spaceAt process.slot.toNat).reset = false

/-- The premise of `revoke_step` (`Revocation at process destruction`, Premises): the
reference resolves and the tables of its process have been reset, so that no table entry
and, after the invalidation of the ASID, which the state does not hold, no TLB entry names
a frame of the process. The lifecycle component guarantees it. -/
abbrev State.Reset (s : State) (process : ObjectRef) : Prop :=
  (s.resolve process).isOk = true ∧ (s.spaceAt process.slot.toNat).reset = true

/-- The premise of `Pool::take` (`Configuration and the page pool`; `Quotas`): the
operations of the process have not started and its tables have not been reset, no plan of
this component is in flight in its VM head, and it has a private page that is charged and
not yet taken. The commit of its creation guarantees it. -/
abbrev State.Loading (s : State) (process : ObjectRef) : Prop :=
  s.Running process ∧ (s.spaceAt process.slot.toNat).head.inFlight = false ∧
    0 < (s.spaceAt process.slot.toNat).untaken

/-! ## `Pool::take` -/

/-- `Pool::take(process)`: the top frame of the free stack, taken as a loaded frame of the
process and linked at the head of its chain, by its physical address; `OutOfPages` for an
empty pool. The commit of a creation has charged the page before its write-back, so the
take changes no quota; it counts one page less that is charged and not yet taken, a number
that `State.Loading` keeps above 0. It has no fault-injection point. -/
def State.take (s : State) (process : ObjectRef) : Except Error (State × UInt64) := do
  let i ← s.resolve process
  let some (f, pool) := s.pool.take i .loaded | throw .outOfPages
  pure ({ s with pool }.changeSpace i fun x => { x with untaken := x.untaken - 1 },
    UInt64.ofNat (s.pool.addressOf f))

end Krepi.Spec.Vm
