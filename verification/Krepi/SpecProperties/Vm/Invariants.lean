module

public import Krepi.Spec.Vm.Composed
public import Krepi.SpecProperties.Objects.Invariants

/-!
# VM: the invariants

The invariants of the state on which the entries of the `vm` component act (`Krepi.Spec.Vm.State`),
and the statements that the states before the boot of the root establish them, that each entry that
writes the state preserves them, and that the steps of the other components preserve them
(`docs/domains/memory/vm/contract.md`).

One is **structural**, the shape of the values and the bounds of the numbers that the entries
convert: `State.WellFormed`. Ten are **functional**:

- `State.RegionsDisjoint`: the rows of a region table are regions of the window that do not overlap;
- `State.OneHolder`: every frame of the pool is free or on the chain of one process;
- `State.FreeFramesZero`: a free frame reads 0;
- `State.LeavesHeld`: a page maps a frame that its process holds, each frame once, without
  execution;
- `State.CommittedMapped`: a committed frame is mapped, or its page has a plan to come;
- `State.CountsExact`: the count of a region is that of its pages that hold a frame;
- `State.UsageCounted`: the usages of a process are the pages that it holds;
- `State.TablesCounted`: the tables of the VM window of a process are counted;
- `State.PendingSwept`: a release has left no page behind it;
- `State.CursorSettled`: a cursor names a plan that the state admits.

**A process whose tables have been reset.** The reset removes every mapping and leaves the rows, the
counts and the slots of the region table as they were until the revocation completes, which does not
lower a count either. So what `CommittedMapped`, `CountsExact`, `TablesCounted` and `PendingSwept`
say of the mapped pages, the counts and the slots is said of a process whose tables have not been
reset.

**Frames in transit.** Between two plans of an operation some committed frames of a process are
mapped by no page: those that a commit has taken for its pages that are not mapped yet, that of the
page of a decommit or of a release whose zero plan is in flight, and that of the page of an
`mprotect` whose map is in flight. They are the frames in transit (`State.inTransit`), of which
`CommittedMapped`, `CountsExact` and `CursorSettled` speak.

Each invariant names the steps that establish it, those whose preservation needs care, those that
read it, and whether the kernel can check it on its own state at the boot. Every invariant
quantifies over the process slots, the rows, the leaves or the frames of a state, so each is
decidable in the specification; `State.Holds` is evaluated one invariant at a time, since the
instance of the whole conjunction is beyond the default `synthInstance.maxSize`.

A statement of preservation takes the eleven invariants as its premise and no reachability. It takes
none of the functional invariants of the objects component either: a usage above its limit is a
state that it admits. The definitions of the invariants extend the namespace of the specification;
the statements are propositions that theorems below `Krepi.Proofs.Vm` prove.
-/

@[expose] public section

namespace Krepi.Spec.Vm

open Krepi.Spec.Objects (CountedItem Owner)
open Krepi.Spec.PageTables (ENTRIES MAX_BITS PAGE_SIZE)

/-! ## The frames in transit -/

/-- The frames of `n` pages of a commit from one that the chain, its head first, links as `f`: `f`,
the frame that the chain links just before it, and so on towards the head, as many as there are. -/
def framesFrom (chain : List Holding) : Nat → Nat → List Nat
  | _, 0 => []
  | f, n + 1 => f :: (before f chain).elim [] (framesFrom chain · n)

/-- The frames that an operation has in transit while its plan is in flight, by its cursor: for a
commit, that of the page in flight and those of its later pages, up to `stop`, which
`State.CursorSettled` keeps above that page; the frame of the page whose zero plan is in flight, or
the second plan of an `mprotect`; and none while an unmap is in flight, whose page is still mapped,
or for a revocation, whose process maps no page. -/
def Cursor.inTransit (chain : List Holding) : Cursor → List Nat
  | .commit w => framesFrom chain w.frame (w.stop - w.page)
  | .decommit w true | .release w true | .mprotect w _ true => [w.frame]
  | .decommit _ false | .release _ false | .mprotect _ _ false | .revoke .. => []

/-- The frames in transit of the process of slot `i`. -/
def State.inTransit (s : State) (i : Nat) : List Nat :=
  (s.spaceAt i).head.cursor.elim [] (·.inTransit (s.pool.chainAt i))

/-- The start of the region of the operation in progress, none for a revocation. -/
def Cursor.region : Cursor → Option Nat
  | .commit w | .decommit w _ | .mprotect w .. | .release w _ => some w.region
  | .revoke .. => none

/-! ## Structural invariant -/

/-- **Structural invariant.** The state of the objects component is well-formed, so a region table
has at most `MAX_REGIONS` rows; it is booted, or no process slot holds a process; there is one space
and one chain for each process slot and one number for the bytes of each frame; the pool has the
frames of the `Config`, whose three counts are within the bounds of `check_config`, from a multiple
of 4096 on, within the physical addresses; and a slot without a process has the empty space. With
these the physical address of every frame is exact in 64 bits.

Established by `ObjectTable::new`, `check_config`, the carving of the boot and `Pool::new`;
preserved by every step, none of which changes a capacity, the `Config` or the range of the pool;
the boot of the root and the creation of a process write a new space, and a reap leaves the empty
one. Read by every entry that reads or writes a slot by its number, and by `Pool::take` and
`Pool::next`, which give an address. Boot check: yes, on the capacities, the `Config` and the range
of the pool. -/
abbrev State.WellFormed (s : State) : Prop :=
  s.kernel.WellFormed ∧
    (s.kernel.booted = true ∨ ∀ i < s.kernel.table.capacity .process, s.occupied i = false) ∧
    s.spaces.length = s.kernel.table.capacity .process ∧
    s.pool.chains.length = s.kernel.table.capacity .process ∧
    s.contents.length = s.pool.frames ∧ s.pool.frames = s.config.poolPages.toNat ∧
    1 ≤ s.config.rootVmPages.toNat ∧ 1 ≤ s.config.vmPageCap.toNat ∧
    1 ≤ s.config.poolPages.toNat ∧ s.config.poolPages.toNat ≤ MAX_POOL_PAGES ∧
    s.pool.base.toNat % PAGE_SIZE = 0 ∧
    s.pool.base.toNat + PAGE_SIZE * s.pool.frames ≤ 2 ^ MAX_BITS ∧
    ∀ i < s.spaces.length, s.occupied i = true ∨ s.spaceAt i = .empty

/-! ## The regions -/

/-- **The regions of a process do not overlap** (`VM window and regions`, Regions; Rows). A region
table has at most the rows of the capacity record in use; each is a region of at least one page that
starts at a multiple of 4096 and lies in the VM window, whose count and whose progress are at most
its pages; and the rows are in address order, each region ending at or before the start of the next.
So an address lies in at most one region, and a start names one row.

Established by `Regions::new`; preserved by `reserve`, whose checks find the range in the window and
outside every region and a free row, by a commit, whose pages are of its region and not committed
before, and by a release, whose progress stops at the end of its region; read by every operation
that finds the region of an address, by the lowest place of a `reserve`, and by the bound of the
steps of a release. Boot check: yes, every region table is empty. -/
abbrev State.RegionsDisjoint (s : State) : Prop :=
  ∀ x ∈ s.spaces, x.head.regions.length ≤ s.rows ∧
    (∀ r ∈ x.head.regions, r.start % PAGE_SIZE = 0 ∧ 1 ≤ r.pages ∧
      WINDOW.holds r.start r.pages = true ∧ r.count ≤ r.pages ∧ r.progress ≤ r.pages) ∧
    x.head.regions.Pairwise fun a b => a.stop ≤ b.start

/-! ## The frames -/

/-- **Every frame has one holder** (`Configuration and the page pool`, The pool). The free stack and
the chains of all process slots together hold every frame of the pool exactly once, and nothing
else; and the chain of a slot without a process is empty.

Established by `Pool::new`, whose stack holds every frame; preserved by `Pool::take` and a commit,
which move the top of the stack to a chain, and by the `acknowledge` of a zero plan, which moves a
frame of a chain to the top; a reap finds the chain of its process empty, since its usages are 0.
Read by every step that names a frame: a frame that a process holds is no frame of another, and a
frame that is taken is mapped nowhere. Boot check: yes, linear in the frames. -/
abbrev State.OneHolder (s : State) : Prop :=
  (s.pool.stack ++ s.pool.chains.flatMap (·.map (·.frame))).Perm (List.range s.pool.frames) ∧
    ∀ i < s.pool.chains.length, s.occupied i = true ∨ s.pool.chainAt i = []

/-- Whether the operation in progress is a commit. -/
def Cursor.isCommit : Cursor → Bool
  | .commit _ => true
  | .decommit .. | .mprotect .. | .release .. | .revoke .. => false

/-- **A free frame is zero** (`Configuration and the page pool`, The pool; `Acknowledgement and
reclamation`, Reclamation). Each frame of the free stack reads 0, and so does each frame that a
commit has taken for a page that it has not mapped yet.

Established by the carving of the pool, which zeroes it before `Pool::new`; preserved by the
`acknowledge` of a zero plan, whose frame reads 0 when it goes back, and by a commit, which takes
free frames; a store of EL0 and a copy of the creation of a process write frames that the process
holds and that no commit has in transit. Read by a commit, whose pages read 0. Boot check: no: the
bytes of a frame are no field of the kernel, and the boot zeroes them itself. -/
abbrev State.FreeFramesZero (s : State) : Prop :=
  (∀ f ∈ s.pool.stack, s.contentAt f = 0) ∧
    ∀ i < s.spaces.length, (s.spaceAt i).head.cursor.any (·.isCommit) = true →
      ∀ f ∈ s.inTransit i, s.contentAt f = 0

/-! ## The mapped pages -/

/-- Whether a leaf of the process of slot `i` maps what its page may map. A page of the VM window
lies in a region of the process and maps a committed frame of it, read-write or read-only; a page
below the window, one of its image, maps a loaded frame of it, read-write; and no other page maps a
frame of the pool. -/
def State.leafHeld (s : State) (i : Nat) (l : Leaf) : Bool :=
  let address := addressOf l.page
  if WINDOW.contains address then
    s.pool.kindOf i l.frame == some .committed && ((s.spaceAt i).head.regionAt address).isSome &&
      (l.kind == .userReadWrite || l.kind == .userReadOnly)
  else
    address < WINDOW.start && s.pool.kindOf i l.frame == some .loaded && l.kind == .userReadWrite

/-- **A mapped frame is held by its process** (`Configuration and the page pool`, The pool;
`Protection and W^X`). A page of a process has at most one leaf, and no two pages map one frame;
every leaf is as `State.leafHeld` states, so every mapped page of the VM window lies in a region of
the process, and no kind is executable; and a process whose tables have been reset maps nothing.

Established by the creation of a process, which starts with empty lower tables; preserved by the
`acknowledge` of a map, whose frame is in transit, and of an unmap; by a release that completes,
whose region has no page left; by the creation of a process, which maps each private page once,
below the window; and by the reset. Read by `reserve`, whose new region has no mapped page, by the
unmap plans, whose frame is on the chain, by the credit, whose item is that of the kind, and by the
statement that no page is executable. Boot check: yes, no lower table has a leaf. -/
abbrev State.LeavesHeld (s : State) : Prop :=
  ∀ i < s.spaces.length, ((s.spaceAt i).leaves.map (·.page)).Nodup ∧
    ((s.spaceAt i).leaves.map (·.frame)).Nodup ∧
    (∀ l ∈ (s.spaceAt i).leaves, s.leafHeld i l = true) ∧
    ((s.spaceAt i).reset = true → (s.spaceAt i).leaves = [])

/-- Whether a leaf of the space maps the frame. -/
def Space.mapsFrame (x : Space) (frame : Nat) : Bool := x.leaves.any (·.frame == frame)

/-- **A committed frame is mapped** (`Terms`, Committed page; `Acknowledgement and reclamation`).
Each committed frame of a process whose tables have not been reset is mapped by a page of it, or is
in transit; a loaded frame need not be, before the creation of its process has mapped it.

Established by the creation of a process, whose chain has no committed frame; preserved by a commit,
whose frames are in transit until each is mapped, by the `acknowledge` of an unmap, whose frame is
then in transit, and by that of a zero plan, whose frame leaves the chain. Read by the end of a
release: with no mapped page left in its region, no frame of the region is left on the chain. Boot
check: yes, no process holds a frame. -/
abbrev State.CommittedMapped (s : State) : Prop :=
  ∀ i < s.spaces.length, (s.spaceAt i).reset = true ∨
    ∀ h ∈ s.pool.chainAt i, h.kind = .committed →
      (s.spaceAt i).mapsFrame h.frame = true ∨ h.frame ∈ s.inTransit i

/-! ## The counts -/

/-- The mapped pages of a region. -/
def Space.mappedIn (x : Space) (r : Region) : Nat :=
  x.leaves.countP fun l => r.contains (addressOf l.page)

/-- The frames in transit of a region of the process of slot `i`: all of them for the region of the
operation in progress, none for another. -/
def State.transitIn (s : State) (i : Nat) (r : Region) : Nat :=
  if (s.spaceAt i).head.cursor.bind (·.region) = some r.start then (s.inTransit i).length else 0

/-- **The count of a region is exact** (`Terms`, Row). For a process whose tables have not been
reset, the count of each region is the number of its pages that hold a frame: the mapped ones, and
with those that a commit has yet to map, or whose frame has been unmapped, the frames in transit of
the operation on it.

Established by `reserve`, whose region has no mapped page; preserved by a commit, which raises the
count at its write-back by the frames that are then in transit, and by the `acknowledge` of a zero
plan, which lowers it with the return of the frame; a store, a copy and a page of an image change no
page of the window. Read by the end of a release, which completes a region whose count is 0, and by
the return of a frame, whose region counts it. Boot check: yes, every region table is empty. -/
abbrev State.CountsExact (s : State) : Prop :=
  ∀ i < s.spaces.length, (s.spaceAt i).reset = true ∨
    ∀ r ∈ (s.spaceAt i).head.regions, r.count = (s.spaceAt i).mappedIn r + s.transitIn i r

/-- The frames of the kind `k` that the process of slot `i` holds. -/
def Pool.heldBy (p : Pool) (i : Nat) (k : FrameKind) : Nat := (p.chainAt i).countP (·.kind == k)

/-- The owner of the process of slot `i`, the kernel domain for the root alone. -/
def State.ownerAt (s : State) (i : Nat) : Option Owner :=
  (s.kernel.table.slot? .process i).bind (·.owner?)

/-- Whether the item of the process of slot `i` counts `n` pages: its ordinary usage and the
abstract count of the objects component are `n`, and its control usage is 0. -/
abbrev State.Uses (s : State) (i : Nat) (item : CountedItem) (n : Nat) : Prop :=
  ((s.recordAt i).get item.item).ordinary.toNat = n ∧
    ((s.recordAt i).get item.item).control.toNat = 0 ∧ (s.kernel.heldAt i).get item = n

/-- **The usages are the pages held** (`Quotas`, Counting; The cap). For every process slot, the
usage of committed VM pages is the number of the committed frames of its chain, at most
`vm_page_cap`; and that of private pages of loaded images is the number of its loaded frames, with
the private pages that the creation of the process has charged and not yet taken and those that are
not frames of the pool. The root alone has any of the last, and it has none to take. No usage of the
two items is of the control class. The limit of an item is not compared: that a usage is within it
is the objects component's to state.

Established by the state before the boot, without a usage or a frame; preserved by the boot of the
root and the creation of a process, which charge the private pages, by `Pool::take`, which takes one
of them, by a commit, which charges as many pages as it takes after its check of the cap, and by the
return of a frame, which credits its item; no step of another component counts these two items. Read
by the credit, which then finds its page, by the commit, whose checks read the usage, and by the
reap of a process, which needs both usages at 0. Boot check: yes, on the quota records and the
chains. -/
abbrev State.UsageCounted (s : State) : Prop :=
  ∀ i < s.spaces.length, s.Uses i .committedPages (s.pool.heldBy i .committed) ∧
    s.pool.heldBy i .committed ≤ s.config.vmPageCap.toNat ∧
    s.Uses i .loadedPages
      (s.pool.heldBy i .loaded + (s.spaceAt i).untaken + (s.spaceAt i).outside) ∧
    if s.ownerAt i = some .kernel then (s.spaceAt i).untaken = 0 else (s.spaceAt i).outside = 0

/-- The tables of the VM window that a region table records: a level 3 table for each of its slots
and, when it has a slot, the level 2 table of the window. -/
def Regions.windowTables (h : Regions) : Nat :=
  if h.slots.isEmpty then 0 else h.slots.length + 1

/-- Whether the tables of the VM window of a space are counted: its slots are 2 MiB slots of the
window, each once, that of every mapped page of the window among them; and its root table and the
tables of the window are among its tables in use, which are at most those of its segment. -/
def Space.windowCounted (x : Space) : Bool :=
  decide x.head.slots.Nodup && x.head.slots.all (· < ENTRIES) &&
    x.leaves.all (fun l => !WINDOW.contains (addressOf l.page) ||
      x.head.slots.contains (slotOf l.page)) &&
    x.head.windowTables + 1 ≤ x.tables && x.tables ≤ TABLES_PER_SPACE

/-- **The tables are counted** (`Tables and extents`). The tables of a process are counted as
`Space.windowCounted` states, until they are reset; after the reset its root table alone is in use.

Established by the creation of a process, which starts with its root table; preserved by a commit,
which records the slots of its range and counts all the tables that they need at its write-back, and
checks the bound; by the tables that a creation adds, which are of the segment of its process; and
by the reset. No slot leaves a region table before the revocation completes. Read by the check of
the tables of a commit, and by the map plans, for which `map_page` finds its tables. Boot check:
yes, no process has a table. -/
abbrev State.TablesCounted (s : State) : Prop :=
  ∀ i < s.spaces.length, s.occupied i = true →
    if (s.spaceAt i).reset then (s.spaceAt i).tables = 1
    else (s.spaceAt i).windowCounted = true

/-! ## The operations in progress -/

/-- The first page of a region that its release may have left mapped: that after its progress or,
while a step of the release is in progress, whose pages the progress has passed at its write-back,
the page in flight. For a live region it is the first page. -/
def Regions.sweptTo (h : Regions) (r : Region) : Nat :=
  match h.cursor with
  | some (.release w _) => if w.region = r.start then w.page else pageOf r.start + r.progress
  | none | some (.commit _) | some (.decommit ..) | some (.mprotect ..) | some (.revoke ..) =>
    pageOf r.start + r.progress

/-- **A release leaves no page behind it** (`Two-phase release`, Steps). For a process whose tables
have not been reset, no page of a pending region before its progress is mapped, but those that the
step in progress has still to unmap.

Established by the first step of a release; preserved by each later step, which starts at the
progress and finds the first page that is mapped, by the `acknowledge` of its plans, and by a
commit, which refuses a pending region. Read by the end of a release: once its progress has reached
the end of the region, no page of it is mapped, so the row leaves the table and no frame is lost.
Boot check: yes, every region table is empty. -/
abbrev State.PendingSwept (s : State) : Prop :=
  ∀ i < s.spaces.length, (s.spaceAt i).reset = true ∨
    ∀ r ∈ (s.spaceAt i).head.regions, ∀ l ∈ (s.spaceAt i).leaves,
      r.contains (addressOf l.page) = true → (s.spaceAt i).head.sweptTo r ≤ l.page

/-- Whether an operation in progress has its pages in its region, one that satisfies `q`: the page
in flight and the end of its pages, exclusive, which is above it. -/
def Regions.works (h : Regions) (w : Work) (q : Region → Bool) : Bool :=
  (h.startingAt w.region).any fun r =>
    q r && pageOf r.start ≤ w.page && w.page < w.stop && w.stop ≤ pageOf r.start + r.pages

/-- Whether `f` is a committed frame of the process of slot `i` that no page of it maps. -/
def State.taken (s : State) (i f : Nat) : Bool :=
  s.pool.kindOf i f == some .committed && !(s.spaceAt i).mapsFrame f

/-- Whether the frame of an operation in progress is that of its page: before its unmap has been
executed, the page maps it; afterwards the page is not mapped, and the process still holds the
frame. -/
def State.pageInFlight (s : State) (i : Nat) (w : Work) (unmapped : Bool) : Bool :=
  if unmapped then !(s.spaceAt i).committed w.page && s.taken i w.frame
  else ((s.spaceAt i).leafAt w.page).any (·.frame == w.frame)

/-- Whether the cursor of process slot `i` is settled, by its operation:

- a commit, a decommit and an `mprotect` have their pages in a live region, and the tables of the
  process have not been reset. No page that a commit has yet to map is mapped, the slot of each has
  its tables, and the frame in flight and those that the chain links before it are one for each of
  these pages, taken and not mapped. The page of a decommit or of an `mprotect` has its frame in
  flight, and each later page is committed; the slot of the page of an `mprotect`, which it maps
  again, has its tables, the kind that it asks for is read-only or read-write, and a page whose
  unmap is in flight has another;
- a step of a release has its pages in a pending region, up to its progress, and its page has its
  frame in flight;
- a step of a revocation is that of a process whose tables have been reset: its frame heads the
  chain, and the number of the frames that it may still take is at least that one and at most
  `RELEASE_BATCH`; the chain can have fewer, and then the step ends with the last of them. -/
def State.cursorSettled (s : State) (i : Nat) : Bool :=
  let x := s.spaceAt i
  let live (w : Work) := !x.reset && x.head.works w (!·.isPending)
  let later (w : Work) := (List.range' (w.page + 1) (w.stop - (w.page + 1))).all x.committed
  match x.head.cursor with
  | none => true
  | some (.commit w) =>
    live w && (List.range' w.page (w.stop - w.page)).all (fun p =>
        !x.committed p && x.head.slots.contains (slotOf p)) &&
      w.page + (s.inTransit i).length == w.stop && (s.inTransit i).all (s.taken i)
  | some (.decommit w zeroing) => live w && s.pageInFlight i w zeroing && later w
  | some (.mprotect w kind mapping) =>
    live w && s.pageInFlight i w mapping && later w && x.head.slots.contains (slotOf w.page) &&
      (kind == .userReadWrite || kind == .userReadOnly) &&
      (mapping || (x.leafAt w.page).any (·.kind != kind))
  | some (.release w zeroing) =>
    !x.reset && x.head.works w (fun r => r.isPending && w.stop == pageOf r.start + r.progress) &&
      s.pageInFlight i w zeroing
  | some (.revoke f left) =>
    x.reset && (s.pool.chainAt i).head?.any (·.frame == f) && 1 ≤ left && left ≤ RELEASE_BATCH

/-- **The cursors are settled** (`Terms`, Cursor; `Acknowledgement and reclamation`, The round trip
of plans). The cursor of every process slot is settled as `State.cursorSettled` states. In the
kernel no cursor crosses a transition, so at most one process has one; here the plans of several
processes can be in flight, and the steps of the others leave a cursor settled, since they change
neither its region table nor its chain.

Established by `Regions::new`; preserved by each operation, which writes the cursor of its first
page, by `acknowledge`, which advances it or empties it, and by the other steps, which find no plan
in flight in the VM head that they change. Read by `acknowledge`, which then finds the frame on the
chain, the region of the cursor and the frame of the next page, so that it refuses only a VM head
without a plan. Boot check: yes, no VM head has a cursor. -/
abbrev State.CursorSettled (s : State) : Prop :=
  ∀ i < s.spaces.length, s.cursorSettled i = true

/-- The eleven invariants together. -/
abbrev State.Holds (s : State) : Prop :=
  s.WellFormed ∧ s.RegionsDisjoint ∧ s.OneHolder ∧ s.FreeFramesZero ∧ s.LeavesHeld ∧
    s.CommittedMapped ∧ s.CountsExact ∧ s.UsageCounted ∧ s.TablesCounted ∧ s.PendingSwept ∧
    s.CursorSettled

end Krepi.Spec.Vm

namespace Krepi.SpecProperties.Vm

open Krepi.Spec.Vm

/-! ## Establishment

The states before the boot of the root (`State.Initial`): the object table of `ObjectTable::new`,
the `Config` of `check_config` for its process capacity, and the pool of `Pool::new` for a carved
and zeroed range. -/

/-- The states before the boot of the root are well-formed.
Feature: `krepi.kernel.private-memory`. -/
def InitWellFormed : Prop := ∀ s : State, s.Initial → s.WellFormed

/-- The states before the boot of the root have no region.
Feature: `krepi.kernel.private-memory`. -/
def InitRegionsDisjoint : Prop := ∀ s : State, s.Initial → s.RegionsDisjoint

/-- The states before the boot of the root have every frame on the free stack, once.
Feature: `krepi.kernel.private-memory`. -/
def InitOneHolder : Prop := ∀ s : State, s.Initial → s.OneHolder

/-- The states before the boot of the root have every frame at 0.
Feature: `krepi.kernel.private-memory`. -/
def InitFreeFramesZero : Prop := ∀ s : State, s.Initial → s.FreeFramesZero

/-- The states before the boot of the root map no page.
Feature: `krepi.kernel.private-memory`. -/
def InitLeavesHeld : Prop := ∀ s : State, s.Initial → s.LeavesHeld

/-- The states before the boot of the root have no committed frame.
Feature: `krepi.kernel.private-memory`. -/
def InitCommittedMapped : Prop := ∀ s : State, s.Initial → s.CommittedMapped

/-- The states before the boot of the root have no region to count.
Feature: `krepi.kernel.private-memory`. -/
def InitCountsExact : Prop := ∀ s : State, s.Initial → s.CountsExact

/-- The states before the boot of the root have no usage and no frame held.
Feature: `krepi.kernel.private-memory`. -/
def InitUsageCounted : Prop := ∀ s : State, s.Initial → s.UsageCounted

/-- The states before the boot of the root have no process with a table.
Feature: `krepi.kernel.private-memory`. -/
def InitTablesCounted : Prop := ∀ s : State, s.Initial → s.TablesCounted

/-- The states before the boot of the root have no release in progress.
Feature: `krepi.kernel.private-memory`. -/
def InitPendingSwept : Prop := ∀ s : State, s.Initial → s.PendingSwept

/-- The states before the boot of the root have no cursor.
Feature: `krepi.kernel.private-memory`. -/
def InitCursorSettled : Prop := ∀ s : State, s.Initial → s.CursorSettled

/-! ## Preservation

A successful call of each entry that writes the state, for any process and with any arguments that
satisfy the premise of its composer (`State.Permits`), on a state where the eleven invariants hold,
keeps each of them. A call that fails changes nothing. -/

/-! ### `Pool::take`

It moves the top frame of the free stack to the chain of a process whose creation has charged it. -/

/-- `Pool::take` keeps the state well-formed.
Feature: `krepi.kernel.kernel-memory`. -/
def TakeWellFormed : Prop := ∀ s s' : State, s.Holds → State.StepBy .take s s' → s'.WellFormed

/-- `Pool::take` keeps the regions of every process apart.
Feature: `krepi.kernel.kernel-memory`. -/
def TakeRegionsDisjoint : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .take s s' → s'.RegionsDisjoint

/-- `Pool::take` keeps one holder for every frame.
Feature: `krepi.kernel.kernel-memory`. -/
def TakeOneHolder : Prop := ∀ s s' : State, s.Holds → State.StepBy .take s s' → s'.OneHolder

/-- `Pool::take` keeps every free frame at 0.
Feature: `krepi.kernel.kernel-memory`. -/
def TakeFreeFramesZero : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .take s s' → s'.FreeFramesZero

/-- `Pool::take` keeps every mapped frame held by its process.
Feature: `krepi.kernel.kernel-memory`. -/
def TakeLeavesHeld : Prop := ∀ s s' : State, s.Holds → State.StepBy .take s s' → s'.LeavesHeld

/-- `Pool::take` keeps every committed frame mapped or in transit.
Feature: `krepi.kernel.kernel-memory`. -/
def TakeCommittedMapped : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .take s s' → s'.CommittedMapped

/-- `Pool::take` keeps the count of every region exact.
Feature: `krepi.kernel.kernel-memory`. -/
def TakeCountsExact : Prop := ∀ s s' : State, s.Holds → State.StepBy .take s s' → s'.CountsExact

/-- `Pool::take` keeps the usages of every process the pages that it holds.
Feature: `krepi.kernel.kernel-memory`. -/
def TakeUsageCounted : Prop := ∀ s s' : State, s.Holds → State.StepBy .take s s' → s'.UsageCounted

/-- `Pool::take` keeps the tables of every process counted.
Feature: `krepi.kernel.kernel-memory`. -/
def TakeTablesCounted : Prop := ∀ s s' : State, s.Holds → State.StepBy .take s s' → s'.TablesCounted

/-- `Pool::take` keeps the pages that a release has passed without a mapping.
Feature: `krepi.kernel.kernel-memory`. -/
def TakePendingSwept : Prop := ∀ s s' : State, s.Holds → State.StepBy .take s s' → s'.PendingSwept

/-- `Pool::take` keeps the cursors settled.
Feature: `krepi.kernel.kernel-memory`. -/
def TakeCursorSettled : Prop := ∀ s s' : State, s.Holds → State.StepBy .take s s' → s'.CursorSettled

/-! ### The five operations

`reserve` writes a row. A `commit` writes the count, the slots, the tables, the usage and the cursor
and takes its frames; the others write the cursor and a release its row. Each writes for one process
alone, and maps and unmaps nothing itself. -/

/-- `reserve` keeps the state well-formed.
Feature: `krepi.kernel.private-memory`. -/
def ReserveWellFormed : Prop := ∀ s s' : State, s.Holds → State.StepBy .reserve s s' → s'.WellFormed

/-- `reserve` keeps the regions of every process apart.
Feature: `krepi.kernel.private-memory`. -/
def ReserveRegionsDisjoint : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .reserve s s' → s'.RegionsDisjoint

/-- `reserve` keeps one holder for every frame.
Feature: `krepi.kernel.private-memory`. -/
def ReserveOneHolder : Prop := ∀ s s' : State, s.Holds → State.StepBy .reserve s s' → s'.OneHolder

/-- `reserve` keeps every free frame at 0.
Feature: `krepi.kernel.private-memory`. -/
def ReserveFreeFramesZero : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .reserve s s' → s'.FreeFramesZero

/-- `reserve` keeps every mapped frame held by its process.
Feature: `krepi.kernel.private-memory`. -/
def ReserveLeavesHeld : Prop := ∀ s s' : State, s.Holds → State.StepBy .reserve s s' → s'.LeavesHeld

/-- `reserve` keeps every committed frame mapped or in transit.
Feature: `krepi.kernel.private-memory`. -/
def ReserveCommittedMapped : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .reserve s s' → s'.CommittedMapped

/-- `reserve` keeps the count of every region exact.
Feature: `krepi.kernel.private-memory`. -/
def ReserveCountsExact : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .reserve s s' → s'.CountsExact

/-- `reserve` keeps the usages of every process the pages that it holds.
Feature: `krepi.kernel.private-memory`. -/
def ReserveUsageCounted : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .reserve s s' → s'.UsageCounted

/-- `reserve` keeps the tables of every process counted.
Feature: `krepi.kernel.private-memory`. -/
def ReserveTablesCounted : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .reserve s s' → s'.TablesCounted

/-- `reserve` keeps the pages that a release has passed without a mapping.
Feature: `krepi.kernel.private-memory`. -/
def ReservePendingSwept : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .reserve s s' → s'.PendingSwept

/-- `reserve` keeps the cursors settled.
Feature: `krepi.kernel.private-memory`. -/
def ReserveCursorSettled : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .reserve s s' → s'.CursorSettled

/-- `commit` keeps the state well-formed.
Feature: `krepi.kernel.private-memory`. -/
def CommitWellFormed : Prop := ∀ s s' : State, s.Holds → State.StepBy .commit s s' → s'.WellFormed

/-- `commit` keeps the regions of every process apart.
Feature: `krepi.kernel.private-memory`. -/
def CommitRegionsDisjoint : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .commit s s' → s'.RegionsDisjoint

/-- `commit` keeps one holder for every frame.
Feature: `krepi.kernel.private-memory`. -/
def CommitOneHolder : Prop := ∀ s s' : State, s.Holds → State.StepBy .commit s s' → s'.OneHolder

/-- `commit` keeps every free frame at 0.
Feature: `krepi.kernel.private-memory`. -/
def CommitFreeFramesZero : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .commit s s' → s'.FreeFramesZero

/-- `commit` keeps every mapped frame held by its process.
Feature: `krepi.kernel.private-memory`. -/
def CommitLeavesHeld : Prop := ∀ s s' : State, s.Holds → State.StepBy .commit s s' → s'.LeavesHeld

/-- `commit` keeps every committed frame mapped or in transit.
Feature: `krepi.kernel.private-memory`. -/
def CommitCommittedMapped : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .commit s s' → s'.CommittedMapped

/-- `commit` keeps the count of every region exact.
Feature: `krepi.kernel.private-memory`. -/
def CommitCountsExact : Prop := ∀ s s' : State, s.Holds → State.StepBy .commit s s' → s'.CountsExact

/-- `commit` keeps the usages of every process the pages that it holds.
Feature: `krepi.kernel.private-memory`. -/
def CommitUsageCounted : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .commit s s' → s'.UsageCounted

/-- `commit` keeps the tables of every process counted.
Feature: `krepi.kernel.private-memory`. -/
def CommitTablesCounted : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .commit s s' → s'.TablesCounted

/-- `commit` keeps the pages that a release has passed without a mapping.
Feature: `krepi.kernel.private-memory`. -/
def CommitPendingSwept : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .commit s s' → s'.PendingSwept

/-- `commit` keeps the cursors settled.
Feature: `krepi.kernel.private-memory`. -/
def CommitCursorSettled : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .commit s s' → s'.CursorSettled

/-- `decommit` keeps the state well-formed.
Feature: `krepi.kernel.private-memory`. -/
def DecommitWellFormed : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .decommit s s' → s'.WellFormed

/-- `decommit` keeps the regions of every process apart.
Feature: `krepi.kernel.private-memory`. -/
def DecommitRegionsDisjoint : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .decommit s s' → s'.RegionsDisjoint

/-- `decommit` keeps one holder for every frame.
Feature: `krepi.kernel.private-memory`. -/
def DecommitOneHolder : Prop := ∀ s s' : State, s.Holds → State.StepBy .decommit s s' → s'.OneHolder

/-- `decommit` keeps every free frame at 0.
Feature: `krepi.kernel.private-memory`. -/
def DecommitFreeFramesZero : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .decommit s s' → s'.FreeFramesZero

/-- `decommit` keeps every mapped frame held by its process.
Feature: `krepi.kernel.private-memory`. -/
def DecommitLeavesHeld : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .decommit s s' → s'.LeavesHeld

/-- `decommit` keeps every committed frame mapped or in transit.
Feature: `krepi.kernel.private-memory`. -/
def DecommitCommittedMapped : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .decommit s s' → s'.CommittedMapped

/-- `decommit` keeps the count of every region exact.
Feature: `krepi.kernel.private-memory`. -/
def DecommitCountsExact : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .decommit s s' → s'.CountsExact

/-- `decommit` keeps the usages of every process the pages that it holds.
Feature: `krepi.kernel.private-memory`. -/
def DecommitUsageCounted : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .decommit s s' → s'.UsageCounted

/-- `decommit` keeps the tables of every process counted.
Feature: `krepi.kernel.private-memory`. -/
def DecommitTablesCounted : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .decommit s s' → s'.TablesCounted

/-- `decommit` keeps the pages that a release has passed without a mapping.
Feature: `krepi.kernel.private-memory`. -/
def DecommitPendingSwept : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .decommit s s' → s'.PendingSwept

/-- `decommit` keeps the cursors settled.
Feature: `krepi.kernel.private-memory`. -/
def DecommitCursorSettled : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .decommit s s' → s'.CursorSettled

/-- `mprotect` keeps the state well-formed.
Feature: `krepi.kernel.private-memory`. -/
def MprotectWellFormed : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .mprotect s s' → s'.WellFormed

/-- `mprotect` keeps the regions of every process apart.
Feature: `krepi.kernel.private-memory`. -/
def MprotectRegionsDisjoint : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .mprotect s s' → s'.RegionsDisjoint

/-- `mprotect` keeps one holder for every frame.
Feature: `krepi.kernel.private-memory`. -/
def MprotectOneHolder : Prop := ∀ s s' : State, s.Holds → State.StepBy .mprotect s s' → s'.OneHolder

/-- `mprotect` keeps every free frame at 0.
Feature: `krepi.kernel.private-memory`. -/
def MprotectFreeFramesZero : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .mprotect s s' → s'.FreeFramesZero

/-- `mprotect` keeps every mapped frame held by its process.
Feature: `krepi.kernel.private-memory`. -/
def MprotectLeavesHeld : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .mprotect s s' → s'.LeavesHeld

/-- `mprotect` keeps every committed frame mapped or in transit.
Feature: `krepi.kernel.private-memory`. -/
def MprotectCommittedMapped : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .mprotect s s' → s'.CommittedMapped

/-- `mprotect` keeps the count of every region exact.
Feature: `krepi.kernel.private-memory`. -/
def MprotectCountsExact : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .mprotect s s' → s'.CountsExact

/-- `mprotect` keeps the usages of every process the pages that it holds.
Feature: `krepi.kernel.private-memory`. -/
def MprotectUsageCounted : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .mprotect s s' → s'.UsageCounted

/-- `mprotect` keeps the tables of every process counted.
Feature: `krepi.kernel.private-memory`. -/
def MprotectTablesCounted : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .mprotect s s' → s'.TablesCounted

/-- `mprotect` keeps the pages that a release has passed without a mapping.
Feature: `krepi.kernel.private-memory`. -/
def MprotectPendingSwept : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .mprotect s s' → s'.PendingSwept

/-- `mprotect` keeps the cursors settled.
Feature: `krepi.kernel.private-memory`. -/
def MprotectCursorSettled : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .mprotect s s' → s'.CursorSettled

/-- `release` keeps the state well-formed.
Feature: `krepi.kernel.private-memory`. -/
def ReleaseWellFormed : Prop := ∀ s s' : State, s.Holds → State.StepBy .release s s' → s'.WellFormed

/-- `release` keeps the regions of every process apart.
Feature: `krepi.kernel.private-memory`. -/
def ReleaseRegionsDisjoint : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .release s s' → s'.RegionsDisjoint

/-- `release` keeps one holder for every frame.
Feature: `krepi.kernel.private-memory`. -/
def ReleaseOneHolder : Prop := ∀ s s' : State, s.Holds → State.StepBy .release s s' → s'.OneHolder

/-- `release` keeps every free frame at 0.
Feature: `krepi.kernel.private-memory`. -/
def ReleaseFreeFramesZero : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .release s s' → s'.FreeFramesZero

/-- `release` keeps every mapped frame held by its process.
Feature: `krepi.kernel.private-memory`. -/
def ReleaseLeavesHeld : Prop := ∀ s s' : State, s.Holds → State.StepBy .release s s' → s'.LeavesHeld

/-- `release` keeps every committed frame mapped or in transit.
Feature: `krepi.kernel.private-memory`. -/
def ReleaseCommittedMapped : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .release s s' → s'.CommittedMapped

/-- `release` keeps the count of every region exact.
Feature: `krepi.kernel.private-memory`. -/
def ReleaseCountsExact : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .release s s' → s'.CountsExact

/-- `release` keeps the usages of every process the pages that it holds.
Feature: `krepi.kernel.private-memory`. -/
def ReleaseUsageCounted : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .release s s' → s'.UsageCounted

/-- `release` keeps the tables of every process counted.
Feature: `krepi.kernel.private-memory`. -/
def ReleaseTablesCounted : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .release s s' → s'.TablesCounted

/-- `release` keeps the pages that a release has passed without a mapping.
Feature: `krepi.kernel.private-memory`. -/
def ReleasePendingSwept : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .release s s' → s'.PendingSwept

/-- `release` keeps the cursors settled.
Feature: `krepi.kernel.private-memory`. -/
def ReleaseCursorSettled : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .release s s' → s'.CursorSettled

/-! ### The acknowledgement and the revocation

`acknowledge` writes the effect of the plan in flight, the return of a frame and the next cursor;
`revoke_step` writes a cursor, or `Regions::new()` at the end of the revocation. -/

/-- `acknowledge` keeps the state well-formed.
Feature: `krepi.kernel.private-memory`. -/
def AcknowledgeWellFormed : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .acknowledge s s' → s'.WellFormed

/-- `acknowledge` keeps the regions of every process apart.
Feature: `krepi.kernel.private-memory`. -/
def AcknowledgeRegionsDisjoint : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .acknowledge s s' → s'.RegionsDisjoint

/-- `acknowledge` keeps one holder for every frame.
Feature: `krepi.kernel.private-memory`. -/
def AcknowledgeOneHolder : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .acknowledge s s' → s'.OneHolder

/-- `acknowledge` keeps every free frame at 0.
Feature: `krepi.kernel.private-memory`. -/
def AcknowledgeFreeFramesZero : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .acknowledge s s' → s'.FreeFramesZero

/-- `acknowledge` keeps every mapped frame held by its process.
Feature: `krepi.kernel.private-memory`. -/
def AcknowledgeLeavesHeld : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .acknowledge s s' → s'.LeavesHeld

/-- `acknowledge` keeps every committed frame mapped or in transit.
Feature: `krepi.kernel.private-memory`. -/
def AcknowledgeCommittedMapped : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .acknowledge s s' → s'.CommittedMapped

/-- `acknowledge` keeps the count of every region exact.
Feature: `krepi.kernel.private-memory`. -/
def AcknowledgeCountsExact : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .acknowledge s s' → s'.CountsExact

/-- `acknowledge` keeps the usages of every process the pages that it holds.
Feature: `krepi.kernel.private-memory`. -/
def AcknowledgeUsageCounted : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .acknowledge s s' → s'.UsageCounted

/-- `acknowledge` keeps the tables of every process counted.
Feature: `krepi.kernel.private-memory`. -/
def AcknowledgeTablesCounted : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .acknowledge s s' → s'.TablesCounted

/-- `acknowledge` keeps the pages that a release has passed without a mapping.
Feature: `krepi.kernel.private-memory`. -/
def AcknowledgePendingSwept : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .acknowledge s s' → s'.PendingSwept

/-- `acknowledge` keeps the cursors settled.
Feature: `krepi.kernel.private-memory`. -/
def AcknowledgeCursorSettled : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .acknowledge s s' → s'.CursorSettled

/-- `revoke_step` keeps the state well-formed.
Feature: `krepi.kernel.private-memory`. -/
def RevokeStepWellFormed : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .revokeStep s s' → s'.WellFormed

/-- `revoke_step` keeps the regions of every process apart.
Feature: `krepi.kernel.private-memory`. -/
def RevokeStepRegionsDisjoint : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .revokeStep s s' → s'.RegionsDisjoint

/-- `revoke_step` keeps one holder for every frame.
Feature: `krepi.kernel.private-memory`. -/
def RevokeStepOneHolder : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .revokeStep s s' → s'.OneHolder

/-- `revoke_step` keeps every free frame at 0.
Feature: `krepi.kernel.private-memory`. -/
def RevokeStepFreeFramesZero : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .revokeStep s s' → s'.FreeFramesZero

/-- `revoke_step` keeps every mapped frame held by its process.
Feature: `krepi.kernel.private-memory`. -/
def RevokeStepLeavesHeld : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .revokeStep s s' → s'.LeavesHeld

/-- `revoke_step` keeps every committed frame mapped or in transit.
Feature: `krepi.kernel.private-memory`. -/
def RevokeStepCommittedMapped : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .revokeStep s s' → s'.CommittedMapped

/-- `revoke_step` keeps the count of every region exact.
Feature: `krepi.kernel.private-memory`. -/
def RevokeStepCountsExact : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .revokeStep s s' → s'.CountsExact

/-- `revoke_step` keeps the usages of every process the pages that it holds.
Feature: `krepi.kernel.private-memory`. -/
def RevokeStepUsageCounted : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .revokeStep s s' → s'.UsageCounted

/-- `revoke_step` keeps the tables of every process counted.
Feature: `krepi.kernel.private-memory`. -/
def RevokeStepTablesCounted : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .revokeStep s s' → s'.TablesCounted

/-- `revoke_step` keeps the pages that a release has passed without a mapping.
Feature: `krepi.kernel.private-memory`. -/
def RevokeStepPendingSwept : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .revokeStep s s' → s'.PendingSwept

/-- `revoke_step` keeps the cursors settled.
Feature: `krepi.kernel.private-memory`. -/
def RevokeStepCursorSettled : Prop :=
  ∀ s s' : State, s.Holds → State.StepBy .revokeStep s s' → s'.CursorSettled

/-! ## The steps of other components

A step of another component on the fields that it shares with this one (`State.OtherStep`): the boot
of the root, the creation and the reap of a process and the other steps of the objects component but
the counts of the two items of this one; the tables, the copies and the maps of a creation; a store
of EL0 to a page of its own; and the reset of the tables of a process. -/

/-- A step of another component keeps the state well-formed.
Feature: `krepi.kernel.private-memory`. -/
def OtherWellFormed : Prop := ∀ s s' : State, s.Holds → s.OtherStep s' → s'.WellFormed

/-- A step of another component keeps the regions of every process apart.
Feature: `krepi.kernel.private-memory`. -/
def OtherRegionsDisjoint : Prop := ∀ s s' : State, s.Holds → s.OtherStep s' → s'.RegionsDisjoint

/-- A step of another component keeps one holder for every frame.
Feature: `krepi.kernel.private-memory`. -/
def OtherOneHolder : Prop := ∀ s s' : State, s.Holds → s.OtherStep s' → s'.OneHolder

/-- A step of another component keeps every free frame at 0.
Feature: `krepi.kernel.private-memory`. -/
def OtherFreeFramesZero : Prop := ∀ s s' : State, s.Holds → s.OtherStep s' → s'.FreeFramesZero

/-- A step of another component keeps every mapped frame held by its process.
Feature: `krepi.kernel.private-memory`. -/
def OtherLeavesHeld : Prop := ∀ s s' : State, s.Holds → s.OtherStep s' → s'.LeavesHeld

/-- A step of another component keeps every committed frame mapped or in transit.
Feature: `krepi.kernel.private-memory`. -/
def OtherCommittedMapped : Prop := ∀ s s' : State, s.Holds → s.OtherStep s' → s'.CommittedMapped

/-- A step of another component keeps the count of every region exact.
Feature: `krepi.kernel.private-memory`. -/
def OtherCountsExact : Prop := ∀ s s' : State, s.Holds → s.OtherStep s' → s'.CountsExact

/-- A step of another component keeps the usages of every process the pages that it holds.
Feature: `krepi.kernel.private-memory`. -/
def OtherUsageCounted : Prop := ∀ s s' : State, s.Holds → s.OtherStep s' → s'.UsageCounted

/-- A step of another component keeps the tables of every process counted.
Feature: `krepi.kernel.private-memory`. -/
def OtherTablesCounted : Prop := ∀ s s' : State, s.Holds → s.OtherStep s' → s'.TablesCounted

/-- A step of another component keeps the pages that a release has passed without a mapping.
Feature: `krepi.kernel.private-memory`. -/
def OtherPendingSwept : Prop := ∀ s s' : State, s.Holds → s.OtherStep s' → s'.PendingSwept

/-- A step of another component keeps the cursors settled.
Feature: `krepi.kernel.private-memory`. -/
def OtherCursorSettled : Prop := ∀ s s' : State, s.Holds → s.OtherStep s' → s'.CursorSettled

/-! ## Reachable states -/

/-- **The invariants on every reachable state.** The state of the objects component is reachable in
its composed layer, so the statements of that component about its reachable states hold of it,
Conservation among them; and the eleven invariants hold.
Feature: `krepi.kernel.private-memory`. -/
def ReachableHolds : Prop := ∀ s : State, s.Reachable → s.kernel.Reachable ∧ s.Holds

end Krepi.SpecProperties.Vm
