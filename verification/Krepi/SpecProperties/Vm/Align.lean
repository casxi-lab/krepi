module

public import Krepi.SpecProperties.Vm.Invariants
public import Krepi.Spec.Loader.Validate
public import Krepi.SpecProperties.Loader.Properties

/-!
# VM: the alignment with the objects and the loading components, and the steps of the others

**The objects component.** The state holds the composed layer of the objects component
(`Krepi.Spec.Objects.Kernel`), its projection to that layer. Three statements give the projection of
each call that succeeds as the exact sequence of steps of that layer, all of them the step `count`
of one counted item (`docs/domains/memory/vm/contract.md`, `Quotas`): a commit is one charge of the
pages that it commits; an `acknowledge` that returns a frame is one credit of one page to the item
of its kind; and every other call is no step. A call that is refused gives no state. So what the
objects component states of the reachable states of its layer holds of the states that these entries
reach.

**The steps of the other components.** The state also holds abstractions of fields that other
components change, by the steps of `State.other`. One statement gives what each of these steps
writes in the fields of this component, as the contracts fix it, and so what it leaves alone; and
that the root, which one of them creates, has the limit of committed pages of the capacity record.

**The loading component.** Two statements compare the constants and the numbers of the loading part
of the capacity record, which the step `Limits` of `loader::validate` accepts at the boot
(`docs/domains/runtime-sdk/dispatch/contract.md`, `Loading configuration`), with those of this
component: the image of a child lies below the VM window, and leaves its first commit the tables
that it needs. The root is no child: its boot ranges can take every table of its segment.

The page tables themselves are aligned in `Krepi.SpecProperties.Vm.AlignPages`, and the creation of
a process in `Krepi.SpecProperties.Vm.AlignCreation`.
-/

@[expose] public section

namespace Krepi.SpecProperties.Vm

open Krepi.Spec
open Krepi.Spec.Vm
open Krepi.Spec.Objects (ObjectRef)

/-! ## The composed layer of the objects component -/

/-- **A commit is one charge.** A `commit` that succeeds takes as many frames from the pool as it
has pages, at least one, and projects to one step `count` of its process: the ordinary charge of
these pages to the item of committed VM pages.
Feature: `krepi.kernel.private-memory`. -/
def CommitProjects : Prop :=
  ∀ (s s' : State) (process : ObjectRef) (address pages : UInt64) (step : Step), s.Holds →
    s.commit process address pages false = .ok (s', step) →
      1 ≤ pages.toNat ∧ s'.pool.stack.length + pages.toNat = s.pool.stack.length ∧
        s.kernel.apply (.count process .committedPages pages .charge false) = some (.ok s'.kernel)

/-- **The return of a frame is one credit.** An `acknowledge` that confirms the zero plan of a frame
puts that frame, which the process held, on top of the free stack, and projects to one step `count`
of its process: the ordinary credit of one page to the item of committed VM pages for a committed
frame, and to that of private pages of loaded images for a loaded one. An `acknowledge` of a map or
of an unmap returns no frame and is no step.
Feature: `krepi.kernel.private-memory`. -/
def AcknowledgeProjects : Prop :=
  ∀ (s s' : State) (process : ObjectRef) (step : Step), s.Holds →
    s.acknowledge process = .ok (s', step) →
      let i := process.slot.toNat
      match (s.spaceAt i).head.cursor.map Cursor.plan with
      | some (.zero frame) =>
        s'.pool.stack = frame :: s.pool.stack ∧ ∃ h ∈ s.pool.chainAt i, h.frame = frame ∧
          s.kernel.apply (.count process
            (match h.kind with
              | .committed => .committedPages
              | .loaded => .loadedPages) 1 .credit false) = some (.ok s'.kernel)
      | none | some (.map ..) | some (.unmap _) =>
        s'.pool.stack = s.pool.stack ∧ s'.kernel = s.kernel

/-- **The other calls are no step.** `Pool::take`, whose page the creation of the process has
charged, `reserve`, `decommit`, `mprotect`, a step of `release` and one of `revoke_step`, whose
frames return with the acknowledgements of their plans, leave the state of the objects component as
it was, whether or not their composer's premise holds.
Feature: `krepi.kernel.private-memory`. -/
def OthersProject : Prop :=
  ∀ (s s' : State) (c : Call),
    c.entry ∈ [EntryPoint.take, .reserve, .decommit, .mprotect, .release, .revokeStep] →
      s.call c = .ok s' → s'.kernel = s.kernel

/-! ## The steps of the other components -/

/-- What the composed layer of the objects component is after a step of another component: what the
action of the step gives, and for the steps that are none the layer as it was. -/
def kernelBy (s : State) : Other → Option (Except Objects.ObjectError Objects.Kernel)
  | .kernel a => s.kernel.apply a
  | .tables .. | .copy .. | .mapLoaded .. | .write .. | .reset _ => some (.ok s.kernel)

/-- What stands for the bytes of frame `f` after a step of another component: those of a copy in the
frame that it names, a loaded frame of its process that no page of it maps; those of a store of EL0
in the frame of the page that it writes, one that is mapped read-write; and otherwise those from
before the step. -/
def bytesBy (s : State) (o : Other) (f : Nat) : Nat :=
  match o with
  | .copy p g bytes =>
    let i := p.slot.toNat
    if g = f ∧ s.pool.kindOf i f = some .loaded ∧ (s.spaceAt i).mapsFrame f = false then bytes
    else s.contentAt f
  | .write p page bytes =>
    if ((s.spaceAt p.slot.toNat).leafAt page).any
        (fun l => l.frame == f && l.kind == .userReadWrite) then bytes
    else s.contentAt f
  | .kernel _ | .tables .. | .mapLoaded .. | .reset _ => s.contentAt f

/-- The space of process slot `i` after a step of another component from `s` to `s'`, as the
contracts fix it: that from before the step, with the fields that the step writes. The number of the
private pages of a process that the step creates is that of `s'`: `OtherUsageCounted` compares it
with the charge. -/
def spaceBy (s s' : State) (o : Other) (i : Nat) : Space :=
  let x := s.spaceAt i
  match o with
  | .kernel _ =>
    if s'.occupied i = s.occupied i then x
    else if s'.occupied i then
      ⟨⟨[], [], none⟩, [], 1, false, (s'.spaceAt i).untaken, (s'.spaceAt i).outside⟩
    else { x with tables := 0, reset := false }
  | .tables p n => if p.slot.toNat = i then { x with tables := x.tables + n } else x
  | .mapLoaded p page f =>
    if p.slot.toNat = i then { x with leaves := ⟨page, f, .userReadWrite⟩ :: x.leaves } else x
  | .reset p =>
    if p.slot.toNat = i then { x with leaves := [], tables := 1, reset := true } else x
  | .copy .. | .write .. => x

/-- **A step of another component writes what is its own** (`State fields`; `VM window and regions`,
The VM head; `Configuration and the page pool`, The pool; `Tables and extents`; `Quotas`; VM-R03,
VM-R09). A step of another component leaves the `Config` as it was, and changes the state of the
objects component only by the action that it is. It writes the bytes of one frame at most, as
`bytesBy` states: a copy those of a loaded frame of its own process that no page maps, and a store
of EL0 those of the frame of a page of its own process that is mapped read-write. Of each process it
leaves the space that `spaceBy` states:

- the region table, with its slots and its cursor, stays as it was, also through the reset of the
  tables, whose rows are freed at the end of the revocation; only the creation of the process writes
  it, as `Regions::new()`, and the reap finds it so;
- the plans of a creation add the tables that they take to those in use, and map a frame read-write
  at the page that they name; the reset leaves no page mapped, the root table alone in use and the
  mark that the tables have been reset; a process starts with its root table alone and no page
  mapped, and a slot that is freed has no table;
- the private pages to take, and those outside the pool, stay but where a process is created;
- a process that the kernel owns, the root, is created with the limit of committed pages that the
  capacity record gives, `root_vm_pages`.

The pool stays as it was too, by `FramesReturnZeroed`.
Feature: `krepi.kernel.private-memory`. -/
def OthersWriteWithin : Prop :=
  ∀ (s s' : State) (o : Other), s.Holds → s.other o = some s' →
    s'.config = s.config ∧ kernelBy s o = some (.ok s'.kernel) ∧
    (∀ f < s.pool.frames, s'.contentAt f = bytesBy s o f) ∧
    ∀ i < s.spaces.length,
      s'.spaceAt i = spaceBy s s' o i ∧
        (s.occupied i = false → s'.ownerAt i = some .kernel →
          ((s'.recordAt i).get .committedPages).limit.toNat = s.config.rootVmPages.toNat)

/-! ## The loading component -/

/-- **The images lie below the VM window** (`VM window and regions`, Its neighbours). The VM window
starts at `IMAGE_END`, the end of the largest image window. For limits that the boot accepts, the
image window of a child, whose highest pages are its initial stack, ends at or below the start of
the VM window, and so does every segment of a plan that the segment steps form with these limits;
and every address of the image window lies in a lower 1 GiB slot than the VM window, so no table
serves both.
Feature: `krepi.kernel.private-memory`. -/
def WindowAboveImages : Prop :=
  WINDOW.start = Loader.IMAGE_END ∧
    ∀ (plan : Option Loader.Plan) (b : Loader.Boot) (l : Loader.Limits),
      Loader.validate plan (.limits b) l = .ok (.limits l) →
        l.top ≤ WINDOW.start ∧
          (∀ p : Loader.Plan, Loader.Plan.Reachable l p → ∀ t ∈ p.segments,
            t.memoryEnd ≤ WINDOW.start) ∧
          ∀ a < l.top, a / 0x40000000 < WINDOW.start / 0x40000000

/-- **A child has the tables of its first commit** (`Tables and extents`, The bound). Let the boot
accept the limits of the loading part, and let the copy of the lower kernel set, of `kernel` tables,
leave to EL0 the others of the 32 tables of a segment, the number that the boot facts give. An image
takes a level 2 table and a level 3 table for each 2 MiB of its window at most. Then at least two
tables are left, the level 2 table and one level 3 table of the VM window; and while a process has
at most the tables of the copy and of its image in use and none of its VM window, no commit within
one 2 MiB slot is refused with `OutOfTables`.
Feature: `krepi.kernel.private-memory`. -/
def ChildKeepsTables : Prop :=
  ∀ (plan : Option Loader.Plan) (b : Loader.Boot) (l : Loader.Limits) (kernel : Nat),
    Loader.validate plan (.limits b) l = .ok (.limits l) → kernel + b.tables.toNat = 32 →
      let created := kernel + 1 + (l.imageWindowPages.toNat + 511) / 512
      created + 2 ≤ 32 ∧
        ∀ (s : State) (process : ObjectRef) (address pages : UInt64) (armed : Bool),
          let x := s.spaceAt process.slot.toNat
          x.tables ≤ created → x.head.slots = [] →
            address.toNat % 0x200000 + 4096 * pages.toNat ≤ 0x200000 →
              s.commit process address pages armed ≠ .error .outOfTables

end Krepi.SpecProperties.Vm
