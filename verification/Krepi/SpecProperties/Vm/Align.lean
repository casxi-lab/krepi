module

public import Krepi.SpecProperties.Vm.Invariants
public import Krepi.Spec.Loader.Validate
public import Krepi.SpecProperties.Loader.Properties

/-!
# VM: the alignment with the objects and the loading components

**The objects component.** The state holds the composed layer of the objects component
(`Krepi.Spec.Objects.Kernel`), its projection to that layer. Three statements give the projection of
each call that succeeds as the exact sequence of steps of that layer, all of them the step `count`
of one counted item (`docs/domains/memory/vm/contract.md`, `Quotas`): a commit is one charge of the
pages that it commits; an `acknowledge` that returns a frame is one credit of one page to the item
of its kind; and every other call is no step. A call that is refused gives no state. So what the
objects component states of the reachable states of its layer holds of the states that these entries
reach.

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
these pages to the item of committed VM pages. -/
def CommitProjects : Prop :=
  ∀ (s s' : State) (process : ObjectRef) (address pages : UInt64) (step : Step), s.Holds →
    s.commit process address pages false = .ok (s', step) →
      1 ≤ pages.toNat ∧ s'.pool.stack.length + pages.toNat = s.pool.stack.length ∧
        s.kernel.apply (.count process .committedPages pages .charge false) = some (.ok s'.kernel)

/-- **The return of a frame is one credit.** An `acknowledge` that confirms the zero plan of a frame
puts that frame, which the process held, on top of the free stack, and projects to one step `count`
of its process: the ordinary credit of one page to the item of committed VM pages for a committed
frame, and to that of private pages of loaded images for a loaded one. An `acknowledge` of a map or
of an unmap returns no frame and is no step. -/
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
it was, whether or not their composer's premise holds. -/
def OthersProject : Prop :=
  ∀ (s s' : State) (c : Call),
    c.entry ∈ [EntryPoint.take, .reserve, .decommit, .mprotect, .release, .revokeStep] →
      s.call c = .ok s' → s'.kernel = s.kernel

/-! ## The loading component -/

/-- **The images lie below the VM window** (`VM window and regions`, Its neighbours). The VM window
starts at `IMAGE_END`, the end of the largest image window. For limits that the boot accepts, the
image window of a child, whose highest pages are its initial stack, ends at or below the start of
the VM window, and so does every segment of a plan that the segment steps form with these limits;
and every address of the image window lies in a lower 1 GiB slot than the VM window, so no table
serves both. -/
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
one 2 MiB slot is refused with `OutOfTables`. -/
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
