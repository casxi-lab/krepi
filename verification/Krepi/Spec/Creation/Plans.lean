module

public import Krepi.Spec.Creation.Staging

/-!
# Creation: the plans of a creation

The plans that a commit and the boot of the root give the architecture crate to
execute, one at a time, after their write-back
(`docs/domains/objects-capabilities/creation/contract.md`, `Child processes`,
After the write-back, steps 4 to 6 and The round trip of plans; `The boot of the
root`, After the write-back).

A plan is here what it changes: the copy of the lower kernel set, a page that it
maps or the bytes that it copies into a private page. A page that is mapped is
given by its virtual address, its source and its access, the arguments of
`Tables::map_page`; a private page by its number (`PageSource`), where the
contract has the frame that `Pool::next` or the base of the root's allocation
gives. The descriptors that a write plan writes, its steps and its barriers are
those of the page-tables component.

The plans of a creation are one list, a function of what was staged and of the
limits, or of the plan of the root. The step of a cursor is a number in that
list, so the entry that acknowledges a plan finds the next one from the record
alone.
-/

@[expose] public section

namespace Krepi.Spec.Creation

open Krepi.Spec.Loader (Segment PAGE FLAGS_RX FLAGS_RW)

/-! ## Plans -/

/-- A plan that an entry of this component gives (`Terms`, Plan): the write plan
of `Tables::clone_kernel_from`; the write plan of `Tables::map_page` for the page
of `source` at the virtual address `address` with an access; or the frame plan
`Copy` of `bytes` bytes, at most 4096, from the offset `offset` of the boot bundle
into private page `page`. -/
inductive Plan where
  | cloneKernel
  | map (address : Nat) (source : PageSource) (access : Access)
  | copy (offset page bytes : Nat)
  deriving DecidableEq, Repr, Inhabited

/-! ## The plans of a commit -/

/-- The plans of page `j` of the memory of the segment `t`, whose image starts at
the offset `base` of the boot bundle and whose first private page, for an RW
segment, is page `first`: for an RX segment and for an R segment the mapping of
the page of the boot bundle that holds it; and for an RW segment, first, when the
page holds bytes of the file, their copy into its private page, and then the
mapping of that page. -/
def pagePlans (base first : Nat) (t : Segment) (j : Nat) : List Plan :=
  let address := t.address.toNat + PAGE * j
  let offset := base + t.offset.toNat + PAGE * j
  if t.flags = FLAGS_RW then
    (if PAGE * j < t.fileBytes.toNat then
      [.copy offset (first + j) (min PAGE (t.fileBytes.toNat - PAGE * j))] else []) ++
      [.map address (.privatePage (first + j)) .readWrite]
  else if t.flags = FLAGS_RX then [.map address (.bundle offset) .readExecute]
  else [.map address (.bundle offset) .readOnly]

/-- The plans of the segments in the order in which they were staged, and of the
pages of each in address order. The private pages of the RW segments follow each
other from page `first` on. -/
def segmentPlans (base first : Nat) : List Segment → List Plan
  | [] => []
  | t :: ts =>
    (List.range t.memoryPages).flatMap (pagePlans base first t) ++
      segmentPlans base (first + Loader.rwPages [t]) ts

/-- The plans of the initial stack, from its lowest page on, whose private pages
follow those of the RW segments. The guard below the stack has none. -/
def stackPlans (l : Loader.Limits) (first : Nat) : List Plan :=
  (List.range l.imageStackPages.toNat).map fun j =>
    .map (l.top - l.stackBytes + PAGE * j) (.privatePage (first + j)) .readWrite

/-- The plans of a commit in their order: the copy of the lower kernel set, those
of the segments and those of the initial stack. -/
def commitPlans (p : Loader.Plan) (l : Loader.Limits) : List Plan :=
  .cloneKernel :: segmentPlans p.offset.toNat 0 p.segments ++
    stackPlans l (Loader.rwPages p.segments)

/-! ## The plans of the boot of the root -/

/-- Page `j` of a source. -/
def PageSource.page : PageSource → Nat → PageSource
  | .bundle offset, j => .bundle (offset + PAGE * j)
  | .privatePage n, j => .privatePage (n + j)

/-- The plans of the boot of the root in their order: the copy of the lower kernel
set, and the mapping of each page of the plan of the root, by its mappings in
their order. The boot wiring copies the bytes of the RW segments and writes the
boot information, so no plan copies. -/
def RootPlan.plans (p : RootPlan) : List Plan :=
  .cloneKernel :: p.mappings.flatMap fun m => (List.range m.pages.toNat).map fun j =>
    .map (m.address.toNat + PAGE * j) (m.source.page j) m.access

/-- The private pages of the root that count in its item of private pages of
loaded images: the pages of the memory of its RW segments and of its stack, the
mappings that it may write. The page of the boot information, which it reads, and
the pages of the boot bundle count in none. -/
def RootPlan.privatePages (p : RootPlan) : Nat :=
  ((p.mappings.filter (·.access == .readWrite)).map (·.pages.toNat)).sum

/-! ## The plan of a step -/

/-- The plans of the creation whose cursor a record holds: those of the boot for
the record of the root, and those of the staged image for a commit; none without
a cursor. -/
def Record.plans (r : Record) (l : Loader.Limits) : List Plan :=
  match r.cursor, r.staged with
  | some ⟨_, _, _, some p⟩, _ => p.plans
  | some ⟨_, _, _, none⟩, some t => commitPlans t.plan l
  | _, _ => []

/-- The plan that follows the one in flight, none after the last. -/
def Record.next (r : Record) (l : Loader.Limits) : Option Plan :=
  r.cursor.bind fun c => (r.plans l)[c.step + 1]?

/-- What `spawn_commit`, `boot_root` and `acknowledge` give (`Terms`, Step): a plan
to execute; the result of a commit, the handles of the two new capabilities of the
creator's table, that to the child and that to its thread; or the result of the
boot of the root, which carries no value. -/
inductive Step where
  | plan (p : Plan)
  | child (process thread : UInt64)
  | root
  deriving DecidableEq, Repr, Inhabited

end Krepi.Spec.Creation
