module

public import Krepi.Spec.Loader.Basic

/-!
# Loader: the validation of a request to load

`Plan::new` and `loader::validate` of the contract's entry table
(`docs/domains/runtime-sdk/dispatch/contract.md`), with the rules of
`Load validation` and `Loading configuration`. `validate(plan, step, limits)`
takes the plan of an image, or none, a step and the limits of the loading
part, and gives what it accepts or the error of the first check that fails.
It has three steps:

- `Segment(segment)`, eleven checks, which gives the plan with the segment
  after those that it held (`Segments`);
- `Commit(entry)`, four checks, which gives the private pages of the image,
  those of its RW segments and of its initial stack (`Commit`);
- `Limits(boot)`, six checks, which gives the limits that it has checked
  (`Loading configuration`). It does not read the plan.

The checks are written in the order of the contract, each with its error and
on exact values: every sum is on `Nat`. A result holds a value or an error
and nothing else, so a refused segment gives no plan, and the caller keeps
the plan that it had. The function is total: a segment step and a commit step
have a result for every plan and any values of the limits, also for a plan
that no sequence of steps gives and for limits that the step `Limits`
refuses. A plan holds at most `MAX_SEGMENTS` segments, so a segment for a plan
that holds as many is refused with `Capacity` whatever `image_segments` is.
-/

@[expose] public section

namespace Krepi.Spec.Loader

/-! ## Steps and what they accept -/

/-- `loader::Step`: the segment that a segment step adds, the virtual address
of the first instruction of the child for a commit step, or the facts of the
boot for the step `Limits`. -/
inductive Step where
  | segment (s : Segment)
  | commit (entry : UInt64)
  | limits (boot : Boot)
  deriving DecidableEq, Repr

/-- `loader::Accepted`: the plan with the segment; the private pages of the
image, exact; or the limits that the step has checked. -/
inductive Accepted where
  | segment (plan : Plan)
  | commit (privatePages : Nat)
  | limits (limits : Limits)
  deriving DecidableEq, Repr

/-- `Plan::new(image, offset, file_bytes)`: the plan of an image with no
segment. -/
def Plan.new (image offset fileBytes : UInt64) : Plan := ⟨image, offset, fileBytes, []⟩

/-! ## The segment step -/

/-- The step `Segment(s)`: the form of the arguments, checks 1 to 6; the
object state, checks 7 to 9; the caller's quota, checks 10 and 11; and then
the plan with the segment. -/
def segmentStep (plan : Option Plan) (s : Segment) (l : Limits) : Except Error Plan :=
  -- 1. The sizes: not empty, and no more bytes of the file than of memory.
  if s.memoryBytes = 0 ∨ s.memoryBytes < s.fileBytes then .error .bounds
  -- 2. The address, the offset and the size are multiples of a page.
  else if s.address.toNat % PAGE ≠ 0 ∨ s.offset.toNat % PAGE ≠ 0 ∨ s.memoryBytes.toNat % PAGE ≠ 0
  then .error .alignment
  -- 3. Both ends fit 64 bits.
  else if 2 ^ 64 ≤ s.memoryEnd ∨ 2 ^ 64 ≤ s.fileEnd then .error .overflow
  -- 4. The access is R, RX or RW.
  else if s.flags ≠ FLAGS_R ∧ s.flags ≠ FLAGS_RX ∧ s.flags ≠ FLAGS_RW then .error .permissions
  -- 5. An R or RX segment has as many bytes of the file as of memory.
  else if s.flags ≠ FLAGS_RW ∧ s.fileBytes ≠ s.memoryBytes then .error .bounds
  -- 6. The segment lies in the segment range.
  else if !l.inSegmentRange s then .error .bounds
  else match plan with
    -- 7. The plan is not none.
    | none => .error .notStaged
    | some p =>
      -- 8. The bytes lie in the entry of the image, rounded up to a page.
      if pageCeil p.fileBytes.toNat < s.fileEnd then .error .truncated
      -- 9. The segment shares no page with a segment of the plan.
      else if p.segments.any s.meets then .error .overlap
      -- 10. The plan has room for a segment.
      else if l.imageSegments.toNat ≤ p.segments.length ∨ MAX_SEGMENTS ≤ p.segments.length then
        .error .capacity
      -- 11. The pages of the RW segments, with this one, are within the limit.
      else if l.imagePrivatePages.toNat < rwPages (p.segments ++ [s]) then .error .privatePages
      else .ok { p with segments := p.segments ++ [s] }

/-! ## The commit step -/

/-- The private pages of an image: the pages of the memory of its RW segments
and those of its initial stack. -/
def Plan.privatePages (p : Plan) (l : Limits) : Nat :=
  rwPages p.segments + l.imageStackPages.toNat

/-- The step `Commit(entry)`: its four checks, and then the private pages of
the image. -/
def commitStep (plan : Option Plan) (entry : UInt64) (l : Limits) : Except Error Nat :=
  -- 1. The entry is a multiple of 4.
  if entry.toNat % 4 ≠ 0 then .error .entry
  else match plan with
    -- 2. The plan is not none and holds a segment.
    | none => .error .notStaged
    | some p =>
      if p.segments = [] then .error .capacity
      -- 3. The entry lies in an RX segment.
      else if !p.segments.any fun s => s.flags == FLAGS_RX && s.contains entry.toNat then
        .error .entry
      -- 4. The private pages are within the limit.
      else if l.imagePrivatePages.toNat < p.privatePages l then .error .privatePages
      else .ok (p.privatePages l)

/-! ## The step `Limits` -/

/-- The tables that check 4 of the step `Limits` counts for a child: the level
2 tables of the 1 GiB slots of the image window and of the VM window, a level
3 table for each 2 MiB of the image window, and one level 3 table of the VM
window. -/
def Limits.tables (l : Limits) : Nat :=
  2 + (l.imageWindowPages.toNat + 511) / 512 + 1

/-- The step `Limits(boot)`: its six checks, and then the limits that it has
checked. -/
def limitsStep (b : Boot) (l : Limits) : Except Error Limits :=
  let window := l.imageWindowPages.toNat
  let segments := l.imageSegments.toNat
  let pages := l.imagePrivatePages.toNat
  let stack := l.imageStackPages.toNat
  -- 1. The record holds its loading part.
  if b.recordBytes.toNat < LOADING_PART_END then .error .invalidConfiguration
  -- 2. Each field is at least 1 and at most its hard limit.
  else if window = 0 ∨ segments = 0 ∨ pages = 0 ∨ stack = 0 ∨ l.rootPrivatePages.toNat = 0 ∨
      l.bundlePages.toNat = 0 ∨ l.bundleEntries.toNat = 0 ∨ MAX_WINDOW_PAGES < window ∨
      MAX_SEGMENTS < segments ∨ MAX_WINDOW_PAGES < pages ∨ MAX_WINDOW_PAGES < stack ∨
      MAX_BUNDLE_PAGES < l.bundlePages.toNat ∨ MAX_BUNDLE_PAGES < l.bundleEntries.toNat
  then .error .invalidConfiguration
  -- 3. The stack and its guard leave a page to the segments, and the stack is
  -- within the private pages of an image.
  else if window ≤ stack + 1 ∨ pages < stack then .error .invalidConfiguration
  -- 4. The tables of a child fit those that its table pool leaves.
  else if b.tables.toNat < l.tables then .error .windowTables
  -- 5. The root's limit admits the root's private pages.
  else if l.rootPrivatePages.toNat < b.rootPrivatePages.toNat then .error .rootPrivatePages
  -- 6. The boot bundle is within its limits.
  else if l.bundlePages.toNat < b.bundlePages.toNat ∨ l.bundleEntries.toNat < b.bundleEntries.toNat
  then .error .bundleLimits
  else .ok l

/-! ## `loader::validate` -/

/-- `loader::validate(plan, step, limits)`: the checks of the step, and what
it accepts. -/
def validate (plan : Option Plan) (step : Step) (l : Limits) : Except Error Accepted :=
  match step with
  | .segment s => (segmentStep plan s l).map .segment
  | .commit e => (commitStep plan e l).map .commit
  | .limits b => (limitsStep b l).map .limits

end Krepi.Spec.Loader
