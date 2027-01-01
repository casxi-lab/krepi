module

public import Krepi.SpecProperties.Vm.Errors

/-!
# VM: properties of the entries

Seven properties of the entries of the `vm` component, beside the order of its errors
(`Krepi.SpecProperties.Vm.Errors`) (`docs/domains/memory/vm/contract.md`):

1. `ReservePlaces`: a `reserve` adds one region of the pages asked for, at the address given or,
   with the address 0, at the lowest at which they fit, and changes nothing else (`VM window and
   regions`).
2. `CommitMapsZeroPages`: a `commit` maps each page of its range, read-write, to a frame that reads
   0, the frames from the top of the free stack in the order of the pages, and counts and charges
   them (`Commit`; `Quotas`; `Tables and extents`).
3. `RangesChangeAsAsked`: a `decommit` unmaps each page of its range, zeroes its frame and returns
   it; an `mprotect` gives each page the kind asked for and keeps its frame (`Decommit`; `Protection
   and W^X`).
4. `FramesReturnZeroed`: `Pool::take` gives the top frame of the free stack; and a frame returns to
   the stack only with the acknowledgement of its zero plan, unmapped and zero, and with the credit
   of one page to the item of its kind (`Configuration and the page pool`; `Acknowledgement and
   reclamation`).
5. `NeverExecutable`: no page of a process maps a frame of the pool with a kind that executes, no
   plan asks for it, and no `mprotect` with the execute bit succeeds (`Protection and W^X`).
6. `LongOperationsComplete`: what each call of `release` and of `revoke_step` does, and that both
   complete within the calls of the contract (`Two-phase release`; `Revocation at process
   destruction`; `Work bounds`).
7. `WritesWithin`: a call leaves the other processes, and what it does not name of its own, as they
   were (`Check and execute`; VM-R09).

The subject of each is an entry, or the **run** of a call: the call, and then the execution and the
`acknowledge` of each plan that it and its acknowledgements give, until one gives `Again` or a
result (`runOf`). A run has no step of another process between two of its plans; what such a step
leaves alone is `WritesWithin`, and no statement composes the two.

Every statement takes the eleven invariants as its premise, with the premise of the composer of the
call (`State.Running`, `State.Reset`). The expected values are written from the contract: an address
is a number of bytes and a page its number, the address divided by 4096.
-/

@[expose] public section

namespace Krepi.SpecProperties.Vm

open Krepi.Spec
open Krepi.Spec.Vm
open Krepi.Spec.Objects (ObjectRef)

/-! ## The run of a call -/

/-- The end of a run: the state, what the last entry gave, `again` or `done`, and the plans of the
run in their order. -/
structure Run where
  state : State
  last : Step
  plans : List Plan
  deriving DecidableEq, Repr

/-- The run of a call of `process` from what the call gave: each plan is executed and then
acknowledged, at most `n` of them. There is none when an `acknowledge` is refused or a plan is left
after `n`. -/
def runOf (process : ObjectRef) : Nat → State × Step → Option Run
  | 0, (_, .plan _) => none
  | n + 1, (s, .plan p) =>
    match s.acknowledge process with
    | .ok next => (runOf process n next).map fun r => { r with plans := p :: r.plans }
    | .error _ => none
  | _, (s, .again) => some ⟨s, .again, []⟩
  | _, (s, .done) => some ⟨s, .done, []⟩

/-- The most plans of a run: two for each page of a decommit or an `mprotect` of 512 pages. -/
def MOST_PLANS : Nat := 1024

/-- The ordinary usage of committed VM pages of the process of slot `i`. -/
def committedUse (s : State) (i : Nat) : Nat := ((s.recordAt i).get .committedPages).ordinary.toNat

/-- The rows of a table with the count of the region that holds an address changed. -/
def recounted (h : Regions) (address : Nat) (f : Nat → Nat) : List Region :=
  h.regions.map fun r => if covers r address then { r with count := f r.count } else r

/-- The leaves of a space of the pages outside the range of `pages` pages from `address`. -/
def outsideRange (x : Space) (address pages : Nat) : List Leaf :=
  x.leaves.filter (!inRange address pages ·.page)

/-! ## 1. Placement -/

/-- **A region is placed where it is asked for, or as low as it fits** (`VM window and regions`,
Regions; Placement). A `reserve` that succeeds gives the start of a region that lies in the window
and meets no other region, pending ones included: the address given or, with the address 0, one
below which the pages fit at no address of the window. The table has the rows that it had and one
more, of that start and the pages asked for, live and without a committed page; and nothing else
changes.
Feature: `krepi.kernel.private-memory`. -/
def ReservePlaces : Prop :=
  ∀ (s s' : State) (process : ObjectRef) (address pages start : UInt64),
    s.Holds → s.Running process → s.reserve process address pages false = .ok (s', start) →
      let i := process.slot.toNat
      let rows := (s.spaceAt i).head.regions
      let rows' := (s'.spaceAt i).head.regions
      let overlaps (a : Nat) (r : Region) : Prop :=
        a < r.start + 4096 * r.pages ∧ r.start < a + 4096 * pages.toNat
      (address ≠ 0 → start = address) ∧
      0x4040000000 ≤ start.toNat ∧ start.toNat + 4096 * pages.toNat ≤ 0x4080000000 ∧
      (∀ r ∈ rows, ¬ overlaps start.toNat r) ∧
      (address = 0 → ∀ a : Nat, 0x4040000000 ≤ a → a < start.toNat → ∃ r ∈ rows, overlaps a r) ∧
      rows'.filter (·.start == start.toNat) = [⟨start.toNat, pages.toNat, 0, .live⟩] ∧
      rows'.filter (·.start != start.toNat) = rows ∧
      s' = s.changeSpace i fun x => { x with head := { x.head with regions := rows' } }

/-! ## 2. Commit -/

/-- What the run of a commit of `pages` pages from `address` leaves for process slot `i`. The top
`pages` frames of the free stack, in their order, are those of the pages: each has one plan, the map
of the page, read-write, and is mapped so at the end; each reads 0; and they are linked at the head
of the chain, that of the last page first. The other pages and the bytes of the pool are as they
were. The count of the region and the usage grow by the pages; the slots of the range are recorded
beside those from before; and the tables grow by one for each new slot and by one for the first. -/
abbrev committedAs (s : State) (i address pages : Nat) (r : Run) : Prop :=
  let x := s.spaceAt i
  let y := r.state.spaceAt i
  let frames := s.pool.stack.take pages
  let leaves := frames.zipIdx.map fun (f, k) => Leaf.mk (address / 4096 + k) f .userReadWrite
  r.last = .done ∧ frames.length = pages ∧
    r.plans = leaves.map (fun l => .map (4096 * l.page) l.frame .userReadWrite) ∧
    (∀ l ∈ leaves, y.leafAt l.page = some l) ∧
    outsideRange y address pages = outsideRange x address pages ∧
    (∀ f ∈ frames, r.state.contentAt f = 0) ∧ r.state.contents = s.contents ∧
    r.state.pool.stack = s.pool.stack.drop pages ∧
    r.state.pool.chainAt i = frames.reverse.map (⟨·, .committed⟩) ++ s.pool.chainAt i ∧
    y.head.regions = recounted x.head address (· + pages) ∧ y.head.cursor = none ∧
    committedUse r.state i = committedUse s i + pages ∧
    (∀ k < 512, k ∈ y.head.slots ↔ k ∈ x.head.slots ∨ k ∈ rangeSlots address pages) ∧
    y.tables + x.head.slots.length =
      x.tables + y.head.slots.length + if x.head.slots = [] then 1 else 0

/-- **A commit gives zero pages** (`Commit`; `Quotas`; `Tables and extents`; VM-R02). The run of a
`commit` that succeeds ends with its result, after one plan for each page, and leaves what
`committedAs` states.
Feature: `krepi.kernel.private-memory`. -/
def CommitMapsZeroPages : Prop :=
  ∀ (s : State) (process : ObjectRef) (address pages : UInt64) (given : State × Step),
    s.Holds → s.Running process → s.commit process address pages false = .ok given →
      ∃ r ∈ runOf process MOST_PLANS given,
        committedAs s process.slot.toNat address.toNat pages.toNat r

/-! ## 3. Decommit and mprotect -/

/-- What the run of a decommit of `pages` pages from `address` leaves for process slot `i`. Every
page had a frame. In the order of the pages, each has two plans, its unmap and the zero plan of its
frame, and the frames go on top of the free stack one after the other, off the chain and at 0. No
page of the range is mapped, and the others are as they were; the count of the region and the usage
fall by the pages; and the region, the slots and the tables stay. -/
abbrev decommittedAs (s : State) (i address pages : Nat) (r : Run) : Prop :=
  let x := s.spaceAt i
  let y := r.state.spaceAt i
  let leaves := (List.range pages).filterMap fun k => x.leafAt (address / 4096 + k)
  let frames := leaves.map (·.frame)
  r.last = .done ∧ leaves.length = pages ∧
    r.plans = leaves.flatMap (fun l => [.unmap (4096 * l.page), .zero l.frame]) ∧
    y.leaves = outsideRange x address pages ∧
    r.state.pool.stack = frames.reverse ++ s.pool.stack ∧
    r.state.pool.chainAt i = (s.pool.chainAt i).filter (!frames.contains ·.frame) ∧
    r.state.contents = s.contents.zipIdx.map (fun (n, f) => if frames.contains f then 0 else n) ∧
    x.head.regions = recounted y.head address (· + pages) ∧ y.head.cursor = none ∧
    committedUse r.state i + pages = committedUse s i ∧
    y.head.slots = x.head.slots ∧ y.tables = x.tables

/-- What the run of an `mprotect` of `pages` pages from `address` to a protection leaves for process
slot `i`. In the order of the pages, each whose kind is not the one asked for has two plans, its
unmap and its map with the same frame and that kind, and no other page has one. Every page of the
range has its frame and the kind asked for, and nothing but these leaves changes. -/
abbrev protectedAs (s : State) (i address pages : Nat) (protection : UInt64) (r : Run) : Prop :=
  let x := s.spaceAt i
  let y := r.state.spaceAt i
  let leaves := (List.range pages).filterMap fun k => x.leafAt (address / 4096 + k)
  let changed := leaves.filter (·.kind != kindAsked protection)
  r.last = .done ∧ leaves.length = pages ∧
    r.plans = changed.flatMap (fun l =>
      [.unmap (4096 * l.page), .map (4096 * l.page) l.frame (kindAsked protection)]) ∧
    (∀ l ∈ leaves, y.leafAt l.page = some { l with kind := kindAsked protection }) ∧
    outsideRange y address pages = outsideRange x address pages ∧
    r.state = s.changeSpace i ({ · with leaves := y.leaves })

/-- **Ranges change as asked** (`Decommit`; `Protection and W^X`; VM-R04, VM-R05). The run of a
`decommit` or of an `mprotect` that succeeds ends with its result and leaves what `decommittedAs` or
`protectedAs` states.
Feature: `krepi.kernel.private-memory`. -/
def RangesChangeAsAsked : Prop :=
  ∀ (s : State) (process : ObjectRef) (address pages : UInt64) (given : State × Step),
    s.Holds → s.Running process →
      (s.decommit process address pages false = .ok given →
        ∃ r ∈ runOf process MOST_PLANS given,
          decommittedAs s process.slot.toNat address.toNat pages.toNat r) ∧
      ∀ protection : UInt64, s.mprotect process address pages protection false = .ok given →
        ∃ r ∈ runOf process MOST_PLANS given,
          protectedAs s process.slot.toNat address.toNat pages.toNat protection r

/-! ## 4. The return of frames -/

/-- The frame whose zero plan is in flight for the process of slot `i`, none when another plan is or
none. -/
def zeroing (s : State) (i : Nat) : Option Nat :=
  match (s.spaceAt i).head.cursor with
  | some (.decommit w true) | some (.release w true) => some w.frame
  | some (.revoke f _) => some f
  | none | some (.commit _) | some (.decommit _ false) | some (.release _ false)
  | some (.mprotect ..) => none

/-- What the return of the frame `f` of the process of slot `i` changes: the process held it, with a
kind; no page of any process maps it, before or after; it reads 0; it leaves the chain, whose other
frames keep their order, for the top of the free stack; and the ordinary usage of the item of its
kind falls by one page, and that of the other item, the limits and the control usages stay. -/
abbrev returnedAs (s s' : State) (i f : Nat) : Prop :=
  (s.spaces ++ s'.spaces).all (·.leaves.all (·.frame != f)) = true ∧ s'.contentAt f = 0 ∧
    s'.pool.stack = f :: s.pool.stack ∧
    s'.pool.chainAt i = (s.pool.chainAt i).filter (·.frame != f) ∧
    ∃ h ∈ (s.pool.chainAt i).find? (·.frame == f), ∀ kind ∈ [FrameKind.committed, .loaded],
      let q := (s.recordAt i).get kind.item.item
      let q' := (s'.recordAt i).get kind.item.item
      q'.limit = q.limit ∧ q'.control = q.control ∧
        q'.ordinary.toNat + (if kind = h.kind then 1 else 0) = q.ordinary.toNat

/-- What `Pool::take` for the process of slot `i` changes when it gives a physical address: the top
frame of the free stack, which reads 0 and has that address, becomes the head of the chain, as a
private page of a loaded image, one of those that the creation has charged and not yet taken. The
VM head stays as it was. -/
abbrev takenAs (s s' : State) (i : Nat) (address : UInt64) : Prop :=
  ∃ f ∈ s.pool.stack.head?, address.toNat = s.pool.base.toNat + 4096 * f ∧ s.contentAt f = 0 ∧
    s'.pool.stack = s.pool.stack.tail ∧ s'.pool.chainAt i = ⟨f, .loaded⟩ :: s.pool.chainAt i ∧
    (s'.spaceAt i).untaken + 1 = (s.spaceAt i).untaken ∧
    (s'.spaceAt i).head = (s.spaceAt i).head

/-- **A frame leaves the free stack from its top and returns with its zero plan alone**
(`Configuration and the page pool`; `Acknowledgement and reclamation`, Reclamation; VM-R09). The
state before the boot of the root has the object table and the `Config` that the boot gives, and its
pool has the frames from the base that the carving gives, as many as `pool_pages` counts, every one
of them on the stack, the lowest on top.
`Pool::take` changes what `takenAs` states, and a commit takes frames from the top as well. A call
puts a frame on the free stack exactly when it is the `acknowledge` of the zero plan of that frame,
which changes what `returnedAs` states; so the frame and its quota return together, and only after
its unmap or the reset of the tables. No other call and no step of another component changes the
pool.
Feature: `krepi.kernel.private-memory`. -/
def FramesReturnZeroed : Prop :=
  (∀ (kernel : Objects.Kernel) (config : Config) (base : UInt64) (contents : List Nat),
    let s := State.init kernel config base contents
    s.kernel = kernel ∧ s.config = config ∧ s.pool.base = base ∧
      s.pool.frames = config.poolPages.toNat) ∧
  (∀ s : State, s.Initial → s.pool.stack = List.range s.pool.frames) ∧
  (∀ (s s' : State) (process : ObjectRef) (address : UInt64), s.Holds → s.Loading process →
    s.take process = .ok (s', address) → takenAs s s' process.slot.toNat address) ∧
  (∀ (s s' : State) (c : Call), s.Holds → s.Permits c → s.call c = .ok s' →
    match c with
    | .acknowledge process =>
      match zeroing s process.slot.toNat with
      | some f => returnedAs s s' process.slot.toNat f
      | none => s'.pool = s.pool
    | .take _ | .commit .. => s'.pool.stack <:+ s.pool.stack
    | .reserve .. | .decommit .. | .mprotect .. | .release .. | .revokeStep _ =>
      s'.pool = s.pool) ∧
  ∀ s s' : State, s.Holds → s.OtherStep s' → s'.pool = s.pool

/-! ## 5. W^X -/

/-- What a call gives, none for `Pool::take` and `reserve`, which give no step. -/
def stepOf (s : State) : Call → Option Step
  | .take _ | .reserve .. => none
  | .commit p a n => (s.commit p a n false).toOption.map (·.2)
  | .decommit p a n => (s.decommit p a n false).toOption.map (·.2)
  | .mprotect p a n m => (s.mprotect p a n m false).toOption.map (·.2)
  | .release p a => (s.release p a false).toOption.map (·.2)
  | .acknowledge p => (s.acknowledge p).toOption.map (·.2)
  | .revokeStep p => (s.revokeStep p).toOption.map (·.2)

/-- **No frame of the pool is ever executable** (`Protection and W^X`; VM-R05). No page of any
process that maps a frame of the pool has a kind that EL0 or EL1 executes; no plan that a call gives
maps a frame with such a kind; and an `mprotect` with the execute bit is refused, with
`ExecuteDenied` or for its form, its reference or its region.
Feature: `krepi.kernel.private-memory`. -/
def NeverExecutable : Prop :=
  ∀ s : State, s.Holds →
    (∀ x ∈ s.spaces, ∀ l ∈ x.leaves, l.kind.attributes.executable = false) ∧
    (∀ (c : Call) (address frame : Nat) (kind : PageTables.Kind), s.Permits c →
      stepOf s c = some (.plan (.map address frame kind)) → kind.attributes.executable = false) ∧
    ∀ (process : ObjectRef) (address pages protection : UInt64) (armed : Bool),
      protection.toNat / 4 % 2 = 1 →
        ∃ e ∈ errorOf (s.mprotect process address pages protection armed),
          e ∈ [Error.alignment, .length, .window, .protection, .wrongPool, .staleReference,
            .noRegion, .regionBounds, .executeDenied]

/-! ## 6. Long operations -/

/-- What a call of `release` does that finds the region `region` of process slot `i` at the progress
`from`, 0 when it is live, and whose run is `r`. It examines the pages from there, at most 64, and
gives for each committed one of them, in address order, its unmap and the zero plan of its frame;
and these are the pages that it leaves unmapped. It ends with the result, without the region, when
its pages are all examined or none of them is left with a frame, and otherwise with `Again`, the
region pending at the new progress with the count of the frames left. -/
abbrev releasedAs (s : State) (i : Nat) (region : Region) («from» : Nat) (r : Run) : Prop :=
  let x := s.spaceAt i
  let y := r.state.spaceAt i
  let upto := min region.pages («from» + 64)
  let step := (List.range upto).filterMap fun k =>
    if k < «from» then none else x.leafAt (region.start / 4096 + k)
  let left := outsideRange x region.start upto
  let count := left.countP fun l => inRange region.start region.pages l.page
  let rows (rest : List Region) := x.head.regions.flatMap fun q =>
    if q.start = region.start then rest else [q]
  r.plans = step.flatMap (fun l => [.unmap (4096 * l.page), .zero l.frame]) ∧ y.leaves = left ∧
    if upto = region.pages ∨ count = 0 then r.last = .done ∧ y.head.regions = rows []
    else r.last = .again ∧
      y.head.regions = rows [{ region with count := count, phase := .pending upto }]

/-- The state after at most `n` calls of an entry that takes one step of a long operation, each with
its run, up to the first that gives the result; none when no call does or one is refused. -/
def completes (process : ObjectRef) (call : State → Except Error (State × Step)) :
    Nat → State → Option State
  | 0, _ => none
  | n + 1, s =>
    match (call s).toOption.bind (runOf process MOST_PLANS) with
    | some ⟨s, .done, _⟩ => some s
    | some ⟨s, .again, _⟩ => completes process call n s
    | some ⟨_, .plan _, _⟩ | none => none

/-- **Long operations complete in their steps** (`Two-phase release`, Steps; `Revocation at process
destruction`, Steps; `Work bounds`; VM-R06, VM-R07). For a process without a plan in flight, by
its calls without the steps of others in between:

- a `release` of a region has the run that `releasedAs` states, and from its write-back on, before
  the first of its plans is executed, the region is pending with its progress at the end of the
  pages of the step. A region of $n$ pages that is live leaves the table within
  $\lceil n / 64 \rceil$ calls, one whose release has begun within those of the pages after its
  progress, and at least one; then no page of its range is mapped, the usage of committed VM pages
  is lower by exactly the count that the region had, and the other regions and mapped pages are as
  they were;
- a `revoke_step` of a process whose tables have been reset gives the zero plans of the first frames
  of its chain, at most 64, in the order of the chain, and then `Again`, or its result for an empty
  chain. A process with $m$ frames is revoked within $\lceil m / 64 \rceil + 1$ calls: it holds no
  frame, its region table is `Regions::new()` and its usage of committed VM pages is 0, and so is
  that of private pages of loaded images when the creation of the process has taken every page that
  it charged and none is outside the pool.

And in every state in which a step of a revocation may still take `left` frames, whatever the other
processes have taken from the pool or returned to it since the step began, the rest of the step
gives the zero plans of the first `left` frames of the chain, or of all of them when it has fewer,
in its order, and then `Again`, and leaves no plan in flight.
Feature: `krepi.kernel.private-memory`. -/
def LongOperationsComplete : Prop :=
  (∀ (s : State) (process : ObjectRef), s.Holds →
    let i := process.slot.toNat
    let x := s.spaceAt i
    x.head.cursor = none →
    (s.Running process → ∀ (address : UInt64), ∀ region ∈ x.head.regions,
      region.start = address.toNat →
        let done := match region.phase with
          | .live => 0
          | .pending n => n
        (∃ given ∈ (s.release process address false).toOption,
          (∀ q ∈ (given.1.spaceAt i).head.regions, q.start = region.start →
            q.phase = .pending (min region.pages (done + 64))) ∧
            ∃ r ∈ runOf process MOST_PLANS given, releasedAs s i region done r) ∧
        ∀ calls : Nat, 1 ≤ calls → region.pages ≤ done + 64 * calls →
          ∃ t ∈ completes process (·.release process address false) calls s,
            let y := t.spaceAt i
            y.head.regions = x.head.regions.filter (·.start != region.start) ∧
              y.leaves = outsideRange x region.start region.pages ∧ y.head.cursor = none ∧
              committedUse t i + region.count = committedUse s i) ∧
    (s.Reset process →
      let chain := (s.pool.chainAt i).map (·.frame)
      (∃ given ∈ (s.revokeStep process).toOption, ∃ r ∈ runOf process MOST_PLANS given,
        r.plans = (chain.take 64).map .zero ∧
          r.last = (if chain = [] then .done else .again) ∧
          (r.state.pool.chainAt i).map (·.frame) = chain.drop 64) ∧
      ∀ calls : Nat, chain.length ≤ 64 * calls →
        ∃ t ∈ completes process (·.revokeStep process) (calls + 1) s,
          t.pool.chainAt i = [] ∧ (t.spaceAt i).head = ⟨[], [], none⟩ ∧ committedUse t i = 0 ∧
            (x.untaken = 0 ∧ x.outside = 0 →
              ((t.recordAt i).get .loadedPages).ordinary.toNat = 0))) ∧
  ∀ (s : State) (process : ObjectRef) (f left : Nat), s.Holds → s.Reset process →
    let i := process.slot.toNat
    let chain := (s.pool.chainAt i).map (·.frame)
    (s.spaceAt i).head.cursor = some (.revoke f left) →
      ∃ r ∈ runOf process MOST_PLANS (s, .plan (.zero f)),
        r.plans = (chain.take left).map .zero ∧ r.last = .again ∧
          (r.state.pool.chainAt i).map (·.frame) = chain.drop left ∧
            (r.state.spaceAt i).head.cursor = none

/-! ## 7. What a call leaves alone -/

/-- The process that a call names. -/
def processOf : Call → ObjectRef
  | .take p | .reserve p .. | .commit p .. | .decommit p .. | .mprotect p .. | .release p ..
  | .acknowledge p | .revokeStep p => p

/-- The address that a call works at: that of its range or of its region, and for an `acknowledge`
that of the page in flight. A `reserve` works at none, since its region is new, and neither does
`Pool::take` or a revocation. -/
def placeOf (s : State) : Call → Option Nat
  | .commit _ a _ | .decommit _ a _ | .mprotect _ a .. | .release _ a => some a.toNat
  | .acknowledge p =>
    match (s.spaceAt p.slot.toNat).head.cursor with
    | some (.commit w) | some (.decommit w _) | some (.mprotect w ..) | some (.release w _) =>
      some (4096 * w.page)
    | none | some (.revoke ..) => none
  | .take _ | .reserve .. | .revokeStep _ => none

/-- The step of the objects component that a call contains (`Quotas`, Counting): the charge of the
pages of a commit, and the credit of one page to the item of the frame whose zero plan an
`acknowledge` confirms; no other call has one. -/
def countOf (s : State) : Call → Option Objects.Action
  | .commit p _ n => some (.count p .committedPages n .charge false)
  | .acknowledge p =>
    let i := p.slot.toNat
    ((s.pool.chainAt i).find? fun h => zeroing s i == some h.frame).map fun h =>
      .count p h.kind.item 1 .credit false
  | .take _ | .reserve .. | .decommit .. | .mprotect .. | .release .. | .revokeStep _ => none

/-- **A call writes for its process and at its place** (`Check and execute`; `Determinism`; VM-R09).
A call that succeeds leaves the `Config`, the range of the pool and, of every other process, the
region table, the mapped pages, the tables, the chain, the quota record and the abstract counts as
they were, and the bytes of every frame but that of an acknowledged zero plan. Of its own process:

- whether its tables have been reset and its private pages outside the pool stay, and so do those to
  take, but for `Pool::take`;
- only an `acknowledge` changes the leaf of a page, and only that of the page in flight;
- a region stays as it is unless it holds the address at which the call works; none has another
  start or other pages than before, but that of a `reserve`; only a `release` changes the phase of
  one, so no acknowledgement moves its progress; and only the `revoke_step` that finds an empty
  chain frees every row;
- the slots and the number of tables change only with a commit, and the slots at the end of a
  revocation;
- the pool changes only with `Pool::take`, a commit and the acknowledgement of a zero plan, and the
  state of the objects component only with the last two, by its one step that charges the pages of
  the commit or credits the page of the frame (`countOf`).
Feature: `krepi.kernel.private-memory`. -/
def WritesWithin : Prop :=
  ∀ (s s' : State) (c : Call), s.Holds → s.Permits c → s.call c = .ok s' →
    let i := (processOf c).slot.toNat
    let x := s.spaceAt i
    let y := s'.spaceAt i
    let returns := match c with
      | .acknowledge _ => zeroing s i
      | .take _ | .reserve .. | .commit .. | .decommit .. | .mprotect .. | .release ..
      | .revokeStep _ => none
    s'.config = s.config ∧ s'.pool.base = s.pool.base ∧ s'.pool.frames = s.pool.frames ∧
    (∀ j < s.spaces.length, j ≠ i → s'.spaceAt j = s.spaceAt j ∧
      s'.pool.chainAt j = s.pool.chainAt j ∧ s'.recordAt j = s.recordAt j ∧
      s'.kernel.heldAt j = s.kernel.heldAt j) ∧
    (∀ f < s.pool.frames, some f ≠ returns → s'.contentAt f = s.contentAt f) ∧
    y.reset = x.reset ∧ y.outside = x.outside ∧ (c.entry = .take ∨ y.untaken = x.untaken) ∧
    (y.leaves = x.leaves ∨ c.entry = .acknowledge ∧
      ∀ l ∈ x.leaves ++ y.leaves, placeOf s c ≠ some (4096 * l.page) →
        l ∈ x.leaves ∧ l ∈ y.leaves) ∧
    (c.entry = .revokeStep ∧ s.pool.chainAt i = [] ∨
      (∀ r ∈ x.head.regions, r ∉ y.head.regions → (placeOf s c).any (covers r) = true) ∧
      (∀ r ∈ y.head.regions, c.entry = .reserve ∨ ∃ q ∈ x.head.regions, q.start = r.start ∧
        q.pages = r.pages ∧ (c.entry = .release ∨ q.phase = r.phase) ∧
        (q = r ∨ (placeOf s c).any (covers q) = true)) ∧
      (c.entry = .commit ∨ y.head.slots = x.head.slots)) ∧
    (c.entry = .commit ∨ y.tables = x.tables) ∧
    (c.entry = .take ∨ c.entry = .commit ∨ returns.isSome = true ∨ s'.pool = s.pool) ∧
    (countOf s c).elim (some (.ok s.kernel)) s.kernel.apply = some (.ok s'.kernel)

end Krepi.SpecProperties.Vm
