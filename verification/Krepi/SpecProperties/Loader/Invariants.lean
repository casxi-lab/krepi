module

public import Krepi.Spec.Loader.Tokens
public import Krepi.SpecProperties.Loader.Rules

/-!
# Loader: invariants

The invariants of the plan of an image and of the limits of loading, and the
statements that `Plan::new` and the steps of `validate`
(`docs/domains/runtime-sdk/dispatch/contract.md`) establish and preserve them.

The invariants are of two kinds:

- **Structural**, the form of the segments of a plan and their number
  (`Plan.WellFormed`).
- **Functional**, what the plan of an image means: no two segments share a page
  (`Plan.Disjoint`); every segment lies below the guard and the stack of the
  window (`Plan.InWindow`) and takes its bytes from the entry of its image
  (`Plan.InImage`); the bytes of a segment fit its access (`Plan.SizesFit`); and
  the segments and the private pages of the RW segments are within the limits
  (`Plan.SegmentsWithin`, `Plan.PrivateWithin`). `Plan.Holds` is their
  conjunction. One is of the limits, which the step `Limits` establishes: they are
  compatible with each other (`Limits.Compatible`).

The operations are the segment steps alone, since a commit step and the step
`Limits` give no plan. `validate` takes the limits with every call, and the kernel
passes the same limits to every step, those that the boot published and that no
transaction writes afterwards (`Krepi.Spec.Loader.Tokens`); so each statement is of
one value of the limits, any, for all the steps of a plan. With limits that change
between two steps, a plan could hold a segment in the stack of the later limits.

Each invariant is a proposition in the numbers of the contract with a computable
check, `check...`, which uses the functions of the specification. The statements are
propositions that theorems below `Krepi.Proofs.Loader` prove; they are of five
groups: the checks; the establishment by `Plan::new` and by the step `Limits`; the
preservation by a segment step, one statement for each invariant; the pages of two
segments; and the invariants on every reachable plan. The definitions extend the
namespace of the specification.
-/

@[expose] public section

namespace Krepi.Spec.Loader

open Krepi.SpecProperties.Loader (privatePagesOf)

/-! ## The structure of a plan -/

/-- The form of a segment that a step accepts: its address, its offset and its size
in memory are multiples of 4096; its size in memory is not 0; the ends of both
ranges fit 64 bits; and its access is R, RX or RW. -/
def Segment.Shaped (s : Segment) : Prop :=
  s.address.toNat % 4096 = 0 ∧ s.offset.toNat % 4096 = 0 ∧ s.memoryBytes.toNat % 4096 = 0 ∧
    s.memoryBytes.toNat ≠ 0 ∧ s.address.toNat + s.memoryBytes.toNat < 2 ^ 64 ∧
    s.offset.toNat + s.fileBytes.toNat < 2 ^ 64 ∧ (s.flags = 4 ∨ s.flags = 5 ∨ s.flags = 6)

/-- **Structural invariant of a plan.** It holds at most 8 segments, each of the
form that a step accepts. Checks 1 to 4 and 10 of a segment step establish it for
the segment that it adds; the bounds of the loops of `validate` and of the commit
of a child, and the pages of the segments, rely on it. -/
def Plan.WellFormed (p : Plan) : Prop :=
  p.segments.length ≤ 8 ∧ ∀ s ∈ p.segments, s.Shaped

/-- The check of `Plan.WellFormed`. -/
def Plan.checkWellFormed (p : Plan) : Bool :=
  decide (p.segments.length ≤ MAX_SEGMENTS) && p.segments.all fun s =>
    s.address.toNat % PAGE == 0 && s.offset.toNat % PAGE == 0 && s.memoryPages != 0 &&
      s.memoryBytes.toNat == PAGE * s.memoryPages && decide (s.memoryEnd < 2 ^ 64) &&
      decide (s.fileEnd < 2 ^ 64) && [FLAGS_R, FLAGS_RX, FLAGS_RW].contains s.flags

/-! ## What a plan means -/

/-- **Functional invariant: no two segments share a page.** Of any two segments one
ends before the other starts; the addresses and sizes being multiples of a page,
they then share none. Check 9 establishes it; the mapping of the image, which maps
each page once, and W^X rely on it. -/
def Plan.Disjoint (p : Plan) : Prop :=
  p.segments.Pairwise fun s t =>
    s.address.toNat + s.memoryBytes.toNat ≤ t.address.toNat ∨
      t.address.toNat + t.memoryBytes.toNat ≤ s.address.toNat

/-- The check of `Plan.Disjoint`. -/
def Plan.checkDisjoint (p : Plan) : Bool :=
  decide (p.segments.Pairwise fun s t => s.meets t = false)

/-- **Functional invariant: every segment lies in the segment range** of the window
for the limits `l`, from `IMAGE_BASE` to the guard below the stack. Check 6
establishes it; the guard and the stack of the child, W^X and the tables of the
commit rely on it. -/
def Plan.InWindow (p : Plan) (l : Limits) : Prop :=
  ∀ s ∈ p.segments, 0x4020000000 ≤ s.address.toNat ∧
    s.address.toNat + s.memoryBytes.toNat + 4096 * (l.imageStackPages.toNat + 1) ≤
      0x4020000000 + 4096 * l.imageWindowPages.toNat

/-- The check of `Plan.InWindow`. -/
def Plan.checkInWindow (p : Plan) (l : Limits) : Bool := p.segments.all l.inSegmentRange

/-- **Functional invariant: the bytes of every segment lie in the entry of the
image**, up to the end of its last page. Check 8 establishes it; the pages that the
commit maps and the bytes that it copies are therefore those of the image and of no
other entry of the bundle. -/
def Plan.InImage (p : Plan) : Prop :=
  ∀ s ∈ p.segments,
    s.offset.toNat + s.fileBytes.toNat ≤ 4096 * ((p.fileBytes.toNat + 4095) / 4096)

/-- The check of `Plan.InImage`. -/
def Plan.checkInImage (p : Plan) : Bool :=
  p.segments.all fun s => decide (s.fileEnd ≤ pageCeil p.fileBytes.toNat)

/-- **Functional invariant: the bytes of a segment fit its access.** A segment has no
more bytes of the file than of memory, and an R or RX segment has as many. Checks 1
and 5 establish it; the commit, which maps the pages of R and RX segments from the
bundle and zeroes the rest of an RW segment, relies on it. -/
def Plan.SizesFit (p : Plan) : Prop :=
  ∀ s ∈ p.segments, s.fileBytes.toNat ≤ s.memoryBytes.toNat ∧
    (s.flags = 4 ∨ s.flags = 5 → s.fileBytes.toNat = s.memoryBytes.toNat)

/-- The check of `Plan.SizesFit`. -/
def Plan.checkSizesFit (p : Plan) : Bool :=
  p.segments.all fun s =>
    decide (s.fileBytes ≤ s.memoryBytes) &&
      (!(s.flags == FLAGS_R || s.flags == FLAGS_RX) || s.fileBytes == s.memoryBytes)

/-- **Functional invariant: the plan holds at most `image_segments` segments.** Check
10 establishes it; the limit of the capacity record is therefore that of every
staged image. -/
def Plan.SegmentsWithin (p : Plan) (l : Limits) : Prop :=
  p.segments.length ≤ l.imageSegments.toNat

/-- The check of `Plan.SegmentsWithin`. -/
def Plan.checkSegmentsWithin (p : Plan) (l : Limits) : Bool :=
  decide (p.segments.length ≤ l.imageSegments.toNat)

/-- **Functional invariant: the pages of the RW segments are at most
`image_private_pages`.** Check 11 establishes it, so the image is refused at the
segment that exceeds the limit; the commit step checks the limit again with the pages
of the stack. -/
def Plan.PrivateWithin (p : Plan) (l : Limits) : Prop :=
  privatePagesOf p.segments ≤ l.imagePrivatePages.toNat

/-- The check of `Plan.PrivateWithin`. -/
def Plan.checkPrivateWithin (p : Plan) (l : Limits) : Bool :=
  decide (rwPages p.segments ≤ l.imagePrivatePages.toNat)

/-- The functional invariants of a plan for the limits `l`. -/
def Plan.Holds (p : Plan) (l : Limits) : Prop :=
  p.Disjoint ∧ p.InWindow l ∧ p.InImage ∧ p.SizesFit ∧ p.SegmentsWithin l ∧ p.PrivateWithin l

/-! ## The limits -/

/-- **Functional invariant of the limits: they are compatible.** Each field is at
least 1, and each but the root's limit at most its hard limit; the stack and its
guard leave a page of the window; and the stack is within the private pages of an
image. The step `Limits` establishes it once, and no transaction writes the limits
afterwards; the segment and commit steps have a result without it, and in the kernel
they take only limits that the step has accepted. -/
def Limits.Compatible (l : Limits) : Prop :=
  (1 ≤ l.imageWindowPages.toNat ∧ l.imageWindowPages.toNat ≤ 131072) ∧
    (1 ≤ l.imageSegments.toNat ∧ l.imageSegments.toNat ≤ 8) ∧
    (1 ≤ l.imagePrivatePages.toNat ∧ l.imagePrivatePages.toNat ≤ 131072) ∧
    (1 ≤ l.imageStackPages.toNat ∧ l.imageStackPages.toNat ≤ 131072) ∧
    1 ≤ l.rootPrivatePages.toNat ∧ (1 ≤ l.bundlePages.toNat ∧ l.bundlePages.toNat ≤ 130560) ∧
    (1 ≤ l.bundleEntries.toNat ∧ l.bundleEntries.toNat ≤ 130560) ∧
    l.imageStackPages.toNat + 1 < l.imageWindowPages.toNat ∧
    l.imageStackPages.toNat ≤ l.imagePrivatePages.toNat

/-- The check of `Limits.Compatible`: the bounds of the fields that the others do not
give. -/
def Limits.checkCompatible (l : Limits) : Bool :=
  l.imageSegments != 0 && l.imageStackPages != 0 && l.rootPrivatePages != 0 &&
    l.bundlePages != 0 && l.bundleEntries != 0 &&
    decide (l.imageWindowPages.toNat ≤ MAX_WINDOW_PAGES) &&
    decide (l.imageSegments.toNat ≤ MAX_SEGMENTS) &&
    decide (l.imagePrivatePages.toNat ≤ MAX_WINDOW_PAGES) &&
    decide (l.bundlePages.toNat ≤ MAX_BUNDLE_PAGES) &&
    decide (l.bundleEntries.toNat ≤ MAX_BUNDLE_PAGES) &&
    decide (l.imageStackPages.toNat + 1 < l.imageWindowPages.toNat) &&
    decide (l.imageStackPages ≤ l.imagePrivatePages)

/-! ## Reachable plans -/

/-- The plans that the loading component forms with the limits `l`: a plan of
`Plan::new`, for any image, offset and bytes, and the plan that a segment step with
these limits accepts for such a plan. The fields of the Rust type are private, so a
staging record holds no other plan. -/
inductive Plan.Reachable (l : Limits) : Plan → Prop
  | new (image offset fileBytes : UInt64) : Plan.Reachable l (.new image offset fileBytes)
  | segment {p p' : Plan} {s : Segment} : Plan.Reachable l p →
      validate (some p) (.segment s) l = .ok (.segment p') → Plan.Reachable l p'

end Krepi.Spec.Loader

namespace Krepi.SpecProperties.Loader

open Krepi.Spec.Loader

/-! ## Checks

Each check agrees with its invariant on every value. -/

/-- `Plan.checkWellFormed` decides `Plan.WellFormed`. -/
def CheckWellFormed : Prop := ∀ p : Plan, p.checkWellFormed = true ↔ p.WellFormed

/-- `Plan.checkDisjoint` decides `Plan.Disjoint`. -/
def CheckDisjoint : Prop := ∀ p : Plan, p.checkDisjoint = true ↔ p.Disjoint

/-- `Plan.checkInWindow` decides `Plan.InWindow`. -/
def CheckInWindow : Prop := ∀ (p : Plan) (l : Limits), p.checkInWindow l = true ↔ p.InWindow l

/-- `Plan.checkInImage` decides `Plan.InImage`. -/
def CheckInImage : Prop := ∀ p : Plan, p.checkInImage = true ↔ p.InImage

/-- `Plan.checkSizesFit` decides `Plan.SizesFit`. -/
def CheckSizesFit : Prop := ∀ p : Plan, p.checkSizesFit = true ↔ p.SizesFit

/-- `Plan.checkSegmentsWithin` decides `Plan.SegmentsWithin`. -/
def CheckSegmentsWithin : Prop :=
  ∀ (p : Plan) (l : Limits), p.checkSegmentsWithin l = true ↔ p.SegmentsWithin l

/-- `Plan.checkPrivateWithin` decides `Plan.PrivateWithin`. -/
def CheckPrivateWithin : Prop :=
  ∀ (p : Plan) (l : Limits), p.checkPrivateWithin l = true ↔ p.PrivateWithin l

/-- `Limits.checkCompatible` decides `Limits.Compatible`. -/
def CheckCompatible : Prop := ∀ l : Limits, l.checkCompatible = true ↔ l.Compatible

/-! ## Establishment

`Plan::new` establishes every invariant of a plan, for any fields and any limits, and
the acceptance of the step `Limits` that of the limits. -/

/-- The plan of `Plan::new` is well-formed. -/
def NewWellFormed : Prop :=
  ∀ image offset fileBytes : UInt64, (Plan.new image offset fileBytes).WellFormed

/-- No two segments of the plan of `Plan::new` share a page. -/
def NewDisjoint : Prop :=
  ∀ image offset fileBytes : UInt64, (Plan.new image offset fileBytes).Disjoint

/-- Every segment of the plan of `Plan::new` lies in the segment range. -/
def NewInWindow : Prop :=
  ∀ (image offset fileBytes : UInt64) (l : Limits), (Plan.new image offset fileBytes).InWindow l

/-- The bytes of every segment of the plan of `Plan::new` lie in the entry of the
image. -/
def NewInImage : Prop :=
  ∀ image offset fileBytes : UInt64, (Plan.new image offset fileBytes).InImage

/-- The bytes of every segment of the plan of `Plan::new` fit its access. -/
def NewSizesFit : Prop :=
  ∀ image offset fileBytes : UInt64, (Plan.new image offset fileBytes).SizesFit

/-- The plan of `Plan::new` holds at most `image_segments` segments. -/
def NewSegmentsWithin : Prop :=
  ∀ (image offset fileBytes : UInt64) (l : Limits),
    (Plan.new image offset fileBytes).SegmentsWithin l

/-- The private pages of the plan of `Plan::new` are within the limit. -/
def NewPrivateWithin : Prop :=
  ∀ (image offset fileBytes : UInt64) (l : Limits),
    (Plan.new image offset fileBytes).PrivateWithin l

/-- The limits that the step `Limits` accepts are compatible. -/
def LimitsCompatible : Prop :=
  ∀ (plan : Option Plan) (b : Boot) (l l' : Limits),
    validate plan (.limits b) l = .ok (.limits l') → l'.Compatible

/-! ## Preservation

A segment step that accepts keeps each invariant of the plan, each by itself, with
any limits. A refused step gives no plan. -/

/-- A segment step keeps a plan well-formed. -/
def SegmentWellFormed : Prop :=
  ∀ (p : Plan) (s : Segment) (l : Limits) (p' : Plan), p.WellFormed →
    validate (some p) (.segment s) l = .ok (.segment p') → p'.WellFormed

/-- A segment step adds no segment that shares a page with another. -/
def SegmentDisjoint : Prop :=
  ∀ (p : Plan) (s : Segment) (l : Limits) (p' : Plan), p.Disjoint →
    validate (some p) (.segment s) l = .ok (.segment p') → p'.Disjoint

/-- A segment step keeps every segment in the segment range of its limits. -/
def SegmentInWindow : Prop :=
  ∀ (p : Plan) (s : Segment) (l : Limits) (p' : Plan), p.InWindow l →
    validate (some p) (.segment s) l = .ok (.segment p') → p'.InWindow l

/-- A segment step keeps the bytes of every segment in the entry of the image. -/
def SegmentInImage : Prop :=
  ∀ (p : Plan) (s : Segment) (l : Limits) (p' : Plan), p.InImage →
    validate (some p) (.segment s) l = .ok (.segment p') → p'.InImage

/-- A segment step keeps the bytes of every segment fitting its access. -/
def SegmentSizesFit : Prop :=
  ∀ (p : Plan) (s : Segment) (l : Limits) (p' : Plan), p.SizesFit →
    validate (some p) (.segment s) l = .ok (.segment p') → p'.SizesFit

/-- A segment step keeps at most `image_segments` segments in the plan. -/
def SegmentSegmentsWithin : Prop :=
  ∀ (p : Plan) (s : Segment) (l : Limits) (p' : Plan), p.SegmentsWithin l →
    validate (some p) (.segment s) l = .ok (.segment p') → p'.SegmentsWithin l

/-- A segment step keeps the private pages of the RW segments within the limit. -/
def SegmentPrivateWithin : Prop :=
  ∀ (p : Plan) (s : Segment) (l : Limits) (p' : Plan), p.PrivateWithin l →
    validate (some p) (.segment s) l = .ok (.segment p') → p'.PrivateWithin l

/-! ## Pages and reachable plans -/

/-- **Disjoint ranges share no page.** No page holds a byte of two segments of a
well-formed plan whose segments are disjoint: their starts and ends are multiples of
4096. -/
def SegmentsShareNoPage : Prop :=
  ∀ p : Plan, p.WellFormed → p.Disjoint →
    p.segments.Pairwise fun s t => ∀ n : Nat, ¬ (s.hasPage n = true ∧ t.hasPage n = true)

/-- **The invariants on every reachable plan.** Every plan that `Plan::new` and
segment steps with the limits `l` form is well-formed and keeps the functional
invariants for `l`, with no other premise. -/
def ReachableHolds : Prop :=
  ∀ (l : Limits) (p : Plan), Plan.Reachable l p → p.WellFormed ∧ p.Holds l

end Krepi.SpecProperties.Loader
