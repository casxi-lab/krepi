module

public import Krepi.Spec.Loader.Validate

/-!
# Loader: the rules of `validate`

The rules of the three steps of `loader::validate`
(`docs/domains/runtime-sdk/dispatch/contract.md`, `Segments`, `Commit` and `The
step Limits`), one proposition for each step, which theorems below
`Krepi.Proofs.Loader` prove for every plan, or none, every argument and any values
of the limits: `SegmentRules`, `CommitRules` and `LimitsRules`.

Each is a table of the checks in the order of the contract, a row being whether
the input breaks the check and the error of the check, in the numbers of the
contract and on exact values: `segmentTable`, `commitTable` and `limitsTable`. The
result of `validate` is the error of the first broken row (`firstBroken`), so a
check is judged only when no earlier one is broken, and with no broken row it is
the value that the contract states: the plan with the segment after those that it
held, the private pages of the image, or the limits as they were given. The tables
use no function of the specification for the ranges, the overlap, the rounding or
the private pages.
-/

@[expose] public section

namespace Krepi.SpecProperties.Loader

open Krepi.Spec.Loader

/-- The error of the first broken row of a table of checks, none when no row is
broken. -/
def firstBroken (table : List (Bool × Error)) : Option Error := (table.find? (·.1)).map (·.2)

/-- The segments of a plan, none for a plan of none. -/
def segmentsOf (plan : Option Plan) : List Segment := (plan.map (·.segments)).getD []

/-- The pages of the memory of the RW segments of a list, those with the flags
6. -/
def privatePagesOf (l : List Segment) : Nat :=
  (l.map fun s => if s.flags = 6 then s.memoryBytes.toNat / 4096 else 0).sum

/-- The checks 1 to 11 of the step `Segment(s)`. A plan of none breaks check 7 and
reaches none of the later ones. -/
def segmentTable (plan : Option Plan) (s : Segment) (l : Limits) : List (Bool × Error) :=
  let start := s.address.toNat
  let size := s.memoryBytes.toNat
  let offset := s.offset.toNat
  let bytes := s.fileBytes.toNat
  let window := l.imageWindowPages.toNat
  let stack := l.imageStackPages.toNat
  let held := segmentsOf plan
  let entry := (plan.map (·.fileBytes.toNat)).getD 0
  [(size = 0 ∨ size < bytes, .bounds),
    (start % 4096 ≠ 0 ∨ offset % 4096 ≠ 0 ∨ size % 4096 ≠ 0, .alignment),
    (2 ^ 64 ≤ start + size ∨ 2 ^ 64 ≤ offset + bytes, .overflow),
    (s.flags ∉ [4, 5, 6], .permissions),
    ((s.flags = 4 ∨ s.flags = 5) ∧ bytes ≠ size, .bounds),
    (start < 0x4020000000 ∨
      0x4020000000 + 4096 * window < start + size + 4096 * (stack + 1), .bounds),
    (plan = none, .notStaged),
    (4096 * ((entry + 4095) / 4096) < offset + bytes, .truncated),
    (∃ t ∈ held, start < t.address.toNat + t.memoryBytes.toNat ∧ t.address.toNat < start + size,
      .overlap),
    (l.imageSegments.toNat ≤ held.length ∨ 8 ≤ held.length, .capacity),
    (l.imagePrivatePages.toNat < privatePagesOf (held ++ [s]), .privatePages)]

/-- **The rules of a segment step.** `validate` gives the error of the first of the
eleven checks that the segment breaks, and otherwise the plan with the segment
after the segments that it held and its other fields as they were. -/
def SegmentRules : Prop :=
  ∀ (plan : Option Plan) (s : Segment) (l : Limits),
    (∀ e, firstBroken (segmentTable plan s l) = some e →
        validate plan (.segment s) l = .error e) ∧
      ∀ p, plan = some p → firstBroken (segmentTable plan s l) = none →
        validate plan (.segment s) l =
          .ok (.segment ⟨p.image, p.offset, p.fileBytes, p.segments ++ [s]⟩)

/-- The checks of the step `Commit(entry)`: 1, the two of 2, 3 and 4. A plan of none
breaks the first of the two and reaches none of the later ones. -/
def commitTable (plan : Option Plan) (entry : UInt64) (l : Limits) : List (Bool × Error) :=
  let e := entry.toNat
  let held := segmentsOf plan
  [(e % 4 ≠ 0, .entry),
    (plan = none, .notStaged),
    (held = [], .capacity),
    (¬ ∃ t ∈ held, t.flags = 5 ∧ t.address.toNat ≤ e ∧ e < t.address.toNat + t.memoryBytes.toNat,
      .entry),
    (l.imagePrivatePages.toNat < privatePagesOf held + l.imageStackPages.toNat, .privatePages)]

/-- **The rules of a commit step.** `validate` gives the error of the first check
that the plan or the entry breaks, and otherwise the private pages of the image,
those of its RW segments and of its initial stack. -/
def CommitRules : Prop :=
  ∀ (plan : Option Plan) (entry : UInt64) (l : Limits),
    (∀ e, firstBroken (commitTable plan entry l) = some e →
        validate plan (.commit entry) l = .error e) ∧
      (firstBroken (commitTable plan entry l) = none →
        validate plan (.commit entry) l =
          .ok (.commit (privatePagesOf (segmentsOf plan) + l.imageStackPages.toNat)))

/-- The checks 1 to 6 of the step `Limits(b)`. -/
def limitsTable (b : Boot) (l : Limits) : List (Bool × Error) :=
  let window := l.imageWindowPages.toNat
  let segments := l.imageSegments.toNat
  let pages := l.imagePrivatePages.toNat
  let stack := l.imageStackPages.toNat
  let root := l.rootPrivatePages.toNat
  let bundle := l.bundlePages.toNat
  let entries := l.bundleEntries.toNat
  [(b.recordBytes.toNat < 92, .invalidConfiguration),
    (¬ (1 ≤ window ∧ window ≤ 131072 ∧ 1 ≤ segments ∧ segments ≤ 8 ∧ 1 ≤ pages ∧ pages ≤ 131072 ∧
        1 ≤ stack ∧ stack ≤ 131072 ∧ 1 ≤ root ∧ 1 ≤ bundle ∧ bundle ≤ 130560 ∧
        1 ≤ entries ∧ entries ≤ 130560), .invalidConfiguration),
    (¬ (stack + 1 < window ∧ stack ≤ pages), .invalidConfiguration),
    (b.tables.toNat < 2 + (window + 511) / 512 + 1, .windowTables),
    (root < b.rootPrivatePages.toNat, .rootPrivatePages),
    (bundle < b.bundlePages.toNat ∨ entries < b.bundleEntries.toNat, .bundleLimits)]

/-- **The rules of the step `Limits`.** `validate` gives the error of the first of
the six checks that the limits break with the facts of the boot, and otherwise the
seven limits as they were given. The plan does not matter. -/
def LimitsRules : Prop :=
  ∀ (plan : Option Plan) (b : Boot) (l : Limits),
    (∀ e, firstBroken (limitsTable b l) = some e → validate plan (.limits b) l = .error e) ∧
      (firstBroken (limitsTable b l) = none → validate plan (.limits b) l = .ok (.limits l))

end Krepi.SpecProperties.Loader
