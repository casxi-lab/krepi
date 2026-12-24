module

/-!
# Loader: constants, segments, plans, limits and the image window

The values that every part of the specification of the module `loader`
shares, as the contract of the dispatch component
(`docs/domains/runtime-sdk/dispatch/contract.md`) states them:

- the constants of the image window and the hard limits (`The image window`,
  `Loading configuration`);
- a segment, the five arguments of `spawn_segment`, with its access: 4 for
  R, 5 for RX and 6 for RW; and the plan of an image, its entry in the boot
  bundle with the segments accepted so far (`Load validation`);
- the limits, the seven fields of the loading part of the capacity record,
  and the facts of the boot with which the step `Limits` checks them
  (`Loading configuration`);
- the fourteen errors of `loader::Error` (`Errors`);
- the image window of a child for given limits: the segment range, the guard
  and the initial stack; and the pages of a segment, of the stack and of a
  plan, by which the properties of a loaded image are stated.

Machine widths are explicit where a value crosses the entry: the fields of a
segment, of a plan and of the facts of the boot are `UInt64`, those of the
limits `UInt32`. Every rule is computed on `Nat`, which does not wrap, and
its comparisons are written without a subtraction: a range that ends below
the guard is `end + 4096 (s + 1) <= top`. So each definition has a meaning
for any values of the limits, also those that the step `Limits` refuses; when
the stack and its guard take the whole window or more, no segment that is not
empty lies in the segment range.
-/

@[expose] public section

namespace Krepi.Spec.Loader

/-! ## Constants -/

/-- The size of a page, 4096 bytes. -/
def PAGE : Nat := 4096

/-- `loader::IMAGE_BASE`: the start of the image window of every child. -/
def IMAGE_BASE : Nat := 0x4020000000

/-- `loader::IMAGE_END`: the end of the largest image window, the start of the
VM window. -/
def IMAGE_END : Nat := 0x4040000000

/-- `loader::MAX_WINDOW_PAGES`: the pages from `IMAGE_BASE` to `IMAGE_END`,
the hard limit of the pages of a window, of the private pages of an image and
of a stack. -/
def MAX_WINDOW_PAGES : Nat := 131072

/-- `loader::MAX_SEGMENTS`: the hard limit of the segments of a plan. -/
def MAX_SEGMENTS : Nat := 8

/-- `loader::MAX_BUNDLE_PAGES`: the hard limit of the pages and of the entries
of the boot bundle, the pages of its window. -/
def MAX_BUNDLE_PAGES : Nat := 130560

/-- The end of the loading part, bytes 64 to 91 of the capacity record: the
bytes that a record holds at least. -/
def LOADING_PART_END : Nat := 92

/-- `n` rounded up to a multiple of a page. -/
def pageCeil (n : Nat) : Nat := (n + 4095) / PAGE * PAGE

/-! ## Segments -/

/-- `loader::Segment`: the start of the bytes of the segment in its image, the
number of those bytes, its virtual address, its size in memory, and its
flags, its access. -/
structure Segment where
  offset : UInt64
  fileBytes : UInt64
  address : UInt64
  memoryBytes : UInt64
  flags : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- The flags of the three accesses, R, RX and RW, as an ELF program header has
them: X is bit 0, W bit 1 and R bit 2. -/
def FLAGS_R : UInt64 := 4
@[inherit_doc FLAGS_R] def FLAGS_RX : UInt64 := 5
@[inherit_doc FLAGS_R] def FLAGS_RW : UInt64 := 6

/-- The end of the range of a segment in memory, exclusive, exact. -/
def Segment.memoryEnd (s : Segment) : Nat := s.address.toNat + s.memoryBytes.toNat

/-- The end of the range of the bytes of a segment in its image, exclusive,
exact. -/
def Segment.fileEnd (s : Segment) : Nat := s.offset.toNat + s.fileBytes.toNat

/-- The pages of the memory of a segment, whose size is a multiple of a
page. -/
def Segment.memoryPages (s : Segment) : Nat := s.memoryBytes.toNat / PAGE

/-- Whether the address `a` lies in the range of a segment. -/
def Segment.contains (s : Segment) (a : Nat) : Bool :=
  decide (s.address.toNat ≤ a) && decide (a < s.memoryEnd)

/-- Whether the ranges of two segments that are not empty meet. Every address
and size of an accepted segment is a multiple of a page, so two of them share
a page exactly when their ranges meet (`Segments`, Pages). -/
def Segment.meets (s t : Segment) : Bool :=
  decide (s.address.toNat < t.memoryEnd) && decide (t.address.toNat < s.memoryEnd)

/-! ## Plans -/

/-- `loader::Plan`: the index of the image in the directory of the boot
bundle, the offset and the bytes of its entry there, and the segments in the
order of their steps. The type admits any list of segments; the fields of the
Rust type are private, so a plan comes from `Plan::new` and from segment
steps. -/
structure Plan where
  image : UInt64
  offset : UInt64
  fileBytes : UInt64
  segments : List Segment
  deriving DecidableEq, Repr, Inhabited

/-- The pages of the memory of the RW segments of a list. -/
def rwPages (l : List Segment) : Nat :=
  ((l.filter (·.flags == FLAGS_RW)).map (·.memoryPages)).sum

/-! ## Limits and the facts of the boot -/

/-- `loader::Limits`: the seven fields of the loading part of the capacity
record, bytes 64 to 91, in their order, as the boot wiring reads them, a field
beyond the end of the record being 0. Each holds any 32-bit value; the step
`Limits` checks them. -/
structure Limits where
  imageWindowPages : UInt32
  imageSegments : UInt32
  imagePrivatePages : UInt32
  imageStackPages : UInt32
  rootPrivatePages : UInt32
  bundlePages : UInt32
  bundleEntries : UInt32
  deriving DecidableEq, Repr, Inhabited

/-- `loader::Boot`: the length in bytes of the capacity record, of the default
record of the board when the directory holds none; the tables of the table
pool of a process that the copy of the lower kernel set leaves to EL0,
$N - K$; and the root's private pages, the pages of the boot bundle and the
entries of its directory, as the boot wiring counts them. -/
structure Boot where
  recordBytes : UInt64
  tables : UInt64
  rootPrivatePages : UInt64
  bundlePages : UInt64
  bundleEntries : UInt64
  deriving DecidableEq, Repr, Inhabited

/-! ## Errors -/

/-- `loader::Error`: the fourteen errors of `validate`, in the order of the
table of `Errors`. -/
inductive Error where
  | bounds
  | alignment
  | overflow
  | permissions
  | entry
  | notStaged
  | truncated
  | overlap
  | capacity
  | privatePages
  | invalidConfiguration
  | windowTables
  | rootPrivatePages
  | bundleLimits
  deriving DecidableEq, Repr, Inhabited

/-- The name of an error as the contract writes it. -/
def Error.name : Error → String
  | .bounds => "Bounds"
  | .alignment => "Alignment"
  | .overflow => "Overflow"
  | .permissions => "Permissions"
  | .entry => "Entry"
  | .notStaged => "NotStaged"
  | .truncated => "Truncated"
  | .overlap => "Overlap"
  | .capacity => "Capacity"
  | .privatePages => "PrivatePages"
  | .invalidConfiguration => "InvalidConfiguration"
  | .windowTables => "WindowTables"
  | .rootPrivatePages => "RootPrivatePages"
  | .bundleLimits => "BundleLimits"

/-! ## The image window -/

/-- `top`: the end of the image window, `IMAGE_BASE` plus the pages of the
window, and the initial stack pointer of a child. -/
def Limits.top (l : Limits) : Nat := IMAGE_BASE + PAGE * l.imageWindowPages.toNat

/-- The bytes of the initial stack, the highest pages of the window. -/
def Limits.stackBytes (l : Limits) : Nat := PAGE * l.imageStackPages.toNat

/-- Whether the address `a` lies in the initial stack,
`[top - 4096 s, top)`. -/
def Limits.inStack (l : Limits) (a : Nat) : Bool :=
  decide (l.top ≤ a + l.stackBytes) && decide (a < l.top)

/-- Whether the address `a` lies in the guard, the page below the stack,
`[top - 4096 (s + 1), top - 4096 s)`, which no mapping names. -/
def Limits.inGuard (l : Limits) (a : Nat) : Bool :=
  decide (l.top ≤ a + l.stackBytes + PAGE) && decide (a + l.stackBytes < l.top)

/-- Whether the range of a segment lies in the segment range,
`[IMAGE_BASE, top - 4096 (s + 1))`, below the guard and the stack. -/
def Limits.inSegmentRange (l : Limits) (s : Segment) : Bool :=
  decide (IMAGE_BASE ≤ s.address.toNat) &&
    decide (s.memoryEnd + l.stackBytes + PAGE ≤ l.top)

/-! ## Pages

A page is named by its number `n`: it holds the addresses from `4096 n` to
`4096 n + 4095`. -/

/-- Whether page `n` holds a byte of a segment that is not empty. -/
def Segment.hasPage (s : Segment) (n : Nat) : Bool :=
  decide (s.address.toNat < PAGE * (n + 1)) && decide (PAGE * n < s.memoryEnd)

/-- Whether page `n` is a page of the initial stack, which holds whole
pages. -/
def Limits.stackHasPage (l : Limits) (n : Nat) : Bool := l.inStack (PAGE * n)

/-- Whether page `n` of an image is mapped writable: a page of the initial
stack, or of a segment whose flags have the bit 1, W. -/
def Plan.writablePage (p : Plan) (l : Limits) (n : Nat) : Bool :=
  l.stackHasPage n || p.segments.any fun s => s.flags &&& 2 != 0 && s.hasPage n

/-- Whether page `n` of an image is mapped executable: a page of a segment
whose flags have the bit 0, X. The flags 7, which no step accepts, have
both. -/
def Plan.executablePage (p : Plan) (n : Nat) : Bool :=
  p.segments.any fun s => s.flags &&& 1 != 0 && s.hasPage n

end Krepi.Spec.Loader
