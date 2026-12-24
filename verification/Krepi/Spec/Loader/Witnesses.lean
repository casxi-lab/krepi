module

public import Krepi.Spec.Loader.Tokens

/-!
# Loader: witnesses

Theorems that witness that the specification of the module `loader` is not
vacuous. Every expected value is a literal worked out from the contract
(`docs/domains/runtime-sdk/dispatch/contract.md`), never computed by the
specification.

- `Krepi.Spec.Loader.Witnesses`: `Plan::new` and each of the three steps of
  `validate` succeed, among others on inputs that meet a limit exactly; every
  check of a step refuses an input, one for each reason that the contract gives;
  and for each pair of consecutive checks that give different errors and can both
  fail, an input that breaks both gets the error of the earlier. The other pairs
  show in no result: of a segment step, check 5 cannot fail with check 4, nor
  check 8 with check 7, and the checks 5 and 6 give one error, as the checks 1 to
  3 of the step `Limits` do. The variants that reject or accept every input are
  refuted for each step, and `pagesOfImage` states which pages of an image are
  writable and executable.
- `Krepi.Spec.Loader.TokenWitnesses`: the boot CPU publishes the limits once.

The inputs are those of one image: the fixture limits `L`, whose window has 512
pages, its stack the four highest and its guard the page below them, at
`0x40_201F_B000`; and the plan of an entry of `0x3800` bytes, which ends within
its fourth page. Each witness is proved here, most by `decide +kernel` or by `rfl`.
Lean core decides no equality of `Except`, so the module does it with a local
instance, which appears in no statement.
-/

@[expose] public section

namespace Krepi.Spec.Loader.Witnesses

/-- Equality of two `Except` values, decided by their constructors and
payloads; Lean core has no such instance. -/
local instance instDecidableEqExcept {ε α : Type} [DecidableEq ε] [DecidableEq α] :
    DecidableEq (Except ε α)
  | .ok a, .ok b => if h : a = b then isTrue (h ▸ rfl) else isFalse fun e => h (Except.ok.inj e)
  | .error a, .error b =>
    if h : a = b then isTrue (h ▸ rfl) else isFalse fun e => h (Except.error.inj e)
  | .ok _, .error _ => isFalse nofun
  | .error _, .ok _ => isFalse nofun

/-! ## Inputs -/

/-- The limits: a window of 512 pages, 8 segments, 64 private pages, a stack of
4 pages, 40 private pages of the root, and 1,000 pages and 100 entries of the
boot bundle. -/
def L : Limits := ⟨512, 8, 64, 4, 40, 1000, 100⟩

/-- The facts of a boot that meet the limits `L` exactly: a record of 92 bytes,
the 4 tables that a window of 512 pages needs, and the pages and the entries of
`L`. -/
def BOOT : Boot := ⟨92, 4, 40, 1000, 100⟩

/-- An RX segment of one page at `IMAGE_BASE`. -/
def TEXT : Segment := ⟨0x1000, 0x1000, 0x40_2000_0000, 0x1000, 5⟩

/-- An R segment of one page, the page after `TEXT`. -/
def RODATA : Segment := ⟨0x2000, 0x1000, 0x40_2000_1000, 0x1000, 4⟩

/-- An RW segment of three pages after `RODATA`, with `0x800` bytes of the
file. -/
def DATA : Segment := ⟨0x3000, 0x800, 0x40_2000_2000, 0x3000, 6⟩

/-- An RW segment without a byte of the file: `m` bytes at `a`. -/
def bss (a m : UInt64) : Segment := ⟨0, 0, a, m, 6⟩

/-- The plan of the image 2, whose entry of `0x3800` bytes starts at `0x8000` in
the bundle, with the segments `ss`. -/
def image (ss : List Segment) : Plan := ⟨2, 0x8000, 0x3800, ss⟩

/-- Eight R segments, one page each. -/
def EIGHT : List Segment :=
  [0, 1, 2, 3, 4, 5, 6, 7].map fun i => ⟨0, 0x1000, 0x40_2000_0000 + 0x1000 * i, 0x1000, 4⟩

/-- The step of the segment `s` into the plan with the segments `ss` and the
limits `l`. -/
def stage (ss : List Segment) (s : Segment) (l : Limits := L) : Except Error Accepted :=
  validate (some (image ss)) (.segment s) l

/-- The commit at `e` of the plan with the segments `ss` and the limits `l`. -/
def commit (ss : List Segment) (e : UInt64) (l : Limits := L) : Except Error Accepted :=
  validate (some (image ss)) (.commit e) l

/-- The step `Limits` with the facts `b` and the limits `l`, as the boot wiring
calls it. -/
def check (b : Boot) (l : Limits) : Except Error Accepted := validate none (.limits b) l

/-! ## What is accepted -/

/-- `Plan::new`: the three fields as they are given, any values, and no
segment. -/
theorem planNewOk :
    Plan.new 2 0x8000 0x3800 = ⟨2, 0x8000, 0x3800, []⟩ ∧
      ∀ image offset fileBytes, Plan.new image offset fileBytes = ⟨image, offset, fileBytes, []⟩ :=
  ⟨rfl, fun _ _ _ => rfl⟩

/-- A segment step: an RX, an R and an RW segment, each after those that the plan
holds, the last with the third of three segments and 3 private pages of 3; an RX
segment at the last page below the guard; and one whose bytes of the file end
with the last page of the entry. -/
theorem segmentOk :
    stage [] TEXT = .ok (.segment (image [TEXT])) ∧
      stage [TEXT] RODATA = .ok (.segment (image [TEXT, RODATA])) ∧
      stage [TEXT, RODATA] DATA { L with imageSegments := 3, imagePrivatePages := 3 } =
        .ok (.segment (image [TEXT, RODATA, DATA])) ∧
      stage [DATA] { TEXT with address := 0x40_201F_A000 } =
        .ok (.segment (image [DATA, { TEXT with address := 0x40_201F_A000 }])) ∧
      stage [] { TEXT with offset := 0x3000 } =
        .ok (.segment (image [{ TEXT with offset := 0x3000 }])) := by
  decide +kernel

/-- A commit step: at the first and at the last instruction of the RX segment, 7
private pages, the 3 of the RW segment and the 4 of the stack, with a limit of 7
as well. -/
theorem commitOk :
    commit [RODATA, TEXT, DATA] 0x40_2000_0000 = .ok (.commit 7) ∧
      commit [RODATA, TEXT, DATA] 0x40_2000_0FFC { L with imagePrivatePages := 7 } =
        .ok (.commit 7) := by
  decide +kernel

/-- The step `Limits`: the seven fields as they were, where the boot meets every
limit exactly, also with a plan; the smallest window for a stack of 4 pages,
with as many private pages; and the largest value of each field, the root's
limit the largest of its width. -/
theorem limitsOk :
    check BOOT L = .ok (.limits L) ∧
      validate (some (image [TEXT])) (.limits BOOT) L = .ok (.limits L) ∧
      check ⟨92, 4, 1, 1, 1⟩ ⟨6, 1, 4, 4, 1, 1, 1⟩ = .ok (.limits ⟨6, 1, 4, 4, 1, 1, 1⟩) ∧
      check ⟨0xFFFF_FFFF_FFFF_FFFF, 259, 0xFFFF_FFFF, 130560, 130560⟩
          ⟨131072, 8, 131072, 131070, 0xFFFF_FFFF, 130560, 130560⟩ =
        .ok (.limits ⟨131072, 8, 131072, 131070, 0xFFFF_FFFF, 130560, 130560⟩) := by
  decide +kernel

/-! ## The refusals of a segment step -/

/-- Check 1: no byte of memory, and more bytes of the file than of memory. -/
theorem segmentSizes :
    stage [] (bss 0x40_2000_0000 0) = .error .bounds ∧
      stage [] { DATA with fileBytes := 0x1000, memoryBytes := 0 } = .error .bounds ∧
      stage [] { DATA with offset := 0, fileBytes := 0x3001 } = .error .bounds := by
  decide +kernel

/-- Check 2: an address, an offset and a size in memory that are not multiples of
4096. -/
theorem segmentAlignment :
    stage [] { TEXT with address := 0x40_2000_0800 } = .error .alignment ∧
      stage [] { TEXT with offset := 0x1001 } = .error .alignment ∧
      stage [] { DATA with memoryBytes := 0x2FFF } = .error .alignment := by
  decide +kernel

/-- Check 3: an address and an offset whose sum with the size is exactly
$2^{64}$, and an address whose sum is beyond it. -/
theorem segmentOverflow :
    stage [] { TEXT with address := 0xFFFF_FFFF_FFFF_F000 } = .error .overflow ∧
      stage [] { TEXT with offset := 0xFFFF_FFFF_FFFF_F000 } = .error .overflow ∧
      stage [] (bss 0x40_2000_0000 0xFFFF_FFFF_FFFF_F000) = .error .overflow := by
  decide +kernel

/-- Check 4: the flags 0, 1, 2, 3 and 7, and 5 with a bit above bit 31. -/
theorem segmentPermissions :
    ∀ x ∈ ([0, 1, 2, 3, 7, 0x1_0000_0005] : List UInt64),
      stage [] { TEXT with flags := x } = .error .permissions := by
  decide +kernel

/-- Check 5: an R and an RX segment with fewer bytes of the file than of
memory. -/
theorem segmentImmutableTail :
    stage [] { DATA with flags := 4 } = .error .bounds ∧
      stage [] { DATA with flags := 5 } = .error .bounds := by
  decide +kernel

/-- Check 6: a segment below `IMAGE_BASE`, one that ends on the guard, one that
starts at the guard, one in the stack, one above the window, and one at
`IMAGE_BASE` when the stack and its guard take the whole window or the stack
alone exceeds it. -/
theorem segmentRange :
    stage [] (bss 0x40_1FFF_F000 0x1000) = .error .bounds ∧
      stage [] (bss 0x40_201F_A000 0x2000) = .error .bounds ∧
      stage [] (bss 0x40_201F_B000 0x1000) = .error .bounds ∧
      stage [] (bss 0x40_201F_C000 0x1000) = .error .bounds ∧
      stage [] (bss 0x40_2020_0000 0x1000) = .error .bounds ∧
      stage [] TEXT { L with imageStackPages := 511 } = .error .bounds ∧
      stage [] TEXT { L with imageStackPages := 0xFFFF_FFFF } = .error .bounds := by
  decide +kernel

/-- Check 7: a plan of none. -/
theorem segmentNotStaged : validate none (.segment TEXT) L = .error .notStaged := by
  decide +kernel

/-- Check 8: a page of the file, and one byte of it, beyond the last page of the
entry; and a page beyond an entry whose bytes fill its one page. -/
theorem segmentTruncated :
    stage [] { TEXT with offset := 0x4000 } = .error .truncated ∧
      stage [] { DATA with fileBytes := 0x1001 } = .error .truncated ∧
      validate (some (.new 2 0x8000 0x1000)) (.segment TEXT) L = .error .truncated := by
  decide +kernel

/-- Check 9: with the RW segment of three pages first in the plan, a segment that
shares its first page, one that shares its last, one that contains it and one
within it; and the RX segment after it again. -/
theorem segmentOverlap :
    stage [DATA, TEXT] (bss 0x40_2000_1000 0x2000) = .error .overlap ∧
      stage [DATA, TEXT] (bss 0x40_2000_4000 0x2000) = .error .overlap ∧
      stage [DATA, TEXT] (bss 0x40_2000_1000 0x5000) = .error .overlap ∧
      stage [DATA, TEXT] (bss 0x40_2000_3000 0x1000) = .error .overlap ∧
      stage [DATA, TEXT] TEXT = .error .overlap := by
  decide +kernel

/-- Check 10: a plan that holds `image_segments` segments, 2 here; and, while
`image_segments` is above 8, a plan that holds 8. -/
theorem segmentCapacity :
    stage [TEXT, RODATA] DATA { L with imageSegments := 2 } = .error .capacity ∧
      stage EIGHT (bss 0x40_2000_8000 0x1000) { L with imageSegments := 9 } = .error .capacity := by
  decide +kernel

/-- Check 11: the 3 pages of one RW segment and 2 of another with a limit of 4,
and one RW segment of 3 pages with a limit of 2. -/
theorem segmentPrivatePages :
    stage [DATA] (bss 0x40_2000_8000 0x2000) { L with imagePrivatePages := 4 } =
        .error .privatePages ∧
      stage [] DATA { L with imagePrivatePages := 2 } = .error .privatePages := by
  decide +kernel

/-! ## The refusals of a commit step -/

/-- Check 1: an entry that is not a multiple of 4, in the RX segment. -/
theorem commitAlignment :
    commit [TEXT] 0x40_2000_0001 = .error .entry ∧
      commit [TEXT] 0x40_2000_0002 = .error .entry := by
  decide +kernel

/-- Check 2: a plan of none. -/
theorem commitNotStaged : validate none (.commit 0x40_2000_0000) L = .error .notStaged := by
  decide +kernel

/-- Check 2: a plan without a segment, `Capacity`, before check 3, which it
breaks as well. -/
theorem commitEmpty : commit [] 0x40_2000_0000 = .error .capacity := by
  decide +kernel

/-- Check 3: an entry in an R segment, in an RW segment, below and beyond every
segment, and at the end of the RX segment. -/
theorem commitEntry :
    commit [RODATA, TEXT, DATA] 0x40_2000_1000 = .error .entry ∧
      commit [RODATA, TEXT, DATA] 0x40_2000_2000 = .error .entry ∧
      commit [RODATA, TEXT, DATA] 0 = .error .entry ∧
      commit [RODATA, TEXT, DATA] 0x40_2010_0000 = .error .entry ∧
      commit [TEXT] 0x40_2000_1000 = .error .entry := by
  decide +kernel

/-- Check 4: the 3 pages of the RW segment and the 4 of the stack with a limit of
6, and the stack alone with a limit of 3. -/
theorem commitPrivatePages :
    commit [TEXT, DATA] 0x40_2000_0000 { L with imagePrivatePages := 6 } = .error .privatePages ∧
      commit [TEXT] 0x40_2000_0000 { L with imagePrivatePages := 3 } = .error .privatePages := by
  decide +kernel

/-! ## The refusals of the step `Limits` -/

/-- Check 1: a record of 91 bytes. -/
theorem limitsLength : check { BOOT with recordBytes := 91 } L = .error .invalidConfiguration := by
  decide +kernel

/-- Check 2: each of the seven fields 0, and each of the six fields that have a
hard limit 1 above it, on a boot that breaks no check of its facts. -/
theorem limitsRange :
    (∀ l ∈ [{ L with imageWindowPages := 0 }, { L with imageSegments := 0 },
        { L with imagePrivatePages := 0 }, { L with imageStackPages := 0 },
        { L with rootPrivatePages := 0 }, { L with bundlePages := 0 },
        { L with bundleEntries := 0 }, { L with imageWindowPages := 131073 },
        { L with imageSegments := 9 }, { L with imagePrivatePages := 131073 },
        { L with imageStackPages := 131073 }, { L with bundlePages := 130561 },
        { L with bundleEntries := 130561 }],
      check ⟨92, 1000, 0, 0, 0⟩ l = .error .invalidConfiguration) := by
  decide +kernel

/-- Check 3: a stack that takes the window with its guard, and one that exceeds
the private pages of an image. -/
theorem limitsStack :
    check BOOT { L with imageWindowPages := 5 } = .error .invalidConfiguration ∧
      check BOOT { L with imagePrivatePages := 3 } = .error .invalidConfiguration := by
  decide +kernel

/-- Check 4: one page more than the largest window for 14, 21 and 22 tables. -/
theorem limitsTables :
    check { BOOT with tables := 14 } { L with imageWindowPages := 5633 } = .error .windowTables ∧
      check { BOOT with tables := 21 } { L with imageWindowPages := 9217 } = .error .windowTables ∧
      check { BOOT with tables := 22 } { L with imageWindowPages := 9729 } =
        .error .windowTables := by
  decide +kernel

/-- Check 5: a root with 41 private pages and a limit of 40. -/
theorem limitsRoot : check { BOOT with rootPrivatePages := 41 } L = .error .rootPrivatePages := by
  decide +kernel

/-- Check 6: a boot bundle with one page more, and with one entry more. -/
theorem limitsBundle :
    check { BOOT with bundlePages := 1001 } L = .error .bundleLimits ∧
      check { BOOT with bundleEntries := 101 } L = .error .bundleLimits := by
  decide +kernel

/-! ## The order of the checks -/

/-- A segment step: a size of 0 and an unaligned address, check 1 before 2. -/
theorem sizesBeforeAlignment : stage [] (bss 0x40_2000_0001 0) = .error .bounds := by
  decide +kernel

/-- A segment step: an unaligned address whose sum is beyond 64 bits, check 2
before 3. -/
theorem alignmentBeforeOverflow :
    stage [] { TEXT with address := 0xFFFF_FFFF_FFFF_FFFF } = .error .alignment := by
  decide +kernel

/-- A segment step: a sum of $2^{64}$ with the flags 7, check 3 before 4. -/
theorem overflowBeforePermissions :
    stage [] { TEXT with address := 0xFFFF_FFFF_FFFF_F000, flags := 7 } = .error .overflow := by
  decide +kernel

/-- A segment step: the flags 7 below `IMAGE_BASE`, check 4 before 6. -/
theorem permissionsBeforeRange :
    stage [] { TEXT with address := 0, flags := 7 } = .error .permissions := by
  decide +kernel

/-- A segment step: a segment on the guard for a plan of none, check 6 before
7. -/
theorem rangeBeforeNotStaged :
    validate none (.segment (bss 0x40_201F_B000 0x1000)) L = .error .bounds := by
  decide +kernel

/-- A segment step: a page beyond the entry on a page of the plan, check 8 before
9. -/
theorem truncatedBeforeOverlap :
    stage [TEXT] { TEXT with offset := 0x4000 } = .error .truncated := by
  decide +kernel

/-- A segment step: a page of a plan that is full, check 9 before 10. -/
theorem overlapBeforeCapacity :
    stage [TEXT] TEXT { L with imageSegments := 1 } = .error .overlap ∧
      stage EIGHT (EIGHT.getD 7 TEXT) = .error .overlap := by
  decide +kernel

/-- A segment step: an RW segment beyond both limits, check 10 before 11. -/
theorem capacityBeforePrivatePages :
    stage [TEXT] DATA { L with imageSegments := 1, imagePrivatePages := 2 } = .error .capacity := by
  decide +kernel

/-- A commit step: an entry that is not a multiple of 4 for a plan of none, check
1 before 2. -/
theorem commitAlignmentBeforeNotStaged :
    validate none (.commit 0x40_2000_0002) L = .error .entry := by
  decide +kernel

/-- A commit step: an entry in an RW segment whose pages, with those of the stack,
exceed the limit, check 3 before 4. -/
theorem commitEntryBeforePrivatePages :
    commit [TEXT, DATA] 0x40_2000_2000 { L with imagePrivatePages := 6 } = .error .entry := by
  decide +kernel

/-- The step `Limits`: a stack beyond the private pages and too few tables, check
3 before 4. -/
theorem limitsStackBeforeTables :
    check { BOOT with tables := 3 } { L with imagePrivatePages := 3 } =
      .error .invalidConfiguration := by
  decide +kernel

/-- The step `Limits`: too few tables and a root beyond its limit, check 4 before
5. -/
theorem limitsTablesBeforeRoot :
    check { BOOT with tables := 3, rootPrivatePages := 41 } L = .error .windowTables := by
  decide +kernel

/-- The step `Limits`: a root and a bundle beyond their limits, check 5 before
6. -/
theorem limitsRootBeforeBundle :
    check { BOOT with rootPrivatePages := 41, bundlePages := 1001 } L =
      .error .rootPrivatePages := by
  decide +kernel

/-! ## The two variants -/

/-- The variant that rejects every input is refuted: each step accepts one. -/
theorem validateNotAlwaysRejecting :
    (∃ p s l q, validate p (.segment s) l = .ok (.segment q)) ∧
      (∃ p e l n, validate p (.commit e) l = .ok (.commit n)) ∧
      ∃ p b l l', validate p (.limits b) l = .ok (.limits l') :=
  ⟨⟨_, _, _, _, segmentOk.1⟩, ⟨_, _, _, _, commitOk.1⟩, ⟨_, _, _, _, limitsOk.1⟩⟩

/-- The variant that accepts every input is refuted: each step refuses one. -/
theorem validateNotAlwaysSucceeding :
    (∃ p s l e, validate p (.segment s) l = .error e) ∧
      (∃ p a l e, validate p (.commit a) l = .error e) ∧
      ∃ p b l e, validate p (.limits b) l = .error e :=
  ⟨⟨_, _, _, _, segmentSizes.1⟩, ⟨_, _, _, _, commitAlignment.1⟩, ⟨_, _, _, _, limitsLength⟩⟩

/-! ## The pages of an image -/

/-- The pages from the one below `IMAGE_BASE`, number 0 here, to the one above the
window, number 513, of the plan of the three segments: the RW segment, pages 3
to 5, and the stack, pages 509 to 512, are writable; the RX segment, page 1, is
executable; the R segment, page 2, and the guard, page 508, are neither. An RWX
segment, which no step accepts, has a page that is both. -/
theorem pagesOfImage :
    ((List.range 514).filter fun n =>
        (image [TEXT, RODATA, DATA]).writablePage L (0x401_FFFF + n)) =
        [3, 4, 5, 509, 510, 511, 512] ∧
      ((List.range 514).filter fun n =>
        (image [TEXT, RODATA, DATA]).executablePage (0x401_FFFF + n)) = [1] ∧
      ((List.range 514).filter fun n => L.inGuard (0x1000 * (0x401_FFFF + n))) = [508] ∧
      (image [{ TEXT with flags := 7 }]).writablePage L 0x402_0000 = true ∧
      (image [{ TEXT with flags := 7 }]).executablePage 0x402_0000 = true := by
  decide +kernel

end Krepi.Spec.Loader.Witnesses

/-! ## The shared limits -/

namespace Krepi.Spec.Loader.TokenWitnesses

open Krepi.Spec.Loader.Witnesses (L BOOT)

attribute [local instance] Krepi.Spec.Loader.Witnesses.instDecidableEqExcept

/-- The boot CPU publishes the limits that the step `Limits` accepts: from the
state that the boot starts from, which has none, the limits `L`, and any that the
step accepts with any facts. -/
theorem bootPublishes :
    (Shared.boot .boot).limits = none ∧
      (Shared.boot .boot).publish .boot BOOT L = some (.ok ⟨some L⟩) ∧
      ∀ (b : Boot) (l l' : Limits), validate none (.limits b) l = .ok (.limits l') →
        (Shared.boot .boot).publish .boot b l = some (.ok ⟨some l'⟩) := by
  refine ⟨by decide +kernel, by decide +kernel, fun b l l' h => ?_⟩
  cases hs : limitsStep b l <;> simp_all [validate, Except.map, Shared.publish, Shared.boot]

/-- The limits are published once, and only when every check passes: once some are
published, no facts and no limits publish again; and a record of fewer than 92
bytes, too few tables, a root and a bundle beyond their limits, as any limits that
the step `Limits` refuses, give the error of the step, with no state, so the field
stays as it was. -/
theorem publishedOnce :
    (∀ (published l : Limits) (b : Boot),
        Shared.publish .boot ⟨some published⟩ b l = none) ∧
      (∀ (l : Limits) (b : Boot), b.recordBytes.toNat < 92 →
        (Shared.boot .boot).publish .boot b l = some (.error .invalidConfiguration)) ∧
      (Shared.boot .boot).publish .boot { BOOT with tables := 3 } L =
        some (.error .windowTables) ∧
      (Shared.boot .boot).publish .boot { BOOT with rootPrivatePages := 41 } L =
        some (.error .rootPrivatePages) ∧
      (Shared.boot .boot).publish .boot { BOOT with bundlePages := 1001 } L =
        some (.error .bundleLimits) ∧
      ∀ (b : Boot) (l : Limits) (e : Error), validate none (.limits b) l = .error e →
        (Shared.boot .boot).publish .boot b l = some (.error e) := by
  refine ⟨fun _ _ _ => rfl, fun l b h => ?_, by decide +kernel, by decide +kernel,
    by decide +kernel, fun b l e h => ?_⟩
  · simp [Shared.publish, Shared.boot, limitsStep, LOADING_PART_END, h, Except.map]
  · cases hs : limitsStep b l <;> simp_all [validate, Except.map, Shared.publish, Shared.boot]

end Krepi.Spec.Loader.TokenWitnesses
