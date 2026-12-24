module

public import Krepi.Spec.Loader.Validate

/-!
# Loader: specification tests

The specification tests of the requirements DISP-R09 to DISP-R12 of
`docs/domains/runtime-sdk/dispatch/requirements.md`, for each one that the
specification must accept, with the result that it must give, and one that it must
reject, with the errors that it must give. Each test is a proposition on concrete
values, and a theorem below `Krepi.Proofs.Loader.Stp` proves it. Each instantiates
the criterion of its requirement, the sentence that begins "The criterion:", or
words of the requirement itself, and its docstring quotes what it instantiates.
The tests of DISP-R01 to DISP-R08 are in `Krepi.SpecTests.Dispatch.Stp`.

The expected results are literals written from the requirements and the contract:
errors, private pages, and plans whose segments are those that the image holds
with the accepted one after them. None is computed by the specification. Each
input that a test rejects breaks one check, or checks that give one error, with
three exceptions: a range of addresses that overflows also lies outside the
window, and a size near $2^{64}$ is beyond the private pages too; a range of the
image that overflows also lies beyond the entry; and a plan without a segment has
no RX segment for a commit either. Most have their accepted neighbour, one byte,
one page or one unit away, in the test before it. The inputs that break two checks
with two errors for the sake of their order are in the test of DISP-R04.

The tests on random plans and on the records of the boards belong to the host tests,
and a creation that uses this component to the creation component; the docstrings
name them.
-/

@[expose] public section

namespace Krepi.SpecTests.Loader

open Krepi.Spec.Loader

/-! ## Values -/

/-- The limits: a window of 512 pages, 8 segments, 64 private pages and a stack of 4
pages; 40 private pages of the root, and 1,000 pages and 100 entries of the bundle.
The segment range is `[0x40_2000_0000, 0x40_201F_B000)`, the guard the page from its
end, and the stack `[0x40_201F_C000, 0x40_2020_0000)`. -/
def L : Limits := ⟨512, 8, 64, 4, 40, 1000, 100⟩

/-- The facts of a boot that meet the limits `L` exactly, with the 4 tables that a
window of 512 pages needs. -/
def BOOT : Boot := ⟨92, 4, 40, 1000, 100⟩

/-- The plan of an image whose entry in the bundle has 8,192 bytes, with the segments
`ss`. -/
def image (ss : List Segment) : Option Plan := some ⟨2, 0x8000, 8192, ss⟩

/-- The segments of an image: an RX segment of one page at the start of the window, an R
segment of the page after it, an RW segment of the 16 pages after that, without a byte of
the file, and a second RX segment of one page in the middle of the window. -/
def TEXT : Segment := ⟨4096, 4096, 0x40_2000_0000, 4096, 5⟩
@[inherit_doc TEXT] def RODATA : Segment := ⟨0, 4096, 0x40_2000_1000, 4096, 4⟩
@[inherit_doc TEXT] def DATA : Segment := ⟨0, 0, 0x40_2000_2000, 0x1_0000, 6⟩
@[inherit_doc TEXT] def MORE : Segment := { TEXT with address := 0x40_2010_0000 }

/-- An RW segment without a byte of the file: `m` bytes at `a`. -/
def bss (a m : UInt64) : Segment := ⟨0, 0, a, m, 6⟩

/-- Seven RW segments of one page each, from the start of the window. -/
def SEVEN : List Segment := [bss 0x40_2000_0000 4096, bss 0x40_2000_1000 4096,
  bss 0x40_2000_2000 4096, bss 0x40_2000_3000 4096, bss 0x40_2000_4000 4096,
  bss 0x40_2000_5000 4096, bss 0x40_2000_6000 4096]

/-- The plan that a creator holds after it has staged `ss`: that of each accepted
segment, and after a refused one the plan that it held. -/
def staged (p : Option Plan) (ss : List Segment) : Option Plan :=
  ss.foldl (fun p s => match validate p (.segment s) L with
    | .ok (.segment p') => some p'
    | _ => p) p

/-! ## DISP-R09: segments -/

/-- **DISP-R09, accepted.** Criterion: "segments at the edges of the segment range
accepted": an RX segment at the start and one that ends at the guard, and an R segment
of two pages. Each segment that keeps every rule by nothing to spare is accepted too:
the page after that of another segment and the page before it; the last page of the
bytes of the entry, one byte short of it, and an entry of 4,097 bytes whose segment
fills its second page; the eighth segment of 8 and the second of 2; and the 64th private
page, which the pages of an RX segment do not count towards. The result is the plan of
the image with the segments that it held, in their order, and the new one after them. -/
def SegmentsAccepted : Prop :=
  (∀ r ∈ ([([], TEXT, L), ([], ⟨4096, 4096, 0x40_201F_A000, 4096, 5⟩, L),
        ([], ⟨0, 8192, 0x40_2000_0000, 8192, 4⟩, L), ([TEXT], RODATA, L), ([RODATA], TEXT, L),
        ([TEXT], bss 0x40_2000_1000 4096, L), ([], ⟨4096, 4095, 0x40_2000_0000, 8192, 6⟩, L),
        (SEVEN, bss 0x40_2000_7000 4096, L), ([TEXT], RODATA, { L with imageSegments := 2 }),
        ([TEXT, bss 0x40_2000_1000 0x3_F000], bss 0x40_2010_0000 4096, L)] :
        List (List Segment × Segment × Limits)),
      validate (image r.1) (.segment r.2.1) r.2.2 =
        .ok (.segment ⟨2, 0x8000, 8192, r.1 ++ [r.2.1]⟩)) ∧
    validate (some ⟨2, 0x8000, 4097, []⟩) (.segment ⟨0, 8192, 0x40_2000_0000, 8192, 4⟩) L =
      .ok (.segment ⟨2, 0x8000, 4097, [⟨0, 8192, 0x40_2000_0000, 8192, 4⟩]⟩)

/-- **DISP-R09, rejected.** Criterion: "each refusal of the contract through a segment that
breaks only its rule", in the order of the checks: the sizes; an address, an offset and a
size that are not multiples of 4,096; an address and an offset whose sum with the size is
$2^{64}$, and an address whose sum is beyond it; the flags other than 4, 5 and 6, also with
a bit above bit 31; an R and an RX segment with a byte less of the file; "and one page
beyond refused", below and above the segment range; a plan of none; one byte and one page
beyond the entry; a page shared with another segment, its first or its last page, all of
its pages and one within it; the ninth segment of 8, also when the limit is 9, and the
third of 2; and the 65th private page. They hold the refusals that the creation contract
gives for `as-16` of the address-space contract: a segment without a page, one that is not
aligned and those whose additions overflow. "With the plan unchanged after it": the plan
after some of these segments and one that is accepted holds the latter alone after those
that it held. -/
def SegmentsRejected : Prop :=
  (∀ r ∈ ([([], bss 0x40_2000_0000 0, L, .bounds),
        ([], ⟨0, 4097, 0x40_2000_0000, 4096, 6⟩, L, .bounds),
        ([], { TEXT with address := 0x40_2000_0001 }, L, .alignment),
        ([], { TEXT with address := 0x40_2000_0800 }, L, .alignment),
        ([], { TEXT with offset := 1 }, L, .alignment),
        ([], bss 0x40_2000_0000 4095, L, .alignment), ([], bss 0x40_2000_0000 4097, L, .alignment),
        ([], { TEXT with address := 0xFFFF_FFFF_FFFF_F000 }, L, .overflow),
        ([], { TEXT with offset := 0xFFFF_FFFF_FFFF_F000 }, L, .overflow),
        ([], bss 0x40_2000_0000 0xFFFF_FFFF_FFFF_F000, L, .overflow),
        ([], { TEXT with fileBytes := 4095 }, L, .bounds),
        ([], { RODATA with fileBytes := 4095 }, L, .bounds),
        ([], { TEXT with address := 0x40_1FFF_F000 }, L, .bounds),
        ([], { TEXT with address := 0x40_201F_B000 }, L, .bounds),
        ([], bss 0x40_201F_A000 8192, L, .bounds),
        ([], { TEXT with offset := 8192 }, L, .truncated),
        ([], ⟨4096, 4097, 0x40_2000_0000, 8192, 6⟩, L, .truncated),
        ([DATA], bss 0x40_2000_1000 8192, L, .overlap),
        ([DATA], bss 0x40_2001_1000 8192, L, .overlap),
        ([TEXT, DATA], bss 0x40_2000_1000 0x1_2000, L, .overlap),
        ([TEXT, DATA], bss 0x40_2000_5000 4096, L, .overlap), ([TEXT, DATA], TEXT, L, .overlap),
        (SEVEN ++ [bss 0x40_2000_7000 4096], MORE, L, .capacity),
        (SEVEN ++ [bss 0x40_2000_7000 4096], MORE, { L with imageSegments := 9 }, .capacity),
        ([TEXT, RODATA], MORE, { L with imageSegments := 2 }, .capacity),
        ([TEXT, bss 0x40_2000_1000 0x4_0000], bss 0x40_2010_0000 4096, L, .privatePages),
        ([], bss 0x40_2000_0000 0x4_1000, L, .privatePages)] :
        List (List Segment × Segment × Limits × Error)),
      validate (image r.1) (.segment r.2.1) r.2.2.1 = .error r.2.2.2) ∧
    (∀ x ∈ [0, 1, 2, 3, 7, 8, 0x1_0000_0005],
      validate (image []) (.segment { TEXT with flags := x }) L = .error .permissions) ∧
    validate none (.segment TEXT) L = .error .notStaged ∧
    staged (image [TEXT]) [TEXT, { RODATA with flags := 7 }, { RODATA with offset := 8192 },
        bss 0x40_2000_1000 0x4_1000, bss 0x40_201F_B000 4096, RODATA] =
      some ⟨2, 0x8000, 8192, [TEXT, RODATA]⟩

/-! ## DISP-R10: the commit and W^X -/

/-- **DISP-R10, accepted.** Requirement: a commit is accepted "when its entry is a
multiple of 4 and lies in an RX segment", at its first and at its last instruction and in
the second RX segment of a plan, and "its private pages … are within the limit": the 16
pages of the RW segment and the 4 of the stack, with a limit of 20, those of the stack
alone, and 17 with a stack of one page. Criterion: no accepted plan "holds a page that
would be mapped writable and executable": of the plan of three segments and the pages 0 to
513 around the window, the page 0 being the one below it, the writable are those of the RW
segment, 3 to 18, and of the stack, 509 to 512, and the executable the page 1 of the RX
segment. The property `NoWritableExecutablePage` states it of every reachable plan, and a
property test of the host of random ones. -/
def CommitsAccepted : Prop :=
  (∀ entry ∈ [0x40_2000_0000, 0x40_2000_0004, 0x40_2000_0FFC, 0x40_2010_0000],
      validate (image [RODATA, TEXT, DATA, MORE]) (.commit entry)
        { L with imagePrivatePages := 20 } = .ok (.commit 20)) ∧
    validate (image [TEXT]) (.commit 0x40_2000_0000) L = .ok (.commit 4) ∧
    validate (image [TEXT, DATA]) (.commit 0x40_2000_0000) { L with imageStackPages := 1 } =
      .ok (.commit 17) ∧
    staged (some (.new 2 0x8000 8192)) [TEXT, RODATA, DATA] =
      some ⟨2, 0x8000, 8192, [TEXT, RODATA, DATA]⟩ ∧
    ((List.range 514).filter fun n =>
        (Plan.mk 2 0x8000 8192 [TEXT, RODATA, DATA]).writablePage L (0x401_FFFF + n)) =
      [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 509, 510, 511, 512] ∧
    ((List.range 514).filter fun n =>
        (Plan.mk 2 0x8000 8192 [TEXT, RODATA, DATA]).executablePage (0x401_FFFF + n)) = [1]

/-- **DISP-R10, rejected.** Criterion: "a commit with an entry in an R or RW segment,
outside every segment or not a multiple of 4, and one without a segment, are refused":
the addresses 1 to 3 bytes after an instruction; one in each of the two segments; the
first address after the RX segment of a plan that holds it alone, the page below the
window, the guard, the top of the window, 0 and $2^{64} - 4$; a plan without a segment
and a plan of none. "A commit of private pages one page beyond the limit is refused": 20
with a limit of 19. "Only R, RX and RW segments are accepted": a segment that is
writable and executable is refused with and without the bit of R, so no plan holds a
page of it. -/
def CommitsRejected : Prop :=
  (∀ entry ∈ [0x40_2000_0001, 0x40_2000_0002, 0x40_2000_0003, 0x40_2000_1000, 0x40_2000_2000],
      validate (image [TEXT, RODATA, DATA]) (.commit entry) L = .error .entry) ∧
    (∀ entry ∈ [0x40_2000_1000, 0x40_1FFF_F000, 0x40_201F_B000, 0x40_2020_0000, 0,
        0xFFFF_FFFF_FFFF_FFFC],
      validate (image [TEXT]) (.commit entry) L = .error .entry) ∧
    validate (image []) (.commit 0x40_2000_0000) L = .error .capacity ∧
    validate none (.commit 0x40_2000_0000) L = .error .notStaged ∧
    validate (image [TEXT, DATA]) (.commit 0x40_2000_0000) { L with imagePrivatePages := 19 } =
      .error .privatePages ∧
    ∀ x ∈ [3, 7],
      validate (image []) (.segment { TEXT with flags := x }) L = .error .permissions

/-! ## DISP-R11: the image window -/

/-- **DISP-R11, accepted.** Criterion: "a segment at `IMAGE_BASE` and one that ends at the
guard are accepted", and so is one that fills the segment range, of 507 pages; in the
smallest window for a stack of 4 pages, of 6 pages, one of one page; and in the largest
window, one that ends at its guard. "The initial stack pointer of a child is the top of
its window", for each of three windows; that of the limits `L` has the four pages below it
as its stack and the page below them as the guard, the bytes at both ends of each and
beside them say; "and the constants keep their relations with the boot ranges and the VM
window": the window starts where the 130,560 pages of the bundle window from
`0x40_0020_0000` end, and the largest ends where the VM window starts, at
`0x40_4000_0000`. The relations with the constants of the other components are a test of
the host. -/
def WindowsAccepted : Prop :=
  (∀ r ∈ ([(bss 0x40_2000_0000 4096, L), (bss 0x40_201F_A000 4096, L),
        (bss 0x40_2000_0000 0x1F_B000, { L with imagePrivatePages := 507 }),
        (bss 0x40_2000_0000 4096, { L with imageWindowPages := 6 }),
        (bss 0x40_3FFF_A000 4096, { L with imageWindowPages := 131072 })] :
        List (Segment × Limits)),
      validate (image []) (.segment r.1) r.2 = .ok (.segment ⟨2, 0x8000, 8192, [r.1]⟩)) ∧
    [6, 512, 131072].map (fun w => { L with imageWindowPages := w }.top) =
      [0x40_2000_6000, 0x40_2020_0000, 0x40_4000_0000] ∧
    [0x40_201F_AFFF, 0x40_201F_B000, 0x40_201F_BFFF, 0x40_201F_C000, 0x40_201F_FFFF,
        0x40_2020_0000].map (fun a => (L.inGuard a, L.inStack a)) =
      [(false, false), (true, false), (true, false), (false, true), (false, true),
        (false, false)] ∧
    IMAGE_BASE = 0x40_2000_0000 ∧ IMAGE_END = 0x40_4000_0000 ∧
    0x40_0020_0000 + 4096 * MAX_BUNDLE_PAGES = IMAGE_BASE ∧
    IMAGE_BASE + 4096 * MAX_WINDOW_PAGES = IMAGE_END

/-- **DISP-R11, rejected.** Criterion: "segments below `IMAGE_BASE`, on the guard and in
the stack are refused": the page below the window, alone and with the first page of the
window; the guard, alone and with the page below it; the first and the last page of the
stack; the page above the window; and the page below the start of the VM window, when
the window is the largest. With a window of 5 pages for a stack of 4, or a stack beyond
the window, no page is left to a segment. -/
def WindowsRejected : Prop :=
  ∀ r ∈ ([(bss 0x40_1FFF_F000 4096, L), (bss 0x40_1FFF_F000 8192, L),
      (bss 0x40_201F_B000 4096, L), (bss 0x40_201F_A000 8192, L), (bss 0x40_201F_C000 4096, L),
      (bss 0x40_201F_F000 4096, L), (bss 0x40_2020_0000 4096, L),
      (bss 0x40_3FFF_F000 4096, { L with imageWindowPages := 131072 }),
      (bss 0x40_2000_0000 4096, { L with imageWindowPages := 5 }),
      (bss 0x40_2000_0000 4096, { L with imageStackPages := 0xFFFF_FFFF })] :
      List (Segment × Limits)),
    validate (image []) (.segment r.1) r.2 = .error .bounds

/-! ## DISP-R12: the loading configuration -/

/-- **DISP-R12, accepted.** Criterion: "the largest window that the tables admit is
accepted", 9,728, 9,216 and 5,632 pages with 22, 21 and 14 tables; a record whose values
the boot meets exactly, of 92 bytes and longer; the smallest value of each field and the
largest, the root's limit the largest of its width. The plan plays no part. The result is
the seven values as the record gives them. "The default record of each board passes" is a
test of the host, which reads the records of the boards. -/
def LimitsAccepted : Prop :=
  ∀ r ∈ ([({ BOOT with tables := 22 }, { L with imageWindowPages := 9728 }),
      ({ BOOT with tables := 21 }, { L with imageWindowPages := 9216 }),
      ({ BOOT with tables := 14 }, { L with imageWindowPages := 5632 }), (BOOT, L),
      ({ BOOT with recordBytes := 4096 }, L), (⟨92, 4, 1, 1, 1⟩, ⟨3, 1, 1, 1, 1, 1, 1⟩),
      (⟨92, 259, 0xFFFF_FFFF, 130560, 130560⟩,
        ⟨131072, 8, 131072, 131070, 0xFFFF_FFFF, 130560, 130560⟩)] : List (Boot × Limits)),
    ∀ plan ∈ [none, image [TEXT]], validate plan (.limits r.1) r.2 = .ok (.limits r.2)

/-- **DISP-R12, rejected.** Criterion: "a record that breaks each check stops the boot
with its error": a record that ends before its loading part or within it; each field 0;
each field but the root's limit one above its hard limit; a stack that leaves no page to
the segments beside its guard, and one beyond the private pages; a root, a bundle and a
directory one above their limits; "and one page more refused", than the largest window
that the 22, 21 and 14 tables admit. "And a change of the values of a record changes
neither the checks nor the bounds of the code": the hard limits hold when the facts of the
boot meet the record. -/
def LimitsRejected : Prop :=
  ∀ r ∈ ([({ BOOT with recordBytes := 91 }, L, .invalidConfiguration),
      ({ BOOT with recordBytes := 64 }, L, .invalidConfiguration),
      ({ BOOT with recordBytes := 0 }, L, .invalidConfiguration),
      (BOOT, { L with imageWindowPages := 0 }, .invalidConfiguration),
      (BOOT, { L with imageSegments := 0 }, .invalidConfiguration),
      (BOOT, { L with imagePrivatePages := 0 }, .invalidConfiguration),
      (BOOT, { L with imageStackPages := 0 }, .invalidConfiguration),
      (⟨92, 4, 0, 0, 0⟩, { L with rootPrivatePages := 0 }, .invalidConfiguration),
      (⟨92, 4, 0, 0, 0⟩, { L with bundlePages := 0 }, .invalidConfiguration),
      (⟨92, 4, 0, 0, 0⟩, { L with bundleEntries := 0 }, .invalidConfiguration),
      ({ BOOT with tables := 260 }, { L with imageWindowPages := 131073 }, .invalidConfiguration),
      (BOOT, { L with imageSegments := 9 }, .invalidConfiguration),
      (BOOT, { L with imagePrivatePages := 131073 }, .invalidConfiguration),
      (BOOT, { L with imageStackPages := 131073 }, .invalidConfiguration),
      (BOOT, { L with bundlePages := 130561 }, .invalidConfiguration),
      (BOOT, { L with bundleEntries := 130561 }, .invalidConfiguration),
      (BOOT, { L with imageWindowPages := 5 }, .invalidConfiguration),
      (BOOT, { L with imagePrivatePages := 3 }, .invalidConfiguration),
      ({ BOOT with tables := 22 }, { L with imageWindowPages := 9729 }, .windowTables),
      ({ BOOT with tables := 21 }, { L with imageWindowPages := 9217 }, .windowTables),
      ({ BOOT with tables := 14 }, { L with imageWindowPages := 5633 }, .windowTables),
      ({ BOOT with rootPrivatePages := 41 }, L, .rootPrivatePages),
      ({ BOOT with bundlePages := 1001 }, L, .bundleLimits),
      ({ BOOT with bundleEntries := 101 }, L, .bundleLimits)] : List (Boot × Limits × Error)),
    validate none (.limits r.1) r.2.1 = .error r.2.2

end Krepi.SpecTests.Loader
