module

public import Krepi.SpecTests.Vm.Builder

/-!
# VM: specification tests

The specification tests of the requirements VM-R01 to VM-R10 of
`docs/domains/memory/vm/requirements.md`, for each what the specification must accept, with the
result that it must give, and what it must reject, with the error that it must give. Each test is a
closed proposition on concrete values, which a theorem below `Krepi.Proofs.Vm.Stp` proves. Each
instantiates the criterion of its requirement, the sentence that begins "The criterion:", or a rule
of the requirement that the docstring names, and its docstring quotes the words that it
instantiates. The parts of the criteria that need the execution of a plan, an access at EL0, the
records of the boards or a property test belong to the host tests and the QEMU tests of the
contract.

The expected results are literals written from the requirements and the contract: addresses, frames,
plans, rows, usages, bytes and errors. None is computed by the specification. The states are those
of `Krepi.SpecTests.Vm.Builder`, made by the entries and the steps of other components from the
state before the boot. The VM window starts at 0x4040000000, page 0x4040000, and a page has 0x1000
bytes; `toEnd` acknowledges the plans of a call up to `Again` or its result, and `ended` is the
state that it leaves.

A refused call gives an error and neither a state nor a plan, by the type of the entries, so the
parts of the criteria that a refused call changes nothing need no comparison of states here.
-/

@[expose] public section

namespace Krepi.SpecTests.Vm

open Krepi.Spec.Vm
open Krepi.Spec.Vm.Witnesses
open Krepi.Spec.Objects (ItemQuota)

/-- What a run leaves of the process P and of the pool, for a comparison with literals: the plans
and what ends the run; the region table, the leaves and the tables; the quota of committed pages;
the pool; and the bytes of the frames. -/
structure Left where
  plans : List Plan
  last : Step
  space : Space
  quota : ItemQuota
  pool : Pool
  contents : List Nat
  deriving DecidableEq

@[inherit_doc Left] def left (r : Except Error (List Plan × Step × State)) : Except Error Left :=
  r.map fun (plans, last, s) =>
    ⟨plans, last, s.spaceAt 0, (s.recordAt 0).get .committedPages, s.pool, s.contents⟩

/-- The plans of a run and what ends it. -/
def ran (r : Except Error (List Plan × Step × State)) : Except Error (List Plan × Step) :=
  r.map fun (plans, last, _) => (plans, last)

/-! ## VM-R01: the window and its regions -/

/-- A region of P of 2 pages at the start of the window and one of 4 pages from its page 5 on, with
4 rows in the region table. -/
def GAPS : State :=
  reserved (reserved (start 9 4 9 9) 0x4040000000 2) 0x4040005000 4

/-- **VM-R01, accepted.** Criterion: "reserves at the edges of the window", here of its last page;
"a reserve at 0 in a window with gaps", here with the pages 0 to 1 and 5 to 8 of the window in
regions: 3 pages fit into the gap and start at page 2, while 4 pages, one too many for it, start
after the last region, at page 9; and "a region table filled to its last row", here the fourth. Each
adds the region asked for, live and without a committed page, in address order, and changes nothing
else.
Feature: `krepi.kernel.private-memory`. -/
def RegionsAccepted : Prop :=
  GAPS.spaceAt 0 =
      ⟨⟨[⟨0x4040000000, 2, 0, .live⟩, ⟨0x4040005000, 4, 0, .live⟩], [], none⟩, [], 1, false, 0, 0⟩ ∧
    GAPS.reserve P 0 3 false =
      .ok (withSpace GAPS ⟨⟨[⟨0x4040000000, 2, 0, .live⟩, ⟨0x4040002000, 3, 0, .live⟩,
        ⟨0x4040005000, 4, 0, .live⟩], [], none⟩, [], 1, false, 0, 0⟩, 0x4040002000) ∧
    GAPS.reserve P 0 4 false =
      .ok (withSpace GAPS ⟨⟨[⟨0x4040000000, 2, 0, .live⟩, ⟨0x4040005000, 4, 0, .live⟩,
        ⟨0x4040009000, 4, 0, .live⟩], [], none⟩, [], 1, false, 0, 0⟩, 0x4040009000) ∧
    (reserved GAPS 0 3).reserve P 0x407FFFF000 1 false =
      .ok (withSpace GAPS ⟨⟨[⟨0x4040000000, 2, 0, .live⟩, ⟨0x4040002000, 3, 0, .live⟩,
        ⟨0x4040005000, 4, 0, .live⟩, ⟨0x407FFFF000, 1, 0, .live⟩], [], none⟩, [], 1, false, 0, 0⟩,
        0x407FFFF000)

/-- A region of P of 65 pages whose last page alone is committed, on frame 0, after the first step
of its release: pending, with no plan in flight. -/
def SWEPT : State :=
  post ((committed (reserved (start 9 2 9 9) 0x4040000000 65) 0x4040040000 1).release P
    0x4040000000 false)

/-- **VM-R01, rejected.** Criterion: reserves "one page beyond" the edges of the window, here of 2
pages from its last page and of the page before its start; "overlapping reserves", here one that
meets a region in one page, whose release is pending; and a region table filled "one beyond" its
last row, here with 2 rows.
Feature: `krepi.kernel.private-memory`. -/
def RegionsRejected : Prop :=
  (start 9 2 9 9).reserve P 0x407FFFF000 2 false = .error .window ∧
    (start 9 2 9 9).reserve P 0x403FFFF000 1 false = .error .window ∧
    (SWEPT.spaceAt 0).head = ⟨[⟨0x4040000000, 65, 1, .pending 64⟩], [0], none⟩ ∧
    SWEPT.reserve P 0x4040040000 2 false = .error .overlap ∧
    (reserved (reserved (start 9 2 9 9) 0x4040000000 1) 0x4040001000 1).reserve P 0x4040002000 1
      false = .error .regionTableFull

/-! ## VM-R02: commit gives zero pages -/

/-- The run of a commit of the pages 511 and 512 of the window, on the two sides of a 2 MiB
boundary, by a process without a table of the window. -/
def ACROSS : Except Error (List Plan × Step × State) :=
  toEnd P 2 ((reserved (start 9 2 9 9) 0x40401FF000 2).commit P 0x40401FF000 2 false)

/-- **VM-R02, accepted.** Criterion: "a committed page reads zero and takes a write", here two pages
on the two sides of a 2 MiB boundary. The commit gives one map plan for each page, writable and not
executable, to the two lowest frames of a new pool, and then `ok`; the frames read 0; the VM head
records the slots 0 and 1; and 3 tables more are in use, the level 2 table of the window and the
level 3 table of each slot. A store to the second page then writes its frame alone. And "a commit of
512 pages succeeds": it gives the map of its first page to the lowest frame, takes 512 of 513 frames
and charges 512 pages.
Feature: `krepi.kernel.private-memory`. -/
def CommitsAccepted : Prop :=
  left ACROSS =
      .ok ⟨[.map 0x40401FF000 0 .userReadWrite, .map 0x4040200000 1 .userReadWrite], .done,
        ⟨⟨[⟨0x40401FF000, 2, 2, .live⟩], [0, 1], none⟩,
          [⟨0x4040200, 1, .userReadWrite⟩, ⟨0x40401FF, 0, .userReadWrite⟩], 4, false, 0, 0⟩,
        ⟨9, 2, 0⟩,
        ⟨0x100000, 9, [2, 3, 4, 5, 6, 7, 8], [[⟨1, .committed⟩, ⟨0, .committed⟩], [], []]⟩,
        [0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ∧
    (stepped (ended ACROSS) (.write P 0x4040200 0xa5)).contents = [0, 0xa5, 0, 0, 0, 0, 0, 0, 0] ∧
    ((reserved (start 513 2 513 513) 0x4040000000 512).commit P 0x4040000000 512 false).map
        (fun (s, step) => (step, s.pool.stack, (s.recordAt 0).get .committedPages)) =
      .ok (.plan (.map 0x4040000000 0 .userReadWrite), [512], ⟨513, 512, 0⟩)

/-- **VM-R02, rejected.** Criterion: "one of 513 is refused", here in a region of 1024 pages, with
`Length`. And the rule of the requirement that a commit "refuses and changes nothing" when it does
not map "every page of its range", here of 3 pages of which the last alone is committed: it is
`AlreadyCommitted`, and no plan maps the first two.
Feature: `krepi.kernel.private-memory`. -/
def CommitsRejected : Prop :=
  (reserved (start 9 2 9 9) 0x4040000000 1024).commit P 0x4040000000 513 false = .error .length ∧
    (committed (reserved (start 9 2 9 9) 0x4040000000 3) 0x4040002000 1).commit P 0x4040000000 3
      false = .error .alreadyCommitted

/-! ## VM-R03: limits of commits -/

/-- A commit of the first 3 pages of a region of 1024 by P in the state `s`, and then one of page
512, the first of the next 2 MiB slot: what ends the first and the quota of committed pages after
it, and what the second gives. -/
def toBound (s : State) : Except Error (Step × ItemQuota × Except Error Step) :=
  (toEnd P 3 ((reserved s 0x4040000000 1024).commit P 0x4040000000 3 false)).map
    fun (_, last, s) =>
      (last, (s.recordAt 0).get .committedPages, (s.commit P 0x4040200000 1 false).map (·.2))

/-- **VM-R03, accepted.** Criterion: "commits at each limit succeed and one page beyond each is
refused with its error": a commit of 3 pages with a limit of 3 pages, with a cap of 3, with 2 free
tables, which are the two that it needs, and with 3 free frames, each of the four with room by the
other three; and then of one page more, `QuotaExceeded`, `CommitLimit`, `OutOfTables` and
`OutOfPages`. And the rule of the requirement on where the limits come from, here with a capacity
record of 8 pages for the root and a cap of 7: the `Config` has both; P, created with a share of 3,
has the limit 3; and the root has the 2 that the shares of P and Q leave it.
Feature: `krepi.kernel.private-memory`. -/
def LimitsAccepted : Prop :=
  [start 9 2 9 3, start 9 2 3 9, stepped (start 9 2 9 9) (.tables P 29), start 3 2 9 9].map
      toBound =
    [.ok (.done, ⟨3, 3, 0⟩, .error .quotaExceeded), .ok (.done, ⟨9, 3, 0⟩, .error .commitLimit),
      .ok (.done, ⟨9, 3, 0⟩, .error .outOfTables), .ok (.done, ⟨9, 3, 0⟩, .error .outOfPages)] ∧
    ((start 9 2 7 3).config.rootVmPages, (start 9 2 7 3).config.vmPageCap) = (8, 7) ∧
    [0, 2].map (fun i => ((start 9 2 7 3).recordAt i).get .committedPages) =
      [⟨3, 0, 0⟩, ⟨2, 0, 0⟩]

/-- **VM-R03, rejected.** Criterion: "a commit that breaks two limits gets the error of the
earlier", here of 3 pages: beyond a limit and a cap of 2, `QuotaExceeded`; beyond a cap of 2 with
one free table where it needs two, `CommitLimit`; and with one free table and 2 free frames,
`OutOfTables`.
Feature: `krepi.kernel.private-memory`. -/
def LimitsRejected : Prop :=
  (reserved (start 9 2 2 2) 0x4040000000 3).commit P 0x4040000000 3 false =
      .error .quotaExceeded ∧
    (reserved (stepped (start 9 2 2 9) (.tables P 30)) 0x4040000000 3).commit P 0x4040000000 3
      false = .error .commitLimit ∧
    (reserved (stepped (start 2 2 9 9) (.tables P 30)) 0x4040000000 3).commit P 0x4040000000 3
      false = .error .outOfTables

/-! ## VM-R04: decommit -/

/-- A region of P of 3 pages, committed on the frames 0, 1 and 2, whose page 1 holds bytes. -/
def THREE_FULL : State :=
  stepped (committed (reserved (start 9 2 9 9) 0x4040000000 3) 0x4040000000 3)
    (.write P 0x4040001 0xa5)

/-- The run of the decommit of its page 1. -/
def MIDDLE_OUT : Except Error (List Plan × Step × State) :=
  toEnd P 2 (THREE_FULL.decommit P 0x4040001000 1 false)

/-- **VM-R04, accepted.** Criterion: "after a decommit, the frames are in the pool and read zero,
the usage is lower by the pages, the range can be committed again, and the plans come in the order
unmap, zero, return for each page", here of the middle one of 3 pages, whose frame held bytes. The
frame is on top of the free stack; the region stays, with the count 2 and its other two pages; a
store to the page is not possible; and the next commit of the page takes the same frame, which
reads 0.
Feature: `krepi.kernel.private-memory`. -/
def DecommitsAccepted : Prop :=
  THREE_FULL.contents = [0, 0xa5, 0, 0, 0, 0, 0, 0, 0] ∧
    left MIDDLE_OUT =
      .ok ⟨[.unmap 0x4040001000, .zero 1], .done,
        ⟨⟨[⟨0x4040000000, 3, 2, .live⟩], [0], none⟩,
          [⟨0x4040002, 2, .userReadWrite⟩, ⟨0x4040000, 0, .userReadWrite⟩], 3, false, 0, 0⟩,
        ⟨9, 2, 0⟩,
        ⟨0x100000, 9, [1, 3, 4, 5, 6, 7, 8], [[⟨2, .committed⟩, ⟨0, .committed⟩], [], []]⟩,
        [0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ∧
    (ended MIDDLE_OUT).other (.write P 0x4040001 0xa5) = none ∧
    (toEnd P 1 ((ended MIDDLE_OUT).commit P 0x4040001000 1 false)).map
        (fun (plans, last, s) => (plans, last, s.contentAt 1)) =
      .ok ([.map 0x4040001000 1 .userReadWrite], .done, 0)

/-- **VM-R04, rejected.** The rule of the requirement that `decommit` returns the frames "of
committed pages of one region": of 3 pages of which the last alone is not committed it is
`NotCommitted`, so that no plan unmaps the first two, and so is a second decommit of a page; and of
one page more than the region has it is `RegionBounds`.
Feature: `krepi.kernel.private-memory`. -/
def DecommitsRejected : Prop :=
  (committed (reserved (start 9 2 9 9) 0x4040000000 3) 0x4040000000 2).decommit P 0x4040000000 3
      false = .error .notCommitted ∧
    (ended MIDDLE_OUT).decommit P 0x4040001000 1 false = .error .notCommitted ∧
    THREE_FULL.decommit P 0x4040000000 4 false = .error .regionBounds

/-! ## VM-R05: protection and W^X -/

/-- A region of P of 2 committed pages, the first read-write on frame 0 and the second read-only on
frame 1. -/
def MIXED : State :=
  ended (toEnd P 2 ((committed (reserved (start 9 2 9 9) 0x4040000000 2) 0x4040000000 2).mprotect P
    0x4040001000 1 1 false))

/-- The run of an `mprotect` of both pages to read-only. -/
def ALL_READ_ONLY : Except Error (List Plan × Step × State) :=
  toEnd P 2 (MIXED.mprotect P 0x4040000000 2 1 false)

/-- **VM-R05, accepted.** Criterion: "a write to a page made read-only takes a permission fault and
a write after it is made read-write again succeeds", here as whether a store is a step of the
state. An `mprotect` of a read-write page and a read-only one to read-only gives two plans, both for
the first page, the unmap and the map of the same frame; both pages keep their frames, and the
usage, the count and the pool stay. A store to the first page is then not possible, and it is once
an `mprotect` has made the page read-write again.
Feature: `krepi.kernel.private-memory`. -/
def ProtectionsAccepted : Prop :=
  (MIXED.spaceAt 0).leaves = [⟨0x4040001, 1, .userReadOnly⟩, ⟨0x4040000, 0, .userReadWrite⟩] ∧
    left ALL_READ_ONLY =
      .ok ⟨[.unmap 0x4040000000, .map 0x4040000000 0 .userReadOnly], .done,
        ⟨⟨[⟨0x4040000000, 2, 2, .live⟩], [0], none⟩,
          [⟨0x4040000, 0, .userReadOnly⟩, ⟨0x4040001, 1, .userReadOnly⟩], 3, false, 0, 0⟩,
        ⟨9, 2, 0⟩,
        ⟨0x100000, 9, [2, 3, 4, 5, 6, 7, 8], [[⟨1, .committed⟩, ⟨0, .committed⟩], [], []]⟩,
        [0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ∧
    (ended ALL_READ_ONLY).other (.write P 0x4040000 0xa5) = none ∧
    (stepped (ended (toEnd P 2 ((ended ALL_READ_ONLY).mprotect P 0x4040000000 1 3 false)))
      (.write P 0x4040000 0xa5)).contents = [0xa5, 0, 0, 0, 0, 0, 0, 0, 0]

/-- **VM-R05, rejected.** Criterion: "the execute bit is refused", here with `ExecuteDenied` also in
a region whose release is pending, where an `mprotect` to read-only is `Pending`: the place of
rights is before that of the object state. A protection of a bit above the three is `Protection`,
and so is one that writes and executes without the read bit.
Feature: `krepi.kernel.private-memory`. -/
def ProtectionsRejected : Prop :=
  SWEPT.mprotect P 0x4040040000 1 5 false = .error .executeDenied ∧
    SWEPT.mprotect P 0x4040040000 1 7 false = .error .executeDenied ∧
    SWEPT.mprotect P 0x4040040000 1 1 false = .error .pending ∧
    SWEPT.mprotect P 0x4040040000 1 8 false = .error .protection ∧
    SWEPT.mprotect P 0x4040040000 1 6 false = .error .protection ∧
    MIXED.mprotect P 0x4040000000 2 5 false = .error .executeDenied

/-! ## VM-R06: two-phase release -/

/-- A region of P of 65 pages, committed on the 65 frames of the pool, whose page 3 holds bytes. -/
def SIXTY_FIVE : State :=
  stepped (committed (reserved (start 65 2 65 65) 0x4040000000 65) 0x4040000000 65)
    (.write P 0x4040003 0xa5)

/-- The runs of the first and of the second call of its release. -/
def FIRST_CALL : Except Error (List Plan × Step × State) :=
  toEnd P 128 (SIXTY_FIVE.release P 0x4040000000 false)
@[inherit_doc FIRST_CALL] def SECOND_CALL : Except Error (List Plan × Step × State) :=
  toEnd P 2 ((ended FIRST_CALL).release P 0x4040000000 false)

/-- **VM-R06, accepted.** Criterion: "a release of a region larger than one step that is preempted
at each step and executed again completes", here of 65 committed pages by two calls. The first gives
the unmap and the zero plan of each of the first 64 pages in address order and then `Again`, with
the region pending at the progress 64 and one page in its count and in the usage; the second those
of the last page and then `ok`, with no region and no page charged. Each frame goes on top of the
free stack, and all read 0. The slot and the tables of the window stay.
Feature: `krepi.kernel.private-memory`. -/
def ReleasesAccepted : Prop :=
  left FIRST_CALL =
      .ok ⟨(List.range 64).flatMap
          (fun k => [Plan.unmap (0x4040000000 + 0x1000 * k), Plan.zero k]), .again,
        ⟨⟨[⟨0x4040000000, 65, 1, .pending 64⟩], [0], none⟩, [⟨0x4040040, 64, .userReadWrite⟩],
          3, false, 0, 0⟩,
        ⟨65, 1, 0⟩, ⟨0x100000, 65, (List.range 64).reverse, [[⟨64, .committed⟩], [], []]⟩,
        List.replicate 65 0⟩ ∧
    left SECOND_CALL =
      .ok ⟨[.unmap 0x4040040000, .zero 64], .done, ⟨⟨[], [0], none⟩, [], 3, false, 0, 0⟩,
        ⟨65, 0, 0⟩, ⟨0x100000, 65, 64 :: (List.range 64).reverse, [[], [], []]⟩,
        List.replicate 65 0⟩

/-- `SWEPT` in the second step of the release, with the unmap of its page 64 acknowledged and the
zero plan of frame 0 held. -/
def HOLDING : State := acknowledged (post (SWEPT.release P 0x4040000000 false)) 1

/-- **VM-R06, rejected.** Criterion: "a `commit`, a `decommit` and an `mprotect` in the region
between the steps are `Pending`, and a `reserve` that meets it is `Overlap`"; "and while a host test
holds a plan without its acknowledgement, the frame of the page is off the pool and its page in the
usage of the caller", here the zero plan, when no page maps the frame any more; and, by the rule of
the requirement, that `reserve` and a further `release` are then `InvalidState`. The acknowledgement
returns the frame and the page together and completes the release.
Feature: `krepi.kernel.private-memory`. -/
def ReleasesRejected : Prop :=
  SWEPT.commit P 0x4040000000 1 false = .error .pending ∧
    SWEPT.decommit P 0x4040040000 1 false = .error .pending ∧
    SWEPT.mprotect P 0x4040040000 1 1 false = .error .pending ∧
    SWEPT.reserve P 0x4040040000 1 false = .error .overlap ∧
    HOLDING.spaceAt 0 =
      ⟨⟨[⟨0x4040000000, 65, 1, .pending 65⟩], [0],
        some (.release ⟨0x4040000000, 0x4040040, 0x4040041, 0⟩ true)⟩, [], 3, false, 0, 0⟩ ∧
    HOLDING.pool = ⟨0x100000, 9, [1, 2, 3, 4, 5, 6, 7, 8], [[⟨0, .committed⟩], [], []]⟩ ∧
    (HOLDING.recordAt 0).get .committedPages = ⟨9, 1, 0⟩ ∧
    HOLDING.reserve P 0x4040040000 1 false = .error .invalidState ∧
    HOLDING.release P 0x4040000000 false = .error .invalidState ∧
    (HOLDING.acknowledge P).map
        (fun (s, step) => (step, s.pool.stack, (s.recordAt 0).get .committedPages)) =
      .ok (.done, [0, 1, 2, 3, 4, 5, 6, 7, 8], ⟨9, 0, 0⟩)

/-! ## VM-R07: revocation at process destruction -/

/-- P after the reset of its tables, with a loaded frame, 0, and 64 committed ones, 1 to 64, of the
pages 64 to 127 of a region of 128 pages, whose release is pending at the progress 64; frame 0 and
frame 1 hold bytes. Q has a region of 2 pages with its page 0 on frame 65, the last of the pool,
which holds bytes. -/
def DOOMED : State :=
  let s := stepped (post ((start 66 2 64 64 1).take P)) (.copy P 0 0x1f)
  let s := committed (reserved s 0x4040000000 128) 0x4040040000 64
  let s := post ((stepped s (.write P 0x4040040 0x2a)).release P 0x4040000000 false)
  let s := post (s.reserve Q 0x4040000000 2 false)
  let s := ended (toEnd Q 1 (s.commit Q 0x4040000000 1 false))
  stepped (stepped s (.write Q 0x4040000 0x6b)) (.reset P)

/-- The runs of three calls of `revoke_step` for P. -/
def REVOKED_1 : Except Error (List Plan × Step × State) := toEnd P 64 (DOOMED.revokeStep P)
@[inherit_doc REVOKED_1] def REVOKED_2 : Except Error (List Plan × Step × State) :=
  toEnd P 64 ((ended REVOKED_1).revokeStep P)
@[inherit_doc REVOKED_1] def REVOKED_3 : Except Error (List Plan × Step × State) :=
  toEnd P 64 ((ended REVOKED_2).revokeStep P)

/-- The first of these calls with its first frame returned, and what gives its next plan, after a
commit of Q of its page 1, which has taken that frame. -/
def INTERRUPTED : Except Error (State × Step) := do
  let (s, _) ← DOOMED.revokeStep P
  let (s, step) ← s.acknowledge P
  let (_, _, s) ← toEnd Q 1 (s.commit Q 0x4040001000 1 false)
  pure (s, step)

/-- The two usages of P, of committed pages and of private pages of loaded images, with their
limits. -/
def usages (s : State) : ItemQuota × ItemQuota :=
  ((s.recordAt 0).get .committedPages, (s.recordAt 0).get .loadedPages)

/-- **VM-R07, accepted.** Criterion: "a process with committed and loaded frames and a pending
release is revoked to no frame and usages of 0 in the number of steps of the contract", here 65
frames in 3 calls: the first gives the zero plans of 64 frames from the head of the chain, that
taken last first, and then `Again`, the second that of the loaded frame and then `Again`, though the
chain is then empty, and the third the result at once. No page is unmapped, and each usage falls
with the frames of its kind; at the end the region table is that of a new process, and every frame
of P is free and reads 0. A commit of Q that takes the first frame returned, in the middle of the
first step, leaves to the step the 63 frames that it still had to return, and no other.
Feature: `krepi.kernel.private-memory`. -/
def RevocationsAccepted : Prop :=
  DOOMED.spaceAt 0 =
      ⟨⟨[⟨0x4040000000, 128, 64, .pending 64⟩], [0], none⟩, [], 1, true, 0, 0⟩ ∧
    usages DOOMED = (⟨64, 64, 0⟩, ⟨4, 1, 0⟩) ∧
    ran REVOKED_1 = .ok ((List.range 64).map (fun k => Plan.zero (64 - k)), .again) ∧
    (ended REVOKED_1).pool.chainAt 0 = [⟨0, .loaded⟩] ∧
    usages (ended REVOKED_1) = (⟨64, 0, 0⟩, ⟨4, 1, 0⟩) ∧
    ran REVOKED_2 = .ok ([.zero 0], .again) ∧
    (ended REVOKED_2).pool.chainAt 0 = [] ∧
    usages (ended REVOKED_2) = (⟨64, 0, 0⟩, ⟨4, 0, 0⟩) ∧
    left REVOKED_3 =
      .ok ⟨[], .done, ⟨⟨[], [], none⟩, [], 1, true, 0, 0⟩, ⟨64, 0, 0⟩,
        ⟨0x100000, 66, List.range 65, [[], [⟨65, .committed⟩], []]⟩,
        List.replicate 65 0 ++ [0x6b]⟩ ∧
    ran (toEnd P 64 INTERRUPTED) =
      .ok ((List.range 63).map (fun k => Plan.zero (63 - k)), .again) ∧
    (ended (toEnd P 64 INTERRUPTED)).pool =
      ⟨0x100000, 66, List.range' 1 63,
        [[⟨0, .loaded⟩], [⟨64, .committed⟩, ⟨65, .committed⟩], []]⟩

/-- **VM-R07, rejected.** A `revoke_step` while a zero plan of an earlier step is in flight is
`InvalidState`. Criterion: "while another process keeps its bytes": the region table, the mapped
page, the usage, the chain and the bytes of Q are the same before the revocation of P, after its
first step and at its end.
Feature: `krepi.kernel.private-memory`. -/
def RevocationsRejected : Prop :=
  (post (DOOMED.revokeStep P)).revokeStep P = .error .invalidState ∧
    ∀ s ∈ [DOOMED, ended REVOKED_1, ended REVOKED_3],
      s.spaceAt 1 =
          ⟨⟨[⟨0x4040000000, 2, 1, .live⟩], [0], none⟩, [⟨0x4040000, 65, .userReadWrite⟩],
            3, false, 0, 0⟩ ∧
        (s.recordAt 1).get .committedPages = ⟨64, 1, 0⟩ ∧
        s.pool.chainAt 1 = [⟨65, .committed⟩] ∧ s.contentAt 65 = 0x6b

/-! ## VM-R08: configuration and the page pool -/

/-- **VM-R08, accepted.** Criterion: "each check at its limit passes": a record of 64 bytes, the end
of its VM part, whose three counts are the least, 1, for one process, which gives them and one page
for each of the two allocations; and one with the largest `pool_pages`, 4,194,304, whose metadata,
16 bytes for each frame and 8 for the process, take one page more than 16,384. The frames of a new
pool are all free and zero.
Feature: `krepi.kernel.kernel-memory`. -/
def ConfigurationsAccepted : Prop :=
  checkConfig (record [1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]) 1 = .ok ⟨1, 1, 1, 1, 1⟩ ∧
    checkConfig (record [1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0x40, 0, 0, 0, 0, 0]) 1 =
      .ok ⟨1, 1, 4194304, 4194304, 16385⟩ ∧
    (start 3 2 9 9).pool = ⟨0x100000, 3, [0, 1, 2], [[], [], []]⟩ ∧
    (start 3 2 9 9).contents = [0, 0, 0]

/-- **VM-R08, rejected.** Criterion: "one beyond fails": a record of 63 bytes; one with
`root_vm_pages`, `vm_page_cap` or `pool_pages` 0; one with `pool_pages` 4,194,305; and one with
`vm_reserved` 1, each with the other fields as in a record that passes.
Feature: `krepi.kernel.kernel-memory`. -/
def ConfigurationsRejected : Prop :=
  ∀ part ∈ ([[1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
      [1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
      [1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0x40, 0, 0, 0, 0, 0],
      [1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0]] : List (List UInt8)),
    checkConfig (record part) 1 = .error .invalidConfiguration

/-! ## VM-R09: one holder for every frame -/

/-- P and Q with a region at the start of their windows, of one page and of two, each with its page
0 committed and filled with bytes of its own. -/
def BOTH : State :=
  let s := committed (reserved (start 9 2 9 9) 0x4040000000 1) 0x4040000000 1
  let s := post (s.reserve Q 0x4040000000 2 false)
  let s := ended (toEnd Q 1 (s.commit Q 0x4040000000 1 false))
  stepped (stepped s (.write P 0x4040000 0xa5)) (.write Q 0x4040000 0x3c)

/-- `BOTH` after the release of the region of P. -/
def ONE_LEFT : State := ended (toEnd P 2 (BOTH.release P 0x4040000000 false))

/-- The run of a commit of page 1 of its region by Q in `ONE_LEFT`. -/
def TAKEN_AGAIN : Except Error (List Plan × Step × State) :=
  toEnd Q 1 (ONE_LEFT.commit Q 0x4040001000 1 false)

/-- **VM-R09, accepted.** Criterion: "every frame with one holder and at most one mapping, every
free frame zero, and the bytes of a process unchanged by the operations of another", here on two
processes that commit a page at the same address and get the frames 0 and 1. P fills its page and
releases it: frame 0 is free and zero, and the page of Q keeps its bytes. The next commit of Q takes
frame 0, which reads 0 and which no page of P maps.
Feature: `krepi.kernel.private-memory`. -/
def FramesAccepted : Prop :=
  (BOTH.spaceAt 0).leaves = [⟨0x4040000, 0, .userReadWrite⟩] ∧
    (BOTH.spaceAt 1).leaves = [⟨0x4040000, 1, .userReadWrite⟩] ∧
    BOTH.contents = [0xa5, 0x3c, 0, 0, 0, 0, 0, 0, 0] ∧
    ONE_LEFT.pool = ⟨0x100000, 9, [0, 2, 3, 4, 5, 6, 7, 8], [[], [⟨1, .committed⟩], []]⟩ ∧
    ONE_LEFT.contents = [0, 0x3c, 0, 0, 0, 0, 0, 0, 0] ∧
    ran TAKEN_AGAIN = .ok ([.map 0x4040001000 0 .userReadWrite], .done) ∧
    ((ended TAKEN_AGAIN).spaceAt 0).leaves = [] ∧
    ((ended TAKEN_AGAIN).spaceAt 1).leaves =
      [⟨0x4040001, 0, .userReadWrite⟩, ⟨0x4040000, 1, .userReadWrite⟩] ∧
    (ended TAKEN_AGAIN).pool.chains = [[], [⟨0, .committed⟩, ⟨1, .committed⟩], []] ∧
    (ended TAKEN_AGAIN).contents = [0, 0x3c, 0, 0, 0, 0, 0, 0, 0]

/-- **VM-R09, rejected.** The rule of the requirement: "No operation of one process reads or changes
the pages or the frames of another". A `decommit`, an `mprotect`, a `release` and a `commit` of P at
an address where Q alone has a region, with a committed page, are `NoRegion`; and the `decommit` of
Q there gives the plans of its page.
Feature: `krepi.kernel.private-memory`. -/
def FramesRejected : Prop :=
  ONE_LEFT.decommit P 0x4040000000 1 false = .error .noRegion ∧
    ONE_LEFT.mprotect P 0x4040000000 1 1 false = .error .noRegion ∧
    ONE_LEFT.release P 0x4040000000 false = .error .noRegion ∧
    ONE_LEFT.commit P 0x4040000000 1 false = .error .noRegion ∧
    (toEnd Q 2 (ONE_LEFT.decommit Q 0x4040000000 1 false)).map (·.1) =
      .ok [.unmap 0x4040000000, .zero 1]

/-! ## VM-R10: no change on failure -/

/-- A region of P of 4 pages with its page 0 committed on frame 0, with a limit of 3 pages. -/
def QUARTER : State := committed (reserved (start 9 2 9 3) 0x4040000000 4) 0x4040000000 1

/-- **VM-R10, accepted.** Criterion: "a call that breaks both gets the error of the earlier", here a
commit that breaks the rules of five errors together and is then put right one rule at a time: 513
pages from an address within a page; the same from the start of the page; 5 pages, one beyond the
end of the region; 4, of which the first is committed; the 3 others, one beyond the limit of the
quota; and the first 2 of them, which succeeds. The errors come in the order of the contract.
Feature: `krepi.kernel.private-memory`. -/
def RefusalsAccepted : Prop :=
  ([(0x4040000001, 513), (0x4040000000, 513), (0x4040000000, 5), (0x4040000000, 4),
      (0x4040001000, 3), (0x4040001000, 2)] : List (UInt64 × UInt64)).map
      (fun (address, pages) =>
        ((QUARTER.commit P address pages false).map Prod.snd : Except Error Step)) =
    [.error .alignment, .error .length, .error .regionBounds, .error .alreadyCommitted,
      .error .quotaExceeded, .ok (.plan (.map 0x4040001000 1 .userReadWrite))]

/-- **VM-R10, rejected.** Criterion: "a call that gives it leaves every field compared before and
after unchanged", which the type of the entries states, since an error comes without a state. A
commit of 3 pages with 2 free frames is `OutOfPages`, armed or not. At an armed fault-injection
point each of the five operations fails that would succeed, and a commit that is not armed then
succeeds in the same state with the frames that it would have had; an `mprotect` that has nothing to
write meets no such point.
Feature: `krepi.kernel.private-memory`. -/
def RefusalsRejected : Prop :=
  (∀ armed ∈ [false, true], (reserved (start 2 2 9 9) 0x4040000000 3).commit P 0x4040000000 3
      armed = .error .outOfPages) ∧
    QUARTER.reserve P 0 1 true = .error .injectedFault ∧
    (∀ r ∈ [QUARTER.commit P 0x4040001000 2 true, QUARTER.decommit P 0x4040000000 1 true,
        QUARTER.mprotect P 0x4040000000 1 1 true, QUARTER.release P 0x4040000000 true],
      r = .error .injectedFault) ∧
    (QUARTER.commit P 0x4040001000 2 false).map (·.2) =
      .ok (.plan (.map 0x4040001000 1 .userReadWrite)) ∧
    QUARTER.mprotect P 0x4040000000 1 3 true = .ok (QUARTER, .done)

end Krepi.SpecTests.Vm
