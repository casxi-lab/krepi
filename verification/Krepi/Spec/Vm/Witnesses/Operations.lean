module

public import Krepi.Spec.Vm.Acknowledge
public import Krepi.Spec.Vm.Witnesses.Fixture

/-!
# VM: witnesses of the five operations

Theorems that witness, on concrete states, that `reserve`, `commit`, `decommit`,
`mprotect` and `release` succeed, with every plan and the whole state that they leave,
that each gives each error of its rows of the error table, and which of two errors decides
when a call breaks two rules (`docs/domains/memory/vm/contract.md`, `VM window and
regions`, `Commit`, `Decommit`, `Protection and W^X`, `Two-phase release` and `Errors`).
Every expected value is a literal worked out from the contract, never computed by the
specification; each is proved by evaluation.

The states start from `F` (`Krepi.Spec.Vm.Witnesses.Fixture`), and the calls of P that the
name of a state describes lead to the others. The window starts at 0x4040000000, page
0x4040000, and `PAGE`, 0x1000, is the size of a page.
-/

@[expose] public section

namespace Krepi.Spec.Vm.Witnesses

/-! ## The calls that make the states -/

/-- The state that a call leaves; for one that fails, a state without a process, on which
no witness holds. -/
def post (r : Except Error (State × α)) : State :=
  match r with
  | .ok (s, _) => s
  | .error _ => default

/-- The state after `n` calls of `acknowledge` for P. -/
def acknowledged (s : State) : Nat → State
  | 0 => s
  | n + 1 => acknowledged (post (s.acknowledge P)) n

/-- An operation of P run for at most `n` plans: what it and each `acknowledge` give, and
the state after the last. -/
def run (r : Except Error (State × Step)) : Nat → List Step × State
  | 0 => ([], post r)
  | n + 1 =>
    match r with
    | .ok (s, .plan p) => ((.plan p) :: (run (s.acknowledge P) n).1, (run (s.acknowledge P) n).2)
    | .ok (s, .again) => ([.again], s)
    | .ok (s, .done) => ([.done], s)
    | .error _ => ([], default)

/-- The state after P reserves `pages` pages from `address`. -/
def reserved (s : State) (address pages : UInt64) : State := post (s.reserve P address pages false)

/-- The state in which P has committed `pages` pages from `address`, each plan executed
and acknowledged. -/
def committed (s : State) (address pages : UInt64) : State :=
  acknowledged (post (s.commit P address pages false)) pages.toNat

/-- `F` where P has `n` committed pages charged, the free stack is `stack`, and P has the
chain `chain`, its head first, the region table `head`, the leaves `leaves` and `tables`
tables in use. -/
def world (n : UInt64) (stack : List Nat) (chain : List Holding) (head : Regions)
    (leaves : List Leaf) (tables : Nat) : State :=
  { withSpace (withQuota F ⟨9, n, 0⟩ ⟨4, 0, 0⟩) ⟨head, leaves, tables, false, 0, 0⟩ with
    pool := ⟨0x100000, 9, stack, [chain, [], []]⟩ }

/-! ## The states -/

/-- `F` with a region of P at the start of the window: of 1 page, of 2, of 1024; and with
two of 1 page, one after the other. -/
def ONE : State := reserved F 0x4040000000 1
@[inherit_doc ONE] def TWO : State := reserved F 0x4040000000 2
@[inherit_doc ONE] def LARGE : State := reserved F 0x4040000000 1024
@[inherit_doc ONE] def ADJACENT : State := reserved ONE 0x4040001000 1

/-- `ONE` with its page committed; `ADJACENT` with both; and `TWO` with both pages
committed. -/
def ONE_FULL : State := committed ONE 0x4040000000 1
@[inherit_doc ONE_FULL] def ADJACENT_FULL : State :=
  committed (committed ADJACENT 0x4040000000 1) 0x4040001000 1
@[inherit_doc ONE_FULL] def TWO_FULL : State := committed TWO 0x4040000000 2

/-- A plan in flight: that of the commit of the page of `ONE`; that of the commit of page
1 of `TWO`, whose page 0 is committed; and the first of the release of `ONE_FULL`. -/
def COMMITTING : State := post (ONE.commit P 0x4040000000 1 false)
@[inherit_doc COMMITTING] def COMMITTING_NEXT : State :=
  post ((committed TWO 0x4040000000 1).commit P 0x4040001000 1 false)
@[inherit_doc COMMITTING] def RELEASING : State := post (ONE_FULL.release P 0x4040000000 false)

/-- A region of 65 pages at the start of the window with its page 64 committed, and the
same after the first step of its release, which ends with `Again`: a pending region
without a plan in flight, which no thread at EL0 meets. -/
def LAST_PAGE : State := committed (reserved F 0x4040000000 65) 0x4040040000 1
@[inherit_doc LAST_PAGE] def PENDING : State := post (LAST_PAGE.release P 0x4040000000 false)

/-- `F` with 2 frames, where P may commit `limit` pages by its quota and `cap` by the
cap. -/
def bounded (limit : UInt64) (cap : UInt32) : State :=
  withCap (withFrames (withQuota F ⟨limit, 0, 0⟩ ⟨4, 0, 0⟩) 2) cap

/-! ## Success -/

/-- `reserve` at a given address makes a live region of the pages asked for, without a
committed page, there; and with the address 0 at the lowest that fits: for 2 pages after
that region, since the free page before it is one too few, and for 1 page on that page,
before the region in the table. None gives a plan. -/
theorem reserveOk :
    F.reserve P 0x4040001000 1 false =
        .ok (withSpace F ⟨⟨[⟨0x4040001000, 1, 0, .live⟩], [], none⟩, [], 30, false, 0, 0⟩,
          0x4040001000) ∧
      (reserved F 0x4040001000 1).reserve P 0 2 false =
        .ok (withSpace F ⟨⟨[⟨0x4040001000, 1, 0, .live⟩, ⟨0x4040002000, 2, 0, .live⟩], [], none⟩,
          [], 30, false, 0, 0⟩, 0x4040002000) ∧
      (reserved F 0x4040001000 1).reserve P 0 1 false =
        .ok (withSpace F ⟨⟨[⟨0x4040000000, 1, 0, .live⟩, ⟨0x4040001000, 1, 0, .live⟩], [], none⟩,
          [], 30, false, 0, 0⟩, 0x4040000000) := by
  decide +kernel

/-- `commit` of 2 pages: the first step has charged both pages, counted them, taken the
frames 0 and 1, that of page 0 first, and counted the level 2 table and the level 3 table
of slot 0 of the window, and gives the map of page 0; the acknowledgements give the map of
page 1 and the result, and leave both pages mapped, writable, with bytes that are 0. With
the limit of the item, the cap and the free frames at 2 as well, the same call
succeeds. -/
theorem commitOk :
    TWO.commit P 0x4040000000 2 false =
        .ok (world 2 [2, 3, 4, 5, 6, 7, 8] [⟨1, .committed⟩, ⟨0, .committed⟩]
          ⟨[⟨0x4040000000, 2, 2, .live⟩], [0],
            some (.commit ⟨0x4040000000, 0x4040000, 0x4040002, 0⟩)⟩ [] 32,
          .plan (.map 0x4040000000 0 .userReadWrite)) ∧
      run (TWO.commit P 0x4040000000 2 false) 3 =
        ([.plan (.map 0x4040000000 0 .userReadWrite), .plan (.map 0x4040001000 1 .userReadWrite),
            .done],
          world 2 [2, 3, 4, 5, 6, 7, 8] [⟨1, .committed⟩, ⟨0, .committed⟩]
            ⟨[⟨0x4040000000, 2, 2, .live⟩], [0], none⟩
            [⟨0x4040001, 1, .userReadWrite⟩, ⟨0x4040000, 0, .userReadWrite⟩] 32) ∧
      ((reserved (bounded 2 2) 0x4040000000 2).commit P 0x4040000000 2 false).map (·.2) =
        .ok (.plan (.map 0x4040000000 0 .userReadWrite)) := by
  decide +kernel

/-- `decommit` of page 0 of two whose frames hold bytes: its unmap, the zero plan of its
frame and the result. The frame is back on top of the free stack, zero, one page is
credited and the count is 1; the region, the tables and page 1 with its bytes stay. -/
theorem decommitOk :
    run ({ TWO_FULL with contents := [5, 6, 0, 0, 0, 0, 0, 0, 0] }.decommit P 0x4040000000 1 false)
        3 =
      ([.plan (.unmap 0x4040000000), .plan (.zero 0), .done],
        { world 1 [0, 2, 3, 4, 5, 6, 7, 8] [⟨1, .committed⟩]
            ⟨[⟨0x4040000000, 2, 1, .live⟩], [0], none⟩ [⟨0x4040001, 1, .userReadWrite⟩] 32 with
          contents := [0, 6, 0, 0, 0, 0, 0, 0, 0] }) := by
  decide +kernel

/-- `mprotect` of 2 pages to read-only: for each page its unmap and the map of the same
frame with the new kind, and the result; the frames, the usage and the count stay. The
same call again gives the result at once, with no plan and nothing changed. -/
theorem mprotectOk :
    let readOnly := world 2 [2, 3, 4, 5, 6, 7, 8] [⟨1, .committed⟩, ⟨0, .committed⟩]
      ⟨[⟨0x4040000000, 2, 2, .live⟩], [0], none⟩
      [⟨0x4040001, 1, .userReadOnly⟩, ⟨0x4040000, 0, .userReadOnly⟩] 32
    run (TWO_FULL.mprotect P 0x4040000000 2 1 false) 5 =
        ([.plan (.unmap 0x4040000000), .plan (.map 0x4040000000 0 .userReadOnly),
            .plan (.unmap 0x4040001000), .plan (.map 0x4040001000 1 .userReadOnly), .done],
          readOnly) ∧
      readOnly.mprotect P 0x4040000000 2 1 false = .ok (readOnly, .done) := by
  decide +kernel

/-- `release` of a region of 65 pages whose page 64 is committed: the first step finds
none of its 64 pages committed, so it gives `Again` with the region pending and its
progress at 64, and no plan; the second gives the unmap of page 64, the zero plan of its
frame and the result, and leaves no region and no page charged. With page 0 committed as
well, the region is pending with the progress 64 as soon as the first step has given the
unmap of page 0, and stays so when that is acknowledged. A region without a committed page
goes in one step. -/
theorem releaseOk :
    LAST_PAGE.release P 0x4040000000 false =
        .ok (world 1 [1, 2, 3, 4, 5, 6, 7, 8] [⟨0, .committed⟩]
          ⟨[⟨0x4040000000, 65, 1, .pending 64⟩], [0], none⟩ [⟨0x4040040, 0, .userReadWrite⟩] 32,
          .again) ∧
      run (PENDING.release P 0x4040000000 false) 3 =
        ([.plan (.unmap 0x4040040000), .plan (.zero 0), .done],
          world 0 [0, 1, 2, 3, 4, 5, 6, 7, 8] [] ⟨[], [0], none⟩ [] 32) ∧
      [(committed LAST_PAGE 0x4040000000 1).release P 0x4040000000 false,
          (post ((committed LAST_PAGE 0x4040000000 1).release P 0x4040000000 false)).acknowledge
            P].map (·.map fun (s, step) => ((s.spaceAt 0).head.regions, step)) =
        [.ok ([⟨0x4040000000, 65, 2, .pending 64⟩], .plan (.unmap 0x4040000000)),
          .ok ([⟨0x4040000000, 65, 2, .pending 64⟩], .plan (.zero 1))] ∧
      ONE.release P 0x4040000000 false = .ok (F, .done) := by
  decide +kernel

/-! ## The errors of `reserve` -/

/-- `reserve` at an address within a page is `Alignment`. -/
theorem reserveAlignment : F.reserve P 0x4040000001 1 false = .error .alignment := by
  decide +kernel

/-- `reserve` of no page is `Length`. -/
theorem reserveLength : F.reserve P 0x4040000000 0 false = .error .length := by
  decide +kernel

/-- `reserve` is `Window` after the end of the window and before its start; for $2^{52}$
pages, whose bytes wrap 64 bits to 0; and with the address 0 for one page more than the
window. -/
theorem reserveWindow :
    F.reserve P 0x4080000000 1 false = .error .window ∧
      F.reserve P 0x403FFFF000 1 false = .error .window ∧
      F.reserve P 0x4040000000 0x10000000000000 false = .error .window ∧
      F.reserve P 0 262145 false = .error .window := by
  decide +kernel

/-- `reserve` for the reference of a thread is `WrongPool`, and for that of the slot of P at
another generation `StaleReference`. -/
theorem reserveBadReference :
    F.reserve THREAD 0x4040000000 1 false = .error .wrongPool ∧
      F.reserve STALE 0x4040000000 1 false = .error .staleReference := by
  decide +kernel

/-- `reserve` while a plan is in flight is `InvalidState`. -/
theorem reserveInvalidState : COMMITTING_NEXT.reserve P 0 1 false = .error .invalidState := by
  decide +kernel

/-- `reserve` of a range that meets a region is `Overlap`, also when the release of that
region is pending. -/
theorem reserveOverlap :
    TWO.reserve P 0x4040001000 1 false = .error .overlap ∧
      PENDING.reserve P 0x4040040000 1 false = .error .overlap := by
  decide +kernel

/-- `reserve` with the address 0 is `WindowFull` when no range of the pages is free: the
whole window with one page of it taken. -/
theorem reserveWindowFull : ONE.reserve P 0 262144 false = .error .windowFull := by
  decide +kernel

/-- `reserve` is `RegionTableFull` when the one row of the table is in use. -/
theorem reserveRegionTableFull :
    (reserved (withRows F 1) 0x4040000000 1).reserve P 0 1 false = .error .regionTableFull := by
  decide +kernel

/-! ## The errors of `commit` -/

/-- `commit` at an address within a page is `Alignment`. -/
theorem commitAlignment : F.commit P 0x4040000001 1 false = .error .alignment := by
  decide +kernel

/-- `commit` of no page and of 513 is `Length`. -/
theorem commitLength :
    F.commit P 0x4040000000 0 false = .error .length ∧
      F.commit P 0x4040000000 513 false = .error .length := by
  decide +kernel

/-- `commit` of a range that leaves the window is `Window`, also when its end wraps 64
bits. -/
theorem commitWindow :
    F.commit P 0x407FFFF000 2 false = .error .window ∧
      F.commit P 0xFFFFFFFFFFFFF000 1 false = .error .window := by
  decide +kernel

/-- `commit` for a reference that does not resolve is `WrongPool` or `StaleReference`. -/
theorem commitBadReference :
    F.commit THREAD 0x4040000000 1 false = .error .wrongPool ∧
      F.commit STALE 0x4040000000 1 false = .error .staleReference := by
  decide +kernel

/-- `commit` at an address in no region is `NoRegion`, for one page and for 512, the most
that one call takes. -/
theorem commitNoRegion :
    F.commit P 0x4040000000 1 false = .error .noRegion ∧
      F.commit P 0x4040000000 512 false = .error .noRegion := by
  decide +kernel

/-- `commit` beyond the end of a region is `RegionBounds`, also when the next one
follows. -/
theorem commitRegionBounds :
    ONE.commit P 0x4040000000 2 false = .error .regionBounds ∧
      ADJACENT.commit P 0x4040000000 2 false = .error .regionBounds := by
  decide +kernel

/-- `commit` in a region whose release is pending is `Pending`. -/
theorem commitPending : PENDING.commit P 0x4040000000 1 false = .error .pending := by
  decide +kernel

/-- `commit` while a plan is in flight is `InvalidState`. -/
theorem commitInvalidState :
    COMMITTING.commit P 0x4040000000 1 false = .error .invalidState := by
  decide +kernel

/-- `commit` of a committed page is `AlreadyCommitted`, and so is one of 2 pages of which
the last alone is committed. -/
theorem commitAlreadyCommitted :
    ONE_FULL.commit P 0x4040000000 1 false = .error .alreadyCommitted ∧
      (committed TWO 0x4040001000 1).commit P 0x4040000000 2 false =
        .error .alreadyCommitted := by
  decide +kernel

/-- `commit` of 2 pages with a limit of 1 is `QuotaExceeded`. -/
theorem commitQuotaExceeded :
    (reserved (bounded 1 2) 0x4040000000 2).commit P 0x4040000000 2 false =
      .error .quotaExceeded := by
  decide +kernel

/-- `commit` of 2 pages with a cap of 1 is `CommitLimit`. -/
theorem commitCommitLimit :
    (reserved (bounded 2 1) 0x4040000000 2).commit P 0x4040000000 2 false =
      .error .commitLimit := by
  decide +kernel

/-- The first `commit` of a process with 31 tables in use, which needs 2, is
`OutOfTables`. -/
theorem commitOutOfTables :
    (withTables ONE 31).commit P 0x4040000000 1 false = .error .outOfTables := by
  decide +kernel

/-- `commit` of 2 pages with one free frame is `OutOfPages`. -/
theorem commitOutOfPages :
    (withFrames TWO 1).commit P 0x4040000000 2 false = .error .outOfPages := by
  decide +kernel

/-! ## The errors of `decommit` -/

/-- `decommit` at an address within a page is `Alignment`. -/
theorem decommitAlignment : F.decommit P 0x4040000001 1 false = .error .alignment := by
  decide +kernel

/-- `decommit` of no page and of 513 is `Length`. -/
theorem decommitLength :
    F.decommit P 0x4040000000 0 false = .error .length ∧
      F.decommit P 0x4040000000 513 false = .error .length := by
  decide +kernel

/-- `decommit` of a range that leaves the window is `Window`, also when its end wraps 64
bits. -/
theorem decommitWindow :
    F.decommit P 0x407FFFF000 2 false = .error .window ∧
      F.decommit P 0xFFFFFFFFFFFFF000 1 false = .error .window := by
  decide +kernel

/-- `decommit` for a reference that does not resolve is `WrongPool` or
`StaleReference`. -/
theorem decommitBadReference :
    F.decommit THREAD 0x4040000000 1 false = .error .wrongPool ∧
      F.decommit STALE 0x4040000000 1 false = .error .staleReference := by
  decide +kernel

/-- `decommit` at an address in no region is `NoRegion`. -/
theorem decommitNoRegion : F.decommit P 0x4040000000 1 false = .error .noRegion := by
  decide +kernel

/-- `decommit` beyond the end of a region is `RegionBounds`, also when the next one
follows and every page is committed. -/
theorem decommitRegionBounds :
    ONE.decommit P 0x4040000000 2 false = .error .regionBounds ∧
      ADJACENT_FULL.decommit P 0x4040000000 2 false = .error .regionBounds := by
  decide +kernel

/-- `decommit` in a region whose release is pending is `Pending`. -/
theorem decommitPending : PENDING.decommit P 0x4040040000 1 false = .error .pending := by
  decide +kernel

/-- `decommit` while a plan is in flight is `InvalidState`. -/
theorem decommitInvalidState :
    COMMITTING_NEXT.decommit P 0x4040000000 1 false = .error .invalidState := by
  decide +kernel

/-- `decommit` of a page that is not committed is `NotCommitted`, and so is one of 2 pages
of which the first alone is committed. -/
theorem decommitNotCommitted :
    ONE.decommit P 0x4040000000 1 false = .error .notCommitted ∧
      (committed TWO 0x4040000000 1).decommit P 0x4040000000 2 false = .error .notCommitted := by
  decide +kernel

/-! ## The errors of `mprotect` -/

/-- `mprotect` at an address within a page is `Alignment`. -/
theorem mprotectAlignment : F.mprotect P 0x4040000001 1 1 false = .error .alignment := by
  decide +kernel

/-- `mprotect` of no page and of 513 is `Length`. -/
theorem mprotectLength :
    F.mprotect P 0x4040000000 0 1 false = .error .length ∧
      F.mprotect P 0x4040000000 513 1 false = .error .length := by
  decide +kernel

/-- `mprotect` of a range that leaves the window is `Window`, also when its end wraps 64
bits. -/
theorem mprotectWindow :
    F.mprotect P 0x407FFFF000 2 1 false = .error .window ∧
      F.mprotect P 0xFFFFFFFFFFFFF000 1 1 false = .error .window := by
  decide +kernel

/-- `mprotect` with a protection without the read bit, or with a bit above the execute
bit, the lowest and the highest of them, is `Protection`. -/
theorem mprotectProtection :
    ONE_FULL.mprotect P 0x4040000000 1 2 false = .error .protection ∧
      ONE_FULL.mprotect P 0x4040000000 1 9 false = .error .protection ∧
      ONE_FULL.mprotect P 0x4040000000 1 0x8000000000000001 false = .error .protection := by
  decide +kernel

/-- `mprotect` for a reference that does not resolve is `WrongPool` or
`StaleReference`. -/
theorem mprotectBadReference :
    F.mprotect THREAD 0x4040000000 1 1 false = .error .wrongPool ∧
      F.mprotect STALE 0x4040000000 1 1 false = .error .staleReference := by
  decide +kernel

/-- `mprotect` at an address in no region is `NoRegion`. -/
theorem mprotectNoRegion : F.mprotect P 0x4040000000 1 1 false = .error .noRegion := by
  decide +kernel

/-- `mprotect` beyond the end of a region is `RegionBounds`, also when the next one
follows and every page is committed. -/
theorem mprotectRegionBounds :
    ONE.mprotect P 0x4040000000 2 1 false = .error .regionBounds ∧
      ADJACENT_FULL.mprotect P 0x4040000000 2 1 false = .error .regionBounds := by
  decide +kernel

/-- `mprotect` with the execute bit is `ExecuteDenied`, without and with the write bit. -/
theorem mprotectExecuteDenied :
    ONE_FULL.mprotect P 0x4040000000 1 5 false = .error .executeDenied ∧
      ONE_FULL.mprotect P 0x4040000000 1 7 false = .error .executeDenied := by
  decide +kernel

/-- `mprotect` in a region whose release is pending is `Pending`. -/
theorem mprotectPending : PENDING.mprotect P 0x4040040000 1 1 false = .error .pending := by
  decide +kernel

/-- `mprotect` while a plan is in flight is `InvalidState`. -/
theorem mprotectInvalidState :
    COMMITTING_NEXT.mprotect P 0x4040000000 1 1 false = .error .invalidState := by
  decide +kernel

/-- `mprotect` of a page that is not committed is `NotCommitted`, and so is one of 2 pages
of which the first alone is committed. -/
theorem mprotectNotCommitted :
    ONE.mprotect P 0x4040000000 1 1 false = .error .notCommitted ∧
      (committed TWO 0x4040000000 1).mprotect P 0x4040000000 2 1 false =
        .error .notCommitted := by
  decide +kernel

/-! ## The errors of `release` -/

/-- `release` at an address within a page is `Alignment`. -/
theorem releaseAlignment : F.release P 0x4040000001 false = .error .alignment := by
  decide +kernel

/-- `release` at the end of the window and at the address 0 is `Window`. -/
theorem releaseWindow :
    F.release P 0x4080000000 false = .error .window ∧
      F.release P 0 false = .error .window := by
  decide +kernel

/-- `release` for a reference that does not resolve is `WrongPool` or `StaleReference`. -/
theorem releaseBadReference :
    F.release THREAD 0x4040000000 false = .error .wrongPool ∧
      F.release STALE 0x4040000000 false = .error .staleReference := by
  decide +kernel

/-- `release` at an address within a region, not its start, is `NoRegion`. -/
theorem releaseNoRegion : TWO.release P 0x4040001000 false = .error .noRegion := by
  decide +kernel

/-- `release` while a plan is in flight is `InvalidState`. -/
theorem releaseInvalidState :
    COMMITTING_NEXT.release P 0x4040000000 false = .error .invalidState := by
  decide +kernel

/-! ## The order of the errors

For each operation, one call for each pair of consecutive checks whose errors differ and
that one call can break together, and for some pairs that are consecutive but for a check
that the same call cannot meet. A private theorem for each pair, named by the error that
decides and the other, and then the registered theorem of all of them. No call breaks
together the check of the reference and the next one, since a reference that does not
resolve names no region table to look at; `NoRegion` and `RegionBounds`, since without a
region there is no end to compare; or `Overlap` and `WindowFull`, which belong to a given
address and to the address 0. -/

private theorem reserveAlignmentLength : F.reserve P 0x4040000001 0 false = .error .alignment := by
  decide +kernel
private theorem reserveLengthWindow : F.reserve P 0x4080001000 0 false = .error .length := by
  decide +kernel
private theorem reserveWindowReference : F.reserve STALE 0x4080000000 1 false = .error .window := by
  decide +kernel
private theorem reserveWindowState :
    COMMITTING.reserve P 0x4080000000 1 false = .error .window := by decide +kernel
private theorem reserveStateOverlap :
    COMMITTING.reserve P 0x4040000000 1 false = .error .invalidState := by decide +kernel
private theorem reserveStateFull :
    COMMITTING.reserve P 0 262144 false = .error .invalidState := by decide +kernel
private theorem reserveOverlapRows :
    ADJACENT.reserve P 0x4040000000 1 false = .error .overlap := by decide +kernel
private theorem reserveFullRows : ADJACENT.reserve P 0 262144 false = .error .windowFull := by
  decide +kernel

/-- **The order of `reserve`.** In turn, the error that decides and the other: `Alignment`
and `Length`; `Length` and `Window`; `Window` and the reference; `Window` and
`InvalidState`; `InvalidState` and `Overlap`, and with the address 0 `WindowFull`;
`Overlap` and `RegionTableFull`, and with the address 0 `WindowFull` and
`RegionTableFull`. -/
theorem reserveErrorOrder :
    F.reserve P 0x4040000001 0 false = .error .alignment ∧
      F.reserve P 0x4080001000 0 false = .error .length ∧
      F.reserve STALE 0x4080000000 1 false = .error .window ∧
      COMMITTING.reserve P 0x4080000000 1 false = .error .window ∧
      COMMITTING.reserve P 0x4040000000 1 false = .error .invalidState ∧
      COMMITTING.reserve P 0 262144 false = .error .invalidState ∧
      ADJACENT.reserve P 0x4040000000 1 false = .error .overlap ∧
      ADJACENT.reserve P 0 262144 false = .error .windowFull :=
  ⟨reserveAlignmentLength, reserveLengthWindow, reserveWindowReference, reserveWindowState,
    reserveStateOverlap, reserveStateFull, reserveOverlapRows, reserveFullRows⟩

/-- `TWO` with its page 0 committed and the first plan of its release in flight; and `TWO`
with its page 0 committed and a limit of 2 pages. -/
def RELEASING_TWO : State :=
  post ((committed TWO 0x4040000000 1).release P 0x4040000000 false)
@[inherit_doc RELEASING_TWO] def AT_LIMIT : State :=
  committed (reserved (withQuota F ⟨2, 0, 0⟩ ⟨4, 0, 0⟩) 0x4040000000 2) 0x4040000000 1

private theorem commitAlignmentLength : F.commit P 0x4040000001 0 false = .error .alignment := by
  decide +kernel
private theorem commitLengthWindow : F.commit P 0x4080001000 0 false = .error .length := by
  decide +kernel
private theorem commitWindowReference : F.commit STALE 0x4080000000 1 false = .error .window := by
  decide +kernel
private theorem commitWindowRegion : F.commit P 0x4080000000 1 false = .error .window := by
  decide +kernel
private theorem commitReferencePages :
    F.commit STALE 0x4040000000 10 false = .error .staleReference := by decide +kernel
private theorem commitRegionState :
    COMMITTING.commit P 0x4040001000 1 false = .error .noRegion := by decide +kernel
private theorem commitBoundsPending :
    PENDING.commit P 0x4040040000 2 false = .error .regionBounds := by decide +kernel
private theorem commitPendingState :
    RELEASING_TWO.commit P 0x4040001000 1 false = .error .pending := by decide +kernel
private theorem commitStateCommitted :
    COMMITTING_NEXT.commit P 0x4040000000 1 false = .error .invalidState := by decide +kernel
private theorem commitCommittedQuota :
    AT_LIMIT.commit P 0x4040000000 2 false = .error .alreadyCommitted := by decide +kernel
private theorem commitQuotaCap :
    (reserved (bounded 2 2) 0x4040000000 3).commit P 0x4040000000 3 false =
      .error .quotaExceeded := by decide +kernel
private theorem commitCapTables :
    (withCap LARGE 2).commit P 0x40401FF000 3 false = .error .commitLimit := by decide +kernel
private theorem commitTablesPages :
    (withFrames LARGE 2).commit P 0x40401FF000 3 false = .error .outOfTables := by decide +kernel

/-- **The order of `commit`.** In turn, the error that decides and the other: `Alignment`
and `Length`; `Length` and `Window`; `Window` and the reference; `Window` and `NoRegion`;
the reference and `OutOfPages`; `NoRegion` and `InvalidState`; `RegionBounds` and
`Pending`; `Pending` and `InvalidState`; `InvalidState` and `AlreadyCommitted`;
`AlreadyCommitted` and `QuotaExceeded`; `QuotaExceeded` and `CommitLimit`; `CommitLimit`
and `OutOfTables`, for a range over two 2 MiB slots that needs 3 tables where 2 are free;
and `OutOfTables` and `OutOfPages`. -/
theorem commitErrorOrder :
    F.commit P 0x4040000001 0 false = .error .alignment ∧
      F.commit P 0x4080001000 0 false = .error .length ∧
      F.commit STALE 0x4080000000 1 false = .error .window ∧
      F.commit P 0x4080000000 1 false = .error .window ∧
      F.commit STALE 0x4040000000 10 false = .error .staleReference ∧
      COMMITTING.commit P 0x4040001000 1 false = .error .noRegion ∧
      PENDING.commit P 0x4040040000 2 false = .error .regionBounds ∧
      RELEASING_TWO.commit P 0x4040001000 1 false = .error .pending ∧
      COMMITTING_NEXT.commit P 0x4040000000 1 false = .error .invalidState ∧
      AT_LIMIT.commit P 0x4040000000 2 false = .error .alreadyCommitted ∧
      (reserved (bounded 2 2) 0x4040000000 3).commit P 0x4040000000 3 false =
        .error .quotaExceeded ∧
      (withCap LARGE 2).commit P 0x40401FF000 3 false = .error .commitLimit ∧
      (withFrames LARGE 2).commit P 0x40401FF000 3 false = .error .outOfTables :=
  ⟨commitAlignmentLength, commitLengthWindow, commitWindowReference, commitWindowRegion,
    commitReferencePages, commitRegionState, commitBoundsPending, commitPendingState,
    commitStateCommitted, commitCommittedQuota, commitQuotaCap, commitCapTables, commitTablesPages⟩

private theorem decommitAlignmentLength :
    F.decommit P 0x4040000001 0 false = .error .alignment := by decide +kernel
private theorem decommitLengthWindow : F.decommit P 0x4080001000 0 false = .error .length := by
  decide +kernel
private theorem decommitWindowReference :
    F.decommit STALE 0x4080000000 1 false = .error .window := by decide +kernel
private theorem decommitWindowRegion : F.decommit P 0x4080000000 1 false = .error .window := by
  decide +kernel
private theorem decommitRegionState :
    COMMITTING.decommit P 0x4040001000 1 false = .error .noRegion := by decide +kernel
private theorem decommitBoundsPending :
    PENDING.decommit P 0x4040040000 2 false = .error .regionBounds := by decide +kernel
private theorem decommitPendingState :
    RELEASING.decommit P 0x4040000000 1 false = .error .pending := by decide +kernel
private theorem decommitStateCommitted :
    COMMITTING.decommit P 0x4040000000 1 false = .error .invalidState := by decide +kernel

/-- **The order of `decommit`.** In turn, the error that decides and the other:
`Alignment` and `Length`; `Length` and `Window`; `Window` and the reference; `Window` and
`NoRegion`; `NoRegion` and `InvalidState`; `RegionBounds` and `Pending`; `Pending` and
`InvalidState`; and `InvalidState` and `NotCommitted`. -/
theorem decommitErrorOrder :
    F.decommit P 0x4040000001 0 false = .error .alignment ∧
      F.decommit P 0x4080001000 0 false = .error .length ∧
      F.decommit STALE 0x4080000000 1 false = .error .window ∧
      F.decommit P 0x4080000000 1 false = .error .window ∧
      COMMITTING.decommit P 0x4040001000 1 false = .error .noRegion ∧
      PENDING.decommit P 0x4040040000 2 false = .error .regionBounds ∧
      RELEASING.decommit P 0x4040000000 1 false = .error .pending ∧
      COMMITTING.decommit P 0x4040000000 1 false = .error .invalidState :=
  ⟨decommitAlignmentLength, decommitLengthWindow, decommitWindowReference, decommitWindowRegion,
    decommitRegionState, decommitBoundsPending, decommitPendingState, decommitStateCommitted⟩

private theorem mprotectAlignmentLength :
    F.mprotect P 0x4040000001 0 3 false = .error .alignment := by decide +kernel
private theorem mprotectLengthWindow :
    F.mprotect P 0x4080001000 0 3 false = .error .length := by decide +kernel
private theorem mprotectWindowProtection :
    F.mprotect P 0x4080000000 1 2 false = .error .window := by decide +kernel
private theorem mprotectProtectionReference :
    F.mprotect STALE 0x4040000000 1 2 false = .error .protection := by decide +kernel
private theorem mprotectProtectionRegion :
    F.mprotect P 0x4040000000 1 2 false = .error .protection := by decide +kernel
private theorem mprotectReferenceExecute :
    F.mprotect STALE 0x4040000000 1 5 false = .error .staleReference := by decide +kernel
private theorem mprotectRegionExecute :
    F.mprotect P 0x4040000000 1 5 false = .error .noRegion := by decide +kernel
private theorem mprotectBoundsExecute :
    ADJACENT_FULL.mprotect P 0x4040000000 2 5 false = .error .regionBounds := by decide +kernel
private theorem mprotectExecutePending :
    PENDING.mprotect P 0x4040040000 1 5 false = .error .executeDenied := by decide +kernel
private theorem mprotectPendingState :
    RELEASING.mprotect P 0x4040000000 1 3 false = .error .pending := by decide +kernel
private theorem mprotectStateCommitted :
    COMMITTING.mprotect P 0x4040000000 1 3 false = .error .invalidState := by decide +kernel

/-- **The order of `mprotect`.** In turn, the error that decides and the other:
`Alignment` and `Length`; `Length` and `Window`; `Window` and `Protection`; `Protection`
and the reference; `Protection` and `NoRegion`; the reference and `ExecuteDenied`;
`NoRegion` and `ExecuteDenied`; `RegionBounds` and `ExecuteDenied`; `ExecuteDenied` and
`Pending`; `Pending` and `InvalidState`; and `InvalidState` and `NotCommitted`. -/
theorem mprotectErrorOrder :
    F.mprotect P 0x4040000001 0 3 false = .error .alignment ∧
      F.mprotect P 0x4080001000 0 3 false = .error .length ∧
      F.mprotect P 0x4080000000 1 2 false = .error .window ∧
      F.mprotect STALE 0x4040000000 1 2 false = .error .protection ∧
      F.mprotect P 0x4040000000 1 2 false = .error .protection ∧
      F.mprotect STALE 0x4040000000 1 5 false = .error .staleReference ∧
      F.mprotect P 0x4040000000 1 5 false = .error .noRegion ∧
      ADJACENT_FULL.mprotect P 0x4040000000 2 5 false = .error .regionBounds ∧
      PENDING.mprotect P 0x4040040000 1 5 false = .error .executeDenied ∧
      RELEASING.mprotect P 0x4040000000 1 3 false = .error .pending ∧
      COMMITTING.mprotect P 0x4040000000 1 3 false = .error .invalidState :=
  ⟨mprotectAlignmentLength, mprotectLengthWindow, mprotectWindowProtection,
    mprotectProtectionReference, mprotectProtectionRegion, mprotectReferenceExecute,
    mprotectRegionExecute, mprotectBoundsExecute, mprotectExecutePending, mprotectPendingState,
    mprotectStateCommitted⟩

private theorem releaseAlignmentWindow : F.release P 0x4080000001 false = .error .alignment := by
  decide +kernel
private theorem releaseWindowReference : F.release STALE 0x4080000000 false = .error .window := by
  decide +kernel
private theorem releaseWindowRegion : F.release P 0x4080000000 false = .error .window := by
  decide +kernel
private theorem releaseRegionState :
    COMMITTING.release P 0x4040001000 false = .error .noRegion := by decide +kernel

/-- **The order of `release`.** In turn, the error that decides and the other: `Alignment`
and `Window`; `Window` and the reference; `Window` and `NoRegion`; and `NoRegion` and
`InvalidState`. -/
theorem releaseErrorOrder :
    F.release P 0x4080000001 false = .error .alignment ∧
      F.release STALE 0x4080000000 false = .error .window ∧
      F.release P 0x4080000000 false = .error .window ∧
      COMMITTING.release P 0x4040001000 false = .error .noRegion :=
  ⟨releaseAlignmentWindow, releaseWindowReference, releaseWindowRegion, releaseRegionState⟩

/-! ## Injected faults -/

/-- **Injected faults.** A `commit` that would succeed gives `InjectedFault` at an armed
fault-injection point, with no plan and no state, and the same call succeeds once it is
not armed; a call that a check refuses gives the error of that check, armed or not. -/
theorem commitArmed :
    TWO.commit P 0x4040000000 2 true = .error .injectedFault ∧
      (TWO.commit P 0x4040000000 2 false).isOk = true ∧
      (withFrames TWO 1).commit P 0x4040000000 2 true = .error .outOfPages := by
  decide +kernel

end Krepi.Spec.Vm.Witnesses
