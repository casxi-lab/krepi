module

public import Krepi.Spec.Vm.Composed
public import Krepi.Spec.Vm.Tokens
public import Krepi.Spec.Vm.Witnesses.Operations
public import Krepi.Spec.Vm.Witnesses.Pool

/-!
# VM: witnesses of the acknowledgement, of the revocation and of the reachable states

Theorems that witness, on concrete states, what `acknowledge` gives after each plan and
what the steps of a revocation give, each error of the two, and that no entry of the
component refuses every call or accepts every call (`docs/domains/memory/vm/contract.md`,
`Acknowledgement and reclamation`, `Revocation at process destruction` and `Errors`).
Others witness releases of two regions in turn, the bound of the tables, a usage above its
limit, a commit of one process between the plans of another, the premises, the tokens, the
publication of the `Config`, and that the state `F` of all of them is reachable. Every
expected value is a literal worked out from the contract; each is proved by evaluation,
but for the part of `poolTakesToken` that holds on every state.
-/

@[expose] public section

namespace Krepi.Spec.Vm.Witnesses

open Krepi.Spec.Objects (ObjectRef ObjectTable)

/-! ## The states -/

/-- 65 pages from the window start, the pages 0 and 64 committed to the frames 0 and 1. -/
def FIRST_AND_LAST : State :=
  committed (committed (reserved F 0x4040000000 65) 0x4040000000 1) 0x4040040000 1

/-- The state after the reset of the tables of P in its destruction. -/
def wasReset (s : State) : State := (s.other (.reset P)).getD default

/-- P with its one private page, on frame 0, and a region of 1 page, committed to frame 1,
whose frames hold bytes; and the same after the reset. -/
def LOADED : State :=
  { committed (reserved (takes (loading F 1) 1) 0x4040000000 1) 0x4040000000 1 with
    contents := [5, 6, 0, 0, 0, 0, 0, 0, 0] }
@[inherit_doc LOADED] def DYING : State := wasReset LOADED

/-- P with two private pages, on the frames 0 and 1, and a region of 1 page, committed to
frame 2, each frame with bytes of its own; and the same with frame 1 mapped below the
window. -/
def TWO_LOADED : State :=
  { committed (reserved (takes (loading F 2) 2) 0x4040000000 1) 0x4040000000 1 with
    contents := [5, 6, 7, 0, 0, 0, 0, 0, 0] }
@[inherit_doc TWO_LOADED] def LOADED_MAPPED : State :=
  withSpace TWO_LOADED ⟨⟨[⟨0x4040000000, 1, 1, .live⟩], [0], none⟩,
    [⟨0x403FFF0, 1, .userReadWrite⟩, ⟨0x4040000, 2, .userReadWrite⟩], 32, false, 0, 0⟩

/-- P after its reset with the 65 frames of a pool on its chain, frame 0 at the head. -/
def LONG_CHAIN : State :=
  { wasReset F with
    pool := ⟨0x100000, 65, [], [(List.range 65).map (⟨·, .committed⟩), [], []]⟩ }

/-! ## Success -/

/-- `acknowledge` gives, after the map of a page of a commit, the map of the next with its
frame, and after the last the result; after the unmap of a decommit, the zero plan of the
same frame, and after that the result, with the frame back on top of the free stack and
one page credited; after the unmap of an `mprotect`, the map of the same page and frame
with the new kind, and after that the result; after the zero plan of the first step of a
release, whose progress is at 64, `Again`, with the frame back and one page still counted;
and after the zero plan of a revocation, that of the next frame, and `Again` once the
chain is empty. -/
theorem acknowledgeOk :
    (run ((post (TWO.commit P 0x4040000000 2 false)).acknowledge P) 2).1 =
        [.plan (.map 0x4040001000 1 .userReadWrite), .done] ∧
      run ((post (ONE_FULL.decommit P 0x4040000000 1 false)).acknowledge P) 2 =
        ([.plan (.zero 0), .done],
          world 0 [0, 1, 2, 3, 4, 5, 6, 7, 8] [] ⟨[⟨0x4040000000, 1, 0, .live⟩], [0], none⟩ [] 32) ∧
      (run ((post (ONE_FULL.mprotect P 0x4040000000 1 1 false)).acknowledge P) 2).1 =
        [.plan (.map 0x4040000000 0 .userReadOnly), .done] ∧
      run ((post (FIRST_AND_LAST.release P 0x4040000000 false)).acknowledge P) 2 =
        ([.plan (.zero 0), .again],
          world 1 [0, 2, 3, 4, 5, 6, 7, 8] [⟨1, .committed⟩]
            ⟨[⟨0x4040000000, 65, 1, .pending 64⟩], [0], none⟩ [⟨0x4040040, 1, .userReadWrite⟩]
            32) ∧
      (run ((post (DYING.revokeStep P)).acknowledge P) 2).1 = [.plan (.zero 0), .again] := by
  decide +kernel

/-- `revoke_step` gives the zero plan of the frame at the head of the chain, the committed
frame 1; its acknowledgement credits a committed page and gives the zero plan of the
loaded frame 0; and that of the second credits a loaded page and gives `Again`, though the
chain is empty, with the row as it was, its count included. The next call completes: the
VM head is that of a new process, no page is charged, and every frame is free and zero. Of
a chain of 65 frames one step takes 64, that whose plan it gives among them. -/
theorem revokeStepOk :
    (DYING.revokeStep P).map (·.2) = .ok (.plan (.zero 1)) ∧
      ((post (DYING.revokeStep P)).acknowledge P).map (fun (s, step) =>
          (s.kernel.table.pools.process.slots.head?, step)) =
        .ok (some (ROOTS (child ⟨9, 0, 0⟩ ⟨4, 1, 0⟩)), .plan (.zero 0)) ∧
      run (DYING.revokeStep P) 3 =
        ([.plan (.zero 1), .plan (.zero 0), .again],
          withSpace F ⟨⟨[⟨0x4040000000, 1, 1, .live⟩], [0], none⟩, [], 1, true, 0, 0⟩) ∧
      (run (DYING.revokeStep P) 3).2.revokeStep P =
        .ok (withSpace F ⟨⟨[], [], none⟩, [], 1, true, 0, 0⟩, .done) ∧
      (LONG_CHAIN.revokeStep P).map (fun (s, step) => ((s.spaceAt 0).head.cursor, step)) =
        .ok (some (.revoke 0 64), .plan (.zero 0)) := by
  decide +kernel

/-! ## The errors -/

/-- `acknowledge` resolves its reference first: `WrongPool` and `StaleReference`. -/
theorem acknowledgeBadReference :
    F.acknowledge THREAD = .error .wrongPool ∧ F.acknowledge STALE = .error .staleReference := by
  decide +kernel

/-- `acknowledge` with no plan in flight is `InvalidState`: before any operation, and once
more after the last plan of a commit. -/
theorem acknowledgeInvalidState :
    F.acknowledge P = .error .invalidState ∧ TWO_FULL.acknowledge P = .error .invalidState := by
  decide +kernel

/-- `revoke_step` resolves its reference first: `WrongPool` and `StaleReference`. -/
theorem revokeStepBadReference :
    F.revokeStep THREAD = .error .wrongPool ∧ F.revokeStep STALE = .error .staleReference := by
  decide +kernel

/-- `revoke_step` while a zero plan of an earlier step is in flight is `InvalidState`. -/
theorem revokeStepInvalidState :
    (post ((wasReset ONE_FULL).revokeStep P)).revokeStep P = .error .invalidState := by
  decide +kernel

/-! ## Neither refusing nor accepting always -/

/-- For each entry, a state and a call that succeeds on it, as in its witness. -/
def accepted : EntryPoint → State × Call
  | .take => (loading (withFrames F 3) 1, .take P)
  | .reserve => (F, .reserve P 0x4040001000 1)
  | .commit => (TWO, .commit P 0x4040000000 2)
  | .decommit => (TWO_FULL, .decommit P 0x4040000000 1)
  | .mprotect => (TWO_FULL, .mprotect P 0x4040000000 2 1)
  | .release => (LAST_PAGE, .release P 0x4040000000)
  | .acknowledge => (COMMITTING, .acknowledge P)
  | .revokeStep => (DYING, .revokeStep P)

/-- For each entry, a state, a call that it refuses there and the error. -/
def refused : EntryPoint → State × Call × Error
  | .take => (takes (loading (withFrames F 1) 2) 1, .take P, .outOfPages)
  | .reserve => (F, .reserve P 0x4040000001 1, .alignment)
  | .commit => (F, .commit P 0x4040000000 1, .noRegion)
  | .decommit => (ONE, .decommit P 0x4040000000 1, .notCommitted)
  | .mprotect => (ONE_FULL, .mprotect P 0x4040000000 1 5, .executeDenied)
  | .release => (TWO, .release P 0x4040001000, .noRegion)
  | .acknowledge => (F, .acknowledge P, .invalidState)
  | .revokeStep => (F, .revokeStep STALE, .staleReference)

/-- Neither `check_config` nor an entry that writes the state refuses every call. -/
theorem notAlwaysRejecting :
    (checkConfig (record [1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]) 1).isOk = true ∧
      ∀ e : EntryPoint,
        (accepted e).2.entry = e ∧ ((accepted e).1.call (accepted e).2).isOk = true :=
  ⟨by decide +kernel, fun e => by cases e <;> decide +kernel⟩

/-- Neither `check_config` nor an entry that writes the state accepts every call. -/
theorem notAlwaysSucceeding :
    checkConfig (record [0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]) 1 =
        .error .invalidConfiguration ∧
      ∀ e : EntryPoint, (refused e).2.1.entry = e ∧
        (refused e).1.call (refused e).2.1 = .error (refused e).2.2 :=
  ⟨by decide +kernel, fun e => by cases e <;> decide +kernel⟩

/-! ## Several calls and several processes -/

/-- Two regions of 65 pages, one after the other, each with its pages 0 and 64 committed:
the first two calls of `release`, one for each, end with `Again` and leave both regions
pending with the progress 64 and one page each; the next two complete them. -/
theorem pendingRegionsAlternate :
    let both := committed (committed (reserved FIRST_AND_LAST 0x4040041000 65) 0x4040041000 1)
      0x4040081000 1
    let first := run (both.release P 0x4040000000 false) 3
    let second := run (first.2.release P 0x4040041000 false) 3
    let third := run (second.2.release P 0x4040000000 false) 3
    let fourth := run (third.2.release P 0x4040041000 false) 3
    (first.1, second.1, third.1, fourth.1) =
        ([.plan (.unmap 0x4040000000), .plan (.zero 0), .again],
          [.plan (.unmap 0x4040041000), .plan (.zero 2), .again],
          [.plan (.unmap 0x4040040000), .plan (.zero 1), .done],
          [.plan (.unmap 0x4040081000), .plan (.zero 3), .done]) ∧
      (second.2.spaceAt 0).head =
        ⟨[⟨0x4040000000, 65, 1, .pending 64⟩, ⟨0x4040041000, 65, 1, .pending 64⟩], [0], none⟩ ∧
      fourth.2 = world 0 [3, 1, 2, 0, 4, 5, 6, 7, 8] [] ⟨[], [0], none⟩ [] 32 := by
  decide +kernel

/-- A region of 300 pages, none committed, is released by one call, without a plan. -/
theorem emptyRegionReleases :
    (reserved F 0x4040000000 300).release P 0x4040000000 false = .ok (F, .done) := by
  decide +kernel

/-- With every table in use, a `commit` in a 2 MiB slot that has its level 3 table
succeeds and takes none; the first `commit` of a process, as of a root whose boot ranges
take every table, is `OutOfTables`. -/
theorem tablesAtBound :
    ((committed TWO 0x4040000000 1).spaceAt 0).tables = 32 ∧
      ((committed TWO 0x4040000000 1).commit P 0x4040001000 1 false).map (·.2) =
        .ok (.plan (.map 0x4040001000 1 .userReadWrite)) ∧
      (COMMITTING_NEXT.spaceAt 0).tables = 32 ∧
      (withTables ONE 32).commit P 0x4040000000 1 false = .error .outOfTables := by
  decide +kernel

/-- With 2 pages charged and a limit of 1, which no call makes, a `commit` at the cap is
`QuotaExceeded`, and a `decommit` succeeds and leaves 1 page charged. -/
theorem usageAboveLimit :
    let s := withQuota (committed (reserved F 0x4040000000 3) 0x4040000000 2) ⟨1, 2, 0⟩ ⟨4, 0, 0⟩
    (withCap s 2).commit P 0x4040002000 1 false = .error .quotaExceeded ∧
      (run (s.decommit P 0x4040000000 1 false) 3).1 =
        [.plan (.unmap 0x4040000000), .plan (.zero 0), .done] ∧
      ((run (s.decommit P 0x4040000000 1 false) 3).2.recordAt 0).get .committedPages =
        ⟨1, 1, 0⟩ := by
  decide +kernel

/-- Q reserves a page at the start of its window, commits it and releases it, with every
plan acknowledged. -/
def commitAndRelease (s : State) : State :=
  let s := post (s.reserve Q 0x4040000000 1 false)
  let s := post (post (s.commit Q 0x4040000000 1 false) |>.acknowledge Q)
  let s := post (post (s.release Q 0x4040000000 false) |>.acknowledge Q)
  post (s.acknowledge Q)

/-- Between the plans of a commit of P, on the frames 0 and 1, Q commits a page at the
same address, on frame 2, and releases it, so that frame 2 is again on top of the free
stack: the commit of P goes on with frame 1 and gives its result. -/
theorem otherProcessInterleaves :
    let first := post (TWO.commit P 0x4040000000 2 false)
    ((post (first.reserve Q 0x4040000000 1 false)).commit Q 0x4040000000 1 false).map (·.2) =
        .ok (.plan (.map 0x4040000000 2 .userReadWrite)) ∧
      (commitAndRelease first).pool =
        ⟨0x100000, 9, [2, 3, 4, 5, 6, 7, 8], [[⟨1, .committed⟩, ⟨0, .committed⟩], [], []]⟩ ∧
      (run ((commitAndRelease first).acknowledge P) 2).1 =
        [.plan (.map 0x4040001000 1 .userReadWrite), .done] := by
  decide +kernel

/-! ## The premises, the tokens and the publication -/

/-- The premises of the operations and of `revoke_step` each hold on a state and fail on
another: before the reset of the tables of P only the first holds, after it only the
second, and for a reference that does not resolve neither. The steps of other components
are possible as well: those that lead to `F` by `fixtureReached`, and here, each with what
it gives, the write of bytes to a private frame that no page maps; the map of that frame
below the window; a store of EL0 to that page and one to a page of the window; the creation
of an endpoint and its release, which change nothing here; and, once the tables of P are
reset and its capability slots are credited, the reap of P, which leaves its slot free and
with the empty space. -/
theorem premisesDistinguish :
    F.Running P ∧ ¬F.Reset P ∧ ¬(wasReset F).Running P ∧ (wasReset F).Reset P ∧
      ¬F.Running STALE ∧ ¬(wasReset F).Reset STALE ∧
      TWO_LOADED.other (.copy P 1 8) =
        some { TWO_LOADED with contents := [5, 8, 7, 0, 0, 0, 0, 0, 0] } ∧
      TWO_LOADED.other (.mapLoaded P 0x403FFF0 1) = some LOADED_MAPPED ∧
      LOADED_MAPPED.other (.write P 0x403FFF0 9) =
        some { LOADED_MAPPED with contents := [5, 9, 7, 0, 0, 0, 0, 0, 0] } ∧
      LOADED_MAPPED.other (.write P 0x4040000 9) =
        some { LOADED_MAPPED with contents := [5, 6, 9, 0, 0, 0, 0, 0, 0] } ∧
      ([.kernel (.create R .endpoint .ordinary false),
          .kernel (.releaseObject ⟨3, 0, 1⟩ .endpoint .ordinary none false)].foldlM State.other
          F).map (fun s => (s.spaces, s.pool, s.contents)) =
        some (F.spaces, F.pool, F.contents) ∧
      ([.reset P, .kernel (.count P .capabilitySlots 2 .credit false),
          .kernel (.reap P THREAD .ordinary false)].foldlM State.other F).map
          (fun s => (s.occupied 0, s.spaces, s.pool, s.contents)) =
        some (false, [⟨⟨[], [], none⟩, [], 0, false, 0, 0⟩, CREATED,
          ⟨⟨[], [], none⟩, [], 1, false, 0, 3⟩], F.pool, F.contents) := by
  decide +kernel

/-- With every token, which the executing CPU holds with one CPU, a call under tokens is
the entry itself. Without the token of the process no entry is enabled. Without that of
the page pool, a take, a commit and the acknowledgement of a zero plan, which returns a
frame, are not enabled; the other entries and the acknowledgement of a map or an unmap
need that of the process alone. The first step of a decommit gives an unmap plan, and its
`acknowledge` a zero plan. -/
theorem poolTakesToken (tok : Tokens) (s : State) (process : ObjectRef) (e : EntryPoint)
    (result : α) :
    Tokens.executing.run s process e result = some result ∧
      (tok.process process.slot.toNat = false → tok.run s process e result = none) ∧
      (tok.pool = false →
        tok.run s process .take result = none ∧ tok.run s process .commit result = none ∧
          (s.returnsFrame process.slot.toNat = true →
            tok.run s process .acknowledge result = none)) ∧
      (tok.process process.slot.toNat = true →
        (∀ e ∈ [EntryPoint.reserve, .decommit, .mprotect, .release, .revokeStep],
          tok.run s process e result = some result) ∧
          (s.returnsFrame process.slot.toNat = false →
            tok.run s process .acknowledge result = some result)) ∧
      (post (ONE_FULL.decommit P 0x4040000000 1 false)).returnsFrame 0 = false ∧
      (acknowledged (post (ONE_FULL.decommit P 0x4040000000 1 false)) 1).returnsFrame 0 =
        true := by
  refine ⟨ite_eq_left (List.all_eq_true.mpr fun k _ => by cases k <;> rfl), fun h => ?_,
    fun h => ?_, fun h => ?_, by decide +kernel, by decide +kernel⟩
  · cases e <;> simp_all [Tokens.run, State.tokenKeys, Tokens.covers]
  all_goals simp_all [Tokens.run, State.tokenKeys, Tokens.covers]

/-- The boot publishes the `Config` that `check_config` gives, once: with one published,
no other is; and a record of 63 bytes gives the error, and no `Config` is published. -/
theorem configPublishedOnce :
    let least := record [1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]
    publishConfig .boot none least 1 = some (.ok (), some ⟨1, 1, 1, 1, 1⟩) ∧
      publishConfig .boot (some ⟨1, 1, 1, 1, 1⟩) least 1 = none ∧
      publishConfig .boot none (least.take 63) 1 = some (.error .invalidConfiguration, none) := by
  decide +kernel

/-! ## The fixture is reachable -/

/-- The object table that `ObjectTable::new` builds for `CAPS`, with the pools from 1. -/
def TABLE : ObjectTable :=
  match ObjectTable.new CAPS 1 ⟨3, 3, 1, 1, 1⟩ with
  | .ok t => t
  | .error _ => default

/-- The steps from the state before the boot to `F`: the boot of the root, with 3 private
pages and its limits of 20 and 16 pages; the creations of P and Q by it, each with the
shares of 9 committed and 4 loaded pages; and 29 more tables for the image of each. -/
def TO_F : List Other :=
  [.kernel (.bootRoot 20 16 3 2 false), .kernel (.spawn R ⟨0, 0, 0, 9, 4⟩ 0 2 false),
    .kernel (.spawn R ⟨0, 0, 0, 9, 4⟩ 0 2 false), .tables P 29, .tables Q 29]

/-- Steps of other components from a reachable state lead to a reachable state. -/
private theorem reachable_of_steps {s s' : State} (h : s.Reachable) (steps : List Other)
    (e : steps.foldlM State.other s = some s') : s'.Reachable := by
  induction steps generalizing s with
  | nil => cases e; exact h
  | cons o rest ih =>
    obtain ⟨t, ho, hr⟩ := Option.bind_eq_some_iff.mp e
    exact ih (.other h ⟨o, ho⟩) hr

/-- `F` is reachable, from the state of a capacity record whose VM part has its `Config`
and a pool of 9 frames from 0x100000. -/
theorem fixtureReached : F.Reachable :=
  have table : ObjectTable.new CAPS 1 ⟨3, 3, 1, 1, 1⟩ = .ok TABLE := by decide +kernel
  have config : checkConfig (record [20, 0, 0, 0, 9, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0])
      CAPS.record.processes = .ok F.config := by decide +kernel
  reachable_of_steps
    (.init (.new (base := 0x100000) table config (by decide +kernel) (by decide +kernel)))
    TO_F (by decide +kernel)

end Krepi.Spec.Vm.Witnesses
