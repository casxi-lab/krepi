module

public import Krepi.Spec.Vm.Witnesses.Steps
public import Krepi.SpecProperties.Vm.Invariants
public import Krepi.SpecTests.Objects.Builder
public meta import Krepi.Spec.Vm.Witnesses.Steps
public meta import Krepi.SpecProperties.Vm.Invariants
public meta import Krepi.SpecTests.Objects.Builder

/-!
# VM: the builder of the specification tests

The inputs of the specification tests and of the replay of the frozen vectors of the `vm` component
(`docs/domains/memory/vm/contract.md`), and what they share.

**The fixture.** `setup` runs the boot of the root R and the creation of the processes P and Q by it
from the state before the boot, by the entries of the objects component and `check_config`, for the
frames of the page pool, the rows of a region table, the cap and the limit of committed pages of P
and Q that a test gives. P has process slot 0, Q slot 1 and R slot 2, as in the state `F` of the
witnesses of the specification, which is that of `setup 9 2 9 9 0` once both have the tables of an
image.

**The memory.** The state of the specification takes the effect of a plan when the plan is
acknowledged, so it does not tell a plan that has been executed from one that has not. `Machine`
puts beside it the leaves of the lower tables and the bytes of the frames as the plans that have
been executed leave them, with `execute`, the execution of the plan in flight, as a step of its own.
Each step ends with the check that the memory is that of the state, once no plan is executed and not
acknowledged; one after which it is not is `misaligned`, so no test passes on a state that the
memory does not follow.

**Runs.** `toEnd` acknowledges the plans of a call up to `Again` or its result, and
`Machine.complete` makes the call again after each `Again`, up to its result.

The `#guard`s compare the fixture, the states of the witnesses that the entries make, the errors of
each entry and a revocation that another process interrupts with literals worked out from the
contract. The theorems at the end witness that states between two plans of an operation keep the
invariants, that the premises of two steps of other components refuse what the objects component
allows, and that the premises of the properties of the component hold together on states where their
conclusions say something.
-/

@[expose] public section

namespace Krepi.SpecTests.Vm

open Krepi.Spec.Vm
open Krepi.Spec.Vm.Witnesses
open Krepi.Spec.Objects (Capacities Kernel Limits ObjectRef ObjectTable)
open Krepi.SpecTests.Objects (storageOf)

/-! ## The fixture -/

/-- The four bytes of a field of a capacity record, little-endian. -/
def bytes32 (v : UInt32) : List UInt8 :=
  [v.toUInt8, (v >>> 8).toUInt8, (v >>> 16).toUInt8, (v >>> 24).toUInt8]

/-- The state after the boot of the root and the creations of P and Q by it, with the root table of
each alone in use. The capacity record has the pools of the witnesses, `vm_regions` `rows`,
`vm_page_cap` `cap`, `pool_pages` `pool` and `root_vm_pages` 2 pages above the shares of P and Q,
which are of `limit` committed pages and of 4 private pages each; P has charged `loaded` private
pages, not yet taken. None when a step fails. -/
def setup (pool rows cap limit : UInt32) (loaded : UInt64) : Option State := do
  let capacities : Capacities := { CAPS with record.vmRegions := rows }
  let table ← (ObjectTable.new capacities 1 (storageOf capacities.record)).toOption
  let root := 2 * limit + 2
  let config ← (checkConfig (record ([root, cap, pool, 0].flatMap bytes32))
    capacities.record.processes).toOption
  let share : Limits := ⟨0, 0, 0, limit.toUInt64, 4⟩
  let steps : List Other :=
    [.kernel (.bootRoot root.toUInt64 16 3 2 false), .kernel (.spawn R share loaded 2 false),
      .kernel (.spawn R share 0 2 false)]
  steps.foldlM State.other
    (State.init (Kernel.init table) config 0x100000 (List.replicate pool.toNat 0))

/-- The state of `setup`; for one that fails, a state without a process, on which no test
passes. -/
def start (pool rows cap limit : UInt32) (loaded : UInt64 := 0) : State :=
  (setup pool rows cap limit loaded).getD default

#guard (setup 9 2 9 9 0).bind ([Other.tables P 29, .tables Q 29].foldlM State.other ·) == some F

/-! ## The run of a call -/

/-- What a call of the process `p` gives with its calls of `acknowledge`, from what the call gave:
the plans in their order, at most `n`, each executed and acknowledged; `again` or `done`, which ends
the run, or a plan that is left after `n`; and the state. An error ends it as well. -/
def toEnd (p : ObjectRef) :
    Nat → Except Error (State × Step) → Except Error (List Plan × Step × State)
  | _, .error e => .error e
  | 0, .ok (s, .plan q) => .ok ([], .plan q, s)
  | n + 1, .ok (s, .plan q) => (toEnd p n (s.acknowledge p)).map fun (qs, r) => (q :: qs, r)
  | _, .ok (s, .again) => .ok ([], .again, s)
  | _, .ok (s, .done) => .ok ([], .done, s)

/-- The state at the end of a run; for one that ends with an error, a state without a process, on
which no test passes. -/
def ended (r : Except Error (List Plan × Step × State)) : State :=
  match r with
  | .ok (_, _, s) => s
  | .error _ => default

/-- The state after a step of another component; for one that is not enabled, a state without a
process. -/
def stepped (s : State) (o : Other) : State := (s.other o).getD default

/-! ## The memory beside the state -/

/-- What ends a step of a test: an error of an entry; a memory that is not that of the state, or a
plan that the memory does not admit; or a run beyond its bound. -/
inductive Fault where
  | refused (e : Error)
  | misaligned
  | unfinished
  deriving DecidableEq, Repr, Inhabited

/-- The state with the memory beside it: for each process slot, the leaves of the lower tables of
its process that map a frame of the pool and whether the plan in flight of its VM head has been
executed; and for each frame, the number that stands for its bytes. -/
structure Machine where
  state : State
  leaves : List (List Leaf)
  executed : List Bool
  bytes : List Nat
  deriving DecidableEq, Repr, Inhabited

/-- The machine of a state none of whose plans in flight has been executed. -/
def Machine.of (s : State) : Machine :=
  ⟨s, s.spaces.map (·.leaves), s.spaces.map fun _ => false, s.contents⟩

/-- Whether the memory is that of the state, asked only when no plan has been executed and not
acknowledged. -/
def Machine.agrees (m : Machine) : Bool :=
  m.executed.any id || m.leaves == m.state.spaces.map (·.leaves) && m.bytes == m.state.contents

/-- The mapped page of the process `p` in the memory. -/
def Machine.leafAt (m : Machine) (p : ObjectRef) (page : Nat) : Option Leaf :=
  (m.leaves.getD p.slot.toNat []).find? (·.page == page)

/-- The execution of the plan in flight of the process `p`. None when no plan is in flight or it has
been executed; and for a plan that the contracts exclude: the map of a page that is mapped or of a
frame that a page maps, the unmap of a page that is not mapped, and the zero plan of a frame that a
page maps. -/
def Machine.execute (m : Machine) (p : ObjectRef) : Option Machine := do
  let i := p.slot.toNat
  let cursor ← (m.state.spaceAt i).head.cursor
  let mapped (frame : Nat) : Bool := m.leaves.any (·.any (·.frame == frame))
  let own := m.leaves.getD i []
  let m' := { m with executed := m.executed.set i true }
  if m.executed.getD i true then none
  else
    match cursor.plan with
    | .map address frame kind =>
      if (m.leafAt p (address / 4096)).isSome || mapped frame then none
      else some { m' with leaves := m.leaves.set i (⟨address / 4096, frame, kind⟩ :: own) }
    | .unmap address =>
      if (m.leafAt p (address / 4096)).isNone then none
      else some { m' with leaves := m.leaves.set i (own.filter (·.page != address / 4096)) }
    | .zero frame =>
      if mapped frame then none else some { m' with bytes := m.bytes.set frame 0 }

/-- The machine after an entry of the process `p` from what the entry gave. An entry that succeeds
leaves no plan executed and not acknowledged in the VM head of its process: `acknowledge` confirms
it, and the others find none in flight. -/
def Machine.give (m : Machine) (p : ObjectRef) (r : Except Error (State × α)) :
    Except Fault (Machine × α) :=
  match r with
  | .error e => .error (.refused e)
  | .ok (s, a) =>
    let m := { m with state := s, executed := m.executed.set p.slot.toNat false }
    if m.agrees then .ok (m, a) else .error .misaligned

/-- `acknowledge` of the process `p`, after the execution of its plan in flight unless that has been
executed before. -/
def Machine.acknowledge (m : Machine) (p : ObjectRef) : Except Fault (Machine × Step) :=
  let i := p.slot.toNat
  if (m.state.spaceAt i).head.inFlight && !m.executed.getD i true then
    match m.execute p with
    | some m => m.give p (m.state.acknowledge p)
    | none => .error .misaligned
  else m.give p (m.state.acknowledge p)

/-- The rest of an operation of the process `p`, from what its last entry gave, up to its result:
the plans, each executed and acknowledged, and after each `Again` the call `call` once more; at most
`n` steps. -/
def Machine.rest (p : ObjectRef) (call : State → Except Error (State × Step)) :
    Nat → Machine × Step → Except Fault Machine
  | _, (m, .done) => .ok m
  | 0, (_, .again) | 0, (_, .plan _) => .error .unfinished
  | n + 1, (m, .again) => do Machine.rest p call n (← m.give p (call m.state))
  | n + 1, (m, .plan _) => do Machine.rest p call n (← m.acknowledge p)

/-- The most steps of an operation of a test; the longest of a vector, the commit of 16 pages, takes
16. -/
def MOST : Nat := 200

/-- An operation of the process `p` with everything up to its result. -/
def Machine.complete (m : Machine) (p : ObjectRef)
    (call : State → Except Error (State × Step)) : Except Fault Machine := do
  Machine.rest p call MOST (← m.give p (call m.state))

/-- The rest of the operation of the process `p` whose plan is in flight; none without one. The call
that it makes after `Again` is the `release` of its region or, for a revocation, `revoke_step`; no
other operation gives `Again`. -/
def Machine.finish (m : Machine) (p : ObjectRef) : Option (Except Fault Machine) :=
  (m.state.spaceAt p.slot.toNat).head.cursor.map fun c =>
    let call (s : State) :=
      match c.region with
      | some address => s.release p (UInt64.ofNat address) false
      | none => s.revokeStep p
    Machine.rest p call MOST (m, .plan c.plan)

/-- A store at EL0 of the process `p` that fills a page with the bytes `bytes`; none for a page that
it cannot write. -/
def Machine.fill (m : Machine) (p : ObjectRef) (page bytes : Nat) : Option Machine := do
  let s ← m.state.other (.write p page bytes)
  let l ← m.leafAt p page
  pure { m with state := s, bytes := m.bytes.set l.frame bytes }

/-- The reset of the lower tables of the process `p`, a step of its destruction. -/
def Machine.reset (m : Machine) (p : ObjectRef) : Option Machine := do
  let s ← m.state.other (.reset p)
  pure { m with state := s, leaves := m.leaves.set p.slot.toNat [] }

/-- One page of P on frame 0, filled with 0xde, with the first plan of its release given and not
executed; and the same with the plan executed. -/
def HELD : Machine :=
  let held : Option Machine := do
    let m ← (Machine.of ONE_FULL).fill P 0x4040000 0xde
    let (m, _) ← (m.give P (m.state.release P 0x4040000000 false)).toOption
    pure m
  held.getD default
@[inherit_doc HELD] def HELD_EXECUTED : Machine := (HELD.execute P).getD default

-- The execution removes the leaf from the memory and changes nothing of the state or of the bytes;
-- it is made once; and the release ends in one state from both.
#guard HELD.leaves == [[⟨0x4040000, 0, .userReadWrite⟩], [], []] &&
  HELD_EXECUTED.leaves == [[], [], []] && HELD_EXECUTED.state == HELD.state &&
  HELD_EXECUTED.bytes == [0xde, 0, 0, 0, 0, 0, 0, 0, 0] && HELD.bytes == HELD_EXECUTED.bytes
#guard (HELD_EXECUTED.execute P).isNone && (Machine.of F).execute P == none
#guard HELD.finish P == HELD_EXECUTED.finish P &&
  (HELD.finish P).any fun
    | .ok m => m.state.pool.stack == [0, 1, 2, 3, 4, 5, 6, 7, 8] &&
        m.bytes == [0, 0, 0, 0, 0, 0, 0, 0, 0] && (m.state.spaceAt 0).head.regions == []
    | .error _ => false
-- A memory that has lost the leaf does not admit the plan, and one with other bytes is found.
#guard Machine.acknowledge { HELD with leaves := [[], [], []] } P == .error .misaligned
#guard Machine.acknowledge { HELD with bytes := [0xde, 1, 0, 0, 0, 0, 0, 0, 0] } P ==
  .error .misaligned

/-! ## The invariants, decided -/

/-- Whether the eleven invariants hold, each decided by itself: the instance for the conjunction
`State.Holds` is beyond the default `synthInstance.maxSize`. -/
def holds (s : State) : Bool :=
  decide s.WellFormed && (decide s.RegionsDisjoint && (decide s.OneHolder &&
    (decide s.FreeFramesZero && (decide s.LeavesHeld && (decide s.CommittedMapped &&
      (decide s.CountsExact && (decide s.UsageCounted && (decide s.TablesCounted &&
        (decide s.PendingSwept && decide s.CursorSettled)))))))))

private theorem holds_sound {s : State} (h : holds s = true) : s.Holds := by
  simp only [holds, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

/-! ## Comparisons with the contract -/

-- The fixture of a vector: the frames free and zero, no region, the root table alone in use and the
-- limit of both processes, whose quota of page tables is the 33 pages of a table segment, with the
-- pages of the pool and of its metadata.
#guard
  let s := start 8 8 7 3
  s.pool == ⟨0x100000, 8, [0, 1, 2, 3, 4, 5, 6, 7], [[], [], []]⟩ &&
    s.contents == [0, 0, 0, 0, 0, 0, 0, 0] && s.config == ⟨8, 7, 8, 8, 1⟩ && s.rows == 8 &&
    [0, 1].all (fun i => s.spaceAt i == ⟨⟨[], [], none⟩, [], 1, false, 0, 0⟩ &&
      (s.recordAt i).get .committedPages == ⟨3, 0, 0⟩ &&
      (s.recordAt i).get .pageTables == ⟨33, 33, 0⟩)

-- The bound of `vm_regions` in the check of the capacity record is that of a region table.
#guard Krepi.Spec.Vm.MAX_REGIONS == Krepi.Spec.Objects.MAX_REGIONS

-- The errors of each entry in the order of its checks, from the error table and the lists of checks
-- of the contract, by their names there.
#guard EntryPoint.all.map (fun e => (e, e.errors.map (·.name))) ==
  [(.take, ["WrongPool", "StaleReference", "OutOfPages"]),
    (.reserve, ["Alignment", "Length", "Window", "WrongPool", "StaleReference", "InvalidState",
      "Overlap", "WindowFull", "RegionTableFull"]),
    (.commit, ["Alignment", "Length", "Window", "WrongPool", "StaleReference", "NoRegion",
      "RegionBounds", "Pending", "InvalidState", "AlreadyCommitted", "QuotaExceeded",
      "CommitLimit", "OutOfTables", "OutOfPages"]),
    (.decommit, ["Alignment", "Length", "Window", "WrongPool", "StaleReference", "NoRegion",
      "RegionBounds", "Pending", "InvalidState", "NotCommitted"]),
    (.mprotect, ["Alignment", "Length", "Window", "Protection", "WrongPool", "StaleReference",
      "NoRegion", "RegionBounds", "ExecuteDenied", "Pending", "InvalidState", "NotCommitted"]),
    (.release, ["Alignment", "Window", "WrongPool", "StaleReference", "NoRegion", "InvalidState"]),
    (.acknowledge, ["WrongPool", "StaleReference", "InvalidState"]),
    (.revokeStep, ["WrongPool", "StaleReference", "InvalidState"])]
-- They follow the order of errors of the security model.
#guard EntryPoint.all.all fun e => decide ((e.errors.map Error.place).Pairwise (· ≤ ·))

-- A commit of 512 pages, the most of a call, runs to its result: a map for each page in address
-- order, to the 512 lowest frames in theirs, and the usage of 512 pages.
#guard
  match toEnd P 512
    ((reserved (start 513 2 513 513) 0x4040000000 512).commit P 0x4040000000 512 false) with
  | .ok (plans, last, s) =>
    plans == (List.range 512).map (fun k => .map (0x4040000000 + 0x1000 * k) k .userReadWrite) &&
      last == .done && s.pool.stack == [512] &&
      (s.recordAt 0).get .committedPages == ⟨513, 512, 0⟩
  | .error _ => false

/-! ### The states of the witnesses

The states that the entries make for the witnesses of the specification, with their literal values:
`world` and the changes of `F` make no call. Not here, since a witness has the value: `TWO_FULL`
(`commitOk`), `PENDING` (`releaseOk`), `TAKEN` (`poolNextOk`), and the states that the witnesses of
the interleaved calls make. `bounded` and the chain of `LONG_CHAIN` are literals themselves. -/

#guard [(ONE, 1), (TWO, 2), (LARGE, 1024)].all fun (s, pages) =>
  s == withSpace F ⟨⟨[⟨0x4040000000, pages, 0, .live⟩], [], none⟩, [], 30, false, 0, 0⟩
#guard ADJACENT == withSpace F
  ⟨⟨[⟨0x4040000000, 1, 0, .live⟩, ⟨0x4040001000, 1, 0, .live⟩], [], none⟩, [], 30, false, 0, 0⟩
#guard ONE_FULL == world 1 [1, 2, 3, 4, 5, 6, 7, 8] [⟨0, .committed⟩]
  ⟨[⟨0x4040000000, 1, 1, .live⟩], [0], none⟩ [⟨0x4040000, 0, .userReadWrite⟩] 32
#guard ADJACENT_FULL == world 2 [2, 3, 4, 5, 6, 7, 8] [⟨1, .committed⟩, ⟨0, .committed⟩]
  ⟨[⟨0x4040000000, 1, 1, .live⟩, ⟨0x4040001000, 1, 1, .live⟩], [0], none⟩
  [⟨0x4040001, 1, .userReadWrite⟩, ⟨0x4040000, 0, .userReadWrite⟩] 32
#guard COMMITTING == world 1 [1, 2, 3, 4, 5, 6, 7, 8] [⟨0, .committed⟩]
  ⟨[⟨0x4040000000, 1, 1, .live⟩], [0],
    some (.commit ⟨0x4040000000, 0x4040000, 0x4040001, 0⟩)⟩ [] 32
#guard COMMITTING_NEXT == world 2 [2, 3, 4, 5, 6, 7, 8] [⟨1, .committed⟩, ⟨0, .committed⟩]
  ⟨[⟨0x4040000000, 2, 2, .live⟩], [0],
    some (.commit ⟨0x4040000000, 0x4040001, 0x4040002, 1⟩)⟩ [⟨0x4040000, 0, .userReadWrite⟩] 32
#guard RELEASING == world 1 [1, 2, 3, 4, 5, 6, 7, 8] [⟨0, .committed⟩]
  ⟨[⟨0x4040000000, 1, 1, .pending 1⟩], [0],
    some (.release ⟨0x4040000000, 0x4040000, 0x4040001, 0⟩ false)⟩
  [⟨0x4040000, 0, .userReadWrite⟩] 32
#guard RELEASING_TWO == world 1 [1, 2, 3, 4, 5, 6, 7, 8] [⟨0, .committed⟩]
  ⟨[⟨0x4040000000, 2, 1, .pending 2⟩], [0],
    some (.release ⟨0x4040000000, 0x4040000, 0x4040002, 0⟩ false)⟩
  [⟨0x4040000, 0, .userReadWrite⟩] 32
#guard LAST_PAGE == world 1 [1, 2, 3, 4, 5, 6, 7, 8] [⟨0, .committed⟩]
  ⟨[⟨0x4040000000, 65, 1, .live⟩], [0], none⟩ [⟨0x4040040, 0, .userReadWrite⟩] 32
#guard AT_LIMIT == withQuota (world 1 [1, 2, 3, 4, 5, 6, 7, 8] [⟨0, .committed⟩]
  ⟨[⟨0x4040000000, 2, 1, .live⟩], [0], none⟩ [⟨0x4040000, 0, .userReadWrite⟩] 32)
  ⟨2, 1, 0⟩ ⟨4, 0, 0⟩
#guard FIRST_AND_LAST == world 2 [2, 3, 4, 5, 6, 7, 8] [⟨1, .committed⟩, ⟨0, .committed⟩]
  ⟨[⟨0x4040000000, 65, 2, .live⟩], [0], none⟩
  [⟨0x4040040, 1, .userReadWrite⟩, ⟨0x4040000, 0, .userReadWrite⟩] 32
#guard wasReset F == withSpace F ⟨⟨[], [], none⟩, [], 1, true, 0, 0⟩

/-- `LOADED` and, after the reset, `DYING`, by the leaves, the tables and the reset of P. -/
def loadedWith (leaves : List Leaf) (tables : Nat) (reset : Bool) : State :=
  { withSpace (withQuota F ⟨9, 1, 0⟩ ⟨4, 1, 0⟩)
      ⟨⟨[⟨0x4040000000, 1, 1, .live⟩], [0], none⟩, leaves, tables, reset, 0, 0⟩ with
    pool := ⟨0x100000, 9, [2, 3, 4, 5, 6, 7, 8], [[⟨1, .committed⟩, ⟨0, .loaded⟩], [], []]⟩
    contents := [5, 6, 0, 0, 0, 0, 0, 0, 0] }

#guard LOADED == loadedWith [⟨0x4040000, 1, .userReadWrite⟩] 32 false
#guard DYING == loadedWith [] 1 true

/-! ### A revocation that another process interrupts -/

/-- P, whose tables have been reset, with 65 committed pages on the 65 frames of the pool, the last
of them at the head of its chain, and Q with a region of one page. -/
def FULL_POOL : State :=
  let s := committed (reserved (start 65 2 65 65) 0x4040000000 65) 0x4040000000 65
  wasReset (post (s.reserve Q 0x4040000000 1 false))

/-- A step of the revocation of P in `FULL_POOL` whose first frame, once it has returned, Q takes
with a commit: the plans of the commit; those of the rest of the step, what ends it and the state
after it. -/
def interruptedStep : Except Error (List Plan × List Plan × Step × State) := do
  let (s, _) ← FULL_POOL.revokeStep P
  let (s, step) ← s.acknowledge P
  let (mapped, _, s) ← toEnd Q 1 (s.commit Q 0x4040000000 1 false)
  let (zeroed, last, s) ← toEnd P 64 (.ok (s, step))
  pure (mapped, zeroed, last, s)

-- The step returns its 64 frames, 64 to 1, and the last frame of P is left for the next one: the
-- commit of Q took a frame that had returned, and the rest of the step neither returns that frame
-- again nor takes one more in its place.
#guard match interruptedStep with
  | .ok (mapped, zeroed, last, s) =>
    mapped == [Plan.map 0x4040000000 64 .userReadWrite] &&
      zeroed == (List.range 63).map (fun k => Plan.zero (63 - k)) && last == .again &&
      s.pool.chains == [[⟨0, .committed⟩], [⟨64, .committed⟩], []] &&
      s.pool.stack == List.range' 1 63 && (s.spaceAt 0).head.cursor == none && holds s
  | .error _ => false

/-! ## Between the plans of an operation

The invariants on the states in which an operation has a plan in flight or in which the tables of a
process have been reset, where a count or a frame is not that of the mapped pages. -/

/-- The commit of the 2 pages of `TWO` after its write-back; and after the acknowledgement of the
map of its first page. -/
def COMMIT_FIRST : State := post (TWO.commit P 0x4040000000 2 false)
@[inherit_doc COMMIT_FIRST] def COMMIT_SECOND : State := acknowledged COMMIT_FIRST 1

/-- A commit of 2 pages keeps the invariants after its write-back, when none of its pages is mapped,
and after its first acknowledgement, when the first is: the count is 2 in both, that of the frames
that the pages hold, mapped or in transit. -/
theorem commitInFlightHolds :
    COMMIT_FIRST.Holds ∧ COMMIT_SECOND.Holds ∧
      (COMMIT_FIRST.spaceAt 0).leaves = [] ∧
      (COMMIT_SECOND.spaceAt 0).leaves = [⟨0x4040000, 0, .userReadWrite⟩] ∧
      (COMMIT_FIRST.spaceAt 0).head = ⟨[⟨0x4040000000, 2, 2, .live⟩], [0],
        some (.commit ⟨0x4040000000, 0x4040000, 0x4040002, 0⟩)⟩ ∧
      (COMMIT_SECOND.spaceAt 0).head = ⟨[⟨0x4040000000, 2, 2, .live⟩], [0],
        some (.commit ⟨0x4040000000, 0x4040001, 0x4040002, 1⟩)⟩ :=
  ⟨holds_sound (by decide +kernel), holds_sound (by decide +kernel), by decide +kernel⟩

/-- The `mprotect` of the page of `ONE_FULL` to read-only, between its unmap and its map; and the
same with no 2 MiB slot recorded in the VM head, a state that no step makes. -/
def REMAPPING : State := acknowledged (post (ONE_FULL.mprotect P 0x4040000000 1 1 false)) 1
@[inherit_doc REMAPPING] def UNRECORDED : State := REMAPPING.changeHead 0 ({ · with slots := [] })

/-- An `mprotect` keeps the invariants between its two plans: the page is not mapped, its frame is
on the chain of P, and the usage and the count are 1. Without the slot of the page in the VM head,
which the map is to use, the cursor alone is not settled, and the other ten invariants hold; and
after the map the tables are not counted, so none of the ten excludes such a state. -/
theorem mprotectBetweenPlansHolds :
    REMAPPING.Holds ∧
      REMAPPING = world 1 [1, 2, 3, 4, 5, 6, 7, 8] [⟨0, .committed⟩]
        ⟨[⟨0x4040000000, 1, 1, .live⟩], [0],
          some (.mprotect ⟨0x4040000000, 0x4040000, 0x4040001, 0⟩ .userReadOnly true)⟩ [] 32 ∧
      UNRECORDED.WellFormed ∧ UNRECORDED.RegionsDisjoint ∧ UNRECORDED.OneHolder ∧
      UNRECORDED.FreeFramesZero ∧ UNRECORDED.LeavesHeld ∧ UNRECORDED.CommittedMapped ∧
      UNRECORDED.CountsExact ∧ UNRECORDED.UsageCounted ∧ UNRECORDED.TablesCounted ∧
      UNRECORDED.PendingSwept ∧ ¬UNRECORDED.CursorSettled ∧
      (UNRECORDED.acknowledge P).map (·.2) = .ok .done ∧
      ¬(acknowledged UNRECORDED 1).TablesCounted :=
  ⟨holds_sound (by decide +kernel), by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

/-- P after the reset of its tables with a private page on frame 0 and 2 committed pages on the
frames 1 and 2; and the same once the first step of its revocation has returned frame 2. -/
def RESET : State :=
  wasReset (committed (reserved (takes (loading F 1) 1) 0x4040000000 2) 0x4040000000 2)
@[inherit_doc RESET] def RESET_RETURNED : State := acknowledged (post (RESET.revokeStep P)) 1

/-- A process whose tables have been reset keeps the invariants with no mapped page, though the
count of its region is 2 and its slot is recorded; and so it does once a frame has returned, which
changes neither. -/
theorem resetCountHolds :
    RESET.Holds ∧ RESET_RETURNED.Holds ∧
      RESET.spaceAt 0 = ⟨⟨[⟨0x4040000000, 2, 2, .live⟩], [0], none⟩, [], 1, true, 0, 0⟩ ∧
      RESET_RETURNED.spaceAt 0 =
        ⟨⟨[⟨0x4040000000, 2, 2, .live⟩], [0], some (.revoke 1 63)⟩, [], 1, true, 0, 0⟩ ∧
      RESET_RETURNED.pool.chainAt 0 = [⟨1, .committed⟩, ⟨0, .loaded⟩] ∧
      RESET_RETURNED.pool.stack = [2, 3, 4, 5, 6, 7, 8] :=
  ⟨holds_sound (by decide +kernel), holds_sound (by decide +kernel), by decide +kernel⟩

/-! ## The premises of the other components -/

/-- Two premises of the steps of other components refuse what the composed layer of the objects
component allows. The boot of the root is possible with the limit of committed pages of the
`Config`, here 20, and with no other; the root then has that limit and no usage, and its space is
`Regions::new()`, the root table alone and its 3 private pages. And the reap of P, whose tables have
been reset and whose capability slots are credited, is not possible while the region table still has
a row, here without a committed page; it is once `revoke_step` has freed it. -/
theorem premisesRefuse :
    let start := State.init (Kernel.init TABLE) F.config 0x100000 (List.replicate 9 0)
    let boot (limit : UInt64) := start.other (.kernel (.bootRoot limit 16 3 2 false))
    let reap : Krepi.Spec.Objects.Action := .reap P THREAD .ordinary false
    boot 19 = none ∧ boot 21 = none ∧
      (boot 20).map (fun s => ((s.recordAt 2).get .committedPages, s.spaceAt 2)) =
        some (⟨20, 0, 0⟩, ⟨⟨[], [], none⟩, [], 1, false, 0, 3⟩) ∧
      ([.reset P, .kernel (.count P .capabilitySlots 2 .credit false)].foldlM State.other ONE).map
          (fun s => ((s.kernel.apply reap).any (·.isOk), (s.other (.kernel reap)).isSome,
            ((post (s.revokeStep P)).other (.kernel reap)).isSome)) =
        some (true, false, true) := by
  decide +kernel

/-! ## The properties apply -/

/-- `TWO_FULL` with bytes in both frames; and its decommit of page 0 with the zero plan in
flight. -/
def FILLED : State := { TWO_FULL with contents := [5, 6, 0, 0, 0, 0, 0, 0, 0] }
@[inherit_doc FILLED] def ZEROING : State :=
  acknowledged (post (FILLED.decommit P 0x4040000000 1 false)) 1

/-- `COMMIT_FIRST` with a region of Q of one page. -/
def BESIDE : State := post (COMMIT_FIRST.reserve Q 0x4040000000 1 false)

/-- The premises of each property of the component hold together with a call of which its conclusion
speaks, and the call gives the result of its witness, a literal of the contract. In turn: a
`reserve` at an address and one with the address 0 (`ReservePlaces`); a commit of 2 pages
(`CommitMapsZeroPages`; `NeverExecutable`, for its plans); a decommit and an `mprotect`
(`RangesChangeAsAsked`); the acknowledgement of a zero plan (`FramesReturnZeroed`); a release that
gives `Again`, its next call and a step of a revocation (`LongOperationsComplete`); a commit with
too few free frames (`ErrorsAsListed`); and a commit of Q while one of P is in progress
(`WritesWithin`). -/
theorem propertiesApply :
    (F.Holds ∧ F.Running P ∧ (F.reserve P 0x4040001000 1 false).map (·.2) = .ok 0x4040001000) ∧
      ((reserved F 0x4040001000 1).Holds ∧ (reserved F 0x4040001000 1).Running P ∧
        ((reserved F 0x4040001000 1).reserve P 0 2 false).map (·.2) = .ok 0x4040002000) ∧
      (TWO.Holds ∧ TWO.Running P ∧
        (run (TWO.commit P 0x4040000000 2 false) 3).1 =
          [.plan (.map 0x4040000000 0 .userReadWrite), .plan (.map 0x4040001000 1 .userReadWrite),
            .done]) ∧
      (FILLED.Holds ∧ FILLED.Running P ∧
        (run (FILLED.decommit P 0x4040000000 1 false) 3).1 =
          [.plan (.unmap 0x4040000000), .plan (.zero 0), .done] ∧
        (run (FILLED.mprotect P 0x4040000000 2 1 false) 5).1 =
          [.plan (.unmap 0x4040000000), .plan (.map 0x4040000000 0 .userReadOnly),
            .plan (.unmap 0x4040001000), .plan (.map 0x4040001000 1 .userReadOnly), .done]) ∧
      (ZEROING.Holds ∧ ZEROING.contents = [5, 6, 0, 0, 0, 0, 0, 0, 0] ∧
        (ZEROING.acknowledge P).map (fun (s, step) => (s.pool.stack, s.contents, step)) =
          .ok ([0, 2, 3, 4, 5, 6, 7, 8], [0, 6, 0, 0, 0, 0, 0, 0, 0], .done)) ∧
      (LAST_PAGE.Holds ∧ LAST_PAGE.Running P ∧
        (LAST_PAGE.release P 0x4040000000 false).map (·.2) = .ok .again) ∧
      (PENDING.Holds ∧ PENDING.Running P ∧
        (run (PENDING.release P 0x4040000000 false) 3).1 =
          [.plan (.unmap 0x4040040000), .plan (.zero 0), .done]) ∧
      (DYING.Holds ∧ DYING.Reset P ∧
        (run (DYING.revokeStep P) 3).1 = [.plan (.zero 1), .plan (.zero 0), .again]) ∧
      ((withFrames TWO 1).Holds ∧ (withFrames TWO 1).Running P ∧
        (withFrames TWO 1).commit P 0x4040000000 2 false = .error .outOfPages) ∧
      BESIDE.Holds ∧ BESIDE.Running Q ∧
        (BESIDE.commit Q 0x4040000000 1 false).map
            (fun (s, step) => (s.spaceAt 0, s.pool.chainAt 0, step)) =
          .ok (⟨⟨[⟨0x4040000000, 2, 2, .live⟩], [0],
              some (.commit ⟨0x4040000000, 0x4040000, 0x4040002, 0⟩)⟩, [], 32, false, 0, 0⟩,
            [⟨1, .committed⟩, ⟨0, .committed⟩], .plan (.map 0x4040000000 2 .userReadWrite)) :=
  ⟨⟨holds_sound (by decide +kernel), by decide +kernel⟩,
    ⟨holds_sound (by decide +kernel), by decide +kernel⟩,
    ⟨holds_sound (by decide +kernel), by decide +kernel⟩,
    ⟨holds_sound (by decide +kernel), by decide +kernel⟩,
    ⟨holds_sound (by decide +kernel), by decide +kernel⟩,
    ⟨holds_sound (by decide +kernel), by decide +kernel⟩,
    ⟨holds_sound (by decide +kernel), by decide +kernel⟩,
    ⟨holds_sound (by decide +kernel), by decide +kernel⟩,
    ⟨holds_sound (by decide +kernel), by decide +kernel⟩,
    holds_sound (by decide +kernel), by decide +kernel⟩

end Krepi.SpecTests.Vm
