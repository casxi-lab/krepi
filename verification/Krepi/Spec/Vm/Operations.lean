module

public import Krepi.Spec.Vm.Checks

/-!
# VM: the five operations

`vm::reserve`, `vm::commit`, `vm::decommit`, `vm::mprotect` and `vm::release`
(`docs/domains/memory/vm/contract.md`, `VM window and regions`, `Commit`, `Decommit`,
`Protection and W^X` and `Two-phase release`), each a function of the state, the reference
of the process of the calling thread and the arguments of the call.

An operation makes all its checks, in the order of its rule section, before its first
write. Its write-back is one step of the state, which holds the charge, the count of the
region, the slots with a table, the number of tables and the cursor; a commit then takes
its frames from the pool; and only then comes the first plan, which is always that of the
cursor in the new state. The later plans come from `acknowledge`. A `reserve` gives no
plan and its result at once.

An error carries no state, since a refused operation changes nothing. `armed` is an armed
fault-injection point of a test build, which refuses with `InjectedFault` exactly the
calls that would otherwise succeed with a write set (`Check and execute`); an `mprotect`
that changes no page has none.

A call of a long operation, `release`, is one step of it: every step that does not
complete the region ends with `Again`, its progress in the row.
-/

@[expose] public section

namespace Krepi.Spec.Vm

open Krepi.Spec.Objects (CountedItem Direction ObjectRef)

/-! ## Writes that the entries share -/

/-- The state with the region table of process slot `i` changed. -/
def State.changeHead (s : State) (i : Nat) (f : Regions → Regions) : State :=
  s.changeSpace i fun x => { x with head := f x.head }

/-- The state with the cursor `c` in the VM head of process slot `i`, and the plan that is
then in flight. -/
def State.give (s : State) (i : Nat) (c : Cursor) : State × Step :=
  (s.changeHead i ({ · with cursor := some c }), .plan c.plan)

/-- The state with no operation in progress in process slot `i`, and what the call then
gives, `Again` or the result. -/
def State.settle (s : State) (i : Nat) (step : Step) : State × Step :=
  (s.changeHead i ({ · with cursor := none }), step)

/-- The step `count` of the composed layer of the objects component: `n` pages of the item
of the process, charged or credited in the ordinary class. -/
def State.count (s : State) (process : ObjectRef) (item : CountedItem) (n : UInt64)
    (direction : Direction) : Except Error State :=
  match s.kernel.count process item n direction false with
  | .ok kernel => .ok { s with kernel }
  | .error e => .error (.ofObject e)

/-- The next page, from `page` to below `stop`, of the operation in progress on the region
that starts at `region`: the first committed page whose leaf `wanted` admits, with its
frame. There is none when `page` has reached `stop`, where the difference is 0. -/
def Space.next (x : Space) (wanted : Leaf → Bool) (region page stop : Nat) : Option Work :=
  (List.range' page (stop - page)).findSome? fun p =>
    ((x.leafAt p).filter wanted).map fun l => ⟨region, p, stop, l.frame⟩

/-! ## `reserve` -/

/-- `vm::reserve(address, pages)`: a live region without a committed page, and its
start. -/
def State.reserve (s : State) (process : ObjectRef) (address pages : UInt64) (armed : Bool) :
    Except Error (State × UInt64) := do
  checkPlacement WINDOW address pages
  let i ← s.resolve process
  let h := (s.spaceAt i).head
  h.checkIdle
  let start ← h.place WINDOW address pages
  s.checkRows h
  if armed then throw .injectedFault
  pure (s.changeHead i (·.insert ⟨start, pages.toNat, 0, .live⟩), UInt64.ofNat start)

/-! ## `commit` -/

/-- `n` takes of a committed frame for the process of slot `i`, each the top of the free
stack linked at the head of the chain; the checks of a commit find that many frames. -/
def Pool.takeCommitted (p : Pool) (i : Nat) : Nat → Pool
  | 0 => p
  | n + 1 =>
    match p.take i .committed with
    | some (_, p) => p.takeCommitted i n
    | none => p

/-- `vm::commit(address, pages)`: the write-back charges the pages, raises the count of
the region, and records the 2 MiB slots of the range, all the tables that they need and
the cursor of the first page, whose frame is the top of the free stack; the pool then
gives the frames, and the first plan maps the first page. -/
def State.commit (s : State) (process : ObjectRef) (address pages : UInt64) (armed : Bool) :
    Except Error (State × Step) := do
  checkRange WINDOW address pages
  let i ← s.resolve process
  let x := s.spaceAt i
  let r ← x.head.checkRegion address pages
  r.checkLive
  x.head.checkIdle
  x.checkNoneCommitted address pages
  s.checkQuota i pages
  s.checkCap i pages
  x.checkTables address pages
  let frame ← s.pool.checkFree pages
  let n := pages.toNat
  let first := pageOf address.toNat
  let cursor := Cursor.commit ⟨r.start, first, first + n, frame⟩
  -- The write-back.
  let s ← s.count process .committedPages pages .charge
  if armed then throw .injectedFault
  let s := s.changeSpace i fun x =>
    { x with
      head :=
        { x.head.change r.start ({ · with count := r.count + n }) with
          slots := x.head.slots ++ x.head.newSlots address.toNat n, cursor := some cursor }
      tables := x.tables + x.head.newTables address.toNat n }
  -- The takes, and then the first plan.
  pure ({ s with pool := s.pool.takeCommitted i n }, .plan cursor.plan)

/-! ## `decommit` -/

/-- `vm::decommit(address, pages)`: every page of the range is committed, so the first
plan removes the leaf of its first page. -/
def State.decommit (s : State) (process : ObjectRef) (address pages : UInt64) (armed : Bool) :
    Except Error (State × Step) := do
  checkRange WINDOW address pages
  let i ← s.resolve process
  let x := s.spaceAt i
  let r ← x.head.checkRegion address pages
  r.checkLive
  x.head.checkIdle
  x.checkAllCommitted address pages
  let first := pageOf address.toNat
  let some w := x.next (fun _ => true) r.start first (first + pages.toNat) | throw .notCommitted
  if armed then throw .injectedFault
  pure (s.give i (.decommit w false))

/-! ## `mprotect` -/

/-- `vm::mprotect(address, pages, protection)`: the first plan removes the leaf of the
first page whose kind is not the one requested; when every page has that kind, the result
is given at once, and nothing changes. -/
def State.mprotect (s : State) (process : ObjectRef) (address pages protection : UInt64)
    (armed : Bool) : Except Error (State × Step) := do
  checkRange WINDOW address pages
  checkProtection protection
  let i ← s.resolve process
  let x := s.spaceAt i
  let r ← x.head.checkRegion address pages
  checkExecute protection
  r.checkLive
  x.head.checkIdle
  x.checkAllCommitted address pages
  let kind := protectionKind protection
  let first := pageOf address.toNat
  match x.next (·.kind != kind) r.start first (first + pages.toNat) with
  | none => pure (s, .done)
  | some w =>
    if armed then throw .injectedFault
    pure (s.give i (.mprotect w kind false))

/-! ## `release` -/

/-- The number of its pages that the steps of the release of a region have examined, 0 for
a live one. -/
def Region.progress (r : Region) : Nat :=
  match r.phase with
  | .live => 0
  | .pending n => n

/-- The end of a step of the release of the region `r` of process slot `i`, once the frame
of every committed page of the step has returned: with the completion when the progress
has reached the end of the region or its count is 0, and the region leaves the table; with
`Again` otherwise. -/
def State.endRelease (s : State) (i : Nat) (r : Region) : State × Step :=
  if r.pages ≤ r.progress ∨ r.count = 0 then (s.changeHead i (·.remove r.start)).settle i .done
  else s.settle i .again

/-- `vm::release(address)`: one step of the release of the region that starts at
`address`. Its write-back marks the region pending and moves its progress past the pages
that the step examines, at most `RELEASE_BATCH`; the first plan removes the leaf of the
first committed page among them. A step without one gives no plan and ends here, and does
not look at the pages of the next. -/
def State.release (s : State) (process : ObjectRef) (address : UInt64) (armed : Bool) :
    Except Error (State × Step) := do
  checkStart WINDOW address
  let i ← s.resolve process
  let x := s.spaceAt i
  let r ← x.head.checkStarting address
  x.head.checkIdle
  if armed then throw .injectedFault
  let progress := min r.pages (r.progress + RELEASE_BATCH)
  let pending := { r with phase := .pending progress }
  let s := s.changeHead i (·.change r.start fun _ => pending)
  let first := pageOf r.start
  match x.next (fun _ => true) r.start (first + r.progress) (first + progress) with
  | none => pure (s.endRelease i pending)
  | some w => pure (s.give i (.release w false))

end Krepi.Spec.Vm
