module

public import Krepi.Spec.Vm.Acknowledge

/-!
# VM: the calls, the steps of other components and the reachable states

The transitions of the state, on which the invariants of the component are stated without
a premise: the calls of its eight entries that write the state (`Call`), each with the
premise that its composer guarantees, and the steps of other components on the fields that
they share with it (`Other`). A call that fails changes nothing, so it is no transition,
and a fault-injection point only makes a call fail.

**The steps of other components.** The state holds abstractions of fields that belong to
other components (`Krepi.Spec.Vm.State`), which those components change by these steps:

- `kernel`, a step of the composed layer of the objects component that another component
  composes, but for the two counted items of this one: the boot of the root and the
  creation of a process, transactions of the creation component, which write
  `Regions::new()` into the VM head of the new process and charge its private pages, and
  whose first plan fills its table segment; the reap of a process, of the lifecycle
  component; and the creations and releases of endpoints and notifications and the counts
  of capability slots, which touch no field of this one;
- `tables`, `copy` and `mapLoaded`, the plans of a creation after its takes: those of
  `clone_kernel_from` and of `map_page` take tables of the segment, `Copy` writes the
  bytes of the file into a private page, and `map_page` maps a private page of the child
  once, below the VM window. A page of the boot bundle and a private page of the root, in
  its private allocation, are no frames of the pool: to map one takes tables alone;
- `write`, a store of a thread at EL0 to a page that is writable there;
- `reset`, the reset of the lower tables of a process in its destruction, of the lifecycle
  component: no page stays mapped and the root table alone stays in use, while the VM head
  and the chain stay as they are until the revocation.

A step is at least as wide as what its component does. Its premises are those that make it
that step, such as a page that is writable where EL0 writes, and those that the rules of
this component rely on; the other checks of its component, such as the free frames that a
creation finds for its private pages or the state Dead of a process that is reaped, only
leave fewer steps. The specifications of the lifecycle component and of the composition of
the kernel are to align their transactions with these steps.
-/

@[expose] public section

namespace Krepi.Spec.Vm

open Krepi.Spec.Objects (Capacities Kernel ObjectRef ObjectTable Storage)
open Krepi.Spec.PageTables (MAX_BITS PAGE_SIZE)

/-! ## The calls of the entries -/

/-- A call of an entry that writes the state, with its arguments and no fault-injection
point. -/
inductive Call where
  | take (process : ObjectRef)
  | reserve (process : ObjectRef) (address pages : UInt64)
  | commit (process : ObjectRef) (address pages : UInt64)
  | decommit (process : ObjectRef) (address pages : UInt64)
  | mprotect (process : ObjectRef) (address pages protection : UInt64)
  | release (process : ObjectRef) (address : UInt64)
  | acknowledge (process : ObjectRef)
  | revokeStep (process : ObjectRef)
  deriving DecidableEq, Repr, Inhabited

/-- The entry of a call. -/
def Call.entry : Call → EntryPoint
  | .take .. => .take
  | .reserve .. => .reserve
  | .commit .. => .commit
  | .decommit .. => .decommit
  | .mprotect .. => .mprotect
  | .release .. => .release
  | .acknowledge .. => .acknowledge
  | .revokeStep .. => .revokeStep

/-- The premise of a call, which its composer guarantees: that of `Pool::take`, of an
operation and of `revoke_step`. An `acknowledge` has none on the state: its premise is
that the plan in flight has been executed. -/
abbrev State.Permits (s : State) : Call → Prop
  | .take p => s.Loading p
  | .reserve p .. | .commit p .. | .decommit p .. | .mprotect p .. | .release p .. => s.Running p
  | .acknowledge _ => True
  | .revokeStep p => s.Reset p

/-- The state after a call, without what it gives, or its error. -/
def State.call (s : State) : Call → Except Error State
  | .take p => (s.take p).map (·.1)
  | .reserve p a n => (s.reserve p a n false).map (·.1)
  | .commit p a n => (s.commit p a n false).map (·.1)
  | .decommit p a n => (s.decommit p a n false).map (·.1)
  | .mprotect p a n m => (s.mprotect p a n m false).map (·.1)
  | .release p a => (s.release p a false).map (·.1)
  | .acknowledge p => (s.acknowledge p).map (·.1)
  | .revokeStep p => (s.revokeStep p).map (·.1)

/-- A successful call of the entry `e` from `s` to `s'`, with any arguments that satisfy
its premise. -/
def State.StepBy (e : EntryPoint) (s s' : State) : Prop :=
  ∃ c : Call, c.entry = e ∧ s.Permits c ∧ s.call c = .ok s'

/-! ## The steps of other components -/

/-- A step of another component on the fields that it shares with this one. -/
inductive Other where
  | kernel (action : Objects.Action)
  | tables (process : ObjectRef) (n : Nat)
  | copy (process : ObjectRef) (frame bytes : Nat)
  | mapLoaded (process : ObjectRef) (page frame : Nat)
  | write (process : ObjectRef) (page bytes : Nat)
  | reset (process : ObjectRef)
  deriving DecidableEq, Repr

/-- Whether a step of the composed layer of the objects component is one of another
component: the boot of the root with the limit of committed pages of the `Config`, which
it passes to `root_limits` (`Quotas`); the reap of a process whose revocation has
completed, which has left `Regions::new()` in its VM head; and no count of the committed
pages or of the loaded pages, which the entries of this component make. -/
def State.admits (s : State) : Objects.Action → Bool
  | .bootRoot committed .. => committed.toNat == s.config.rootVmPages.toNat
  | .reap target .. => (s.spaceAt target.slot.toNat).head == .new
  | .count _ .committedPages .. | .count _ .loadedPages .. => false
  | .count _ .capabilitySlots .. | .create .. | .spawn .. | .releaseObject .. => true

/-- The space of the process that a step of the objects component creates:
`Regions::new()`, the root table alone in use, and the private pages that it charges,
those of a child not yet taken from the pool and those of the root outside it. The other
steps create no process. The segment of a slot that no process has used is zero, its
record of the tables in use with it; the root table counts here from the start, and
`clone_kernel_from`, the first plan, writes the record. -/
def Space.created : Objects.Action → Space
  | .bootRoot _ _ pages _ _ => ⟨.new, [], 1, false, 0, pages.toNat⟩
  | .spawn _ _ pages _ _ => ⟨.new, [], 1, false, pages.toNat, 0⟩
  | .create .. | .releaseObject .. | .reap .. | .count .. => .empty

/-- The space of process slot `i` after a step of the objects component that leaves `k`:
that of a created process when the step occupies the slot, the empty one when it releases
it, and otherwise `x`, that from before. -/
def State.spaceAfter (s : State) (action : Objects.Action) (k : Kernel) (i : Nat) (x : Space) :
    Space :=
  match s.occupied i, { s with kernel := k }.occupied i with
  | false, true => .created action
  | true, false => .empty
  | false, false | true, true => x

/-- The premise of the plans of a creation and of a reset: the reference of the process
resolves, its tables have not been reset, and no plan of this component is in flight in
its VM head. The operations of a child have not started, and the thread of a process that
is destroyed is removed between two transitions, where the cursor is empty. -/
abbrev State.Idle (s : State) (process : ObjectRef) : Prop :=
  s.Running process ∧ (s.spaceAt process.slot.toNat).head.inFlight = false

/-- Whether the frame `f` is a loaded frame of the process of slot `i` that no page of it
maps. -/
def State.unmapped (s : State) (i f : Nat) : Bool :=
  s.pool.kindOf i f == some .loaded && !(s.spaceAt i).leaves.any (·.frame == f)

/-- The state after a step of another component, none when its premises do not hold or it
fails. -/
def State.other (s : State) : Other → Option State
  | .kernel a =>
    match s.kernel.apply a with
    | some (.ok k) =>
      if s.admits a then
        some { s with kernel := k, spaces := s.spaces.mapIdx (s.spaceAfter a k) }
      else none
    | some (.error _) | none => none
  | .tables p n =>
    let i := p.slot.toNat
    if s.Idle p ∧ (s.spaceAt i).tables + n ≤ TABLES_PER_SPACE then
      some (s.changeSpace i fun x => { x with tables := x.tables + n })
    else none
  | .copy p f bytes =>
    if s.Idle p ∧ s.unmapped p.slot.toNat f then
      some { s with contents := s.contents.set f bytes }
    else none
  | .mapLoaded p page f =>
    let i := p.slot.toNat
    if s.Idle p ∧ s.unmapped i f ∧ addressOf page < WINDOW.start ∧
        (s.spaceAt i).leafAt page = none then
      some (s.changeSpace i (·.map ⟨page, f, .userReadWrite⟩))
    else none
  | .write p page bytes =>
    match (s.spaceAt p.slot.toNat).leafAt page with
    | some l =>
      if s.Running p ∧ l.kind = .userReadWrite then
        some { s with contents := s.contents.set l.frame bytes }
      else none
    | none => none
  | .reset p =>
    if s.Idle p then
      some (s.changeSpace p.slot.toNat fun x => { x with leaves := [], tables := 1, reset := true })
    else none

/-- A step of another component from `s` to `s'`. -/
def State.OtherStep (s s' : State) : Prop := ∃ o : Other, s.other o = some s'

/-! ## The reachable states -/

/-- The states before the boot of the root: an object table that `ObjectTable::new`
builds, the `Config` that `check_config` gives for its process capacity, and the pool that
`Pool::new` gives for a range that the boot wiring has carved and zeroed, whose start is a
multiple of 4096 and whose end is within the physical addresses. -/
inductive State.Initial : State → Prop
  | new {capacities : Capacities} {first : UInt64} {storage : Storage} {table : ObjectTable}
      {record : List UInt8} {config : Config} {base : UInt64} :
      ObjectTable.new capacities first storage = .ok table →
      checkConfig record capacities.record.processes = .ok config →
      base.toNat % PAGE_SIZE = 0 →
      base.toNat + PAGE_SIZE * config.poolPages.toNat ≤ 2 ^ MAX_BITS →
      State.Initial
        (.init (.init table) config base (List.replicate config.poolPages.toNat 0))

/-- The reachable states: the states before the boot of the root, and every state that a
successful call of an entry or a step of another component reaches from a reachable one,
in any order. -/
inductive State.Reachable : State → Prop
  | init {s : State} : s.Initial → s.Reachable
  | entry {s s' : State} {e : EntryPoint} : s.Reachable → State.StepBy e s s' → s'.Reachable
  | other {s s' : State} : s.Reachable → s.OtherStep s' → s'.Reachable

end Krepi.Spec.Vm
