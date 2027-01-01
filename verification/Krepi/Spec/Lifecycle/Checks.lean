module

public import Krepi.Spec.Lifecycle.State
public import Krepi.Spec.Capabilities.Lookup

/-!
# Lifecycle: the checks

What the entries of the component check before they write, in the order of their rules
(`docs/domains/objects-capabilities/lifecycle/contract.md`, `Errors`): the lookup of a
handle, the two lookups of `watch`, the resolution of the reference of a target, whether
it is dying, and whether a plan of the working process is in flight. The working process
is found by the descent of `Children`, Phase 7. A check writes nothing.

The descent follows the first child while the process reached is dying in phase 7 and has
one. It ends in a chain that `init` and the reap have built, since every process has a
finite set of descendants; the definition reads at most one slot for each process slot and
gives `Error.broken` when it would read more.
-/

@[expose] public section

namespace Krepi.Spec.Lifecycle

open Krepi.Spec.Objects (ObjectRef)
open Krepi.Spec.Capabilities (Use)

/-! ## Handles -/

/-- The lookup of the handle `h` of the process `caller` for the operation `u`, by the
capabilities component: the object of the capability. -/
def State.lookup (s : State) (caller : ObjectRef) (h : UInt64) (u : Use) :
    Except Error ObjectRef :=
  match s.caps.state.lookupFor caller h u with
  | .ok found => .ok found.object
  | .error e => .error (.ofLookup e)

/-- The two lookups of `watch`: `process` with OBSERVE and `notification` with SIGNAL.
When both fail, the error of the earlier place decides, and at the same place that of
`process` (`Death notifications`, The call). -/
def State.lookupBoth (s : State) (caller : ObjectRef) (process notification : UInt64) :
    Except Error (ObjectRef × ObjectRef) :=
  both (s.lookup caller process .subscribe) (s.lookup caller notification .signal)

/-! ## The target of a destruction -/

/-- The resolution of the reference `p` as that of a process: its slot, or `WrongPool` or
`StaleReference`. -/
def State.resolve (s : State) (p : ObjectRef) : Except Error Nat :=
  match s.table.resolve p .process with
  | .ok _ => .ok p.slot.toNat
  | .error e => .error (.ofResolve e)

/-- The slot of the process `p`, which is live (`WrongPool`, `StaleReference`) and dying
(`InvalidState`). -/
def State.dying (s : State) (p : ObjectRef) : Except Error Nat := do
  let i ← s.resolve p
  if (s.recordAt i).state ≠ .dying then throw .invalidState
  pure i

/-- The process where a descent stops (`Children`, Phase 7), by its slot, with the one
before it on the path, its owner, which the target itself has none of. -/
structure Reached where
  process : Nat
  above : Option Nat
  deriving DecidableEq, Repr, Inhabited

/-- The child that a descent takes at process slot `i`: the first, while the process is
dying in phase 7. -/
def State.below (s : State) (i : Nat) : Option Nat :=
  let r := s.recordAt i
  if r.state == .dying && r.progress == some .children then r.firstChild else none

/-- The descent from process slot `i`, whose owner on the path is `above`, over at most
`n` slots. -/
def State.descendFrom (s : State) : Nat → Nat → Option Nat → Except Error Reached
  | 0, _, _ => .error (.broken .lifecycle)
  | n + 1, i, above =>
    match s.below i with
    | some c => s.descendFrom n c (some i)
    | none => .ok ⟨i, above⟩

/-- The descent of a step from its target in process slot `i`. -/
def State.descend (s : State) (i : Nat) : Except Error Reached :=
  s.descendFrom (s.table.capacity .process) i none

/-! ## The thread of a process -/

/-- The slot of the thread of the process `p`, which every process has until its reap
(`Terms`, Process and thread). -/
def State.thread (s : State) (p : ObjectRef) : Except Error Nat :=
  match s.threadOf p with
  | some t => .ok t
  | none => .error (.broken .lifecycle)

end Krepi.Spec.Lifecycle
