module

public import Krepi.Spec.Lifecycle.Destroy
public import Krepi.Spec.Lifecycle.Acknowledge
public import Krepi.Spec.Lifecycle.Reap
public import Krepi.Spec.Lifecycle.Observe

/-!
# Lifecycle: the shared fields as transactions that hold a token

The three rows of the contract's `State fields`
(`docs/domains/objects-capabilities/lifecycle/contract.md`), all of the class shared and
each under the token of the process slot that holds the field:

- the `state`, `reason`, `code` and `fault` of a process, which `init` writes, the
  transaction that leaves Alive in `exit`, `fault`, `kill` and `destroy_step`, the step
  that makes the process dead, and the reap;
- its `watches`, which `watch` writes and the transaction that leaves Alive clears;
- its `progress`, which that transaction sets to phase 1, and which each step of the
  destruction and each `acknowledge` advances.

`init` and the reap write the three rows together. A step of `kill`, `destroy_step` or
`acknowledge` reads the state and the progress of each process on the path of its descent
and writes them for the last one, its working process, so it takes the tokens of all of
them. A target whose reference does not resolve has no token to take: the entry gives its
error from the object table.

Every entry that writes one of these fields is here a transaction that takes, during its
checks, the tokens of the process slots that it names and releases them after its
write-back. A transaction whose tokens do not cover one of its slots is not enabled and
gives none. With one CPU the executing CPU holds every token, `Tokens.executing`, so every
transaction is the entry itself. The tokens of the fields of the other components, the
links of the chain of children among them, are those that their specifications state.
`is_alive` and `query` write nothing and are no transactions here.
-/

@[expose] public section

namespace Krepi.Spec.Lifecycle

open Krepi.Spec.Objects (ObjectRef Owner)
open Krepi.Spec.Capabilities (Use)

/-! ## Tokens -/

/-- The tokens that a transaction holds: those of the process slots. -/
structure Tokens where
  process : Nat → Bool

/-- The tokens that the executing CPU holds with one CPU: every token. -/
def Tokens.executing : Tokens := ⟨fun _ => true⟩

/-- A transaction under tokens: the result of the entry when the tokens cover every
process slot that it names, none otherwise. -/
def Tokens.hold (tok : Tokens) (slots : List Nat) (result : α) : Option α :=
  if slots.all tok.process then some result else none

/-! ## The process slots of a transaction -/

/-- The process slots on the path of the descent from slot `i`, itself first and the
working process last, at most `n`. -/
def State.pathFrom (s : State) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, i =>
    i :: match s.below i with
      | some c => s.pathFrom n c
      | none => []

/-- The slots of a step of the destruction of `target` and of the acknowledgement of its
plan: those on the path of its descent. -/
def State.stepSlots (s : State) (target : ObjectRef) : List Nat :=
  if s.live target then s.pathFrom (s.table.capacity .process) target.slot.toNat else []

/-- The slot of the process that the handle `h` names, for an operation that acts on it
alone, none when the lookup fails. -/
def State.handleSlots (s : State) (caller : ObjectRef) (h : UInt64) (u : Use) : List Nat :=
  match s.lookup caller h u with
  | .ok target => [target.slot.toNat]
  | .error _ => []

/-- The slots of a kill: those of a step of the destruction of its target, which for a
target that is not dying is its own slot, none when the lookup fails. -/
def State.killSlots (s : State) (caller : ObjectRef) (h : UInt64) : List Nat :=
  match s.lookup caller h .kill with
  | .ok target => s.stepSlots target
  | .error _ => []

/-! ## The entries under tokens -/

/-- `init` under tokens, in the write set of the creation that calls it. -/
def State.initUnder (tok : Tokens) (s : State) (process : ObjectRef) (owner : Owner) :
    Option State :=
  tok.hold [process.slot.toNat] (s.init process owner)

/-- `exit` under tokens. -/
def State.exitUnder (tok : Tokens) (s : State) (caller : Ipc.Party) (code now : UInt64)
    (armed : Bool) : Option (Except Error (State × Step)) :=
  tok.hold [caller.process.slot.toNat] (s.exit caller code now armed)

/-- `fault` under tokens. -/
def State.faultUnder (tok : Tokens) (s : State) (process : ObjectRef) (record : FaultRecord)
    (now : UInt64) (armed : Bool) : Option (Except Error (State × Step)) :=
  tok.hold [process.slot.toNat] (s.fault process record now armed)

/-- `kill` under tokens. -/
def State.killUnder (tok : Tokens) (s : State) (caller : Ipc.Party) (process now : UInt64)
    (armed : Bool) : Option (Except Error (State × Step)) :=
  tok.hold (s.killSlots caller.process process) (s.kill caller process now armed)

/-- `destroy_step` under tokens. -/
def State.destroyStepUnder (tok : Tokens) (s : State) (target : ObjectRef) (now : UInt64)
    (armed : Bool) : Option (Except Error (State × Step)) :=
  tok.hold (s.stepSlots target) (s.destroyStep target now armed)

/-- `acknowledge` under tokens. -/
def State.acknowledgeUnder (tok : Tokens) (s : State) (target : ObjectRef) :
    Option (Except Error (State × Step)) :=
  tok.hold (s.stepSlots target) (s.acknowledge target)

/-- `reap` under tokens. -/
def State.reapUnder (tok : Tokens) (s : State) (caller : Ipc.Party) (process now : UInt64)
    (armed : Bool) : Option (Except Error State) :=
  tok.hold (s.handleSlots caller.process process .reap) (s.reap caller process now armed)

/-- `watch` under tokens. -/
def State.watchUnder (tok : Tokens) (s : State) (caller : Ipc.Party)
    (process notification bits : UInt64) (armed : Bool) : Option (Except Error State) :=
  tok.hold (s.handleSlots caller.process process .subscribe)
    (s.watch caller process notification bits armed)

end Krepi.Spec.Lifecycle
