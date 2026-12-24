module

public import Krepi.Spec.Dispatch.Syscall
public import Krepi.Spec.Dispatch.Operations
public import Krepi.SpecTests.Capabilities.Builder

/-!
# Dispatch: the builder of the specification tests

The dispatch table and the state on which the specification tests and the replay
of the frozen vectors of the module `dispatch` run, built as `Legacy test vectors`
of the contract (`docs/domains/runtime-sdk/dispatch/contract.md`) writes them:

- `INVENTORY`, a number and a count of argument registers for each of the 31
  operations of release 0.1, with the table of the default image and that of a
  test build, which adds one diagnostic row. The numbers are placeholders, and so
  is the use of the registers from `x0` on: both belong to the ABI inventory,
  which is not here, so an expected value that names a number or counts the
  registers of an operation is one of this table;
- `START`, the state of the capabilities component that the fixtures of the ABI
  tests describe: the root R with its children C, O and P, whose thread is T, and
  tables of eight slots. Slot 2 of the table of C holds a capability to P with
  every right of a process and slot 3 one to T with every right of a thread, each
  a copy that R granted of a capability of its own; every other slot of the table
  of C and every slot of the table of O are empty;
- `call`, a system call of the thread of a process: `syscall` on the table of the
  default image, and then the entry of the operation of the capabilities component
  (`Krepi.Spec.Capabilities`), or, for `kill` and `query`, the lookup of their one
  handle with the checks of `Operation.lookups`.

A refused call gives the state that it was given, so a sequence of calls goes on
from the state before it. `kill` and `query` end here at their lookup
(`Answer.passed`). A call that `syscall` accepts of any other operation of another
component ends here before any lookup, with an answer of its own
(`Answer.unserved`), so that no test takes it for a call whose handles have passed:
the tests that need more belong to those components.
-/

@[expose] public section

namespace Krepi.SpecTests.Dispatch

open Krepi.Spec.Dispatch
open Krepi.Spec.Objects (ObjectRef Record)
open Krepi.Spec.Capabilities (CapabilityError State)
open Krepi.SpecTests.Capabilities (fixture fuel pair procRef releaseObject send)

/-! ## The tables of the images -/

/-- What a row of the tables here reaches: an operation of release 0.1, or the
diagnostic operation of the test build. -/
inductive Op where
  | kernel (o : Operation)
  | probe
  deriving DecidableEq, Repr

/-- The placeholder of the ABI inventory: a number, the argument registers that
the operation uses, from `x0` on, as many as it has arguments, and the operation.
A `call` has its endpoint, two words, a deadline and the two registers of a
transfer. The last number is the end of the production range. -/
def INVENTORY : List (UInt64 × Nat × Operation) :=
  [(0x0001, 2, .copy), (0x0002, 4, .derive), (0x0003, 1, .close), (0x0004, 1, .revoke),
    (0x0005, 6, .call), (0x0006, 4, .receive), (0x0007, 3, .reply), (0x0008, 2, .signal),
    (0x0009, 2, .wait), (0x000A, 1, .sleep), (0x000B, 2, .waitSetAdd), (0x000C, 1, .waitSetRemove),
    (0x000D, 1, .waitSetWait), (0x000E, 0, .yield), (0x000F, 3, .createEndpoint),
    (0x0010, 2, .createNotification), (0x0011, 5, .spawnBegin), (0x0012, 5, .spawnSegment),
    (0x0013, 3, .spawnGrant), (0x0014, 6, .spawnCommit), (0x0015, 0, .spawnAbort),
    (0x0016, 2, .reserve), (0x0017, 2, .commit), (0x0018, 2, .decommit), (0x0019, 3, .mprotect),
    (0x001A, 1, .release), (0x001B, 1, .exit), (0x001C, 1, .kill), (0x001D, 2, .query),
    (0x001E, 1, .reap), (0x7FFF, 3, .watch)]

/-- The dispatch table of the default image: a row of the version 1 for each
operation of the inventory. -/
def IMAGE : Table Op :=
  INVENTORY.map fun (n, k, o) => ⟨1, n, (List.finRange 6).take k, .kernel o⟩

/-- The dispatch table of a test build: that of the default image with one
diagnostic row, the first number of the diagnostic range, whose operation uses
`x0`. -/
def TEST_BUILD : Table Op := IMAGE ++ [⟨1, 0x8000, [0], .probe⟩]

/-- The number of an operation. -/
def numberOf (o : Operation) : UInt64 :=
  ((INVENTORY.find? fun (_, _, p) => p == o).map (·.1)).getD 0

/-! ## The registers of a call -/

/-- The argument registers with the values `as` from `x0` on and 0 after them. -/
def argsOf (as : List UInt64) : Vector UInt64 6 := Vector.ofFn fun i => as.getD i.val 0

/-- The registers of a call of `o` with the arguments `as`, `x6` 0 and the version
1. -/
def request (o : Operation) (as : List UInt64) : Registers := ⟨argsOf as, 0, 1, numberOf o⟩

/-- The handle `<slot>@<generation>`. -/
def h (i g : Nat) : UInt64 := Krepi.Spec.Capabilities.Handle.make i g

/-! ## The state of the tests -/

/-- The object part of the capacity record: four process and four thread slots,
one of each reserved, in which the root's pair lies, and tables of eight slots. -/
def RECORD : Record := ⟨4, 4, 1, 1, 1, 8, 1, 1, 1, 0, 0, 0⟩

/-- The processes: the root R, in the reserved slot, and its children C, O and
P. -/
def R : ObjectRef := procRef 3
@[inherit_doc R] def C : ObjectRef := procRef 0
@[inherit_doc R] def O : ObjectRef := procRef 1
@[inherit_doc R] def P : ObjectRef := procRef 2

/-- The thread of P. -/
def T : ObjectRef := ⟨2, 2, 1⟩

/-- The state of the fixtures, or the error of a step that fails: R holds a
capability to P and one to T with every right of the kind, and grants C a copy of
each, into the slots 2 and 3 of its table. -/
def built : Except CapabilityError State := do
  let (s, p) ← ((fixture RECORD).getD default).install R 0 .process P 31 0
  let (s, t) ← s.install R 1 .thread T 15 0
  let (s, _) ← send s R p 31 .copy C 2
  let (s, _) ← send s R t 15 .copy C 3
  pure s

/-- The state of the fixtures. -/
def START : State := built.toOption.getD default

/-- The state after R has killed and reaped P: the slots of P and of T released,
the capabilities to them where they were. -/
def reaped (s : State) : Option State := do releaseObject (← releaseObject s P) T

/-- The state after R has created its next child, which takes the lowest free
slots of the two pools. -/
def nextChild (s : State) : Option State := (pair s .ordinary).map (·.1)

/-! ## Calls -/

/-- What a call gives: the status with which the dispatch refuses it; an error of
its operation; the handle of a new capability; `OK` without a result; `Again`;
that its handle has passed the lookup of `kill` or `query`; or that `syscall`
accepts it and its operation is not one that `serve` runs. -/
inductive Answer where
  | refused (e : Status)
  | error (e : CapabilityError)
  | handle (h : UInt64)
  | done
  | again
  | passed
  | unserved
  deriving DecidableEq, Repr

/-- The state after an entry with what it gives, or the state before it with its
error. -/
def answerOf (s : State) (r : Except CapabilityError (State × α)) (f : α → Answer) :
    State × Answer :=
  match r with
  | .ok (s', v) => (s', f v)
  | .error e => (s, .error e)

/-- The operation `o` with the values `as` of its arguments, called by the thread
of `x`: an operation of the capabilities component by its entry, `kill` and `query`
by the lookup of their one handle, their first argument, and no other. -/
def serve (s : State) (x : ObjectRef) (o : Operation) (as : List UInt64) : State × Answer :=
  let a (i : Nat) : UInt64 := as.getD i 0
  match o with
  | .copy => answerOf s (s.copy x (a 0) (a 1)) .handle
  | .derive => answerOf s (s.derive x (a 0) (a 1) (a 2) (a 3)) .handle
  | .close => answerOf s ((s.close x (a 0)).map (·, ())) fun _ => .done
  | .revoke => answerOf s (s.revoke x (a 0)) fun
    | .complete => .done
    | .again => .again
  | .kill | .query => match o.lookups 0 with
    | [⟨_, [c]⟩] => answerOf s ((s.resolveHandle x (a 0) c).map (s, ·)) fun _ => .passed
    | _ => (s, .unserved)
  | _ => (s, .unserved)

/-- A system call of the thread of `x` on the default image, with the immediate 0
and the registers `r`: refused by `syscall`, or its operation with the values of
the registers that it uses. -/
def call (s : State) (x : ObjectRef) (r : Registers) : State × Answer :=
  match syscall IMAGE 0 r with
  | .error e => (s, .refused e)
  | .ok ⟨.kernel o, as⟩ => serve s x o as
  | .ok ⟨.probe, _⟩ => (s, .unserved)

/-- The same call until it no longer ends with `Again`, at most `n` times more:
each time the thread executes the `SVC` again with the registers that it had. -/
def callAll (s : State) (x : ObjectRef) (r : Registers) : Nat → State × Answer
  | 0 => call s x r
  | n + 1 => match call s x r with
    | (s', .again) => callAll s' x r n
    | a => a

/-- The answers of calls in sequence, each an operation with its arguments by a
process, to its end. -/
def answers (s : State) : List (ObjectRef × Operation × List UInt64) → List Answer
  | [] => []
  | (x, o, as) :: rest =>
    let (s', a) := callAll s x (request o as) (fuel s)
    a :: answers s' rest

end Krepi.SpecTests.Dispatch
