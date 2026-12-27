module

public import Krepi.Spec.Vm.Acknowledge

/-!
# VM: the shared fields under tokens

The rows of the contract's `State fields` (`docs/domains/memory/vm/contract.md`):

- the page pool with its free stack, shared, under the token of the page pool.
  `Pool::take` and a commit take frames from it, and the `acknowledge` of a zero plan
  returns one;
- the VM head and the rows of the region table of a process, with its committed chain,
  under the token of that process. A frame passes from the token of the pool to that of
  the process when it is taken, and back when it returns;
- the `Config`, shared and read-only after the boot: the boot CPU publishes it once,
  before any token exists, and no transaction writes it afterwards.

A call of an entry is here a transaction that takes, during its checks, the tokens of the
fields that it reads for its result or writes, and releases them after its last write. A
transaction whose tokens do not cover one of them is not enabled and gives none. With one
CPU the executing CPU holds every token, `Tokens.executing`, so every transaction is the
entry itself. The quota records and the lower tables of a process belong to other
components, whose specifications state their tokens.

`Pool::free` and `Pool::next` write nothing and are no transactions here. The creation of
a process calls the first in its checks, under the token of the page pool, and the second
for a frame on the chain of its child, under the token of the child.
-/

@[expose] public section

namespace Krepi.Spec.Vm

open Krepi.Spec.Objects (BootCpu ObjectRef)

/-! ## Tokens -/

/-- A token of the fields of this component: that of the process of slot `i`, or that of
the page pool. -/
inductive TokenKey where
  | process (i : Nat)
  | pool
  deriving DecidableEq, Repr, Inhabited

/-- The tokens that a transaction holds. -/
structure Tokens where
  process : Nat → Bool
  pool : Bool

/-- The tokens that the executing CPU holds with one CPU: every token. -/
def Tokens.executing : Tokens := ⟨fun _ => true, true⟩

/-- Whether the tokens cover a key. -/
def Tokens.covers (tok : Tokens) : TokenKey → Bool
  | .process i => tok.process i
  | .pool => tok.pool

/-! ## The entries under tokens -/

/-- Whether the plan in flight in the VM head of process slot `i` zeroes a frame, which
its acknowledgement returns to the pool. -/
def State.returnsFrame (s : State) (i : Nat) : Bool :=
  match (s.spaceAt i).head.cursor.map Cursor.plan with
  | some (Plan.zero _) => true
  | none | some (Plan.map ..) | some (Plan.unmap _) => false

/-- The tokens of a call of an entry for the process that its reference names: that of the
process and, for the entries that take or return a frame, that of the page pool. The first
step of a decommit, of a release and of a revocation does neither, since its frames return
at their acknowledgements. -/
def State.tokenKeys (s : State) (process : ObjectRef) : EntryPoint → List TokenKey
  | .take | .commit => [.process process.slot.toNat, .pool]
  | .acknowledge =>
    .process process.slot.toNat :: if s.returnsFrame process.slot.toNat then [.pool] else []
  | .reserve | .decommit | .mprotect | .release | .revokeStep => [.process process.slot.toNat]

/-- The call of the entry `e` for `process` in the state `s`, whose result is `result`,
under tokens: that result when the tokens cover those of the call, none otherwise. -/
def Tokens.run (tok : Tokens) (s : State) (process : ObjectRef) (e : EntryPoint) (result : α) :
    Option α :=
  if (s.tokenKeys process e).all tok.covers then some result else none

/-! ## The publication of the `Config` -/

/-- The `Config` as the boot CPU publishes it (`Publication`): from no `Config`, once,
that which `check_config` gives; not enabled once there is one, and with the error of the
check, at which the boot stops, there is still none. -/
def publishConfig (_ : BootCpu) (published : Option Config) (record : List UInt8)
    (processes : UInt32) : Option (Except Error Unit × Option Config) :=
  match published with
  | some _ => none
  | none =>
    match checkConfig record processes with
    | .ok c => some (.ok (), some c)
    | .error e => some (.error e, none)

end Krepi.Spec.Vm
