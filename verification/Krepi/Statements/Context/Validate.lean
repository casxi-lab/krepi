module

public import Krepi.Statements.Context.Representation
public import Krepi.SpecProperties.Context.Invariants

/-!
# Context: refinement of the initial context, the bounds and the validation

One statement for each function of lines 70 to 72 of the entry table of the
contract (`docs/domains/boot-platform/context/contract.md`):
`Context::new`, `Bounds::new` and `Context::validate`. For every input of
its machine widths the function returns, and its result is that of its
function of `Krepi.Spec.Context` through the representation of
`Krepi.Statements.Context.Representation`, the error with its priority
included. None of the three writes.

- `Context::new` and `Bounds::new` build a value from their arguments alone
  and take no premise of the proof path: `Bounds::new` checks each end with
  `checked_add`, so it refuses a range that leaves 64 bits, as the
  specification does on `Nat`.
- `validate` takes `Bounds.WellFormed` of its bounds, the first premise of
  the proof path, which `Bounds::new` establishes and the private fields of
  `Bounds` keep: the end of each range then fits in 64 bits, so the ends
  that rules 3 and 4 add on `u64` neither overflow nor differ from those of
  the specification on `Nat`. The third premise of the proof path, that
  the return restores a context only after `validate` passed, is that of
  the model of the adapter, and no statement here takes it.

The theorems below `Krepi.Proofs.Context.Refinement` prove them.
-/

@[expose] public section

open Aeneas
open Aeneas.Std (U64)
open KrepiGen.Context
open Krepi.Spec.Context

namespace Krepi.Statements.Context

/-- `Context::new(entry, sp)`: the context of `Context.new`, every field of
it.
Feature: `krepi.kernel.context`. -/
def ContextNew : Prop :=
  Usize64 →
  ∀ entry sp : U64,
    context.Context.new entry sp ⦃ c => contextOf c = Context.new (word64 entry) (word64 sp) ⦄

/-- `Bounds::new(code_start, code_len, stack_start, stack_len)`: the bounds
of `Bounds.new`, or its error, `CodeRange` before `StackRange`.
Feature: `krepi.kernel.context`. -/
def BoundsNew : Prop :=
  Usize64 →
  ∀ codeStart codeLen stackStart stackLen : U64,
    context.Bounds.new codeStart codeLen stackStart stackLen ⦃ r =>
      Agrees (boundsOf · = ·) errorOf r
        (Bounds.new (word64 codeStart) (word64 codeLen) (word64 stackStart) (word64 stackLen)) ⦄

/-- `Context::validate(bounds)`, on bounds that keep `Bounds.WellFormed`:
success exactly when `Context.validate` succeeds, and otherwise its error,
the first of `ProgramCounter`, `StackPointer` and `Pstate` whose rule fails.
Feature: `krepi.kernel.context`. -/
def ContextValidate : Prop :=
  Usize64 →
  ∀ (c : context.Context) (b : context.Bounds), (boundsOf b).WellFormed →
    context.Context.validate c b ⦃ r =>
      Agrees (fun _ _ => True) errorOf r ((contextOf c).validate (boundsOf b)) ⦄

end Krepi.Statements.Context
