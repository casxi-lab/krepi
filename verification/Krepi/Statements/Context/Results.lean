module

public import Krepi.Statements.Context.Representation
public import Krepi.SpecProperties.Context.Invariants

/-!
# Context: refinement of the results of a call

One statement for each function of line 73 of the entry table of the
contract (`docs/domains/boot-platform/context/contract.md`):
`Context::set_return_values` and `Context::set_return_registers`, the two
write entries. For every input of its machine widths the entry returns,
and it agrees with its function of `Krepi.Spec.Context` through the
representation of `Krepi.Statements.Context.Representation`: when the
specification gives a context, the entry succeeds and the context that it
leaves in its `&mut` argument stands for that context, which is the
context with `x0` and `x1`, or `x0` to `x5`, written and every other field
kept; when the specification gives an error, the entry fails with that
error, the first rule of `validate` that fails, and leaves its argument
unchanged. Since the representation reads every field, the fields that a
success changes are exactly those of the specification, and a failure
changes none.

Each takes `Bounds.WellFormed` of its bounds, the first premise of the
proof path, for the `validate` that it completes before its first write.
The second premise, that a completer writes a saved context only while it
owns it, is its caller's: the statement is sequential on the argument and
takes no hypothesis for it.

The theorems below `Krepi.Proofs.Context.Refinement` prove them.
-/

@[expose] public section

open Aeneas
open Aeneas.Std (U64)
open KrepiGen.Context
open Krepi.Spec.Context

namespace Krepi.Statements.Context

/-- `Context::set_return_values(bounds, x0, x1)`, on bounds that keep
`Bounds.WellFormed`: the context of `Context.setReturnValues`, with `x0`
and `x1` written, or its error with the context unchanged.
Feature: `krepi.kernel.context`. -/
def ContextSetReturnValues : Prop :=
  Usize64 →
  ∀ (c : context.Context) (b : context.Bounds) (x0 x1 : U64), (boundsOf b).WellFormed →
    context.Context.set_return_values c b x0 x1 ⦃ r c' =>
      Writes (contextOf · = ·) (fun _ _ => True) (errorOf · = ·) c r c'
        (((contextOf c).setReturnValues (boundsOf b) (word64 x0) (word64 x1)).map (·, ())) ⦄

/-- `Context::set_return_registers(bounds, values)`, on bounds that keep
`Bounds.WellFormed`: the context of `Context.setReturnRegisters`, with `x0`
to `x5` written in order, or its error with the context unchanged.
Feature: `krepi.kernel.context`. -/
def ContextSetReturnRegisters : Prop :=
  Usize64 →
  ∀ (c : context.Context) (b : context.Bounds) (values : Aeneas.Std.Array U64 6#usize),
    (boundsOf b).WellFormed →
    context.Context.set_return_registers c b values ⦃ r c' =>
      Writes (contextOf · = ·) (fun _ _ => True) (errorOf · = ·) c r c'
        (((contextOf c).setReturnRegisters (boundsOf b) (valuesOf values)).map (·, ())) ⦄

end Krepi.Statements.Context
