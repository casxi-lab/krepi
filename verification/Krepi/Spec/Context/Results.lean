module

public import Krepi.Spec.Context.Validate

/-!
# Context: the results of a call

`Context::set_return_values` and `Context::set_return_registers`, the two
write entries of `Results of a call` of the contract
(`docs/domains/boot-platform/context/contract.md`). Each completes
`validate` of the whole saved context with the bounds that its caller gives
before its first write (`Check and execute`): when it fails, the entry
returns its error and no context, so a refused call changes no field.
Otherwise its write phase, which cannot fail, gives the context with the
given registers written and every other field kept: the modification set of
`set_return_values` is `x0` and `x1`, that of `set_return_registers` is
`x0` to `x5`.

The Rust entries take the saved context by a mutable reference; here an
entry takes the context and returns the context after the call, which the
caller's context becomes when the call succeeds.
-/

@[expose] public section

namespace Krepi.Spec.Context

/-- `set_return_values(bounds, x0, x1)`: `validate` with `bounds`, then the
two values written to `x0` and `x1`. -/
def Context.setReturnValues (c : Context) (b : Bounds) (x0 x1 : UInt64) : Except Error Context :=
  match c.validate b with
  | .error e => .error e
  | .ok () => .ok (c.withResults [x0, x1])

/-- `set_return_registers(bounds, values)`: `validate` with `bounds`, then
the six values written to the result registers, `x0` to `x5`. -/
def Context.setReturnRegisters (c : Context) (b : Bounds) (values : Vector UInt64 6) :
    Except Error Context :=
  match c.validate b with
  | .error e => .error e
  | .ok () => .ok (c.withResults values.toList)

end Krepi.Spec.Context
