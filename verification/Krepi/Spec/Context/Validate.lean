module

public import Krepi.Spec.Context.Basic

/-!
# Context: bounds and validation

`Bounds::new` and `Context::validate`, with the five rules of `Validation`
of the contract (`docs/domains/boot-platform/context/contract.md`), each
entry checking its rules in the order of `Check and execute`: `Bounds::new`
rule 1 and then rule 2, `validate` rules 3, 4 and 5. Each entry gives the
error of the first rule that fails, or `ok` when every rule holds, and
writes nothing: a result is an `Except Error α`, which holds a value or an
error and nothing else.

Every sum of a rule is computed on `Nat`, which does not wrap: the end of
a range is `start + len` exactly, and rules 1 and 2 compare it with
$2^{64}$, so that a range whose end leaves 64 bits is refused rather than
wrapped, as the checked arithmetic of the implementation does. A rule of
`validate` reads the end of a range of its bounds on `Nat` as well, so it
holds for every value of `Bounds`, also one that `Bounds::new` would refuse.
-/

@[expose] public section

namespace Krepi.Spec.Context

/-! ## The rules -/

/-- The exclusive end of a range, `start + len`, on `Nat`. -/
def rangeEnd (start len : UInt64) : Nat := start.toNat + len.toNat

/-- Rule 1: the code range is not empty, `code_start` and `code_len` are
multiples of 4, and `code_start + code_len` fits in 64 bits. -/
def codeRangeOk (start len : UInt64) : Bool :=
  len.toNat != 0 && start.toNat % 4 == 0 && len.toNat % 4 == 0 && decide (rangeEnd start len < 2 ^ 64)

/-- Rule 2: the stack range is not empty, `stack_start` and `stack_len` are
multiples of 16, and `stack_start + stack_len` fits in 64 bits. -/
def stackRangeOk (start len : UInt64) : Bool :=
  len.toNat != 0 && start.toNat % 16 == 0 && len.toNat % 16 == 0 &&
    decide (rangeEnd start len < 2 ^ 64)

/-- Rule 3: `elr` is a multiple of 4, and `[elr, elr + 4)` lies in the code
range, so that the whole instruction at the return address is in it. -/
def pcOk (b : Bounds) (elr : UInt64) : Bool :=
  elr.toNat % 4 == 0 && decide (b.codeStart.toNat ≤ elr.toNat) &&
    decide (elr.toNat + 4 ≤ rangeEnd b.codeStart b.codeLen)

/-- Rule 4: `sp` is a multiple of 16, and
`stack_start <= sp <= stack_start + stack_len`: the top of the stack is in
the range. -/
def spOk (b : Bounds) (sp : UInt64) : Bool :=
  sp.toNat % 16 == 0 && decide (b.stackStart.toNat ≤ sp.toNat) &&
    decide (sp.toNat ≤ rangeEnd b.stackStart b.stackLen)

/-- Rule 5: `spsr` equals `USER_PSTATE` in every bit outside `NZCV_MASK`. -/
def pstateOk (spsr : UInt64) : Bool := spsr &&& ~~~NZCV_MASK == USER_PSTATE &&& ~~~NZCV_MASK

/-! ## The entries -/

/-- `Bounds::new(code_start, code_len, stack_start, stack_len)`: the bounds
of the two ranges, or `CodeRange` when rule 1 fails, and otherwise
`StackRange` when rule 2 fails. -/
def Bounds.new (codeStart codeLen stackStart stackLen : UInt64) : Except Error Bounds :=
  if !codeRangeOk codeStart codeLen then .error .codeRange
  else if !stackRangeOk stackStart stackLen then .error .stackRange
  else .ok ⟨codeStart, codeLen, stackStart, stackLen⟩

/-- `Context::validate(bounds)`: `ok` when rules 3, 4 and 5 hold; otherwise
the error of the first that fails, `ProgramCounter`, `StackPointer` or
`Pstate`. It reads `elr`, `sp` and `spsr` and no other field, so the
general registers and the TLS registers are opaque values that it never
dereferences, and the vector registers, FPCR and FPSR may hold any value. -/
def Context.validate (c : Context) (b : Bounds) : Except Error Unit :=
  if !pcOk b c.elr then .error .programCounter
  else if !spOk b c.sp then .error .stackPointer
  else if !pstateOk c.spsr then .error .pstate
  else .ok ()

end Krepi.Spec.Context
