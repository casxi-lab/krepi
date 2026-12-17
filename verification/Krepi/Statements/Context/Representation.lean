module

public import KrepiGen.Context.Funs
public import Krepi.Statements.Basic
public import Krepi.Spec.Context.Basic

/-!
# Context: the representation of the values of the code

How a value of the code of the `context` component, as Aeneas translates it
into `KrepiGen.Context`, stands for a value of its specification,
`Krepi.Spec.Context`. The refinement statements of the component relate
each function to its specification through these definitions, and take
them, with the premises of the proof path
(`docs/domains/boot-platform/context/proof.md`), as the hypotheses on their
arguments. The module imports the generated definitions of the target
`context` alone.

- An error of the code stands for the error of the specification of the
  same name. The Rust type is `ContextError`, a name that differs from the
  `Error` of the fdt target, and the type of the specification is `Error`;
  both have the five variants of the rules, in the order of the rules.
- A saved context stands for the context of its nine fields: the array `x`
  of 31 words for the vector of `x0` to `x30`, the array `q` of 32 values of
  128 bits for the vector of `q0` to `q31`, all 128 bits of each, and each
  of the seven words `sp`, `elr`, `spsr`, `tpidr`, `tpidrro`, `fpcr` and
  `fpsr` for the field of the same name. Every field and every element is
  read, and each stands for the value of its bits, so two contexts of the
  code that stand for one context are equal: a statement that relates the
  context that a write entry leaves to that of its specification states
  every field that the entry writes and every field that it keeps.
- Bounds stand for the bounds of their four words. The fields of the Rust
  type are private to its module, which the generated definitions do not
  show; the invariant that the privacy keeps, `Bounds.WellFormed` of the
  bounds that they stand for, is a premise of the statements that read
  bounds.
- The six values of `set_return_registers`, an array of 6 words, stand for
  the vector of their six words, `x0` to `x5` in order.
-/

@[expose] public section

open Aeneas
open Aeneas.Std (U64 U128)
open KrepiGen.Context
open Krepi.Spec.Context

namespace Krepi.Statements.Context

/-! ## Errors -/

/-- An error of the code as the error of the specification of the same name:
`ContextError` as `Error`, in the order of the rules. -/
def errorOf : context.ContextError → Error
  | .CodeRange => .codeRange
  | .StackRange => .stackRange
  | .ProgramCounter => .programCounter
  | .StackPointer => .stackPointer
  | .Pstate => .pstate

/-! ## Values -/

/-- A value of 128 bits of the code, a vector register, as all 128 bits of
it. -/
def word128 (x : U128) : BitVec 128 := BitVec.ofNat 128 x.val

/-- The general registers of a saved context, the array of 31 words, as the
vector of `x0` to `x30`. -/
def registersOf (x : Aeneas.Std.Array U64 31#usize) : Vector UInt64 31 :=
  Vector.ofFn fun i => word64 (x.val.getD i.val 0#u64)

/-- The vector registers of a saved context, the array of 32 values of 128
bits, as the vector of `q0` to `q31`. -/
def vectorsOf (q : Aeneas.Std.Array U128 32#usize) : Vector (BitVec 128) 32 :=
  Vector.ofFn fun i => word128 (q.val.getD i.val 0#u128)

/-- A saved context of the code as the context of the specification of its
nine fields. -/
def contextOf (c : context.Context) : Krepi.Spec.Context.Context where
  x := registersOf c.x
  sp := word64 c.sp
  elr := word64 c.elr
  spsr := word64 c.spsr
  tpidr := word64 c.tpidr
  tpidrro := word64 c.tpidrro
  q := vectorsOf c.q
  fpcr := word64 c.fpcr
  fpsr := word64 c.fpsr

/-- Bounds of the code as the bounds of the specification of their code range
and stack range. -/
def boundsOf (b : context.Bounds) : Bounds :=
  ⟨word64 b.code_start, word64 b.code_len, word64 b.stack_start, word64 b.stack_len⟩

/-- The six values of `set_return_registers` as the vector of `x0` to
`x5`. -/
def valuesOf (v : Aeneas.Std.Array U64 6#usize) : Vector UInt64 6 :=
  Vector.ofFn fun i => word64 (v.val.getD i.val 0#u64)

end Krepi.Statements.Context
