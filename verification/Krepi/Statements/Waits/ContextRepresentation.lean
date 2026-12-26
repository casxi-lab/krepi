module

public import KrepiGen.Waits.Funs
public import Krepi.Statements.Basic
public import Krepi.Spec.Context.Basic

/-!
# Waits: the representation of a saved context

`Completion::write` writes the results of an ended wait into the saved context
of its thread through the functions of the module `context`, so the target
`waits` extracts its types a further time, into `KrepiGen.Waits`. This module
states how a saved context of those types stands for one of
`Krepi.Spec.Context`.

It is a copy of the part of `Krepi.Statements.Context.Representation` that the
statement of that function needs. Each definition is that of the same name
there, docstring included, in the namespace of the generated types of this
target, and a change of one is a change of the other. The copy is necessary
because a module of statements imports the generated definitions of one target
alone (`Krepi.Statements.Basic`). Every field and every element is read, each
as the value of its bits, so two contexts of the code that stand for one
context are equal.

The bounds of the EL0 window are not here: `boundsOf` and `BoundsWellFormed` of
`Krepi.Statements.Waits.Provided`, whose statement of the same function takes
them too, are those of this target.
-/

@[expose] public section

open Aeneas
open Aeneas.Std (U64 U128)
open KrepiGen.Waits
open Krepi.Spec.Context

namespace Krepi.Statements.Waits

/-! ## Values -/

/-- A value of 128 bits of the code, a vector register, as all 128 bits of
it. -/
def Context.word128 (x : U128) : BitVec 128 := BitVec.ofNat 128 x.val

/-- The general registers of a saved context, the array of 31 words, as the
vector of `x0` to `x30`. -/
def Context.registersOf (x : Aeneas.Std.Array U64 31#usize) : Vector UInt64 31 :=
  Vector.ofFn fun i => word64 (x.val.getD i.val 0#u64)

/-- The vector registers of a saved context, the array of 32 values of 128
bits, as the vector of `q0` to `q31`. -/
def Context.vectorsOf (q : Aeneas.Std.Array U128 32#usize) : Vector (BitVec 128) 32 :=
  Vector.ofFn fun i => word128 (q.val.getD i.val 0#u128)

/-- A saved context of the code as the context of the specification of its
nine fields. -/
def Context.contextOf (c : context.Context) : Krepi.Spec.Context.Context where
  x := registersOf c.x
  sp := word64 c.sp
  elr := word64 c.elr
  spsr := word64 c.spsr
  tpidr := word64 c.tpidr
  tpidrro := word64 c.tpidrro
  q := vectorsOf c.q
  fpcr := word64 c.fpcr
  fpsr := word64 c.fpsr

end Krepi.Statements.Waits
