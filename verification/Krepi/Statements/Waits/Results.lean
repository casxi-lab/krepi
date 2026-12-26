module

public import Krepi.Statements.Waits.ContextRepresentation
public import Krepi.Statements.Waits.Provided
public import Krepi.Spec.Context.Results
public import Krepi.Spec.Waits.Basic

/-!
# Waits: refinement of the write of a completion

The statement about `Completion::write`, which the write-back of a write set calls
with the completed wait that the entries of this component hand over
(`Krepi.Statements.Waits.WriteSets`). It relates the function to the register
writes of the context component (`Krepi.Spec.Context`), whose specification its
two entries refine, and takes no state of the waits.

**Beside the results of the state.** `State.writeResults` of `Krepi.Spec.Waits`
records what the end of a wait writes as a form with results, and leaves the
context of the state as the thread entered the kernel with it. Both sides use one
condition: the context is written when `validate` accepts it with the bounds of the
EL0 window, and otherwise it stays, as the results of the state do. When it is
written, the registers of the form hold the status and the values of these results,
as `Handed` relates them to the outcome; the status is `code` here, whose numbers
belong to the binary interface.

The recorded results are the registers `x0` to `x5` of the context only as long as
no write of two registers follows one of six: that one leaves `x2` to `x5` of the
earlier results, while the state records the later results alone. Every wait of the
kernel has the form of six registers (`WaitKind.form`), so no such pair occurs.
-/

@[expose] public section

open Aeneas
open Aeneas.Std (U64)
open KrepiGen.Waits
open Krepi.Spec.Waits
open Krepi.Statements.Waits.Context (contextOf)

namespace Krepi.Statements.Waits

/-- The registers `x1` to `x5` of an outcome: the five values of a success, and 0
for every other outcome, `Cancelled` among them. -/
def outcomeWords : waits.Outcome → List UInt64
  | .Success v => v.val.map word64
  | .Timeout | .PeerClosed | .Refused _ | .Revoked _ _ | .Cancelled => [0, 0, 0, 0, 0]

/-- `Completion::write(context, bounds, code)`: a context that `validate` accepts
gets the status `code` in `x0` and the values of the outcome after it, two registers
or six by the form of the completion, and keeps everything else; one that
`validate` refuses stays as it was, and the function reports nothing.

It is stated for every completion, also for one with `Cancelled`, for which no
entry hands one over, and for every `code`. It does not say that `code` is the
number of the outcome: the caller chooses it. The premise on the bounds is that of
`CompletionWriteReturns`, which follows from this statement: the code computes the
ends of the two ranges in 64 bits, and a range that ends beyond them would make it
fail.
Feature: `krepi.kernel.waits`. -/
def CompletionWrite : Prop :=
  Usize64 →
  ∀ (d : waits.Completion) (c : context.Context) (bounds : context.Bounds) (code : U64),
    BoundsWellFormed bounds →
    waits.records.Completion.write d c bounds code ⦃ c' =>
      let x := contextOf c
      let registers := word64 code :: outcomeWords d.outcome
      if isOk (x.validate (boundsOf bounds)) = true then
        contextOf c' = x.withResults (registers.take (match d.form with
          | .Two => 2
          | .Six => 6))
      else c' = c ⦄

end Krepi.Statements.Waits
