module

public import Krepi.Proofs.Waits.Refinement.ViewLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Waits: how a wait ends

What `ending` and `reported` of the code give for a wait, as functions of the view, and whom an end
makes ready. The equations of the functions and the relation of an end to the specification speak
of the same three definitions.
-/

@[expose] public section

open Aeneas Aeneas.Std
open KrepiGen.Waits

namespace Krepi.Proofs.Waits.Refinement.ViewLemmas

/-- The end of a wait with the report of the wait set of `r`, given the marks of its positions. -/
def reportedEnd (V : View) (r : objects.ObjectRef) (ready removed : Std.Array Bool 4#usize) :
    waits.Ending :=
  ⟨some (.Success (valuesOf (V.report r ready removed))), none, removed⟩

/-- The end of the wait `x` with the outcome `o`: `Revoked` reports the positions of a wait set as
removed, and gives the pause; `Cancelled` has no result. -/
def endingOf (V : View) (x : waits.Wait) (o : waits.Outcome) : waits.Ending :=
  match o with
  | .Cancelled => ⟨none, none, noMarks⟩
  | .Revoked e p =>
    if onSet x.kind then { reportedEnd V x.thread noMarks p with pause := some e }
    else ⟨some o, some e, noMarks⟩
  | .Success _ | .Timeout | .PeerClosed | .Refused _ => ⟨some o, none, noMarks⟩

/-- The thread `r` when the end `e` of its wait makes it ready: with a result and no pause. -/
def wokenIn (r : objects.ObjectRef) (e : waits.Ending) : Option objects.ObjectRef :=
  if e.outcome.isSome && e.pause.isNone then some r else none

end Krepi.Proofs.Waits.Refinement.ViewLemmas
