module

public import Krepi.SpecProperties.Lifecycle.Errors
import Krepi.Proofs.Lifecycle.ErrorLemmas
import Krepi.Proofs.Lifecycle.TableLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Lifecycle: proof of the order of errors

One theorem for the property of `Krepi.SpecProperties.Lifecycle.Errors`,
whose type is exactly that property: each of the seven entries that can
refuse a call gives an error exactly when it is that of the first row of its
table whose condition holds; the values of a query; and the cases in which
the system halts.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. No proof module imports this one, so that a proved module never
imports a planned theorem; lemmas that several proof modules share go into
modules of their own that hold no registered theorem. Mathlib is imported so
that the gate counts the heartbeats of each theorem. No feature document
covers the component, so the theorems name no feature ID.
-/

namespace Krepi.Proofs.Lifecycle.Errors

open Krepi.SpecProperties.Lifecycle

/-- Proves `ErrorsAsListed`. -/
public theorem errorsAsListed : ErrorsAsListed :=
  ErrorLemmas.errorsAsListed_of fun _ now hs hp =>
    ErrorLemmas.phasesSucceed_of hs hp fun _ _ ho hq => TableLemmas.table_total hs hp ho hq now

end Krepi.Proofs.Lifecycle.Errors
