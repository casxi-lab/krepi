module

public import Krepi.SpecProperties.Waits.Properties
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Waits.WaitResultLemmas
import Krepi.Proofs.Waits.WaitOrderLemmas
import Krepi.Proofs.Waits.WaitExpiryLemmas
import Krepi.Proofs.Waits.WaitPauseLemmas
import Krepi.Proofs.Waits.WaitKeysLemmas

/-!
# Waits: proofs of the properties

One theorem for each property of `Krepi.SpecProperties.Waits.Properties`,
whose type is exactly that property, in the order of that module.

Every theorem here is proved, each in a module that proves its conjuncts one
by one: `OneResult` in `Krepi.Proofs.Waits.WaitResultLemmas`; `SingleWinner`,
`BitsDeliveredOnce` and `DrainInOrder` in `Krepi.Proofs.Waits.WaitOrderLemmas`;
`ExpiryFirst` and `ExpiryOrdered` in `Krepi.Proofs.Waits.WaitExpiryLemmas`, by
one induction over the transactions of the expiry; `PausesNamed` in
`Krepi.Proofs.Waits.WaitPauseLemmas`; and `WritesWithinKeys` in
`Krepi.Proofs.Waits.WaitKeysLemmas`. The first four of these modules
take each write entry as one of the steps of
`Krepi.Proofs.Waits.WaitStepLemmas` and, where a conjunct holds on any state,
from `Krepi.Proofs.Waits.WaitEntryLemmas`. No proof module imports this one;
lemmas that several proof modules share go into modules of their own that hold
no registered theorem. Mathlib is imported so that the gate counts the
heartbeats of each theorem.
-/

namespace Krepi.Proofs.Waits.Properties

open Krepi.SpecProperties.Waits

/-- Proves `OneResult`. Feature: `krepi.kernel.waits`. -/
public theorem oneResult : OneResult := WaitResultLemmas.oneResult

/-- Proves `SingleWinner`. Feature: `krepi.kernel.waits`. -/
public theorem singleWinner : SingleWinner := WaitOrderLemmas.singleWinner

/-- Proves `ExpiryFirst`. Feature: `krepi.kernel.waits`. -/
public theorem expiryFirst : ExpiryFirst := WaitExpiryLemmas.expiryFirst

/-- Proves `ExpiryOrdered`. Feature: `krepi.kernel.waits`. -/
public theorem expiryOrdered : ExpiryOrdered := WaitExpiryLemmas.expiryOrdered

/-- Proves `BitsDeliveredOnce`. Feature: `krepi.kernel.waits`. -/
public theorem bitsDeliveredOnce : BitsDeliveredOnce := WaitOrderLemmas.bitsDeliveredOnce

/-- Proves `DrainInOrder`. Feature: `krepi.kernel.waits`. -/
public theorem drainInOrder : DrainInOrder := WaitOrderLemmas.drainInOrder

/-- Proves `PausesNamed`. Feature: `krepi.kernel.waits`. -/
public theorem pausesNamed : PausesNamed := WaitPauseLemmas.pausesNamed

/-- Proves `WritesWithinKeys`. Feature: `krepi.kernel.waits`. -/
public theorem writesWithinKeys : WritesWithinKeys := WaitKeysLemmas.writesWithinKeys

end Krepi.Proofs.Waits.Properties
