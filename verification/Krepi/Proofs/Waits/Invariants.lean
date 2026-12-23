module

public import Krepi.SpecProperties.Waits.Invariants
import Mathlib.Util.CountHeartbeats

/-!
# Waits: proofs of the invariants

One theorem for each registered statement of
`Krepi.SpecProperties.Waits.Invariants`, whose type is exactly that statement,
in the order of that module: the establishment of each invariant by the boot;
and for each of the thirteen write entries, that it keeps the state
well-formed and each functional invariant, on a well-formed state where all of
them hold, from a call with the premises that its composer checks.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. No proof module imports this one, so that a proved module never
imports a planned theorem; lemmas that several proof modules share go into
modules of their own that hold no registered theorem. Mathlib is imported so
that the gate counts the heartbeats of each theorem. No feature document
covers the component, so the theorems name no feature ID.
-/

namespace Krepi.Proofs.Waits.Invariants

open Krepi.SpecProperties.Waits

/-- Proves `BootWellFormed`. -/
public theorem bootWellFormed : BootWellFormed := by
  sorry

/-- Proves `BootWaiterQueuesLinked`. -/
public theorem bootWaiterQueuesLinked : BootWaiterQueuesLinked := by
  sorry

/-- Proves `BootDirectQueuesLinked`. -/
public theorem bootDirectQueuesLinked : BootDirectQueuesLinked := by
  sorry

/-- Proves `BootDeadlinesLinked`. -/
public theorem bootDeadlinesLinked : BootDeadlinesLinked := by
  sorry

/-- Proves `BootRegistrationsLinked`. -/
public theorem bootRegistrationsLinked : BootRegistrationsLinked := by
  sorry

/-- Proves `BootKindsMatch`. -/
public theorem bootKindsMatch : BootKindsMatch := by
  sorry

/-- Proves `BootSourcesDistinct`. -/
public theorem bootSourcesDistinct : BootSourcesDistinct := by
  sorry

/-- Proves `BootDirectWaitsOnZero`. -/
public theorem bootDirectWaitsOnZero : BootDirectWaitsOnZero := by
  sorry

/-- Proves `BootPausesSettled`. -/
public theorem bootPausesSettled : BootPausesSettled := by
  sorry

/-- Proves `SignalWellFormed`. -/
public theorem signalWellFormed : SignalWellFormed := by
  sorry

/-- Proves `SignalWaiterQueuesLinked`. -/
public theorem signalWaiterQueuesLinked : SignalWaiterQueuesLinked := by
  sorry

/-- Proves `SignalDirectQueuesLinked`. -/
public theorem signalDirectQueuesLinked : SignalDirectQueuesLinked := by
  sorry

/-- Proves `SignalDeadlinesLinked`. -/
public theorem signalDeadlinesLinked : SignalDeadlinesLinked := by
  sorry

/-- Proves `SignalRegistrationsLinked`. -/
public theorem signalRegistrationsLinked : SignalRegistrationsLinked := by
  sorry

/-- Proves `SignalKindsMatch`. -/
public theorem signalKindsMatch : SignalKindsMatch := by
  sorry

/-- Proves `SignalSourcesDistinct`. -/
public theorem signalSourcesDistinct : SignalSourcesDistinct := by
  sorry

/-- Proves `SignalDirectWaitsOnZero`. -/
public theorem signalDirectWaitsOnZero : SignalDirectWaitsOnZero := by
  sorry

/-- Proves `SignalPausesSettled`. -/
public theorem signalPausesSettled : SignalPausesSettled := by
  sorry

/-- Proves `WaitWellFormed`. -/
public theorem waitWellFormed : WaitWellFormed := by
  sorry

/-- Proves `WaitWaiterQueuesLinked`. -/
public theorem waitWaiterQueuesLinked : WaitWaiterQueuesLinked := by
  sorry

/-- Proves `WaitDirectQueuesLinked`. -/
public theorem waitDirectQueuesLinked : WaitDirectQueuesLinked := by
  sorry

/-- Proves `WaitDeadlinesLinked`. -/
public theorem waitDeadlinesLinked : WaitDeadlinesLinked := by
  sorry

/-- Proves `WaitRegistrationsLinked`. -/
public theorem waitRegistrationsLinked : WaitRegistrationsLinked := by
  sorry

/-- Proves `WaitKindsMatch`. -/
public theorem waitKindsMatch : WaitKindsMatch := by
  sorry

/-- Proves `WaitSourcesDistinct`. -/
public theorem waitSourcesDistinct : WaitSourcesDistinct := by
  sorry

/-- Proves `WaitDirectWaitsOnZero`. -/
public theorem waitDirectWaitsOnZero : WaitDirectWaitsOnZero := by
  sorry

/-- Proves `WaitPausesSettled`. -/
public theorem waitPausesSettled : WaitPausesSettled := by
  sorry

/-- Proves `SleepWellFormed`. -/
public theorem sleepWellFormed : SleepWellFormed := by
  sorry

/-- Proves `SleepWaiterQueuesLinked`. -/
public theorem sleepWaiterQueuesLinked : SleepWaiterQueuesLinked := by
  sorry

/-- Proves `SleepDirectQueuesLinked`. -/
public theorem sleepDirectQueuesLinked : SleepDirectQueuesLinked := by
  sorry

/-- Proves `SleepDeadlinesLinked`. -/
public theorem sleepDeadlinesLinked : SleepDeadlinesLinked := by
  sorry

/-- Proves `SleepRegistrationsLinked`. -/
public theorem sleepRegistrationsLinked : SleepRegistrationsLinked := by
  sorry

/-- Proves `SleepKindsMatch`. -/
public theorem sleepKindsMatch : SleepKindsMatch := by
  sorry

/-- Proves `SleepSourcesDistinct`. -/
public theorem sleepSourcesDistinct : SleepSourcesDistinct := by
  sorry

/-- Proves `SleepDirectWaitsOnZero`. -/
public theorem sleepDirectWaitsOnZero : SleepDirectWaitsOnZero := by
  sorry

/-- Proves `SleepPausesSettled`. -/
public theorem sleepPausesSettled : SleepPausesSettled := by
  sorry

/-- Proves `WaitSetAddWellFormed`. -/
public theorem waitSetAddWellFormed : WaitSetAddWellFormed := by
  sorry

/-- Proves `WaitSetAddWaiterQueuesLinked`. -/
public theorem waitSetAddWaiterQueuesLinked : WaitSetAddWaiterQueuesLinked := by
  sorry

/-- Proves `WaitSetAddDirectQueuesLinked`. -/
public theorem waitSetAddDirectQueuesLinked : WaitSetAddDirectQueuesLinked := by
  sorry

/-- Proves `WaitSetAddDeadlinesLinked`. -/
public theorem waitSetAddDeadlinesLinked : WaitSetAddDeadlinesLinked := by
  sorry

/-- Proves `WaitSetAddRegistrationsLinked`. -/
public theorem waitSetAddRegistrationsLinked : WaitSetAddRegistrationsLinked := by
  sorry

/-- Proves `WaitSetAddKindsMatch`. -/
public theorem waitSetAddKindsMatch : WaitSetAddKindsMatch := by
  sorry

/-- Proves `WaitSetAddSourcesDistinct`. -/
public theorem waitSetAddSourcesDistinct : WaitSetAddSourcesDistinct := by
  sorry

/-- Proves `WaitSetAddDirectWaitsOnZero`. -/
public theorem waitSetAddDirectWaitsOnZero : WaitSetAddDirectWaitsOnZero := by
  sorry

/-- Proves `WaitSetAddPausesSettled`. -/
public theorem waitSetAddPausesSettled : WaitSetAddPausesSettled := by
  sorry

/-- Proves `WaitSetRemoveWellFormed`. -/
public theorem waitSetRemoveWellFormed : WaitSetRemoveWellFormed := by
  sorry

/-- Proves `WaitSetRemoveWaiterQueuesLinked`. -/
public theorem waitSetRemoveWaiterQueuesLinked : WaitSetRemoveWaiterQueuesLinked := by
  sorry

/-- Proves `WaitSetRemoveDirectQueuesLinked`. -/
public theorem waitSetRemoveDirectQueuesLinked : WaitSetRemoveDirectQueuesLinked := by
  sorry

/-- Proves `WaitSetRemoveDeadlinesLinked`. -/
public theorem waitSetRemoveDeadlinesLinked : WaitSetRemoveDeadlinesLinked := by
  sorry

/-- Proves `WaitSetRemoveRegistrationsLinked`. -/
public theorem waitSetRemoveRegistrationsLinked : WaitSetRemoveRegistrationsLinked := by
  sorry

/-- Proves `WaitSetRemoveKindsMatch`. -/
public theorem waitSetRemoveKindsMatch : WaitSetRemoveKindsMatch := by
  sorry

/-- Proves `WaitSetRemoveSourcesDistinct`. -/
public theorem waitSetRemoveSourcesDistinct : WaitSetRemoveSourcesDistinct := by
  sorry

/-- Proves `WaitSetRemoveDirectWaitsOnZero`. -/
public theorem waitSetRemoveDirectWaitsOnZero : WaitSetRemoveDirectWaitsOnZero := by
  sorry

/-- Proves `WaitSetRemovePausesSettled`. -/
public theorem waitSetRemovePausesSettled : WaitSetRemovePausesSettled := by
  sorry

/-- Proves `WaitSetWaitWellFormed`. -/
public theorem waitSetWaitWellFormed : WaitSetWaitWellFormed := by
  sorry

/-- Proves `WaitSetWaitWaiterQueuesLinked`. -/
public theorem waitSetWaitWaiterQueuesLinked : WaitSetWaitWaiterQueuesLinked := by
  sorry

/-- Proves `WaitSetWaitDirectQueuesLinked`. -/
public theorem waitSetWaitDirectQueuesLinked : WaitSetWaitDirectQueuesLinked := by
  sorry

/-- Proves `WaitSetWaitDeadlinesLinked`. -/
public theorem waitSetWaitDeadlinesLinked : WaitSetWaitDeadlinesLinked := by
  sorry

/-- Proves `WaitSetWaitRegistrationsLinked`. -/
public theorem waitSetWaitRegistrationsLinked : WaitSetWaitRegistrationsLinked := by
  sorry

/-- Proves `WaitSetWaitKindsMatch`. -/
public theorem waitSetWaitKindsMatch : WaitSetWaitKindsMatch := by
  sorry

/-- Proves `WaitSetWaitSourcesDistinct`. -/
public theorem waitSetWaitSourcesDistinct : WaitSetWaitSourcesDistinct := by
  sorry

/-- Proves `WaitSetWaitDirectWaitsOnZero`. -/
public theorem waitSetWaitDirectWaitsOnZero : WaitSetWaitDirectWaitsOnZero := by
  sorry

/-- Proves `WaitSetWaitPausesSettled`. -/
public theorem waitSetWaitPausesSettled : WaitSetWaitPausesSettled := by
  sorry

/-- Proves `BeginWellFormed`. -/
public theorem beginWellFormed : BeginWellFormed := by
  sorry

/-- Proves `BeginWaiterQueuesLinked`. -/
public theorem beginWaiterQueuesLinked : BeginWaiterQueuesLinked := by
  sorry

/-- Proves `BeginDirectQueuesLinked`. -/
public theorem beginDirectQueuesLinked : BeginDirectQueuesLinked := by
  sorry

/-- Proves `BeginDeadlinesLinked`. -/
public theorem beginDeadlinesLinked : BeginDeadlinesLinked := by
  sorry

/-- Proves `BeginRegistrationsLinked`. -/
public theorem beginRegistrationsLinked : BeginRegistrationsLinked := by
  sorry

/-- Proves `BeginKindsMatch`. -/
public theorem beginKindsMatch : BeginKindsMatch := by
  sorry

/-- Proves `BeginSourcesDistinct`. -/
public theorem beginSourcesDistinct : BeginSourcesDistinct := by
  sorry

/-- Proves `BeginDirectWaitsOnZero`. -/
public theorem beginDirectWaitsOnZero : BeginDirectWaitsOnZero := by
  sorry

/-- Proves `BeginPausesSettled`. -/
public theorem beginPausesSettled : BeginPausesSettled := by
  sorry

/-- Proves `DeliverWellFormed`. -/
public theorem deliverWellFormed : DeliverWellFormed := by
  sorry

/-- Proves `DeliverWaiterQueuesLinked`. -/
public theorem deliverWaiterQueuesLinked : DeliverWaiterQueuesLinked := by
  sorry

/-- Proves `DeliverDirectQueuesLinked`. -/
public theorem deliverDirectQueuesLinked : DeliverDirectQueuesLinked := by
  sorry

/-- Proves `DeliverDeadlinesLinked`. -/
public theorem deliverDeadlinesLinked : DeliverDeadlinesLinked := by
  sorry

/-- Proves `DeliverRegistrationsLinked`. -/
public theorem deliverRegistrationsLinked : DeliverRegistrationsLinked := by
  sorry

/-- Proves `DeliverKindsMatch`. -/
public theorem deliverKindsMatch : DeliverKindsMatch := by
  sorry

/-- Proves `DeliverSourcesDistinct`. -/
public theorem deliverSourcesDistinct : DeliverSourcesDistinct := by
  sorry

/-- Proves `DeliverDirectWaitsOnZero`. -/
public theorem deliverDirectWaitsOnZero : DeliverDirectWaitsOnZero := by
  sorry

/-- Proves `DeliverPausesSettled`. -/
public theorem deliverPausesSettled : DeliverPausesSettled := by
  sorry

/-- Proves `CompleteWellFormed`. -/
public theorem completeWellFormed : CompleteWellFormed := by
  sorry

/-- Proves `CompleteWaiterQueuesLinked`. -/
public theorem completeWaiterQueuesLinked : CompleteWaiterQueuesLinked := by
  sorry

/-- Proves `CompleteDirectQueuesLinked`. -/
public theorem completeDirectQueuesLinked : CompleteDirectQueuesLinked := by
  sorry

/-- Proves `CompleteDeadlinesLinked`. -/
public theorem completeDeadlinesLinked : CompleteDeadlinesLinked := by
  sorry

/-- Proves `CompleteRegistrationsLinked`. -/
public theorem completeRegistrationsLinked : CompleteRegistrationsLinked := by
  sorry

/-- Proves `CompleteKindsMatch`. -/
public theorem completeKindsMatch : CompleteKindsMatch := by
  sorry

/-- Proves `CompleteSourcesDistinct`. -/
public theorem completeSourcesDistinct : CompleteSourcesDistinct := by
  sorry

/-- Proves `CompleteDirectWaitsOnZero`. -/
public theorem completeDirectWaitsOnZero : CompleteDirectWaitsOnZero := by
  sorry

/-- Proves `CompletePausesSettled`. -/
public theorem completePausesSettled : CompletePausesSettled := by
  sorry

/-- Proves `SourceReadyWellFormed`. -/
public theorem sourceReadyWellFormed : SourceReadyWellFormed := by
  sorry

/-- Proves `SourceReadyWaiterQueuesLinked`. -/
public theorem sourceReadyWaiterQueuesLinked : SourceReadyWaiterQueuesLinked := by
  sorry

/-- Proves `SourceReadyDirectQueuesLinked`. -/
public theorem sourceReadyDirectQueuesLinked : SourceReadyDirectQueuesLinked := by
  sorry

/-- Proves `SourceReadyDeadlinesLinked`. -/
public theorem sourceReadyDeadlinesLinked : SourceReadyDeadlinesLinked := by
  sorry

/-- Proves `SourceReadyRegistrationsLinked`. -/
public theorem sourceReadyRegistrationsLinked : SourceReadyRegistrationsLinked := by
  sorry

/-- Proves `SourceReadyKindsMatch`. -/
public theorem sourceReadyKindsMatch : SourceReadyKindsMatch := by
  sorry

/-- Proves `SourceReadySourcesDistinct`. -/
public theorem sourceReadySourcesDistinct : SourceReadySourcesDistinct := by
  sorry

/-- Proves `SourceReadyDirectWaitsOnZero`. -/
public theorem sourceReadyDirectWaitsOnZero : SourceReadyDirectWaitsOnZero := by
  sorry

/-- Proves `SourceReadyPausesSettled`. -/
public theorem sourceReadyPausesSettled : SourceReadyPausesSettled := by
  sorry

/-- Proves `DrainWellFormed`. -/
public theorem drainWellFormed : DrainWellFormed := by
  sorry

/-- Proves `DrainWaiterQueuesLinked`. -/
public theorem drainWaiterQueuesLinked : DrainWaiterQueuesLinked := by
  sorry

/-- Proves `DrainDirectQueuesLinked`. -/
public theorem drainDirectQueuesLinked : DrainDirectQueuesLinked := by
  sorry

/-- Proves `DrainDeadlinesLinked`. -/
public theorem drainDeadlinesLinked : DrainDeadlinesLinked := by
  sorry

/-- Proves `DrainRegistrationsLinked`. -/
public theorem drainRegistrationsLinked : DrainRegistrationsLinked := by
  sorry

/-- Proves `DrainKindsMatch`. -/
public theorem drainKindsMatch : DrainKindsMatch := by
  sorry

/-- Proves `DrainSourcesDistinct`. -/
public theorem drainSourcesDistinct : DrainSourcesDistinct := by
  sorry

/-- Proves `DrainDirectWaitsOnZero`. -/
public theorem drainDirectWaitsOnZero : DrainDirectWaitsOnZero := by
  sorry

/-- Proves `DrainPausesSettled`. -/
public theorem drainPausesSettled : DrainPausesSettled := by
  sorry

/-- Proves `UnpauseWellFormed`. -/
public theorem unpauseWellFormed : UnpauseWellFormed := by
  sorry

/-- Proves `UnpauseWaiterQueuesLinked`. -/
public theorem unpauseWaiterQueuesLinked : UnpauseWaiterQueuesLinked := by
  sorry

/-- Proves `UnpauseDirectQueuesLinked`. -/
public theorem unpauseDirectQueuesLinked : UnpauseDirectQueuesLinked := by
  sorry

/-- Proves `UnpauseDeadlinesLinked`. -/
public theorem unpauseDeadlinesLinked : UnpauseDeadlinesLinked := by
  sorry

/-- Proves `UnpauseRegistrationsLinked`. -/
public theorem unpauseRegistrationsLinked : UnpauseRegistrationsLinked := by
  sorry

/-- Proves `UnpauseKindsMatch`. -/
public theorem unpauseKindsMatch : UnpauseKindsMatch := by
  sorry

/-- Proves `UnpauseSourcesDistinct`. -/
public theorem unpauseSourcesDistinct : UnpauseSourcesDistinct := by
  sorry

/-- Proves `UnpauseDirectWaitsOnZero`. -/
public theorem unpauseDirectWaitsOnZero : UnpauseDirectWaitsOnZero := by
  sorry

/-- Proves `UnpausePausesSettled`. -/
public theorem unpausePausesSettled : UnpausePausesSettled := by
  sorry

/-- Proves `CancelWellFormed`. -/
public theorem cancelWellFormed : CancelWellFormed := by
  sorry

/-- Proves `CancelWaiterQueuesLinked`. -/
public theorem cancelWaiterQueuesLinked : CancelWaiterQueuesLinked := by
  sorry

/-- Proves `CancelDirectQueuesLinked`. -/
public theorem cancelDirectQueuesLinked : CancelDirectQueuesLinked := by
  sorry

/-- Proves `CancelDeadlinesLinked`. -/
public theorem cancelDeadlinesLinked : CancelDeadlinesLinked := by
  sorry

/-- Proves `CancelRegistrationsLinked`. -/
public theorem cancelRegistrationsLinked : CancelRegistrationsLinked := by
  sorry

/-- Proves `CancelKindsMatch`. -/
public theorem cancelKindsMatch : CancelKindsMatch := by
  sorry

/-- Proves `CancelSourcesDistinct`. -/
public theorem cancelSourcesDistinct : CancelSourcesDistinct := by
  sorry

/-- Proves `CancelDirectWaitsOnZero`. -/
public theorem cancelDirectWaitsOnZero : CancelDirectWaitsOnZero := by
  sorry

/-- Proves `CancelPausesSettled`. -/
public theorem cancelPausesSettled : CancelPausesSettled := by
  sorry

end Krepi.Proofs.Waits.Invariants
