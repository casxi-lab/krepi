module

public import Krepi.SpecProperties.Waits.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Waits.WaitBootLemmas
import Krepi.Proofs.Waits.WaitStepLemmas

/-!
# Waits: proofs of the invariants

One theorem for each registered statement of
`Krepi.SpecProperties.Waits.Invariants`, whose type is exactly that statement,
in the order of that module: the establishment of each invariant by the boot;
and for each of the thirteen write entries, that it keeps the state
well-formed and each functional invariant, on a well-formed state where all of
them hold, from a call with the premises that its composer checks.

Every theorem here is proved: those of the boot from `boot_wellFormed` and
`boot_holds` of `Krepi.Proofs.Waits.WaitBootLemmas`, and those of each write entry
as one part of `<entry>_holds` of `Krepi.Proofs.Waits.WaitStepLemmas`, which gives
the structural invariant and all functional ones and takes the entry as a step
of one kind. Below those are the end of a
wait (`Krepi.Proofs.Waits.WaitEndLemmas`), its beginning
(`Krepi.Proofs.Waits.WaitBeginLemmas`) and the writes that change no queue
(`Krepi.Proofs.Waits.WaitSmallLemmas`). No proof module imports this one; lemmas
that several proof modules share go into modules of their own that hold no
registered theorem. Mathlib is imported so that the gate counts the heartbeats
of each theorem. The feature document of the component covers the waits of calls
and receives alone, so the theorems name no feature ID.
-/

namespace Krepi.Proofs.Waits.Invariants

open Krepi.SpecProperties.Waits WaitBootLemmas WaitStepLemmas

/-- Proves `BootWellFormed`. -/
public theorem bootWellFormed : BootWellFormed := fun _ => boot_wellFormed

/-- Proves `BootWaiterQueuesLinked`. -/
public theorem bootWaiterQueuesLinked : BootWaiterQueuesLinked := fun _ h => (boot_holds h).1

/-- Proves `BootDirectQueuesLinked`. -/
public theorem bootDirectQueuesLinked : BootDirectQueuesLinked := fun _ h => (boot_holds h).2.1

/-- Proves `BootDeadlinesLinked`. -/
public theorem bootDeadlinesLinked : BootDeadlinesLinked := fun _ h => (boot_holds h).2.2.1

/-- Proves `BootRegistrationsLinked`. -/
public theorem bootRegistrationsLinked : BootRegistrationsLinked :=
  fun _ h => (boot_holds h).2.2.2.1

/-- Proves `BootKindsMatch`. -/
public theorem bootKindsMatch : BootKindsMatch := fun _ h => (boot_holds h).2.2.2.2.1

/-- Proves `BootSourcesDistinct`. -/
public theorem bootSourcesDistinct : BootSourcesDistinct := fun _ h => (boot_holds h).2.2.2.2.2.1

/-- Proves `BootDirectWaitsOnZero`. -/
public theorem bootDirectWaitsOnZero : BootDirectWaitsOnZero :=
  fun _ h => (boot_holds h).2.2.2.2.2.2.1

/-- Proves `BootPausesSettled`. -/
public theorem bootPausesSettled : BootPausesSettled := fun _ h => (boot_holds h).2.2.2.2.2.2.2

/-- Proves `SignalWellFormed`. -/
public theorem signalWellFormed : SignalWellFormed := fun _ _ hw hs h => (signal_holds hw hs h).1

/-- Proves `SignalWaiterQueuesLinked`. -/
public theorem signalWaiterQueuesLinked : SignalWaiterQueuesLinked :=
  fun _ _ hw hs h => (signal_holds hw hs h).2.1

/-- Proves `SignalDirectQueuesLinked`. -/
public theorem signalDirectQueuesLinked : SignalDirectQueuesLinked :=
  fun _ _ hw hs h => (signal_holds hw hs h).2.2.1

/-- Proves `SignalDeadlinesLinked`. -/
public theorem signalDeadlinesLinked : SignalDeadlinesLinked :=
  fun _ _ hw hs h => (signal_holds hw hs h).2.2.2.1

/-- Proves `SignalRegistrationsLinked`. -/
public theorem signalRegistrationsLinked : SignalRegistrationsLinked :=
  fun _ _ hw hs h => (signal_holds hw hs h).2.2.2.2.1

/-- Proves `SignalKindsMatch`. -/
public theorem signalKindsMatch : SignalKindsMatch :=
  fun _ _ hw hs h => (signal_holds hw hs h).2.2.2.2.2.1

/-- Proves `SignalSourcesDistinct`. -/
public theorem signalSourcesDistinct : SignalSourcesDistinct :=
  fun _ _ hw hs h => (signal_holds hw hs h).2.2.2.2.2.2.1

/-- Proves `SignalDirectWaitsOnZero`. -/
public theorem signalDirectWaitsOnZero : SignalDirectWaitsOnZero :=
  fun _ _ hw hs h => (signal_holds hw hs h).2.2.2.2.2.2.2.1

/-- Proves `SignalPausesSettled`. -/
public theorem signalPausesSettled : SignalPausesSettled :=
  fun _ _ hw hs h => (signal_holds hw hs h).2.2.2.2.2.2.2.2

/-- Proves `WaitWellFormed`. -/
public theorem waitWellFormed : WaitWellFormed := fun _ _ hw hs h => (wait_holds hw hs h).1

/-- Proves `WaitWaiterQueuesLinked`. -/
public theorem waitWaiterQueuesLinked : WaitWaiterQueuesLinked :=
  fun _ _ hw hs h => (wait_holds hw hs h).2.1

/-- Proves `WaitDirectQueuesLinked`. -/
public theorem waitDirectQueuesLinked : WaitDirectQueuesLinked :=
  fun _ _ hw hs h => (wait_holds hw hs h).2.2.1

/-- Proves `WaitDeadlinesLinked`. -/
public theorem waitDeadlinesLinked : WaitDeadlinesLinked :=
  fun _ _ hw hs h => (wait_holds hw hs h).2.2.2.1

/-- Proves `WaitRegistrationsLinked`. -/
public theorem waitRegistrationsLinked : WaitRegistrationsLinked :=
  fun _ _ hw hs h => (wait_holds hw hs h).2.2.2.2.1

/-- Proves `WaitKindsMatch`. -/
public theorem waitKindsMatch : WaitKindsMatch :=
  fun _ _ hw hs h => (wait_holds hw hs h).2.2.2.2.2.1

/-- Proves `WaitSourcesDistinct`. -/
public theorem waitSourcesDistinct : WaitSourcesDistinct :=
  fun _ _ hw hs h => (wait_holds hw hs h).2.2.2.2.2.2.1

/-- Proves `WaitDirectWaitsOnZero`. -/
public theorem waitDirectWaitsOnZero : WaitDirectWaitsOnZero :=
  fun _ _ hw hs h => (wait_holds hw hs h).2.2.2.2.2.2.2.1

/-- Proves `WaitPausesSettled`. -/
public theorem waitPausesSettled : WaitPausesSettled :=
  fun _ _ hw hs h => (wait_holds hw hs h).2.2.2.2.2.2.2.2

/-- Proves `SleepWellFormed`. -/
public theorem sleepWellFormed : SleepWellFormed := fun _ _ hw hs h => (sleep_holds hw hs h).1

/-- Proves `SleepWaiterQueuesLinked`. -/
public theorem sleepWaiterQueuesLinked : SleepWaiterQueuesLinked :=
  fun _ _ hw hs h => (sleep_holds hw hs h).2.1

/-- Proves `SleepDirectQueuesLinked`. -/
public theorem sleepDirectQueuesLinked : SleepDirectQueuesLinked :=
  fun _ _ hw hs h => (sleep_holds hw hs h).2.2.1

/-- Proves `SleepDeadlinesLinked`. -/
public theorem sleepDeadlinesLinked : SleepDeadlinesLinked :=
  fun _ _ hw hs h => (sleep_holds hw hs h).2.2.2.1

/-- Proves `SleepRegistrationsLinked`. -/
public theorem sleepRegistrationsLinked : SleepRegistrationsLinked :=
  fun _ _ hw hs h => (sleep_holds hw hs h).2.2.2.2.1

/-- Proves `SleepKindsMatch`. -/
public theorem sleepKindsMatch : SleepKindsMatch :=
  fun _ _ hw hs h => (sleep_holds hw hs h).2.2.2.2.2.1

/-- Proves `SleepSourcesDistinct`. -/
public theorem sleepSourcesDistinct : SleepSourcesDistinct :=
  fun _ _ hw hs h => (sleep_holds hw hs h).2.2.2.2.2.2.1

/-- Proves `SleepDirectWaitsOnZero`. -/
public theorem sleepDirectWaitsOnZero : SleepDirectWaitsOnZero :=
  fun _ _ hw hs h => (sleep_holds hw hs h).2.2.2.2.2.2.2.1

/-- Proves `SleepPausesSettled`. -/
public theorem sleepPausesSettled : SleepPausesSettled :=
  fun _ _ hw hs h => (sleep_holds hw hs h).2.2.2.2.2.2.2.2

/-- Proves `WaitSetAddWellFormed`. -/
public theorem waitSetAddWellFormed : WaitSetAddWellFormed :=
  fun _ _ hw hs h => (waitSetAdd_holds hw hs h).1

/-- Proves `WaitSetAddWaiterQueuesLinked`. -/
public theorem waitSetAddWaiterQueuesLinked : WaitSetAddWaiterQueuesLinked :=
  fun _ _ hw hs h => (waitSetAdd_holds hw hs h).2.1

/-- Proves `WaitSetAddDirectQueuesLinked`. -/
public theorem waitSetAddDirectQueuesLinked : WaitSetAddDirectQueuesLinked :=
  fun _ _ hw hs h => (waitSetAdd_holds hw hs h).2.2.1

/-- Proves `WaitSetAddDeadlinesLinked`. -/
public theorem waitSetAddDeadlinesLinked : WaitSetAddDeadlinesLinked :=
  fun _ _ hw hs h => (waitSetAdd_holds hw hs h).2.2.2.1

/-- Proves `WaitSetAddRegistrationsLinked`. -/
public theorem waitSetAddRegistrationsLinked : WaitSetAddRegistrationsLinked :=
  fun _ _ hw hs h => (waitSetAdd_holds hw hs h).2.2.2.2.1

/-- Proves `WaitSetAddKindsMatch`. -/
public theorem waitSetAddKindsMatch : WaitSetAddKindsMatch :=
  fun _ _ hw hs h => (waitSetAdd_holds hw hs h).2.2.2.2.2.1

/-- Proves `WaitSetAddSourcesDistinct`. -/
public theorem waitSetAddSourcesDistinct : WaitSetAddSourcesDistinct :=
  fun _ _ hw hs h => (waitSetAdd_holds hw hs h).2.2.2.2.2.2.1

/-- Proves `WaitSetAddDirectWaitsOnZero`. -/
public theorem waitSetAddDirectWaitsOnZero : WaitSetAddDirectWaitsOnZero :=
  fun _ _ hw hs h => (waitSetAdd_holds hw hs h).2.2.2.2.2.2.2.1

/-- Proves `WaitSetAddPausesSettled`. -/
public theorem waitSetAddPausesSettled : WaitSetAddPausesSettled :=
  fun _ _ hw hs h => (waitSetAdd_holds hw hs h).2.2.2.2.2.2.2.2

/-- Proves `WaitSetRemoveWellFormed`. -/
public theorem waitSetRemoveWellFormed : WaitSetRemoveWellFormed :=
  fun _ _ hw hs h => (waitSetRemove_holds hw hs h).1

/-- Proves `WaitSetRemoveWaiterQueuesLinked`. -/
public theorem waitSetRemoveWaiterQueuesLinked : WaitSetRemoveWaiterQueuesLinked :=
  fun _ _ hw hs h => (waitSetRemove_holds hw hs h).2.1

/-- Proves `WaitSetRemoveDirectQueuesLinked`. -/
public theorem waitSetRemoveDirectQueuesLinked : WaitSetRemoveDirectQueuesLinked :=
  fun _ _ hw hs h => (waitSetRemove_holds hw hs h).2.2.1

/-- Proves `WaitSetRemoveDeadlinesLinked`. -/
public theorem waitSetRemoveDeadlinesLinked : WaitSetRemoveDeadlinesLinked :=
  fun _ _ hw hs h => (waitSetRemove_holds hw hs h).2.2.2.1

/-- Proves `WaitSetRemoveRegistrationsLinked`. -/
public theorem waitSetRemoveRegistrationsLinked : WaitSetRemoveRegistrationsLinked :=
  fun _ _ hw hs h => (waitSetRemove_holds hw hs h).2.2.2.2.1

/-- Proves `WaitSetRemoveKindsMatch`. -/
public theorem waitSetRemoveKindsMatch : WaitSetRemoveKindsMatch :=
  fun _ _ hw hs h => (waitSetRemove_holds hw hs h).2.2.2.2.2.1

/-- Proves `WaitSetRemoveSourcesDistinct`. -/
public theorem waitSetRemoveSourcesDistinct : WaitSetRemoveSourcesDistinct :=
  fun _ _ hw hs h => (waitSetRemove_holds hw hs h).2.2.2.2.2.2.1

/-- Proves `WaitSetRemoveDirectWaitsOnZero`. -/
public theorem waitSetRemoveDirectWaitsOnZero : WaitSetRemoveDirectWaitsOnZero :=
  fun _ _ hw hs h => (waitSetRemove_holds hw hs h).2.2.2.2.2.2.2.1

/-- Proves `WaitSetRemovePausesSettled`. -/
public theorem waitSetRemovePausesSettled : WaitSetRemovePausesSettled :=
  fun _ _ hw hs h => (waitSetRemove_holds hw hs h).2.2.2.2.2.2.2.2

/-- Proves `WaitSetWaitWellFormed`. -/
public theorem waitSetWaitWellFormed : WaitSetWaitWellFormed :=
  fun _ _ hw hs h => (waitSetWait_holds hw hs h).1

/-- Proves `WaitSetWaitWaiterQueuesLinked`. -/
public theorem waitSetWaitWaiterQueuesLinked : WaitSetWaitWaiterQueuesLinked :=
  fun _ _ hw hs h => (waitSetWait_holds hw hs h).2.1

/-- Proves `WaitSetWaitDirectQueuesLinked`. -/
public theorem waitSetWaitDirectQueuesLinked : WaitSetWaitDirectQueuesLinked :=
  fun _ _ hw hs h => (waitSetWait_holds hw hs h).2.2.1

/-- Proves `WaitSetWaitDeadlinesLinked`. -/
public theorem waitSetWaitDeadlinesLinked : WaitSetWaitDeadlinesLinked :=
  fun _ _ hw hs h => (waitSetWait_holds hw hs h).2.2.2.1

/-- Proves `WaitSetWaitRegistrationsLinked`. -/
public theorem waitSetWaitRegistrationsLinked : WaitSetWaitRegistrationsLinked :=
  fun _ _ hw hs h => (waitSetWait_holds hw hs h).2.2.2.2.1

/-- Proves `WaitSetWaitKindsMatch`. -/
public theorem waitSetWaitKindsMatch : WaitSetWaitKindsMatch :=
  fun _ _ hw hs h => (waitSetWait_holds hw hs h).2.2.2.2.2.1

/-- Proves `WaitSetWaitSourcesDistinct`. -/
public theorem waitSetWaitSourcesDistinct : WaitSetWaitSourcesDistinct :=
  fun _ _ hw hs h => (waitSetWait_holds hw hs h).2.2.2.2.2.2.1

/-- Proves `WaitSetWaitDirectWaitsOnZero`. -/
public theorem waitSetWaitDirectWaitsOnZero : WaitSetWaitDirectWaitsOnZero :=
  fun _ _ hw hs h => (waitSetWait_holds hw hs h).2.2.2.2.2.2.2.1

/-- Proves `WaitSetWaitPausesSettled`. -/
public theorem waitSetWaitPausesSettled : WaitSetWaitPausesSettled :=
  fun _ _ hw hs h => (waitSetWait_holds hw hs h).2.2.2.2.2.2.2.2

/-- Proves `BeginWellFormed`. -/
public theorem beginWellFormed : BeginWellFormed := fun _ _ hw hs h => (begin_holds hw hs h).1

/-- Proves `BeginWaiterQueuesLinked`. -/
public theorem beginWaiterQueuesLinked : BeginWaiterQueuesLinked :=
  fun _ _ hw hs h => (begin_holds hw hs h).2.1

/-- Proves `BeginDirectQueuesLinked`. -/
public theorem beginDirectQueuesLinked : BeginDirectQueuesLinked :=
  fun _ _ hw hs h => (begin_holds hw hs h).2.2.1

/-- Proves `BeginDeadlinesLinked`. -/
public theorem beginDeadlinesLinked : BeginDeadlinesLinked :=
  fun _ _ hw hs h => (begin_holds hw hs h).2.2.2.1

/-- Proves `BeginRegistrationsLinked`. -/
public theorem beginRegistrationsLinked : BeginRegistrationsLinked :=
  fun _ _ hw hs h => (begin_holds hw hs h).2.2.2.2.1

/-- Proves `BeginKindsMatch`. -/
public theorem beginKindsMatch : BeginKindsMatch :=
  fun _ _ hw hs h => (begin_holds hw hs h).2.2.2.2.2.1

/-- Proves `BeginSourcesDistinct`. -/
public theorem beginSourcesDistinct : BeginSourcesDistinct :=
  fun _ _ hw hs h => (begin_holds hw hs h).2.2.2.2.2.2.1

/-- Proves `BeginDirectWaitsOnZero`. -/
public theorem beginDirectWaitsOnZero : BeginDirectWaitsOnZero :=
  fun _ _ hw hs h => (begin_holds hw hs h).2.2.2.2.2.2.2.1

/-- Proves `BeginPausesSettled`. -/
public theorem beginPausesSettled : BeginPausesSettled :=
  fun _ _ hw hs h => (begin_holds hw hs h).2.2.2.2.2.2.2.2

/-- Proves `DeliverWellFormed`. -/
public theorem deliverWellFormed : DeliverWellFormed := fun _ _ hw hs h => (deliver_holds hw hs h).1

/-- Proves `DeliverWaiterQueuesLinked`. -/
public theorem deliverWaiterQueuesLinked : DeliverWaiterQueuesLinked :=
  fun _ _ hw hs h => (deliver_holds hw hs h).2.1

/-- Proves `DeliverDirectQueuesLinked`. -/
public theorem deliverDirectQueuesLinked : DeliverDirectQueuesLinked :=
  fun _ _ hw hs h => (deliver_holds hw hs h).2.2.1

/-- Proves `DeliverDeadlinesLinked`. -/
public theorem deliverDeadlinesLinked : DeliverDeadlinesLinked :=
  fun _ _ hw hs h => (deliver_holds hw hs h).2.2.2.1

/-- Proves `DeliverRegistrationsLinked`. -/
public theorem deliverRegistrationsLinked : DeliverRegistrationsLinked :=
  fun _ _ hw hs h => (deliver_holds hw hs h).2.2.2.2.1

/-- Proves `DeliverKindsMatch`. -/
public theorem deliverKindsMatch : DeliverKindsMatch :=
  fun _ _ hw hs h => (deliver_holds hw hs h).2.2.2.2.2.1

/-- Proves `DeliverSourcesDistinct`. -/
public theorem deliverSourcesDistinct : DeliverSourcesDistinct :=
  fun _ _ hw hs h => (deliver_holds hw hs h).2.2.2.2.2.2.1

/-- Proves `DeliverDirectWaitsOnZero`. -/
public theorem deliverDirectWaitsOnZero : DeliverDirectWaitsOnZero :=
  fun _ _ hw hs h => (deliver_holds hw hs h).2.2.2.2.2.2.2.1

/-- Proves `DeliverPausesSettled`. -/
public theorem deliverPausesSettled : DeliverPausesSettled :=
  fun _ _ hw hs h => (deliver_holds hw hs h).2.2.2.2.2.2.2.2

/-- Proves `CompleteWellFormed`. -/
public theorem completeWellFormed : CompleteWellFormed :=
  fun _ _ hw hs h => (complete_holds hw hs h).1

/-- Proves `CompleteWaiterQueuesLinked`. -/
public theorem completeWaiterQueuesLinked : CompleteWaiterQueuesLinked :=
  fun _ _ hw hs h => (complete_holds hw hs h).2.1

/-- Proves `CompleteDirectQueuesLinked`. -/
public theorem completeDirectQueuesLinked : CompleteDirectQueuesLinked :=
  fun _ _ hw hs h => (complete_holds hw hs h).2.2.1

/-- Proves `CompleteDeadlinesLinked`. -/
public theorem completeDeadlinesLinked : CompleteDeadlinesLinked :=
  fun _ _ hw hs h => (complete_holds hw hs h).2.2.2.1

/-- Proves `CompleteRegistrationsLinked`. -/
public theorem completeRegistrationsLinked : CompleteRegistrationsLinked :=
  fun _ _ hw hs h => (complete_holds hw hs h).2.2.2.2.1

/-- Proves `CompleteKindsMatch`. -/
public theorem completeKindsMatch : CompleteKindsMatch :=
  fun _ _ hw hs h => (complete_holds hw hs h).2.2.2.2.2.1

/-- Proves `CompleteSourcesDistinct`. -/
public theorem completeSourcesDistinct : CompleteSourcesDistinct :=
  fun _ _ hw hs h => (complete_holds hw hs h).2.2.2.2.2.2.1

/-- Proves `CompleteDirectWaitsOnZero`. -/
public theorem completeDirectWaitsOnZero : CompleteDirectWaitsOnZero :=
  fun _ _ hw hs h => (complete_holds hw hs h).2.2.2.2.2.2.2.1

/-- Proves `CompletePausesSettled`. -/
public theorem completePausesSettled : CompletePausesSettled :=
  fun _ _ hw hs h => (complete_holds hw hs h).2.2.2.2.2.2.2.2

/-- Proves `SourceReadyWellFormed`. -/
public theorem sourceReadyWellFormed : SourceReadyWellFormed :=
  fun _ _ hw hs h => (sourceReady_holds hw hs h).1

/-- Proves `SourceReadyWaiterQueuesLinked`. -/
public theorem sourceReadyWaiterQueuesLinked : SourceReadyWaiterQueuesLinked :=
  fun _ _ hw hs h => (sourceReady_holds hw hs h).2.1

/-- Proves `SourceReadyDirectQueuesLinked`. -/
public theorem sourceReadyDirectQueuesLinked : SourceReadyDirectQueuesLinked :=
  fun _ _ hw hs h => (sourceReady_holds hw hs h).2.2.1

/-- Proves `SourceReadyDeadlinesLinked`. -/
public theorem sourceReadyDeadlinesLinked : SourceReadyDeadlinesLinked :=
  fun _ _ hw hs h => (sourceReady_holds hw hs h).2.2.2.1

/-- Proves `SourceReadyRegistrationsLinked`. -/
public theorem sourceReadyRegistrationsLinked : SourceReadyRegistrationsLinked :=
  fun _ _ hw hs h => (sourceReady_holds hw hs h).2.2.2.2.1

/-- Proves `SourceReadyKindsMatch`. -/
public theorem sourceReadyKindsMatch : SourceReadyKindsMatch :=
  fun _ _ hw hs h => (sourceReady_holds hw hs h).2.2.2.2.2.1

/-- Proves `SourceReadySourcesDistinct`. -/
public theorem sourceReadySourcesDistinct : SourceReadySourcesDistinct :=
  fun _ _ hw hs h => (sourceReady_holds hw hs h).2.2.2.2.2.2.1

/-- Proves `SourceReadyDirectWaitsOnZero`. -/
public theorem sourceReadyDirectWaitsOnZero : SourceReadyDirectWaitsOnZero :=
  fun _ _ hw hs h => (sourceReady_holds hw hs h).2.2.2.2.2.2.2.1

/-- Proves `SourceReadyPausesSettled`. -/
public theorem sourceReadyPausesSettled : SourceReadyPausesSettled :=
  fun _ _ hw hs h => (sourceReady_holds hw hs h).2.2.2.2.2.2.2.2

/-- Proves `DrainWellFormed`. -/
public theorem drainWellFormed : DrainWellFormed := fun _ _ hw hs h => (drain_holds hw hs h).1

/-- Proves `DrainWaiterQueuesLinked`. -/
public theorem drainWaiterQueuesLinked : DrainWaiterQueuesLinked :=
  fun _ _ hw hs h => (drain_holds hw hs h).2.1

/-- Proves `DrainDirectQueuesLinked`. -/
public theorem drainDirectQueuesLinked : DrainDirectQueuesLinked :=
  fun _ _ hw hs h => (drain_holds hw hs h).2.2.1

/-- Proves `DrainDeadlinesLinked`. -/
public theorem drainDeadlinesLinked : DrainDeadlinesLinked :=
  fun _ _ hw hs h => (drain_holds hw hs h).2.2.2.1

/-- Proves `DrainRegistrationsLinked`. -/
public theorem drainRegistrationsLinked : DrainRegistrationsLinked :=
  fun _ _ hw hs h => (drain_holds hw hs h).2.2.2.2.1

/-- Proves `DrainKindsMatch`. -/
public theorem drainKindsMatch : DrainKindsMatch :=
  fun _ _ hw hs h => (drain_holds hw hs h).2.2.2.2.2.1

/-- Proves `DrainSourcesDistinct`. -/
public theorem drainSourcesDistinct : DrainSourcesDistinct :=
  fun _ _ hw hs h => (drain_holds hw hs h).2.2.2.2.2.2.1

/-- Proves `DrainDirectWaitsOnZero`. -/
public theorem drainDirectWaitsOnZero : DrainDirectWaitsOnZero :=
  fun _ _ hw hs h => (drain_holds hw hs h).2.2.2.2.2.2.2.1

/-- Proves `DrainPausesSettled`. -/
public theorem drainPausesSettled : DrainPausesSettled :=
  fun _ _ hw hs h => (drain_holds hw hs h).2.2.2.2.2.2.2.2

/-- Proves `UnpauseWellFormed`. -/
public theorem unpauseWellFormed : UnpauseWellFormed := fun _ _ hw hs h => (unpause_holds hw hs h).1

/-- Proves `UnpauseWaiterQueuesLinked`. -/
public theorem unpauseWaiterQueuesLinked : UnpauseWaiterQueuesLinked :=
  fun _ _ hw hs h => (unpause_holds hw hs h).2.1

/-- Proves `UnpauseDirectQueuesLinked`. -/
public theorem unpauseDirectQueuesLinked : UnpauseDirectQueuesLinked :=
  fun _ _ hw hs h => (unpause_holds hw hs h).2.2.1

/-- Proves `UnpauseDeadlinesLinked`. -/
public theorem unpauseDeadlinesLinked : UnpauseDeadlinesLinked :=
  fun _ _ hw hs h => (unpause_holds hw hs h).2.2.2.1

/-- Proves `UnpauseRegistrationsLinked`. -/
public theorem unpauseRegistrationsLinked : UnpauseRegistrationsLinked :=
  fun _ _ hw hs h => (unpause_holds hw hs h).2.2.2.2.1

/-- Proves `UnpauseKindsMatch`. -/
public theorem unpauseKindsMatch : UnpauseKindsMatch :=
  fun _ _ hw hs h => (unpause_holds hw hs h).2.2.2.2.2.1

/-- Proves `UnpauseSourcesDistinct`. -/
public theorem unpauseSourcesDistinct : UnpauseSourcesDistinct :=
  fun _ _ hw hs h => (unpause_holds hw hs h).2.2.2.2.2.2.1

/-- Proves `UnpauseDirectWaitsOnZero`. -/
public theorem unpauseDirectWaitsOnZero : UnpauseDirectWaitsOnZero :=
  fun _ _ hw hs h => (unpause_holds hw hs h).2.2.2.2.2.2.2.1

/-- Proves `UnpausePausesSettled`. -/
public theorem unpausePausesSettled : UnpausePausesSettled :=
  fun _ _ hw hs h => (unpause_holds hw hs h).2.2.2.2.2.2.2.2

/-- Proves `CancelWellFormed`. -/
public theorem cancelWellFormed : CancelWellFormed := fun _ _ hw hs h => (cancel_holds hw hs h).1

/-- Proves `CancelWaiterQueuesLinked`. -/
public theorem cancelWaiterQueuesLinked : CancelWaiterQueuesLinked :=
  fun _ _ hw hs h => (cancel_holds hw hs h).2.1

/-- Proves `CancelDirectQueuesLinked`. -/
public theorem cancelDirectQueuesLinked : CancelDirectQueuesLinked :=
  fun _ _ hw hs h => (cancel_holds hw hs h).2.2.1

/-- Proves `CancelDeadlinesLinked`. -/
public theorem cancelDeadlinesLinked : CancelDeadlinesLinked :=
  fun _ _ hw hs h => (cancel_holds hw hs h).2.2.2.1

/-- Proves `CancelRegistrationsLinked`. -/
public theorem cancelRegistrationsLinked : CancelRegistrationsLinked :=
  fun _ _ hw hs h => (cancel_holds hw hs h).2.2.2.2.1

/-- Proves `CancelKindsMatch`. -/
public theorem cancelKindsMatch : CancelKindsMatch :=
  fun _ _ hw hs h => (cancel_holds hw hs h).2.2.2.2.2.1

/-- Proves `CancelSourcesDistinct`. -/
public theorem cancelSourcesDistinct : CancelSourcesDistinct :=
  fun _ _ hw hs h => (cancel_holds hw hs h).2.2.2.2.2.2.1

/-- Proves `CancelDirectWaitsOnZero`. -/
public theorem cancelDirectWaitsOnZero : CancelDirectWaitsOnZero :=
  fun _ _ hw hs h => (cancel_holds hw hs h).2.2.2.2.2.2.2.1

/-- Proves `CancelPausesSettled`. -/
public theorem cancelPausesSettled : CancelPausesSettled :=
  fun _ _ hw hs h => (cancel_holds hw hs h).2.2.2.2.2.2.2.2

end Krepi.Proofs.Waits.Invariants
