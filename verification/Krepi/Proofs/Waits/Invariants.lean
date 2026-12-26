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
of each theorem.
-/

namespace Krepi.Proofs.Waits.Invariants

open Krepi.SpecProperties.Waits WaitBootLemmas WaitStepLemmas

/-- Proves `BootWellFormed`. Feature: `krepi.kernel.waits`. -/
public theorem bootWellFormed : BootWellFormed := fun _ => boot_wellFormed

/-- Proves `BootWaiterQueuesLinked`. Feature: `krepi.kernel.waits`. -/
public theorem bootWaiterQueuesLinked : BootWaiterQueuesLinked := fun _ h => (boot_holds h).1

/-- Proves `BootDirectQueuesLinked`. Feature: `krepi.kernel.waits`. -/
public theorem bootDirectQueuesLinked : BootDirectQueuesLinked := fun _ h => (boot_holds h).2.1

/-- Proves `BootDeadlinesLinked`. Feature: `krepi.kernel.waits`. -/
public theorem bootDeadlinesLinked : BootDeadlinesLinked := fun _ h => (boot_holds h).2.2.1

/-- Proves `BootRegistrationsLinked`. Feature: `krepi.kernel.waits`. -/
public theorem bootRegistrationsLinked : BootRegistrationsLinked :=
  fun _ h => (boot_holds h).2.2.2.1

/-- Proves `BootKindsMatch`. Feature: `krepi.kernel.waits`. -/
public theorem bootKindsMatch : BootKindsMatch := fun _ h => (boot_holds h).2.2.2.2.1

/-- Proves `BootSourcesDistinct`. Feature: `krepi.kernel.waits`. -/
public theorem bootSourcesDistinct : BootSourcesDistinct := fun _ h => (boot_holds h).2.2.2.2.2.1

/-- Proves `BootDirectWaitsOnZero`. Feature: `krepi.kernel.waits`. -/
public theorem bootDirectWaitsOnZero : BootDirectWaitsOnZero :=
  fun _ h => (boot_holds h).2.2.2.2.2.2.1

/-- Proves `BootPausesSettled`. Feature: `krepi.kernel.waits`. -/
public theorem bootPausesSettled : BootPausesSettled := fun _ h => (boot_holds h).2.2.2.2.2.2.2

/-- Proves `SignalWellFormed`. Feature: `krepi.kernel.waits`. -/
public theorem signalWellFormed : SignalWellFormed := fun _ _ hw hs h => (signal_holds hw hs h).1

/-- Proves `SignalWaiterQueuesLinked`. Feature: `krepi.kernel.waits`. -/
public theorem signalWaiterQueuesLinked : SignalWaiterQueuesLinked :=
  fun _ _ hw hs h => (signal_holds hw hs h).2.1

/-- Proves `SignalDirectQueuesLinked`. Feature: `krepi.kernel.waits`. -/
public theorem signalDirectQueuesLinked : SignalDirectQueuesLinked :=
  fun _ _ hw hs h => (signal_holds hw hs h).2.2.1

/-- Proves `SignalDeadlinesLinked`. Feature: `krepi.kernel.waits`. -/
public theorem signalDeadlinesLinked : SignalDeadlinesLinked :=
  fun _ _ hw hs h => (signal_holds hw hs h).2.2.2.1

/-- Proves `SignalRegistrationsLinked`. Feature: `krepi.kernel.waits`. -/
public theorem signalRegistrationsLinked : SignalRegistrationsLinked :=
  fun _ _ hw hs h => (signal_holds hw hs h).2.2.2.2.1

/-- Proves `SignalKindsMatch`. Feature: `krepi.kernel.waits`. -/
public theorem signalKindsMatch : SignalKindsMatch :=
  fun _ _ hw hs h => (signal_holds hw hs h).2.2.2.2.2.1

/-- Proves `SignalSourcesDistinct`. Feature: `krepi.kernel.waits`. -/
public theorem signalSourcesDistinct : SignalSourcesDistinct :=
  fun _ _ hw hs h => (signal_holds hw hs h).2.2.2.2.2.2.1

/-- Proves `SignalDirectWaitsOnZero`. Feature: `krepi.kernel.waits`. -/
public theorem signalDirectWaitsOnZero : SignalDirectWaitsOnZero :=
  fun _ _ hw hs h => (signal_holds hw hs h).2.2.2.2.2.2.2.1

/-- Proves `SignalPausesSettled`. Feature: `krepi.kernel.waits`. -/
public theorem signalPausesSettled : SignalPausesSettled :=
  fun _ _ hw hs h => (signal_holds hw hs h).2.2.2.2.2.2.2.2

/-- Proves `WaitWellFormed`. Feature: `krepi.kernel.waits`. -/
public theorem waitWellFormed : WaitWellFormed := fun _ _ hw hs h => (wait_holds hw hs h).1

/-- Proves `WaitWaiterQueuesLinked`. Feature: `krepi.kernel.waits`. -/
public theorem waitWaiterQueuesLinked : WaitWaiterQueuesLinked :=
  fun _ _ hw hs h => (wait_holds hw hs h).2.1

/-- Proves `WaitDirectQueuesLinked`. Feature: `krepi.kernel.waits`. -/
public theorem waitDirectQueuesLinked : WaitDirectQueuesLinked :=
  fun _ _ hw hs h => (wait_holds hw hs h).2.2.1

/-- Proves `WaitDeadlinesLinked`. Feature: `krepi.kernel.waits`. -/
public theorem waitDeadlinesLinked : WaitDeadlinesLinked :=
  fun _ _ hw hs h => (wait_holds hw hs h).2.2.2.1

/-- Proves `WaitRegistrationsLinked`. Feature: `krepi.kernel.waits`. -/
public theorem waitRegistrationsLinked : WaitRegistrationsLinked :=
  fun _ _ hw hs h => (wait_holds hw hs h).2.2.2.2.1

/-- Proves `WaitKindsMatch`. Feature: `krepi.kernel.waits`. -/
public theorem waitKindsMatch : WaitKindsMatch :=
  fun _ _ hw hs h => (wait_holds hw hs h).2.2.2.2.2.1

/-- Proves `WaitSourcesDistinct`. Feature: `krepi.kernel.waits`. -/
public theorem waitSourcesDistinct : WaitSourcesDistinct :=
  fun _ _ hw hs h => (wait_holds hw hs h).2.2.2.2.2.2.1

/-- Proves `WaitDirectWaitsOnZero`. Feature: `krepi.kernel.waits`. -/
public theorem waitDirectWaitsOnZero : WaitDirectWaitsOnZero :=
  fun _ _ hw hs h => (wait_holds hw hs h).2.2.2.2.2.2.2.1

/-- Proves `WaitPausesSettled`. Feature: `krepi.kernel.waits`. -/
public theorem waitPausesSettled : WaitPausesSettled :=
  fun _ _ hw hs h => (wait_holds hw hs h).2.2.2.2.2.2.2.2

/-- Proves `SleepWellFormed`. Feature: `krepi.kernel.waits`. -/
public theorem sleepWellFormed : SleepWellFormed := fun _ _ hw hs h => (sleep_holds hw hs h).1

/-- Proves `SleepWaiterQueuesLinked`. Feature: `krepi.kernel.waits`. -/
public theorem sleepWaiterQueuesLinked : SleepWaiterQueuesLinked :=
  fun _ _ hw hs h => (sleep_holds hw hs h).2.1

/-- Proves `SleepDirectQueuesLinked`. Feature: `krepi.kernel.waits`. -/
public theorem sleepDirectQueuesLinked : SleepDirectQueuesLinked :=
  fun _ _ hw hs h => (sleep_holds hw hs h).2.2.1

/-- Proves `SleepDeadlinesLinked`. Feature: `krepi.kernel.waits`. -/
public theorem sleepDeadlinesLinked : SleepDeadlinesLinked :=
  fun _ _ hw hs h => (sleep_holds hw hs h).2.2.2.1

/-- Proves `SleepRegistrationsLinked`. Feature: `krepi.kernel.waits`. -/
public theorem sleepRegistrationsLinked : SleepRegistrationsLinked :=
  fun _ _ hw hs h => (sleep_holds hw hs h).2.2.2.2.1

/-- Proves `SleepKindsMatch`. Feature: `krepi.kernel.waits`. -/
public theorem sleepKindsMatch : SleepKindsMatch :=
  fun _ _ hw hs h => (sleep_holds hw hs h).2.2.2.2.2.1

/-- Proves `SleepSourcesDistinct`. Feature: `krepi.kernel.waits`. -/
public theorem sleepSourcesDistinct : SleepSourcesDistinct :=
  fun _ _ hw hs h => (sleep_holds hw hs h).2.2.2.2.2.2.1

/-- Proves `SleepDirectWaitsOnZero`. Feature: `krepi.kernel.waits`. -/
public theorem sleepDirectWaitsOnZero : SleepDirectWaitsOnZero :=
  fun _ _ hw hs h => (sleep_holds hw hs h).2.2.2.2.2.2.2.1

/-- Proves `SleepPausesSettled`. Feature: `krepi.kernel.waits`. -/
public theorem sleepPausesSettled : SleepPausesSettled :=
  fun _ _ hw hs h => (sleep_holds hw hs h).2.2.2.2.2.2.2.2

/-- Proves `WaitSetAddWellFormed`. Feature: `krepi.kernel.waits`. -/
public theorem waitSetAddWellFormed : WaitSetAddWellFormed :=
  fun _ _ hw hs h => (waitSetAdd_holds hw hs h).1

/-- Proves `WaitSetAddWaiterQueuesLinked`. Feature: `krepi.kernel.waits`. -/
public theorem waitSetAddWaiterQueuesLinked : WaitSetAddWaiterQueuesLinked :=
  fun _ _ hw hs h => (waitSetAdd_holds hw hs h).2.1

/-- Proves `WaitSetAddDirectQueuesLinked`. Feature: `krepi.kernel.waits`. -/
public theorem waitSetAddDirectQueuesLinked : WaitSetAddDirectQueuesLinked :=
  fun _ _ hw hs h => (waitSetAdd_holds hw hs h).2.2.1

/-- Proves `WaitSetAddDeadlinesLinked`. Feature: `krepi.kernel.waits`. -/
public theorem waitSetAddDeadlinesLinked : WaitSetAddDeadlinesLinked :=
  fun _ _ hw hs h => (waitSetAdd_holds hw hs h).2.2.2.1

/-- Proves `WaitSetAddRegistrationsLinked`. Feature: `krepi.kernel.waits`. -/
public theorem waitSetAddRegistrationsLinked : WaitSetAddRegistrationsLinked :=
  fun _ _ hw hs h => (waitSetAdd_holds hw hs h).2.2.2.2.1

/-- Proves `WaitSetAddKindsMatch`. Feature: `krepi.kernel.waits`. -/
public theorem waitSetAddKindsMatch : WaitSetAddKindsMatch :=
  fun _ _ hw hs h => (waitSetAdd_holds hw hs h).2.2.2.2.2.1

/-- Proves `WaitSetAddSourcesDistinct`. Feature: `krepi.kernel.waits`. -/
public theorem waitSetAddSourcesDistinct : WaitSetAddSourcesDistinct :=
  fun _ _ hw hs h => (waitSetAdd_holds hw hs h).2.2.2.2.2.2.1

/-- Proves `WaitSetAddDirectWaitsOnZero`. Feature: `krepi.kernel.waits`. -/
public theorem waitSetAddDirectWaitsOnZero : WaitSetAddDirectWaitsOnZero :=
  fun _ _ hw hs h => (waitSetAdd_holds hw hs h).2.2.2.2.2.2.2.1

/-- Proves `WaitSetAddPausesSettled`. Feature: `krepi.kernel.waits`. -/
public theorem waitSetAddPausesSettled : WaitSetAddPausesSettled :=
  fun _ _ hw hs h => (waitSetAdd_holds hw hs h).2.2.2.2.2.2.2.2

/-- Proves `WaitSetRemoveWellFormed`. Feature: `krepi.kernel.waits`. -/
public theorem waitSetRemoveWellFormed : WaitSetRemoveWellFormed :=
  fun _ _ hw hs h => (waitSetRemove_holds hw hs h).1

/-- Proves `WaitSetRemoveWaiterQueuesLinked`. Feature: `krepi.kernel.waits`. -/
public theorem waitSetRemoveWaiterQueuesLinked : WaitSetRemoveWaiterQueuesLinked :=
  fun _ _ hw hs h => (waitSetRemove_holds hw hs h).2.1

/-- Proves `WaitSetRemoveDirectQueuesLinked`. Feature: `krepi.kernel.waits`. -/
public theorem waitSetRemoveDirectQueuesLinked : WaitSetRemoveDirectQueuesLinked :=
  fun _ _ hw hs h => (waitSetRemove_holds hw hs h).2.2.1

/-- Proves `WaitSetRemoveDeadlinesLinked`. Feature: `krepi.kernel.waits`. -/
public theorem waitSetRemoveDeadlinesLinked : WaitSetRemoveDeadlinesLinked :=
  fun _ _ hw hs h => (waitSetRemove_holds hw hs h).2.2.2.1

/-- Proves `WaitSetRemoveRegistrationsLinked`. Feature: `krepi.kernel.waits`. -/
public theorem waitSetRemoveRegistrationsLinked : WaitSetRemoveRegistrationsLinked :=
  fun _ _ hw hs h => (waitSetRemove_holds hw hs h).2.2.2.2.1

/-- Proves `WaitSetRemoveKindsMatch`. Feature: `krepi.kernel.waits`. -/
public theorem waitSetRemoveKindsMatch : WaitSetRemoveKindsMatch :=
  fun _ _ hw hs h => (waitSetRemove_holds hw hs h).2.2.2.2.2.1

/-- Proves `WaitSetRemoveSourcesDistinct`. Feature: `krepi.kernel.waits`. -/
public theorem waitSetRemoveSourcesDistinct : WaitSetRemoveSourcesDistinct :=
  fun _ _ hw hs h => (waitSetRemove_holds hw hs h).2.2.2.2.2.2.1

/-- Proves `WaitSetRemoveDirectWaitsOnZero`. Feature: `krepi.kernel.waits`. -/
public theorem waitSetRemoveDirectWaitsOnZero : WaitSetRemoveDirectWaitsOnZero :=
  fun _ _ hw hs h => (waitSetRemove_holds hw hs h).2.2.2.2.2.2.2.1

/-- Proves `WaitSetRemovePausesSettled`. Feature: `krepi.kernel.waits`. -/
public theorem waitSetRemovePausesSettled : WaitSetRemovePausesSettled :=
  fun _ _ hw hs h => (waitSetRemove_holds hw hs h).2.2.2.2.2.2.2.2

/-- Proves `WaitSetWaitWellFormed`. Feature: `krepi.kernel.waits`. -/
public theorem waitSetWaitWellFormed : WaitSetWaitWellFormed :=
  fun _ _ hw hs h => (waitSetWait_holds hw hs h).1

/-- Proves `WaitSetWaitWaiterQueuesLinked`. Feature: `krepi.kernel.waits`. -/
public theorem waitSetWaitWaiterQueuesLinked : WaitSetWaitWaiterQueuesLinked :=
  fun _ _ hw hs h => (waitSetWait_holds hw hs h).2.1

/-- Proves `WaitSetWaitDirectQueuesLinked`. Feature: `krepi.kernel.waits`. -/
public theorem waitSetWaitDirectQueuesLinked : WaitSetWaitDirectQueuesLinked :=
  fun _ _ hw hs h => (waitSetWait_holds hw hs h).2.2.1

/-- Proves `WaitSetWaitDeadlinesLinked`. Feature: `krepi.kernel.waits`. -/
public theorem waitSetWaitDeadlinesLinked : WaitSetWaitDeadlinesLinked :=
  fun _ _ hw hs h => (waitSetWait_holds hw hs h).2.2.2.1

/-- Proves `WaitSetWaitRegistrationsLinked`. Feature: `krepi.kernel.waits`. -/
public theorem waitSetWaitRegistrationsLinked : WaitSetWaitRegistrationsLinked :=
  fun _ _ hw hs h => (waitSetWait_holds hw hs h).2.2.2.2.1

/-- Proves `WaitSetWaitKindsMatch`. Feature: `krepi.kernel.waits`. -/
public theorem waitSetWaitKindsMatch : WaitSetWaitKindsMatch :=
  fun _ _ hw hs h => (waitSetWait_holds hw hs h).2.2.2.2.2.1

/-- Proves `WaitSetWaitSourcesDistinct`. Feature: `krepi.kernel.waits`. -/
public theorem waitSetWaitSourcesDistinct : WaitSetWaitSourcesDistinct :=
  fun _ _ hw hs h => (waitSetWait_holds hw hs h).2.2.2.2.2.2.1

/-- Proves `WaitSetWaitDirectWaitsOnZero`. Feature: `krepi.kernel.waits`. -/
public theorem waitSetWaitDirectWaitsOnZero : WaitSetWaitDirectWaitsOnZero :=
  fun _ _ hw hs h => (waitSetWait_holds hw hs h).2.2.2.2.2.2.2.1

/-- Proves `WaitSetWaitPausesSettled`. Feature: `krepi.kernel.waits`. -/
public theorem waitSetWaitPausesSettled : WaitSetWaitPausesSettled :=
  fun _ _ hw hs h => (waitSetWait_holds hw hs h).2.2.2.2.2.2.2.2

/-- Proves `BeginWellFormed`. Feature: `krepi.kernel.waits`. -/
public theorem beginWellFormed : BeginWellFormed := fun _ _ hw hs h => (begin_holds hw hs h).1

/-- Proves `BeginWaiterQueuesLinked`. Feature: `krepi.kernel.waits`. -/
public theorem beginWaiterQueuesLinked : BeginWaiterQueuesLinked :=
  fun _ _ hw hs h => (begin_holds hw hs h).2.1

/-- Proves `BeginDirectQueuesLinked`. Feature: `krepi.kernel.waits`. -/
public theorem beginDirectQueuesLinked : BeginDirectQueuesLinked :=
  fun _ _ hw hs h => (begin_holds hw hs h).2.2.1

/-- Proves `BeginDeadlinesLinked`. Feature: `krepi.kernel.waits`. -/
public theorem beginDeadlinesLinked : BeginDeadlinesLinked :=
  fun _ _ hw hs h => (begin_holds hw hs h).2.2.2.1

/-- Proves `BeginRegistrationsLinked`. Feature: `krepi.kernel.waits`. -/
public theorem beginRegistrationsLinked : BeginRegistrationsLinked :=
  fun _ _ hw hs h => (begin_holds hw hs h).2.2.2.2.1

/-- Proves `BeginKindsMatch`. Feature: `krepi.kernel.waits`. -/
public theorem beginKindsMatch : BeginKindsMatch :=
  fun _ _ hw hs h => (begin_holds hw hs h).2.2.2.2.2.1

/-- Proves `BeginSourcesDistinct`. Feature: `krepi.kernel.waits`. -/
public theorem beginSourcesDistinct : BeginSourcesDistinct :=
  fun _ _ hw hs h => (begin_holds hw hs h).2.2.2.2.2.2.1

/-- Proves `BeginDirectWaitsOnZero`. Feature: `krepi.kernel.waits`. -/
public theorem beginDirectWaitsOnZero : BeginDirectWaitsOnZero :=
  fun _ _ hw hs h => (begin_holds hw hs h).2.2.2.2.2.2.2.1

/-- Proves `BeginPausesSettled`. Feature: `krepi.kernel.waits`. -/
public theorem beginPausesSettled : BeginPausesSettled :=
  fun _ _ hw hs h => (begin_holds hw hs h).2.2.2.2.2.2.2.2

/-- Proves `DeliverWellFormed`. Feature: `krepi.kernel.waits`. -/
public theorem deliverWellFormed : DeliverWellFormed := fun _ _ hw hs h => (deliver_holds hw hs h).1

/-- Proves `DeliverWaiterQueuesLinked`. Feature: `krepi.kernel.waits`. -/
public theorem deliverWaiterQueuesLinked : DeliverWaiterQueuesLinked :=
  fun _ _ hw hs h => (deliver_holds hw hs h).2.1

/-- Proves `DeliverDirectQueuesLinked`. Feature: `krepi.kernel.waits`. -/
public theorem deliverDirectQueuesLinked : DeliverDirectQueuesLinked :=
  fun _ _ hw hs h => (deliver_holds hw hs h).2.2.1

/-- Proves `DeliverDeadlinesLinked`. Feature: `krepi.kernel.waits`. -/
public theorem deliverDeadlinesLinked : DeliverDeadlinesLinked :=
  fun _ _ hw hs h => (deliver_holds hw hs h).2.2.2.1

/-- Proves `DeliverRegistrationsLinked`. Feature: `krepi.kernel.waits`. -/
public theorem deliverRegistrationsLinked : DeliverRegistrationsLinked :=
  fun _ _ hw hs h => (deliver_holds hw hs h).2.2.2.2.1

/-- Proves `DeliverKindsMatch`. Feature: `krepi.kernel.waits`. -/
public theorem deliverKindsMatch : DeliverKindsMatch :=
  fun _ _ hw hs h => (deliver_holds hw hs h).2.2.2.2.2.1

/-- Proves `DeliverSourcesDistinct`. Feature: `krepi.kernel.waits`. -/
public theorem deliverSourcesDistinct : DeliverSourcesDistinct :=
  fun _ _ hw hs h => (deliver_holds hw hs h).2.2.2.2.2.2.1

/-- Proves `DeliverDirectWaitsOnZero`. Feature: `krepi.kernel.waits`. -/
public theorem deliverDirectWaitsOnZero : DeliverDirectWaitsOnZero :=
  fun _ _ hw hs h => (deliver_holds hw hs h).2.2.2.2.2.2.2.1

/-- Proves `DeliverPausesSettled`. Feature: `krepi.kernel.waits`. -/
public theorem deliverPausesSettled : DeliverPausesSettled :=
  fun _ _ hw hs h => (deliver_holds hw hs h).2.2.2.2.2.2.2.2

/-- Proves `CompleteWellFormed`. Feature: `krepi.kernel.waits`. -/
public theorem completeWellFormed : CompleteWellFormed :=
  fun _ _ hw hs h => (complete_holds hw hs h).1

/-- Proves `CompleteWaiterQueuesLinked`. Feature: `krepi.kernel.waits`. -/
public theorem completeWaiterQueuesLinked : CompleteWaiterQueuesLinked :=
  fun _ _ hw hs h => (complete_holds hw hs h).2.1

/-- Proves `CompleteDirectQueuesLinked`. Feature: `krepi.kernel.waits`. -/
public theorem completeDirectQueuesLinked : CompleteDirectQueuesLinked :=
  fun _ _ hw hs h => (complete_holds hw hs h).2.2.1

/-- Proves `CompleteDeadlinesLinked`. Feature: `krepi.kernel.waits`. -/
public theorem completeDeadlinesLinked : CompleteDeadlinesLinked :=
  fun _ _ hw hs h => (complete_holds hw hs h).2.2.2.1

/-- Proves `CompleteRegistrationsLinked`. Feature: `krepi.kernel.waits`. -/
public theorem completeRegistrationsLinked : CompleteRegistrationsLinked :=
  fun _ _ hw hs h => (complete_holds hw hs h).2.2.2.2.1

/-- Proves `CompleteKindsMatch`. Feature: `krepi.kernel.waits`. -/
public theorem completeKindsMatch : CompleteKindsMatch :=
  fun _ _ hw hs h => (complete_holds hw hs h).2.2.2.2.2.1

/-- Proves `CompleteSourcesDistinct`. Feature: `krepi.kernel.waits`. -/
public theorem completeSourcesDistinct : CompleteSourcesDistinct :=
  fun _ _ hw hs h => (complete_holds hw hs h).2.2.2.2.2.2.1

/-- Proves `CompleteDirectWaitsOnZero`. Feature: `krepi.kernel.waits`. -/
public theorem completeDirectWaitsOnZero : CompleteDirectWaitsOnZero :=
  fun _ _ hw hs h => (complete_holds hw hs h).2.2.2.2.2.2.2.1

/-- Proves `CompletePausesSettled`. Feature: `krepi.kernel.waits`. -/
public theorem completePausesSettled : CompletePausesSettled :=
  fun _ _ hw hs h => (complete_holds hw hs h).2.2.2.2.2.2.2.2

/-- Proves `SourceReadyWellFormed`. Feature: `krepi.kernel.waits`. -/
public theorem sourceReadyWellFormed : SourceReadyWellFormed :=
  fun _ _ hw hs h => (sourceReady_holds hw hs h).1

/-- Proves `SourceReadyWaiterQueuesLinked`. Feature: `krepi.kernel.waits`. -/
public theorem sourceReadyWaiterQueuesLinked : SourceReadyWaiterQueuesLinked :=
  fun _ _ hw hs h => (sourceReady_holds hw hs h).2.1

/-- Proves `SourceReadyDirectQueuesLinked`. Feature: `krepi.kernel.waits`. -/
public theorem sourceReadyDirectQueuesLinked : SourceReadyDirectQueuesLinked :=
  fun _ _ hw hs h => (sourceReady_holds hw hs h).2.2.1

/-- Proves `SourceReadyDeadlinesLinked`. Feature: `krepi.kernel.waits`. -/
public theorem sourceReadyDeadlinesLinked : SourceReadyDeadlinesLinked :=
  fun _ _ hw hs h => (sourceReady_holds hw hs h).2.2.2.1

/-- Proves `SourceReadyRegistrationsLinked`. Feature: `krepi.kernel.waits`. -/
public theorem sourceReadyRegistrationsLinked : SourceReadyRegistrationsLinked :=
  fun _ _ hw hs h => (sourceReady_holds hw hs h).2.2.2.2.1

/-- Proves `SourceReadyKindsMatch`. Feature: `krepi.kernel.waits`. -/
public theorem sourceReadyKindsMatch : SourceReadyKindsMatch :=
  fun _ _ hw hs h => (sourceReady_holds hw hs h).2.2.2.2.2.1

/-- Proves `SourceReadySourcesDistinct`. Feature: `krepi.kernel.waits`. -/
public theorem sourceReadySourcesDistinct : SourceReadySourcesDistinct :=
  fun _ _ hw hs h => (sourceReady_holds hw hs h).2.2.2.2.2.2.1

/-- Proves `SourceReadyDirectWaitsOnZero`. Feature: `krepi.kernel.waits`. -/
public theorem sourceReadyDirectWaitsOnZero : SourceReadyDirectWaitsOnZero :=
  fun _ _ hw hs h => (sourceReady_holds hw hs h).2.2.2.2.2.2.2.1

/-- Proves `SourceReadyPausesSettled`. Feature: `krepi.kernel.waits`. -/
public theorem sourceReadyPausesSettled : SourceReadyPausesSettled :=
  fun _ _ hw hs h => (sourceReady_holds hw hs h).2.2.2.2.2.2.2.2

/-- Proves `DrainWellFormed`. Feature: `krepi.kernel.waits`. -/
public theorem drainWellFormed : DrainWellFormed := fun _ _ hw hs h => (drain_holds hw hs h).1

/-- Proves `DrainWaiterQueuesLinked`. Feature: `krepi.kernel.waits`. -/
public theorem drainWaiterQueuesLinked : DrainWaiterQueuesLinked :=
  fun _ _ hw hs h => (drain_holds hw hs h).2.1

/-- Proves `DrainDirectQueuesLinked`. Feature: `krepi.kernel.waits`. -/
public theorem drainDirectQueuesLinked : DrainDirectQueuesLinked :=
  fun _ _ hw hs h => (drain_holds hw hs h).2.2.1

/-- Proves `DrainDeadlinesLinked`. Feature: `krepi.kernel.waits`. -/
public theorem drainDeadlinesLinked : DrainDeadlinesLinked :=
  fun _ _ hw hs h => (drain_holds hw hs h).2.2.2.1

/-- Proves `DrainRegistrationsLinked`. Feature: `krepi.kernel.waits`. -/
public theorem drainRegistrationsLinked : DrainRegistrationsLinked :=
  fun _ _ hw hs h => (drain_holds hw hs h).2.2.2.2.1

/-- Proves `DrainKindsMatch`. Feature: `krepi.kernel.waits`. -/
public theorem drainKindsMatch : DrainKindsMatch :=
  fun _ _ hw hs h => (drain_holds hw hs h).2.2.2.2.2.1

/-- Proves `DrainSourcesDistinct`. Feature: `krepi.kernel.waits`. -/
public theorem drainSourcesDistinct : DrainSourcesDistinct :=
  fun _ _ hw hs h => (drain_holds hw hs h).2.2.2.2.2.2.1

/-- Proves `DrainDirectWaitsOnZero`. Feature: `krepi.kernel.waits`. -/
public theorem drainDirectWaitsOnZero : DrainDirectWaitsOnZero :=
  fun _ _ hw hs h => (drain_holds hw hs h).2.2.2.2.2.2.2.1

/-- Proves `DrainPausesSettled`. Feature: `krepi.kernel.waits`. -/
public theorem drainPausesSettled : DrainPausesSettled :=
  fun _ _ hw hs h => (drain_holds hw hs h).2.2.2.2.2.2.2.2

/-- Proves `UnpauseWellFormed`. Feature: `krepi.kernel.waits`. -/
public theorem unpauseWellFormed : UnpauseWellFormed := fun _ _ hw hs h => (unpause_holds hw hs h).1

/-- Proves `UnpauseWaiterQueuesLinked`. Feature: `krepi.kernel.waits`. -/
public theorem unpauseWaiterQueuesLinked : UnpauseWaiterQueuesLinked :=
  fun _ _ hw hs h => (unpause_holds hw hs h).2.1

/-- Proves `UnpauseDirectQueuesLinked`. Feature: `krepi.kernel.waits`. -/
public theorem unpauseDirectQueuesLinked : UnpauseDirectQueuesLinked :=
  fun _ _ hw hs h => (unpause_holds hw hs h).2.2.1

/-- Proves `UnpauseDeadlinesLinked`. Feature: `krepi.kernel.waits`. -/
public theorem unpauseDeadlinesLinked : UnpauseDeadlinesLinked :=
  fun _ _ hw hs h => (unpause_holds hw hs h).2.2.2.1

/-- Proves `UnpauseRegistrationsLinked`. Feature: `krepi.kernel.waits`. -/
public theorem unpauseRegistrationsLinked : UnpauseRegistrationsLinked :=
  fun _ _ hw hs h => (unpause_holds hw hs h).2.2.2.2.1

/-- Proves `UnpauseKindsMatch`. Feature: `krepi.kernel.waits`. -/
public theorem unpauseKindsMatch : UnpauseKindsMatch :=
  fun _ _ hw hs h => (unpause_holds hw hs h).2.2.2.2.2.1

/-- Proves `UnpauseSourcesDistinct`. Feature: `krepi.kernel.waits`. -/
public theorem unpauseSourcesDistinct : UnpauseSourcesDistinct :=
  fun _ _ hw hs h => (unpause_holds hw hs h).2.2.2.2.2.2.1

/-- Proves `UnpauseDirectWaitsOnZero`. Feature: `krepi.kernel.waits`. -/
public theorem unpauseDirectWaitsOnZero : UnpauseDirectWaitsOnZero :=
  fun _ _ hw hs h => (unpause_holds hw hs h).2.2.2.2.2.2.2.1

/-- Proves `UnpausePausesSettled`. Feature: `krepi.kernel.waits`. -/
public theorem unpausePausesSettled : UnpausePausesSettled :=
  fun _ _ hw hs h => (unpause_holds hw hs h).2.2.2.2.2.2.2.2

/-- Proves `CancelWellFormed`. Feature: `krepi.kernel.waits`. -/
public theorem cancelWellFormed : CancelWellFormed := fun _ _ hw hs h => (cancel_holds hw hs h).1

/-- Proves `CancelWaiterQueuesLinked`. Feature: `krepi.kernel.waits`. -/
public theorem cancelWaiterQueuesLinked : CancelWaiterQueuesLinked :=
  fun _ _ hw hs h => (cancel_holds hw hs h).2.1

/-- Proves `CancelDirectQueuesLinked`. Feature: `krepi.kernel.waits`. -/
public theorem cancelDirectQueuesLinked : CancelDirectQueuesLinked :=
  fun _ _ hw hs h => (cancel_holds hw hs h).2.2.1

/-- Proves `CancelDeadlinesLinked`. Feature: `krepi.kernel.waits`. -/
public theorem cancelDeadlinesLinked : CancelDeadlinesLinked :=
  fun _ _ hw hs h => (cancel_holds hw hs h).2.2.2.1

/-- Proves `CancelRegistrationsLinked`. Feature: `krepi.kernel.waits`. -/
public theorem cancelRegistrationsLinked : CancelRegistrationsLinked :=
  fun _ _ hw hs h => (cancel_holds hw hs h).2.2.2.2.1

/-- Proves `CancelKindsMatch`. Feature: `krepi.kernel.waits`. -/
public theorem cancelKindsMatch : CancelKindsMatch :=
  fun _ _ hw hs h => (cancel_holds hw hs h).2.2.2.2.2.1

/-- Proves `CancelSourcesDistinct`. Feature: `krepi.kernel.waits`. -/
public theorem cancelSourcesDistinct : CancelSourcesDistinct :=
  fun _ _ hw hs h => (cancel_holds hw hs h).2.2.2.2.2.2.1

/-- Proves `CancelDirectWaitsOnZero`. Feature: `krepi.kernel.waits`. -/
public theorem cancelDirectWaitsOnZero : CancelDirectWaitsOnZero :=
  fun _ _ hw hs h => (cancel_holds hw hs h).2.2.2.2.2.2.2.1

/-- Proves `CancelPausesSettled`. Feature: `krepi.kernel.waits`. -/
public theorem cancelPausesSettled : CancelPausesSettled :=
  fun _ _ hw hs h => (cancel_holds hw hs h).2.2.2.2.2.2.2.2

end Krepi.Proofs.Waits.Invariants
