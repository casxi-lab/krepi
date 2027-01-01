module

public import Krepi.SpecProperties.Lifecycle.Properties
import Krepi.Proofs.Lifecycle.FirstCauseLemmas
import Krepi.Proofs.Lifecycle.KillRunLemmas
import Krepi.Proofs.Lifecycle.OrderLemmas
import Krepi.Proofs.Lifecycle.ReapStatementLemmas
import Krepi.Proofs.Lifecycle.ReclaimLemmas
import Krepi.Proofs.Lifecycle.RowLemmas
import Krepi.Proofs.Lifecycle.SignalLemmas
import Krepi.Proofs.Lifecycle.WithinLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Lifecycle: proofs of the properties

One theorem for each property of `Krepi.SpecProperties.Lifecycle.Properties`,
whose type is exactly that property, in the order of that module: the first
cause of a death, its signals, the reap, the end of a destruction, the order
of the children, the order of what a destruction gives back, and what each
entry may write.

Every theorem here is proved, each from the module that it names: the theorem
there is the whole statement, but that `reap_atDead` takes as a premise when
the lookup of a reap succeeds, which `RowLemmas` proves. No proof module
imports this one; lemmas that several proof modules share are in modules of
their own that hold no registered theorem. Mathlib is imported so that the
gate counts the heartbeats of each theorem. No feature document covers the
component, so the theorems name no feature ID.
-/

namespace Krepi.Proofs.Lifecycle.Properties

open Krepi.SpecProperties.Lifecycle

/-- Proves `FirstCauseDecides`. -/
public theorem firstCauseDecides : FirstCauseDecides :=
  FirstCauseLemmas.first_cause

/-- Proves `DeathSignalledOnce`. -/
public theorem deathSignalledOnce : DeathSignalledOnce :=
  SignalLemmas.death_signalled

/-- Proves `ReapAtDead`. -/
public theorem reapAtDead : ReapAtDead :=
  ReapStatementLemmas.reap_atDead fun s c h _ => RowLemmas.lookup_iff_rows s c h

/-- Proves `DestructionCompletes`. -/
public theorem destructionCompletes : DestructionCompletes :=
  KillRunLemmas.destruction_completes

/-- Proves `ChildrenInOrder`. -/
public theorem childrenInOrder : ChildrenInOrder :=
  OrderLemmas.children_order

/-- Proves `ReclaimInOrder`. -/
public theorem reclaimInOrder : ReclaimInOrder :=
  ReclaimLemmas.reclaim_in_order

/-- Proves `WritesWithin`. -/
public theorem writesWithin : WritesWithin :=
  WithinLemmas.writes_within

end Krepi.Proofs.Lifecycle.Properties
