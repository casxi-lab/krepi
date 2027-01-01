module

public import Krepi.SpecProperties.Lifecycle.Align
import Krepi.Proofs.Lifecycle.DestroyProjectLemmas
import Krepi.Proofs.Lifecycle.LedgerProjectLemmas
import Krepi.Proofs.Lifecycle.ReapStatementLemmas
import Krepi.Proofs.Lifecycle.ResetLemmas
import Krepi.Proofs.Lifecycle.TableCreditLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Lifecycle: proofs of the alignment with the layers of the objects and of the ledger

One theorem for each statement of `Krepi.SpecProperties.Lifecycle.Align`,
whose type is exactly that statement, in the order of that module: each entry
is a sequence of steps of the composed layers of the objects component and of
the budget ledger, or none.

Every theorem here is proved, from `ResetLemmas` for an acknowledgement on the
objects, `ReapStatementLemmas` for the reap on both layers,
`DestroyProjectLemmas` with `TableCreditLemmas` for the steps of a destruction
on the objects, and `LedgerProjectLemmas` for the other calls and for the
ledger of an end and of a destruction. No proof module imports this one;
lemmas that several proof modules share are in modules of their own that hold
no registered theorem. Mathlib is imported so that the gate counts the
heartbeats of each theorem. No feature document covers the component, so the
theorems name no feature ID.
-/

namespace Krepi.Proofs.Lifecycle.Align

open Krepi.SpecProperties.Lifecycle

/-- Proves `ReapProjects`. -/
public theorem reapProjects : ReapProjects := fun _ _ _ _ _ hs hp h =>
  have ⟨p, _, _, _, _, hr⟩ := ReleaseLemmas.ran_of_reap hs hp.1 h
  ⟨p, hr.lookup, ReapStatementLemmas.reap_projects hr⟩

/-- Proves `DestroyStepProjects`. -/
public theorem destroyStepProjects : DestroyStepProjects :=
  DestroyProjectLemmas.destroyStep_projects TableCreditLemmas.table_credits

/-- Proves `AcknowledgeProjects`. -/
public theorem acknowledgeProjects : AcknowledgeProjects := fun _ _ _ _ hs h =>
  have ⟨ho, ha⟩ := AcknowledgeLemmas.acknowledge_ok hs h
  ResetLemmas.acknowledge_kernel hs ho ha

/-- Proves `OthersProject`. -/
public theorem othersProject : OthersProject :=
  LedgerProjectLemmas.others_project

/-- Proves `ReapProjectsLedger`. -/
public theorem reapProjectsLedger : ReapProjectsLedger := fun _ _ _ _ _ hs hp h =>
  have ⟨p, t, _, _, _, hr⟩ := ReleaseLemmas.ran_of_reap hs hp.1 h
  have ht := hr.release.found.thread
  ⟨p, hr.lookup, t, by rw [← hr.ref]; exact ht,
    ReapStatementLemmas.reap_projectsLedger hs hp.1 hr⟩

/-- Proves `LeaveProjectsLedger`. -/
public theorem leaveProjectsLedger : LeaveProjectsLedger :=
  LedgerProjectLemmas.leave_projectsLedger

/-- Proves `DestroyStepProjectsLedger`. -/
public theorem destroyStepProjectsLedger : DestroyStepProjectsLedger :=
  LedgerProjectLemmas.destroyStep_projectsLedger

end Krepi.Proofs.Lifecycle.Align
