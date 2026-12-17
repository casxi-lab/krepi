module

public import Krepi.SpecProperties.Capabilities.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Capabilities.CapInitLemmas
import Krepi.Proofs.Capabilities.InstallLemmas
import Krepi.Proofs.Capabilities.CloseLemmas
import Krepi.Proofs.Capabilities.DeriveLemmas
import Krepi.Proofs.Capabilities.ReserveLemmas
import Krepi.Proofs.Capabilities.RevokeLemmas
import Krepi.Proofs.Capabilities.TeardownLemmas
import Krepi.Proofs.Capabilities.CommitLemmas

/-!
# Capabilities: proofs of the invariants of the entries

One theorem for each registered statement of
`Krepi.SpecProperties.Capabilities.Invariants` about the state of the
component, whose type is exactly that statement, in the order of that
module: the establishment of the invariants by `Tables::new` and the state
after it; for each write entry, that it keeps the state well-formed and each
functional invariant, from a call whose processes are live; and the two
measures of termination, of the calls of a revocation and of the steps of a
teardown.

A theorem whose proof is `sorry` is planned: `verification/statements.json`
registers it as `planned` until a proof pull request proves it, and the
others as `proved`; a proved theorem restates lemmas of the modules
`Krepi.Proofs.Capabilities.*Lemmas`. No proof module imports this one, so
that a proved module never imports a planned theorem; lemmas that several
proof modules share go into modules of their own that hold no registered
theorem. Mathlib is imported so that the gate counts the heartbeats of each
theorem. No feature document covers the component, so the theorems name no
feature ID.
-/

namespace Krepi.Proofs.Capabilities.Invariants

open Krepi.SpecProperties.Capabilities

/-- Proves `NewWellFormed`. -/
public theorem newWellFormed : NewWellFormed :=
  fun _ _ _ h => CapInitLemmas.tablesNew_shape h

/-- Proves `InitWellFormed`. -/
public theorem initWellFormed : InitWellFormed :=
  fun _ _ _ _ _ _ ht h => CapInitLemmas.init_wellFormed ht h

/-- Proves `InitEpochsMatch`. -/
public theorem initEpochsMatch : InitEpochsMatch :=
  fun _ _ _ _ _ _ ht h => (CapInitLemmas.init_holds ht h).1

/-- Proves `InitObjectsFresh`. -/
public theorem initObjectsFresh : InitObjectsFresh :=
  fun _ _ _ _ _ _ ht h => (CapInitLemmas.init_holds ht h).2.1

/-- Proves `InitRefsFresh`. -/
public theorem initRefsFresh : InitRefsFresh :=
  fun _ _ _ _ _ _ ht h => (CapInitLemmas.init_holds ht h).2.2.1

/-- Proves `InitLinksMatch`. -/
public theorem initLinksMatch : InitLinksMatch :=
  fun _ _ _ _ _ _ ht h => (CapInitLemmas.init_holds ht h).2.2.2.1

/-- Proves `InitChildrenListed`. -/
public theorem initChildrenListed : InitChildrenListed :=
  fun _ _ _ _ _ _ ht h => (CapInitLemmas.init_holds ht h).2.2.2.2.1

/-- Proves `InitPathsMatch`. -/
public theorem initPathsMatch : InitPathsMatch :=
  fun _ _ _ _ _ _ ht h => (CapInitLemmas.init_holds ht h).2.2.2.2.2.1

/-- Proves `InitAttenuated`. -/
public theorem initAttenuated : InitAttenuated :=
  fun _ _ _ _ _ _ ht h => (CapInitLemmas.init_holds ht h).2.2.2.2.2.2.1

/-- Proves `InitCounted`. -/
public theorem initCounted : InitCounted :=
  fun _ _ _ _ _ _ ht h => (CapInitLemmas.init_holds ht h).2.2.2.2.2.2.2.1

/-- Proves `InitUsageCovers`. -/
public theorem initUsageCovers : InitUsageCovers :=
  fun _ _ _ _ _ _ ht h => (CapInitLemmas.init_holds ht h).2.2.2.2.2.2.2.2.1

/-- Proves `InitMarksShaped`. -/
public theorem initMarksShaped : InitMarksShaped :=
  fun _ _ _ _ _ _ ht h => (CapInitLemmas.init_holds ht h).2.2.2.2.2.2.2.2.2.1

/-- Proves `InitMovesMatch`. -/
public theorem initMovesMatch : InitMovesMatch :=
  fun _ _ _ _ _ _ ht h => (CapInitLemmas.init_holds ht h).2.2.2.2.2.2.2.2.2.2

/-- Proves `InstallWellFormed`. -/
public theorem installWellFormed : InstallWellFormed :=
  fun _ _ hw h => InstallLemmas.install_wellFormed hw h

/-- Proves `InstallEpochsMatch`. -/
public theorem installEpochsMatch : InstallEpochsMatch :=
  fun _ _ hw hh h => (InstallLemmas.install_holds hw hh h).1

/-- Proves `InstallObjectsFresh`. -/
public theorem installObjectsFresh : InstallObjectsFresh :=
  fun _ _ hw hh h => (InstallLemmas.install_holds hw hh h).2.1

/-- Proves `InstallRefsFresh`. -/
public theorem installRefsFresh : InstallRefsFresh :=
  fun _ _ hw hh h => (InstallLemmas.install_holds hw hh h).2.2.1

/-- Proves `InstallLinksMatch`. -/
public theorem installLinksMatch : InstallLinksMatch :=
  fun _ _ hw hh h => (InstallLemmas.install_holds hw hh h).2.2.2.1

/-- Proves `InstallChildrenListed`. -/
public theorem installChildrenListed : InstallChildrenListed :=
  fun _ _ hw hh h => (InstallLemmas.install_holds hw hh h).2.2.2.2.1

/-- Proves `InstallPathsMatch`. -/
public theorem installPathsMatch : InstallPathsMatch :=
  fun _ _ hw hh h => (InstallLemmas.install_holds hw hh h).2.2.2.2.2.1

/-- Proves `InstallAttenuated`. -/
public theorem installAttenuated : InstallAttenuated :=
  fun _ _ hw hh h => (InstallLemmas.install_holds hw hh h).2.2.2.2.2.2.1

/-- Proves `InstallCounted`. -/
public theorem installCounted : InstallCounted :=
  fun _ _ hw hh h => (InstallLemmas.install_holds hw hh h).2.2.2.2.2.2.2.1

/-- Proves `InstallUsageCovers`. -/
public theorem installUsageCovers : InstallUsageCovers :=
  fun _ _ hw hh h => (InstallLemmas.install_holds hw hh h).2.2.2.2.2.2.2.2.1

/-- Proves `InstallMarksShaped`. -/
public theorem installMarksShaped : InstallMarksShaped :=
  fun _ _ hw hh h => (InstallLemmas.install_holds hw hh h).2.2.2.2.2.2.2.2.2.1

/-- Proves `InstallMovesMatch`. -/
public theorem installMovesMatch : InstallMovesMatch :=
  fun _ _ hw hh h => (InstallLemmas.install_holds hw hh h).2.2.2.2.2.2.2.2.2.2

/-- Proves `DeriveWellFormed`. -/
public theorem deriveWellFormed : DeriveWellFormed :=
  fun _ _ hw h => DeriveLemmas.derive_wellFormed hw h

/-- Proves `DeriveEpochsMatch`. -/
public theorem deriveEpochsMatch : DeriveEpochsMatch :=
  fun _ _ hw hh h => (DeriveLemmas.derive_holds hw hh h).1

/-- Proves `DeriveObjectsFresh`. -/
public theorem deriveObjectsFresh : DeriveObjectsFresh :=
  fun _ _ hw hh h => (DeriveLemmas.derive_holds hw hh h).2.1

/-- Proves `DeriveRefsFresh`. -/
public theorem deriveRefsFresh : DeriveRefsFresh :=
  fun _ _ hw hh h => (DeriveLemmas.derive_holds hw hh h).2.2.1

/-- Proves `DeriveLinksMatch`. -/
public theorem deriveLinksMatch : DeriveLinksMatch :=
  fun _ _ hw hh h => (DeriveLemmas.derive_holds hw hh h).2.2.2.1

/-- Proves `DeriveChildrenListed`. -/
public theorem deriveChildrenListed : DeriveChildrenListed :=
  fun _ _ hw hh h => (DeriveLemmas.derive_holds hw hh h).2.2.2.2.1

/-- Proves `DerivePathsMatch`. -/
public theorem derivePathsMatch : DerivePathsMatch :=
  fun _ _ hw hh h => (DeriveLemmas.derive_holds hw hh h).2.2.2.2.2.1

/-- Proves `DeriveAttenuated`. -/
public theorem deriveAttenuated : DeriveAttenuated :=
  fun _ _ hw hh h => (DeriveLemmas.derive_holds hw hh h).2.2.2.2.2.2.1

/-- Proves `DeriveCounted`. -/
public theorem deriveCounted : DeriveCounted :=
  fun _ _ hw hh h => (DeriveLemmas.derive_holds hw hh h).2.2.2.2.2.2.2.1

/-- Proves `DeriveUsageCovers`. -/
public theorem deriveUsageCovers : DeriveUsageCovers :=
  fun _ _ hw hh h => (DeriveLemmas.derive_holds hw hh h).2.2.2.2.2.2.2.2.1

/-- Proves `DeriveMarksShaped`. -/
public theorem deriveMarksShaped : DeriveMarksShaped :=
  fun _ _ hw hh h => (DeriveLemmas.derive_holds hw hh h).2.2.2.2.2.2.2.2.2.1

/-- Proves `DeriveMovesMatch`. -/
public theorem deriveMovesMatch : DeriveMovesMatch :=
  fun _ _ hw hh h => (DeriveLemmas.derive_holds hw hh h).2.2.2.2.2.2.2.2.2.2

/-- Proves `CopyWellFormed`. -/
public theorem copyWellFormed : CopyWellFormed :=
  fun _ _ hw h => DeriveLemmas.copy_wellFormed hw h

/-- Proves `CopyEpochsMatch`. -/
public theorem copyEpochsMatch : CopyEpochsMatch :=
  fun _ _ hw hh h => (DeriveLemmas.copy_holds hw hh h).1

/-- Proves `CopyObjectsFresh`. -/
public theorem copyObjectsFresh : CopyObjectsFresh :=
  fun _ _ hw hh h => (DeriveLemmas.copy_holds hw hh h).2.1

/-- Proves `CopyRefsFresh`. -/
public theorem copyRefsFresh : CopyRefsFresh :=
  fun _ _ hw hh h => (DeriveLemmas.copy_holds hw hh h).2.2.1

/-- Proves `CopyLinksMatch`. -/
public theorem copyLinksMatch : CopyLinksMatch :=
  fun _ _ hw hh h => (DeriveLemmas.copy_holds hw hh h).2.2.2.1

/-- Proves `CopyChildrenListed`. -/
public theorem copyChildrenListed : CopyChildrenListed :=
  fun _ _ hw hh h => (DeriveLemmas.copy_holds hw hh h).2.2.2.2.1

/-- Proves `CopyPathsMatch`. -/
public theorem copyPathsMatch : CopyPathsMatch :=
  fun _ _ hw hh h => (DeriveLemmas.copy_holds hw hh h).2.2.2.2.2.1

/-- Proves `CopyAttenuated`. -/
public theorem copyAttenuated : CopyAttenuated :=
  fun _ _ hw hh h => (DeriveLemmas.copy_holds hw hh h).2.2.2.2.2.2.1

/-- Proves `CopyCounted`. -/
public theorem copyCounted : CopyCounted :=
  fun _ _ hw hh h => (DeriveLemmas.copy_holds hw hh h).2.2.2.2.2.2.2.1

/-- Proves `CopyUsageCovers`. -/
public theorem copyUsageCovers : CopyUsageCovers :=
  fun _ _ hw hh h => (DeriveLemmas.copy_holds hw hh h).2.2.2.2.2.2.2.2.1

/-- Proves `CopyMarksShaped`. -/
public theorem copyMarksShaped : CopyMarksShaped :=
  fun _ _ hw hh h => (DeriveLemmas.copy_holds hw hh h).2.2.2.2.2.2.2.2.2.1

/-- Proves `CopyMovesMatch`. -/
public theorem copyMovesMatch : CopyMovesMatch :=
  fun _ _ hw hh h => (DeriveLemmas.copy_holds hw hh h).2.2.2.2.2.2.2.2.2.2

/-- Proves `CloseWellFormed`. -/
public theorem closeWellFormed : CloseWellFormed :=
  fun _ _ hw h => CloseLemmas.close_wellFormed hw h

/-- Proves `CloseEpochsMatch`. -/
public theorem closeEpochsMatch : CloseEpochsMatch :=
  fun _ _ hw hh h => (CloseLemmas.close_holds hw hh h).1

/-- Proves `CloseObjectsFresh`. -/
public theorem closeObjectsFresh : CloseObjectsFresh :=
  fun _ _ hw hh h => (CloseLemmas.close_holds hw hh h).2.1

/-- Proves `CloseRefsFresh`. -/
public theorem closeRefsFresh : CloseRefsFresh :=
  fun _ _ hw hh h => (CloseLemmas.close_holds hw hh h).2.2.1

/-- Proves `CloseLinksMatch`. -/
public theorem closeLinksMatch : CloseLinksMatch :=
  fun _ _ hw hh h => (CloseLemmas.close_holds hw hh h).2.2.2.1

/-- Proves `CloseChildrenListed`. -/
public theorem closeChildrenListed : CloseChildrenListed :=
  fun _ _ hw hh h => (CloseLemmas.close_holds hw hh h).2.2.2.2.1

/-- Proves `ClosePathsMatch`. -/
public theorem closePathsMatch : ClosePathsMatch :=
  fun _ _ hw hh h => (CloseLemmas.close_holds hw hh h).2.2.2.2.2.1

/-- Proves `CloseAttenuated`. -/
public theorem closeAttenuated : CloseAttenuated :=
  fun _ _ hw hh h => (CloseLemmas.close_holds hw hh h).2.2.2.2.2.2.1

/-- Proves `CloseCounted`. -/
public theorem closeCounted : CloseCounted :=
  fun _ _ hw hh h => (CloseLemmas.close_holds hw hh h).2.2.2.2.2.2.2.1

/-- Proves `CloseUsageCovers`. -/
public theorem closeUsageCovers : CloseUsageCovers :=
  fun _ _ hw hh h => (CloseLemmas.close_holds hw hh h).2.2.2.2.2.2.2.2.1

/-- Proves `CloseMarksShaped`. -/
public theorem closeMarksShaped : CloseMarksShaped :=
  fun _ _ hw hh h => (CloseLemmas.close_holds hw hh h).2.2.2.2.2.2.2.2.2.1

/-- Proves `CloseMovesMatch`. -/
public theorem closeMovesMatch : CloseMovesMatch :=
  fun _ _ hw hh h => (CloseLemmas.close_holds hw hh h).2.2.2.2.2.2.2.2.2.2

/-- Proves `RevokeWellFormed`. -/
public theorem revokeWellFormed : RevokeWellFormed :=
  fun _ _ hw h => RevokeLemmas.revoke_wellFormed hw h

/-- Proves `RevokeEpochsMatch`. -/
public theorem revokeEpochsMatch : RevokeEpochsMatch :=
  fun _ _ hw hh h => (RevokeLemmas.revoke_holds hw hh h).1

/-- Proves `RevokeObjectsFresh`. -/
public theorem revokeObjectsFresh : RevokeObjectsFresh :=
  fun _ _ hw hh h => (RevokeLemmas.revoke_holds hw hh h).2.1

/-- Proves `RevokeRefsFresh`. -/
public theorem revokeRefsFresh : RevokeRefsFresh :=
  fun _ _ hw hh h => (RevokeLemmas.revoke_holds hw hh h).2.2.1

/-- Proves `RevokeLinksMatch`. -/
public theorem revokeLinksMatch : RevokeLinksMatch :=
  fun _ _ hw hh h => (RevokeLemmas.revoke_holds hw hh h).2.2.2.1

/-- Proves `RevokeChildrenListed`. -/
public theorem revokeChildrenListed : RevokeChildrenListed :=
  fun _ _ hw hh h => (RevokeLemmas.revoke_holds hw hh h).2.2.2.2.1

/-- Proves `RevokePathsMatch`. -/
public theorem revokePathsMatch : RevokePathsMatch :=
  fun _ _ hw hh h => (RevokeLemmas.revoke_holds hw hh h).2.2.2.2.2.1

/-- Proves `RevokeAttenuated`. -/
public theorem revokeAttenuated : RevokeAttenuated :=
  fun _ _ hw hh h => (RevokeLemmas.revoke_holds hw hh h).2.2.2.2.2.2.1

/-- Proves `RevokeCounted`. -/
public theorem revokeCounted : RevokeCounted :=
  fun _ _ hw hh h => (RevokeLemmas.revoke_holds hw hh h).2.2.2.2.2.2.2.1

/-- Proves `RevokeUsageCovers`. -/
public theorem revokeUsageCovers : RevokeUsageCovers :=
  fun _ _ hw hh h => (RevokeLemmas.revoke_holds hw hh h).2.2.2.2.2.2.2.2.1

/-- Proves `RevokeMarksShaped`. -/
public theorem revokeMarksShaped : RevokeMarksShaped :=
  fun _ _ hw hh h => (RevokeLemmas.revoke_holds hw hh h).2.2.2.2.2.2.2.2.2.1

/-- Proves `RevokeMovesMatch`. -/
public theorem revokeMovesMatch : RevokeMovesMatch :=
  fun _ _ hw hh h => (RevokeLemmas.revoke_holds hw hh h).2.2.2.2.2.2.2.2.2.2

/-- Proves `ReserveWellFormed`. -/
public theorem reserveWellFormed : ReserveWellFormed :=
  fun _ _ hw h => ReserveLemmas.reserve_wellFormed hw h

/-- Proves `ReserveEpochsMatch`. -/
public theorem reserveEpochsMatch : ReserveEpochsMatch :=
  fun _ _ hw hh h => (ReserveLemmas.reserve_holds hw hh h).1

/-- Proves `ReserveObjectsFresh`. -/
public theorem reserveObjectsFresh : ReserveObjectsFresh :=
  fun _ _ hw hh h => (ReserveLemmas.reserve_holds hw hh h).2.1

/-- Proves `ReserveRefsFresh`. -/
public theorem reserveRefsFresh : ReserveRefsFresh :=
  fun _ _ hw hh h => (ReserveLemmas.reserve_holds hw hh h).2.2.1

/-- Proves `ReserveLinksMatch`. -/
public theorem reserveLinksMatch : ReserveLinksMatch :=
  fun _ _ hw hh h => (ReserveLemmas.reserve_holds hw hh h).2.2.2.1

/-- Proves `ReserveChildrenListed`. -/
public theorem reserveChildrenListed : ReserveChildrenListed :=
  fun _ _ hw hh h => (ReserveLemmas.reserve_holds hw hh h).2.2.2.2.1

/-- Proves `ReservePathsMatch`. -/
public theorem reservePathsMatch : ReservePathsMatch :=
  fun _ _ hw hh h => (ReserveLemmas.reserve_holds hw hh h).2.2.2.2.2.1

/-- Proves `ReserveAttenuated`. -/
public theorem reserveAttenuated : ReserveAttenuated :=
  fun _ _ hw hh h => (ReserveLemmas.reserve_holds hw hh h).2.2.2.2.2.2.1

/-- Proves `ReserveCounted`. -/
public theorem reserveCounted : ReserveCounted :=
  fun _ _ hw hh h => (ReserveLemmas.reserve_holds hw hh h).2.2.2.2.2.2.2.1

/-- Proves `ReserveUsageCovers`. -/
public theorem reserveUsageCovers : ReserveUsageCovers :=
  fun _ _ hw hh h => (ReserveLemmas.reserve_holds hw hh h).2.2.2.2.2.2.2.2.1

/-- Proves `ReserveMarksShaped`. -/
public theorem reserveMarksShaped : ReserveMarksShaped :=
  fun _ _ hw hh h => (ReserveLemmas.reserve_holds hw hh h).2.2.2.2.2.2.2.2.2.1

/-- Proves `ReserveMovesMatch`. -/
public theorem reserveMovesMatch : ReserveMovesMatch :=
  fun _ _ hw hh h => (ReserveLemmas.reserve_holds hw hh h).2.2.2.2.2.2.2.2.2.2

/-- Proves `CommitWellFormed`. -/
public theorem commitWellFormed : CommitWellFormed :=
  fun _ _ hw h => CommitLemmas.commit_wellFormed hw h

/-- Proves `CommitEpochsMatch`. -/
public theorem commitEpochsMatch : CommitEpochsMatch :=
  fun _ _ hw hh h => (CommitLemmas.commit_holds hw hh h).1

/-- Proves `CommitObjectsFresh`. -/
public theorem commitObjectsFresh : CommitObjectsFresh :=
  fun _ _ hw hh h => (CommitLemmas.commit_holds hw hh h).2.1

/-- Proves `CommitRefsFresh`. -/
public theorem commitRefsFresh : CommitRefsFresh :=
  fun _ _ hw hh h => (CommitLemmas.commit_holds hw hh h).2.2.1

/-- Proves `CommitLinksMatch`. -/
public theorem commitLinksMatch : CommitLinksMatch :=
  fun _ _ hw hh h => (CommitLemmas.commit_holds hw hh h).2.2.2.1

/-- Proves `CommitChildrenListed`. -/
public theorem commitChildrenListed : CommitChildrenListed :=
  fun _ _ hw hh h => (CommitLemmas.commit_holds hw hh h).2.2.2.2.1

/-- Proves `CommitPathsMatch`. -/
public theorem commitPathsMatch : CommitPathsMatch :=
  fun _ _ hw hh h => (CommitLemmas.commit_holds hw hh h).2.2.2.2.2.1

/-- Proves `CommitAttenuated`. -/
public theorem commitAttenuated : CommitAttenuated :=
  fun _ _ hw hh h => (CommitLemmas.commit_holds hw hh h).2.2.2.2.2.2.1

/-- Proves `CommitCounted`. -/
public theorem commitCounted : CommitCounted :=
  fun _ _ hw hh h => (CommitLemmas.commit_holds hw hh h).2.2.2.2.2.2.2.1

/-- Proves `CommitUsageCovers`. -/
public theorem commitUsageCovers : CommitUsageCovers :=
  fun _ _ hw hh h => (CommitLemmas.commit_holds hw hh h).2.2.2.2.2.2.2.2.1

/-- Proves `CommitMarksShaped`. -/
public theorem commitMarksShaped : CommitMarksShaped :=
  fun _ _ hw hh h => (CommitLemmas.commit_holds hw hh h).2.2.2.2.2.2.2.2.2.1

/-- Proves `CommitMovesMatch`. -/
public theorem commitMovesMatch : CommitMovesMatch :=
  fun _ _ hw hh h => (CommitLemmas.commit_holds hw hh h).2.2.2.2.2.2.2.2.2.2

/-- Proves `AbortWellFormed`. -/
public theorem abortWellFormed : AbortWellFormed :=
  fun _ _ hw h => CommitLemmas.abort_wellFormed hw h

/-- Proves `AbortEpochsMatch`. -/
public theorem abortEpochsMatch : AbortEpochsMatch :=
  fun _ _ hw hh h => (CommitLemmas.abort_holds hw hh h).1

/-- Proves `AbortObjectsFresh`. -/
public theorem abortObjectsFresh : AbortObjectsFresh :=
  fun _ _ hw hh h => (CommitLemmas.abort_holds hw hh h).2.1

/-- Proves `AbortRefsFresh`. -/
public theorem abortRefsFresh : AbortRefsFresh :=
  fun _ _ hw hh h => (CommitLemmas.abort_holds hw hh h).2.2.1

/-- Proves `AbortLinksMatch`. -/
public theorem abortLinksMatch : AbortLinksMatch :=
  fun _ _ hw hh h => (CommitLemmas.abort_holds hw hh h).2.2.2.1

/-- Proves `AbortChildrenListed`. -/
public theorem abortChildrenListed : AbortChildrenListed :=
  fun _ _ hw hh h => (CommitLemmas.abort_holds hw hh h).2.2.2.2.1

/-- Proves `AbortPathsMatch`. -/
public theorem abortPathsMatch : AbortPathsMatch :=
  fun _ _ hw hh h => (CommitLemmas.abort_holds hw hh h).2.2.2.2.2.1

/-- Proves `AbortAttenuated`. -/
public theorem abortAttenuated : AbortAttenuated :=
  fun _ _ hw hh h => (CommitLemmas.abort_holds hw hh h).2.2.2.2.2.2.1

/-- Proves `AbortCounted`. -/
public theorem abortCounted : AbortCounted :=
  fun _ _ hw hh h => (CommitLemmas.abort_holds hw hh h).2.2.2.2.2.2.2.1

/-- Proves `AbortUsageCovers`. -/
public theorem abortUsageCovers : AbortUsageCovers :=
  fun _ _ hw hh h => (CommitLemmas.abort_holds hw hh h).2.2.2.2.2.2.2.2.1

/-- Proves `AbortMarksShaped`. -/
public theorem abortMarksShaped : AbortMarksShaped :=
  fun _ _ hw hh h => (CommitLemmas.abort_holds hw hh h).2.2.2.2.2.2.2.2.2.1

/-- Proves `AbortMovesMatch`. -/
public theorem abortMovesMatch : AbortMovesMatch :=
  fun _ _ hw hh h => (CommitLemmas.abort_holds hw hh h).2.2.2.2.2.2.2.2.2.2

/-- Proves `TeardownStepWellFormed`. -/
public theorem teardownStepWellFormed : TeardownStepWellFormed :=
  fun _ _ hw h => TeardownLemmas.teardownStep_wellFormed hw h

/-- Proves `TeardownStepEpochsMatch`. -/
public theorem teardownStepEpochsMatch : TeardownStepEpochsMatch :=
  fun _ _ hw hh h => (TeardownLemmas.teardownStep_holds hw hh h).1

/-- Proves `TeardownStepObjectsFresh`. -/
public theorem teardownStepObjectsFresh : TeardownStepObjectsFresh :=
  fun _ _ hw hh h => (TeardownLemmas.teardownStep_holds hw hh h).2.1

/-- Proves `TeardownStepRefsFresh`. -/
public theorem teardownStepRefsFresh : TeardownStepRefsFresh :=
  fun _ _ hw hh h => (TeardownLemmas.teardownStep_holds hw hh h).2.2.1

/-- Proves `TeardownStepLinksMatch`. -/
public theorem teardownStepLinksMatch : TeardownStepLinksMatch :=
  fun _ _ hw hh h => (TeardownLemmas.teardownStep_holds hw hh h).2.2.2.1

/-- Proves `TeardownStepChildrenListed`. -/
public theorem teardownStepChildrenListed : TeardownStepChildrenListed :=
  fun _ _ hw hh h => (TeardownLemmas.teardownStep_holds hw hh h).2.2.2.2.1

/-- Proves `TeardownStepPathsMatch`. -/
public theorem teardownStepPathsMatch : TeardownStepPathsMatch :=
  fun _ _ hw hh h => (TeardownLemmas.teardownStep_holds hw hh h).2.2.2.2.2.1

/-- Proves `TeardownStepAttenuated`. -/
public theorem teardownStepAttenuated : TeardownStepAttenuated :=
  fun _ _ hw hh h => (TeardownLemmas.teardownStep_holds hw hh h).2.2.2.2.2.2.1

/-- Proves `TeardownStepCounted`. -/
public theorem teardownStepCounted : TeardownStepCounted :=
  fun _ _ hw hh h => (TeardownLemmas.teardownStep_holds hw hh h).2.2.2.2.2.2.2.1

/-- Proves `TeardownStepUsageCovers`. -/
public theorem teardownStepUsageCovers : TeardownStepUsageCovers :=
  fun _ _ hw hh h => (TeardownLemmas.teardownStep_holds hw hh h).2.2.2.2.2.2.2.2.1

/-- Proves `TeardownStepMarksShaped`. -/
public theorem teardownStepMarksShaped : TeardownStepMarksShaped :=
  fun _ _ hw hh h => (TeardownLemmas.teardownStep_holds hw hh h).2.2.2.2.2.2.2.2.2.1

/-- Proves `TeardownStepMovesMatch`. -/
public theorem teardownStepMovesMatch : TeardownStepMovesMatch :=
  fun _ _ hw hh h => (TeardownLemmas.teardownStep_holds hw hh h).2.2.2.2.2.2.2.2.2.2

/-- Proves `RevokeTerminates`. -/
public theorem revokeTerminates : RevokeTerminates :=
  fun _ _ _ _ hw hh h => RevokeLemmas.revoke_terminates hw hh h

/-- Proves `TeardownTerminates`. -/
public theorem teardownTerminates : TeardownTerminates :=
  fun _ _ _ _ _ hw hh h => TeardownLemmas.teardownStep_terminates hw hh h

end Krepi.Proofs.Capabilities.Invariants
