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

Every theorem here restates lemmas of the modules
`Krepi.Proofs.Capabilities.*Lemmas`, which hold the proofs. No proof module
imports this one; lemmas that several proof modules share go into
modules of their own that hold no registered theorem. Mathlib is imported so
that the gate counts the heartbeats of each theorem.
-/

namespace Krepi.Proofs.Capabilities.Invariants

open Krepi.SpecProperties.Capabilities

/-- Proves `NewWellFormed`. Feature: `krepi.kernel.capabilities`. -/
public theorem newWellFormed : NewWellFormed :=
  fun _ _ _ h => CapInitLemmas.tablesNew_shape h

/-- Proves `InitWellFormed`. Feature: `krepi.kernel.capabilities`. -/
public theorem initWellFormed : InitWellFormed :=
  fun _ _ _ _ _ _ ht h => CapInitLemmas.init_wellFormed ht h

/-- Proves `InitEpochsMatch`. Feature: `krepi.kernel.capabilities`. -/
public theorem initEpochsMatch : InitEpochsMatch :=
  fun _ _ _ _ _ _ ht h => (CapInitLemmas.init_holds ht h).1

/-- Proves `InitObjectsFresh`. Feature: `krepi.kernel.capabilities`. -/
public theorem initObjectsFresh : InitObjectsFresh :=
  fun _ _ _ _ _ _ ht h => (CapInitLemmas.init_holds ht h).2.1

/-- Proves `InitRefsFresh`. Feature: `krepi.kernel.capabilities`. -/
public theorem initRefsFresh : InitRefsFresh :=
  fun _ _ _ _ _ _ ht h => (CapInitLemmas.init_holds ht h).2.2.1

/-- Proves `InitLinksMatch`. Feature: `krepi.kernel.capabilities`. -/
public theorem initLinksMatch : InitLinksMatch :=
  fun _ _ _ _ _ _ ht h => (CapInitLemmas.init_holds ht h).2.2.2.1

/-- Proves `InitChildrenListed`. Feature: `krepi.kernel.capabilities`. -/
public theorem initChildrenListed : InitChildrenListed :=
  fun _ _ _ _ _ _ ht h => (CapInitLemmas.init_holds ht h).2.2.2.2.1

/-- Proves `InitPathsMatch`. Feature: `krepi.kernel.capabilities`. -/
public theorem initPathsMatch : InitPathsMatch :=
  fun _ _ _ _ _ _ ht h => (CapInitLemmas.init_holds ht h).2.2.2.2.2.1

/-- Proves `InitAttenuated`. Feature: `krepi.kernel.capabilities`. -/
public theorem initAttenuated : InitAttenuated :=
  fun _ _ _ _ _ _ ht h => (CapInitLemmas.init_holds ht h).2.2.2.2.2.2.1

/-- Proves `InitCounted`. Feature: `krepi.kernel.capabilities`. -/
public theorem initCounted : InitCounted :=
  fun _ _ _ _ _ _ ht h => (CapInitLemmas.init_holds ht h).2.2.2.2.2.2.2.1

/-- Proves `InitUsageCovers`. Feature: `krepi.kernel.capabilities`. -/
public theorem initUsageCovers : InitUsageCovers :=
  fun _ _ _ _ _ _ ht h => (CapInitLemmas.init_holds ht h).2.2.2.2.2.2.2.2.1

/-- Proves `InitMarksShaped`. Feature: `krepi.kernel.capabilities`. -/
public theorem initMarksShaped : InitMarksShaped :=
  fun _ _ _ _ _ _ ht h => (CapInitLemmas.init_holds ht h).2.2.2.2.2.2.2.2.2.1

/-- Proves `InitMovesMatch`. Feature: `krepi.kernel.capabilities`. -/
public theorem initMovesMatch : InitMovesMatch :=
  fun _ _ _ _ _ _ ht h => (CapInitLemmas.init_holds ht h).2.2.2.2.2.2.2.2.2.2

/-- Proves `InstallWellFormed`. Feature: `krepi.kernel.capabilities`. -/
public theorem installWellFormed : InstallWellFormed :=
  fun _ _ hw h => InstallLemmas.install_wellFormed hw h

/-- Proves `InstallEpochsMatch`. Feature: `krepi.kernel.capabilities`. -/
public theorem installEpochsMatch : InstallEpochsMatch :=
  fun _ _ hw hh h => (InstallLemmas.install_holds hw hh h).1

/-- Proves `InstallObjectsFresh`. Feature: `krepi.kernel.capabilities`. -/
public theorem installObjectsFresh : InstallObjectsFresh :=
  fun _ _ hw hh h => (InstallLemmas.install_holds hw hh h).2.1

/-- Proves `InstallRefsFresh`. Feature: `krepi.kernel.capabilities`. -/
public theorem installRefsFresh : InstallRefsFresh :=
  fun _ _ hw hh h => (InstallLemmas.install_holds hw hh h).2.2.1

/-- Proves `InstallLinksMatch`. Feature: `krepi.kernel.capabilities`. -/
public theorem installLinksMatch : InstallLinksMatch :=
  fun _ _ hw hh h => (InstallLemmas.install_holds hw hh h).2.2.2.1

/-- Proves `InstallChildrenListed`. Feature: `krepi.kernel.capabilities`. -/
public theorem installChildrenListed : InstallChildrenListed :=
  fun _ _ hw hh h => (InstallLemmas.install_holds hw hh h).2.2.2.2.1

/-- Proves `InstallPathsMatch`. Feature: `krepi.kernel.capabilities`. -/
public theorem installPathsMatch : InstallPathsMatch :=
  fun _ _ hw hh h => (InstallLemmas.install_holds hw hh h).2.2.2.2.2.1

/-- Proves `InstallAttenuated`. Feature: `krepi.kernel.capabilities`. -/
public theorem installAttenuated : InstallAttenuated :=
  fun _ _ hw hh h => (InstallLemmas.install_holds hw hh h).2.2.2.2.2.2.1

/-- Proves `InstallCounted`. Feature: `krepi.kernel.capabilities`. -/
public theorem installCounted : InstallCounted :=
  fun _ _ hw hh h => (InstallLemmas.install_holds hw hh h).2.2.2.2.2.2.2.1

/-- Proves `InstallUsageCovers`. Feature: `krepi.kernel.capabilities`. -/
public theorem installUsageCovers : InstallUsageCovers :=
  fun _ _ hw hh h => (InstallLemmas.install_holds hw hh h).2.2.2.2.2.2.2.2.1

/-- Proves `InstallMarksShaped`. Feature: `krepi.kernel.capabilities`. -/
public theorem installMarksShaped : InstallMarksShaped :=
  fun _ _ hw hh h => (InstallLemmas.install_holds hw hh h).2.2.2.2.2.2.2.2.2.1

/-- Proves `InstallMovesMatch`. Feature: `krepi.kernel.capabilities`. -/
public theorem installMovesMatch : InstallMovesMatch :=
  fun _ _ hw hh h => (InstallLemmas.install_holds hw hh h).2.2.2.2.2.2.2.2.2.2

/-- Proves `DeriveWellFormed`. Feature: `krepi.kernel.capabilities`. -/
public theorem deriveWellFormed : DeriveWellFormed :=
  fun _ _ hw h => DeriveLemmas.derive_wellFormed hw h

/-- Proves `DeriveEpochsMatch`. Feature: `krepi.kernel.capabilities`. -/
public theorem deriveEpochsMatch : DeriveEpochsMatch :=
  fun _ _ hw hh h => (DeriveLemmas.derive_holds hw hh h).1

/-- Proves `DeriveObjectsFresh`. Feature: `krepi.kernel.capabilities`. -/
public theorem deriveObjectsFresh : DeriveObjectsFresh :=
  fun _ _ hw hh h => (DeriveLemmas.derive_holds hw hh h).2.1

/-- Proves `DeriveRefsFresh`. Feature: `krepi.kernel.capabilities`. -/
public theorem deriveRefsFresh : DeriveRefsFresh :=
  fun _ _ hw hh h => (DeriveLemmas.derive_holds hw hh h).2.2.1

/-- Proves `DeriveLinksMatch`. Feature: `krepi.kernel.capabilities`. -/
public theorem deriveLinksMatch : DeriveLinksMatch :=
  fun _ _ hw hh h => (DeriveLemmas.derive_holds hw hh h).2.2.2.1

/-- Proves `DeriveChildrenListed`. Feature: `krepi.kernel.capabilities`. -/
public theorem deriveChildrenListed : DeriveChildrenListed :=
  fun _ _ hw hh h => (DeriveLemmas.derive_holds hw hh h).2.2.2.2.1

/-- Proves `DerivePathsMatch`. Feature: `krepi.kernel.capabilities`. -/
public theorem derivePathsMatch : DerivePathsMatch :=
  fun _ _ hw hh h => (DeriveLemmas.derive_holds hw hh h).2.2.2.2.2.1

/-- Proves `DeriveAttenuated`. Feature: `krepi.kernel.capabilities`. -/
public theorem deriveAttenuated : DeriveAttenuated :=
  fun _ _ hw hh h => (DeriveLemmas.derive_holds hw hh h).2.2.2.2.2.2.1

/-- Proves `DeriveCounted`. Feature: `krepi.kernel.capabilities`. -/
public theorem deriveCounted : DeriveCounted :=
  fun _ _ hw hh h => (DeriveLemmas.derive_holds hw hh h).2.2.2.2.2.2.2.1

/-- Proves `DeriveUsageCovers`. Feature: `krepi.kernel.capabilities`. -/
public theorem deriveUsageCovers : DeriveUsageCovers :=
  fun _ _ hw hh h => (DeriveLemmas.derive_holds hw hh h).2.2.2.2.2.2.2.2.1

/-- Proves `DeriveMarksShaped`. Feature: `krepi.kernel.capabilities`. -/
public theorem deriveMarksShaped : DeriveMarksShaped :=
  fun _ _ hw hh h => (DeriveLemmas.derive_holds hw hh h).2.2.2.2.2.2.2.2.2.1

/-- Proves `DeriveMovesMatch`. Feature: `krepi.kernel.capabilities`. -/
public theorem deriveMovesMatch : DeriveMovesMatch :=
  fun _ _ hw hh h => (DeriveLemmas.derive_holds hw hh h).2.2.2.2.2.2.2.2.2.2

/-- Proves `CopyWellFormed`. Feature: `krepi.kernel.capabilities`. -/
public theorem copyWellFormed : CopyWellFormed :=
  fun _ _ hw h => DeriveLemmas.copy_wellFormed hw h

/-- Proves `CopyEpochsMatch`. Feature: `krepi.kernel.capabilities`. -/
public theorem copyEpochsMatch : CopyEpochsMatch :=
  fun _ _ hw hh h => (DeriveLemmas.copy_holds hw hh h).1

/-- Proves `CopyObjectsFresh`. Feature: `krepi.kernel.capabilities`. -/
public theorem copyObjectsFresh : CopyObjectsFresh :=
  fun _ _ hw hh h => (DeriveLemmas.copy_holds hw hh h).2.1

/-- Proves `CopyRefsFresh`. Feature: `krepi.kernel.capabilities`. -/
public theorem copyRefsFresh : CopyRefsFresh :=
  fun _ _ hw hh h => (DeriveLemmas.copy_holds hw hh h).2.2.1

/-- Proves `CopyLinksMatch`. Feature: `krepi.kernel.capabilities`. -/
public theorem copyLinksMatch : CopyLinksMatch :=
  fun _ _ hw hh h => (DeriveLemmas.copy_holds hw hh h).2.2.2.1

/-- Proves `CopyChildrenListed`. Feature: `krepi.kernel.capabilities`. -/
public theorem copyChildrenListed : CopyChildrenListed :=
  fun _ _ hw hh h => (DeriveLemmas.copy_holds hw hh h).2.2.2.2.1

/-- Proves `CopyPathsMatch`. Feature: `krepi.kernel.capabilities`. -/
public theorem copyPathsMatch : CopyPathsMatch :=
  fun _ _ hw hh h => (DeriveLemmas.copy_holds hw hh h).2.2.2.2.2.1

/-- Proves `CopyAttenuated`. Feature: `krepi.kernel.capabilities`. -/
public theorem copyAttenuated : CopyAttenuated :=
  fun _ _ hw hh h => (DeriveLemmas.copy_holds hw hh h).2.2.2.2.2.2.1

/-- Proves `CopyCounted`. Feature: `krepi.kernel.capabilities`. -/
public theorem copyCounted : CopyCounted :=
  fun _ _ hw hh h => (DeriveLemmas.copy_holds hw hh h).2.2.2.2.2.2.2.1

/-- Proves `CopyUsageCovers`. Feature: `krepi.kernel.capabilities`. -/
public theorem copyUsageCovers : CopyUsageCovers :=
  fun _ _ hw hh h => (DeriveLemmas.copy_holds hw hh h).2.2.2.2.2.2.2.2.1

/-- Proves `CopyMarksShaped`. Feature: `krepi.kernel.capabilities`. -/
public theorem copyMarksShaped : CopyMarksShaped :=
  fun _ _ hw hh h => (DeriveLemmas.copy_holds hw hh h).2.2.2.2.2.2.2.2.2.1

/-- Proves `CopyMovesMatch`. Feature: `krepi.kernel.capabilities`. -/
public theorem copyMovesMatch : CopyMovesMatch :=
  fun _ _ hw hh h => (DeriveLemmas.copy_holds hw hh h).2.2.2.2.2.2.2.2.2.2

/-- Proves `CloseWellFormed`. Feature: `krepi.kernel.capabilities`. -/
public theorem closeWellFormed : CloseWellFormed :=
  fun _ _ hw h => CloseLemmas.close_wellFormed hw h

/-- Proves `CloseEpochsMatch`. Feature: `krepi.kernel.capabilities`. -/
public theorem closeEpochsMatch : CloseEpochsMatch :=
  fun _ _ hw hh h => (CloseLemmas.close_holds hw hh h).1

/-- Proves `CloseObjectsFresh`. Feature: `krepi.kernel.capabilities`. -/
public theorem closeObjectsFresh : CloseObjectsFresh :=
  fun _ _ hw hh h => (CloseLemmas.close_holds hw hh h).2.1

/-- Proves `CloseRefsFresh`. Feature: `krepi.kernel.capabilities`. -/
public theorem closeRefsFresh : CloseRefsFresh :=
  fun _ _ hw hh h => (CloseLemmas.close_holds hw hh h).2.2.1

/-- Proves `CloseLinksMatch`. Feature: `krepi.kernel.capabilities`. -/
public theorem closeLinksMatch : CloseLinksMatch :=
  fun _ _ hw hh h => (CloseLemmas.close_holds hw hh h).2.2.2.1

/-- Proves `CloseChildrenListed`. Feature: `krepi.kernel.capabilities`. -/
public theorem closeChildrenListed : CloseChildrenListed :=
  fun _ _ hw hh h => (CloseLemmas.close_holds hw hh h).2.2.2.2.1

/-- Proves `ClosePathsMatch`. Feature: `krepi.kernel.capabilities`. -/
public theorem closePathsMatch : ClosePathsMatch :=
  fun _ _ hw hh h => (CloseLemmas.close_holds hw hh h).2.2.2.2.2.1

/-- Proves `CloseAttenuated`. Feature: `krepi.kernel.capabilities`. -/
public theorem closeAttenuated : CloseAttenuated :=
  fun _ _ hw hh h => (CloseLemmas.close_holds hw hh h).2.2.2.2.2.2.1

/-- Proves `CloseCounted`. Feature: `krepi.kernel.capabilities`. -/
public theorem closeCounted : CloseCounted :=
  fun _ _ hw hh h => (CloseLemmas.close_holds hw hh h).2.2.2.2.2.2.2.1

/-- Proves `CloseUsageCovers`. Feature: `krepi.kernel.capabilities`. -/
public theorem closeUsageCovers : CloseUsageCovers :=
  fun _ _ hw hh h => (CloseLemmas.close_holds hw hh h).2.2.2.2.2.2.2.2.1

/-- Proves `CloseMarksShaped`. Feature: `krepi.kernel.capabilities`. -/
public theorem closeMarksShaped : CloseMarksShaped :=
  fun _ _ hw hh h => (CloseLemmas.close_holds hw hh h).2.2.2.2.2.2.2.2.2.1

/-- Proves `CloseMovesMatch`. Feature: `krepi.kernel.capabilities`. -/
public theorem closeMovesMatch : CloseMovesMatch :=
  fun _ _ hw hh h => (CloseLemmas.close_holds hw hh h).2.2.2.2.2.2.2.2.2.2

/-- Proves `RevokeWellFormed`. Feature: `krepi.kernel.capabilities`. -/
public theorem revokeWellFormed : RevokeWellFormed :=
  fun _ _ hw h => RevokeLemmas.revoke_wellFormed hw h

/-- Proves `RevokeEpochsMatch`. Feature: `krepi.kernel.capabilities`. -/
public theorem revokeEpochsMatch : RevokeEpochsMatch :=
  fun _ _ hw hh h => (RevokeLemmas.revoke_holds hw hh h).1

/-- Proves `RevokeObjectsFresh`. Feature: `krepi.kernel.capabilities`. -/
public theorem revokeObjectsFresh : RevokeObjectsFresh :=
  fun _ _ hw hh h => (RevokeLemmas.revoke_holds hw hh h).2.1

/-- Proves `RevokeRefsFresh`. Feature: `krepi.kernel.capabilities`. -/
public theorem revokeRefsFresh : RevokeRefsFresh :=
  fun _ _ hw hh h => (RevokeLemmas.revoke_holds hw hh h).2.2.1

/-- Proves `RevokeLinksMatch`. Feature: `krepi.kernel.capabilities`. -/
public theorem revokeLinksMatch : RevokeLinksMatch :=
  fun _ _ hw hh h => (RevokeLemmas.revoke_holds hw hh h).2.2.2.1

/-- Proves `RevokeChildrenListed`. Feature: `krepi.kernel.capabilities`. -/
public theorem revokeChildrenListed : RevokeChildrenListed :=
  fun _ _ hw hh h => (RevokeLemmas.revoke_holds hw hh h).2.2.2.2.1

/-- Proves `RevokePathsMatch`. Feature: `krepi.kernel.capabilities`. -/
public theorem revokePathsMatch : RevokePathsMatch :=
  fun _ _ hw hh h => (RevokeLemmas.revoke_holds hw hh h).2.2.2.2.2.1

/-- Proves `RevokeAttenuated`. Feature: `krepi.kernel.capabilities`. -/
public theorem revokeAttenuated : RevokeAttenuated :=
  fun _ _ hw hh h => (RevokeLemmas.revoke_holds hw hh h).2.2.2.2.2.2.1

/-- Proves `RevokeCounted`. Feature: `krepi.kernel.capabilities`. -/
public theorem revokeCounted : RevokeCounted :=
  fun _ _ hw hh h => (RevokeLemmas.revoke_holds hw hh h).2.2.2.2.2.2.2.1

/-- Proves `RevokeUsageCovers`. Feature: `krepi.kernel.capabilities`. -/
public theorem revokeUsageCovers : RevokeUsageCovers :=
  fun _ _ hw hh h => (RevokeLemmas.revoke_holds hw hh h).2.2.2.2.2.2.2.2.1

/-- Proves `RevokeMarksShaped`. Feature: `krepi.kernel.capabilities`. -/
public theorem revokeMarksShaped : RevokeMarksShaped :=
  fun _ _ hw hh h => (RevokeLemmas.revoke_holds hw hh h).2.2.2.2.2.2.2.2.2.1

/-- Proves `RevokeMovesMatch`. Feature: `krepi.kernel.capabilities`. -/
public theorem revokeMovesMatch : RevokeMovesMatch :=
  fun _ _ hw hh h => (RevokeLemmas.revoke_holds hw hh h).2.2.2.2.2.2.2.2.2.2

/-- Proves `ReserveWellFormed`. Feature: `krepi.kernel.capabilities`. -/
public theorem reserveWellFormed : ReserveWellFormed :=
  fun _ _ hw h => ReserveLemmas.reserve_wellFormed hw h

/-- Proves `ReserveEpochsMatch`. Feature: `krepi.kernel.capabilities`. -/
public theorem reserveEpochsMatch : ReserveEpochsMatch :=
  fun _ _ hw hh h => (ReserveLemmas.reserve_holds hw hh h).1

/-- Proves `ReserveObjectsFresh`. Feature: `krepi.kernel.capabilities`. -/
public theorem reserveObjectsFresh : ReserveObjectsFresh :=
  fun _ _ hw hh h => (ReserveLemmas.reserve_holds hw hh h).2.1

/-- Proves `ReserveRefsFresh`. Feature: `krepi.kernel.capabilities`. -/
public theorem reserveRefsFresh : ReserveRefsFresh :=
  fun _ _ hw hh h => (ReserveLemmas.reserve_holds hw hh h).2.2.1

/-- Proves `ReserveLinksMatch`. Feature: `krepi.kernel.capabilities`. -/
public theorem reserveLinksMatch : ReserveLinksMatch :=
  fun _ _ hw hh h => (ReserveLemmas.reserve_holds hw hh h).2.2.2.1

/-- Proves `ReserveChildrenListed`. Feature: `krepi.kernel.capabilities`. -/
public theorem reserveChildrenListed : ReserveChildrenListed :=
  fun _ _ hw hh h => (ReserveLemmas.reserve_holds hw hh h).2.2.2.2.1

/-- Proves `ReservePathsMatch`. Feature: `krepi.kernel.capabilities`. -/
public theorem reservePathsMatch : ReservePathsMatch :=
  fun _ _ hw hh h => (ReserveLemmas.reserve_holds hw hh h).2.2.2.2.2.1

/-- Proves `ReserveAttenuated`. Feature: `krepi.kernel.capabilities`. -/
public theorem reserveAttenuated : ReserveAttenuated :=
  fun _ _ hw hh h => (ReserveLemmas.reserve_holds hw hh h).2.2.2.2.2.2.1

/-- Proves `ReserveCounted`. Feature: `krepi.kernel.capabilities`. -/
public theorem reserveCounted : ReserveCounted :=
  fun _ _ hw hh h => (ReserveLemmas.reserve_holds hw hh h).2.2.2.2.2.2.2.1

/-- Proves `ReserveUsageCovers`. Feature: `krepi.kernel.capabilities`. -/
public theorem reserveUsageCovers : ReserveUsageCovers :=
  fun _ _ hw hh h => (ReserveLemmas.reserve_holds hw hh h).2.2.2.2.2.2.2.2.1

/-- Proves `ReserveMarksShaped`. Feature: `krepi.kernel.capabilities`. -/
public theorem reserveMarksShaped : ReserveMarksShaped :=
  fun _ _ hw hh h => (ReserveLemmas.reserve_holds hw hh h).2.2.2.2.2.2.2.2.2.1

/-- Proves `ReserveMovesMatch`. Feature: `krepi.kernel.capabilities`. -/
public theorem reserveMovesMatch : ReserveMovesMatch :=
  fun _ _ hw hh h => (ReserveLemmas.reserve_holds hw hh h).2.2.2.2.2.2.2.2.2.2

/-- Proves `CommitWellFormed`. Feature: `krepi.kernel.capabilities`. -/
public theorem commitWellFormed : CommitWellFormed :=
  fun _ _ hw h => CommitLemmas.commit_wellFormed hw h

/-- Proves `CommitEpochsMatch`. Feature: `krepi.kernel.capabilities`. -/
public theorem commitEpochsMatch : CommitEpochsMatch :=
  fun _ _ hw hh h => (CommitLemmas.commit_holds hw hh h).1

/-- Proves `CommitObjectsFresh`. Feature: `krepi.kernel.capabilities`. -/
public theorem commitObjectsFresh : CommitObjectsFresh :=
  fun _ _ hw hh h => (CommitLemmas.commit_holds hw hh h).2.1

/-- Proves `CommitRefsFresh`. Feature: `krepi.kernel.capabilities`. -/
public theorem commitRefsFresh : CommitRefsFresh :=
  fun _ _ hw hh h => (CommitLemmas.commit_holds hw hh h).2.2.1

/-- Proves `CommitLinksMatch`. Feature: `krepi.kernel.capabilities`. -/
public theorem commitLinksMatch : CommitLinksMatch :=
  fun _ _ hw hh h => (CommitLemmas.commit_holds hw hh h).2.2.2.1

/-- Proves `CommitChildrenListed`. Feature: `krepi.kernel.capabilities`. -/
public theorem commitChildrenListed : CommitChildrenListed :=
  fun _ _ hw hh h => (CommitLemmas.commit_holds hw hh h).2.2.2.2.1

/-- Proves `CommitPathsMatch`. Feature: `krepi.kernel.capabilities`. -/
public theorem commitPathsMatch : CommitPathsMatch :=
  fun _ _ hw hh h => (CommitLemmas.commit_holds hw hh h).2.2.2.2.2.1

/-- Proves `CommitAttenuated`. Feature: `krepi.kernel.capabilities`. -/
public theorem commitAttenuated : CommitAttenuated :=
  fun _ _ hw hh h => (CommitLemmas.commit_holds hw hh h).2.2.2.2.2.2.1

/-- Proves `CommitCounted`. Feature: `krepi.kernel.capabilities`. -/
public theorem commitCounted : CommitCounted :=
  fun _ _ hw hh h => (CommitLemmas.commit_holds hw hh h).2.2.2.2.2.2.2.1

/-- Proves `CommitUsageCovers`. Feature: `krepi.kernel.capabilities`. -/
public theorem commitUsageCovers : CommitUsageCovers :=
  fun _ _ hw hh h => (CommitLemmas.commit_holds hw hh h).2.2.2.2.2.2.2.2.1

/-- Proves `CommitMarksShaped`. Feature: `krepi.kernel.capabilities`. -/
public theorem commitMarksShaped : CommitMarksShaped :=
  fun _ _ hw hh h => (CommitLemmas.commit_holds hw hh h).2.2.2.2.2.2.2.2.2.1

/-- Proves `CommitMovesMatch`. Feature: `krepi.kernel.capabilities`. -/
public theorem commitMovesMatch : CommitMovesMatch :=
  fun _ _ hw hh h => (CommitLemmas.commit_holds hw hh h).2.2.2.2.2.2.2.2.2.2

/-- Proves `AbortWellFormed`. Feature: `krepi.kernel.capabilities`. -/
public theorem abortWellFormed : AbortWellFormed :=
  fun _ _ hw h => CommitLemmas.abort_wellFormed hw h

/-- Proves `AbortEpochsMatch`. Feature: `krepi.kernel.capabilities`. -/
public theorem abortEpochsMatch : AbortEpochsMatch :=
  fun _ _ hw hh h => (CommitLemmas.abort_holds hw hh h).1

/-- Proves `AbortObjectsFresh`. Feature: `krepi.kernel.capabilities`. -/
public theorem abortObjectsFresh : AbortObjectsFresh :=
  fun _ _ hw hh h => (CommitLemmas.abort_holds hw hh h).2.1

/-- Proves `AbortRefsFresh`. Feature: `krepi.kernel.capabilities`. -/
public theorem abortRefsFresh : AbortRefsFresh :=
  fun _ _ hw hh h => (CommitLemmas.abort_holds hw hh h).2.2.1

/-- Proves `AbortLinksMatch`. Feature: `krepi.kernel.capabilities`. -/
public theorem abortLinksMatch : AbortLinksMatch :=
  fun _ _ hw hh h => (CommitLemmas.abort_holds hw hh h).2.2.2.1

/-- Proves `AbortChildrenListed`. Feature: `krepi.kernel.capabilities`. -/
public theorem abortChildrenListed : AbortChildrenListed :=
  fun _ _ hw hh h => (CommitLemmas.abort_holds hw hh h).2.2.2.2.1

/-- Proves `AbortPathsMatch`. Feature: `krepi.kernel.capabilities`. -/
public theorem abortPathsMatch : AbortPathsMatch :=
  fun _ _ hw hh h => (CommitLemmas.abort_holds hw hh h).2.2.2.2.2.1

/-- Proves `AbortAttenuated`. Feature: `krepi.kernel.capabilities`. -/
public theorem abortAttenuated : AbortAttenuated :=
  fun _ _ hw hh h => (CommitLemmas.abort_holds hw hh h).2.2.2.2.2.2.1

/-- Proves `AbortCounted`. Feature: `krepi.kernel.capabilities`. -/
public theorem abortCounted : AbortCounted :=
  fun _ _ hw hh h => (CommitLemmas.abort_holds hw hh h).2.2.2.2.2.2.2.1

/-- Proves `AbortUsageCovers`. Feature: `krepi.kernel.capabilities`. -/
public theorem abortUsageCovers : AbortUsageCovers :=
  fun _ _ hw hh h => (CommitLemmas.abort_holds hw hh h).2.2.2.2.2.2.2.2.1

/-- Proves `AbortMarksShaped`. Feature: `krepi.kernel.capabilities`. -/
public theorem abortMarksShaped : AbortMarksShaped :=
  fun _ _ hw hh h => (CommitLemmas.abort_holds hw hh h).2.2.2.2.2.2.2.2.2.1

/-- Proves `AbortMovesMatch`. Feature: `krepi.kernel.capabilities`. -/
public theorem abortMovesMatch : AbortMovesMatch :=
  fun _ _ hw hh h => (CommitLemmas.abort_holds hw hh h).2.2.2.2.2.2.2.2.2.2

/-- Proves `TeardownStepWellFormed`. Feature: `krepi.kernel.capabilities`. -/
public theorem teardownStepWellFormed : TeardownStepWellFormed :=
  fun _ _ hw h => TeardownLemmas.teardownStep_wellFormed hw h

/-- Proves `TeardownStepEpochsMatch`. Feature: `krepi.kernel.capabilities`. -/
public theorem teardownStepEpochsMatch : TeardownStepEpochsMatch :=
  fun _ _ hw hh h => (TeardownLemmas.teardownStep_holds hw hh h).1

/-- Proves `TeardownStepObjectsFresh`. Feature: `krepi.kernel.capabilities`. -/
public theorem teardownStepObjectsFresh : TeardownStepObjectsFresh :=
  fun _ _ hw hh h => (TeardownLemmas.teardownStep_holds hw hh h).2.1

/-- Proves `TeardownStepRefsFresh`. Feature: `krepi.kernel.capabilities`. -/
public theorem teardownStepRefsFresh : TeardownStepRefsFresh :=
  fun _ _ hw hh h => (TeardownLemmas.teardownStep_holds hw hh h).2.2.1

/-- Proves `TeardownStepLinksMatch`. Feature: `krepi.kernel.capabilities`. -/
public theorem teardownStepLinksMatch : TeardownStepLinksMatch :=
  fun _ _ hw hh h => (TeardownLemmas.teardownStep_holds hw hh h).2.2.2.1

/-- Proves `TeardownStepChildrenListed`. Feature: `krepi.kernel.capabilities`. -/
public theorem teardownStepChildrenListed : TeardownStepChildrenListed :=
  fun _ _ hw hh h => (TeardownLemmas.teardownStep_holds hw hh h).2.2.2.2.1

/-- Proves `TeardownStepPathsMatch`. Feature: `krepi.kernel.capabilities`. -/
public theorem teardownStepPathsMatch : TeardownStepPathsMatch :=
  fun _ _ hw hh h => (TeardownLemmas.teardownStep_holds hw hh h).2.2.2.2.2.1

/-- Proves `TeardownStepAttenuated`. Feature: `krepi.kernel.capabilities`. -/
public theorem teardownStepAttenuated : TeardownStepAttenuated :=
  fun _ _ hw hh h => (TeardownLemmas.teardownStep_holds hw hh h).2.2.2.2.2.2.1

/-- Proves `TeardownStepCounted`. Feature: `krepi.kernel.capabilities`. -/
public theorem teardownStepCounted : TeardownStepCounted :=
  fun _ _ hw hh h => (TeardownLemmas.teardownStep_holds hw hh h).2.2.2.2.2.2.2.1

/-- Proves `TeardownStepUsageCovers`. Feature: `krepi.kernel.capabilities`. -/
public theorem teardownStepUsageCovers : TeardownStepUsageCovers :=
  fun _ _ hw hh h => (TeardownLemmas.teardownStep_holds hw hh h).2.2.2.2.2.2.2.2.1

/-- Proves `TeardownStepMarksShaped`. Feature: `krepi.kernel.capabilities`. -/
public theorem teardownStepMarksShaped : TeardownStepMarksShaped :=
  fun _ _ hw hh h => (TeardownLemmas.teardownStep_holds hw hh h).2.2.2.2.2.2.2.2.2.1

/-- Proves `TeardownStepMovesMatch`. Feature: `krepi.kernel.capabilities`. -/
public theorem teardownStepMovesMatch : TeardownStepMovesMatch :=
  fun _ _ hw hh h => (TeardownLemmas.teardownStep_holds hw hh h).2.2.2.2.2.2.2.2.2.2

/-- Proves `RevokeTerminates`. Feature: `krepi.kernel.capabilities`. -/
public theorem revokeTerminates : RevokeTerminates :=
  fun _ _ _ _ hw hh h => RevokeLemmas.revoke_terminates hw hh h

/-- Proves `TeardownTerminates`. Feature: `krepi.kernel.capabilities`. -/
public theorem teardownTerminates : TeardownTerminates :=
  fun _ _ _ _ _ hw hh h => TeardownLemmas.teardownStep_terminates hw hh h

end Krepi.Proofs.Capabilities.Invariants
