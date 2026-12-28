module

public import Krepi.SpecProperties.Ipc.Composition
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Ipc.BootSoundLemmas
import Krepi.Proofs.Ipc.LedgerStepLemmas
import Krepi.Proofs.Ipc.OneUserLemmas
import Krepi.Proofs.Ipc.StepSoundLemmas

/-!
# IPC: proofs of the properties for a composition

One theorem for each statement of `Krepi.SpecProperties.Ipc.Composition`,
whose type is exactly that statement, in the order of that module. The
proofs are in the lemma modules that this one imports: the boot in
`BootSoundLemmas`, the steps of `ipc` and of a revocation in
`StepSoundLemmas`, the users of a budget in `OneUserLemmas` and a period in
`LedgerStepLemmas`. Mathlib is imported so that the gate counts the
heartbeats of each theorem.
-/

namespace Krepi.Proofs.Ipc.Composition

open Krepi.SpecProperties.Ipc

/-- Proves `BootSound`. Feature: `krepi.kernel.ipc`. -/
public theorem bootSound : BootSound :=
  fun _ _ hd h => BootSoundLemmas.boot_sound hd h

/-- Proves `StepSound`. Feature: `krepi.kernel.ipc`. -/
public theorem stepSound : StepSound :=
  fun _ _ _ _ hs h => StepSoundLemmas.step_sound hs h

/-- Proves `RevokeStepSound`. Feature: `krepi.kernel.ipc`. -/
public theorem revokeStepSound : RevokeStepSound :=
  fun _ _ _ _ _ hs hm hn h => StepSoundLemmas.revoke_step_sound hs hm hn h

/-- Proves `NoNewThrough`. Feature: `krepi.kernel.ipc`. -/
public theorem noNewThrough : NoNewThrough :=
  fun _ _ _ _ _ hs hm h _ ht => StepSoundLemmas.no_new_through hs hm h ht

/-- Proves `SoundOneUser`. Feature: `krepi.kernel.ipc`. -/
public theorem soundOneUser : SoundOneUser :=
  fun _ _ ⟨_, ⟨_, hh, hp, _⟩, ⟨_, _, _, hc, hb, _, hf, _⟩, _⟩ =>
    OneUserLemmas.one_user hp hh.2.2.2 hf hc hb

/-- Proves `PeriodKeepsTotals`. Feature: `krepi.kernel.ipc`. -/
public theorem periodKeepsTotals : PeriodKeepsTotals :=
  fun _ _ _ hs h => LedgerStepLemmas.period_totals hs h

end Krepi.Proofs.Ipc.Composition
