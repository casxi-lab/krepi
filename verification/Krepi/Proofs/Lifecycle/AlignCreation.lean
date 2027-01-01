module

public import Krepi.SpecProperties.Lifecycle.AlignCreation
import Krepi.Proofs.Lifecycle.InitMatchLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Lifecycle: proofs of the alignment with the creation of a process

One theorem for each statement of
`Krepi.SpecProperties.Lifecycle.AlignCreation`, whose type is exactly that
statement, in the order of that module: a commit and the boot of the root
write what the creation component writes; and `is_alive` is the predicate
that it reads.

Every theorem here is planned: its proof is `sorry` until a proof pull
request proves it, and `verification/statements.json` registers it as
`planned`. No proof module imports this one, so that a proved module never
imports a planned theorem; lemmas that several proof modules share go into
modules of their own that hold no registered theorem. Mathlib is imported so
that the gate counts the heartbeats of each theorem. No feature document
covers the component, so the theorems name no feature ID.
-/

namespace Krepi.Proofs.Lifecycle.AlignCreation

open Krepi.SpecProperties.Lifecycle

/-- Proves `InitMatchesCreation`. -/
public theorem initMatchesCreation : InitMatchesCreation :=
  ⟨fun _ _ _ _ _ _ _ hs hp h hc => InitMatchLemmas.commit_matches hs hp h hc,
    fun _ _ _ _ _ _ _ _ _ _ h hc => InitMatchLemmas.boot_matches h hc⟩

/-- Proves `IsAliveMatchesCreation`. -/
public theorem isAliveMatchesCreation : IsAliveMatchesCreation :=
  fun _ _ _ hc ht => InitMatchLemmas.isAlive_matches hc ht

end Krepi.Proofs.Lifecycle.AlignCreation
