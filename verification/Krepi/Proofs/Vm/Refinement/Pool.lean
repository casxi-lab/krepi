module

public import Krepi.Statements.Vm.Pool
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Vm.Refinement.PoolCallsLemmas

/-!
# VM: refinement of the page pool

One theorem for each statement of `Krepi.Statements.Vm.Pool`, whose type is exactly that
statement.

Every theorem here is proved, each a restatement of a lemma of the helper module
`PoolCallsLemmas` (below `Krepi.Proofs.Vm.Refinement`), and `verification/statements.json`
registers it as `proved`. Mathlib is imported so that the gate counts the heartbeats of each
theorem.
-/

namespace Krepi.Proofs.Vm.Refinement.Pool

open Krepi.Statements.Vm Krepi.Proofs.Vm.Refinement.PoolLemmas

/-- Proves `PoolNew`. Feature: `krepi.kernel.kernel-memory`. -/
public theorem poolNew : PoolNew := fun _ => new_spec

/-- Proves `PoolFree`. Feature: `krepi.kernel.kernel-memory`. -/
public theorem poolFree : PoolFree := fun _ _ _ => free_spec

/-- Proves `PoolTake`. Feature: `krepi.kernel.kernel-memory`. -/
public theorem poolTake : PoolTake := fun _ _ _ _ process h ht hR => take_spec h ht hR process

/-- Proves `PoolNext`. Feature: `krepi.kernel.kernel-memory`. -/
public theorem poolNext : PoolNext := fun _ _ _ frame h hR => next_word hR (sound_of_holds h) frame

end Krepi.Proofs.Vm.Refinement.Pool
