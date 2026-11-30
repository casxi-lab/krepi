module

public import Krepi.SpecProperties.Objects.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Objects.TableLemmas
import Krepi.Proofs.Objects.HoldsLemmas
import Krepi.Proofs.Objects.InitLemmas
import Krepi.Proofs.Objects.BootRootLemmas
import Krepi.Proofs.Objects.CreateLemmas
import Krepi.Proofs.Objects.SpawnLemmas
import Krepi.Proofs.Objects.ReleaseObjectLemmas
import Krepi.Proofs.Objects.ReapLemmas
import Krepi.Proofs.Objects.CountLemmas

/-!
# Objects: lemmas about the reachable states of the composed layer

Lemmas about `Kernel.Reachable` of the specification of the `objects`
component:

- `reachable_noDangling`: on a well-formed state whose owners are live, no
  reference that the table holds is dangling. An owner of an allocated slot
  is the owner of a live domain, so the kernel domain or the process of an
  allocated process slot at its generation, whose reference names the
  process pool and that slot;
- `reachable_step_holds`: a successful transition, any of the six, keeps the
  state well-formed and the functional invariants, from the lemma of each
  transition;
- `reachable_holds`: every reachable state is well-formed and holds the
  functional invariants, by induction over `Kernel.Reachable`, from the
  state after `ObjectTable::new` (`init_holds`) and the step.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Objects

open Krepi.Spec.Objects Krepi.SpecProperties.Objects

/-- On a well-formed state whose owners are live, the table holds no dangling
reference. -/
theorem reachable_noDangling {s : Kernel} (hs : s.WellFormed) (ho : s.OwnersLive) :
    s.table.NoDangling := by
  intro p hp o hmem
  rcases mem_domains_owner hs.1 (ho p hp o hmem) with rfl | ⟨i, x, hx, hown, rfl⟩
  · rfl
  · have hi := (slot?_eq_some_iff.1 hx).1
    have hcur : x.current = x.generation.toNat := by
      rcases x with ⟨_ | _ | _, _, _⟩ <;> simp_all [Slot.owner?, Slot.current]
    simp [ObjectTable.notDangling, ObjectTable.processRef, wf_number_toNat hs.1,
      toNat_ofNat_of_lt_capacity hi, hx, hcur, hown]

/-- A successful transition keeps the state well-formed and the functional
invariants. -/
theorem reachable_step_holds {s s' : Kernel} (hs : s.WellFormed) (hh : s.Holds)
    (h : Kernel.Step s s') : s'.WellFormed ∧ s'.Holds := by
  obtain ⟨a, ha⟩ := h
  cases a with
  | bootRoot => exact bootRoot_holds hs hh ha
  | create => exact create_holds hs hh ha
  | spawn => exact spawn_holds hs hh ha
  | releaseObject => exact releaseObject_holds hs hh ha
  | reap => exact reap_holds hs hh ha
  | count => exact count_holds hs hh ha

/-- Every reachable state is well-formed and holds the functional
invariants. -/
theorem reachable_holds {s : Kernel} (h : Kernel.Reachable s) : s.WellFormed ∧ s.Holds := by
  induction h with
  | init ht => exact init_holds ht
  | step _ hst ih => exact reachable_step_holds ih.1 ih.2 hst

end Krepi.Proofs.Objects
