module

public import Krepi.Proofs.Lifecycle.FrameLemmas
import Krepi.Proofs.Objects.TableLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Lifecycle: the invariants under a step on one process slot

What `Acts s s' i` keeps, each invariant from itself alone, with what the step has to give for
slot `i`. That the children stay linked is `Acts.childrenLinked`, and that the owners lead to the
kernel domain `SameRoles.ownersAcyclic`, both of `FrameLemmas`.

- `Acts.reasonMatches`, `Acts.rootAlive`, `Acts.watchesDistinct`: the record of slot `i`.
- `Acts.spacesMatch`, `Acts.plansSettled`: its stage, with the address spaces and the VM heads.
- `Acts.threadsPaired`: needs the thread slots themselves, since the roles leave the record of a
  slot open. `SameRoles.threadSlots` gives them from two well-formed tables.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Lifecycle.ActsLemmas

open Krepi.Spec
open Krepi.Spec.Lifecycle
open Krepi.Spec.Objects (Slot)
open Krepi.Proofs.Lifecycle.RelationLemmas Krepi.Proofs.Lifecycle.FrameLemmas

variable {s s' : State} {i : Nat}

/-! ## The records -/

/-- Every record still matches its state when that of slot `i` does. -/
theorem Acts.reasonMatches (h : Acts s s' i) (hm : s.ReasonMatches)
    (hi : s.occupied .process i = true → (s'.recordAt i).matched = true) : s'.ReasonMatches := by
  obtain ⟨hc, -, -, -, -, -, -, -, -, -, hv, -⟩ := SameRoles.reads h.roles
  intro j hj ho
  rw [hc] at hj
  rw [hv] at ho
  by_cases e : j = i
  · subst e
    exact hi ho
  · rw [h.records j e]
    exact hm j hj ho

/-- The root is still alive, unless it is the process of slot `i` and has left Alive. -/
theorem Acts.rootAlive (h : Acts s s' i) (hr : s.RootAlive)
    (hi : s.ownerAt .process i = some .kernel → (s'.recordAt i).state = .alive) :
    s'.RootAlive := by
  obtain ⟨hc, -, -, -, -, -, -, -, ho, -⟩ := SameRoles.reads h.roles
  intro j hj hk
  rw [hc] at hj
  rw [ho] at hk
  by_cases e : j = i
  · subst e
    exact hi hk
  · rw [h.records j e]
    exact hr j hj hk

private theorem recordAt_getElem {j : Nat} (hj : j < s.processes.length) :
    s.recordAt j = s.processes[j] := by
  simp only [State.recordAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
    Option.getD_some]

/-- The registrations of every process are still distinct and of no later generation, when those of
slot `i` are, if the step has changed them. -/
theorem Acts.watchesDistinct (h : Acts s s' i) (hw : s.WatchesDistinct)
    (hi : (s'.recordAt i).watches ≠ (s.recordAt i).watches →
      ((s'.recordAt i).watches.filterMap (·.map (·.notification))).Nodup ∧
        ∀ w ∈ (s'.recordAt i).watches.filterMap id, w.notification.generation.toNat ≤
          (s'.generationAt .notification w.notification.slot.toNat).toNat) :
    s'.WatchesDistinct := by
  intro r hr
  obtain ⟨j, hj, e⟩ := List.getElem_of_mem hr
  have hjs : j < s.processes.length := Nat.lt_of_lt_of_eq hj h.length
  have hs := hw (s.recordAt j) (by rw [recordAt_getElem hjs]; exact List.getElem_mem hjs)
  rw [← e, ← recordAt_getElem hj]
  by_cases hq : (s'.recordAt j).watches = (s.recordAt j).watches
  · rw [hq]
    exact ⟨hs.1, fun w hm => Nat.le_trans (hs.2 w hm) (h.rises _)⟩
  · by_cases e : j = i
    · subst e
      exact hi hq
    · rw [h.records j e] at hq
      exact absurd rfl hq

/-! ## The address spaces and the plans -/

/-- The address spaces still match when the step has changed none, no ASID, and not whether slot
`i` is before the end of its address space. -/
theorem Acts.spacesMatch (h : Acts s s' i) (hs : s.SpacesMatch) (ha : s'.asids = s.asids)
    (hx : s'.addressSpaces = s.addressSpaces)
    (hi : s.occupied .process i = true →
      ((s'.recordAt i).stage < 10 ↔ (s.recordAt i).stage < 10)) : s'.SpacesMatch := by
  obtain ⟨hc, -, -, -, -, -, -, -, -, -, hv, -⟩ := SameRoles.reads h.roles
  have hm : ∀ j, s'.spaceMatched j = s.spaceMatched j := fun j => by
    unfold State.spaceMatched
    rw [hx, ha, hv]
    cases ho : s.occupied .process j with
    | false => cases s.addressSpaces.getD j none <;> simp
    | true =>
      have h1 : (s'.recordAt j).stage < 10 ↔ (s.recordAt j).stage < 10 := by
        by_cases e : j = i
        · subst e
          exact hi ho
        · rw [h.records j e]
      have h2 : decide ((s'.recordAt j).stage < 10) = decide ((s.recordAt j).stage < 10) :=
        decide_eq_decide.2 h1
      have h3 : decide (10 ≤ (s'.recordAt j).stage) = decide (10 ≤ (s.recordAt j).stage) :=
        decide_eq_decide.2 (by omega)
      rw [h2, h3]
  refine ⟨fun j hj => ?_, fun a hb hh => ?_⟩
  · rw [hc] at hj
    exact (hm j).trans (hs.1 j hj)
  · rw [ha] at hb hh
    rw [hx, hc]
    exact hs.2 a hb hh

/-- The plans are still settled when the step leaves the VM regions of the other slots and those of
slot `i` are settled for its record. -/
theorem Acts.plansSettled (h : Acts s s' i) (hp : s.PlansSettled)
    (hs : ∀ j, j ≠ i → s'.spaceAt j = s.spaceAt j)
    (hi : s.occupied .process i = true →
      (s'.spaceAt i).reset = decide (8 ≤ (s'.recordAt i).stage) ∧
        ((s'.recordAt i).state ≠ .alive → (s'.spaceAt i).untaken = 0 ∧
          ((s'.spaceAt i).head.inFlight = true →
            (s'.recordAt i).progress = some .frames))) : s'.PlansSettled := by
  obtain ⟨hc, -, -, -, -, -, -, -, -, -, hv, -⟩ := SameRoles.reads h.roles
  intro j hj ho
  rw [hc] at hj
  rw [hv] at ho
  by_cases e : j = i
  · subst e
    exact hi ho
  · rw [hs j e, h.records j e]
    exact hp j hj ho

/-! ## The threads -/

private theorem slot_eq : ∀ x y : Slot, x.state = y.state → x.generation = y.generation →
    x.record = y.record → x = y := by
  rintro ⟨a, g, r⟩ ⟨a', g', r'⟩ h1 h2 h3
  change a = a' at h1
  change g = g' at h2
  change r = r' at h3
  rw [h1, h2, h3]

private theorem thread_record (h : s.table.WellFormed) {t : Nat} {x : Slot}
    (hx : s.table.slot? .thread t = some x) : x.record = .zero :=
  (Objects.wf_shaped h hx).2.2.resolve_left fun e => absurd e.1 (by simp)

/-- In well-formed tables the same roles have the same thread slots: the record of a slot that is
not a process is empty. -/
theorem SameRoles.threadSlots (h : SameRoles s s') (hw : s.table.WellFormed)
    (hw' : s'.table.WellFormed) (t : Nat) :
    s'.table.slot? .thread t = s.table.slot? .thread t := by
  have he := h.slot .thread (.inr rfl) t
  cases hx : s'.table.slot? .thread t with
  | none =>
    cases hy : s.table.slot? .thread t with
    | none => rfl
    | some y =>
      rw [hx, hy] at he
      exact absurd he (by simp)
  | some x =>
    cases hy : s.table.slot? .thread t with
    | none =>
      rw [hx, hy] at he
      exact absurd he (by simp)
    | some y =>
      rw [hx, hy] at he
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
      exact congrArg some (slot_eq x y he.1 he.2
        ((thread_record hw' hx).trans (thread_record hw hy).symm))

/-- Each process still has one thread when the step keeps the thread slots of the table. -/
theorem Acts.threadsPaired (h : Acts s s' i) (hp : s.ThreadsPaired)
    (ht : ∀ t < s.table.capacity .thread,
      s'.table.slot? .thread t = s.table.slot? .thread t) : s'.ThreadsPaired := by
  obtain ⟨hc, -, ho, -, hr, -, -, -, -, -, hv, -⟩ := SameRoles.reads h.roles
  refine ⟨fun t hl => ?_, fun j hj hj' => ?_, ?_, ?_, fun t hl => ?_⟩
  · rw [hc] at hl
    exact (SameRoles.paired h.roles h.creator t).trans (hp.1 t hl)
  · rw [hc] at hj
    rw [hv] at hj'
    rw [ho, hr]
    exact hp.2.1 j hj hj'
  · rw [h.ledgerTable, h.roles.first]
    exact hp.2.2.1
  · rw [h.ledgerTable, hc]
    exact hp.2.2.2.1
  · rw [hc] at hl
    rw [h.ledgerTable, ht t hl]
    exact hp.2.2.2.2 t hl

end Krepi.Proofs.Lifecycle.ActsLemmas
