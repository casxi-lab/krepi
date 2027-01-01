module

public import Krepi.SpecProperties.Lifecycle.Properties
public import Krepi.Proofs.Lifecycle.ChainLemmas
import Krepi.Proofs.Objects.TableLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Lifecycle: the owners and the descendants

What follows from `State.OwnersAcyclic` and from the lists of `State.childrenAt`.

- The walk along the owners: `State.reachesKernel` for each kind of owner, its comparison between
  two states (`reachesKernel_congr`), and its length, which is below the capacity while a slot of
  the pool is free (`reachesKernel_tight`), so that a new process can be put below any other one.
- The owner of a process is live, is another process, and is in no free slot (`live_owner`,
  `not_self_owner`, `owner_ne_of_free`).
- The first clause of `ChildrenInOrder` for a process that stays, when a process is unlinked and
  released, and when one enters (`childrenInOrder_unlink`, `childrenInOrder_init`). The children of
  the two states come from `Krepi.Proofs.Lifecycle.ChainLemmas`.
- `descendants` names processes alone, is the same for the same children, and loses exactly the
  process that a reap releases (`descendants_occupied`, `descendants_congr`, `descendants_reap`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Lifecycle.OwnerLemmas

open Krepi.Spec
open Krepi.Spec.Lifecycle
open Krepi.Spec.Objects (Kind ObjectRef)
open Krepi.SpecProperties.Lifecycle (descendants descendantsFrom staysIn)
open Krepi.Proofs.Objects (liveAt_iff resolve_ok)
open Krepi.Proofs.Lifecycle.ChainLemmas

variable {s s' : State} {i o x : Nat}

/-! ## The walk along the owners -/

/-- The walk from a free slot does not reach the kernel domain. -/
theorem reachesKernel_free (h : s.ownerAt .process x = none) (n : Nat) :
    s.reachesKernel n x = false := by
  cases n with
  | zero => simp only [State.reachesKernel]
  | succ n => simp only [State.reachesKernel, h]

/-- The walk from a process of the kernel domain is over after one step. -/
theorem reachesKernel_kernel (h : s.ownerAt .process x = some .kernel) (n : Nat) :
    s.reachesKernel (n + 1) x = true := by
  simp only [State.reachesKernel, h]

/-- The walk from an owned process goes on at its owner. -/
theorem reachesKernel_process {r : ObjectRef} (h : s.ownerAt .process x = some (.process r))
    (n : Nat) : s.reachesKernel (n + 1) x = (s.live r && s.reachesKernel n r.slot.toNat) := by
  simp only [State.reachesKernel, h]

/-- The walks of two states agree on the slots of `P`, when these keep their owners, the owners are
live in both states or in neither, and the live ones are in `P` again. -/
theorem reachesKernel_congr {P : Nat → Prop}
    (h : ∀ x, P x → s'.ownerAt .process x = s.ownerAt .process x ∧
      ∀ r, s.ownerAt .process x = some (.process r) →
        s'.live r = s.live r ∧ (s.live r = true → P r.slot.toNat))
    (n : Nat) (hx : P x) : s'.reachesKernel n x = s.reachesKernel n x := by
  induction n generalizing x with
  | zero => simp only [State.reachesKernel]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := h x hx
    rcases hw : s.ownerAt .process x with _ | (_ | r)
    · rw [reachesKernel_free (h1.trans hw), reachesKernel_free hw]
    · rw [reachesKernel_kernel (h1.trans hw), reachesKernel_kernel hw]
    · obtain ⟨h3, h4⟩ := h2 r hw
      rw [reachesKernel_process (h1.trans hw), reachesKernel_process hw, h3]
      cases hl : s.live r with
      | false => rw [Bool.false_and, Bool.false_and]
      | true => rw [ih (h4 hl)]

/-- A walk that reaches the kernel domain does so with more steps allowed. -/
theorem reachesKernel_mono {n m : Nat} (hnm : n ≤ m) (h : s.reachesKernel n x = true) :
    s.reachesKernel m x = true := by
  induction n generalizing x m with
  | zero => exact absurd h (by simp [State.reachesKernel])
  | succ n ih =>
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rcases hw : s.ownerAt .process x with _ | (_ | r)
    · rw [reachesKernel_free hw] at h
      cases h
    · exact reachesKernel_kernel hw k
    · rw [reachesKernel_process hw, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, ih (Nat.le_of_succ_le_succ hnm) h.2⟩

/-- A walk that reaches the kernel domain visits different processes, and needs as many steps as
these are. -/
private theorem walk_list {n : Nat} (h : s.reachesKernel n x = true) :
    ∃ l : List Nat, l.Nodup ∧ s.reachesKernel l.length x = true ∧
      ∀ y ∈ l, s.occupied .process y = true ∧ s.reachesKernel l.length y = true := by
  induction n generalizing x with
  | zero => exact absurd h (by simp [State.reachesKernel])
  | succ n ih =>
    rcases hw : s.ownerAt .process x with _ | (_ | r)
    · rw [reachesKernel_free hw] at h
      cases h
    · have hr : s.reachesKernel [x].length x = true := reachesKernel_kernel hw 0
      refine ⟨[x], List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩, hr, fun y hy => ?_⟩
      rw [List.mem_singleton.1 hy]
      exact ⟨occupied_iff.2 ⟨_, hw⟩, hr⟩
    · rw [reachesKernel_process hw, Bool.and_eq_true] at h
      obtain ⟨l, hn, hl, hy⟩ := ih h.2
      by_cases hx : x ∈ l
      · exact ⟨l, hn, (hy x hx).2, hy⟩
      · have hr : s.reachesKernel (x :: l).length x = true := by
          rw [List.length_cons, reachesKernel_process hw, h.1, hl, Bool.and_true]
        refine ⟨x :: l, List.nodup_cons.2 ⟨hx, hn⟩, hr, fun y hyl => ?_⟩
        rcases List.mem_cons.1 hyl with e | hyl
        · rw [e]
          exact ⟨occupied_iff.2 ⟨_, hw⟩, hr⟩
        · exact ⟨(hy y hyl).1, reachesKernel_mono (by simp) (hy y hyl).2⟩

/-- While a slot of the pool is free, a walk that reaches the kernel domain needs one step less than
the pool has slots. -/
theorem reachesKernel_tight {c n : Nat} (hc : c < s.table.capacity .process)
    (hf : s.occupied .process c = false) (h : s.reachesKernel n x = true) :
    s.reachesKernel (s.table.capacity .process - 1) x = true := by
  obtain ⟨l, hn, hl, hy⟩ := walk_list h
  refine reachesKernel_mono ?_ hl
  have hsub : ∀ y ∈ l, y ∈ (List.range (s.table.capacity .process)).erase c := fun y hyl => by
    have ho := (hy y hyl).1
    refine (List.mem_erase_of_ne fun e => ?_).2 (List.mem_range.2 (lt_of_occupied ho))
    rw [e, hf] at ho
    cases ho
  have hle := hn.length_le_of_subset hsub
  rwa [List.length_erase_of_mem (List.mem_range.2 hc), List.length_range] at hle

/-! ## The owner of a process -/

/-- The owner of a process is live. -/
theorem live_owner (h : s.OwnersAcyclic) {r : ObjectRef}
    (ho : s.ownerAt .process i = some (.process r)) : s.live r = true := by
  have hi := lt_of_ownerAt ho
  have hr := h.1 i hi (occupied_iff.2 ⟨_, ho⟩)
  obtain ⟨n, hn⟩ : ∃ n, s.table.capacity .process = n + 1 :=
    ⟨s.table.capacity .process - 1, by omega⟩
  rw [hn, reachesKernel_process ho, Bool.and_eq_true] at hr
  exact hr.1

/-- No process is its own owner. -/
theorem not_self_owner (h : s.OwnersAcyclic) {r : ObjectRef}
    (ho : s.ownerAt .process i = some (.process r)) : r.slot.toNat ≠ i := by
  intro e
  have hf : ∀ n, s.reachesKernel n i = false := fun n => by
    induction n with
    | zero => simp only [State.reachesKernel]
    | succ n ih => rw [reachesKernel_process ho, e, ih, Bool.and_false]
  have hr := h.1 i (lt_of_ownerAt ho) (occupied_iff.2 ⟨_, ho⟩)
  rw [hf] at hr
  cases hr

/-- No process is owned by a reference into a free slot. -/
theorem owner_ne_of_free (h : s.OwnersAcyclic) {r : ObjectRef}
    (hf : s.ownerAt .process r.slot.toNat = none) (x : Nat) :
    s.ownerAt .process x ≠ some (.process r) := by
  intro ho
  have hl := live_owner h ho
  unfold State.live at hl
  rcases he : s.table.resolve r .process with e | y
  · simp [he, Krepi.Spec.Waits.isOk] at hl
  · obtain ⟨k, hk, -, hs, hv⟩ := resolve_ok he
    simp only [Kind.pool?, Option.some.injEq] at hk
    subst hk
    simp only [State.ownerAt, hs, Option.bind_some] at hf
    have hy := ((liveAt_iff _ _).1 hv).1
    simp [hf] at hy

/-! ## The children of a process that stays -/

/-- The first clause of `ChildrenInOrder` for the step that releases the process of slot `i`, from
the children that `childrenLinked_unlink` gives. -/
theorem childrenInOrder_unlink (hf : s'.ownerAt .process i = none)
    (h : ∀ x, x ≠ i → s.occupied .process x = true →
      s'.childrenAt x = (s.childrenAt x).filter (s'.occupied .process ·))
    (hx : staysIn s s' .process x) :
    s'.childrenAt x = (s.childrenAt x).filter (s'.occupied .process ·) := by
  refine h x (fun e => ?_) hx.1
  have hs := hx.2.1
  rw [e, free_iff.2 hf] at hs
  cases hs

/-- The first clause of `ChildrenInOrder` for the entry of a process in slot `i` with the process of
slot `o` as its owner, from the children that `childrenLinked_init` gives. -/
theorem childrenInOrder_init (hf : s.ownerAt .process i = none)
    (hn : s'.ownerAt .process i = some (.process (s.processRef o)))
    (h : ∀ x, x ≠ i → s.occupied .process x = true →
      s'.childrenAt x = if x = o then s.childrenAt o ++ [i] else s.childrenAt x)
    (hx : staysIn s s' .process x) :
    s'.childrenAt x = s.childrenAt x ∨ ∃ j, s.occupied .process j = false ∧
      s'.owns (s.processRef x) .process j = true ∧ s'.childrenAt x = s.childrenAt x ++ [j] := by
  have hxi : x ≠ i := fun e => by
    have hs := hx.1
    rw [e, free_iff.2 hf] at hs
    cases hs
  have hk := h x hxi hx.1
  by_cases hxo : x = o
  · rw [ite_eq_left hxo] at hk
    refine .inr ⟨i, free_iff.2 hf, ?_, ?_⟩
    · rw [State.owns, beq_iff_eq, hn, hxo]
    · rw [hk, hxo]
  · rw [ite_eq_right hxo] at hk
    exact .inl hk

/-! ## The descendants -/

private theorem occupied_of_mem (hw : s.WellFormed) (hc : s.ChildrenLinked) {n : Nat}
    (h : x ∈ descendantsFrom s n i) : s.occupied .process x = true := by
  induction n generalizing i with
  | zero => simp [descendantsFrom] at h
  | succ n ih =>
    simp only [descendantsFrom, List.mem_flatMap, List.mem_cons] at h
    obtain ⟨y, hy, e | h⟩ := h
    · rw [e]
      exact occupied_iff.2 ⟨_, (owner_of_child hw hc hy).2⟩
    · exact ih h

/-- The descendants of a slot are processes. -/
theorem descendants_occupied (hw : s.WellFormed) (hc : s.ChildrenLinked)
    (h : x ∈ descendants s i) :
    x < s.table.capacity .process ∧ s.occupied .process x = true := by
  unfold descendants at h
  have ho := occupied_of_mem hw hc h
  exact ⟨lt_of_occupied ho, ho⟩

/-- The capacity and the children of every slot decide the descendants. -/
theorem descendants_congr (hcap : s'.table.capacity .process = s.table.capacity .process)
    (h : ∀ j, s'.childrenAt j = s.childrenAt j) (x : Nat) : descendants s' x = descendants s x := by
  have key : ∀ n y, descendantsFrom s' n y = descendantsFrom s n y := fun n => by
    induction n with
    | zero => exact fun _ => by simp only [descendantsFrom]
    | succ n ih => exact fun y => by simp only [descendantsFrom, h, ih]
  simp only [descendants, hcap, key]

private theorem filter_flatMap_eq {q : Nat → Bool} {f g : Nat → List Nat} (l : List Nat)
    (h0 : ∀ y, q y = false → (g y).filter q = [])
    (h1 : ∀ y, q y = true → f y = (g y).filter q) :
    (l.filter q).flatMap f = (l.flatMap g).filter q := by
  induction l with
  | nil => simp
  | cons y l ih =>
    rw [List.flatMap_cons, List.filter_append]
    cases hy : q y with
    | false =>
      have hn : ¬ q y = true := by simp [hy]
      rw [List.filter_cons_of_neg hn, h0 y hy, List.nil_append, ih]
    | true => rw [List.filter_cons_of_pos hy, List.flatMap_cons, h1 y hy, ih]

/-- When a step keeps the slots of `q`, takes the others out of the lists of children, and these had
no child, it takes them out of the descendants. -/
theorem descendants_filter {q : Nat → Bool}
    (hcap : s'.table.capacity .process = s.table.capacity .process)
    (h0 : ∀ y, q y = false → s.childrenAt y = [])
    (h : ∀ y, q y = true → s'.childrenAt y = (s.childrenAt y).filter q) (hx : q x = true) :
    descendants s' x = (descendants s x).filter q := by
  have key : ∀ n y, q y = true →
      descendantsFrom s' n y = (descendantsFrom s n y).filter q := fun n => by
    induction n with
    | zero => exact fun _ _ => by simp [descendantsFrom]
    | succ n ih =>
      intro y hy
      simp only [descendantsFrom, h y hy]
      refine filter_flatMap_eq _ (fun z hz => ?_) fun z hz => ?_
      · have hn : ¬ q z = true := by simp [hz]
        rw [List.filter_cons_of_neg hn]
        cases n with
        | zero => simp [descendantsFrom]
        | succ n => simp [descendantsFrom, h0 z hz]
      · rw [List.filter_cons_of_pos hz, ih z hz]
  simp only [descendants, hcap]
  exact key _ x hx

/-- The reap of the process of slot `c`, which has no child, takes it out of the descendants of
every process that stays. The premise on the children is what `childrenLinked_unlink` gives. -/
theorem descendants_reap {c : Nat} (hw : s.WellFormed) (hc : s.ChildrenLinked)
    (h : OthersKept s s' c) (hf : s'.ownerAt .process c = none) (h0 : s.childrenAt c = [])
    (hk : ∀ x, x ≠ c → s.occupied .process x = true →
      s'.childrenAt x = (s.childrenAt x).filter (s'.occupied .process ·))
    (hx : s'.occupied .process x = true) :
    descendants s' x = (descendants s x).filter (· ≠ c) := by
  have hcf : s'.occupied .process c = false := free_iff.2 hf
  have ho : ∀ y, y ≠ c → s'.occupied .process y = s.occupied .process y := fun y hy => by
    simp only [State.occupied, h.owner y hy]
  have hne : ∀ y, s'.occupied .process y = true → y ≠ c := fun y hy e => by
    rw [e, hcf] at hy
    cases hy
  have hd := descendants_filter (q := s'.occupied .process) h.capacity
    (fun y hy => by
      by_cases e : y = c
      · rw [e]
        exact h0
      · exact childrenAt_of_first
          (congrArg Record.firstChild (recordAt_free hw ((ho y e).symm.trans hy))))
    (fun y hy => hk y (hne y hy) ((ho y (hne y hy)).symm.trans hy)) hx
  rw [hd]
  refine List.filter_congr fun y hy => ?_
  have hyo := (descendants_occupied hw hc hy).2
  by_cases e : y = c
  · simp [e, hcf]
  · simp [e, ho y e, hyo]

end Krepi.Proofs.Lifecycle.OwnerLemmas
