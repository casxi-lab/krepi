module

public import Krepi.SpecProperties.Ipc.Invariants
import Mathlib.Util.CountHeartbeats
public import Krepi.Proofs.Ipc.IpcStateLemmas
import Krepi.Proofs.Ipc.IpcWalkLemmas

/-!
# IPC: the walk after a new call edge

The threads from which a walk steps (`steps`) are live; when the walk ends
they are distinct (`steps_nodup`), so a walk that ends, whose stepping
threads have their slots in a list, ends within the length of that list
(`walkEnds_le`), the pigeonhole of the walk. A state whose walk differs from
that of an acyclic state only by a new edge from a live thread `P` without an
edge to a thread `B` from which the walk does not reach `P` within the bound
of `checkCycle` is acyclic (`acyclic_edge`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Ipc.CallWalkLemmas

open Krepi.Spec.Ipc
open Krepi.Spec.Objects (ObjectRef)
open Krepi.Proofs.Ipc.IpcStateLemmas

/-- The threads from which the walk from `t` steps, within `n` steps. -/
def steps (s : State) : Nat → ObjectRef → List ObjectRef
  | 0, _ => []
  | n + 1, t =>
    match s.walkStep t with
    | none => []
    | some t' => t :: steps s n t'

/-- A thread with a step is live. -/
theorem live_of_step {s : State} {u : ObjectRef} (h : s.walkStep u ≠ none) : s.liveThread u = true := by
  cases hl : s.liveThread u
  · simp [State.walkStep, hl] at h
  · rfl

/-- A walk that ends within `n` steps ends within the number of threads from
which it steps. -/
theorem walkEnds_steps {s : State} : ∀ {n : Nat} {t : ObjectRef}, s.walkEnds n t = true →
    s.walkEnds (steps s n t).length t = true
  | 0, _, h => h
  | n + 1, t, h => by
    cases hs : s.walkStep t with
    | none => simp [steps, State.walkEnds, hs]
    | some t' =>
      simp only [State.walkEnds, hs] at h
      simp only [steps, hs, List.length_cons, State.walkEnds]
      exact walkEnds_steps h

/-- A thread from which the walk steps has a step. -/
theorem step_of_mem_steps {s : State} : ∀ {n : Nat} {t u : ObjectRef}, u ∈ steps s n t →
    s.walkStep u ≠ none
  | 0, _, _, hu => by simp [steps] at hu
  | n + 1, t, u, hu => by
    cases hs : s.walkStep t with
    | none => simp [steps, hs] at hu
    | some t' =>
      simp only [steps, hs, List.mem_cons] at hu
      rcases hu with rfl | hu
      · rw [hs]; simp
      · exact step_of_mem_steps hu

/-- A thread on a walk ends whenever the walk ends. -/
theorem walkEnds_of_mem {s : State} : ∀ {n : Nat} {t u : ObjectRef}, u ∈ steps s n t →
    ∀ m, s.walkEnds m t = true → s.walkEnds m u = true
  | 0, _, _, hu, _, _ => by simp [steps] at hu
  | n + 1, t, u, hu, m, h => by
    cases hs : s.walkStep t with
    | none => simp [steps, hs] at hu
    | some t' =>
      simp only [steps, hs, List.mem_cons] at hu
      rcases hu with rfl | hu
      · exact h
      · refine walkEnds_of_mem hu m ?_
        cases m with
        | zero => simp [State.walkEnds, hs] at h
        | succ m =>
          simp only [State.walkEnds, hs] at h
          exact IpcWalkLemmas.walkEnds_succ h

/-- The threads from which a walk that ends steps are distinct. -/
theorem steps_nodup {s : State} : ∀ {n : Nat} {t : ObjectRef}, s.walkEnds n t = true →
    (steps s n t).Nodup
  | 0, _, _ => List.nodup_nil
  | n + 1, t, h => by
    cases hs : s.walkStep t with
    | none => simp [steps, hs]
    | some t' =>
      simp only [State.walkEnds, hs] at h
      simp only [steps, hs, List.nodup_cons]
      refine ⟨fun ht => ?_, steps_nodup h⟩
      have key : ∀ m, s.walkEnds m t' = false := by
        intro m
        induction m with
        | zero =>
          cases h0 : s.walkEnds 0 t' with
          | false => rfl
          | true =>
            have := walkEnds_of_mem ht 0 h0
            simp [State.walkEnds, hs] at this
        | succ m ih =>
          cases h1 : s.walkEnds (m + 1) t' with
          | false => rfl
          | true =>
            have := walkEnds_of_mem ht (m + 1) h1
            simp only [State.walkEnds, hs, ih] at this
            cases this
      rw [key] at h; cases h

/-- A map injective on a list with distinct elements has distinct values. -/
theorem nodup_map {α β : Type} {f : α → β} : ∀ {l : List α},
    (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → l.Nodup → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: l, hf, h => by
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_map (fun x hx y hy => hf x (.tail _ hx) y (.tail _ hy)) h.2⟩
    obtain ⟨b, hb, hfb⟩ := List.mem_map.1 hm
    exact h.1 (hf b (.tail _ hb) a (.head _) hfb ▸ hb)

/-- The pigeonhole of the walk: a walk that ends, whose stepping threads have
their slots in a list, ends within the length of the list. -/
theorem walkEnds_le {s : State} {n : Nat} {t : ObjectRef} {A : List Nat}
    (h : s.walkEnds n t = true) (hA : ∀ u ∈ steps s n t, u.slot.toNat ∈ A) :
    s.walkEnds A.length t = true := by
  have hnd := steps_nodup h
  have hinj : ∀ u ∈ steps s n t, s.threadRef u.slot.toNat = u := fun u hu => by
    have hl := live_of_step (step_of_mem_steps hu)
    exact (resolveThread_ok (liveThread_iff.1 hl)).2.2.1
  have hmap : ((steps s n t).map (·.slot.toNat)).Nodup := by
    refine nodup_map (fun u hu v hv huv => ?_) hnd
    rw [← hinj u hu, ← hinj v hv, huv]
  have hlen : (steps s n t).length ≤ A.length := by
    have := List.Nodup.length_le_of_subset hmap (fun x hx => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx; exact hA u hu)
    simpa using this
  exact IpcWalkLemmas.walkEnds_mono_le hlen (walkEnds_steps h)

/-- A walk that ends ends within the thread capacity. -/
theorem walkEnds_cap {s : State} {n : Nat} {t : ObjectRef} (h : s.walkEnds n t = true) :
    s.walkEnds s.threadCapacity t = true := by
  have := walkEnds_le (A := List.range s.threadCapacity) h (fun u hu => by
    exact List.mem_range.2 (lt_of_liveThread (live_of_step (step_of_mem_steps hu))))
  simpa using this

/-- A state whose walk is that of an acyclic state `s` but for a new edge from
the live thread `P`, which had no edge, to `B`, from which the walk of `s`
does not reach `P` within `walkBound`, is acyclic. -/
theorem acyclic_edge {s s' : State} {P B : ObjectRef} (hA : s.Acyclic)
    (hcap : s'.threadCapacity = s.threadCapacity) (href : s'.threadRef = s.threadRef)
    (hP : s.liveThread P = true) (hPn : s.walkStep P = none) (hsP : s'.walkStep P = some B)
    (hst : ∀ t, t ≠ P → s'.walkStep t = s.walkStep t) (hB : B ≠ P)
    (hr : s.reaches P s.walkBound B = false) : s'.Acyclic := by
  -- a walk of `s` that does not reach `P` is a walk of `s'`
  have hfol : ∀ n t, t ≠ P → s.reaches P n t = false → s'.walkEnds n t = s.walkEnds n t := by
    intro n
    induction n with
    | zero => intro t ht _; simp only [State.walkEnds, hst t ht]
    | succ n ih =>
      intro t ht hrt
      simp only [State.walkEnds, hst t ht]
      cases hs : s.walkStep t with
      | none => rfl
      | some t' =>
        simp only [State.reaches, hs, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hrt
        exact ih t' hrt.1 hrt.2
  -- a walk of `s` that reaches `P` continues in `s'` from `P`
  have hreach : ∀ n t m, s.reaches P n t = true → s'.walkEnds m P = true →
      s'.walkEnds (n + m) t = true := by
    intro n
    induction n with
    | zero => intro t m h; simp [State.reaches] at h
    | succ n ih =>
      intro t m hrt hm
      cases hs : s.walkStep t with
      | none => simp [State.reaches, hs] at hrt
      | some t' =>
        have htP : t ≠ P := fun h' => by rw [h', hPn] at hs; cases hs
        rw [show n + 1 + m = (n + m) + 1 by omega]
        simp only [State.walkEnds, hst t htP, hs]
        simp only [State.reaches, hs, Bool.or_eq_true, beq_iff_eq] at hrt
        rcases hrt with rfl | hrt
        · exact IpcWalkLemmas.walkEnds_mono_le (by omega) hm
        · exact ih t' m hrt hm
  have hc : P.slot.toNat < s.threadCapacity := lt_of_liveThread hP
  have hPref : s.threadRef P.slot.toNat = P := (resolveThread_ok (liveThread_iff.1 hP)).2.2.1
  -- the walk of `s` from `B` ends within `walkBound`, without `P`
  have hBs : s.walkEnds s.walkBound B = true := by
    have hend : s.walkEnds s.threadCapacity B = true := by
      by_cases hl : s.liveThread B = true
      · have := hA _ (lt_of_liveThread hl)
        rwa [(resolveThread_ok (liveThread_iff.1 hl)).2.2.1] at this
      · exact walkEnds_of_none (by unfold State.walkStep; simp [hl]) _
    have := walkEnds_le (A := (List.range s.threadCapacity).erase P.slot.toNat) hend
      (fun u hu => by
        have hsu := step_of_mem_steps hu
        have hl := live_of_step hsu
        refine (List.mem_erase_of_ne fun he => ?_).2 (List.mem_range.2 (lt_of_liveThread hl))
        have : u = P := by
          rw [← (resolveThread_ok (liveThread_iff.1 hl)).2.2.1, he, hPref]
        exact hsu (this ▸ hPn))
    rwa [List.length_erase_of_mem (List.mem_range.2 hc), List.length_range] at this
  have hBs' : s'.walkEnds (s.walkBound + 1) P = true := by
    simp only [State.walkEnds, hsP]
    rw [hfol _ _ hB hr]; exact hBs
  intro j hj
  rw [hcap] at hj
  rw [hcap, href]
  have hN : s'.walkEnds (s.threadCapacity + (s.walkBound + 1)) (s.threadRef j) = true := by
    by_cases htP : s.threadRef j = P
    · rw [htP]; exact IpcWalkLemmas.walkEnds_mono_le (by omega) hBs'
    · cases hrt : s.reaches P s.threadCapacity (s.threadRef j)
      · exact IpcWalkLemmas.walkEnds_mono_le (by omega) ((hfol _ _ htP hrt).trans (hA j hj))
      · exact hreach _ _ _ hrt hBs'
  have := walkEnds_cap hN
  rwa [hcap] at this

end Krepi.Proofs.Ipc.CallWalkLemmas
