module

public import Krepi.SpecProperties.Vm.Invariants
import Mathlib.Util.CountHeartbeats

/-!
# VM: lemmas about the page pool and its chains

The takes of a commit and the return of a frame as explicit pools; and what the walk of a chain
finds, for a chain that holds each frame once: the frame linked after one, that linked before one,
and the frames that a commit has in transit (`framesFrom`), which are the frame in flight and those
that the chain links before it, towards the head.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Vm.PoolLemmas

open Krepi.Spec.Vm

/-- The chains of a pool after a change of that of slot `i`. -/
theorem getD_modify (l : List (List Holding)) (i : Nat) (g : List Holding → List Holding)
    (j : Nat) : (l.modify i g).getD j [] =
      if j = i ∧ i < l.length then g (l.getD i []) else l.getD j [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_modify]
  by_cases h : j = i
  · subst h
    by_cases hl : j < l.length <;> simp [hl]
  · simp [h, Ne.symm h]

/-! ## Chains with each frame once -/

variable {c : List Holding} {f : Nat} {k : FrameKind}

/-- The frame `f` of a chain is found with its kind. -/
theorem find_frame (hc : (c.map (·.frame)).Nodup) {h : Holding} :
    c.find? (·.frame == f) = some h ↔ h ∈ c ∧ h.frame = f := by
  constructor
  · intro e
    exact ⟨List.mem_of_find?_eq_some e, by simpa using List.find?_some e⟩
  · rintro ⟨hm, rfl⟩
    induction c with
    | nil => cases hm
    | cons a c ih =>
      rw [List.map_cons, List.nodup_cons] at hc
      rcases List.mem_cons.mp hm with rfl | hm
      · simp
      · have hn : a.frame ≠ h.frame := fun e => hc.1 (List.mem_map.mpr ⟨h, hm, e.symm⟩)
        rw [List.find?_cons_of_neg (by simpa using hn)]
        exact ih hc.2 hm

/-- The kind of a frame of a chain is that with which the chain holds it. -/
theorem kindOf_eq_some {p : Pool} {i : Nat} (hc : ((p.chainAt i).map (·.frame)).Nodup) :
    p.kindOf i f = some k ↔ ⟨f, k⟩ ∈ p.chainAt i := by
  rw [Pool.kindOf, Option.map_eq_some_iff]
  constructor
  · rintro ⟨h, e, rfl⟩
    obtain ⟨hm, rfl⟩ := (find_frame hc).mp e
    exact hm
  · intro hm
    exact ⟨⟨f, k⟩, (find_frame hc).mpr ⟨hm, rfl⟩, rfl⟩

/-- The other frames of a chain that holds `f` between `a` and `b`. -/
private theorem others {a b : List Holding} (hc : ((a ++ ⟨f, k⟩ :: b).map (·.frame)).Nodup) :
    (∀ h ∈ a, h.frame ≠ f) ∧ ∀ h ∈ b, h.frame ≠ f := by
  rw [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at hc
  obtain ⟨-, ⟨hb, -⟩, ha⟩ := hc
  exact ⟨fun h hm => ha _ (List.mem_map.mpr ⟨h, hm, rfl⟩) _ List.mem_cons_self,
    fun h hm e => hb (List.mem_map.mpr ⟨h, hm, e⟩)⟩

/-- The chain without the frame `f`, which it holds between `a` and `b`. -/
theorem filter_frame {a b : List Holding} (hc : ((a ++ ⟨f, k⟩ :: b).map (·.frame)).Nodup) :
    (a ++ ⟨f, k⟩ :: b).filter (·.frame != f) = a ++ b := by
  obtain ⟨ha, hb⟩ := others hc
  rw [List.filter_append, List.filter_cons_of_neg (by simp),
    List.filter_eq_self.mpr (by simpa using ha), List.filter_eq_self.mpr (by simpa using hb)]

private theorem before_eq_none : ∀ {c : List Holding}, (∀ h ∈ c, h.frame ≠ f) → before f c = none
  | [], _ | [_], _ => rfl
  | h :: g :: rest, hf => by
    rw [before, ite_eq_right (hf g (by simp))]
    exact before_eq_none fun x hx => hf x (List.mem_cons_of_mem _ hx)

/-- The frame linked before `f`, which the chain holds after `a`: the last of `a`. -/
theorem before_eq {a b : List Holding} (hc : ((a ++ ⟨f, k⟩ :: b).map (·.frame)).Nodup) :
    before f (a ++ ⟨f, k⟩ :: b) = a.getLast?.map (·.frame) := by
  obtain ⟨ha, hb⟩ := others hc
  clear hc
  induction a with
  | nil =>
    cases b with
    | nil => rfl
    | cons g rest =>
      rw [List.nil_append, before, ite_eq_right (hb g List.mem_cons_self)]
      exact before_eq_none hb
  | cons h a ih =>
    have ih := ih fun x hx => ha x (List.mem_cons_of_mem _ hx)
    cases a with
    | nil => simp [before]
    | cons g rest =>
      rw [List.cons_append, List.cons_append, before, ite_eq_right (ha g (by simp)),
        List.getLast?_cons_cons]
      exact ih

private theorem after_cons {h : Holding} (hn : h.frame ≠ f) (l : List Holding) :
    after f (h :: l) = after f l := by
  cases l with
  | nil => rfl
  | cons g rest => rw [after, ite_eq_right hn]

/-- The frame linked after `f`, which the chain holds before `b`: the first of `b`. -/
theorem after_eq {a b : List Holding} (hc : ((a ++ ⟨f, k⟩ :: b).map (·.frame)).Nodup) :
    after f (a ++ ⟨f, k⟩ :: b) = b.head?.map (·.frame) := by
  have ha := (others hc).1
  clear hc
  induction a with
  | nil => cases b <;> simp [after]
  | cons h a ih =>
    rw [List.cons_append, after_cons (ha h List.mem_cons_self)]
    exact ih fun x hx => ha x (List.mem_cons_of_mem _ hx)

/-- No frame is linked after one that the chain does not hold. -/
theorem after_eq_none (hf : f ∉ c.map (·.frame)) : after f c = none := by
  induction c with
  | nil => rfl
  | cons h c ih =>
    rw [List.map_cons, List.mem_cons, not_or] at hf
    rw [after_cons (Ne.symm hf.1)]
    exact ih hf.2

/-- The frames from `f` on towards the head, for the frame `f` that the chain holds after `a`. -/
theorem framesFrom_eq {a b : List Holding} (hc : ((a ++ ⟨f, k⟩ :: b).map (·.frame)).Nodup)
    (n : Nat) : framesFrom (a ++ ⟨f, k⟩ :: b) f n = (f :: (a.map (·.frame)).reverse).take n := by
  induction n generalizing a b f k with
  | zero => rfl
  | succ n ih =>
    rw [framesFrom, before_eq hc, List.take_succ_cons]
    rcases List.eq_nil_or_concat a with rfl | ⟨a, h, rfl⟩
    · simp
    · rw [List.concat_eq_append] at hc ⊢
      have e : a ++ [h] ++ ⟨f, k⟩ :: b = a ++ ⟨h.frame, h.kind⟩ :: (⟨f, k⟩ :: b) := by simp
      rw [e] at hc ⊢
      simp only [List.getLast?_concat, Option.map_some, Option.elim_some, ih hc]
      simp

/-- The frames of the later pages of a commit are those from the frame linked before `f`. -/
theorem framesFrom_succ {n : Nat} (hn : (framesFrom c f (n + 2)).length = n + 2) :
    ∃ g, before f c = some g ∧ framesFrom c f (n + 2) = f :: framesFrom c g (n + 1) := by
  rw [framesFrom] at hn ⊢
  cases e : before f c with
  | none => simp [e] at hn
  | some g => exact ⟨g, rfl, rfl⟩

/-! ## The pool -/

/-- The takes of a commit: the first `n` frames of the stack, in their order, go to the head of the
chain, the last of them first. -/
theorem takeCommitted_eq {p : Pool} {i : Nat} : ∀ {n : Nat}, n ≤ p.stack.length →
    p.takeCommitted i n = { p with
      stack := p.stack.drop n
      chains := p.chains.modify i (((p.stack.take n).reverse.map (⟨·, .committed⟩)) ++ ·) } := by
  intro n
  induction n generalizing p with
  | zero =>
    intro _
    have e : p.chains.modify i (fun c => c) = p.chains := List.modify_id ..
    simp [Pool.takeCommitted, e]
  | succ n ih =>
    intro hn
    cases e : p.stack with
    | nil => simp [e] at hn
    | cons f rest =>
      have hr : n ≤ rest.length := by simpa [e] using hn
      have ht : p.take i .committed = some (f, { p with
          stack := rest, chains := p.chains.modify i (⟨f, .committed⟩ :: ·) }) := by
        rw [Pool.take, e]
      simp only [Pool.takeCommitted, ht]
      rw [ih hr]
      simp [List.modify_modify_eq, Function.comp_def]

/-- The chain of a slot after the return of a frame of slot `i`. -/
theorem chainAt_giveBack (p : Pool) (i f j : Nat) : (p.giveBack i f).chainAt j =
    if j = i then (p.chainAt i).filter (·.frame != f) else p.chainAt j := by
  rw [Pool.giveBack, Pool.chainAt, getD_modify]
  by_cases h : j = i
  · subst h
    by_cases hl : j < p.chains.length
    · simp [hl, Pool.chainAt]
    · simp [hl, Pool.chainAt]
  · simp [h, Pool.chainAt]

end Krepi.Proofs.Vm.PoolLemmas
