module

public import Krepi.Proofs.Lifecycle.FrameLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Lifecycle: the descent to the working process, the held space and the scan

What a step of a destruction finds before it writes.

- `descend_spec`: from a process, the descent ends. `Descended` says where: at the worker of the
  process, which the process before it on the path owns and has as its first child. `dying_descend`
  is the form for a target that `State.dying` accepts.
- `heldSpace_ok`, `loaded_false`: the address space before 6d, and that no CPU holds that of a
  process that is not alive.
- `scan_some`, `scan_none`: the scan by its interval. `scan_find`: the same as a search in the
  list of the slots that satisfy the predicate.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Lifecycle.DescentLemmas

open Krepi.Spec
open Krepi.Spec.Lifecycle
open Krepi.Spec.Objects (ObjectRef)
open Krepi.SpecProperties.Lifecycle (descendants descendantsFrom)
open Krepi.Proofs.Lifecycle.FrameLemmas

variable {s : State} {i : Nat}

/-! ## The target -/

/-- A target that is accepted: live and dying. -/
theorem dying_ok {p : ObjectRef} {t : Nat} (h : s.dying p = .ok t) :
    p.slot.toNat = t ∧ s.live p = true ∧ (s.recordAt t).state = .dying := by
  unfold State.dying State.resolve at h
  cases hr : s.table.resolve p .process with
  | error e => simp [hr, bind, Except.bind] at h
  | ok x =>
    by_cases hd : (s.recordAt p.slot.toNat).state = .dying
    · have e : p.slot.toNat = t := by
        simpa [hr, hd, bind, Except.bind, pure, Except.pure] using h
      subst e
      exact ⟨rfl, by simp only [State.live, hr, Waits.isOk], hd⟩
    · simp [hr, hd, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h

/-- A live and dying target is accepted. -/
theorem dying_eq {p : ObjectRef} (h : s.live p = true)
    (hd : (s.recordAt p.slot.toNat).state = .dying) : s.dying p = .ok p.slot.toNat := by
  unfold State.live at h
  unfold State.dying State.resolve
  cases hr : s.table.resolve p .process with
  | error e => simp [hr, Waits.isOk] at h
  | ok x => simp [hd, bind, Except.bind, pure, Except.pure]

/-! ## One step down -/

/-- The child that a descent takes is the first child of a process in phase 7. -/
theorem below_some {c : Nat} (h : s.below i = some c) :
    (s.recordAt i).state = .dying ∧ (s.recordAt i).progress = some .children ∧
      (s.recordAt i).firstChild = some c := by
  simp only [State.below] at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    exact ⟨hc.1, hc.2, h⟩
  · exact absurd h (by simp)

/-- A process with a progress is dying. -/
theorem dying_of_progress (hm : s.ReasonMatches) (ho : s.occupied .process i = true)
    {p : Progress} (hp : (s.recordAt i).progress = some p) : (s.recordAt i).state = .dying := by
  have h := hm i (occupied_lt ho) ho
  simp only [Record.matched, hp, Option.isSome_some, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.2

/-- That child is a process that its process owns, and one of its children. -/
theorem below_child (hw : s.WellFormed) (hl : s.ChildrenLinked)
    (ho : s.occupied .process i = true) {c : Nat} (hb : s.below i = some c) :
    c < s.table.capacity .process ∧
      s.ownerAt .process c = some (.process (s.processRef i)) ∧ c ∈ s.childrenAt i := by
  have hf := (below_some hb).2.2
  have hi := occupied_lt ho
  have hn : i < s.processes.length := Nat.lt_of_lt_of_eq hi hw.1.1.symm
  have hr : s.recordAt i ∈ s.processes := by
    simp only [State.recordAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn,
      Option.getD_some]
    exact List.getElem_mem hn
  have hs := hw.2.1 _ hr
  simp only [State.recordShaped, hf, Bool.and_eq_true, List.all_cons, Option.all_some,
    decide_eq_true_eq] at hs
  have hc : c < s.table.capacity .process := hs.2.1
  have hm : c ∈ s.childrenAt i := by
    obtain ⟨m, hm⟩ : ∃ m, s.table.capacity .process = m + 1 :=
      ⟨s.table.capacity .process - 1, by omega⟩
    rw [State.childrenAt, hf, hm]
    change c ∈ c :: s.siblingsFrom (s.recordAt c).nextSibling m
    exact List.mem_cons_self
  have hx := hl i hi ho
  simp only [State.linked, State.owns, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    beq_iff_eq] at hx
  obtain ⟨⟨⟨⟨⟨-, hx⟩, -⟩, -⟩, -⟩, -⟩ := hx
  have h := hx c hc
  rw [List.contains_iff_mem.2 hm] at h
  exact ⟨hc, beq_iff_eq.1 h.symm, hm⟩

private theorem worker_some {c : Nat} (hb : s.below i = some c) (n : Nat) :
    s.workerFrom (n + 1) i = s.workerFrom n c := by
  obtain ⟨-, hp, hf⟩ := below_some hb
  simp only [State.workerFrom, hp, hf]

private theorem worker_none (hm : s.ReasonMatches) (ho : s.occupied .process i = true)
    (hb : s.below i = none) (n : Nat) : s.workerFrom (n + 1) i = i := by
  cases hp : (s.recordAt i).progress with
  | none => simp only [State.workerFrom, hp]
  | some p =>
    cases p with
    | children =>
      cases hf : (s.recordAt i).firstChild with
      | none => simp only [State.workerFrom, hp, hf]
      | some c =>
        have h : s.below i = some c := by simp [State.below, dying_of_progress hm ho hp, hp, hf]
        rw [hb] at h
        exact absurd h (by simp)
    | _ => simp only [State.workerFrom, hp]

/-! ## The descent -/

/-- Where the descent from process slot `i` ends: at its worker, which is a process and has no
child to go on to. It is `i` itself when no process comes before it on the path, and otherwise
the first child of the one before it, which is in phase 7 (`below_some`) and its owner. -/
structure Descended (s : State) (i : Nat) (r : Reached) : Prop where
  worker : r.process = s.workerFrom (s.table.capacity .process) i
  lt : r.process < s.table.capacity .process
  occupied : s.occupied .process r.process = true
  below : s.below r.process = none
  top : r.above = none → r.process = i
  above : ∀ o, r.above = some o → s.occupied .process o = true ∧
    s.below o = some r.process ∧ s.ownerAt .process r.process = some (.process (s.processRef o))
  member : r.process ∈ i :: descendants s i

private theorem descend_aux (hw : s.WellFormed) (hm : s.ReasonMatches) (hl : s.ChildrenLinked)
    (ha : s.OwnersAcyclic) (n : Nat) : ∀ (i : Nat) (a : Option Nat),
    n ≤ s.table.capacity .process → s.occupied .process i = true →
      s.reachesKernel (s.table.capacity .process - n) i = false →
        ∃ r, s.descendFrom n i a = .ok r ∧ r.process = s.workerFrom n i ∧
          s.occupied .process r.process = true ∧ s.below r.process = none ∧
          (r = ⟨i, a⟩ ∨ ∃ o, r.above = some o ∧ s.occupied .process o = true ∧
            s.below o = some r.process) ∧
          r.process ∈ i :: descendantsFrom s n i := by
  induction n with
  | zero =>
    intro i a _ ho hk
    rw [Nat.sub_zero, ha.1 i (occupied_lt ho) ho] at hk
    exact absurd hk (by simp)
  | succ n ih =>
    intro i a hn ho hk
    cases hb : s.below i with
    | none =>
      refine ⟨⟨i, a⟩, ?_, (worker_none hm ho hb n).symm, ho, hb, .inl rfl, List.mem_cons_self⟩
      simp only [State.descendFrom, hb]
    | some c =>
      obtain ⟨-, hown, hmem⟩ := below_child hw hl ho hb
      have hi : (s.processRef i).slot.toNat = i := refAt_slot (occupied_lt ho)
      have hkc : s.reachesKernel (s.table.capacity .process - n) c = false := by
        rw [show s.table.capacity .process - n = s.table.capacity .process - (n + 1) + 1 by omega]
        simp only [State.reachesKernel, hown, hi, hk, Bool.and_false]
      obtain ⟨r, hr, hwk, hro, hrb, hra, hrm⟩ :=
        ih c (some i) (by omega) (occupied_iff.2 ⟨_, hown⟩) hkc
      refine ⟨r, ?_, hwk.trans (worker_some hb n).symm, hro, hrb, .inr ?_, ?_⟩
      · simp only [State.descendFrom, hb]
        exact hr
      · rcases hra with rfl | h
        · exact ⟨i, rfl, ho, hb⟩
        · exact h
      · change r.process ∈ i :: (s.childrenAt i).flatMap fun j => j :: descendantsFrom s n j
        exact List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨c, hmem, hrm⟩)

/-- From a process the descent ends, at its worker. -/
theorem descend_spec (hs : s.Holds) (ho : s.occupied .process i = true) :
    ∃ r, s.descend i = .ok r ∧ Descended s i r := by
  obtain ⟨hw, hm, -, hl, ha, -⟩ := hs
  obtain ⟨r, hr, hwk, hro, hrb, hra, hrm⟩ := descend_aux hw hm hl ha (s.table.capacity .process)
    i none (Nat.le_refl _) ho (by simp [State.reachesKernel])
  refine ⟨r, hr, hwk, occupied_lt hro, hro, hrb, ?_, ?_, hrm⟩
  · intro hn
    rcases hra with rfl | ⟨o, h, -⟩
    · rfl
    · rw [hn] at h
      exact absurd h (by simp)
  · intro o h
    rcases hra with rfl | ⟨o', h', ho', hb'⟩
    · exact absurd h (by simp)
    · obtain rfl : o' = o := Option.some.inj (h'.symm.trans h)
      exact ⟨ho', hb', (below_child hw hl ho' hb').2.1⟩

/-- What a given descent from a process has reached. -/
theorem descended (hs : s.Holds) (ho : s.occupied .process i = true) {r : Reached}
    (h : s.descend i = .ok r) : Descended s i r := by
  obtain ⟨r', h', hr⟩ := descend_spec hs ho
  obtain rfl : r' = r := Except.ok.inj (h'.symm.trans h)
  exact hr

/-- The worker of a process is the process or one of its descendants. -/
theorem worker_mem (hs : s.Holds) (ho : s.occupied .process i = true) :
    s.workerFrom (s.table.capacity .process) i ∈ i :: descendants s i := by
  obtain ⟨_, -, hr⟩ := descend_spec hs ho
  exact hr.worker ▸ hr.member

/-- The descent of a step succeeds, and reaches the worker of the target, which the kernel domain
does not own, and which is dying when no process comes before it on the path. -/
theorem dying_descend (hs : s.Holds) {p : ObjectRef} {t : Nat} (h : s.dying p = .ok t) :
    (∃ r, s.descend t = .ok r) ∧ ∀ r, s.descend t = .ok r → Descended s t r ∧
      r.process = s.workerOf p ∧ s.ownerAt .process r.process ≠ some .kernel ∧
      (r.above = none → (s.recordAt r.process).state = .dying) := by
  obtain ⟨rfl, hv, hd⟩ := dying_ok h
  have ho := (processRef_of_live hv).2.2
  obtain ⟨r, hr, -⟩ := descend_spec hs ho
  refine ⟨⟨r, hr⟩, fun r hr => ?_⟩
  have hx := descended hs ho hr
  refine ⟨hx, hx.worker, fun hk => ?_, fun ha => by rw [hx.top ha]; exact hd⟩
  have hra := hs.2.2.2.2.2.2.2.1 r.process hx.lt hk
  cases ha : r.above with
  | none =>
    rw [hx.top ha, hd] at hra
    exact absurd hra (by simp)
  | some o =>
    rw [(hx.above o ha).2.2] at hk
    exact absurd hk (by simp)

/-! ## The address space -/

/-- Before the end of 6d a process has its address space. -/
theorem heldSpace_ok (h : s.SpacesMatch) (ho : s.occupied .process i = true)
    (hs : (s.recordAt i).stage < 10) : ∃ x, s.heldSpace i = .ok x := by
  have h := h.1 i (occupied_lt ho)
  unfold State.spaceMatched at h
  unfold State.heldSpace
  cases hx : s.addressSpaces.getD i none with
  | none =>
    rw [hx] at h
    simp only [ho, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h
    omega
  | some x =>
    rw [hx] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨x, by simp only [h.1.2, beq_self_eq_true, ↓reduceIte]⟩

/-- The address space that a step finds: that of the slot, with its ASID held at its
generation. -/
theorem heldSpace_inv {x : AddressSpace} (h : s.heldSpace i = .ok x) :
    s.addressSpaces.getD i none = some x ∧ s.asids[x.asid - 1]? = some ⟨true, x.generation⟩ := by
  unfold State.heldSpace at h
  cases hx : s.addressSpaces.getD i none with
  | none =>
    rw [hx] at h
    exact absurd h (by simp)
  | some y =>
    rw [hx] at h
    by_cases hc : s.asids[y.asid - 1]? = some ⟨true, y.generation⟩
    · simp only [hc, beq_self_eq_true, ↓reduceIte, Except.ok.injEq] at h
      subst h
      exact ⟨rfl, hc⟩
    · have hf : (s.asids[y.asid - 1]? == some ⟨true, y.generation⟩) = false :=
        beq_false_of_ne hc
      simp only [hf, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h

/-- The current thread is not that of a process that is not alive, so the executing CPU does not
hold its address space. -/
theorem loaded_false (hw : s.WellFormed) (hr : s.ThreadsRemoved) {p : ObjectRef}
    (ha : s.alive p = false) : s.loaded p = false := by
  unfold State.loaded
  cases hd : s.dispatch with
  | none => rfl
  | some d =>
    refine Bool.eq_false_iff.2 fun h => ?_
    have hh : s.homeAt d.thread = some p := by simpa using h
    have h := hr d.thread (homeAt_lt hw hh) p (Option.mem_def.2 hh) ha
    simp [State.removed, State.isCurrent, hd] at h

/-! ## The scan -/

/-- The slot at which a scan stops: the first of its interval. -/
theorem scan_some {n c k : Nat} {f : Nat → Bool} : scan n c f = some k ↔
    c ≤ k ∧ k < n ∧ k < c + SCAN_BATCH ∧ f k = true ∧ ∀ j, c ≤ j → j < k → f j = false := by
  unfold scan
  rw [List.find?_range'_eq_some, List.mem_range'_1]
  constructor
  · rintro ⟨hf, ⟨h1, h2⟩, h3⟩
    exact ⟨h1, by omega, by omega, hf, fun j hj hk => by simpa using h3 j hj hk⟩
  · rintro ⟨h1, h2, h3, hf, h4⟩
    exact ⟨hf, ⟨h1, by omega⟩, fun j hj hk => by simpa using h4 j hj hk⟩

/-- A scan that finds nothing in its interval. -/
theorem scan_none {n c : Nat} {f : Nat → Bool} : scan n c f = none ↔
    ∀ j, c ≤ j → j < n → j < c + SCAN_BATCH → f j = false := by
  unfold scan
  rw [List.find?_range'_eq_none]
  exact ⟨fun h j h1 h2 h3 => by simpa using h j h1 (by omega),
    fun h j h1 h2 => by simpa using h j h1 (by omega) (by omega)⟩

/-- A scan as a search among the slots that satisfy the predicate, with the batch as a number. -/
theorem scan_find (n c : Nat) (f : Nat → Bool) :
    ((List.range n).filter f).find? (fun k => c ≤ k && k < c + 64) = scan n c f := by
  rw [List.find?_filter]
  cases h : scan n c f with
  | none =>
    rw [List.find?_range_eq_none]
    intro j hj
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Bool.and_eq_true, decide_eq_true_eq]
    rintro ⟨hf, h1, h2⟩
    exact absurd (hf.symm.trans (scan_none.1 h j h1 hj h2)) (by simp)
  | some k =>
    obtain ⟨h1, h2, h3, hf, h4⟩ := scan_some.1 h
    rw [List.find?_range_eq_some]
    refine ⟨?_, List.mem_range.2 h2, fun j hj => ?_⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hf, h1, h3⟩
    · simp only [Bool.not_eq_true', decide_eq_false_iff_not, Bool.and_eq_true, decide_eq_true_eq]
      rintro ⟨hfj, hj1, -⟩
      exact absurd (hfj.symm.trans (h4 j hj1 hj)) (by simp)

end Krepi.Proofs.Lifecycle.DescentLemmas
