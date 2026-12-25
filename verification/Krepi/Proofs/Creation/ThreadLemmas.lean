module

public import Krepi.Proofs.Creation.LinkLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Creation: lemmas about the threads and their processes

Lemmas about the fields of the thread slots that the invariant `State.ThreadsPaired`
reads, for any state of the component: a thread slot that names a process holds the one
thread of that process, which is live (`Paired.of_processOf`, `Paired.threadOf_iff`); a new
process and its thread are paired, and `threadOf` of every other process stays
(`Paired.entered`, `Paired.threadOf_new`, `Paired.threadOf_ne`); and the whole invariant
after such a step (`threadsPaired_of_entered`) and after a step that enters no process and
no thread (`threadsPaired_of_same`), with the write of a context (`Paired.setContext_free`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Creation.ThreadLemmas

open Krepi.Spec.Creation Krepi.Proofs.Creation.LinkLemmas
open Krepi.Spec.Context (Context)
open Krepi.Spec.Objects (ObjectRef Owner)

/-! ## Threads and their processes -/

/-- Every thread slot is paired, and each has its process: the first part of
`State.ThreadsPaired` with the number of the slots that `State.WellFormed` gives. -/
def Paired (c : Core) : Prop :=
  c.processOf.length = c.table.capacity .thread ∧
    ∀ i < c.processOf.length, c.threadPaired i = true

private theorem threadPaired_iff_of_live {c : Core} {i : Nat} {u : ObjectRef}
    (hu : c.objectAt .thread i = some u) : c.threadPaired i = true ↔
      ∃ p, c.processOf.getD i none = some p ∧ c.objectAt .process p.slot.toNat = some p ∧
        c.ownerAt .process p.slot.toNat = c.ownerAt .thread i ∧ c.threadOf p = some i := by
  unfold Core.threadPaired
  simp only [hu, Option.isSome_some, ite_true, Option.any_eq_true, Bool.and_eq_true, beq_iff_eq,
    and_assoc]

private theorem threadPaired_iff_of_free {c : Core} {i : Nat}
    (hu : c.objectAt .thread i = none) : c.threadPaired i = true ↔
      c.processOf.getD i none = none ∧ c.ready.getD i false = false ∧
        c.contexts.getD i none = none := by
  unfold Core.threadPaired
  simp [hu, and_assoc]

private theorem processOf_of_threadOf {c : Core} {p : ObjectRef} {j : Nat}
    (h : c.threadOf p = some j) : c.processOf.getD j none = some p := by
  obtain ⟨hj, hp, _⟩ := List.findIdx?_eq_some_iff_getElem.1 h
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] using hp

namespace Paired

variable {c : Core} {i j : Nat} {p : ObjectRef}

/-- A thread slot that names a process holds a thread, and the process is live, with the
owner of the thread, and names no other slot. -/
theorem of_processOf (h : Paired c) (hp : c.processOf.getD i none = some p) :
    (∃ u, c.objectAt .thread i = some u) ∧ c.objectAt .process p.slot.toNat = some p ∧
      c.ownerAt .process p.slot.toNat = c.ownerAt .thread i ∧ c.threadOf p = some i := by
  have hi : i < c.processOf.length := Nat.lt_of_not_le fun hn => by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hn] at hp
  rcases hu : c.objectAt .thread i with _ | u
  · exact absurd (hp.symm.trans ((threadPaired_iff_of_free hu).1 (h.2 i hi)).1) nofun
  · obtain ⟨p', h1, h2⟩ := (threadPaired_iff_of_live hu).1 (h.2 i hi)
    obtain rfl : p' = p := Option.some.inj (h1.symm.trans hp)
    exact ⟨⟨u, rfl⟩, h2⟩

/-- The thread of a process is the slot that names it. -/
theorem threadOf_iff (h : Paired c) : c.threadOf p = some j ↔ c.processOf.getD j none = some p :=
  ⟨processOf_of_threadOf, fun hp => (h.of_processOf hp).2.2.2⟩

/-- A live thread names its process. -/
theorem of_thread {u : ObjectRef} (h : Paired c) (hu : c.objectAt .thread i = some u) :
    ∃ p, c.processOf.getD i none = some p :=
  have hi := h.1.symm ▸ (slot_of_objectAt hu).2
  ((threadPaired_iff_of_live hu).1 (h.2 i hi)).imp fun _ h => h.1

/-- A slot without a thread names no process, is not ready and has no context. -/
theorem free (h : Paired c) (hi : i < c.processOf.length) (hu : c.objectAt .thread i = none) :
    c.processOf.getD i none = none ∧ c.ready.getD i false = false ∧
      c.contexts.getD i none = none :=
  (threadPaired_iff_of_free hu).1 (h.2 i hi)

/-- `setContext` writes the context of a live thread alone. -/
theorem setContext_free (h : Paired c) (x : Context)
    (hu : c.objectAt .thread i = none) :
    (c.setContext p x).contexts.getD i none = c.contexts.getD i none := by
  unfold Core.setContext
  rcases ht : c.threadOf p with _ | j
  · rfl
  · refine getD_set_ne ?_
    rintro rfl
    obtain ⟨u, hu'⟩ := (h.of_processOf (h.threadOf_iff.1 ht)).1
    simp [hu'] at hu

end Paired

/-- `setContext` changes the contexts alone. -/
theorem setContext_eq (c : Core) (p : ObjectRef) (x : Context) :
    c.setContext p x = { c with contexts := (c.setContext p x).contexts } := by
  unfold Core.setContext
  split <;> rfl

private theorem dispatch_all {d d' : Option Dispatch} {f g : Nat → Option ObjectRef}
    (hd : d'.map (fun d => (d.thread, d.owner)) = d.map fun d => (d.thread, d.owner))
    (hfg : ∀ r : ObjectRef, f r.slot.toNat = some r → g r.slot.toNat = some r)
    (h : d.all (fun d => f d.thread.slot.toNat == some d.thread &&
      f d.owner.slot.toNat == some d.owner) = true) :
    d'.all (fun d => g d.thread.slot.toNat == some d.thread &&
      g d.owner.slot.toNat == some d.owner) = true := by
  rcases d' with _ | d'
  · rfl
  rcases d with _ | d
  · cases hd
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hd
  simp only [Option.all_some, Bool.and_eq_true, beq_iff_eq] at h ⊢
  rw [hd.1, hd.2]
  exact ⟨hfg _ h.1, hfg _ h.2⟩

/-- A step that keeps the processes and the threads, their pairs, the ready threads, the
contexts of the slots without a thread, and the thread and the owner of the dispatch keeps
the threads paired. -/
theorem threadsPaired_of_same {s s' : State} (h : SameObjects s.core s'.core)
    (hl : s'.core.links.length = s.core.links.length)
    (hp : s'.core.processOf = s.core.processOf) (hr : s'.core.ready = s.core.ready)
    (hx : ∀ i, s.core.objectAt .thread i = none →
      s'.core.contexts.getD i none = s.core.contexts.getD i none)
    (hd : s'.core.dispatch.map (fun d => (d.thread, d.owner)) =
      s.core.dispatch.map fun d => (d.thread, d.owner)) (hs : s.ThreadsPaired) :
    s'.ThreadsPaired := by
  have ht : ∀ q, s'.core.threadOf q = s.core.threadOf q := fun q => by
    rw [Core.threadOf, hp, Core.threadOf]
  refine ⟨fun i hi => ?_, fun i hi => ?_, ?_⟩
  · have := hs.1 i (hp ▸ hi)
    rcases hu : s.core.objectAt .thread i with _ | u
    · rw [threadPaired_iff_of_free hu] at this
      rwa [threadPaired_iff_of_free ((h.thread i).1.trans hu), hp, hr, hx i hu]
    · rw [threadPaired_iff_of_live hu] at this
      rw [threadPaired_iff_of_live ((h.thread i).1.trans hu)]
      simpa only [hp, fun i => (h.process i).1, fun i => (h.process i).2, (h.thread i).2, ht]
        using this
  · simpa only [fun i => (h.process i).1, ht] using hs.2.1 i (hl ▸ hi)
  · exact dispatch_all hd (fun r hr => (h.thread _).1.trans hr) hs.2.2

/-! ## The threads after a new process -/

private theorem findIdx?_set {α : Type} (f : α → Bool) (a : α) : ∀ (l : List α) (i : Nat),
    (∀ x, l[i]? = some x → f x = f a) → (l.set i a).findIdx? f = l.findIdx? f
  | [], _, _ => rfl
  | x :: l, 0, h => by simp [List.findIdx?_cons, h x rfl]
  | x :: l, i + 1, h => by
    simp [List.findIdx?_cons, findIdx?_set f a l i (by simpa using h)]

namespace Paired

variable {c c' : Core} {p t : ObjectRef} {o : Owner}

private theorem slot_lt (hc : Paired c) (h : Entered c c' p t o) :
    t.slot.toNat < c.processOf.length := by
  rw [hc.1, ← h.capacity]
  exact (slot_of_objectAt h.thread.new).2

/-- The thread of the new process is the new thread. -/
theorem threadOf_new (hc : Paired c) (h : Entered c c' p t o) :
    c'.threadOf p = some t.slot.toNat := by
  have hl := hc.slot_lt h
  rw [Core.threadOf, h.processOf, List.findIdx?_eq_some_iff_getElem]
  refine ⟨by simpa using hl, by simp, fun j hj => ?_⟩
  rw [List.getElem_set_ne (Nat.ne_of_gt hj)]
  intro hp
  have hj' : c.processOf.getD j none = some p := by
    have hjl : j < c.processOf.length := Nat.lt_trans hj hl
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjl] using hp
  exact absurd (h.process.free.symm.trans (hc.of_processOf hj').2.1) nofun

/-- The thread of every other reference of a process is as before. -/
theorem threadOf_ne (hc : Paired c) (h : Entered c c' p t o) {q : ObjectRef} (hq : q ≠ p) :
    c'.threadOf q = c.threadOf q := by
  rw [Core.threadOf, h.processOf]
  refine findIdx?_set _ _ _ _ fun x hx => ?_
  have h0 := (hc.free (hc.slot_lt h) h.thread.free).1
  obtain rfl : x = none := by simpa [List.getD_eq_getElem?_getD, hx] using h0
  simp [Ne.symm hq]

/-- The new thread has no saved context yet. -/
theorem context_new (hc : Paired c) (h : Entered c c' p t o) :
    c'.contexts.getD t.slot.toNat none = none := by
  rw [h.contexts]
  exact (hc.free (hc.slot_lt h) h.thread.free).2.2

/-- **The threads after a new process.** With a new process and its thread, every thread
slot is paired. -/
theorem entered (hc : Paired c) (h : Entered c c' p t o) : Paired c' := by
  refine ⟨by simp [h.processOf, h.capacity, hc.1], fun i hi => ?_⟩
  have hi' : i < c.processOf.length := by simpa [h.processOf] using hi
  by_cases hit : i = t.slot.toNat
  · subst hit
    exact (threadPaired_iff_of_live h.thread.new).2 ⟨p,
      by simp [h.processOf, List.getD_eq_getElem?_getD, hi'], h.process.new,
      h.process.owner.trans h.thread.owner.symm, hc.threadOf_new h⟩
  · obtain ⟨h1, h2⟩ := h.thread.kept i hit
    rcases hu : c.objectAt .thread i with _ | u
    · rw [threadPaired_iff_of_free (h1.trans hu), h.processOf, h.ready, h.contexts,
        getD_set_ne hit, getD_set_ne hit]
      exact hc.free hi' hu
    · obtain ⟨q, hq⟩ := hc.of_thread hu
      obtain ⟨_, hq1, hq2, hq3⟩ := hc.of_processOf hq
      obtain ⟨_, hqp, hq4, hq5⟩ := h.process.live hq1
      exact (threadPaired_iff_of_live (h1.trans hu)).2 ⟨q,
        by rw [h.processOf, getD_set_ne hit, hq], hq4, by rw [hq5, h2, hq2],
        by rw [hc.threadOf_ne h hqp, hq3]⟩

end Paired

/-- **`State.ThreadsPaired` after a new process**, by a step that keeps the thread and the
owner of the dispatch. -/
theorem threadsPaired_of_entered {s s' : State} {p t : ObjectRef} {o : Owner}
    (h : Entered s.core s'.core p t o)
    (hw : s.core.processOf.length = s.core.table.capacity .thread)
    (hl : s'.core.links.length = s.core.links.length)
    (hd : s'.core.dispatch.map (fun d => (d.thread, d.owner)) =
      s.core.dispatch.map fun d => (d.thread, d.owner)) (hs : s.ThreadsPaired) :
    s'.ThreadsPaired := by
  have hc : Paired s.core := ⟨hw, hs.1⟩
  refine ⟨(hc.entered h).2, fun i hi => ?_, ?_⟩
  · by_cases hip : i = p.slot.toNat
    · subst hip
      simp [h.process.new, hc.threadOf_new h]
    · have := hs.2.1 i (hl ▸ hi)
      rw [(h.process.kept i hip).1]
      rcases hq : s.core.objectAt .process i with _ | q
      · rfl
      · rw [hq] at this
        simpa [hc.threadOf_ne h (h.process.live hq).2.1] using this
  · exact dispatch_all hd (fun r hr => (h.thread.live hr).2.2.1) hs.2.2

end Krepi.Proofs.Creation.ThreadLemmas
