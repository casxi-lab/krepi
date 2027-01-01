module

public import Krepi.Proofs.Lifecycle.FrameLemmas
public import Krepi.Proofs.Lifecycle.OwnerLemmas
import Krepi.Proofs.Lifecycle.LayerLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Lifecycle: the measure of a destruction

`stepsLeft` counts the steps that the destruction of a process still takes. This module says when it
falls, and bounds it.

- `ownSteps_eq`: the steps of one process as `scanSteps`, which reads its record and the capacities
  alone, and the work on its objects. The endpoints of the phases 2 and 3 are one sum, over those
  that are `due`, since a step of another component can move an endpoint from one phase to the
  other.
- `Falls s s' j`: no term of the process of slot `j` grows. Then `ownSteps` does not grow
  (`Falls.le`), and is smaller when one term is (`Falls.lt`). `falls_of_fades` reads it off `Fades`.
- `stepsLeft_acts` and `stepsLeft_reap`: the sum over the descendants falls with a step on one of
  them, and with the reap of one of them.
- `stepsLeft_bound`: the steps left are at most those of the formula of the contract.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Lifecycle.MeasureLemmas

open Krepi.Spec
open Krepi.Spec.Lifecycle
open Krepi.SpecProperties.Lifecycle
open Krepi.Proofs.Lifecycle.RelationLemmas Krepi.Proofs.Lifecycle.FrameLemmas
open Krepi.Proofs.Lifecycle.LayerLemmas Krepi.Proofs.Lifecycle.OwnerLemmas

variable {s s' : State} {i j k w : Nat} {r r' : Record}

/-! ## Sums -/

/-- A sum of terms that do not grow does not grow, and is smaller when one of them is. -/
theorem sum_map_le {f g : Nat → Nat} : ∀ {l : List Nat}, (∀ x ∈ l, f x ≤ g x) →
    (l.map f).sum ≤ (l.map g).sum ∧ ∀ a ∈ l, f a < g a → (l.map f).sum < (l.map g).sum
  | [], _ => ⟨Nat.le_refl _, nofun⟩
  | b :: l, h => by
    have ih := sum_map_le (l := l) fun x hx => h x (List.mem_cons_of_mem b hx)
    have hb := h b List.mem_cons_self
    simp only [List.map_cons, List.sum_cons]
    refine ⟨by omega, fun a ha hlt => ?_⟩
    rcases List.mem_cons.1 ha with rfl | ha
    · omega
    · have := ih.2 a ha hlt; omega

/-- A sum over the members with `p` is one over all of them, with 0 for the others. -/
theorem sum_filter (p : Nat → Bool) (f : Nat → Nat) : ∀ l : List Nat,
    ((l.filter p).map f).sum = (l.map fun x => if p x = true then f x else 0).sum
  | [] => rfl
  | x :: l => by
    rw [List.filter_cons, List.map_cons, List.sum_cons, ← sum_filter p f l]
    split
    · rw [List.map_cons, List.sum_cons]
    · rw [Nat.zero_add]

/-- A count as a sum. -/
theorem countP_sum (p : Nat → Bool) : ∀ l : List Nat,
    l.countP p = (l.map fun x => if p x = true then 1 else 0).sum
  | [] => rfl
  | x :: l => by rw [List.countP_cons, countP_sum p l, List.map_cons, List.sum_cons, Nat.add_comm]

/-- A count of fewer members is no larger, and smaller when one member is not counted any more. -/
theorem countP_le {p q : Nat → Bool} {l : List Nat} (h : ∀ x ∈ l, p x = true → q x = true) :
    l.countP p ≤ l.countP q ∧ ∀ a ∈ l, q a = true → p a = false → l.countP p < l.countP q := by
  rw [countP_sum, countP_sum]
  have key := sum_map_le (l := l) (f := fun x => if p x = true then 1 else 0)
    (g := fun x => if q x = true then 1 else 0) fun x hx => by
      have := h x hx
      cases hp : p x <;> simp_all
  exact ⟨key.1, fun a ha h1 h2 => key.2 a ha (by simp [h1, h2])⟩

private theorem sum_add (f g : Nat → Nat) : ∀ l : List Nat,
    (l.map f).sum + (l.map g).sum = (l.map fun x => f x + g x).sum
  | [] => rfl
  | x :: l => by
    have := sum_add f g l
    simp only [List.map_cons, List.sum_cons]; omega

private theorem sum_le_length {f : Nat → Nat} {b : Nat} (h : ∀ x, f x ≤ b) : ∀ l : List Nat,
    (l.map f).sum ≤ l.length * b
  | [] => by simp
  | x :: l => by
    have := sum_le_length h l
    have := h x
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]; omega

/-! ## The steps of one process -/

/-- Whether the thread of slot `t` waits in a call or a receive on the endpoint of slot `k`. -/
def waitsAt (s : State) (k t : Nat) : Bool :=
  inCall (s.ipc.waitAt t).kind && (s.ipc.waitAt t).source == s.refAt .endpoint k

/-- `waitersAt` counts these threads. -/
theorem waitersAt_eq (s : State) (k : Nat) :
    waitersAt s k = (List.range (s.table.capacity .thread)).countP (waitsAt s k) := by
  unfold waitersAt
  congr 1
  funext t
  unfold waitsAt
  cases (s.ipc.waitAt t).kind <;> rfl

/-- Whether slot `k` holds an endpoint that another process than that of slot `i` owns, and that
binds the thread of this one: what `boundEndpoints` lists. -/
def bindsFor (s : State) (i k : Nat) : Bool :=
  s.occupied .endpoint k && !s.owns (s.processRef i) .endpoint k &&
    (s.threadOf (s.processRef i)).any fun t => (s.ipc.endpointAt k).bound == s.threadRef t

/-- Whether the destruction of the process of slot `i`, whose record is `r`, has still to drain the
endpoint of slot `k`: in phase 2 when the process owns it, and else in phase 3. -/
def due (s : State) (i : Nat) (r : Record) (k : Nat) : Bool :=
  s.owns (s.processRef i) .endpoint k && !r.passed 2 k || bindsFor s i k && !r.passed 3 k

/-- The steps of a destruction that its record and the capacities decide: those of the phases 0 and
1, those of the phases 2 to 4 that find nothing, those of phase 5 that go on in the table, one for
each sub-step of phase 6, and the last one. -/
def scanSteps (s : State) (r : Record) : Nat :=
  (if r.stage = 0 then 1 else 0) + (if r.stage ≤ 1 then 1 else 0) +
    scansLeft r 2 64 (s.table.capacity .endpoint) + scansLeft r 3 64 (s.table.capacity .endpoint) +
    scansLeft r 4 64 (s.table.capacity .notification) + scansLeft r 5 4 s.caps.state.slots +
    (if (r.stage ≤ 6 && r.progress != some (.asid true)) = true then 1 else 0) +
    (if (r.stage ≤ 7 && r.progress != some (.tables true)) = true then 1 else 0) +
    (if r.stage ≤ 8 then 1 else 0) + (if r.stage ≤ 9 then 1 else 0) + 1

private theorem ends_eq (s : State) (i : Nat) (r : Record) :
    (((ownEndpoints s i).filter (!r.passed 2 ·)).map (waitersAt s · + 1)).sum +
      (((boundEndpoints s i).filter (!r.passed 3 ·)).map (waitersAt s · + 1)).sum =
    ((List.range (s.table.capacity .endpoint)).map fun k =>
      if due s i r k = true then waitersAt s k + 1 else 0).sum := by
  unfold ownEndpoints boundEndpoints
  rw [List.filter_filter, List.filter_filter, sum_filter, sum_filter, sum_add]
  congr 2
  funext k
  unfold due bindsFor
  cases s.owns (s.processRef i) .endpoint k <;> cases r.passed 2 k <;> cases r.passed 3 k <;>
    cases s.occupied .endpoint k <;>
    cases (s.threadOf (s.processRef i)).any fun t => (s.ipc.endpointAt k).bound == s.threadRef t <;>
    simp

/-- **The steps of one process**, with the endpoints that are still due in one sum. -/
theorem ownSteps_eq (s : State) (i : Nat) :
    ownSteps s i = if (s.recordAt i).stage = 11 then 0 else
      scanSteps s (s.recordAt i) + ((List.range (s.table.capacity .endpoint)).map fun k =>
        if due s i (s.recordAt i) k = true then waitersAt s k + 1 else 0).sum +
      (List.range (s.table.capacity .notification)).countP (fun k =>
        !(s.recordAt i).passed 4 k && s.owns (s.processRef i) .notification k) +
      (if (s.recordAt i).stage ≤ 5 then pendingSteps s i else 0) +
      if (s.recordAt i).stage ≤ 8 then batches 64 (s.pool.chainAt i).length else 0 := by
  have h1 := ends_eq s i (s.recordAt i)
  have h2 : ((ownNotifications s i).filter (!(s.recordAt i).passed 4 ·)).length =
      (List.range (s.table.capacity .notification)).countP (fun k =>
        !(s.recordAt i).passed 4 k && s.owns (s.processRef i) .notification k) := by
    unfold ownNotifications
    rw [List.filter_filter, List.countP_eq_length_filter]
  unfold ownSteps scanSteps
  simp only [decide_eq_true_eq]
  split
  · rfl
  · rw [← h1, ← h2]
    by_cases h8 : (s.recordAt i).stage ≤ 8 <;> simp only [h8, ↓reduceIte] <;> omega

/-! ## When the steps of a process fall -/

/-- The record `r'` is not before `r` in a destruction. -/
structure Ahead (s : State) (r r' : Record) : Prop where
  stage : r.stage ≤ r'.stage
  steps : scanSteps s r' ≤ scanSteps s r
  passed : ∀ n k, r.passed n k = true → r'.passed n k = true

/-- A record is not before itself. -/
theorem Ahead.refl (s : State) (r : Record) : Ahead s r r :=
  ⟨Nat.le_refl _, Nat.le_refl _, fun _ _ => id⟩

/-- No term of the steps of the process of slot `j` grows from `s` to `s'`. -/
structure Falls (s s' : State) (j : Nat) : Prop where
  caps : s'.table.caps = s.table.caps
  ahead : Ahead s (s.recordAt j) (s'.recordAt j)
  endpoints : ∀ k < s.table.capacity .endpoint, due s' j (s'.recordAt j) k = true →
    due s j (s.recordAt j) k = true ∧ waitersAt s' k ≤ waitersAt s k
  notifications : ∀ k < s.table.capacity .notification,
    s'.owns (s'.processRef j) .notification k = true →
      s.owns (s.processRef j) .notification k = true
  pending : pendingSteps s' j ≤ pendingSteps s j
  chain : (s'.pool.chainAt j).length ≤ (s.pool.chainAt j).length

/-- The process of slot `j` is dead in `s'`, or one term of its steps is smaller: one that its
record decides, that of an endpoint or a notification, the pending revocations or its frames. -/
def Drops (s s' : State) (j : Nat) : Prop :=
  (s'.recordAt j).stage = 11 ∨ scanSteps s (s'.recordAt j) < scanSteps s (s.recordAt j) ∨
    (∃ k < s.table.capacity .endpoint, due s j (s.recordAt j) k = true ∧
      (due s' j (s'.recordAt j) k = true → waitersAt s' k < waitersAt s k)) ∨
    (∃ k < s.table.capacity .notification, s.owns (s.processRef j) .notification k = true ∧
      (s.recordAt j).passed 4 k = false ∧ (s'.recordAt j).passed 4 k = true) ∨
    ((s'.recordAt j).stage ≤ 5 ∧ pendingSteps s' j < pendingSteps s j) ∨
    ((s'.recordAt j).stage ≤ 8 ∧
      batches 64 (s'.pool.chainAt j).length < batches 64 (s.pool.chainAt j).length)

private theorem stage_le (r : Record) : r.stage ≤ 11 := by
  unfold Record.stage
  split
  · exact Nat.zero_le _
  · cases r.progress with
    | none => exact Nat.zero_le _
    | some p => cases p <;> simp [Progress.stage]
  · exact Nat.le_refl _

private theorem falls_both (h : Falls s s' j) : ownSteps s' j ≤ ownSteps s j ∧
    ((s.recordAt j).stage ≠ 11 → Drops s s' j → ownSteps s' j < ownSteps s j) := by
  have hc : ∀ q, s'.table.capacity q = s.table.capacity q := fun q =>
    congrArg (fun c : Objects.Capacities => c.capacity q) h.caps
  have hs : scanSteps s' (s'.recordAt j) = scanSteps s (s'.recordAt j) := by
    unfold scanSteps
    rw [hc, hc, show s'.caps.state.slots = s.caps.state.slots from
      congrArg (fun c : Objects.Capacities => c.record.capabilitySlots.toNat) h.caps]
  obtain ⟨e1, e2⟩ := sum_map_le (l := List.range (s.table.capacity .endpoint))
    (f := fun k => if due s' j (s'.recordAt j) k = true then waitersAt s' k + 1 else 0)
    (g := fun k => if due s j (s.recordAt j) k = true then waitersAt s k + 1 else 0) fun k hk => by
      have := h.endpoints k (List.mem_range.1 hk)
      by_cases hd : due s' j (s'.recordAt j) k = true
      · simp only [hd, (this hd).1, ↓reduceIte]; exact Nat.succ_le_succ (this hd).2
      · simp only [hd, Bool.false_eq_true, ↓reduceIte]; exact Nat.zero_le _
  obtain ⟨n1, n2⟩ := countP_le (l := List.range (s.table.capacity .notification))
    (p := fun k => !(s'.recordAt j).passed 4 k && s'.owns (s'.processRef j) .notification k)
    (q := fun k => !(s.recordAt j).passed 4 k && s.owns (s.processRef j) .notification k)
    fun k hk hp => by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp ⊢
      exact ⟨Bool.eq_false_iff.2 fun e => absurd (hp.1.symm.trans (h.ahead.passed 4 k e)) (by simp),
        h.notifications k (List.mem_range.1 hk) hp.2⟩
  have c1 : batches 64 (s'.pool.chainAt j).length ≤ batches 64 (s.pool.chainAt j).length := by
    have := h.chain
    unfold batches; omega
  have g1 := h.ahead.stage
  have g2 := stage_le (s'.recordAt j)
  have g3 := h.ahead.steps
  have g4 := h.pending
  have g5 : 1 ≤ scanSteps s (s.recordAt j) := Nat.le_add_left ..
  rw [ownSteps_eq, ownSteps_eq, hs, hc, hc]
  by_cases h1 : (s'.recordAt j).stage = 11
  · rw [ite_eq_left h1]
    exact ⟨Nat.zero_le _, fun h2 _ => by rw [ite_eq_right h2]; omega⟩
  · have h2 : (s.recordAt j).stage ≠ 11 := by omega
    rw [ite_eq_right h1, ite_eq_right h2]
    have p1 : (if (s'.recordAt j).stage ≤ 5 then pendingSteps s' j else 0) ≤
        if (s.recordAt j).stage ≤ 5 then pendingSteps s j else 0 := by
      split <;> split <;> omega
    have p2 : (if (s'.recordAt j).stage ≤ 8 then batches 64 (s'.pool.chainAt j).length else 0) ≤
        if (s.recordAt j).stage ≤ 8 then batches 64 (s.pool.chainAt j).length else 0 := by
      split <;> split <;> omega
    refine ⟨by omega, fun _ d => ?_⟩
    rcases d with d | d | ⟨k, hk, d1, d2⟩ | ⟨k, hk, d1, d2, d3⟩ | ⟨d1, d2⟩ | ⟨d1, d2⟩
    · exact absurd d h1
    · omega
    · have := e2 k (List.mem_range.2 hk) (by
        by_cases hd : due s' j (s'.recordAt j) k = true
        · simp only [hd, d1, ↓reduceIte]; exact Nat.succ_lt_succ (d2 hd)
        · simp only [hd, d1, Bool.false_eq_true, ↓reduceIte]; exact Nat.succ_pos _)
      omega
    · have := n2 k (List.mem_range.2 hk) (by simp [d1, d2]) (by simp [d3])
      omega
    · rw [ite_eq_left d1, ite_eq_left (Nat.le_trans g1 d1)] at p1 ⊢
      omega
    · rw [ite_eq_left d1, ite_eq_left (Nat.le_trans g1 d1)] at p2 ⊢
      omega

/-- The steps of a process of which no term grows do not grow. -/
theorem Falls.le (h : Falls s s' j) : ownSteps s' j ≤ ownSteps s j := (falls_both h).1

/-- **The steps of a process fall** when no term grows, one is smaller and it is not dead. -/
theorem Falls.lt (h : Falls s s' j) (hr : (s.recordAt j).stage ≠ 11) (hd : Drops s s' j) :
    ownSteps s' j < ownSteps s j := (falls_both h).2 hr hd

/-! ## What `Fades` gives -/

/-- The waits on an endpoint that is still there only end, and there are fewer when one has. -/
theorem waitersAt_fades (h : Fades s s') (ho : s'.occupied .endpoint k = true) :
    waitersAt s' k ≤ waitersAt s k ∧ ∀ t < s.table.capacity .thread, waitsAt s k t = true →
      (s'.ipc.waitAt t).kind = .none → waitersAt s' k < waitersAt s k := by
  rw [waitersAt_eq, waitersAt_eq, congrFun (SameRoles.reads h.roles).1 .thread]
  obtain ⟨h1, h2⟩ := countP_le (l := List.range (s.table.capacity .thread)) (p := waitsAt s' k)
    (q := waitsAt s k) fun t _ ht => by
      unfold waitsAt at ht ⊢
      rw [Bool.and_eq_true] at ht
      obtain ⟨g1, g2⟩ := h.through t ht.1
      rw [← g1, ← g2, ← (h.bound k ho).2.1, ht.1, ht.2]
      rfl
  exact ⟨h1, fun t ht g e => h2 t (List.mem_range.2 ht) g (by unfold waitsAt; rw [e]; rfl)⟩

/-- What a process has still to drain after a step that fades, it had to drain before: the same
endpoint, owned or bound as it was. -/
theorem due_fades (h : Fades s s')
    (hp : ∀ n k, r.passed n k = true → r'.passed n k = true) (hd : due s' j r' k = true) :
    s'.occupied .endpoint k = true ∧ s.owns (s.processRef j) .endpoint k =
      s'.owns (s'.processRef j) .endpoint k ∧ due s j r k = true := by
  obtain ⟨-, -, ht, -, hr, hx, -⟩ := SameRoles.reads h.roles
  have np : ∀ n, r'.passed n k = false → r.passed n k = false := fun n e =>
    Bool.eq_false_iff.2 fun g => absurd (e.symm.trans (hp n k g)) (by simp)
  have ho : s'.occupied .endpoint k = true := by
    unfold due bindsFor at hd
    cases hw : s'.owns (s'.processRef j) .endpoint k with
    | true => exact congrArg Option.isSome (beq_iff_eq.1 hw)
    | false => simp only [hw, Bool.false_and, Bool.false_or, Bool.and_eq_true] at hd; exact hd.1.1.1
  obtain ⟨o, hk⟩ := occupied_iff.1 ho
  have he : s.ownerAt .endpoint k = s'.ownerAt .endpoint k := (h.owners _ k o hk).trans hk.symm
  have hw : s.owns (s.processRef j) .endpoint k = s'.owns (s'.processRef j) .endpoint k := by
    unfold State.owns; rw [he, hr]
  refine ⟨ho, hw, ?_⟩
  unfold due bindsFor at hd ⊢
  rw [(h.bound k ho).1, hw, ← hr, ← ht, ← hx, ← (h.bound k ho).2.2]
  rw [ho] at hd
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hd ⊢
  exact hd.imp (.imp_right (np 2)) (.imp_right (np 3))

/-- **After a step that fades no term of a process grows**, when its record goes on and neither its
pending revocations nor its frames become more. -/
theorem falls_of_fades (h : Fades s s') (ha : Ahead s (s.recordAt j) (s'.recordAt j))
    (hp : pendingSteps s' j ≤ pendingSteps s j)
    (hc : (s'.pool.chainAt j).length ≤ (s.pool.chainAt j).length) : Falls s s' j where
  caps := h.roles.caps
  ahead := ha
  endpoints k _ hd := by
    obtain ⟨h1, -, h2⟩ := due_fades h ha.passed hd
    exact ⟨h2, (waitersAt_fades h h1).1⟩
  notifications k _ hk := by
    unfold State.owns at hk ⊢
    rw [← congrFun (SameRoles.reads h.roles).2.2.2.2.1 j]
    exact beq_iff_eq.2 (h.owners _ k _ (beq_iff_eq.1 hk))
  pending := hp
  chain := hc

/-! ## The sum over the descendants -/

private theorem stepsLeft_eq (s : State) (i : Nat) :
    stepsLeft s i + 1 = ((i :: descendants s i).map (ownSteps s · + 1)).sum := by
  unfold stepsLeft
  rw [List.map_cons, List.sum_cons]; omega

/-- The steps left do not grow with the same descendants, none of which takes more, and fall when
one of them, or the process itself, takes fewer. -/
theorem stepsLeft_le (hd : descendants s' i = descendants s i)
    (h : ∀ j ∈ i :: descendants s i, ownSteps s' j ≤ ownSteps s j) :
    stepsLeft s' i ≤ stepsLeft s i ∧ ∀ w ∈ i :: descendants s i, ownSteps s' w < ownSteps s w →
      stepsLeft s' i < stepsLeft s i := by
  have e1 := stepsLeft_eq s i
  have e2 := stepsLeft_eq s' i
  rw [hd] at e2
  obtain ⟨h1, h2⟩ := sum_map_le (f := (ownSteps s' · + 1)) (g := (ownSteps s · + 1))
    fun j hj => Nat.succ_le_succ (h j hj)
  exact ⟨by omega, fun w hw hlt => by have := h2 w hw (Nat.succ_lt_succ hlt); omega⟩

/-- **The steps left fall with a step on the process of slot `w`**, one of the descendants or the
process itself, that fades and after which that process takes fewer. -/
theorem stepsLeft_acts (h : Acts s s' w) (hf : Fades s s')
    (hp : ∀ j, pendingSteps s' j ≤ pendingSteps s j)
    (hc : ∀ j, (s'.pool.chainAt j).length ≤ (s.pool.chainAt j).length)
    (hw : w ∈ i :: descendants s i) (hlt : ownSteps s' w < ownSteps s w) :
    stepsLeft s' i < stepsLeft s i := by
  refine (stepsLeft_le (descendants_congr (congrFun (SameRoles.reads h.roles).1 _)
    (congrFun (childrenAt_congr h.roles.caps fun j => ?_)) i) fun j _ => ?_).2 w hw hlt
  · obtain ⟨h1, -, -, h2⟩ := Acts.linksAt h j
    exact ⟨h1, h2⟩
  · by_cases e : j = w
    · rw [e]; exact Nat.le_of_lt hlt
    · exact (falls_of_fades hf (h.records j e ▸ Ahead.refl _ _) (hp j) (hc j)).le

/-- **The steps left fall with the reap of a descendant**, when no other one takes more. -/
theorem stepsLeft_reap (hd : descendants s' i = (descendants s i).filter (· ≠ w))
    (hw : w ∈ descendants s i) (hi : ownSteps s' i ≤ ownSteps s i)
    (h : ∀ j ∈ descendants s i, j ≠ w → ownSteps s' j ≤ ownSteps s j) :
    stepsLeft s' i < stepsLeft s i := by
  unfold stepsLeft
  rw [hd, sum_filter]
  have := (sum_map_le (l := descendants s i)
    (f := fun j => if decide (j ≠ w) = true then ownSteps s' j + 1 else 0)
    (g := (ownSteps s · + 1)) fun j hj => by
      by_cases e : j = w
      · simp [e]
      · simpa [e] using h j hj e).2 w hw (by simp)
  omega

/-! ## The bound -/

private theorem scansLeft_le {n : Nat} {cap : Nat} (h : 1 ≤ cap) :
    scansLeft r n 64 cap ≤ batches 64 cap ∧ scansLeft r n 4 cap ≤ batches 4 cap := by
  unfold scansLeft batches
  constructor <;> split <;> omega

private theorem ends_le (s : State) (p : Nat → Bool) (l : List Nat) :
    ((l.filter p).map (waitersAt s · + 1)).sum ≤ l.length * (s.table.capacity .thread + 1) := by
  refine Nat.le_trans (sum_le_length (b := s.table.capacity .thread + 1) (fun k => ?_) _)
    (Nat.mul_le_mul_right _ (List.length_filter_le ..))
  have := List.countP_le_length (p := waitsAt s k) (l := List.range (s.table.capacity .thread))
  rw [List.length_range] at this
  rw [waitersAt_eq]; omega

/-- The steps of one process are at most those of the formula for it, with phase 0 before them while
it is alive. -/
theorem ownSteps_bound (hs : s.Holds) (ho : s.occupied .process i = true) :
    ownSteps s i ≤ (if (s.recordAt i).state = .alive then 1 else 0) + stepBound s i := by
  have hl := hs.2.2.2.2.2.2.2.2.2.2.2
  have b1 := scansLeft_le (r := s.recordAt i) (n := 2) (capacity_pos hl .endpoint)
  have b2 := scansLeft_le (r := s.recordAt i) (n := 3) (capacity_pos hl .endpoint)
  have b3 := scansLeft_le (r := s.recordAt i) (n := 4) (capacity_pos hl .notification)
  have b4 := scansLeft_le (r := s.recordAt i) (n := 5) (slots_pos hl).1
  have e1 := ends_le s (!(s.recordAt i).passed 2 ·) (ownEndpoints s i)
  have e2 := ends_le s (!(s.recordAt i).passed 3 ·) (boundEndpoints s i)
  have n1 := List.length_filter_le (!(s.recordAt i).passed 4 ·) (ownNotifications s i)
  have g : (s.recordAt i).stage = 0 → (s.recordAt i).state = .alive := fun h => by
    have hm := hs.2.1 i (occupied_lt ho) ho
    unfold Record.stage at h
    unfold Record.matched at hm
    split at h
    · assumption
    · rename_i hd
      cases hp : (s.recordAt i).progress with
      | none => simp [hd, hp] at hm
      | some p => cases p <;> simp [hp, Progress.stage] at h
    · cases h
  unfold ownSteps stepBound
  simp only [decide_eq_true_eq, Nat.add_mul]
  by_cases h11 : (s.recordAt i).stage = 11
  · rw [ite_eq_left h11]; exact Nat.zero_le _
  rw [ite_eq_right h11]
  have g' : (if (s.recordAt i).stage = 0 then 1 else 0) ≤
      if (s.recordAt i).state = .alive then 1 else 0 := by
    by_cases h0 : (s.recordAt i).stage = 0
    · rw [ite_eq_left h0, ite_eq_left (g h0)]; exact Nat.le_refl _
    · rw [ite_eq_right h0]; exact Nat.zero_le _
  have one : ∀ (p : Prop) [Decidable p], (if p then 1 else 0) ≤ 1 := fun p _ => by split <;> omega
  have o1 := one ((s.recordAt i).stage ≤ 1)
  have o2 := one ((decide ((s.recordAt i).stage ≤ 6) &&
    (s.recordAt i).progress != some (.asid true)) = true)
  have o3 := one ((decide ((s.recordAt i).stage ≤ 7) &&
    (s.recordAt i).progress != some (.tables true)) = true)
  have o4 := one ((s.recordAt i).stage ≤ 9)
  have o5 : (if (s.recordAt i).stage ≤ 5 then pendingSteps s i else 0) ≤ pendingSteps s i := by
    split <;> omega
  have o6 : (if (s.recordAt i).stage ≤ 8 then batches 64 (s.pool.chainAt i).length + 1 else 0) ≤
      batches 64 (s.pool.chainAt i).length + 1 := by split <;> omega
  omega

/-- **The steps left are at most those of the formula of the contract** for the process, and for
each descendant two more, its phase 0 and its reap. -/
theorem stepsLeft_bound (hs : s.Holds) (ho : s.occupied .process i = true) :
    stepsLeft s i ≤ (if (s.recordAt i).state = .alive then 1 else 0) + stepBound s i +
      ((descendants s i).map (stepBound s · + 2)).sum := by
  refine Nat.add_le_add (ownSteps_bound hs ho) (sum_map_le fun j hj => ?_).1
  have := ownSteps_bound hs (descendants_occupied hs.1 hs.2.2.2.1 hj).2
  split at this <;> omega

end Krepi.Proofs.Lifecycle.MeasureLemmas
