module

public import Krepi.Proofs.Lifecycle.AcknowledgeLemmas
import Krepi.Proofs.Objects.TableLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Lifecycle: the invariants after a step of another component

`other_holds`: a step of another component that meets the eight requirements of
`State.OtherStepSound` keeps the twelve invariants.

Such a step is no `Acts`, since it may retire a free slot of the process or thread pool, and it does
not fade, since it may begin waits. So the lemmas here read `State.KeepsProcesses` itself, for the
views that the nine invariants without a wait need (`Reads`). For a process that has left Alive,
`State.NothingNew` and `State.StaysOut` keep its thread removed and what its destruction has passed
gone. An endpoint that binds its thread has bound it before, since `State.BindsAlive` admits no
thread of such a process anew; so the endpoint is not served, and `State.UnservedGetNoWait` keeps it
drained.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Lifecycle.OtherLemmas

open Krepi.Spec
open Krepi.Spec.Lifecycle
open Krepi.Spec.Objects (ObjectRef ObjectTable Pool)
open Krepi.SpecProperties.Lifecycle (named)
open Krepi.Proofs.Lifecycle.FrameLemmas Krepi.Proofs.Lifecycle.AcknowledgeLemmas
open Krepi.Proofs.Lifecycle.LayerLemmas (usages_zero)

variable {s s' : State} {j k t : Nat}

/-! ## What the first requirement leaves -/

/-- The views of the process and thread slots, of the homes and of the records are the same. -/
private structure Reads (s s' : State) : Prop where
  caps : s'.table.caps = s.table.caps
  capacity : s'.table.capacity = s.table.capacity
  number : s'.table.number = s.table.number
  home : s'.homeAt = s.homeAt
  threadOf : s'.threadOf = s.threadOf
  processRef : s'.processRef = s.processRef
  threadRef : s'.threadRef = s.threadRef
  owner : s'.ownerAt .process = s.ownerAt .process
  ownerThread : s'.ownerAt .thread = s.ownerAt .thread
  occupied : s'.occupied .process = s.occupied .process
  occupiedThread : s'.occupied .thread = s.occupied .thread
  live : s'.live = s.live
  record : s'.recordAt = s.recordAt
  schedulable : s'.schedulable = s.schedulable
  creator : s'.ledger.creatorAt = s.ledger.creatorAt

private theorem refAt_eq {q : Pool} (hn : s'.table.number = s.table.number)
    (hg : s'.generationAt q k = s.generationAt q k) : s'.refAt q k = s.refAt q k := by
  have e : ∀ x : State, x.refAt q k = ⟨x.table.number q, UInt32.ofNat k, x.generationAt q k⟩ :=
    fun _ => rfl
  rw [e, e, hn, hg]

private theorem named_reads (x : State) (q : Pool) (r : ObjectRef) : named x q r =
    (r.pool.toNat == x.table.numberNat q && (x.occupied q r.slot.toNat &&
      x.generationAt q r.slot.toNat == r.generation)) := by
  unfold named State.occupied State.ownerAt State.generationAt State.refAt
  cases x.table.slot? q r.slot.toNat <;> rfl

private theorem slot_reads (h : s.KeepsProcesses s') {q : Pool}
    (hq : q ∈ [Pool.process, .thread]) (i : Nat) :
    s'.generationAt q i = s.generationAt q i ∧ s'.ownerAt q i = s.ownerAt q i := by
  obtain ⟨-, -, -, -, hc, -, -, h, -⟩ := h
  by_cases hi : i < s.table.capacity q
  · exact h q hq i hi
  · have e : ∀ x : State, ¬i < x.table.capacity q → x.table.slot? q i = none := fun x hx => by
      unfold ObjectTable.slot?; exact ite_eq_right hx
    have e1 := e s hi
    have e2 := e s' (by unfold ObjectTable.capacity; rw [hc]; exact hi)
    constructor <;> simp only [State.generationAt, State.refAt, State.ownerAt, e1, e2]

private theorem reads_of_keeps (h : s.KeepsProcesses s') : Reads s s' := by
  have hp : Pool.process ∈ [Pool.process, .thread] := by decide
  have ht : Pool.thread ∈ [Pool.process, .thread] := by decide
  have hs := fun q hq i => slot_reads (q := q) h hq i
  obtain ⟨er, eh, -, -, ec, ef, el, -⟩ := h
  have hn : s'.table.number = s.table.number := by
    funext q; simp only [ObjectTable.number, ObjectTable.numberNat, ef]
  have hr : ∀ q ∈ [Pool.process, .thread], s'.refAt q = s.refAt q := fun q hq =>
    funext fun i => refAt_eq hn (hs q hq i).1
  have ho : ∀ q ∈ [Pool.process, .thread], s'.ownerAt q = s.ownerAt q := fun q hq =>
    funext fun i => (hs q hq i).2
  have hv : ∀ q ∈ [Pool.process, .thread], s'.occupied q = s.occupied q := fun q hq => by
    funext i; simp only [State.occupied, ho q hq]
  have home : s'.homeAt = s.homeAt := by funext t; simp only [State.homeAt, eh]
  have record : s'.recordAt = s.recordAt := by funext j; simp only [State.recordAt, er]
  have live : s'.live = s.live := by
    funext p
    rw [live_eq_named, live_eq_named, named_reads, named_reads, hv _ hp, (hs _ hp _).1]
    simp only [ObjectTable.numberNat, ef]
  exact
    { caps := ec
      capacity := by funext q; simp only [ObjectTable.capacity, ec]
      number := hn
      home := home
      threadOf := by funext p; simp only [State.threadOf, eh]
      processRef := hr _ hp
      threadRef := hr _ ht
      owner := ho _ hp
      ownerThread := ho _ ht
      occupied := hv _ hp
      occupiedThread := hv _ ht
      live := live
      record := record
      schedulable := by
        have ha : s'.alive = s.alive := by funext p; simp only [State.alive, live, record]
        funext t; simp only [State.schedulable, home, ha]
      creator := by funext u; simp only [BudgetLedger.Composed.creatorAt, el] }

private theorem Reads.recordShaped (r : Reads s s') : s'.recordShaped = s.recordShaped := by
  have hg : s'.registrationShaped = s.registrationShaped := by
    funext w; simp only [State.registrationShaped, r.capacity, r.number]
  have hs : s'.caps.state.slots = s.caps.state.slots :=
    congrArg (fun c : Objects.Capacities => c.record.capabilitySlots.toNat) r.caps
  have hw : s'.cursorWithin = s.cursorWithin := by
    funext p; cases p <;> simp only [State.cursorWithin, r.capacity, hs]
  funext x
  simp only [State.recordShaped, hg, hw, r.capacity]

private theorem Reads.reachesKernel (r : Reads s s') :
    ∀ n i : Nat, s'.reachesKernel n i = s.reachesKernel n i
  | 0, _ => rfl
  | n + 1, i => by
    unfold State.reachesKernel
    rw [r.owner]
    cases s.ownerAt .process i with
    | none => rfl
    | some o => cases o with
      | kernel => rfl
      | process p =>
        change (s'.live p && s'.reachesKernel n p.slot.toNat) =
          (s.live p && s.reachesKernel n p.slot.toNat)
        rw [r.live, Reads.reachesKernel r n]

/-! ## Processes that have left Alive -/

/-- A slot that reads as alive holds a process that is. -/
private theorem of_aliveAt (hj : j < s.table.capacity .process) (h : s.aliveAt j = true) :
    s.occupied .process j = true ∧ (s.recordAt j).state = .alive := by
  simp only [State.aliveAt, State.alive, Bool.and_eq_true, beq_iff_eq] at h
  have hl := (processRef_of_live h.1).2.2
  have e : (s.processRef j).slot.toNat = j := refAt_slot hj
  rw [e] at h hl
  exact ⟨hl, h.2⟩

private theorem none_of_kept {α : Type} [BEq α] {a b : Option α} (h : keptOrNone a b = true)
    (hb : b = none) : a = none := by
  subst hb
  cases a with
  | none => rfl
  | some x => cases h

/-- A thread that stays out of the scheduler and of every wait stays removed. -/
private theorem StaysOut.removed (hc : s'.table.capacity = s.table.capacity)
    (hl : s.endpoints.length = s.table.capacity .endpoint) (h : s.StaysOut s' t)
    (hr : s.removed t = true) : s'.removed t = true := by
  obtain ⟨⟨e1, e2, e3, e4, e5⟩, he, -⟩ := h
  simp only [State.removed, e1, e2, e3, e4, e5, hc, Bool.and_eq_true, Bool.not_eq_true',
    bne_iff_ne, ne_eq, List.all_eq_true, List.mem_range] at hr ⊢
  refine ⟨hr.1, fun k hk => ?_⟩
  obtain ⟨h1, h2⟩ := hr.2 k hk
  obtain ⟨g1, g2⟩ := he k (Nat.lt_of_lt_of_eq hk hl.symm)
  refine ⟨fun e => h1 (g1 e), Bool.eq_false_iff.2 fun e => ?_⟩
  have hm := List.contains_iff_mem.2 (g2 (List.contains_iff_mem.1 e))
  exact absurd (h2.symm.trans hm) Bool.false_ne_true

/-- An endpoint after the step binds a live thread whose process is alive, or it was there before
and bound the same thread. -/
private theorem bound_cases (h : s.BindsAlive s') (hk : k < s.endpoints.length)
    (ho : s'.occupied .endpoint k = true) :
    (s'.threadRef (s'.ipc.endpointAt k).bound.slot.toNat = (s'.ipc.endpointAt k).bound ∧
      s'.schedulable (s'.ipc.endpointAt k).bound.slot.toNat = true) ∨
    s.occupied .endpoint k = true ∧ s'.generationAt .endpoint k = s.generationAt .endpoint k ∧
      (s'.ipc.endpointAt k).bound = (s.ipc.endpointAt k).bound := by
  by_cases e : s.ownerAt .endpoint k = none ∨
      s'.generationAt .endpoint k ≠ s.generationAt .endpoint k ∨
      (s'.ipc.endpointAt k).bound ≠ (s.ipc.endpointAt k).bound
  · exact .inl (h k hk ho e)
  · simp only [not_or, ne_eq, Classical.not_not] at e
    exact .inr ⟨Option.isSome_iff_ne_none.2 e.1, e.2⟩

/-- An endpoint that binds the thread of a process that is not alive was drained before, if it has
to be, and is so after the step. -/
private theorem drained_of_left (r : Reads s s') (h : s.OtherStep s')
    (he : s.endpoints.length = s.table.capacity .endpoint)
    (hl : s.threads.length = s.table.capacity .thread)
    (hk : k < s.table.capacity .endpoint) (ht : t < s.table.capacity .thread)
    (hs : s.schedulable t = false) (ho : s'.occupied .endpoint k = true)
    (hb : (s'.ipc.endpointAt k).bound = s'.threadRef t)
    (hd : s.occupied .endpoint k = true → (s.ipc.endpointAt k).bound = s.threadRef t →
      s.drainedAt k = true) : s'.drainedAt k = true := by
  obtain ⟨-, -, ⟨hq, hw⟩, hn, -⟩ := h
  have hke : k < s.endpoints.length := Nat.lt_of_lt_of_eq hk he.symm
  have hst : (s'.threadRef t).slot.toNat = t :=
    refAt_slot (q := .thread) (by rw [r.capacity]; exact ht)
  have hse : (s'.refAt .endpoint k).slot.toNat = k := refAt_slot (by rw [r.capacity]; exact hk)
  have hns : s'.schedulable t = false := by rw [r.schedulable]; exact hs
  have hu : s'.served (s'.refAt .endpoint k) = false := by
    simp only [State.served, hse, hb, hst, hns, Bool.and_false]
  obtain ⟨-, e⟩ | ⟨h1, h2, h3⟩ := bound_cases hn hke ho
  · rw [hb, hst, hns] at e
    cases e
  have er := refAt_eq r.number h2
  have g := hd h1 (by rw [← h3, hb, r.threadRef])
  simp only [State.drainedAt, Bool.and_eq_true, Option.isNone_iff_eq_none, List.all_eq_true,
    List.mem_range, Bool.not_eq_true'] at g ⊢
  obtain ⟨⟨g1, g2⟩, g3⟩ := g
  obtain ⟨q1, q2⟩ := hq k hke hu
  refine ⟨⟨none_of_kept q2 g1, q1 g2⟩, fun x hx => Bool.eq_false_iff.2 fun e => ?_⟩
  rw [r.capacity] at hx
  simp only [Bool.and_eq_true, beq_iff_eq] at e
  obtain ⟨⟨e1, e2⟩, e3⟩ := e
  obtain ⟨w1, -, w2, w3⟩ := hw x (Nat.lt_of_lt_of_eq hx hl.symm) (by rw [e1]; rfl)
    (by rw [e3]; exact hu)
  have g4 := g3 x hx
  rw [← w2, e1, w3 e2, ← w1, e3, er] at g4
  simp at g4

/-! ## The invariants -/

/-- The nine invariants that read no wait. -/
private theorem other_nine (hs : s.Holds) (h : s.OtherStepSound s') :
    s'.ReasonMatches ∧ s'.WatchesDistinct ∧ s'.ChildrenLinked ∧ s'.OwnersAcyclic ∧ s'.RootAlive ∧
      s'.SpacesMatch ∧ s'.PlansSettled ∧ s'.ThreadsPaired ∧ s'.LayersHold := by
  obtain ⟨⟨hK, hL, -, -, -, hN, -⟩, layers, pools⟩ := h
  have r := reads_of_keeps hK
  obtain ⟨hp, -, ha, hx, -, -, -, -, hre, -⟩ := hK
  obtain ⟨k1, k2, k3, k4, k5, -, -, k8, k9, k10, k11, -⟩ := hs
  refine ⟨fun j hj ho => ?_, fun x hm => ?_, fun j hj ho => ?_, ?_, fun j hj hk => ?_, ?_,
    fun j hj ho => ?_, ⟨fun t ht => ?_, fun j hj ho => ?_, pools⟩, layers⟩
  · rw [r.capacity] at hj
    rw [r.occupied] at ho
    rw [r.record]
    exact k2 j hj ho
  · rw [hp] at hm
    refine ⟨(k3 x hm).1, fun w hw => Nat.le_trans ((k3 x hm).2 w hw) (hN _ ?_).2⟩
    have hv := k1.2.1 x hm
    simp only [State.recordShaped, Bool.and_eq_true, List.all_eq_true] at hv
    obtain ⟨a, hq, e⟩ := List.mem_filterMap.1 hw
    obtain rfl : a = some w := e
    have g := hv.1.1.2 _ hq
    simp only [Option.all_some, State.registrationShaped, Bool.and_eq_true,
      decide_eq_true_eq] at g
    exact Nat.lt_of_lt_of_eq g.1.1.2 k1.1.2.2.2.2.2.2.2.2.2.symm
  · rw [r.capacity] at hj
    rw [r.occupied] at ho
    have hc := childrenAt_congr r.caps fun j => by rw [r.record]; exact ⟨rfl, rfl⟩
    have g := k4 j hj ho
    simp only [State.linked, State.owns, Bool.and_eq_true, decide_eq_true_eq, hc, r.record,
      r.capacity, r.processRef, r.owner] at g ⊢
    exact g
  · unfold State.OwnersAcyclic
    rw [r.capacity, r.occupied, r.owner]
    exact ⟨fun i hi ho => (Reads.reachesKernel r _ i).trans (k5.1 i hi ho), k5.2⟩
  · rw [r.capacity] at hj
    rw [r.owner] at hk
    rw [r.record]
    exact k8 j hj hk
  · have e : ∀ i, s'.spaceMatched i = s.spaceMatched i := fun i => by
      unfold State.spaceMatched
      rw [hx, ha, r.occupied, r.record]
    unfold State.SpacesMatch
    rw [r.capacity, ha, hx]
    exact ⟨fun i hi => (e i).trans (k9.1 i hi), k9.2⟩
  · rw [r.capacity] at hj
    rw [r.occupied] at ho
    rw [r.record, hre j hj]
    obtain ⟨g1, g2⟩ := k10 j hj ho
    refine ⟨g1, fun hd => ?_⟩
    rw [(hL j hj (Bool.eq_false_iff.2 fun e => hd (of_aliveAt hj e).2)).2.2.1]
    exact g2 hd
  · rw [r.capacity] at ht
    have e : s'.paired t = s.paired t := by
      unfold State.paired
      rw [r.home, r.threadOf, r.live, r.owner, r.ownerThread, r.occupiedThread, r.creator]
    exact e.trans (k11.1 t ht)
  · rw [r.capacity] at hj
    rw [r.occupied] at ho
    rw [r.threadOf, r.processRef]
    exact k11.2.1 j hj ho

private theorem other_wellFormed (hw : s.WellFormed) (h : s.OtherStep s') : s'.WellFormed := by
  obtain ⟨hK, hL, -, hB, -, hN, -⟩ := h
  have r := reads_of_keeps hK
  have c := congrFun r.capacity
  obtain ⟨hp, hh, ha, hx, -, -, -, -, -, l2, l5, l9, l7, l10, l8⟩ := hK
  obtain ⟨⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10⟩, v2, v3, -, v5⟩ := hw
  refine ⟨⟨((congrArg List.length hp).trans w1).trans (c _).symm, (l2.trans w2).trans (c _).symm,
    ((congrArg List.length ha).trans w3).trans (c _).symm,
    ((congrArg List.length hx).trans w4).trans (c _).symm, (l5.trans w5).trans (c _).symm,
    ((congrArg List.length hh).trans w6).trans (c _).symm, (l7.trans w7).trans (c _).symm,
    (l8.trans w8).trans (c _).symm, (l9.trans w9).trans (c _).symm,
    (l10.trans w10).trans (c _).symm⟩,
    fun x hm => ?_, fun j hj ho => ?_, fun k hk ho => ?_, fun k hk ho => ?_⟩
  · rw [hp] at hm
    rw [Reads.recordShaped r]
    exact v2 x hm
  · rw [r.capacity] at hj
    rw [r.occupied] at ho
    rw [r.record]
    obtain ⟨g1, g2⟩ := v3 j hj ho
    have hd : s.aliveAt j = false := Bool.eq_false_iff.2 fun e =>
      absurd (ho.symm.trans (of_aliveAt hj e).1) Bool.false_ne_true
    exact ⟨g1, Bool.eq_false_iff.2 fun e =>
      absurd (g2.symm.trans ((hL j hj hd).2.2.2.2 e)) Bool.false_ne_true⟩
  · rw [r.capacity] at hk
    refine (hN k (Nat.lt_of_lt_of_eq hk w10.symm)).1 ?_
    unfold State.occupied at ho
    cases e : s'.ownerAt .notification k with
    | none => rfl
    | some o => rw [e] at ho; cases ho
  · rw [r.capacity] at hk
    rcases bound_cases hB (Nat.lt_of_lt_of_eq hk w9.symm) ho with ⟨e, -⟩ | ⟨h1, -, h3⟩
    · exact (congrArg ObjectRef.pool e).symm
    · rw [h3, r.number]
      exact v5 k hk h1

private theorem other_swept (hs : s.Holds) (h : s.OtherStep s') (root : s'.RootAlive)
    (linked : s'.ChildrenLinked) (plans : s'.PlansSettled) (layers : s'.LayersHold) :
    s'.Swept := by
  have r := reads_of_keeps h.1
  obtain ⟨k1, -, -, -, -, -, k7, -⟩ := hs
  have le := k1.1.2.2.2.2.2.2.2.2.1
  have lt := k1.1.2.2.2.2.2.2.1
  intro j hj ho'
  have hj' := hj
  have ho := ho'
  rw [r.capacity] at hj
  rw [r.occupied] at ho
  obtain ⟨g, g6, g9, g11⟩ := k7 j hj ho
  have er : s'.recordAt j = s.recordAt j := congrFun r.record j
  by_cases ha : (s.recordAt j).state = .alive
  · have h0 : (s'.recordAt j).stage = 0 := by rw [er]; simp only [Record.stage, ha]
    refine ⟨scansSwept_iff.2 fun n k _ hk => ?_, fun e => absurd e (by omega),
      fun e => absurd e (by omega), fun e => absurd e (by omega)⟩
    simp only [Record.passed, h0, Nat.not_lt_zero, decide_false, Bool.false_or,
      Bool.and_eq_true, beq_iff_eq] at hk
    obtain ⟨rfl, -⟩ := hk
    exact trivial
  have hd : s.aliveAt j = false := Bool.eq_false_iff.2 fun e => ha (of_aliveAt hj e).2
  obtain ⟨n1, n2, n3, n4, -⟩ := h.2.1 j hj hd
  have ep : s'.processRef j = s.processRef j := congrFun r.processRef j
  have et : s'.threadOf (s'.processRef j) = s.threadOf (s.processRef j) := by
    rw [ep, r.threadOf]
  have out : ∀ t ∈ s.threadOf (s.processRef j), t < s.table.capacity .thread ∧
      s.schedulable t = false ∧ s.StaysOut s' t := fun t ht => by
    have hh := (threadOf_some (Option.mem_def.1 ht)).2
    have hl := homeAt_lt k1 hh
    have hz : s.schedulable t = false := by
      simp only [State.schedulable, hh, Option.any_some]
      exact hd
    exact ⟨hl, hz, h.2.2.2.2.1 t (Nat.lt_of_lt_of_eq hl lt.symm) hz⟩
  have owns : ∀ q ∈ [Pool.endpoint, .notification], ∀ k < s'.table.capacity q,
      (k < s.table.capacity q → s.owns (s.processRef j) q k = false) →
        s'.owns (s'.processRef j) q k = false := fun q hq k hk e => by
    rw [r.capacity] at hk
    rw [ep]
    exact Bool.eq_false_iff.2 fun e' =>
      Bool.false_ne_true ((e hk).symm.trans (n1 q hq k hk e').1)
  have gs : s'.scansSwept j := scansSwept_iff.2 fun n k hn hk => by
    rw [er] at hk
    have g0 := scansSwept_iff.1 g n k hn hk
    match n, g0 with
    | 0, _ | 1, _ | _ + 6, _ => exact trivial
    | 2, g0 => exact fun hk => owns .endpoint (by decide) k hk g0
    | 4, g0 => exact fun hk => owns .notification (by decide) k hk g0
    | 3, g0 =>
      intro hk ho t ht hb
      rw [et] at ht
      rw [r.capacity] at hk
      obtain ⟨hl, hz, -⟩ := out t ht
      exact drained_of_left r h le lt hk hl hz ho hb fun o b => g0 hk o t ht b
    | 5, g0 =>
      intro hk
      have hk : k < s.caps.state.slots := Nat.lt_of_lt_of_eq hk
        (congrArg (fun c : Objects.Capacities => c.record.capabilitySlots.toNat) r.caps)
      have e := none_of_kept (n2 k hk).1 (by
        simp only [State.capabilityAt, g0 hk, Bool.false_eq_true, ↓reduceIte])
      rw [ep]
      refine Bool.eq_false_iff.2 fun e' => ?_
      simp [State.capabilityAt, ep, e'] at e
  have chain : 9 ≤ (s.recordAt j).stage → s'.pool.chainAt j = [] ∧ (s'.spaceAt j).head = .new :=
    fun h9 => by rw [n3, n4]; exact g9 h9
  refine ⟨gs, fun h6 t ht => ?_, fun h9 => chain (by rwa [er] at h9), fun h11 => ?_⟩
  · rw [et] at ht
    rw [er] at h6
    obtain ⟨-, -, -, -, a, b, -⟩ := out t ht
    exact ⟨none_of_kept a (g6 h6 t ht).1, none_of_kept b (g6 h6 t ht).2⟩
  · rw [er] at h11
    obtain ⟨d1, -, d3⟩ := g11 h11
    have d1' : (s'.recordAt j).firstChild = none := by rw [er]; exact d1
    have hna : (s'.recordAt j).state ≠ .alive := by rw [er]; exact ha
    have late : ∀ n k, n ≤ 5 → (s'.recordAt j).passed n k = true := fun n k hn =>
      passed_of_lt (by rw [er]; omega)
    refine ⟨d1', ?_, fun t ht => ?_⟩
    · exact usages_zero layers ho' (fun hk => hna (root j hj' hk)) (childless linked ho' d1')
        (fun k hk => gs.1 k hk (late 2 k (by decide)))
        (fun k hk => gs.2.2.1 k hk (late 4 k (by decide)))
        (fun k hk => gs.2.2.2 k hk (late 5 k (by decide))) (chain (by omega)).1
        ((plans j hj' ho').2 hna).1
    · rw [et] at ht
      rw [r.capacity, r.creator]
      obtain ⟨-, -, -, -, -, -, a⟩ := out t ht
      exact ⟨none_of_kept a (d3 t ht).1, (d3 t ht).2⟩

/-- **A step of another component that meets the requirements keeps the twelve invariants.** -/
theorem other_holds (hs : s.Holds) (h : s.OtherStepSound s') : s'.Holds := by
  obtain ⟨n2, n3, n4, n5, n8, n9, n10, n11, n12⟩ := other_nine hs h
  have h := h.1
  have r := reads_of_keeps h.1
  refine ⟨other_wellFormed hs.1 h, n2, n3, n4, n5, fun t ht p hp ha => ?_,
    other_swept hs h n8 n4 n10 n12, n8, n9, n10, n11, n12⟩
  have hw := hs.1.1
  rw [r.capacity] at ht
  have hz : s'.schedulable t = false := by
    simp only [State.schedulable, Option.mem_def.1 hp, Option.any_some, ha]
  rw [r.schedulable] at hz
  rw [r.home] at hp
  have ha : s.alive p = false := by
    simpa only [State.schedulable, Option.mem_def.1 hp, Option.any_some] using hz
  exact StaysOut.removed r.capacity hw.2.2.2.2.2.2.2.2.1
    (h.2.2.2.2.1 t (Nat.lt_of_lt_of_eq ht hw.2.2.2.2.2.2.1.symm) hz)
    (hs.2.2.2.2.2.1 t ht p hp ha)

end Krepi.Proofs.Lifecycle.OtherLemmas
