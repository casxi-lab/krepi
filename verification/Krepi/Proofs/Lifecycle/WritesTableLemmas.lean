module

public import Krepi.Proofs.Lifecycle.TableLemmas
public import Krepi.Proofs.Lifecycle.WritesDrainLemmas
import Krepi.Proofs.Ipc.IpcStateLemmas
import Krepi.Proofs.Ipc.QueueLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Lifecycle: the write set of a step of phase 5

- `torn_queues`: the deletion of capabilities keeps every queue and every receiver.
- `table_within`: a step of phase 5 writes within `stepWithin`. It ends the pauses on the
  capabilities that a pending revocation has removed, or the calls that the deleted reply
  capabilities answer, and nothing else of a thread.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Lifecycle.WritesTableLemmas

open Krepi.Spec
open Krepi.Spec.Lifecycle
open Krepi.Spec.Capabilities (TeardownResult)
open Krepi.SpecProperties.Lifecycle (mayEnd stepWithin threadWithin endsWithin queuesWithin
  ownWithin cursorOf)
open Krepi.Proofs.Lifecycle.RelationLemmas Krepi.Proofs.Lifecycle.FrameLemmas
open Krepi.Proofs.Lifecycle.DescentLemmas Krepi.Proofs.Lifecycle.EntryLemmas
open Krepi.Proofs.Lifecycle.KernelLemmas Krepi.Proofs.Lifecycle.LayerLemmas
open Krepi.Proofs.Lifecycle.AcknowledgeLemmas Krepi.Proofs.Lifecycle.EndsLemmas
open Krepi.Proofs.Lifecycle.WaitLemmas Krepi.Proofs.Lifecycle.TeardownLemmas
open Krepi.Proofs.Lifecycle.DrainLemmas Krepi.Proofs.Lifecycle.TableLemmas
open Krepi.Proofs.Lifecycle.WritesDrainLemmas

variable {s s' d : State} {c : Capabilities.State} {v : TeardownResult} {i : Nat} {n now : UInt64}

/-- **The deletion of the capabilities of a step of phase 5 keeps every queue and every receiver**:
on an endpoint and a notification that it releases nothing waits. -/
theorem torn_queues (hs : s.Holds) (hp : s.PartsHold) (ho : s.occupied .process i = true)
    (ha : (s.recordAt i).state ≠ .alive) (R : TableRun s i n now c v d) :
    Synced (torn s c) ∧ (torn s c).waits.queue = s.waits.queue ∧
      ∀ k, (torn s c).ipc.queue k = s.ipc.queue k ∧
        ((torn s c).ipc.endpointAt k).receiver = (s.ipc.endpointAt k).receiver := by
  have hS := synced_of_holds hs hp
  have P := (teardown_effect (closable_of_layers hs.2.2.2.2.2.2.2.2.2.2.2) R.step).2.2.1
  refine queues_released hS R.released R.layers.2.1.1.1 (fun q j e he => ?_)
    (fun k hr t hf hk => ?_) fun k hr t h => ?_
  · rcases P.entry q j with ⟨-, h⟩ | ⟨a, e', h1, h2, h3⟩
    · exact absurd (h.symm.trans he) nofun
    · obtain rfl : e' = e := Option.some.inj (h2.symm.trans he)
      exact ⟨a, h1, h3⟩
  · obtain ⟨y, hy⟩ := (holdsUp_of_wait hS hp (k := k)).1 hf
    exact teardown_releases hs hp ho ha R.step hr t (hk ▸ hy)
  · obtain ⟨y, hy⟩ := (holdsUp_of_wait hS hp).2 (.inl h)
    exact teardown_releases hs hp ho ha R.step hr t hy

/-- The ends of the pauses on removed capabilities write within the clauses about the waits. -/
private theorem unpaused_within (hs : s.Holds) (hp : s.PartsHold) (h0 : (s.recordAt i).stage ≠ 0)
    (hR : SameRoles s (torn s c)) (hq : (torn s c).waits.queue = s.waits.queue)
    (hc : ∀ k, (torn s c).ipc.queue k = s.ipc.queue k ∧
      ((torn s c).ipc.endpointAt k).receiver = (s.ipc.endpointAt k).receiver)
    (S' : Synced d) (U : Unpaused (torn s c) d (removedEntries s.caps.state c))
    (hd : d.caps.state = c) : WaitsWithin s d i := by
  have S := synced_of_holds hs hp
  have E := Ends.refl S.sizes.1 S.calls.2.2.2.2.2.2.2.1
  obtain ⟨-, -, hto, -, hpr, -⟩ := SameRoles.reads hR
  have hw := (closable_of_layers hs.2.2.2.2.2.2.2.2.2.2.2).wf
  have K : ∀ x, (d.waits.waitAt x).kind = (s.waits.waitAt x).kind ∧
      { d.waits.waitAt x with pause := (s.waits.waitAt x).pause } = s.waits.waitAt x ∧
      (d.waits.threadAt x).context = (s.waits.threadAt x).context ∧
      (d.waits.threadAt x).results = (s.waits.threadAt x).results ∧
      (∀ j, d.waits.registrationAt x j = s.waits.registrationAt x j) ∧
      d.ipc.replyAt x = s.ipc.replyAt x ∧
      (PauseAmong (torn s c) (removedEntries s.caps.state c) x ∧ (d.waits.waitAt x).pause = none ∧
          (d.ipc.threadAt x).run = .ready ∨
        ¬ PauseAmong (torn s c) (removedEntries s.caps.state c) x ∧
          (d.waits.waitAt x).pause = (s.waits.waitAt x).pause ∧
          (d.ipc.threadAt x).run = (s.ipc.threadAt x).run) := fun x => by
    have view : ∀ {y z}, d.waits.threadAt x = y → d.ipc.threadAt x = z →
        d.waits.waitAt x = y.wait ∧ (d.waits.threadAt x).context = y.context ∧
          (d.waits.threadAt x).results = y.results ∧
          (∀ j, d.waits.registrationAt x j = y.registrations.getD j none) ∧
          d.ipc.replyAt x = z.reply ∧ (d.ipc.threadAt x).run = z.run := by
      rintro _ _ rfl rfl
      exact ⟨rfl, rfl, rfl, fun _ => rfl, rfl, rfl⟩
    rcases U.slot x with ⟨h1, -, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
      obtain ⟨e1, e2, e3, e4, e5, e6⟩ := view h2 h3 <;> rw [e1, e2, e3, e5, e6]
    · exact ⟨rfl, rfl, rfl, rfl, e4, rfl, .inl ⟨h1, rfl, rfl⟩⟩
    · exact ⟨rfl, rfl, rfl, rfl, e4, rfl, .inr ⟨h1, rfl, rfl⟩⟩
  have same : ∀ x, ((d.waits.waitAt x).kind == (s.waits.waitAt x).kind) = true := fun x =>
    beq_iff_eq.2 (K x).1
  have all : ∀ l : List Nat, l.filter (fun x =>
      (d.waits.waitAt x).kind == (s.waits.waitAt x).kind) = l := fun l =>
    List.filter_eq_self.2 fun x _ => same x
  have queue : ∀ q, d.waits.queue q = s.waits.queue q := fun q =>
    (congrFun U.queues q).trans (congrFun hq q)
  have serving : ∀ x, (d.ipc.replyAt x).serving = (s.ipc.replyAt x).serving.filter fun c =>
      (d.ipc.replyAt c).call == .delivered := fun x => by
    rw [(K x).2.2.2.2.2.1, show (fun c => (d.ipc.replyAt c).call == .delivered) =
      fun c => (s.ipc.replyAt c).call == .delivered from funext fun c => by rw [(K c).2.2.2.2.2.1]]
    exact E.serving x
  have record : ∀ x, { d.waits.waitAt x with
      kind := (s.waits.waitAt x).kind, pause := (s.waits.waitAt x).pause
      queue := (s.waits.waitAt x).queue, direct := (s.waits.waitAt x).direct
      deadlines := (s.waits.waitAt x).deadlines } = s.waits.waitAt x := fun x =>
    (congrArg (fun r : Waits.WaitRecord => { r with
      kind := (s.waits.waitAt x).kind, queue := (s.waits.waitAt x).queue
      direct := (s.waits.waitAt x).direct
      deadlines := (s.waits.waitAt x).deadlines }) (K x).2.1 :)
  have W := S'.waits.2
  refine ⟨⟨(queue _).trans (all _).symm, fun k _ => ⟨(queue _).trans (all _).symm,
    (queue _).trans (all _).symm⟩, fun k _ => ⟨((U.calls k).trans (hc k).1).trans (all _).symm, ?_⟩,
    W.1, W.2.1, W.2.2.1, S'.calls.2.2.2.1⟩, fun t _ => ?_, fun u _ _ => ⟨?_, fun h1 h2 =>
      absurd ((K u).1.symm.trans h2) h1⟩⟩
  · refine ((congrArg (fun x : State => (x.ipc.endpointAt k).receiver) U.frame :).trans
      (hc k).2).trans ?_
    cases (s.ipc.endpointAt k).receiver with
    | none => rfl
    | some x => simp [Option.filter, (K x).1]
  · obtain ⟨-, -, k3, k4, k5, k6, -⟩ := K t
    unfold ownWithin
    exact ⟨record t, k3, k4, fun j _ => congrArg _ (k5 j), (ite_eq_right h0).mpr (by rw [k6]),
      serving t⟩
  · obtain ⟨k1, -, k3, k4, k5, k6, k7⟩ := K u
    unfold threadWithin
    refine ⟨⟨.inr k1, fun h => ?_, record u⟩, aligned_all S'.aligned u, ?_, k3,
      fun j _ => .inl (congrArg _ (k5 j)), Eq.mpr (ite_eq_left k1) ⟨k4, by rw [k6]⟩, serving u,
      fun e he hh => ?_⟩
    · exact k7.elim (fun h => h.2.1) fun h' => h'.2.1.trans h
    · rcases k7 with ⟨⟨e, -, h1, -⟩, h2, h3⟩ | ⟨-, h2, h3⟩
      · refine h3.trans (ite_eq_right fun h => ?_).symm
        exact absurd ((h2.symm.trans h.2).trans h1) nofun
      · exact h3.trans (ite_eq_left ⟨k1, h2⟩).symm
    · rw [hd]
      rcases k7 with ⟨⟨e', h0, h1, -⟩, h2, -⟩ | ⟨h1, h2, -⟩
      · obtain rfl : e = e' := Option.some.inj (he.symm.trans h1)
        exact Eq.mpr (ite_eq_left ((mem_removedEntries hw).1 h0)) h2
      · refine Eq.mpr (ite_eq_right fun h => h1 ⟨e, (mem_removedEntries hw).2 h, he, ?_⟩)
          (h2.trans he)
        obtain ⟨q, hq', h⟩ := (Option.any_eq_true _ _).1 hh
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨-, g1, g2, -⟩ := home_unique hs.1 hs.2.2.2.2.2.2.2.2.2.2.1 hq'
        rw [hto, hpr, ← h.1, g1, g2]

/-- **A step of phase 5 writes within `stepWithin`.** -/
theorem table_within (hs : s.Holds) (hp : s.PartsHold) (ho : s.occupied .process i = true)
    {target : Nat} {x : Step} (hq : (s.recordAt i).progress = some (.table n))
    (h : Advanced s target i now (.table n) s' x) : stepWithin s s' i := by
  cases h with
  | table h =>
  obtain ⟨c, v, d, R, rfl⟩ := table_run hs ho h
  have hd := dying_of_progress hs.2.1 ho hq
  have hg : (s.recordAt i).stage = 5 := stage_eq hd hq
  have ha : (s.recordAt i).state ≠ .alive := by rw [hd]; decide
  have S := synced_of_holds hs hp
  have hC := closable_of_layers hs.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨r1, r2, -⟩ := R.reads
  have hR : SameRoles s (torn s c) := R.released.sheds.roles rfl
  obtain ⟨-, S', P⟩ := R.parts hs hp ho ha
  obtain ⟨Sb, Q, C⟩ := torn_queues hs hp ho ha R
  let view : State → State := fun x => { x with
    caps := s.caps, ledger := s.ledger, endpoints := s.endpoints, threads := s.threads
    dispatch := s.dispatch, notifications := s.notifications, waiting := s.waiting
    deadlines := s.deadlines }
  have F : view d = s := (congrArg view R.inner.frame :)
  have hcap : d.table.capacity .endpoint = s.table.capacity .endpoint :=
    (congrArg (fun x : State => x.table.capacity .endpoint) R.inner.frame :).trans
      (congrArg (fun c : Objects.Capacities => c.capacity .endpoint) R.released.sheds.caps)
  -- what the fold leaves of an endpoint
  have ends : (∀ k, (d.ipc.endpointAt k).bound = ((torn s c).ipc.endpointAt k).bound) ∧
      ∀ k < s.table.capacity .endpoint, (torn s c).ipc.endpointAt k = .cleared →
        d.ipc.endpointAt k = .cleared := by
    rcases P with ⟨_, -, U⟩ | ⟨-, l, E, -⟩
    · have h := fun k => (congrArg (fun x : State => x.ipc.endpointAt k) U.frame :)
      exact ⟨fun k => congrArg _ (h k), fun k _ e => (h k).trans e⟩
    · refine ⟨E.bound, fun k hk e => ?_⟩
      have q := Ipc.QueueLemmas.queueOk_of_linked (S'.calls.2.2.2.1.1 k (hcap.symm ▸ hk))
      have z : (torn s c).ipc.queue k = [] := by
        unfold Ipc.State.queue
        rw [e]
        exact Ipc.QueueLemmas.queueFrom_of_linked (q := []) trivial (Nat.zero_le _)
      have hz : d.ipc.queue k = [] := by rw [E.calls k, z]; rfl
      have h1 := E.bound k
      have h2 := E.receivers k
      have h3 := q.first
      have h4 := q.last
      rw [e] at h1 h2
      rw [hz] at h3 h4
      cases hx : d.ipc.endpointAt k
      rw [hx] at h1 h2 h3 h4
      cases h1; cases h2; cases h3; cases h4
      rfl
  have W : WaitsWithin s d i := by
    rcases P with ⟨_, -, U⟩ | ⟨ht, l, E, hl⟩
    · exact unpaused_within hs hp (by omega) hR Q C S' U r2
    refine waits_of_ends hs ho hd (by omega) R.released Sb Q C (fun u hu e he hm hv => ?_) S' E
      fun e he => ?_
    · obtain ⟨-, -, -, ⟨_, _, h, -⟩ | ⟨-, -, h⟩⟩ := teardown_effect hC R.step
      · exact absurd (ht.symm.trans h) nofun
      refine (h e).2 ⟨hv, fun ⟨e1, e2, _⟩ => hu ?_⟩
      obtain ⟨q, hq', h⟩ := (Option.any_eq_true _ _).1 hm
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      have g := (home_unique hs.1 hs.2.2.2.2.2.2.2.2.2.2.1 hq').2.1
      rw [h.1, e1, show (s.processRef i).slot.toNat = i from refAt_slot (occupied_lt ho)] at g
      rw [hq', g]
    · obtain ⟨h1, h2, h3, h4⟩ := hl e he
      have h3 : (s.ipc.replyAt e.thread).call = .delivered := h3
      refine ⟨h1, ?_, fun _ => h2⟩
      have hn : (s.ipc.replyAt e.thread).call ≠ .none := by rw [h3]; decide
      have hk := (kind_of_aligned S.aligned e.thread).2.1.1
        ((S.calls.2.2.2.2.2.1 _ (Ipc.IpcStateLemmas.lt_of_call S.calls.1 hn)).1.1 hn)
      rw [(SameRoles.reads hR).2.2.2.2.2.1] at h4
      obtain ⟨j, hj, h⟩ := List.mem_filterMap.1 h4
      obtain ⟨g1, g2⟩ := Option.ite_none_right_eq_some.1 h
      obtain ⟨g3, g4⟩ := Prod.mk.inj (Option.some.inj g2)
      simp only [Capabilities.State.batch, List.mem_range'_1] at hj
      simp only [Bool.and_eq_true, beq_iff_eq] at g1
      simp only [mayEnd, hg, Bool.and_eq_true, beq_iff_eq, List.any_eq_true, List.mem_range]
      exact ⟨⟨hk, h3⟩, j, by omega, ⟨g1, g3⟩, g4⟩
  refine within_of (by rw [hg]; decide)
    (congrArg (fun x : State => { x with
      processes := s.processes, spaces := s.spaces, asids := s.asids
      addressSpaces := s.addressSpaces }) F :) (fun j hj =>
      ⟨(recordAt_modifyRecord_ne hj _).trans (congrArg (State.recordAt · j) F :),
        (congrArg (State.spaceAt · j) F :),
        (congrArg (fun x : State => x.addressSpaces.getD j none) F :)⟩)
    ⟨fun _ => (congrArg (State.spaceAt · i) F :), fun e => by omega⟩
    (fun _ => (congrArg State.asids F :)) (fun e => absurd hg e) (fun _ => ?_)
    (fun e => absurd (by rw [hg]; decide) e) (fun k o o' => ?_) (fun k o => ?_)
    (fun e => by omega) W
  · have e : cursorOf (s.recordAt i) 5 = n.toNat := by
      unfold cursorOf
      rw [ite_eq_left hg, hq]
    rw [e, UInt64.ofNat_toNat, R.step]
    exact congrArg (fun c : Capabilities.State => Except.ok c.tables) r2.symm
  · have o' : (torn s c).occupied .endpoint k = false :=
      (congrArg (fun c : Capabilities.Composed => (c.kernel.table.slot? .endpoint k |>.bind
        (·.owner?)).isSome) r1).symm.trans o'
    refine ends.2 k (occupied_lt o) ((putCaps_objects s _ k).1.trans (ite_eq_left ?_))
    unfold releasedAt
    rw [Bool.and_eq_true]
    exact ⟨o, Option.isSome_eq_false_iff.1 o'⟩
  · have o : (torn s c).occupied .endpoint k = true :=
      (congrArg (fun c : Capabilities.Composed => (c.kernel.table.slot? .endpoint k |>.bind
        (·.owner?)).isSome) r1).symm.trans o
    refine (ends.1 k).trans (congrArg (·.bound) ((putCaps_objects s _ k).1.trans
      (ite_eq_right fun r => ?_)))
    have h := owner_released (s' := torn s c) r
    exact absurd ((congrArg Option.isSome h).symm.trans o) (by decide)

end Krepi.Proofs.Lifecycle.WritesTableLemmas
