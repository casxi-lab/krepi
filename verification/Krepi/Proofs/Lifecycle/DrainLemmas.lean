module

public import Krepi.Proofs.Lifecycle.TeardownLemmas
public import Krepi.Proofs.Lifecycle.WritesLeaveLemmas
import Krepi.Proofs.BudgetLedger.StateLemmas
import Krepi.Proofs.Ipc.IpcStateLemmas
import Krepi.Proofs.Ipc.QueueLemmas
import Krepi.Proofs.Waits.WaitStateLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Lifecycle: the phases 1 to 4 of a destruction

- `Released s s'`: endpoints and notifications are released, and their slots cleared. It fades
  (`Released.runs`).
- `keeps_released`: inner steps, releases, inner steps and the write of the progress keep the
  invariants, before sub-step 6c, when the layers below hold after the releases.
- `idle_endpoint`: no wait is left on an endpoint once `drain_step` has nothing to end.
- `drain_run`: what a step of the phases 1 to 4 has run, one `DrainRun` for all its branches.
- `drains_holds`: such a step keeps the invariants (`Keeps`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Lifecycle.DrainLemmas

open Krepi.Spec
open Krepi.Spec.Lifecycle
open Krepi.Spec.Objects (ObjectRef ObjectTable Pool SimpleKind)
open Krepi.SpecProperties.Lifecycle (named mayEnd ownEndpoints boundEndpoints ownNotifications)
open Krepi.Proofs.Lifecycle.RelationLemmas Krepi.Proofs.Lifecycle.FrameLemmas
open Krepi.Proofs.Lifecycle.ActsLemmas Krepi.Proofs.Lifecycle.DescentLemmas
open Krepi.Proofs.Lifecycle.EntryLemmas Krepi.Proofs.Lifecycle.KernelLemmas
open Krepi.Proofs.Lifecycle.LayerLemmas Krepi.Proofs.Lifecycle.LedgerLemmas
open Krepi.Proofs.Lifecycle.AcknowledgeLemmas Krepi.Proofs.Lifecycle.EndsLemmas
open Krepi.Proofs.Lifecycle.CallLemmas Krepi.Proofs.Lifecycle.WaitLemmas
open Krepi.Proofs.Lifecycle.FadesLemmas Krepi.Proofs.Lifecycle.TeardownLemmas

variable {s s' a b d : State} {l : List Ending} {i k t : Nat} {now : UInt64} {p q : Progress}

/-! ## Inner steps and releases -/

/-- A run that fades, after which a slot without a notification that was cleared still is. -/
structure Runs (s s' : State) : Prop where
  fades : Fades s s'
  cleared : ∀ k, s.occupied .notification k = false → s.waits.notificationAt k = .cleared →
    s'.waits.notificationAt k = .cleared

/-- No step. -/
theorem Runs.refl (s : State) : Runs s s := ⟨Fades.refl s, fun _ _ => id⟩

/-- Ends of waits are such a run. -/
theorem runs_of_ends (hs : Synced s) (hs' : Synced s') (h : Ends s s' l) (n : Inner s s') :
    Runs s s' :=
  ⟨Ends.fades hs hs' h n, fun k ho => cleared_kept hs hs' (fun q e => by rw [h.queues, e]; rfl)
    (n.words k ho)⟩

/-- `s'` is `s` after releases of endpoints and notifications, whose slots are cleared, with a
change of the capabilities. -/
structure Released (s s' : State) : Prop where
  sheds : Sheds s.table s'.table
  state : s' = s.putCaps s'.caps

/-- No release. -/
theorem Released.refl (s : State) : Released s s := by
  refine ⟨Sheds.refl _, ?_⟩
  have m : ∀ {α : Type} (l : List α) (f : Nat → Bool) (x : α), (∀ k, f k = false) →
      l.mapIdx (fun i y => if f i then x else y) = l := fun l f x h =>
    List.ext_getElem? fun j => by rw [List.getElem?_mapIdx]; cases l[j]? <;> simp [h]
  have e := released_of_marks (t := s.table) (t' := s.table) fun _ _ => rfl
  unfold State.putCaps
  rw [show s.caps.kernel.table = s.table from rfl, m _ _ _ (e .endpoint), m _ _ _ (e .notification)]

/-- The release of one endpoint or notification, which changes no capability table. -/
theorem released_of_step {r : ObjectRef} {sk : SimpleKind}
    (h : s.objectStep (.releaseObject r sk .ordinary none false) = .ok s') :
    Released s s' ∧ s'.caps.tables = s.caps.tables ∧
      ∀ q k, releasedAt s.table s'.table q k = decide (q = sk.pool ∧ k = r.slot.toNat) := by
  obtain ⟨h1, h2⟩ := objectStep_release h
  obtain ⟨c, -, -, ht, -, rfl⟩ := objectStep_ok h
  exact ⟨⟨h1, rfl⟩, ht, h2⟩

/-- The object of a released slot is gone. -/
theorem owner_released {q : Pool} (h : releasedAt s.table s'.table q k = true) :
    s'.ownerAt q k = none := by
  unfold releasedAt at h
  rw [Bool.and_eq_true] at h
  exact Option.isNone_iff_eq_none.1 h.2

/-- Releases are a step on any record. -/
theorem Released.acts (h : Released s s') (i : Nat) : Acts s s' i :=
  acts_of_sheds h.sheds (congrArg State.homes h.state :) (congrArg State.processes h.state :)
    (congrArg (fun x : State => x.ledger.creator) h.state :)
    (congrArg (fun x : State => x.ledger.state.table) h.state :) (congrArg State.staged h.state :) i

/-- Releases fade. -/
theorem Released.runs (h : Released s s') : Runs s s' := by
  refine ⟨fades_of_sheds (h.acts 0) h.sheds ⟨(congrArg State.ledger h.state :),
    (congrArg State.threads h.state :), (congrArg State.waiting h.state :),
    (congrArg State.dispatch h.state :)⟩
    ⟨(congrArg (fun x : State => x.endpoints.length) h.state).trans List.length_mapIdx,
      (congrArg (fun x : State => x.notifications.length) h.state).trans List.length_mapIdx⟩
    (fun k => ?_) fun e => ?_, fun k _ e => ?_⟩
  · rw [(congrArg (fun x : State => x.ipc.endpointAt k) h.state).trans
      (putCaps_objects s s'.caps k).1]
    split
    · rename_i hr
      exact .inr ⟨rfl, congrArg Option.isSome (owner_released hr)⟩
    · exact .inl rfl
  · exact (congrArg (fun x : State => (x.recordAt 0).state) h.state :).symm.trans e
  · rw [(congrArg (fun x : State => x.waits.notificationAt k) h.state).trans
      (putCaps_objects s s'.caps k).2, e]
    split <;> rfl

/-- **Inner steps to `a`, releases to `b`, inner steps to `d` and the write of the progress keep the
invariants**, before sub-step 6c of the destruction of the process of slot `i`, when the invariants
of the layers hold of `b`. From a state that satisfies `State.PartsHold` this takes besides that
both runs fade, that no empty slot of a table gets filled, that every slot that the new cursor
passes is empty of what the phase scans, and that the thread serves nothing and runs on no context
of another once phase 5 is over. -/
theorem keeps_released (hs : s.Holds) (ho : s.occupied .process i = true)
    (hq : (s.recordAt i).progress = some q) (h1 : Inner s a) (h : Released a b)
    (layers : b.LayersHold) (h2 : Inner b d) (stage : q.stage < 8 ∧ p.stage < 8)
    (within : s.cursorWithin p = true)
    (rest : s.PartsHold → Runs s a ∧ Runs b d ∧
      (∀ r k, (s.caps.state.view r k).filled = false → (b.caps.state.view r k).filled = false) ∧
      (∀ n k, n ≤ 5 → ({ s.recordAt i with progress := some p } : Record).passed n k = true →
        (s.recordAt i).passed n k = true ∨ scanGone s i n k ∨
          scanGone (d.setProgress i p) i n k) ∧
      (6 ≤ p.stage → ∀ t ∈ s.threadOf (s.processRef i),
        (d.ipc.replyAt t).serving = none ∧ (d.ledger.state.recordAt t).source = none)) :
    Keeps s (d.setProgress i p) := by
  obtain ⟨k1, k2, -, -, -, k6, k7, k8, k9, k10, -, -⟩ := id hs
  have hi := occupied_lt ho
  have hd := dying_of_progress k2 ho hq
  obtain ⟨p1, p2, p3⟩ := plansAt k10 ho hd hq
  let view : State → State := fun x => { x with
    caps := s.caps, ledger := s.ledger, endpoints := s.endpoints, threads := s.threads
    dispatch := s.dispatch, notifications := s.notifications, waiting := s.waiting
    deadlines := s.deadlines }
  have e : view d = s := (congrArg view h2.frame :).trans
    ((congrArg view h.state :).trans (congrArg view h1.frame :))
  have A : Acts s (d.setProgress i p) i := Acts.trans (h1.acts i) (Acts.trans (h.acts i)
    (Acts.trans (h2.acts i) (acts_setProgress d i p)))
  have hl : i < d.processes.length := Nat.lt_of_lt_of_eq (record_shaped k1 ho).1
    (congrArg (fun x : State => x.processes.length) e :).symm
  have hr : (d.setProgress i p).recordAt i = { s.recordAt i with progress := some p } :=
    (recordAt_setProgress hl p i).trans ((ite_eq_left rfl).trans
      (congrArg (fun x : State => { x.recordAt i with progress := some p }) e :))
  have hd' : ((d.setProgress i p).recordAt i).state = .dying := (congrArg Record.state hr).trans hd
  have g := stage_eq hd hq
  have g' := stage_eq hd' (congrArg Record.progress hr)
  have spaces : (d.setProgress i p).spaceAt = s.spaceAt := (congrArg State.spaceAt e :)
  have n := Acts.nine A hs (fun _ => by
      have hm := k2 i hi ho
      rw [hr]
      simp only [Record.matched, Bool.and_eq_true] at hm ⊢
      exact ⟨⟨⟨⟨hm.1.1.1.1, by simp [hd]⟩, hm.1.1.2⟩, hm.1.2⟩, hm.2⟩)
    (fun x => absurd (congrArg Record.watches hr) x)
    (fun x => absurd (hd.symm.trans (k8 i hi x)) (by simp))
    (Acts.spacesMatch A k9 (congrArg State.asids e :) (congrArg State.addressSpaces e :)
      fun _ => by omega) (fun j _ => by rw [spaces])
    (fun _ => by
      rw [spaces, g']
      exact ⟨p1.trans (decide_eq_decide.2 (by omega)), fun _ => ⟨p2, fun x =>
        absurd (congrArg Progress.stage (p3 x)) (show ¬q.stage = 8 by omega)⟩⟩)
    (h2.layers layers :)
  refine ⟨n, fun hp => ?_⟩
  obtain ⟨n2, n3, n4, n5, n8, n9, n10, n11, n12⟩ := n
  obtain ⟨R1, R2, views, scans, six⟩ := rest hp
  have F : Fades s (d.setProgress i p) := Fades.trans R1.fades (Fades.trans h.runs.fades
    (Fades.trans R2.fades (fades_record d i (fun _ => ⟨rfl, rfl, rfl, rfl⟩) fun x =>
      absurd (hd'.symm.trans x) (by simp))))
  have views' : ∀ r k, (s.caps.state.view r k).filled = false →
      ((d.setProgress i p).caps.state.view r k).filled = false := fun r k x =>
    (congrArg (fun y : State => (y.caps.state.view r k).filled) h2.frame :).trans (views r k x)
  have shaped : s.recordShaped ((d.setProgress i p).recordAt i) = true := by
    have hm := (record_shaped k1 ho).2.2
    rw [hr]
    simp only [State.recordShaped, Bool.and_eq_true] at hm ⊢
    exact ⟨⟨hm.1.1, within⟩, hm.2⟩
  refine ⟨Acts.wellFormed A F k1 ⟨(congrArg (fun x : State => x.spaces.length) e :),
      (congrArg (fun x : State => x.asids.length) e :),
      (congrArg (fun x : State => x.addressSpaces.length) e :)⟩
      (.inr ⟨ho, shaped⟩) fun k hk x => ?_, n2, n3, n4, n5,
    Acts.threadsRemoved A F k1 k6 fun x => absurd (hd.symm.trans x) (by simp),
    Acts.swept A F k7 n8 n4 n10 n12 views'
      (fun j _ => ⟨by rw [spaces], (congrArg (fun x : State => x.pool.chainAt j) e :)⟩) fun _ =>
      Fades.sweptAt F (k7 i hi ho).1 ho n8 n4 n10 n12 views' (fun n k hn x => ?_)
        (fun x => six (g' ▸ x)) (fun x => by omega) fun x => by omega,
    n8, n9, n10, n11, n12⟩
  · have x : b.occupied .notification k = false :=
      (congrArg (fun y : State => y.occupied .notification k) h2.frame :).symm.trans x
    refine R2.cleared k x ?_
    by_cases hn : releasedAt a.table b.table .notification k = true
    · exact (congrArg (fun y : State => y.waits.notificationAt k) h.state).trans
        ((putCaps_objects a b.caps k).2.trans (ite_eq_left hn))
    · have x : a.occupied .notification k = false :=
        (congrArg Option.isSome (h.sheds.same (Bool.eq_false_iff.2 hn)).1).symm.trans x
      have x' : s.occupied .notification k = false :=
        (congrArg (fun y : State => y.occupied .notification k) h1.frame :).symm.trans x
      exact h.runs.cleared k x (R1.cleared k x' (k1.2.2.2.1 k hk x'))
  · rcases scans n k hn (hr ▸ x) with x | x | x
    · exact .inl x
    · exact .inr (Fades.gone F views' x)
    · exact .inr x

/-! ## The waits on a drained object -/

/-- A call or a receive on the endpoint of slot `k`, as the waits component has it. -/
theorem source_of_flight (S : Synced s) (hI : s.ipc.InFlightHeld s.homeAt) {x : Nat}
    (hf : s.ipc.InFlight x) (hk : (s.ipc.waitAt x).source.slot.toNat = k) :
    ((s.waits.waitAt x).kind = .call ∨ (s.waits.waitAt x).kind = .receive) ∧
      (s.waits.waitAt x).source = some (s.refAt .endpoint k) := by
  have hx : x < s.table.capacity .thread := Ipc.IpcStateLemmas.lt_of_kind S.calls.1
    (by rcases hf with h | h <;> rw [h] <;> decide)
  have al := kind_of_aligned S.aligned x
  have hr := (refAt_of_named ((named_eq (s := s) (k := .endpoint) rfl _).trans (hI x hx hf).1)).1
  rw [hk] at hr
  have hw : (s.waits.waitAt x).kind = .call ∨ (s.waits.waitAt x).kind = .receive :=
    hf.imp al.2.1.1 al.2.2.1
  refine ⟨hw, ?_⟩
  have g := S.waits.2.2.2.2.2.1 x hx
  have e : (s.ipc.waitAt x).source = (s.waits.waitAt x).source.getD ⟨0, 0, 0⟩ :=
    congrArg Ipc.WaitRecord.source (aligned_all S.aligned x)
  have h : (s.waits.waitAt x).source.isSome = true := by
    rcases hw with h | h <;>
      simp only [Waits.State.kindMatches, h, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
        reduceCtorEq, false_or] at g
    · exact g.2.1
    · exact g.2.1.1
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 h
  rw [ho, Option.getD_some] at e
  rw [ho, hr, e]

/-- The thread whose wait one `drain_step` ends waits in a call or in a receive. -/
theorem flight_of_drain (S : Synced s) (hk : s.occupied .endpoint k = true) {c : Nat}
    (h : (s.ipc.endpointAt k).receiver = some c ∨
      (s.ipc.endpointAt k).receiver = none ∧ (s.ipc.endpointAt k).first = some c ∨
      (s.ipc.endpointAt k).receiver = none ∧ (s.ipc.endpointAt k).first = none ∧
        s.ipc.servedCall? (s.refAt .endpoint k) k = some c) : s.ipc.InFlight c := by
  rcases h with h | ⟨-, h⟩ | ⟨-, -, h⟩
  · exact .inr (receive_of_receiver S h)
  · have q := Ipc.QueueLemmas.queueOk_of_linked (S.calls.2.2.2.1.1 k (occupied_lt hk))
    exact .inl (call_of_queue S (List.mem_of_mem_head? (q.first.symm.trans h))).2
  · unfold Ipc.State.servedCall? at h
    dsimp only at h
    split at h
    · split at h
      · rename_i e
        rw [Option.some.injEq] at h
        rw [h] at e
        simp only [Bool.and_eq_true, beq_iff_eq] at e
        have hc : (s.ipc.replyAt c).call ≠ .none := by rw [e.1.2]; decide
        exact .inl ((S.calls.2.2.2.2.2.1 c (Ipc.IpcStateLemmas.lt_of_call S.calls.1 hc)).1.1 hc)
      · cases h
    · cases h

/-- **No wait is left on an endpoint** without a receiver, without a queued call and without a call
that its bound thread serves; so it is drained. -/
theorem idle_endpoint (S : Synced s) (hI : s.ipc.InFlightHeld s.homeAt)
    (hk : s.occupied .endpoint k = true) (h1 : (s.ipc.endpointAt k).receiver = none)
    (h2 : (s.ipc.endpointAt k).first = none)
    (h3 : s.ipc.servedCall? (s.refAt .endpoint k) k = none) :
    (∀ x, s.ipc.InFlight x → (s.ipc.waitAt x).source.slot.toNat ≠ k) ∧ s.drainedAt k = true := by
  have key : ∀ x, s.ipc.InFlight x → (s.ipc.waitAt x).source.slot.toNat ≠ k := fun x hf e => by
    have hx : x < s.ipc.threadCapacity := Ipc.IpcStateLemmas.lt_of_kind S.calls.1
      (by rcases hf with h | h <;> rw [h] <;> decide)
    rcases hf with hc | hc
    · have h := (S.calls.2.2.2.2.2.1 x hx).1.2 hc
      cases hr : (s.ipc.replyAt x).call with
      | none => exact h hr
      | queued =>
        have q := Ipc.QueueLemmas.queueOk_of_linked (S.calls.2.2.2.1.1 k (occupied_lt hk))
        have hm := q.covers x hx hr (beq_iff_eq.2 e)
        rw [List.head?_eq_none_iff.1 (q.first.symm.trans h2)] at hm
        cases hm
      | delivered =>
        have hv := (S.calls.2.2.2.2.2.2.2.1 x hx).2 hr
        have hl := S.live.2 x hx hr
        have hs := (refAt_of_named
          ((named_eq (s := s) (k := .endpoint) rfl _).trans (hI x hx (.inl hc)).1)).1
        rw [e] at hl hs
        unfold Ipc.State.serverOf at hv
        rw [e] at hv
        simp only [Ipc.State.servedCall?, hv, hl, hr, ← hs, beq_self_eq_true, Bool.and_self,
          ↓reduceIte, reduceCtorEq] at h3
    · have h := (S.calls.2.2.2.2.1.2 x hx hc).2
      rw [e, h1] at h
      cases h
  refine ⟨key, ?_⟩
  simp only [State.drainedAt, h1, h2, Option.isNone_none, Bool.true_and, List.all_eq_true,
    List.mem_range, Bool.not_eq_true']
  refine fun x _ => Bool.eq_false_iff.2 fun e => ?_
  simp only [Bool.and_eq_true, beq_iff_eq] at e
  exact key x (.inl e.1.1) (by rw [e.2, refAt_slot (occupied_lt hk)])

/-! ## The phases 1 to 4 -/

/-- What a step of the phases 1 to 4 on the process of slot `i` runs before it writes the progress
`p`: inner steps to `a`, which end the waits `l`, and releases to `b`; nothing in phase 1 and no
release in phase 3. The invariants of the layers hold of `b`, and no capability table changes. The
part `parts` is from a state that satisfies `State.PartsHold`: each wait that ends is one that the
step may end, with `PeerClosed` unless it is on a wait set; no wait is left on an object that is
released; and what the cursor newly passes is empty of what the phase scans. -/
structure DrainRun (s a b : State) (i : Nat) (p : Progress) : Prop where
  inner : Inner s a
  released : Released a b
  layers : b.LayersHold
  tables : b.caps.tables = s.caps.tables
  still : ((s.recordAt i).stage = 1 → b = s) ∧ ((s.recordAt i).stage = 3 → b = a)
  stage : p.stage ≤ 5
  within : s.cursorWithin p = true
  parts : s.PartsHold → ∃ l, Synced a ∧ Ends s a l ∧
    (∀ e ∈ l, e.woken = true ∧ mayEnd s i e.thread = true ∧
      ((s.waits.waitAt e.thread).kind ≠ .waitSet → e.results = some (.only .peerClosed))) ∧
    (∀ k, releasedAt a.table b.table .endpoint k = true →
      ∀ x, a.ipc.InFlight x → (a.ipc.waitAt x).source.slot.toNat ≠ k) ∧
    (∀ k, releasedAt a.table b.table .notification k = true →
      ∀ x, .waiters k ∉ a.waits.queuesOf x) ∧
    ∀ n k, n ≤ 5 → ({ s.recordAt i with progress := some p } : Record).passed n k = true →
      (s.recordAt i).passed n k = true ∨ scanGone s i n k ∨ scanGone (b.setProgress i p) i n k

/-- The slots that a scan from `c` newly passes: those of its phase below the new cursor `c'`, all
up to the capacity `m` when the next phase begins. -/
private theorem passed_scan {r : Record} {n c c' m j : Nat} (hd : r.state = .dying)
    (hq : r.progress = some q) (h : q.stage = n ∧ ∀ k, q.beyond k = decide (k < c))
    (h' : p.stage = n ∧ (∀ k, p.beyond k = decide (k < c')) ∨
      p.stage = n + 1 ∧ (∀ k, p.beyond k = false) ∧ m ≤ c')
    (hp : ({ r with progress := some p } : Record).passed j k = true) :
    r.passed j k = true ∨ j = n ∧ c ≤ k ∧ (k < m → k < c') := by
  simp only [Record.passed, Record.stage, hd, hq, Option.map_some, Option.getD_some,
    Option.any_some, h.1, h.2, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at hp ⊢
  rcases h' with ⟨e, h'⟩ | ⟨e, h', hm⟩ <;>
    simp only [e, h', decide_eq_true_eq, Bool.false_eq_true, and_false, or_false] at hp <;> omega

/-- The same for a step that goes on at slot `c'` of its phase. -/
private theorem passed_hit {r : Record} {n c c' j : Nat} (hd : r.state = .dying)
    (hq : r.progress = some q) (h : q.stage = n ∧ ∀ k, q.beyond k = decide (k < c))
    (h' : p.stage = n ∧ ∀ k, p.beyond k = decide (k < c'))
    (hp : ({ r with progress := some p } : Record).passed j k = true) :
    r.passed j k = true ∨ j = n ∧ c ≤ k ∧ k < c' :=
  (passed_scan (m := k + 1) hd hq h (.inl h') hp).imp_right fun ⟨a, b, c⟩ =>
    ⟨a, b, c (Nat.lt_succ_self k)⟩

/-- A step without a release, when nothing but what `inner` allows has happened. -/
private theorem run_still (layers : s.LayersHold) (n : Inner s a)
    (one : (s.recordAt i).stage = 1 → a = s) (stage : p.stage ≤ 5)
    (within : s.cursorWithin p = true)
    (parts : s.PartsHold → ∃ l, Synced a ∧ Ends s a l ∧
      (∀ e ∈ l, e.woken = true ∧ mayEnd s i e.thread = true ∧
        ((s.waits.waitAt e.thread).kind ≠ .waitSet → e.results = some (.only .peerClosed))) ∧
      ∀ n k, n ≤ 5 → ({ s.recordAt i with progress := some p } : Record).passed n k = true →
        (s.recordAt i).passed n k = true ∨ scanGone s i n k) : DrainRun s a a i p where
  inner := n
  released := .refl a
  layers := n.layers layers
  tables := (congrArg (fun x : State => x.caps.tables) n.frame :)
  still := ⟨one, fun _ => rfl⟩
  stage := stage
  within := within
  parts hp := by
    obtain ⟨l, h1, h2, h3, h4⟩ := parts hp
    have no : ∀ q k, releasedAt a.table a.table q k = true → False := fun q k h => by
      rw [released_of_marks (fun _ _ => rfl)] at h; cases h
    exact ⟨l, h1, h2, h3, fun k h => (no _ k h).elim, fun k h => (no _ k h).elim,
      fun n k hn h => (h4 n k hn h).imp_right .inl⟩

/-- The progress after a scan that finds nothing. -/
private theorem scanned_spec {here : Nat → Progress} {next : Progress} {n m c : Nat}
    (h : ∀ c, (here c).stage = n ∧ ∀ k, (here c).beyond k = decide (k < c))
    (h' : next.stage = n + 1 ∧ ∀ k, next.beyond k = false)
    (hw : ∀ c, c ≤ m → s.cursorWithin (here c) = true) (hw' : s.cursorWithin next = true) :
    ((scanned m c here next).stage = n ∧
        (∀ k, (scanned m c here next).beyond k = decide (k < c + SCAN_BATCH)) ∨
      (scanned m c here next).stage = n + 1 ∧ (∀ k, (scanned m c here next).beyond k = false) ∧
        m ≤ c + SCAN_BATCH) ∧ s.cursorWithin (scanned m c here next) = true := by
  unfold scanned
  split
  · exact ⟨.inl (h _), hw _ (by omega)⟩
  · exact ⟨.inr ⟨h'.1, h'.2, by omega⟩, hw'⟩

/-- A call or a receive on an endpoint of a list is one that the phase of the list may end. -/
private theorem mayEnd_call (S : Synced s) (hI : s.ipc.InFlightHeld s.homeAt) {x : Nat}
    (hf : s.ipc.InFlight x) (hk : (s.ipc.waitAt x).source.slot.toNat = k)
    (h : (s.recordAt i).stage = 2 ∧ k ∈ ownEndpoints s i ∨
      (s.recordAt i).stage = 3 ∧ k ∈ boundEndpoints s i) : mayEnd s i x = true := by
  obtain ⟨h1, h2⟩ := source_of_flight S hI hf hk
  have h1 : ((s.waits.waitAt x).kind == .call || (s.waits.waitAt x).kind == .receive) = true := by
    rcases h1 with h | h <;> rw [h] <;> rfl
  unfold mayEnd
  rcases h with ⟨hg, hm⟩ | ⟨hg, hm⟩ <;>
    simp only [hg, h1, h2, Option.any_some, Bool.true_and, Bool.or_eq_true]
  · exact .inl (List.any_eq_true.2 ⟨k, hm, beq_self_eq_true _⟩)
  · exact List.any_eq_true.2 ⟨k, hm, beq_self_eq_true _⟩

/-- A step that writes its progress alone. -/
private theorem run_idle (hs : s.Holds) (stage : p.stage ≤ 5) (within : s.cursorWithin p = true)
    (scans : s.PartsHold → ∀ n k, n ≤ 5 →
      ({ s.recordAt i with progress := some p } : Record).passed n k = true →
        (s.recordAt i).passed n k = true ∨ scanGone s i n k) : DrainRun s s s i p := by
  have k12 := hs.2.2.2.2.2.2.2.2.2.2.2
  refine run_still k12 (.refl (booked_of_layers k12)) (fun _ => rfl) stage within fun hp => ?_
  have S := synced_of_holds hs hp
  exact ⟨[], S, Ends.refl S.sizes.1 S.calls.2.2.2.2.2.2.2.1, fun _ h =>
    absurd h List.not_mem_nil, scans hp⟩

/-- One `drain_step` that ends a wait: the cursor stays at its endpoint. -/
private theorem run_more (hs : s.Holds) (hd : (s.recordAt i).state = .dying)
    (hq : (s.recordAt i).progress = some q) {c e n : Nat} {s1 : State}
    (h : s.drainStep (s.refAt .endpoint e) now = .ok (s1, .more))
    (hoe : s.occupied .endpoint e = true)
    (g : q.stage = n ∧ ∀ k, q.beyond k = decide (k < c))
    (g' : p.stage = n ∧ ∀ k, p.beyond k = decide (k < e)) (within : s.cursorWithin p = true)
    (hm : n = 2 ∧ e ∈ ownEndpoints s i ∨ n = 3 ∧ e ∈ boundEndpoints s i)
    (gone : ∀ k, c ≤ k → k < e → scanGone s i n k) : DrainRun s s1 s1 i p := by
  have hg := (stage_eq hd hq).trans g.1
  have k12 := hs.2.2.2.2.2.2.2.2.2.2.2
  refine run_still k12 (inner_calls (t := 0) (booked_of_layers k12) hs.1.1.2.2.2.2.2.2.1
    (.inr (.inl ⟨_, _, h⟩))) (fun h => by omega) (by omega) within fun hp => ?_
  have S := synced_of_holds hs hp
  obtain ⟨_, _, h', ⟨y, rfl, g1, g2, S1, E⟩ | ⟨rfl, -⟩⟩ := drainStep_synced S hoe now <;>
    obtain ⟨rfl, x⟩ := Prod.mk.inj (Except.ok.inj (h.symm.trans h'))
  · refine ⟨_, S1, E, fun y hy => ?_, fun j k _ h => ?_⟩
    · obtain rfl := List.mem_singleton.1 hy
      exact ⟨rfl, mayEnd_call S hp.1.2.2.2.2.2.2.2.2.2.2.1 (flight_of_drain S hoe g1) g2
        (hm.imp (.imp_left hg.trans) (.imp_left hg.trans)), fun _ => rfl⟩
    · refine (passed_hit hd hq g g' h).imp_right ?_
      rintro ⟨rfl, h1, h2⟩
      exact gone k h1 h2
  · cases x

/-- **What a step of the phases 1 to 4 has run.** -/
theorem drain_run (hs : s.Holds) (ho : s.occupied .process i = true) {target : Nat} {x : Step}
    (hq : (s.recordAt i).progress = some q) (h4 : q.stage ≤ 4)
    (h : Advanced s target i now q s' x) :
    ∃ a b p, s' = b.setProgress i p ∧ DrainRun s a b i p := by
  obtain ⟨k1, k2, -, -, -, -, k7, -, -, -, -, k12⟩ := id hs
  have hi := occupied_lt ho
  have hd := dying_of_progress k2 ho hq
  have hb := booked_of_layers k12
  have hg := stage_eq hd hq
  have hlen : s.threads.length = s.table.capacity .thread := k1.1.2.2.2.2.2.2.1
  have syn := synced_of_holds hs
  have low : ∀ {n k}, n ≤ 1 → scanGone s i n k := fun {n k} hn => by
    match n, hn with
    | 0, _ | 1, _ => exact trivial
  -- The slots that phase 3 examines and that are not bound elsewhere are of no endpoint that
  -- binds the thread: phase 2 has passed them.
  have bound : 3 ≤ q.stage → ∀ {t k}, s.threadOf (s.processRef i) = some t →
      s.boundElsewhere (s.processRef i) (s.threadRef t) k = false → scanGone s i 3 k := by
    intro h3 t k ht hf hk hok u hu hbd
    obtain rfl := Option.some.inj (ht.symm.trans hu)
    have hn := (k7 i hi ho).1.1 k hk (passed_of_lt (by rw [hg]; omega))
    have hn : s.ownedBy (s.processRef i) .endpoint k = false := hn
    have hok : (s.ownerAt .endpoint k).isSome = true := hok
    simp [State.boundElsewhere, hn, hok, hbd] at hf
  cases h with
  | devices =>
    refine ⟨s, s, _, rfl, run_idle hs (by decide) (decide_eq_true (Nat.zero_le _))
      fun _ n k _ h => ?_⟩
    refine (passed_scan (c := 0) (c' := 0) (m := 0) hd hq ⟨rfl, fun _ => by simp [Progress.beyond]⟩
      (.inr ⟨rfl, fun _ => by simp [Progress.beyond], Nat.le_refl 0⟩) h).imp_right fun h => ?_
    exact low (Nat.le_of_eq h.1)
  | @endpoints c hn =>
    obtain ⟨g1, g2⟩ := scanned_spec (s := s) (m := s.table.capacity .endpoint) (c := c) (n := 2)
      (here := .endpoints) (next := .bindings 0) (fun _ => ⟨rfl, fun _ => rfl⟩)
      ⟨rfl, fun _ => by simp [Progress.beyond]⟩ (fun _ h => decide_eq_true h)
      (decide_eq_true (Nat.zero_le _))
    refine ⟨s, s, _, rfl, run_idle hs (by rcases g1 with h | h <;> omega) g2 fun _ n k _ h => ?_⟩
    refine (passed_scan hd hq ⟨rfl, fun _ => rfl⟩ g1 h).imp_right ?_
    rintro ⟨rfl, h1, h2⟩ hk
    exact scan_none.1 hn k h1 hk (h2 hk)
  | @endpointMore c e s1 hf h2 =>
    obtain ⟨f1, f2, -, f4, f5⟩ := scan_some.1 hf
    exact ⟨s1, s1, _, rfl, run_more hs hd hq h2 (congrArg Option.isSome (beq_iff_eq.1 f4))
      ⟨rfl, fun _ => rfl⟩ ⟨rfl, fun _ => rfl⟩ (decide_eq_true (Nat.le_of_lt f2))
      (.inl ⟨rfl, List.mem_filter.2 ⟨List.mem_range.2 f2, f4⟩⟩) fun k h1 h2 _ => f5 k h1 h2⟩
  | @endpointDrained c e bd s1 s2 s3 hf h2 h3 h5 =>
    obtain ⟨f1, f2, -, f4, f5⟩ := scan_some.1 hf
    have hoe : s.occupied .endpoint e = true := congrArg Option.isSome (beq_iff_eq.1 f4)
    have n1 := inner_calls (t := 0) hb hlen (.inr (.inl ⟨_, _, h2⟩))
    have n2 := n1.trans (inner_waits n1.booked (.inr (.inr (.inl ⟨_, _, h3⟩))))
    obtain ⟨R, T, G⟩ := released_of_step h5
    have hn : (s.refAt .endpoint e).slot.toNat = e := refAt_slot f2
    have N : ¬2 = 1 ∧ ¬2 = 3 := by decide
    have L : 2 ≤ 5 := by decide
    refine ⟨s2, s3, _, rfl, n2, R, layers_release (n2.layers k12) h5,
      T.trans (congrArg (fun x : State => x.caps.tables) n2.frame :),
      ⟨fun h => absurd (hg.symm.trans h) N.1, fun h => absurd (hg.symm.trans h) N.2⟩, L,
      decide_eq_true f2, fun hp => ?_⟩
    have S := syn hp
    obtain ⟨_, _, h2', ⟨_, rfl, -⟩ | ⟨rfl, rfl, g1, g2, g3⟩⟩ := drainStep_synced S hoe now <;>
      obtain ⟨rfl, g⟩ := Prod.mk.inj (Except.ok.inj (h2.symm.trans h2'))
    · cases g
    obtain rfl : bd = _ := Ipc.DrainResult.drained.inj g
    have hI := hp.1.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨_, l, h3', S2, E, -, hl, -⟩ := drain_endpoint (ep := s1.refAt .endpoint e) S
      (k1.2.2.2.2 e f2 hoe)
    obtain rfl := Except.ok.inj (h3.symm.trans h3')
    have F := Ends.fades S S2 E n2
    refine ⟨l, S2, E, fun y hy => ?_, fun k hr x hx => ?_, fun k hr => ?_, fun n k _ h => ?_⟩
    · obtain ⟨w1, w2, j, z, -, ⟨w3, w4⟩, -⟩ := hl y hy
      rw [w1]
      refine ⟨w2, ?_, fun h => absurd w3 h⟩
      obtain ⟨r, hr, w4⟩ := (Option.any_eq_true _ _).1 w4
      rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at w4
      have hj := (Waits.WaitStateLemmas.lt_of_registration hr).2
      rw [(Waits.WaitStateLemmas.thread_shape S.waits.1 _).2.2.2.2.1] at hj
      unfold mayEnd
      simp only [show (s1.recordAt i).stage = 2 from hg, Bool.or_eq_true, Bool.and_eq_true,
        beq_iff_eq]
      exact .inr ⟨w3, List.any_eq_true.2 ⟨j, List.mem_range.2 hj, by
        rw [hr]; exact List.any_eq_true.2 ⟨e, List.mem_filter.2 ⟨List.mem_range.2 f2, f4⟩,
          beq_iff_eq.2 w4.2.symm⟩⟩⟩
    · rw [G, decide_eq_true_eq, hn] at hr
      obtain ⟨g4, g5⟩ := F.through x (by rcases hx with h | h <;> rw [h] <;> rfl)
      rw [g5, hr.2]
      exact (idle_endpoint S hI hoe g1 g2 g3).1 x (by unfold Ipc.State.InFlight at hx ⊢; rwa [← g4])
    · rw [G, decide_eq_true_eq] at hr
      exact absurd hr.1 (by decide)
    · refine (passed_hit (p := .endpoints (e + 1)) hd hq ⟨rfl, fun _ => rfl⟩ ⟨rfl, fun _ => rfl⟩
        h).imp_right ?_
      rintro ⟨rfl, h1, h2⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h2) with h2 | rfl
      · exact .inl fun _ => f5 k h1 h2
      · refine .inr fun _ => ?_
        unfold State.owns
        rw [show (s3.setProgress i (.endpoints (k + 1))).ownerAt .endpoint k = none from
          (owner_released (s := s2) (s' := s3) (q := .endpoint) (k := k)
            (by rw [G, hn]; exact decide_eq_true ⟨rfl, rfl⟩) :)]
        rfl
  | @bindings c t ht hn =>
    obtain ⟨g1, g2⟩ := scanned_spec (s := s) (m := s.table.capacity .endpoint) (c := c) (n := 3)
      (here := .bindings) (next := .notifications 0) (fun _ => ⟨rfl, fun _ => rfl⟩)
      ⟨rfl, fun _ => by simp [Progress.beyond]⟩ (fun _ h => decide_eq_true h)
      (decide_eq_true (Nat.zero_le _))
    refine ⟨s, s, _, rfl, run_idle hs (by rcases g1 with h | h <;> omega) g2 fun _ n k _ h => ?_⟩
    refine (passed_scan hd hq ⟨rfl, fun _ => rfl⟩ g1 h).imp_right ?_
    rintro ⟨rfl, h1, h2⟩ hk
    exact bound (Nat.le_refl 3) ht (scan_none.1 hn k h1 hk (h2 hk)) hk
  | @bindingMore c t e s1 ht hf h2 =>
    obtain ⟨f1, f2, -, f4, f5⟩ := scan_some.1 hf
    have f4' := f4
    simp only [State.boundElsewhere, Bool.and_eq_true] at f4'
    exact ⟨s1, s1, _, rfl, run_more hs hd hq h2 f4'.1.1 ⟨rfl, fun _ => rfl⟩ ⟨rfl, fun _ => rfl⟩
      (decide_eq_true (Nat.le_of_lt f2)) (.inr ⟨rfl, List.mem_filter.2 ⟨List.mem_range.2 f2, by
        rw [ht, Option.any_some]; exact f4⟩⟩) fun k h1 h2 => bound (Nat.le_refl 3) ht (f5 k h1 h2)⟩
  | @bindingDrained c t e bd s1 ht hf h2 =>
    obtain ⟨f1, f2, -, f4, f5⟩ := scan_some.1 hf
    have f4' := f4
    simp only [State.boundElsewhere, Bool.and_eq_true] at f4'
    have hoe : s.occupied .endpoint e = true := f4'.1.1
    have n1 := inner_calls (t := 0) hb hlen (.inr (.inl ⟨_, _, h2⟩))
    have N : ¬3 = 1 := by decide
    have L : 3 ≤ 5 := by decide
    refine ⟨s1, s1, _, rfl, run_still k12 n1 (fun h => absurd (hg.symm.trans h) N) L
      (decide_eq_true f2) fun hp => ?_⟩
    have S := syn hp
    obtain ⟨_, _, h2', ⟨_, rfl, -⟩ | ⟨rfl, rfl, g1, g2, g3⟩⟩ := drainStep_synced S hoe now <;>
      obtain ⟨rfl, g⟩ := Prod.mk.inj (Except.ok.inj (h2.symm.trans h2'))
    · cases g
    refine ⟨[], S, Ends.refl S.sizes.1 S.calls.2.2.2.2.2.2.2.1, fun _ h =>
      absurd h List.not_mem_nil, fun n k _ h => ?_⟩
    refine (passed_hit (p := .bindings (e + 1)) hd hq ⟨rfl, fun _ => rfl⟩ ⟨rfl, fun _ => rfl⟩
      h).imp_right ?_
    rintro ⟨rfl, h1, h2⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h2) with h2 | rfl
    · exact bound (Nat.le_refl 3) ht (f5 k h1 h2)
    · exact fun _ _ _ _ _ => (idle_endpoint S hp.1.2.2.2.2.2.2.2.2.2.2.1 hoe g1 g2 g3).2
  | @notifications c hn =>
    obtain ⟨g1, g2⟩ := scanned_spec (s := s) (m := s.table.capacity .notification) (c := c)
      (n := 4) (here := .notifications) (next := .table 0) (fun _ => ⟨rfl, fun _ => rfl⟩)
      ⟨rfl, fun _ => by simp [Progress.beyond]⟩ (fun _ h => decide_eq_true h)
      (decide_eq_true (slots_pos k12).1)
    refine ⟨s, s, _, rfl, run_idle hs (by rcases g1 with h | h <;> omega) g2 fun _ n k _ h => ?_⟩
    refine (passed_scan hd hq ⟨rfl, fun _ => rfl⟩ g1 h).imp_right ?_
    rintro ⟨rfl, h1, h2⟩ hk
    exact scan_none.1 hn k h1 hk (h2 hk)
  | @notification c e s1 s2 hf h2 h3 =>
    obtain ⟨f1, f2, -, f4, f5⟩ := scan_some.1 hf
    have hoe : s.occupied .notification e = true := congrArg Option.isSome (beq_iff_eq.1 f4)
    have n1 := inner_waits hb (.inr (.inr (.inl ⟨_, _, h2⟩)))
    obtain ⟨R, T, G⟩ := released_of_step h3
    have hn : (s.refAt .notification e).slot.toNat = e := refAt_slot f2
    have N : ¬4 = 1 ∧ ¬4 = 3 := by decide
    have L : 4 ≤ 5 := by decide
    refine ⟨s1, s2, _, rfl, n1, R, layers_release (n1.layers k12) h3,
      T.trans (congrArg (fun x : State => x.caps.tables) n1.frame :),
      ⟨fun h => absurd (hg.symm.trans h) N.1, fun h => absurd (hg.symm.trans h) N.2⟩, L,
      decide_eq_true f2, fun hp => ?_⟩
    have S := syn hp
    obtain ⟨_, l, h2', S1, E, hl, hw, -⟩ := drain_notification S (n := s.refAt .notification e)
      ((liveNotification_eq_named _).trans (named_refAt k12.2.1.1.1 hoe))
    obtain rfl := Except.ok.inj (h2.symm.trans h2')
    rw [hn] at hl hw
    refine ⟨l, S1, E, fun y hy => ?_, fun k hr => ?_, fun k hr => ?_, fun n k _ h => ?_⟩
    · obtain ⟨w1, w2, w3⟩ := hl y hy
      refine ⟨w1, ?_, fun h => (w3.resolve_right fun w => h w.1).2.2⟩
      have hu : y.thread < s.table.capacity .thread := Nat.lt_of_lt_of_eq
        (Waits.WaitStateLemmas.lt_of_kind (E.ended y hy).pending.1) S.sizes.2.1
      have hm : e ∈ ownNotifications s i := List.mem_filter.2 ⟨List.mem_range.2 f2, f4⟩
      unfold mayEnd
      simp only [show (s.recordAt i).stage = 4 from hg, Bool.or_eq_true, Bool.and_eq_true,
        beq_iff_eq]
      rcases WritesLeaveLemmas.source_of_waiter S hp.2.2.2.2.1 hu w2 with
        ⟨w4, w5⟩ | ⟨w4, j, hj, r, w5, w6⟩
      · exact .inl ⟨w4, by rw [w5]; exact List.any_eq_true.2 ⟨e, hm, beq_self_eq_true _⟩⟩
      · exact .inr ⟨w4, List.any_eq_true.2 ⟨j, List.mem_range.2 hj, by
          rw [w5]; exact List.any_eq_true.2 ⟨e, hm, beq_iff_eq.2 w6.symm⟩⟩⟩
    · rw [G, decide_eq_true_eq] at hr
      exact absurd hr.1 (by decide)
    · rw [G, decide_eq_true_eq, hn] at hr
      rw [hr.2]; exact hw
    · refine (passed_hit (p := .notifications (e + 1)) hd hq ⟨rfl, fun _ => rfl⟩ ⟨rfl, fun _ => rfl⟩
        h).imp_right ?_
      rintro ⟨rfl, h1, h2⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h2) with h2 | rfl
      · exact .inl fun _ => f5 k h1 h2
      · refine .inr fun _ => ?_
        unfold State.owns
        rw [show (s2.setProgress i (.notifications (k + 1))).ownerAt .notification k = none from
          (owner_released (s := s1) (s' := s2) (q := .notification) (k := k)
            (by rw [G, hn]; exact decide_eq_true ⟨rfl, rfl⟩) :)]
        rfl
  | _ => exact absurd h4 (by simp [Progress.stage])

/-- **A step of the phases 1 to 4 keeps the invariants.** -/
theorem drains_holds (hs : s.Holds) (ho : s.occupied .process i = true) {target : Nat} {x : Step}
    (hq : (s.recordAt i).progress = some q) (h4 : q.stage ≤ 4)
    (h : Advanced s target i now q s' x) : Keeps s s' := by
  obtain ⟨a, b, p, rfl, R⟩ := drain_run hs ho hq h4 h
  have hb := booked_of_layers R.layers
  refine keeps_released hs ho hq R.inner R.released R.layers (.refl hb)
    ⟨by omega, Nat.lt_of_le_of_lt R.stage (by decide)⟩ R.within fun hp => ?_
  obtain ⟨l, S, E, -, -, -, scans⟩ := R.parts hp
  exact ⟨runs_of_ends (synced_of_holds hs hp) S E R.inner, .refl b, fun r k => Eq.trans
    (congrArg (fun y => (Capabilities.State.view ⟨b.table, y, b.caps.counts⟩ r k).filled)
      R.tables), scans, fun h => absurd (Nat.le_trans h R.stage) (by decide)⟩

end Krepi.Proofs.Lifecycle.DrainLemmas
