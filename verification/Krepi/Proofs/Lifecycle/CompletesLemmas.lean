module

public import Krepi.Proofs.Lifecycle.LateLemmas
public import Krepi.Proofs.Lifecycle.ReapLemmas
import Krepi.Proofs.Lifecycle.ErrorLemmas
import Krepi.Proofs.Lifecycle.LeaveLemmas
import Krepi.Proofs.Lifecycle.TableLemmas
import Krepi.Proofs.Ipc.IpcStateLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Lifecycle: every step of a destruction completes

- `killed_steps`: a process that is alive leaves Alive by a kill, without a plan, and its steps
  fall; the same for the target of the first `kill` and for an alive child.
- `reaped_left`: the steps left of a target fall with the reap of one of its descendants, and its
  other descendants stay.
- `completes`: a step for a dying target completes (`LateLemmas.Completes`), whatever the state of
  the process that it works on and whatever its phase.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Lifecycle.CompletesLemmas

open Krepi.Spec
open Krepi.Spec.Lifecycle
open Krepi.Spec.Objects (ObjectRef Pool)
open Krepi.SpecProperties.Lifecycle
open Krepi.Proofs.Lifecycle.RelationLemmas Krepi.Proofs.Lifecycle.FrameLemmas
open Krepi.Proofs.Lifecycle.DescentLemmas Krepi.Proofs.Lifecycle.EntryLemmas
open Krepi.Proofs.Lifecycle.KernelLemmas Krepi.Proofs.Lifecycle.AcknowledgeLemmas
open Krepi.Proofs.Lifecycle.LedgerLemmas Krepi.Proofs.Lifecycle.FadesLemmas
open Krepi.Proofs.Lifecycle.CallLemmas Krepi.Proofs.Lifecycle.DrainLemmas
open Krepi.Proofs.Lifecycle.ReapLemmas Krepi.Proofs.Lifecycle.LeaveLemmas
open Krepi.Proofs.Lifecycle.MeasureLemmas Krepi.Proofs.Lifecycle.ProgressLemmas
open Krepi.Proofs.Lifecycle.LateLemmas

variable {s u : State} {i j t w x : Nat} {p q : ObjectRef} {a : Option Nat} {now : UInt64}

/-! ## Steps that keep the tables and the frames -/

private theorem pendingSteps_same (hc : u.table.caps = s.table.caps)
    (ht : u.caps.tables = s.caps.tables) (hr : u.processRef j = s.processRef j) :
    pendingSteps u j = pendingSteps s j := by
  have hv : u.caps.state.view = s.caps.state.view := (congrArg (fun t =>
    ({ s.caps.state with tables := t } : Capabilities.State).view) ht :)
  have hz : u.caps.state.slots = s.caps.state.slots :=
    congrArg (fun c : Objects.Capacities => c.record.capabilitySlots.toNat) hc
  unfold pendingSteps State.pendingAt
  rw [hz, hr, ht, hv]

/-- A step that keeps the capability tables and the frames. -/
private theorem stepped_same (ha : Acts s u w) (hf : Fades s u)
    (ht : u.caps.tables = s.caps.tables) (hp : u.pool = s.pool) : Stepped s u w :=
  ⟨ha, hf, fun j => Nat.le_of_eq (pendingSteps_same ha.roles.caps ht
    (congrFun (SameRoles.reads ha.roles).2.2.2.2.1 j)), fun j => by rw [hp]; exact Nat.le_refl _⟩

private theorem stepped_inner (h : Inner s u) (hf : Fades s u) (w : Nat) : Stepped s u w :=
  stepped_same (h.acts w) hf (congrArg (fun x : State => x.caps.tables) h.frame :)
    (congrArg State.pool h.frame :)

/-- Between two transitions no cursor of a space is in use. -/
private theorem quiet_space (hQ : s.Quiet) (j : Nat) :
    (s.spaceAt j).head.inFlight = false ∧ (s.spaceAt j).untaken = 0 := by
  simp only [State.spaceAt, List.getD_eq_getElem?_getD]
  cases hx : s.spaces[j]? with
  | none => exact ⟨rfl, rfl⟩
  | some x => exact hQ.2 x (List.mem_of_getElem? hx)

/-- No plan is in flight after a step on the process of slot `w` that writes no space. -/
private theorem quiet_spaces (hQ : s.Quiet) (g : Stepped s u w) (hx : u.spaces = s.spaces)
    (hw : (u.recordAt w).progress.any (·.inFlight) = false) : u.Quiet :=
  have e : ∀ j, u.spaceAt j = s.spaceAt j := fun j =>
    congrArg (fun l : List Vm.Space => l.getD j .empty) hx
  quiet_of hQ g.acts.records hw (fun j _ => e j) (by rw [e]; exact quiet_space hQ w)

/-! ## A process that is alive -/

/-- **The kill of a process that is alive succeeds**, for the target of a `kill` and for a child: it
gives no plan, leaves the record of phase 0, and the steps of the process fall. It takes
`State.PartsHold`, and no plan in flight. -/
theorem killed_steps (hs : s.Holds) (hp : s.PartsHold) (hQ : s.Quiet)
    (ho : s.occupied .process w = true) (ha : (s.recordAt w).state = .alive) (now : UInt64) :
    ∃ u x, s.killed w now false = .ok (u, x) ∧ (∀ plan, x ≠ .plan plan) ∧ u.Quiet ∧
      u.recordAt w = (s.recordAt w).leave .kill ∧ u.caps.tables = s.caps.tables ∧
        Stepped s u w ∧ ownSteps u w < ownSteps s w := by
  have hw := hs.1
  have S := synced_of_holds hs hp
  have hb := booked_of_layers hs.2.2.2.2.2.2.2.2.2.2.2
  have hl : w < s.processes.length := Nat.lt_of_lt_of_eq (occupied_lt ho) hw.1.1.symm
  obtain ⟨t, s1, s2, u, l, ht, h1, h2, h3, L⟩ := leave_synced hs hp ho .kill now
  obtain ⟨S1, S2, S3, S'⟩ := L.synced
  have n1 : Inner s s1 := by
    have h1 := h1
    unfold State.endWait at h1
    split at h1 <;> first
      | exact inner_calls hb hw.1.2.2.2.2.2.2.1 (.inl h1)
      | exact inner_waits hb (.inl ⟨t, h1⟩)
  have R := L.removed
  have b2 := R.booked
  have n3 : Inner (s2.modifyRecord w (·.leave .kill)) u := by
    obtain ⟨-, _, _, _, e0, e1, e2, e3⟩ := leave_ok.1 h3
    obtain rfl := Option.some.inj (ht.symm.trans e0)
    obtain rfl := Except.ok.inj (h1.symm.trans e1)
    obtain rfl := Except.ok.inj (h2.symm.trans e2)
    exact inner_notify _ ⟨b2.wellFormed, b2.holds, b2.root⟩ e3
  have f1 : Fades s s1 := by
    rcases L.halted.ended with ⟨m, E, -⟩ | ⟨hp, rfl⟩
    · exact Ends.fades S S1 E n1
    · obtain ⟨-, u1, -, u3, u4, u5, u6⟩ := WaitLemmas.unpaused_effect S hp false
      refine fades_unpaused n1 u1 (S1.sizes.2.1.trans S.sizes.2.1.symm) u3 fun x => ?_
      by_cases hx : x = t
      · subst hx; exact .inr ⟨_, .inl rfl, u5, u6⟩
      · exact .inl (u4 x hx)
  have n2 := inner_removed R
  have hl2 : s2.processes = s.processes :=
    (congrArg State.processes n2.frame :).trans (congrArg State.processes n1.frame :)
  have hr2 : (s2.modifyRecord w (·.leave .kill)).recordAt w = (s.recordAt w).leave .kill :=
    (recordAt_modifyRecord (by rw [hl2]; exact hl) _ w).trans ((ite_eq_left rfl).trans
      (congrArg (fun l : List Record => (l.getD w .cleared).leave .kill) hl2 :))
  have er : u.recordAt w = (s.recordAt w).leave .kill :=
    (congrArg (fun z : State => z.recordAt w) n3.frame :).trans hr2
  have g : Stepped s u w := (((stepped_inner n1 f1 w).trans
    (stepped_inner n2 (fades_removed R) w)).trans (stepped_record s2 w (f := (·.leave .kill))
      (fun _ => ⟨rfl, rfl, rfl, rfl⟩) fun e => by rw [hr2] at e; cases e)).trans
      (stepped_inner n3 (Ends.fades S3 S' L.signals n3) w)
  have hn : (s.recordAt w).progress = none := by
    cases hp : (s.recordAt w).progress with
    | none => rfl
    | some q => exact absurd (ha.symm.trans (dying_of_progress hs.2.1 ho hp)) nofun
  refine ⟨u, _, killed_ok.2 ⟨t, ht, h3, rfl⟩, fun _ => by split <;> exact nofun,
    quiet_spaces hQ g (((congrArg State.spaces n3.frame :).trans
      (congrArg State.spaces n2.frame :)).trans (congrArg State.spaces n1.frame :))
      (by rw [er]; rfl), er, ((congrArg (fun z : State => z.caps.tables) n3.frame :).trans
        (congrArg (fun z : State => z.caps.tables) n2.frame :)).trans
          (congrArg (fun z : State => z.caps.tables) n1.frame :), g, ?_⟩
  have hk : scanSteps s ((s.recordAt w).leave .kill) < scanSteps s (s.recordAt w) := by
    simp [scanSteps, scansLeft, cursorOf, Record.stage, Record.leave, ha, hn, Progress.stage]
  refine g.lt (by rw [stage_alive ha]; decide) (er ▸ ⟨?_, Nat.le_of_lt hk, fun n k e => ?_⟩)
    (.inr (.inl (er ▸ hk)))
  · rw [stage_alive ha]; exact Nat.zero_le _
  · simp [Record.passed, stage_alive ha, hn] at e

/-! ## The reap of a dead child -/

/-- No term of the steps of another process grows with the reap of the process of slot `w`. -/
private theorem falls_reaped (hs : s.Holds) (h : Reaped s u w t x q now)
    (ho : s.occupied .process j = true) (hj : j ≠ w) : Falls s u j := by
  have R := Reaped.reads hs h
  have hf := h.found
  have hg : ∀ {P : Pool} k, P ≠ .process → P ≠ .thread → ¬Gone w t P k := fun k h1 h2 => by
    simp [Gone, h1, h2]
  have hr : u.processRef j = s.processRef j := R.refAt .process j (by simp [Gone, hj])
  have hne : s.processRef j ≠ s.processRef w := fun e =>
    hj (ChainLemmas.processRef_inj (occupied_lt ho) (occupied_lt hf.process) e)
  obtain ⟨-, e1, -, -, -, e2⟩ := fields_of_unchained (R.records j hj)
  have hp : ∀ n k, (u.recordAt j).passed n k = (s.recordAt j).passed n k := fun n k => by
    unfold Record.passed; rw [e1, e2]
  have own : ∀ {P : Pool} k, P ≠ .process → P ≠ .thread →
      u.owns (u.processRef j) P k = s.owns (s.processRef j) P k := fun k h1 h2 => by
    unfold State.owns; rw [hr, R.ownerAt, ite_eq_right (hg k h1 h2)]
  have hc : ∀ P, u.table.capacity P = s.table.capacity P := fun P =>
    congrArg (fun c : Objects.Capacities => c.capacity P) R.caps
  refine ⟨R.caps, ⟨Nat.le_of_eq e1.symm, Nat.le_of_eq ?_, fun n k e => (hp n k).trans e⟩,
    fun k _ hd => ⟨?_, ?_⟩, fun k _ e => (own k (by decide) (by decide)).symm.trans e,
    Nat.le_of_eq (pendingSteps_same R.caps h.tables hr),
    Nat.le_of_eq (congrArg (fun z : State => (z.pool.chainAt j).length) h.state :)⟩
  · unfold scanSteps scansLeft cursorOf; rw [e1, e2]
  · unfold due at hd ⊢
    rw [hp, hp, own k (by decide) (by decide)] at hd
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hd ⊢
    refine hd.imp_right (.imp_left fun hd => ?_)
    obtain ⟨y, hy, -, hh, -⟩ := thread_of_process hs.1 hs.2.2.2.2.2.2.2.2.2.2.1 ho
    have hyt : y ≠ t := fun e => hne (Option.some.inj (hh.symm.trans (e ▸ hf.home)))
    unfold bindsFor at hd ⊢
    rw [own k (by decide) (by decide), hr, R.threadOf _ hne, hy, Option.any_some,
      show u.occupied .endpoint k = s.occupied .endpoint k by
        unfold State.occupied; rw [R.ownerAt, ite_eq_right (hg k (by decide) (by decide))],
      show u.ipc.endpointAt k = s.ipc.endpointAt k from
        (congrArg (fun z : State => z.ipc.endpointAt k) h.state :),
      show u.threadRef y = s.threadRef y from R.refAt .thread y (by simp [Gone, hyt])] at hd
    rw [hy, Option.any_some]
    exact hd
  · rw [waitersAt_eq, waitersAt_eq, hc]
    refine (countP_le fun y _ hy => ?_).1
    unfold waitsAt at hy ⊢
    by_cases e : y = t
    · rw [e, R.endedCall] at hy; cases hy
    · rw [R.refAt .endpoint k (hg k (by decide) (by decide))] at hy
      simpa only [Ipc.State.waitAt, R.threads y e] using hy

/-- **The steps left of the process of slot `i` fall with the reap of one of its descendants**, and
no descendant is new. -/
theorem reaped_left (hs : s.Holds) (h : Reaped s u w t x q now)
    (ho : s.occupied .process i = true) (hi : i ≠ w) (hw : w ∈ descendants s i) :
    stepsLeft u i < stepsLeft s i ∧ ∀ j ∈ descendants u i, j ∈ descendants s i := by
  have R := Reaped.reads hs h
  have ne : ∀ {y}, y ≠ w → ¬Gone w t .process y := fun hy => by simp [Gone, hy]
  have hd : descendants u i = (descendants s i).filter (· ≠ w) :=
    OwnerLemmas.descendants_reap hs.1 hs.2.2.2.1
      ⟨congrArg (fun c : Objects.Capacities => c.capacity .process) R.caps,
        fun y hy => (R.ownerAt .process y).trans (ite_eq_right (ne hy)),
        fun y hy => R.refAt .process y (ne hy),
        fun r hr hv => by rw [R.live, hv, bne_iff_ne.2 hr]; rfl⟩
      ((R.ownerAt .process w).trans (ite_eq_left (.inl ⟨rfl, rfl⟩)))
      (ChainLemmas.childrenAt_of_first h.found.childless) R.children.2
      (by unfold State.occupied at ho ⊢; rw [R.ownerAt, ite_eq_right (ne hi)]; exact ho)
  exact ⟨stepsLeft_reap hd hw (falls_reaped hs h ho hi).le fun j hj hne =>
      (falls_reaped hs h (OwnerLemmas.descendants_occupied hs.1 hs.2.2.2.1 hj).2 hne).le,
    fun j hj => (List.mem_filter.1 (hd ▸ hj)).1⟩

/-- No plan is in flight after a reap. -/
private theorem quiet_reaped (hs : s.Holds) (hQ : s.Quiet) (h : Reaped s u w t x q now) :
    u.Quiet := by
  have R := Reaped.reads hs h
  constructor
  · intro r hr
    obtain ⟨j, -, rfl⟩ := mem_records.1 hr
    by_cases e : j = w
    · rw [e, R.cleared]; rfl
    · rw [(fields_of_unchained (R.records j e)).2.2.2.2.2]
      exact (Bool.or_eq_false_iff.1 (inFlight_false hQ j)).1
  · intro y hy
    rw [show u.spaces = s.spaces.set w .empty from (congrArg State.spaces h.state :)] at hy
    rcases List.mem_or_eq_of_mem_set hy with hy | rfl
    · exact hQ.2 y hy
    · exact ⟨rfl, rfl⟩

/-! ## The phases 1 to 5 -/

/-- A drain step that is not the last has ended a call or a receive on the endpoint. -/
private theorem ended_of_drain {e : Nat} (S : Synced s) (hI : s.ipc.InFlightHeld s.homeAt)
    (he : s.occupied .endpoint e = true)
    (h : s.drainStep (s.refAt .endpoint e) now = .ok (u, .more)) :
    ∃ t < s.table.capacity .thread, waitsAt s e t = true ∧ (u.ipc.waitAt t).kind = .none := by
  obtain ⟨_, _, h', ⟨c, rfl, g1, g2, S1, E⟩ | ⟨rfl, -⟩⟩ := drainStep_synced S he now <;>
    obtain ⟨rfl, x⟩ := Prod.mk.inj (Except.ok.inj (h.symm.trans h'))
  · have hf := flight_of_drain S he g1
    have hc : c < s.table.capacity .thread := Ipc.IpcStateLemmas.lt_of_kind S.calls.1
      (by rcases hf with h | h <;> rw [h] <;> decide)
    have hr := (refAt_of_named ((named_eq (s := s) (k := .endpoint) rfl _).trans
      (hI c hc hf).1)).1
    rw [g2] at hr
    refine ⟨c, hc, ?_, (EndsLemmas.kind_of_aligned S1.aligned c).1.2 ?_⟩
    · unfold waitsAt
      rw [← hr]
      rcases hf with h | h <;> simp [h, inCall, hr]
    · exact congrArg Waits.WaitRecord.kind (E.ended _ (List.mem_singleton.2 rfl)).record
  · cases x

/-- **A step of the phases 1 to 5 completes**, from a state that satisfies `State.PartsHold` and has
no plan in flight. -/
private theorem early_completes (h : Site s p t w a) (hp : s.PartsHold) (hQ : s.Quiet)
    (h5 : (s.recordAt w).stage ≤ 5) (now : UInt64) : Completes s p now := by
  have hs := h.holds
  have ho := h.occupied
  have hl := h.lt
  have S := synced_of_holds hs hp
  have hm := hs.2.1 w (occupied_lt ho) ho
  simp only [Record.matched, h.dying, Bool.and_eq_true, beq_iff_eq] at hm
  obtain ⟨n, hq⟩ := Option.isSome_iff_exists.1 hm.1.1.1.2.symm
  rw [stage_eq h.dying hq] at h5
  have fin : ∀ {b : State} {n' : Progress},
      s.advance t w now false = .ok (b.setProgress w n', .again) →
      (b.setProgress w n').recordAt w = { s.recordAt w with progress := some n' } →
      n'.inFlight = false → b.spaces = s.spaces → Stepped s (b.setProgress w n') w →
      ownSteps (b.setProgress w n') w < ownSteps s w → Completes s p now :=
    fun hz e1 e2 e3 g hlt => h.completes hQ hz (afterPlans_done nofun) nofun
      (quiet_spaces hQ g e3 (by rw [e1]; exact e2)) g hlt
  have write : ∀ {b : State} (n' : Progress), b.processes = s.processes →
      (b.setProgress w n').recordAt w = { s.recordAt w with progress := some n' } :=
    fun {b} n' e => ((recordAt_setProgress (by rw [e]; exact hl) n' w).trans
      (ite_eq_left rfl)).trans (congrArg (fun l : List Record =>
        { l.getD w .cleared with progress := some n' }) e :)
  by_cases h4 : n.stage ≤ 4
  · obtain ⟨⟨v, y⟩, hz⟩ : ∃ z, s.advance t w now false = .ok z := by
      by_cases h2 : 2 ≤ n.stage
      · exact ErrorLemmas.drains_total hs hp t ho hq h2 h4 now
      · cases n with
        | devices => simp only [State.advance, hq]; exact ⟨_, rfl⟩
        | _ => exact absurd h4 (by simp [Progress.stage] at h2 ⊢)
    obtain ⟨_, hq', A⟩ := advance_ok hz
    obtain rfl := Option.some.inj (hq.symm.trans hq')
    obtain rfl : y = .again := by
      cases A <;> first | rfl | exact absurd h4 (by simp [Progress.stage])
    obtain ⟨b, d, n', rfl, D⟩ := drain_run hs ho hq h4 A
    obtain ⟨l, Sb, E, -⟩ := D.parts hp
    have e1 : d.processes = s.processes :=
      (congrArg State.processes D.released.state :).trans (congrArg State.processes D.inner.frame :)
    have g : Stepped s (d.setProgress w n') w :=
      ((stepped_inner D.inner (Ends.fades S Sb E D.inner) w).trans (stepped_same
        (D.released.acts w) D.released.runs.fades (D.tables.trans
          (congrArg (fun z : State => z.caps.tables) D.inner.frame :).symm)
        (congrArg State.pool D.released.state :))).trans
          (stepped_progress (by rw [e1]; exact hl) n')
    have er := write n' e1
    refine fin hz er ?_ ((congrArg State.spaces D.released.state :).trans
      (congrArg State.spaces D.inner.frame :)) g (early_falls hs ho hq h4 A g (by rw [er])
        fun e s1 he h1 => ended_of_drain S hp.1.2.2.2.2.2.2.2.2.2.2.1 he h1)
    have h5 := D.stage
    cases n' <;> first | rfl | exact absurd h5 (by simp [Progress.stage])
  · cases n with
    | table n =>
      obtain ⟨v, hv⟩ := TableLemmas.table_total hs hp ho hq now
      obtain ⟨c, v, d, R, rfl⟩ := TableLemmas.table_run hs ho hv
      have e1 : d.processes = s.processes := (congrArg State.processes R.inner.frame :)
      have er := write (TableLemmas.nextOf v) e1
      have G := stepped_progress (s := d) (by rw [e1]; exact hl) (TableLemmas.nextOf v)
      obtain ⟨g, hlt⟩ := table_falls (s' := d.setProgress w (TableLemmas.nextOf v)) hs ho hq
        R.step (Acts.trans (Acts.trans (R.released.acts w) (R.inner.acts w)) G.acts)
        (Fades.trans (Fades.trans R.released.runs.fades
          (R.runs hs hp ho (by rw [h.dying]; decide)).fades) G.fades) R.reads.2.1
        (fun j => Nat.le_of_eq (congrArg (fun z : State => (z.pool.chainAt j).length)
          R.inner.frame :)) (er.trans (by cases v <;> rfl))
      refine fin ?_ er (by cases v <;> rfl) (congrArg State.spaces R.inner.frame :) g hlt
      simp only [State.advance, hq, injected_false, hv]; rfl
    | _ => simp only [Progress.stage] at h4 h5; omega

/-! ## Every step -/

/-- **A step of a destruction completes** from every state that satisfies the invariants and
`State.PartsHold` and has no plan in flight: the first clause of `DestructionCompletes`. -/
theorem completes (hs : s.Holds) (hp : s.PartsHold) (hQ : s.Quiet)
    (hn : named s .process p = true) (hd : (s.recordAt p.slot.toNat).state = .dying)
    (now : UInt64) : Completes s p now := by
  have hv := (live_eq_named p).trans hn
  have ht := dying_eq hv hd
  obtain ⟨⟨⟨w, a⟩, hr⟩, h⟩ := dying_descend hs ht
  obtain ⟨D, e, -, h0⟩ := h _ hr
  have f := inFlight_false hQ w
  cases hst : (s.recordAt w).state with
  | dying =>
    have hw : (s.recordAt (s.workerOf p)).state = .dying := (show w = s.workerOf p from e) ▸ hst
    by_cases h6 : 6 ≤ (s.recordAt (s.workerOf p)).stage
    · exact late_completes hs hQ hn hd hw h6 now
    · obtain ⟨_, site⟩ := site_of hs hn hd hw
      exact early_completes site hp hQ (by omega) now
  | alive =>
    cases a with
    | none => exact absurd ((h0 rfl).symm.trans hst) nofun
    | some o =>
      obtain ⟨u, y, k1, k2, k3, -, -, k4, k5⟩ := killed_steps hs hp hQ D.occupied hst now
      refine ⟨(u, y), (u, y), ?_, afterPlans_done k2, k2, k3, k4.left_lt D.member k5⟩
      simp only [State.destroyStep, ht, hr, bind, Except.bind, f, hst, Bool.false_eq_true,
        ↓reduceIte]
      exact k1
  | dead =>
    have hi : p.slot.toNat ≠ w := fun e => absurd ((e ▸ hd).symm.trans hst) nofun
    cases a with
    | none => exact absurd ((h0 rfl).symm.trans hst) nofun
    | some o =>
      obtain ⟨ho, -, hw⟩ := D.above o rfl
      obtain ⟨t, c, u, k1, R⟩ := release_total hs hst hw now
      rw [show (s.processRef o).slot.toNat = o from refAt_slot (occupied_lt ho)] at k1
      refine ⟨(u, .again), (u, .again), ?_, afterPlans_done nofun, nofun, quiet_reaped hs hQ R,
        (reaped_left hs R (processRef_of_live hv).2.2 hi
          ((List.mem_cons.1 D.member).resolve_left hi.symm)).1⟩
      simp only [State.destroyStep, ht, hr, bind, Except.bind, f, hst, Bool.false_eq_true,
        ↓reduceIte, injected_false, k1]
      rfl

end Krepi.Proofs.Lifecycle.CompletesLemmas
