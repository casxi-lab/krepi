module

public import Krepi.Proofs.Lifecycle.LeaveLemmas
public import Krepi.Proofs.Lifecycle.ReleaseLemmas
public import Krepi.Proofs.Lifecycle.RowLemmas
import Krepi.Proofs.Creation.OccupyStepLemmas
import Krepi.Proofs.Lifecycle.TeardownLemmas
import Krepi.Proofs.Objects.QuotaLemmas
import Krepi.Proofs.Objects.Refinement.BufferSpecLemmas
import Krepi.Proofs.Objects.TableLemmas
import Krepi.Proofs.Vm.AcknowledgeLemmas
import Krepi.Proofs.Vm.OperationLemmas
import Krepi.Proofs.Vm.ReturnLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Lifecycle: the errors of the entries

Each entry gives the error of the first row of its table that holds, and the halt exactly where the
tables put it: the clauses of `Krepi.SpecProperties.Lifecycle.ErrorsAsListed`, one lemma for each
entry (`exit_errors`, `fault_errors`, `kill_errors`, `destroyStep_follows`, `watch_follows`,
`acknowledge_follows`, `reap_follows`, `query_follows`), and together in `errorsAsListed_of`.

- `PhasesSucceed`: the steps of the phases 2 to 5 of a destruction succeed. `destroyStep_follows`,
  `kill_errors` and `errorsAsListed_of` take it as a premise, and nothing else is left open.
- `drains_total`: the steps of the phases 2 to 4 succeed, from the invariants and
  `State.PartsHold`; so `phasesSucceed_of` gives `PhasesSucceed` from phase 5 alone.
- `destroyStep_eq`: a step of a destruction with no plan in flight succeeds under that premise, and
  its fault-injection point is where the statements see it, by what the step releases.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Lifecycle.ErrorLemmas

open Krepi.Spec
open Krepi.Spec.Lifecycle
open Krepi.Spec.Objects (ObjectRef ObjectTable Pool)
open Krepi.SpecProperties.Lifecycle
open Krepi.Proofs.Lifecycle.FrameLemmas Krepi.Proofs.Lifecycle.DescentLemmas
open Krepi.Proofs.Lifecycle.EntryLemmas Krepi.Proofs.Lifecycle.KernelLemmas
open Krepi.Proofs.Lifecycle.AcknowledgeLemmas Krepi.Proofs.Lifecycle.LedgerLemmas
open Krepi.Proofs.Lifecycle.FadesLemmas Krepi.Proofs.Lifecycle.LeaveLemmas
open Krepi.Proofs.Lifecycle.WaitLemmas Krepi.Proofs.Lifecycle.RowLemmas

variable {α : Type} {s s' : State} {i : Nat} {now : UInt64} {armed : Bool} {p : ObjectRef}
  {c : Ipc.Party}

/-! ## The point and the halt -/

/-- What the statements say of a call that gives `g`, which is no halt, or the error of its
fault-injection point when `b` holds. -/
private theorem point_errors {r : Except Error (State × Step)} {g : State × Step}
    (hg : g.2 ≠ .halt) (b : Bool) (e : r = if b then .error .injectedFault else .ok g) :
    errorOf r = firstBroken [(b, .injectedFault)] ∧ HaltsWhen s r false := by
  subst e
  cases b with
  | true => exact ⟨rfl, fun _ => nofun⟩
  | false => exact ⟨rfl, fun _ e => hg (congrArg Prod.snd (Except.ok.inj e))⟩

/-- A dying process has a progress. -/
private theorem progress_some (hs : s.Holds) (ho : s.occupied .process i = true)
    (hd : (s.recordAt i).state = .dying) : ∃ q, (s.recordAt i).progress = some q := by
  have h := hs.2.1 i (occupied_lt ho) ho
  simp only [Record.matched, hd, Bool.and_eq_true, beq_iff_eq] at h
  exact Option.isSome_iff_exists.1 h.1.1.1.2.symm

/-! ## `exit` and `fault` -/

/-- The end of a process that is alive by its own thread. -/
private theorem self_errors (hs : s.Holds) (hp : s.PartsHold) (ha : s.alive p = true) (x : Cause)
    (now : UInt64) (armed : Bool) :
    errorOf (s.endSelf p x now armed) =
        firstBroken [(armed && !isTheRoot s p, .injectedFault)] ∧
      HaltsWhen s (s.endSelf p x now armed) (isTheRoot s p) := by
  have hv := ha
  simp only [State.alive, Bool.and_eq_true] at hv
  obtain ⟨_, _, _, s', _, -, -, -, h, -⟩ :=
    leave_synced hs hp (processRef_of_live hv.1).2.2 x now
  rw [isTheRoot_eq]
  unfold State.endSelf
  rw [leave_armed, h]
  cases s.isRoot p with
  | true => cases armed <;> exact ⟨rfl, rfl⟩
  | false =>
    refine point_errors (g := (s', .noReturn)) (by simp) _ ?_
    simp only [ha, Bool.false_eq_true, ↓reduceIte]
    cases armed <;> rfl

/-- The clauses of `ErrorsAsListed` about `exit`. -/
theorem exit_errors (hs : s.Holds) (hp : s.PartsHold) {code : UInt64}
    (hr : s.Permits (.exit c code now)) (armed : Bool) :
    let r := s.exit c code now armed
    errorOf r = firstBroken (exitTable s c.process code armed) ∧
      HaltsWhen s r (code.toNat < 0x100000000 && isTheRoot s c.process) := by
  have h := self_errors hs hp hr.1.1 (.exit code.toUInt32) now armed
  dsimp only
  unfold State.exit exitTable
  by_cases hc : EXIT_CODE_MAX < code.toNat
  · have hn : 0x100000000 ≤ code.toNat := by unfold EXIT_CODE_MAX at hc; omega
    rw [ite_eq_left hc, firstBroken_cons, decide_eq_true hn, decide_eq_false (Nat.not_lt.2 hn)]
    exact ⟨rfl, fun _ => nofun⟩
  · have hn : ¬ 0x100000000 ≤ code.toNat := by unfold EXIT_CODE_MAX at hc; omega
    rw [ite_eq_right hc, firstBroken_cons, decide_eq_false hn, decide_eq_true (Nat.lt_of_not_le hn)]
    exact h

/-- The clauses of `ErrorsAsListed` about `fault`. -/
theorem fault_errors (hs : s.Holds) (hp : s.PartsHold) {record : FaultRecord}
    (hr : s.Permits (.fault p record now)) (armed : Bool) :
    let r := s.fault p record now armed
    errorOf r = firstBroken [(armed && !isTheRoot s p, .injectedFault)] ∧
      HaltsWhen s r (isTheRoot s p) :=
  self_errors hs hp hr.1.1 (.fault record) now armed

/-! ## The steps of a destruction -/

private theorem map_injected {β : Type} (f : α → β) (b : Bool) (r : Except Error α) :
    (injected b r).map f = injected b (r.map f) := by
  cases r <;> cases b <;> rfl

/-- The live reference of a process in the VM component. -/
private theorem vm_resolve (hv : s.live p = true) : s.vm.resolve p = .ok p.slot.toNat := by
  unfold State.live at hv
  unfold Vm.State.resolve
  rw [show s.vm.kernel.table = s.table from rfl]
  cases h : s.table.resolve p .process with
  | error e => rw [h] at hv; cases hv
  | ok x => rfl

/-- **The phases 2 to 5 succeed** at the time `now`: a step of a process that stands in one of them.
-/
def PhasesSucceed (s : State) (now : UInt64) : Prop :=
  ∀ target i q, s.occupied .process i = true → (s.recordAt i).progress = some q →
    2 ≤ q.stage → q.stage ≤ 5 → ∃ x, s.advance target i now false = .ok x

/-- Whether a step to `s'` of a process at the stage `g` has a fault-injection point. -/
def hasPoint (s s' : State) (g : Nat) : Bool :=
  let releases (q : Pool) := (List.range (s.table.capacity q)).any fun k =>
    s.occupied q k && !s'.occupied q k
  match g with
  | 2 => !releases .endpoint
  | 4 => !releases .notification
  | 8 => false
  | _ => true

/-- The point of a step as the statements see it, for one that succeeds. -/
theorem stepHasPoint_eq {x : State × Step} (h : s.destroyStep p now false = .ok x) :
    stepHasPoint s p now = hasPoint s x.1 (s.recordAt (s.workerOf p)).stage := by
  unfold stepHasPoint hasPoint
  rw [h]
  rfl

/-- A step that releases nothing has a point, but in 6c. -/
private theorem point_same {g : Nat} (h : s'.occupied = s.occupied) (h8 : g ≠ 8) :
    hasPoint s s' g = true := by
  have e : ∀ q, ((List.range (s.table.capacity q)).any fun k =>
      s.occupied q k && !s'.occupied q k) = false := fun q => by simp [h]
  simp only [hasPoint, e]
  split <;> first | rfl | exact absurd rfl h8

/-- A step of phase 2 or 4 that releases an object of its pool has none. -/
private theorem point_released {q : Pool} {k g : Nat}
    (hg : g = 2 ∧ q = .endpoint ∨ g = 4 ∧ q = .notification) (hk : s.occupied q k = true)
    (hk' : s'.occupied q k = false) : hasPoint s s' g = false := by
  have e : ((List.range (s.table.capacity q)).any fun k =>
      s.occupied q k && !s'.occupied q k) = true :=
    List.any_eq_true.2 ⟨k, List.mem_range.2 (occupied_lt hk), by rw [hk, hk']; rfl⟩
  rcases hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [hasPoint, e, Bool.not_true]

/-- The slot of an object that a step has released. -/
private theorem freed_of_release {q : Pool} {k : Nat} {sk : Objects.SimpleKind}
    (hq : q = sk.pool) (hk : k < s.table.capacity q)
    (h : s.objectStep (.releaseObject (s.refAt q k) sk .ordinary none false) = .ok s') :
    s'.occupied q k = false := by
  have e := (objectStep_release h).2 q k
  rw [refAt_slot hk, decide_eq_true ⟨hq, rfl⟩] at e
  unfold releasedAt at e
  rw [Bool.and_eq_true, Option.isNone_iff_eq_none] at e
  unfold State.occupied State.ownerAt
  rw [e.2]
  rfl

/-- **The fault-injection point of a step** that succeeds: the armed step gives its error where
`hasPoint` says so, and otherwise it is the same step. -/
theorem advance_armed (hs : s.Holds) {target : Nat} {q : Progress} {x : Step}
    (hq : (s.recordAt i).progress = some q)
    (h : s.advance target i now false = .ok (s', x)) :
    s.advance target i now true =
      if hasPoint s s' q.stage then .error .injectedFault else .ok (s', x) := by
  have hb := booked_of_layers hs.2.2.2.2.2.2.2.2.2.2.2
  have hl := hs.1.1.2.2.2.2.2.2.1
  have same : ∀ {u : State}, u.table = s.table → u.occupied = s.occupied :=
    fun e => (reads_of_table e).2.2.2.2.1
  have calls : ∀ {ep r u}, s.drainStep ep now = .ok (u, r) → u.table = s.table := fun e =>
    (congrArg State.table (inner_calls (t := 0) hb hl (.inr (.inl ⟨_, _, e⟩))).frame :)
  have waits : ∀ {u v : State} {d}, Booked u → u.drain d = .ok v → v.table = u.table :=
    fun hb e => (congrArg State.table (inner_waits hb (.inr (.inr (.inl ⟨_, _, e⟩)))).frame :)
  have point : s'.occupied = s.occupied → q.stage ≠ 8 →
      s.advance target i now true = .error .injectedFault →
        s.advance target i now true =
          if hasPoint s s' q.stage then .error .injectedFault else .ok (s', x) :=
    fun h1 h2 h3 => by rw [point_same h1 h2, h3]; rfl
  have whole : (∀ b, s.advance target i now b = injected b (s.advance target i now false)) →
      hasPoint s s' q.stage = true → s.advance target i now true =
        if hasPoint s s' q.stage then .error .injectedFault else .ok (s', x) :=
    fun e h1 => by rw [h1, e, h]; rfl
  obtain ⟨q', hq', A⟩ := advance_ok h
  obtain rfl := Option.some.inj (hq.symm.trans hq')
  cases q with
  | devices => exact whole (fun b => by simp only [State.advance, hq, injected_false]) rfl
  | endpoints n =>
    cases A with
    | endpoints hc =>
      exact point rfl (by simp [Progress.stage])
        (by simp only [State.advance, hq, State.stepEndpoints, hc]; rfl)
    | endpointMore hc hd =>
      exact point (same (calls hd) :) (by simp [Progress.stage])
        (by simp only [State.advance, hq, State.stepEndpoints, hc, State.drainEndpoint, hd]; rfl)
    | @endpointDrained _ e b s1 s2 s3 hc hd h2 h3 =>
      obtain ⟨-, hlt, -, hk, -⟩ := scan_some.1 hc
      have t2 : s2.table = s.table :=
        (waits (inner_calls (t := 0) hb hl (.inr (.inl ⟨_, _, hd⟩))).booked h2).trans (calls hd)
      have h3' := h3
      rw [← (reads_of_table t2).1] at h3'
      have hpt : hasPoint s (s3.setProgress i (.endpoints (e + 1))) (Progress.endpoints n).stage =
          false := point_released (.inl ⟨rfl, rfl⟩) (occupied_iff.2 ⟨_, beq_iff_eq.1 hk⟩)
        (freed_of_release (s := s2) (q := .endpoint) rfl (by rw [t2]; exact hlt) h3' :)
      rw [hpt]
      simp only [State.advance, hq, State.stepEndpoints, hc, State.drainEndpoint, hd, bind,
        Except.bind, h2, h3]
      rfl
  | bindings n =>
    exact whole (fun b => by
      simp only [State.advance, hq, State.stepBindings, injected_false, map_injected]) rfl
  | notifications n =>
    cases A with
    | notifications hc =>
      exact point rfl (by simp [Progress.stage])
        (by simp only [State.advance, hq, State.stepNotifications, hc]; rfl)
    | @notification _ k s1 s2 hc h1 h2 =>
      obtain ⟨-, hlt, -, hk, -⟩ := scan_some.1 hc
      have t1 : s1.table = s.table := waits hb h1
      have h2' := h2
      rw [← (reads_of_table t1).1] at h2'
      have hpt : hasPoint s (s2.setProgress i (.notifications (k + 1)))
          (Progress.notifications n).stage = false :=
        point_released (.inr ⟨rfl, rfl⟩) (occupied_iff.2 ⟨_, beq_iff_eq.1 hk⟩)
          (freed_of_release (s := s1) (q := .notification) rfl (by rw [t1]; exact hlt) h2' :)
      rw [hpt]
      simp only [State.advance, hq, State.stepNotifications, hc, bind, Except.bind, h1, h2]
      rfl
  | frames =>
    simp only [State.advance, hq] at h ⊢
    exact h
  | _ => exact whole (fun b => by simp only [State.advance, hq, injected_false]) rfl

/-- A step of a dying process without a plan in flight succeeds, when it does in the phases 2
to 5. -/
private theorem advance_total (hs : s.Holds) (ho : s.occupied .process i = true)
    (hf : s.inFlight i = false) {q : Progress} (hq : (s.recordAt i).progress = some q)
    (phases : PhasesSucceed s now) (target : Nat) :
    ∃ x, s.advance target i now false = .ok x := by
  have hd := dying_of_progress hs.2.1 ho hq
  obtain ⟨hw, -, -, -, -, hr, -, -, hm, -, -, hl⟩ := hs
  have live := live_processRef hl.2.1.1.1 ho
  have early := phases target i q ho hq
  have hn := stage_eq hd hq
  cases q with
  | devices => simp only [State.advance, hq]; exact ⟨_, rfl⟩
  | asid b =>
    obtain ⟨x, hx⟩ := heldSpace_ok hm ho (by rw [hn]; simp [Progress.stage])
    have h := loaded_false hw hr (p := s.processRef i)
      (by rw [alive_processRef hl.2.1.1.1 ho, hd]; rfl)
    simp only [State.advance, hq, State.stepAsid, hx, h, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl⟩
  | tables b => simp only [State.advance, hq]; exact ⟨_, rfl⟩
  | frames =>
    have hi : (s.processRef i).slot.toNat = i := refAt_slot (occupied_lt ho)
    simp only [State.inFlight, Bool.or_eq_false_iff] at hf
    obtain ⟨g, hg⟩ := Vm.OperationLemmas.revokeStep_total hl.2.2.2.1
      (by rw [vm_resolve live]; rfl) (by
        rw [hi]; exact Option.not_isSome_iff_eq_none.1 (by rw [Bool.not_eq_true]; exact hf.2))
    obtain ⟨_, -, -, ⟨-, rfl⟩ | ⟨_, _, -, rfl⟩⟩ :=
      Vm.OperationLemmas.revokeStep_iff.1 hg
    · simp only [State.advance, hq, State.stepFrames, hg]; exact ⟨_, rfl⟩
    · simp only [State.advance, hq, State.stepFrames, hg]; exact ⟨_, rfl⟩
  | release =>
    obtain ⟨x, hx⟩ := heldSpace_ok hm ho (by rw [hn]; simp [Progress.stage])
    simp only [State.advance, hq, State.stepRelease, hx]; exact ⟨_, rfl⟩
  | children => simp only [State.advance, hq]; exact ⟨_, rfl⟩
  | _ => exact early (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)

/-- No step of a destruction halts. -/
private theorem advanced_ne {target : Nat} {q : Progress} {x : Step}
    (h : Advanced s target i now q s' x) : x ≠ .halt := by
  cases h <;> first | (split <;> simp) | simp

/-- The end of a process that is alive by a kill, with its fault-injection point. -/
private theorem killed_eq (hs : s.Holds) (hp : s.PartsHold) (ho : s.occupied .process i = true)
    (now : UInt64) :
    ∃ g, g.2 ≠ .halt ∧ ∀ armed, s.killed i now armed = injected armed (.ok g) := by
  obtain ⟨t, _, _, s', _, ht, -, -, h, -⟩ := leave_synced hs hp ho .kill now
  refine ⟨(s', if s.isCurrent t then .noReturn else .again), ?_, fun armed => ?_⟩
  · dsimp only; split <;> nofun
  · rw [killed_armed, killed_ok.2 ⟨t, ht, h, rfl⟩]

/-- **A step of a destruction** of a dying target with no plan in flight succeeds and is no halt,
when the phases 2 to 5 succeed; and an armed one gives the error of its point exactly where the
statements see one. -/
theorem destroyStep_eq (hs : s.Holds) (hp : s.PartsHold) (hv : s.live p = true)
    (hd : (s.recordAt p.slot.toNat).state = .dying) (hf : planGiven s (s.workerOf p) = false)
    (phases : PhasesSucceed s now) : ∃ g : State × Step, g.2 ≠ .halt ∧ ∀ armed,
      s.destroyStep p now armed =
        if armed && stepHasPoint s p now then .error .injectedFault else .ok g := by
  have ht := dying_eq hv hd
  obtain ⟨⟨r, hr⟩, hx⟩ := dying_descend hs ht
  obtain ⟨hx, hw, -, htop⟩ := hx r hr
  rw [← hw, ← inFlight_eq] at hf
  have ho := hx.occupied
  suffices h : ∃ g : State × Step, s.destroyStep p now false = .ok g ∧ g.2 ≠ .halt ∧
      s.destroyStep p now true = if hasPoint s g.1 (s.recordAt (s.workerOf p)).stage then
        .error .injectedFault else .ok g by
    obtain ⟨g, h0, h1, h2⟩ := h
    refine ⟨g, h1, fun armed => ?_⟩
    rw [stepHasPoint_eq h0]
    cases armed with
    | true => exact h2
    | false => exact h0
  rw [← hw]
  cases hst : (s.recordAt r.process).state with
  | dying =>
    obtain ⟨q, hq⟩ := progress_some hs ho hst
    have e : ∀ b, s.destroyStep p now b = s.advance p.slot.toNat r.process now b := fun b => by
      simp only [State.destroyStep, ht, hr, bind, Except.bind, hf, hst, Bool.false_eq_true,
        ↓reduceIte]
    obtain ⟨⟨s', x⟩, h⟩ := advance_total hs ho hf hq phases p.slot.toNat
    obtain ⟨_, -, A⟩ := advance_ok h
    refine ⟨(s', x), (e _).trans h, advanced_ne A, (e _).trans ?_⟩
    rw [stage_eq hst hq]
    exact advance_armed hs hq h
  | alive =>
    cases ha : r.above with
    | none => exact absurd (hst.symm.trans (htop ha)) (by decide)
    | some o =>
      obtain ⟨g, h1, h2⟩ := killed_eq hs hp ho now
      have e : ∀ b, s.destroyStep p now b = s.killed r.process now b := fun b => by
        simp only [State.destroyStep, ht, hr, bind, Except.bind, hf, hst, ha, Bool.false_eq_true,
          ↓reduceIte]
      refine ⟨g, (e _).trans (h2 _), h1, ((e _).trans (h2 _)).trans ?_⟩
      rw [stage_alive hst]; rfl
  | dead =>
    cases ha : r.above with
    | none => exact absurd (hst.symm.trans (htop ha)) (by decide)
    | some o =>
      obtain ⟨hoo, -, hw'⟩ := hx.above o ha
      have hso : (s.processRef o).slot.toNat = o := refAt_slot (occupied_lt hoo)
      obtain ⟨_, _, s', h, -⟩ := ReapLemmas.release_total hs hst hw' now
      rw [hso] at h
      have e : ∀ b, s.destroyStep p now b = injected b (.ok (s', .again)) := fun b => by
        simp only [State.destroyStep, ht, hr, bind, Except.bind, hf, hst, ha, h,
          Bool.false_eq_true, ↓reduceIte]
        rfl
      refine ⟨(s', .again), e _, by simp, (e _).trans ?_⟩
      rw [show (s.recordAt r.process).stage = 11 by rw [Record.stage, hst]]; rfl

/-! ## The target of a destruction -/

/-- The checks of a target follow their rows, and then what comes after them. -/
private theorem after_dying {K : Nat → Except Error α} {P : α → Prop}
    {rows : List (Bool × Error)}
    (h : s.live p = true → (s.recordAt p.slot.toNat).state = .dying →
      Follows (K p.slot.toNat) rows P) :
    Follows (s.dying p >>= K) (referenceRows s p ++
      ((s.recordAt p.slot.toNat).state != .dying, .invalidState) :: rows) P := by
  have hn := named_eq (s := s) (k := .process) rfl p
  unfold referenceRows
  simp only [List.cons_append, List.nil_append]
  by_cases hp : s.table.numberNat .process = p.pool.toNat
  · refine .skip (by simp [hp]) ?_
    cases hr : s.table.resolve p .process with
    | error e =>
      obtain rfl : e = .staleReference := by
        simp only [ObjectTable.resolve, Objects.Kind.pool?, hp, ne_eq, not_true_eq_false,
          ↓reduceIte] at hr
        split at hr
        · split at hr <;> cases hr; rfl
        · cases hr; rfl
      have e : s.dying p = .error .staleReference := by
        simp only [State.dying, State.resolve, hr]; rfl
      rw [e]
      exact follows_throw (by rw [hn, hr]; rfl)
    | ok x =>
      have hv : s.live p = true := by rw [State.live, hr]; rfl
      refine .skip (by rw [hn, hr]; rfl) ?_
      by_cases hd : (s.recordAt p.slot.toNat).state = .dying
      · rw [dying_eq hv hd]
        exact .skip (by rw [hd]; rfl) (h hv hd)
      · have e : s.dying p = .error .invalidState := by
          simp only [State.dying, State.resolve, hr, bind, Except.bind, ne_eq, hd,
            not_false_eq_true, ↓reduceIte]
          rfl
        rw [e]
        exact follows_throw (by simpa using hd)
  · have e : s.dying p = .error .wrongPool := by
      simp only [State.dying, State.resolve, ObjectTable.resolve, Objects.Kind.pool?, hp, ne_eq,
        not_false_eq_true, ↓reduceIte]
      rfl
    rw [e]
    exact follows_throw (by simpa using fun e => hp e.symm)

/-- **`destroyStep` follows its table**, when the phases 2 to 5 succeed, and it never halts. -/
theorem destroyStep_follows (hs : s.Holds) (hp : s.PartsHold) (phases : PhasesSucceed s now)
    (p : ObjectRef) (armed : Bool) : Follows (s.destroyStep p now armed)
      (destroyStepTable s p now armed) fun x => x.2 ≠ .halt := by
  unfold destroyStepTable
  cases hf : planGiven s (s.workerOf p) with
  | true =>
    unfold State.destroyStep
    refine after_dying fun hv hd => ?_
    obtain ⟨⟨r, hr⟩, hx⟩ := dying_descend hs (dying_eq hv hd)
    rw [← (hx r hr).2.1, ← inFlight_eq] at hf
    simp only [hr, bind, Except.bind, hf, ↓reduceIte]
    exact follows_throw rfl
  | false =>
    have e : s.destroyStep p now armed = s.dying p >>= fun _ => s.destroyStep p now armed := by
      cases h : s.dying p with
      | error e => simp only [State.destroyStep, h, bind, Except.bind]
      | ok t => rfl
    rw [e]
    refine after_dying fun hv hd => .skip rfl ?_
    obtain ⟨g, h1, h2⟩ := destroyStep_eq hs hp hv hd hf phases
    rw [h2]
    cases armed && stepHasPoint s p now with
    | true => rfl
    | false => exact ⟨rfl, h1⟩

/-- **`acknowledge` follows its table**, for every state that keeps the invariants. -/
theorem acknowledge_follows (hs : s.Holds) (p : ObjectRef) :
    Follows (s.acknowledge p) (acknowledgeTable s p) fun _ => True := by
  unfold State.acknowledge acknowledgeTable
  refine after_dying fun hv hd => ?_
  obtain ⟨⟨r, hr⟩, hx⟩ := dying_descend hs (dying_eq hv hd)
  obtain ⟨hx, hw, -⟩ := hx r hr
  have ho := hx.occupied
  rw [← hw, ← inFlight_eq]
  simp only [hr, bind, Except.bind]
  cases hf : s.inFlight r.process with
  | false => exact follows_throw rfl
  | true =>
    refine .skip rfl ?_
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hst : (s.recordAt r.process).state = .dying
    · refine .skip (by rw [hst]; rfl) ?_
      obtain ⟨q, hq⟩ := progress_some hs ho hst
      obtain ⟨p1, -, p3⟩ := plansAt hs.2.2.2.2.2.2.2.2.2.1 ho hst hq
      have hvm := hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have live := live_processRef hs.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1 ho
      have hi : (s.processRef r.process).slot.toNat = r.process := refAt_slot hx.lt
      have hv : s.vm.resolve (s.processRef r.process) = .ok r.process := by
        rw [vm_resolve live, hi]
      simp only [State.inFlight, hq, Option.any_some] at hf
      cases q with
      | asid b => simp only [hq]; exact ⟨rfl, trivial⟩
      | tables b =>
        have h0 : (s.spaceAt r.process).head.inFlight = false :=
          Bool.eq_false_iff.2 fun e => absurd (p3 e) (by simp)
        have idle : s.vm.Idle (s.processRef r.process) :=
          ⟨⟨by rw [hv]; rfl, by rw [hi]; exact p1⟩, by rw [hi]; exact h0⟩
        have e : (s.vm.other (.reset (s.processRef r.process))).isSome = true := by
          simp only [Vm.State.other]
          rw [ite_eq_left idle]; rfl
        obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 e
        simp only [hq, e]
        exact ⟨rfl, trivial⟩
      | frames =>
        obtain ⟨v, y, e⟩ := Vm.AcknowledgeLemmas.acknowledge_total hvm hv hf
        have g : y = .again ∨ ∃ f, y = .plan (.zero f) := by
          obtain ⟨_, _, rest, left, -, -, -, rfl, -⟩ := frame_ok hs ho hq e
          unfold Vm.ReturnLemmas.revokeNext
          split
          · cases rest with
            | nil => exact .inl rfl
            | cons f _ => exact .inr ⟨f.frame, rfl⟩
          · exact .inl rfl
        rcases g with rfl | ⟨f, rfl⟩ <;>
          simp only [hq, State.acknowledgeFrame, e] <;> exact ⟨rfl, trivial⟩
      | _ => exact absurd (p3 hf) (by simp)
    · have hn : (s.recordAt r.process).progress = none := by
        cases hq : (s.recordAt r.process).progress with
        | none => rfl
        | some q => exact absurd (dying_of_progress hs.2.1 ho hq) hst
      simp only [hn]
      exact follows_throw (by simpa using hst)

/-! ## `kill`, `reap`, `query` and `watch` -/

/-- The clauses of `ErrorsAsListed` about `kill`; for a dying target when the phases 2 to 5
succeed. -/
theorem kill_errors (hs : s.Holds) (hp : s.PartsHold) {process : UInt64}
    (hr : s.Permits (.kill c process now)) (phases : PhasesSucceed s now) (armed : Bool) :
    let r := s.kill c process now armed
    errorOf r = firstBroken (killTable s c.process process now armed) ∧
      HaltsWhen s r ((firstBroken (processRows s c.process process 2)).isNone &&
        isTheRoot s (objectOf s c.process process)) := by
  have L := (lookup_looks s c.process process (u := .kill) rfl rfl (by decide)).follows
  rw [← List.append_assoc] at L
  unfold killTable
  dsimp only
  cases h : s.lookup c.process process .kill with
  | error e =>
    rw [h] at L
    have L : firstBroken (processRows s c.process process 2) = some e := L
    have hk : s.kill c process now armed = .error e := by
      simp only [State.kill, h, bind, Except.bind]
    rw [hk, firstBroken_append, L]
    exact ⟨rfl, fun _ => nofun⟩
  | ok o =>
    rw [h] at L
    obtain ⟨L, ho, hn⟩ := L
    have L : firstBroken (processRows s c.process process 2) = none := L
    rw [firstBroken_append, L, Option.none_or, ← ho, isTheRoot_eq]
    have hv : s.live o = true := (live_eq_named _).trans hn
    obtain ⟨-, hlt, hoc⟩ := processRef_of_live hv
    change errorOf _ = _ ∧ HaltsWhen s _ (s.isRoot o)
    cases hroot : s.isRoot o with
    | true =>
      have ha := hs.2.2.2.2.2.2.2.1 _ hlt
        (by simpa only [State.isRoot, hv, Bool.true_and, beq_iff_eq] using hroot)
      have hk : s.kill c process now armed = .ok (s, .halt) := by
        simp only [State.kill, h, bind, Except.bind, hroot, ↓reduceIte]; rfl
      rw [hk, ha]
      cases armed <;> exact ⟨rfl, rfl⟩
    | false =>
      cases hst : (s.recordAt o.slot.toNat).state with
      | alive =>
        obtain ⟨g, h1, h2⟩ := killed_eq hs hp hoc now
        refine point_errors h1 _ ?_
        have e : s.kill c process now armed = s.killed o.slot.toNat now armed := by
          simp only [State.kill, h, bind, Except.bind, hroot, hst, Bool.false_eq_true, ↓reduceIte]
        rw [e, h2]
        cases armed <;> rfl
      | dying =>
        obtain ⟨g, h1, h2⟩ := destroyStep_eq hs hp hv hst
          ((inFlight_eq _).symm.trans (inFlight_false hr.2 _)) phases
        refine point_errors h1 _ (.trans ?_ (h2 armed))
        simp only [State.kill, h, bind, Except.bind, hroot, hst, Bool.false_eq_true, ↓reduceIte]
      | dead =>
        refine point_errors (g := (s, .done)) (by simp) _ ?_
        have e : s.kill c process now armed = .ok (s, .done) := by
          simp only [State.kill, h, bind, Except.bind, hroot, hst, Bool.false_eq_true, ↓reduceIte]
          rfl
        rw [e]
        cases armed <;> rfl

/-- **`reap` follows its table**, for a caller that runs. -/
theorem reap_follows (hs : s.Holds) (hr : s.Running c) (h now : UInt64) (armed : Bool) :
    Follows (s.reap c h now armed) (reapTable s c.process h armed) fun _ => True := by
  have L := (lookup_looks s c.process h (u := .reap) rfl rfl (by decide)).follows
  rw [← List.append_assoc] at L
  unfold State.reap reapTable
  dsimp only
  refine L.bind fun o hl ho => ?_
  obtain ⟨rfl, -⟩ := ho
  refine Follows.guard (by simp) fun h1 => Follows.guard (by simp) fun h2 => ?_
  have h1 := Decidable.not_not.1 h1
  have h2 := Decidable.not_not.1 h2
  obtain ⟨_, _, s', e, -⟩ := ReleaseLemmas.reap_run (now := now) hs hr hl h1 h2
  simp only [State.reap, hl, h1, h2, bind, Except.bind, ne_eq, not_true_eq_false,
    ↓reduceIte] at e
  simp only [bind, Except.bind]
  cases hq : s.requeueOwner c.process now with
  | error x => rw [hq] at e; cases e
  | ok s1 =>
    simp only [hq] at e ⊢
    cases hx : s1.release (objectOf s c.process h).slot.toNat c.process.slot.toNat now with
    | error x => rw [hx] at e; cases e
    | ok s2 => cases armed <;> first | exact ⟨rfl, trivial⟩ | exact rfl

/-- **`query` follows its table**, for any caller, and gives the values of the record. -/
theorem query_follows (hs : s.Holds) (c : Ipc.Party) (process x : UInt64) :
    Follows (s.query c process x) (queryTable s c.process process x) fun status =>
      let p := objectOf s c.process process
      let r := s.recordAt p.slot.toNat
      (x = 0 → ∃ t < s.table.capacity .thread, s.homeAt t = some p ∧
        status = stateValues r (s.ledger.state.recordAt t).cpu) ∧
        (x = 1 → status = faultValues r.fault) := by
  have L := (lookup_looks s c.process process (u := .query) rfl rfl (by decide)).follows
  rw [← List.append_assoc] at L
  have S : Follows (selector x) [(2 ≤ x.toNat, .invalidSelector)] fun y =>
      x = match y with | .state => 0 | .fault => 1 := by
    unfold selector
    by_cases h0 : x = 0
    · subst h0; exact ⟨rfl, rfl⟩
    · by_cases h1 : x = 1
      · subst h1; exact ⟨rfl, rfl⟩
      · rw [ite_eq_right h0, ite_eq_right h1]
        refine follows_throw (decide_eq_true ?_)
        have e0 : x.toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.1 e)
        have e1 : x.toNat ≠ 1 := fun e => h1 (UInt64.toNat_inj.1 e)
        omega
  unfold State.query queryTable
  refine S.bind (rows' := processRows s c.process process 1) fun y _ hy => ?_
  rw [← List.append_nil (processRows s c.process process 1)]
  refine L.bind fun o _ ho => ?_
  obtain ⟨rfl, hn⟩ := ho
  obtain ⟨hp, -, hoc⟩ := refAt_of_named hn
  generalize objectOf s c.process process = o at *
  cases y with
  | state =>
    have hp : s.processRef o.slot.toNat = o := hp
    obtain ⟨t, -, ht, hh, hlt⟩ := thread_of_process hs.1 hs.2.2.2.2.2.2.2.2.2.2.1 hoc
    simp only [State.status, ht]
    refine ⟨rfl, fun _ => ⟨t, hlt, hh.trans (congrArg some hp), ?_⟩, fun h => ?_⟩
    · obtain ⟨st, reason, _, _, _, _, _, _, _, _⟩ := s.recordAt o.slot.toNat
      cases st <;> rcases reason with _ | _ | _ | _ <;> rfl
    · exact absurd (hy.symm.trans h) (by decide)
  | fault =>
    refine ⟨rfl, fun h => absurd (hy.symm.trans h) (by decide), fun _ => ?_⟩
    rcases (s.recordAt o.slot.toNat).fault with _ | f
    · rfl
    · cases f <;> rfl

/-- A registration follows the row of the capacity. -/
private theorem register_follows (s : State) (r : Record) (n : ObjectRef) (bits : UInt64)
    (b : Bool) : Follows (s.register r.watches n bits b)
      [(!r.watches.any (·.any (·.notification == n)) && !(b && positionFree s r 0) &&
        !([1, 2, 3].any (positionFree s r)), .watchCapacity)] fun _ => True := by
  have hf : ∀ j, s.freeWatch (r.watches.getD j none) = positionFree s r j := fun j => by
    rw [positionFree, List.getD_eq_getElem?_getD]
    rcases r.watches[j]? with _ | _ | w
    · rfl
    · rfl
    · simp [State.freeWatch, liveNotification_eq_named]
  have hw : s.watchSlot r.watches b = if b && positionFree s r 0 then some 0
      else [1, 2, 3].find? (positionFree s r) := by
    simp only [State.watchSlot, hf]; rfl
  have hh : r.watches.any (·.any (·.notification == n)) =
      (r.watches.findIdx? (·.any (·.notification == n))).isSome := List.findIdx?_isSome.symm
  unfold State.register
  rw [hh, hw]
  cases r.watches.findIdx? (·.any (·.notification == n)) with
  | some j => exact ⟨rfl, trivial⟩
  | none =>
    generalize positionFree s r = f
    cases b && f 0 with
    | true => exact ⟨rfl, trivial⟩
    | false =>
      simp only [List.find?, List.any]
      cases f 1 <;> cases f 2 <;> cases f 3 <;> first | exact ⟨rfl, trivial⟩ | exact rfl

/-- The condition of the row of the capacity, for the target `o` and the notification `n`. -/
private def full (s : State) (o n : ObjectRef) (b : Bool) : Bool :=
  let r := s.recordAt o.slot.toNat
  r.state == .alive && !r.watches.any (·.any (·.notification == n)) &&
    !(b && positionFree s r 0) && !([1, 2, 3].any (positionFree s r))

/-- **`watch` follows its table.** -/
theorem watch_follows (hs : s.Holds) (hp : s.PartsHold) (c : Ipc.Party)
    (process notification bits : UInt64) (armed : Bool) :
    Follows (s.watch c process notification bits armed)
      (watchTable s c.process process notification bits armed) fun _ => True := by
  have A : Looks (s.lookup c.process process .subscribe)
      (resolutionRows s c.process process .process .process) (rightsRows s c.process process 1)
      (pendingRows s c.process process) _ := lookup_looks s _ _ rfl rfl (by decide)
  have B : Looks (s.lookup c.process notification .signal)
      (resolutionRows s c.process notification .notification .notification)
      (rightsRows s c.process notification 1) (pendingRows s c.process notification) _ :=
    lookup_looks s _ _ rfl rfl (by decide)
  unfold State.watch
  refine Follows.congr (Follows.guard (b := bits == 0) (by simp) fun hb =>
    (A.both B).bind (rows' := [(full s (objectOf s c.process process)
      (objectOf s c.process notification) (s.ownerAt .process
        (objectOf s c.process process).slot.toNat == some (.process c.process)),
      .watchCapacity), (armed, .injectedFault)]) fun x _ hx => ?_)
    (by simp only [watchTable, full, List.flatten_cons, List.flatten_nil, List.append_assoc,
      List.cons_append, List.nil_append, List.append_nil])
  obtain ⟨o, n⟩ := x
  obtain ⟨⟨ho, -⟩, hn, hl⟩ := hx
  dsimp only at ho hn hl ⊢
  subst ho hn
  by_cases ha : (s.recordAt (objectOf s c.process process).slot.toNat).state = .alive
  · rw [ite_eq_left ha]
    refine ((register_follows s _ _ bits _).bind (rows' := [(armed, .injectedFault)])
      fun ws _ _ => ?_).congr (by
        simp only [full, ha, beq_self_eq_true, Bool.true_and, List.cons_append, List.nil_append])
    cases armed with
    | true => exact rfl
    | false => exact ⟨rfl, trivial⟩
  · rw [ite_eq_right ha]
    obtain ⟨s', _, e, -⟩ := signal_synced (synced_of_holds hs hp)
      ((liveNotification_eq_named _).trans hl) hb
    exact .skip (by simp [full, ha]) (follows_injected ⟨s', e, trivial⟩ armed)

/-! ## The phases 2 to 4 -/

section Release

open Krepi.Proofs.Creation.OccupyStepLemmas (ok_bind stage_eq commitWith_eq)
open Krepi.Spec.Objects (Key WriteSet)

private theorem ok_of_isOk {ε : Type} : ∀ {x : Except ε α}, Waits.isOk x = true → ∃ a, x = .ok a
  | .ok a, _ => ⟨a, rfl⟩

/-- **The release of an object that a live process owns succeeds**, from every state with the same
layers of the objects and capabilities. -/
private theorem released_total (h : s.LayersHold) (sk : Objects.SimpleKind) {k : Nat}
    {q : ObjectRef} (ho : s.ownerAt sk.pool k = some (.process q)) (hv : s.live q = true)
    {u : State} (hu : u.caps = s.caps) : ∃ v,
      u.objectStep (.releaseObject (s.refAt sk.pool k) sk .ordinary none false) = .ok v := by
  have hw : s.table.WellFormed := h.2.1.1.1
  have hoc : s.occupied sk.pool k = true := occupied_iff.2 ⟨_, ho⟩
  have hk : sk.kind.pool? = some sk.pool := by cases sk <;> rfl
  have hpr : sk.pool ≠ .process := by cases sk <;> decide
  have hj : (s.refAt sk.pool k).slot.toNat = k := refAt_slot (occupied_lt hoc)
  obtain ⟨x, hx, hxo, hlt⟩ := ownerAt_some ho
  obtain ⟨y, hr⟩ := ok_of_isOk ((named_eq hk _).symm.trans (named_refAt hw hoc))
  obtain ⟨_, hP, hn, hy, hl⟩ := Objects.resolve_ok hr
  obtain rfl := Option.some.inj (hk.symm.trans hP)
  rw [hj] at hy
  obtain rfl := Option.some.inj (hx.symm.trans hy)
  obtain ⟨z, hz⟩ := ok_of_isOk hv
  obtain ⟨_, hP', -, hsz, -⟩ := Objects.resolve_ok hz
  obtain rfl := Option.some.inj hP'
  have hc : (1 : UInt64).toNat ≤ (z.record.get sk.item).ordinary.toNat :=
    Nat.le_trans (Objects.ownedIn_le_of_slot? hx hxo)
      (((TeardownLemmas.closable_of_layers h).covers sk.pool sk.item
        (by cases sk <;> rfl)).2 q z hz)
  have hcr := Objects.credit_ordinary_ok.2 ⟨hc, rfl⟩
  have hrel := ReapLemmas.releaseCopy_eq (p := sk.pool) (c := s.caps.kernel.table.counts sk.pool) hl
    (by cases sk <;> decide) fun e => absurd e hpr
  obtain ⟨k', hk'⟩ : ∃ k', s.caps.kernel.releaseObject (s.refAt sk.pool k) sk .ordinary none
      false = .ok k' := by
    have hnd : [Key.slot sk.pool k, .counts sk.pool, .slot .process q.slot.toNat].Nodup := by
      simp [hpr]
    change s.caps.kernel.table.resolve _ _ = _ at hr hz
    change s.caps.kernel.table.slot? _ _ = _ at hx hsz
    simp only [Objects.Kernel.releaseObject, hr, hxo, ok_bind, ObjectTable.recordKey, hz, pure,
      Except.pure, Option.toList, List.append_nil, hj, stage_eq s.caps.kernel.table hnd
      (by simp [Objects.W])]
    rw [Objects.Refinement.buffer_release_copy (T := s.caps.kernel.table) (s := x)
      (c := s.caps.kernel.table.counts sk.pool) hk hn
      (by rw [hj]; exact hlt)
      (by rw [hj]; simp [WriteSet.slot?, WriteSet.find?, ObjectTable.item, hx])
      (by simp [WriteSet.counts?, WriteSet.find?, ObjectTable.item]), hrel, hj]
    simp [WriteSet.withRecord, WriteSet.record?, WriteSet.find?, WriteSet.setRecord,
      WriteSet.update, ok_bind, hcr, commitWith_eq, Except.map, ObjectTable.item, hsz, hpr,
      Ne.symm hpr]
  have hca : ∃ d, s.caps.apply (.kernel (.releaseObject (s.refAt sk.pool k) sk .ordinary none
      false)) = some (.ok d) := by
    simp only [Capabilities.Composed.apply, Capabilities.Composed.admits, Objects.Kernel.apply,
      h.2.2.2.2.1, hk', Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.map_some]
    exact ⟨_, rfl⟩
  obtain ⟨d, hd⟩ := hca
  exact ⟨_, by rw [State.objectStep, hu, hd]⟩

end Release

/-- **The phases 2 to 4 succeed**: a step of a process that drains its endpoints, the endpoints that
its thread is bound to, or its notifications. -/
theorem drains_total (hs : s.Holds) (hp : s.PartsHold) (target : Nat)
    (ho : s.occupied .process i = true) {q : Progress} (hq : (s.recordAt i).progress = some q)
    (h2 : 2 ≤ q.stage) (h4 : q.stage ≤ 4) (now : UInt64) :
    ∃ x, s.advance target i now false = .ok x := by
  have hS := synced_of_holds hs hp
  have hL := hs.2.2.2.2.2.2.2.2.2.2.2
  have hb := booked_of_layers hL
  have hw : s.table.WellFormed := hL.2.1.1.1
  have hv := live_processRef hw ho
  have waits : ∀ {u : State} {d}, s.drain d = .ok u → u.caps = s.caps := fun e =>
    (congrArg State.caps (inner_waits hb (.inr (.inr (.inl ⟨_, _, e⟩)))).frame :)
  cases q with
  | endpoints n =>
    simp only [State.advance, hq, State.stepEndpoints]
    cases hc : scan (s.table.capacity .endpoint) n (s.ownedBy (s.processRef i) .endpoint) with
    | none => exact ⟨_, rfl⟩
    | some e =>
      have hk : s.ownerAt .endpoint e = some (.process (s.processRef i)) :=
        eq_of_beq (scan_some.1 hc).2.2.2.1
      have he : s.occupied .endpoint e = true := occupied_iff.2 ⟨_, hk⟩
      obtain ⟨s1, r, h1, ⟨_, rfl, -⟩ | ⟨rfl, rfl, -⟩⟩ := CallLemmas.drainStep_synced hS he now
      · simp only [State.drainEndpoint, h1, bind, Except.bind]
        exact ⟨_, rfl⟩
      · obtain ⟨_, _, h3, -⟩ := drain_endpoint (ep := s1.refAt .endpoint e) hS
          (hs.1.2.2.2.2 e (occupied_lt he) he)
        obtain ⟨_, h5⟩ := released_total hL .endpoint hk hv (waits h3)
        simp only [Objects.SimpleKind.pool] at h5
        simp only [State.drainEndpoint, h1, h3, h5, bind, Except.bind]
        exact ⟨_, rfl⟩
  | bindings n =>
    obtain ⟨t, -, ht, -⟩ := thread_of_process hs.1 hs.2.2.2.2.2.2.2.2.2.2.1 ho
    simp only [State.advance, hq, State.stepBindings, injected_false, ht, bind, Except.bind]
    cases hc : scan (s.table.capacity .endpoint) n
        (s.boundElsewhere (s.processRef i) (s.threadRef t)) with
    | none => exact ⟨_, rfl⟩
    | some e =>
      have hk := (scan_some.1 hc).2.2.2.1
      simp only [State.boundElsewhere, Bool.and_eq_true] at hk
      obtain ⟨_, r, h1, ⟨_, rfl, -⟩ | ⟨rfl, -⟩⟩ := CallLemmas.drainStep_synced hS hk.1.1 now <;>
        simp only [h1] <;> exact ⟨_, rfl⟩
  | notifications n =>
    simp only [State.advance, hq, State.stepNotifications]
    cases hc : scan (s.table.capacity .notification) n
        (s.ownedBy (s.processRef i) .notification) with
    | none => exact ⟨_, rfl⟩
    | some k =>
      have hk : s.ownerAt .notification k = some (.process (s.processRef i)) :=
        eq_of_beq (scan_some.1 hc).2.2.2.1
      obtain ⟨_, _, h1, -⟩ := drain_notification hS ((liveNotification_eq_named _).trans
        (named_refAt (q := .notification) hw (occupied_iff.2 ⟨_, hk⟩)))
      obtain ⟨_, h3⟩ := released_total hL .notification hk hv (waits h1)
      simp only [Objects.SimpleKind.pool] at h3
      simp only [h1, h3, bind, Except.bind]
      exact ⟨_, rfl⟩
  | devices => exact absurd h2 (by decide)
  | _ => exact absurd h4 (by simp [Progress.stage])

/-- `PhasesSucceed` from phase 5 alone: the step of the table of a process succeeds. -/
theorem phasesSucceed_of (hs : s.Holds) (hp : s.PartsHold)
    (table : ∀ i n, s.occupied .process i = true →
      (s.recordAt i).progress = some (.table n) → ∃ s', s.stepTable i n now = .ok s') :
    PhasesSucceed s now := fun target i q ho hq h2 h5 => by
  by_cases h4 : q.stage ≤ 4
  · exact drains_total hs hp target ho hq h2 h4 now
  · cases q with
    | table n =>
      obtain ⟨_, e⟩ := table i n ho hq
      simp only [State.advance, hq, injected_false, e]
      exact ⟨_, rfl⟩
    | _ => simp only [Progress.stage] at h4 h5; omega

/-! ## Together -/

/-- **`ErrorsAsListed`**, when the phases 2 to 5 succeed from every state that satisfies the
invariants and `State.PartsHold`. -/
theorem errorsAsListed_of (phases : ∀ (s : State) (now : UInt64), s.Holds → s.PartsHold →
    PhasesSucceed s now) : ErrorsAsListed := fun s hs =>
  ⟨fun hp => ⟨fun _ _ _ armed hr => exit_errors hs hp hr armed,
      fun _ _ _ armed hr => fault_errors hs hp hr armed,
      fun _ _ now armed hr => kill_errors hs hp hr (phases s now hs hp) armed,
      fun p now armed => by
        have h := destroyStep_follows hs hp (phases s now hs hp) p armed
        refine ⟨h.error_eq, fun s' e => ?_⟩
        rw [e] at h
        exact h.2 rfl,
      fun c x n bits armed _ => (watch_follows hs hp c x n bits armed).error_eq⟩,
    fun p => (acknowledge_follows hs p).error_eq,
    fun _ x now armed hr => (reap_follows hs hr.1 x now armed).error_eq,
    fun c x y => ⟨(query_follows hs c x y).error_eq, fun status e => by
      have h := query_follows hs c x y
      rw [e] at h
      exact h.2⟩⟩

end Krepi.Proofs.Lifecycle.ErrorLemmas
