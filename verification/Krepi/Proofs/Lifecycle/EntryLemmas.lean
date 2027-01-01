module

public import Krepi.Proofs.Lifecycle.DescentLemmas
public import Krepi.Proofs.Creation.LedgerLemmas
import Krepi.Proofs.BudgetLedger.AccountLemmas
import Krepi.Proofs.BudgetLedger.StateLemmas
import Krepi.Proofs.BudgetLedger.ThreadSlotLemmas
import Krepi.Proofs.Ipc.IpcStateLemmas
import Krepi.Proofs.Waits.WaitStateLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Lifecycle: what the success of an entry has run

The calls of other components that a successful entry has made, as equations in their order, and
the state that it has written after them. Nothing is said here of what those calls do, but for the
requeue of the owner and for the object that a lookup gives (`lookup_ok`).

- `leave_ok`, `killed_ok`: a process that leaves Alive. `leave_armed`, `killed_armed`: the
  injected fault takes the place of the success alone.
- `requeueOwner_eq`: the requeue of the owner succeeds, with the state that it leaves. `Charged`
  is what the others read of that state, and `charged_holds` keeps the invariants.
- `stepTable_ok`, `advance_ok`: a step of a destruction, with one constructor of `Advanced` for
  each branch of a phase, by the progress that the step has found.
- `callCases`: a call of `exit`, `fault`, `kill`, `destroyStep`, `acknowledge` or `watch` does one
  of the things of `Calls`.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Lifecycle.EntryLemmas

open Krepi.Spec
open Krepi.Spec.Lifecycle
open Krepi.Spec.Objects (ObjectRef ObjectTable Pool)
open Krepi.SpecProperties.Lifecycle (named)
open Krepi.Proofs.BudgetLedger (exc_bind_ok exc_pure_ok exc_mapError_ok)
open Krepi.Proofs.Creation.LedgerLemmas (Live Accounted charged charge_eq charge_apply
  charged_accounted)
open Krepi.Proofs.Lifecycle.RelationLemmas
open Krepi.Proofs.Lifecycle.FrameLemmas Krepi.Proofs.Lifecycle.DescentLemmas

variable {s s' : State} {i : Nat} {now : UInt64} {armed : Bool}

/-! ## The fault-injection point -/

/-- Without an armed point a result is itself. -/
theorem injected_false {α : Type} (r : Except Error α) : injected false r = r := by
  cases r <;> rfl

private theorem inject_ok {u : Unit} (h : inject armed = .ok u) : armed = false := by
  cases armed with
  | false => rfl
  | true => exact absurd h (by simp [inject])

/-- A success behind a fault-injection point is one with the point not armed. -/
theorem injected_ok {α : Type} {r : Except Error α} {a : α} :
    injected armed r = .ok a ↔ armed = false ∧ r = .ok a := by
  cases armed with
  | false => rw [injected_false]; simp
  | true => cases r <;> simp [injected, inject, bind, Except.bind]

private theorem bind_injected {α β : Type} (x : Except Error α) (f : α → Except Error β) :
    (x >>= fun a => injected armed (f a)) = injected armed (x >>= f) := by
  cases x <;> rfl

private theorem map_step {r : Except Error State} {x y : Step} :
    r.map (·, y) = .ok (s', x) ↔ r = .ok s' ∧ y = x := by
  cases r <;> simp [Except.map]

private theorem map_fst {r : Except Error (State × Step)} (h : r.map (·.1) = .ok s') :
    ∃ x, r = .ok (s', x) := by
  cases r with
  | error e => exact absurd h (by simp [Except.map])
  | ok a =>
    obtain rfl : a.1 = s' := Except.ok.inj h
    exact ⟨a.2, rfl⟩

/-! ## Leaving Alive -/

/-- What a process that leaves Alive has run: the end of the wait of its thread, the removal of the
thread, the write of the record, and the signals of its registrations. -/
theorem leave_ok {c : Cause} : s.leave i c now armed = .ok s' ↔ armed = false ∧
    ∃ t s1 s2, s.threadOf (s.processRef i) = some t ∧ s.endWait t now = .ok s1 ∧
      s1.remove t now = .ok s2 ∧
      (s2.modifyRecord i (·.leave c)).notify (s.recordAt i).watches = .ok s' := by
  unfold State.leave State.phase0
  simp only [exc_bind_ok, exc_pure_ok, thread_ok]
  constructor
  · rintro ⟨t, ht, _, ⟨s1, h1, s2, h2, rfl⟩, _, h3, _, ha, rfl⟩
    exact ⟨inject_ok ha, t, s1, s2, ht, h1, h2, h3⟩
  · rintro ⟨rfl, t, s1, s2, ht, h1, h2, h3⟩
    exact ⟨t, ht, _, ⟨s1, h1, s2, h2, rfl⟩, _, h3, (), rfl, rfl⟩

/-- An armed point changes the success of `leave` alone. -/
theorem leave_armed {c : Cause} :
    s.leave i c now armed = injected armed (s.leave i c now false) := by
  have h : ∀ b, s.leave i c now b = s.thread (s.processRef i) >>= fun t =>
      s.phase0 i t c now >>= fun s1 => injected b (s1.notify (s.recordAt i).watches) :=
    fun _ => rfl
  rw [h armed, h false]
  simp only [injected_false, ← bind_injected]

/-- What a kill of an alive process has run, and what it gives. -/
theorem killed_ok {x : Step} : s.killed i now armed = .ok (s', x) ↔
    ∃ t, s.threadOf (s.processRef i) = some t ∧ s.leave i .kill now armed = .ok s' ∧
      x = if s.isCurrent t then .noReturn else .again := by
  unfold State.killed
  simp only [exc_bind_ok, exc_pure_ok, thread_ok, Prod.mk.injEq]
  constructor
  · rintro ⟨t, ht, _, hl, rfl, rfl⟩
    exact ⟨t, ht, hl, rfl⟩
  · rintro ⟨t, ht, hl, rfl⟩
    exact ⟨t, ht, s', hl, rfl, rfl⟩

/-- An armed point changes the success of `killed` alone. -/
theorem killed_armed : s.killed i now armed = injected armed (s.killed i now false) := by
  have h : ∀ b, s.killed i now b = s.thread (s.processRef i) >>= fun t =>
      s.leave i .kill now b >>= fun s' =>
        pure (s', if s.isCurrent t then Step.noReturn else Step.again) := fun _ => rfl
  rw [h armed, h false, leave_armed (armed := armed)]
  cases s.thread (s.processRef i) with
  | error e => rfl
  | ok t => cases s.leave i .kill now false <;> cases armed <;> rfl

/-! ## The requeue of the owner -/

/-- The state after the requeue of `thread`: when the dispatch runs on its context, the dispatch is
charged up to `now` and goes on from there; otherwise it is the state before. -/
def requeued (s : State) (thread : ObjectRef) (now : UInt64) : State :=
  { s with
    ledger := match s.dispatch.filter (·.owner == thread) with
      | some d => charged s.ledger (s.threadRef d.thread) d.owner d.since now
      | none => s.ledger
    dispatch := s.dispatch.map fun d =>
      if d.owner == thread then ⟨d.thread, now, s.ipc.contextOwner d.thread⟩ else d }

/-- `s1` is `s` but for a ledger that has been charged and a dispatch of the same thread. -/
structure Charged (s s1 : State) : Prop where
  state : s1 = { s with ledger := s1.ledger, dispatch := s1.dispatch }
  ledger : Accounted s.ledger s1.ledger
  source : ∀ x, (s1.ledger.state.recordAt x).source = (s.ledger.state.recordAt x).source
  dispatch : s1.dispatch.map (·.thread) = s.dispatch.map (·.thread)

private theorem live_ledger (h : s.PoolsAgree) {r : ObjectRef} (hr : named s .thread r = true) :
    Live s.ledger r := by
  have hn : s.ledger.state.table.numberNat .thread = s.table.numberNat .thread := by
    simp only [ObjectTable.numberNat, h.1]
  have e : s.ledger.state.resolve r =
      ({ s.ledger.state with table := s.table } : BudgetLedger.State).resolve r :=
    BudgetLedger.threadSlot_resolve_congr hn ((threadPoolsAgree h).2.2 _)
  rw [named_eq (k := .thread) rfl] at hr
  cases hx : s.table.resolve r .thread with
  | error e => rw [hx] at hr; exact absurd hr (by simp [Waits.isOk])
  | ok x => exact e.trans (by simp only [BudgetLedger.State.resolve, hx])

/-- For a caller that runs the requeue of the owner succeeds, and only charges. -/
theorem requeueOwner_eq (hs : s.Holds) {c : Ipc.Party} (hr : s.Running c) (now : UInt64) :
    s.requeueOwner c.process now = .ok (requeued s c.thread now) ∧
      Charged s (requeued s c.thread now) := by
  obtain ⟨hw, -, -, -, -, -, -, -, -, -, hp, hl⟩ := hs
  obtain ⟨d, hd, -, ht, -, hh, hu, hrun, -, -⟩ := running_thread hw hp hr
  have hq : s.requeueOwner c.process now = if d.owner == c.thread then
      ((s.ipc.requeue d.thread now).map s.putIpc).mapError (fun _ => Error.broken .ipc)
      else .ok s := by
    unfold State.requeueOwner
    rw [thread_ok.2 hu, hd, ht]
    rfl
  rw [hq]
  cases hb : (d.owner == c.thread) with
  | false =>
    have e1 : s.dispatch.filter (·.owner == c.thread) = none := by
      rw [hd]; simp only [Option.filter, hb, Bool.false_eq_true, ↓reduceIte]
    have e2 : (s.dispatch.map fun d => if d.owner == c.thread then
        (⟨d.thread, now, s.ipc.contextOwner d.thread⟩ : Ipc.Dispatch) else d) = s.dispatch := by
      rw [hd]; simp only [Option.map_some, hb, Bool.false_eq_true, ↓reduceIte]
    have e : requeued s c.thread now = s := by unfold requeued; rw [e1, e2]
    rw [e]
    exact ⟨rfl, rfl, ⟨hl.2.2.1.1, hl.2.2.1.2, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩,
      fun _ => rfl, rfl⟩
  | true =>
    have hn : Live s.ledger (s.threadRef d.thread) :=
      live_ledger hp.2.2 (named_refAt (q := .thread) (i := d.thread) hl.2.1.1.1
        (home_unique hw hp hh).2.2.2.2.1)
    have hno : Live s.ledger d.owner := by rw [beq_iff_eq.1 hb, ht]; exact hn
    have hsrc : ∀ x, ((charged s.ledger (s.threadRef d.thread) d.owner d.since now).state.recordAt
        x).source = (s.ledger.state.recordAt x).source := fun x =>
      ((BudgetLedger.account_state
        (charge_apply hn hno d.since now hl.2.2.2.2.2.1)).2.2.2.2.2.1 x).2
    have hq1 : s.ipc.requeue d.thread now = .ok { s.ipc with
        ledger := charged s.ledger (s.threadRef d.thread) d.owner d.since now
        dispatch := some ⟨d.thread, now, s.ipc.contextOwner d.thread⟩ } := by
      have h : s.ipc.ledger.account (.charge (s.ipc.threadRef d.thread) d.owner d.since now) =
        .ok (charged s.ledger (s.threadRef d.thread) d.owner d.since now) :=
        charge_eq hn hno d.since now
      have hid : s.ipc.dispatch = some d := hd
      simp only [Ipc.State.requeue, Ipc.State.charge, Ipc.State.withLedger, hid, hrun, h,
        beq_self_eq_true, Bool.and_self, ↓reduceIte, Except.map]
      simp only [State.ipc, Ipc.State.contextOwner, Ipc.State.threadRef, Ipc.State.table, hsrc]
    have e1 : s.dispatch.filter (·.owner == c.thread) = some d := by
      rw [hd]; simp only [Option.filter, hb, ↓reduceIte]
    have e2 : (s.dispatch.map fun d => if d.owner == c.thread then
        (⟨d.thread, now, s.ipc.contextOwner d.thread⟩ : Ipc.Dispatch) else d) =
          some ⟨d.thread, now, s.ipc.contextOwner d.thread⟩ := by
      rw [hd]; simp only [Option.map_some, hb, ↓reduceIte]
    have e : requeued s c.thread now = { s with
        ledger := charged s.ledger (s.threadRef d.thread) d.owner d.since now
        dispatch := some ⟨d.thread, now, s.ipc.contextOwner d.thread⟩ } := by
      unfold requeued; rw [e1, e2]
    rw [e, hq1]
    exact ⟨rfl, rfl, charged_accounted hn hno d.since now hl.2.2.1.1 hl.2.2.1.2
      hl.2.2.2.2.2.1, hsrc, by simp only [hd, Option.map_some]⟩

/-- What a requeue of the owner that has succeeded has done. -/
theorem charged_of_requeueOwner (hs : s.Holds) {c : Ipc.Party} (hr : s.Running c)
    (h : s.requeueOwner c.process now = .ok s') : Charged s s' := by
  obtain ⟨e, hc⟩ := requeueOwner_eq hs hr now
  rw [← Except.ok.inj (e.symm.trans h)]
  exact hc

/-- A charge of the dispatch keeps the twelve invariants. -/
theorem charged_holds (hs : s.Holds) (h : Charged s s') : s'.Holds := by
  obtain ⟨l, d, rfl⟩ : ∃ l d, s' = { s with ledger := l, dispatch := d } := ⟨_, _, h.state⟩
  have hl : Accounted s.ledger l := h.ledger
  have hsrc : ∀ x, (l.state.recordAt x).source = (s.ledger.state.recordAt x).source := h.source
  have hd : d.map (·.thread) = s.dispatch.map (·.thread) := h.dispatch
  have ha := acts_of_processes (s := s) (s' := { s with ledger := l, dispatch := d })
    rfl rfl rfl hl.creator hl.table rfl 0
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hs
  refine ⟨h1, h2, h3, Acts.childrenLinked ha h4, SameRoles.ownersAcyclic ha.roles h5, ?_, ?_, h8,
    h9, h10, ⟨fun t ht => (SameRoles.paired ha.roles ha.creator t).trans (h11.1 t ht),
      h11.2.1, ?_⟩,
    ⟨h12.1, h12.2.1, ⟨hl.wellFormed, hl.holds⟩, h12.2.2.2.1, h12.2.2.2.2.1,
      hl.root.trans h12.2.2.2.2.2.1, h12.2.2.2.2.2.2⟩⟩
  · intro t ht p hh hv
    have hx := h6 t ht p hh hv
    have hc : ({ s with ledger := l, dispatch := d } : State).isCurrent t = s.isCurrent t := by
      have k : ∀ o : Option Ipc.Dispatch,
          (o.any fun x => x.thread == t) = (o.map (·.thread)).any (· == t) :=
        fun o => by cases o <;> rfl
      unfold State.isCurrent
      exact (k d).trans ((congrArg (Option.any (· == t)) hd).trans (k s.dispatch).symm)
    have hq : ∀ k, ({ s with ledger := l, dispatch := d } : State).ipc.queue k = s.ipc.queue k :=
      fun k => Ipc.IpcStateLemmas.queueFrom_congr (s := s.ipc)
        (s' := ({ s with ledger := l, dispatch := d } : State).ipc) (fun _ => rfl)
        s.ipc.threadCapacity (s.ipc.endpointAt k).first
    simp only [State.removed, hc, hq] at hx ⊢
    exact hx
  · have hle : l.lentAt = s.ledger.lentAt := by
      funext x; simp only [BudgetLedger.Composed.lentAt, hl.lentTo]
    have hca : l.creatorAt = s.ledger.creatorAt := by
      funext x; simp only [BudgetLedger.Composed.creatorAt, hl.creator]
    intro i hi ho
    obtain ⟨hx, g6, g9, g11⟩ := h7 i hi ho
    exact ⟨hx, fun h t ht => ⟨(g6 h t ht).1, (hsrc t).trans (g6 h t ht).2⟩, g9,
      fun h => ⟨(g11 h).1, (g11 h).2.1, fun t ht =>
        ⟨(congrFun hle t).trans ((g11 h).2.2 t ht).1, fun u hu e =>
          ((g11 h).2.2 t ht).2 u hu ((congrFun hca u).symm.trans e)⟩⟩⟩
  · have hb := h11.2.2
    unfold State.PoolsAgree at hb
    rw [← hl.table] at hb
    exact hb

/-! ## The steps of a destruction -/

/-- What a step of phase 5 has run: the step of the teardown; the ends of the pauses on what a
pending revocation has removed, or else the ends of the calls of the deleted reply capabilities;
and the write of the progress. -/
theorem stepTable_ok {next : UInt64} (h : s.stepTable i next now = .ok s') : ∃ c v s2,
    s.caps.state.teardownStep (s.processRef i) next = .ok (c, v) ∧
      ((∃ j, s.caps.state.pendingTarget? (s.processRef i) next.toNat = some j ∧
          (removedEntries s.caps.state c).foldlM (·.unpauseHolder ·)
            (s.putCaps (s.caps.after c)) = .ok s2) ∨
        s.caps.state.pendingTarget? (s.processRef i) next.toNat = none ∧
          (s.replies (s.processRef i) next).foldlM (fun s e => s.replyDeleted e.1 e.2 now)
            (s.putCaps (s.caps.after c)) = .ok s2) ∧
      s' = s2.setProgress i (match v with
        | .next n => .table n
        | .complete => .asid false) := by
  cases hp : s.caps.state.pendingTarget? (s.processRef i) next.toNat with
  | some j =>
    simp only [State.stepTable, hp] at h
    obtain ⟨⟨c, v⟩, hc, h⟩ := exc_bind_ok.1 h
    obtain ⟨s2, h2, h⟩ := exc_bind_ok.1 h
    exact ⟨c, v, s2, exc_mapError_ok.1 hc, .inl ⟨j, rfl, h2⟩, (exc_pure_ok.1 h).symm⟩
  | none =>
    simp only [State.stepTable, hp] at h
    obtain ⟨⟨c, v⟩, hc, h⟩ := exc_bind_ok.1 h
    obtain ⟨s2, h2, h⟩ := exc_bind_ok.1 h
    exact ⟨c, v, s2, exc_mapError_ok.1 hc, .inr ⟨rfl, h2⟩, (exc_pure_ok.1 h).symm⟩

/-- The successes of a step of the destruction of the process of slot `i`, whose progress is the
first index: the calls that the step has made, in order, the state after it and what it gives. -/
inductive Advanced (s : State) (target i : Nat) (now : UInt64) : Progress → State → Step → Prop
  | devices : Advanced s target i now .devices (s.setProgress i (.endpoints 0)) .again
  | endpoints {c : Nat} :
      scan (s.table.capacity .endpoint) c (s.ownedBy (s.processRef i) .endpoint) = none →
      Advanced s target i now (.endpoints c) (s.setProgress i
        (scanned (s.table.capacity .endpoint) c .endpoints (.bindings 0))) .again
  | endpointMore {c e : Nat} {s1 : State} :
      scan (s.table.capacity .endpoint) c (s.ownedBy (s.processRef i) .endpoint) = some e →
      s.drainStep (s.refAt .endpoint e) now = .ok (s1, .more) →
      Advanced s target i now (.endpoints c) (s1.setProgress i (.endpoints e)) .again
  | endpointDrained {c e : Nat} {b : ObjectRef} {s1 s2 s3 : State} :
      scan (s.table.capacity .endpoint) c (s.ownedBy (s.processRef i) .endpoint) = some e →
      s.drainStep (s.refAt .endpoint e) now = .ok (s1, .drained b) →
      s1.drain (.endpoint (s.refAt .endpoint e) b) = .ok s2 →
      s2.objectStep (.releaseObject (s.refAt .endpoint e) .endpoint .ordinary none false) =
        .ok s3 →
      Advanced s target i now (.endpoints c) (s3.setProgress i (.endpoints (e + 1))) .again
  | bindings {c t : Nat} : s.threadOf (s.processRef i) = some t →
      scan (s.table.capacity .endpoint) c (s.boundElsewhere (s.processRef i) (s.threadRef t)) =
        none →
      Advanced s target i now (.bindings c) (s.setProgress i
        (scanned (s.table.capacity .endpoint) c .bindings (.notifications 0))) .again
  | bindingMore {c t e : Nat} {s1 : State} : s.threadOf (s.processRef i) = some t →
      scan (s.table.capacity .endpoint) c (s.boundElsewhere (s.processRef i) (s.threadRef t)) =
        some e →
      s.drainStep (s.refAt .endpoint e) now = .ok (s1, .more) →
      Advanced s target i now (.bindings c) (s1.setProgress i (.bindings e)) .again
  | bindingDrained {c t e : Nat} {b : ObjectRef} {s1 : State} :
      s.threadOf (s.processRef i) = some t →
      scan (s.table.capacity .endpoint) c (s.boundElsewhere (s.processRef i) (s.threadRef t)) =
        some e →
      s.drainStep (s.refAt .endpoint e) now = .ok (s1, .drained b) →
      Advanced s target i now (.bindings c) (s1.setProgress i (.bindings (e + 1))) .again
  | notifications {c : Nat} :
      scan (s.table.capacity .notification) c (s.ownedBy (s.processRef i) .notification) = none →
      Advanced s target i now (.notifications c) (s.setProgress i
        (scanned (s.table.capacity .notification) c .notifications (.table 0))) .again
  | notification {c k : Nat} {s1 s2 : State} :
      scan (s.table.capacity .notification) c (s.ownedBy (s.processRef i) .notification) =
        some k →
      s.drain (.notification (s.refAt .notification k)) = .ok s1 →
      s1.objectStep (.releaseObject (s.refAt .notification k) .notification .ordinary none
        false) = .ok s2 →
      Advanced s target i now (.notifications c) (s2.setProgress i (.notifications (k + 1))) .again
  | table {n : UInt64} {s1 : State} : s.stepTable i n now = .ok s1 →
      Advanced s target i now (.table n) s1 .again
  | asid {b : Bool} {x : AddressSpace} : s.heldSpace i = .ok x →
      s.loaded (s.processRef i) = false →
      Advanced s target i now (.asid b) (s.setProgress i (.asid true)) (.plan (.release x.asid))
  | tables {b : Bool} : Advanced s target i now (.tables b) (s.setProgress i (.tables true))
      (.plan (.reset (s.spaceAt i).tables))
  | frame {v : Vm.State} {f : Nat} :
      s.vm.revokeStep (s.processRef i) = .ok (v, .plan (.zero f)) →
      Advanced s target i now .frames (s.putVm v) (.plan (.zero f))
  | framesDone {v : Vm.State} : s.vm.revokeStep (s.processRef i) = .ok (v, .done) →
      Advanced s target i now .frames ((s.putVm v).setProgress i .release) .again
  | release {x : AddressSpace} : s.heldSpace i = .ok x →
      Advanced s target i now .release (State.setProgress { s with
        asids := s.asids.modify (x.asid - 1) ({ · with held := false })
        addressSpaces := s.addressSpaces.set i none } i .children) .again
  | dead : Advanced s target i now .children (s.stepDead i) (if i = target then .done else .again)

private theorem frames_ok {target : Nat} {x : Step} (h : s.stepFrames i = .ok (s', x)) :
    Advanced s target i now .frames s' x := by
  simp only [State.stepFrames] at h
  cases hv : s.vm.revokeStep (s.processRef i) with
  | error e => simp [hv] at h
  | ok r =>
    obtain ⟨v, y⟩ := r
    cases y with
    | again => simp [hv] at h
    | done =>
      simp only [hv] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      exact .framesDone hv
    | plan p =>
      cases p with
      | zero f =>
        simp only [hv] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
        exact .frame hv
      | _ => simp [hv] at h

/-- What a step of the destruction of the process of slot `i` has run. -/
theorem advance_ok {target : Nat} {x : Step} (h : s.advance target i now armed = .ok (s', x)) :
    ∃ p, (s.recordAt i).progress = some p ∧ Advanced s target i now p s' x := by
  cases hp : (s.recordAt i).progress with
  | none => simp [State.advance, hp] at h
  | some p =>
    refine ⟨p, rfl, ?_⟩
    cases p with
    | devices =>
      simp only [State.advance, hp] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj (injected_ok.1 h).2)
      exact .devices
    | endpoints c =>
      simp only [State.advance, hp] at h
      obtain ⟨h1, rfl⟩ := map_step.1 h
      cases hs : scan (s.table.capacity .endpoint) c (s.ownedBy (s.processRef i) .endpoint) with
      | none =>
        simp only [State.stepEndpoints, hs] at h1
        obtain rfl := Except.ok.inj (injected_ok.1 h1).2
        exact .endpoints hs
      | some e =>
        simp only [State.stepEndpoints, hs, State.drainEndpoint] at h1
        obtain ⟨⟨s1, r⟩, h2, h3⟩ := exc_bind_ok.1 h1
        cases r with
        | more =>
          obtain ⟨_, -, h4⟩ := exc_bind_ok.1 h3
          obtain rfl := exc_pure_ok.1 h4
          exact .endpointMore hs h2
        | drained b =>
          obtain ⟨s2, h4, h5⟩ := exc_bind_ok.1 h3
          obtain ⟨s3, h6, h7⟩ := exc_bind_ok.1 h5
          obtain rfl := exc_pure_ok.1 h7
          exact .endpointDrained hs h2 h4 h6
    | bindings c =>
      simp only [State.advance, hp, State.stepBindings] at h
      obtain ⟨h1, rfl⟩ := map_step.1 h
      obtain ⟨t, ht, h2⟩ := exc_bind_ok.1 (injected_ok.1 h1).2
      have ht' := thread_ok.1 ht
      cases hs : scan (s.table.capacity .endpoint) c
          (s.boundElsewhere (s.processRef i) (s.threadRef t)) with
      | none =>
        simp only [hs] at h2
        obtain rfl := exc_pure_ok.1 h2
        exact .bindings ht' hs
      | some e =>
        simp only [hs] at h2
        obtain ⟨⟨s1, r⟩, h3, h4⟩ := exc_bind_ok.1 h2
        cases r with
        | more =>
          obtain rfl := exc_pure_ok.1 h4
          exact .bindingMore ht' hs h3
        | drained b =>
          obtain rfl := exc_pure_ok.1 h4
          exact .bindingDrained ht' hs h3
    | notifications c =>
      simp only [State.advance, hp] at h
      obtain ⟨h1, rfl⟩ := map_step.1 h
      cases hs : scan (s.table.capacity .notification) c
          (s.ownedBy (s.processRef i) .notification) with
      | none =>
        simp only [State.stepNotifications, hs] at h1
        obtain rfl := Except.ok.inj (injected_ok.1 h1).2
        exact .notifications hs
      | some k =>
        simp only [State.stepNotifications, hs] at h1
        obtain ⟨s1, h2, h3⟩ := exc_bind_ok.1 h1
        obtain ⟨s2, h4, h5⟩ := exc_bind_ok.1 h3
        obtain rfl := exc_pure_ok.1 h5
        exact .notification hs h2 h4
    | table n =>
      simp only [State.advance, hp] at h
      obtain ⟨h1, rfl⟩ := map_step.1 (injected_ok.1 h).2
      exact .table h1
    | asid b =>
      simp only [State.advance, hp, State.stepAsid] at h
      obtain ⟨y, hy, h⟩ := exc_bind_ok.1 (injected_ok.1 h).2
      cases hl : s.loaded (s.processRef i) with
      | true => simp [hl, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
      | false =>
        simp only [hl, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (exc_pure_ok.1 h)
        exact .asid hy hl
    | tables b =>
      simp only [State.advance, hp, State.stepTables] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj (injected_ok.1 h).2)
      exact .tables
    | frames =>
      simp only [State.advance, hp] at h
      exact frames_ok h
    | release =>
      simp only [State.advance, hp, State.stepRelease] at h
      obtain ⟨h1, rfl⟩ := map_step.1 (injected_ok.1 h).2
      obtain ⟨y, hy, h2⟩ := exc_bind_ok.1 h1
      obtain rfl := exc_pure_ok.1 h2
      exact .release hy
    | children =>
      simp only [State.advance, hp] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj (injected_ok.1 h).2)
      exact .dead

/-! ## The calls -/

/-- What a successful call of `exit`, `fault`, `kill`, `destroyStep`, `acknowledge` or `watch`
does, and on what: nothing; the leave of an alive process that is not the root; a step of the
worker, which is dying; the release of a dead child by its owner; the end of a plan of 6a, 6b or
6c; or a registration, or one signal. -/
inductive Calls (s : State) : State → Prop
  | same : Calls s s
  | leave {i : Nat} {c : Cause} {now : UInt64} {s1 : State} : s.Quiet →
      s.occupied .process i = true → (s.recordAt i).state = .alive →
      s.ownerAt .process i ≠ some .kernel → s.leave i c now false = .ok s1 → Calls s s1
  | advance {t i : Nat} {now : UInt64} {p : Progress} {s1 : State} {x : Step} : s.Quiet →
      s.occupied .process i = true → (s.recordAt i).state = .dying →
      (s.recordAt i).progress = some p → Advanced s t i now p s1 x → Calls s s1
  | release {i o : Nat} {now : UInt64} {s1 : State} : s.Quiet →
      s.occupied .process i = true → (s.recordAt i).state = .dead →
      s.occupied .process o = true → s.below o = some i →
      s.ownerAt .process i = some (.process (s.processRef o)) →
      s.release i o now = .ok s1 → Calls s s1
  | asid {i : Nat} {b : Bool} : s.occupied .process i = true → s.inFlight i = true →
      (s.recordAt i).progress = some (.asid b) → Calls s (s.setProgress i (.tables false))
  | tables {i : Nat} {b : Bool} {v : Vm.State} : s.occupied .process i = true →
      s.inFlight i = true → (s.recordAt i).progress = some (.tables b) →
      s.vm.other (.reset (s.processRef i)) = some v →
      Calls s ((s.putVm v).setProgress i .frames)
  | frame {i : Nat} {v : Vm.State} {x : Vm.Step} : s.occupied .process i = true →
      s.inFlight i = true → (s.recordAt i).progress = some .frames →
      s.vm.acknowledge (s.processRef i) = .ok (v, x) → Calls s (s.putVm v)
  | register {i : Nat} {n : ObjectRef} {bits : UInt64} {byOwner : Bool}
      {ws : List (Option Registration)} : s.Quiet → s.occupied .process i = true →
      (s.recordAt i).state = .alive → named s .notification n = true → bits ≠ 0 →
      s.register (s.recordAt i).watches n bits byOwner = .ok ws →
      Calls s (s.modifyRecord i ({ · with watches := ws }))
  | signal {n : ObjectRef} {bits : UInt64} {s1 : State} : s.Quiet →
      named s .notification n = true → bits ≠ 0 → s.signal n bits = .ok s1 → Calls s s1

/-- Between two transitions no plan is in flight for any slot. -/
theorem inFlight_false (h : s.Quiet) (i : Nat) : s.inFlight i = false := by
  have h1 : (s.recordAt i).progress.any (·.inFlight) = false := by
    simp only [State.recordAt, List.getD_eq_getElem?_getD]
    cases hx : s.processes[i]? with
    | none => rfl
    | some r => exact h.1 r (List.mem_of_getElem? hx)
  have h2 : (s.spaceAt i).head.inFlight = false := by
    simp only [State.spaceAt, List.getD_eq_getElem?_getD]
    cases hx : s.spaces[i]? with
    | none => rfl
    | some x => exact (h.2 x (List.mem_of_getElem? hx)).1
  simp only [State.inFlight, h1, h2, Bool.or_self]

/-- The object of a lookup for an operation on a process or on a notification is live. -/
theorem lookup_ok {p r : ObjectRef} {h : UInt64} {u : Capabilities.Use} {q : Pool}
    (e : s.lookup p h u = .ok r) (hq : (Capabilities.objectKind u.kind).pool? = some q) :
    named s q r = true := by
  unfold State.lookup at e
  split at e
  · rename_i f hf
    obtain rfl := Except.ok.inj e
    obtain ⟨_, -, -, -, -, -, ⟨x, hx⟩, -⟩ := Waits.WaitStateLemmas.lookupFor_ok hf
    have hx' : s.table.resolve f.object (Capabilities.objectKind u.kind) = .ok x := hx
    simp only [named_eq hq, hx', Waits.isOk]
  · exact absurd e (by simp)

private theorem leave_calls (hq : s.Quiet) {p : ObjectRef} {c : Cause} (ha : s.alive p = true)
    (hr : ¬ s.isRoot p = true) (h : s.leave p.slot.toNat c now false = .ok s') : Calls s s' := by
  simp only [State.alive, Bool.and_eq_true, beq_iff_eq] at ha
  refine .leave hq (processRef_of_live ha.1).2.2 ha.2 (fun hk => hr ?_) h
  simp only [State.isRoot, ha.1, hk, beq_self_eq_true, Bool.and_self]

private theorem endSelf_calls (hq : s.Quiet) {p : ObjectRef} {c : Cause} {x : Step}
    (h : s.endSelf p c now false = .ok (s', x)) : Calls s s' := by
  unfold State.endSelf at h
  split at h
  · obtain rfl := (Prod.mk.inj (Except.ok.inj h)).1
    exact .same
  · rename_i hr
    split at h
    · rename_i ha
      exact leave_calls hq ha hr (map_step.1 h).1
    · obtain rfl := (Prod.mk.inj (Except.ok.inj h)).1
      exact .same

private theorem destroyStep_calls (hs : s.Holds) (hq : s.Quiet) {p : ObjectRef} {x : Step}
    (h : s.destroyStep p now false = .ok (s', x)) : Calls s s' := by
  unfold State.destroyStep at h
  obtain ⟨t, ht, h⟩ := exc_bind_ok.1 h
  obtain ⟨r, hr, h⟩ := exc_bind_ok.1 h
  obtain ⟨hd, -, hk, htop⟩ := (dying_descend hs ht).2 r hr
  have hf := inFlight_false hq r.process
  cases hst : (s.recordAt r.process).state with
  | dying =>
    simp only [hf, hst, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨_, hp, ha⟩ := advance_ok h
    exact .advance hq hd.occupied hst hp ha
  | alive =>
    cases ha : r.above with
    | none => exact absurd (hst.symm.trans (htop ha)) (by simp)
    | some o =>
      simp only [hf, hst, ha, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨_, -, hl, -⟩ := killed_ok.1 h
      exact .leave hq hd.occupied hst hk hl
  | dead =>
    cases ha : r.above with
    | none => exact absurd (hst.symm.trans (htop ha)) (by simp)
    | some o =>
      simp only [hf, hst, ha, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨ho, hb, hw⟩ := hd.above o ha
      exact .release hq hd.occupied hst ho hb hw (map_step.1 (injected_ok.1 h).2).1

private theorem kill_calls (hs : s.Holds) (hq : s.Quiet) {c : Ipc.Party} {hd : UInt64} {x : Step}
    (h : s.kill c hd now false = .ok (s', x)) : Calls s s' := by
  unfold State.kill at h
  obtain ⟨p, hp, h⟩ := exc_bind_ok.1 h
  have hv : s.live p = true := (live_eq_named p).trans (lookup_ok hp rfl)
  by_cases hr : s.isRoot p = true
  · simp only [hr, ↓reduceIte] at h
    obtain rfl := (Prod.mk.inj (exc_pure_ok.1 h)).1
    exact .same
  · have hf : s.isRoot p = false := by simpa using hr
    cases hst : (s.recordAt p.slot.toNat).state with
    | alive =>
      simp only [hf, hst, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨_, -, hl, -⟩ := killed_ok.1 h
      exact leave_calls hq (by simp only [State.alive, hv, hst, beq_self_eq_true, Bool.and_self])
        hr hl
    | dying =>
      simp only [hf, hst, Bool.false_eq_true, ↓reduceIte] at h
      exact destroyStep_calls hs hq h
    | dead =>
      simp only [hf, hst, Bool.false_eq_true, ↓reduceIte] at h
      obtain rfl := (Prod.mk.inj (exc_pure_ok.1 h)).1
      exact .same

private theorem acknowledge_calls (hs : s.Holds) {p : ObjectRef} {x : Step}
    (h : s.acknowledge p = .ok (s', x)) : Calls s s' := by
  unfold State.acknowledge at h
  obtain ⟨t, ht, h⟩ := exc_bind_ok.1 h
  obtain ⟨r, hr, h⟩ := exc_bind_ok.1 h
  have ho := ((dying_descend hs ht).2 r hr).1.occupied
  cases hf : s.inFlight r.process with
  | false => simp [hf, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  | true =>
    simp only [hf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases hp : (s.recordAt r.process).progress with
    | none => simp [hp, throw, throwThe, MonadExceptOf.throw] at h
    | some q =>
      cases q with
      | asid b =>
        simp only [hp] at h
        obtain rfl := (Prod.mk.inj (exc_pure_ok.1 h)).1
        exact .asid ho hf hp
      | tables b =>
        cases hv : s.vm.other (.reset (s.processRef r.process)) with
        | none => simp [hp, hv, throw, throwThe, MonadExceptOf.throw] at h
        | some v =>
          simp only [hp, hv] at h
          obtain rfl := (Prod.mk.inj (exc_pure_ok.1 h)).1
          exact .tables ho hf hp hv
      | frames =>
        simp only [hp, State.acknowledgeFrame] at h
        cases hv : s.vm.acknowledge (s.processRef r.process) with
        | error e => simp [hv] at h
        | ok y =>
          obtain ⟨v, y⟩ := y
          cases y with
          | done => simp [hv] at h
          | again =>
            simp only [hv] at h
            obtain rfl := (Prod.mk.inj (Except.ok.inj h)).1
            exact .frame ho hf hp hv
          | plan a =>
            cases a with
            | zero f =>
              simp only [hv] at h
              obtain rfl := (Prod.mk.inj (Except.ok.inj h)).1
              exact .frame ho hf hp hv
            | _ => simp [hv] at h
      | _ => simp [hp, throw, throwThe, MonadExceptOf.throw] at h

private theorem watch_calls (hq : s.Quiet) {c : Ipc.Party} {hd hn bits : UInt64}
    (h : s.watch c hd hn bits false = .ok s') : Calls s s' := by
  unfold State.watch at h
  by_cases hb : bits = 0
  · simp [hb, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  simp only [hb, ↓reduceIte] at h
  obtain ⟨⟨p, n⟩, hl, h⟩ := exc_bind_ok.1 h
  obtain ⟨hp, hn⟩ : s.lookup c.process hd .subscribe = .ok p ∧
      s.lookup c.process hn .signal = .ok n := by
    unfold State.lookupBoth at hl
    cases h1 : s.lookup c.process hd .subscribe <;> cases h2 : s.lookup c.process hn .signal <;>
      simp [h1, h2, both] at hl ⊢
    exact hl
  have hv : s.live p = true := (live_eq_named p).trans (lookup_ok hp rfl)
  have hn : named s .notification n = true := lookup_ok hn rfl
  by_cases ha : (s.recordAt p.slot.toNat).state = .alive
  · simp only [ha, ↓reduceIte] at h
    obtain ⟨ws, hw, h⟩ := exc_bind_ok.1 h
    obtain ⟨_, -, h⟩ := exc_bind_ok.1 h
    obtain rfl := exc_pure_ok.1 h
    exact .register hq (processRef_of_live hv).2.2 ha hn hb hw
  · simp only [ha, ↓reduceIte] at h
    exact .signal hq hn hb (injected_ok.1 h).2

/-- A call of an entry other than `init` and `reap`, with what the dispatch guarantees of it, does
one of the things of `Calls`. -/
theorem callCases (hs : s.Holds) {e : EntryPoint} (hi : e ≠ .init) (hr : e ≠ .reap)
    (h : State.StepBy e s s') : Calls s s' := by
  obtain ⟨c, rfl, hp, h⟩ := h
  cases c with
  | init _ _ _ => exact (hi rfl).elim
  | reap _ _ _ => exact (hr rfl).elim
  | exit c code t =>
    have hq : s.Quiet := hp.2
    obtain ⟨x, h⟩ := map_fst (r := s.exit c code t false) h
    unfold State.exit at h
    split at h
    · exact absurd h (by simp)
    · exact endSelf_calls hq h
  | fault p r t =>
    have hq : s.Quiet := hp.2
    obtain ⟨x, h⟩ := map_fst (r := s.fault p r t false) h
    exact endSelf_calls hq h
  | kill c hd t =>
    have hq : s.Quiet := hp.2
    obtain ⟨x, h⟩ := map_fst (r := s.kill c hd t false) h
    exact kill_calls hs hq h
  | destroyStep p t =>
    have hq : s.Quiet := hp
    obtain ⟨x, h⟩ := map_fst (r := s.destroyStep p t false) h
    exact destroyStep_calls hs hq h
  | acknowledge p =>
    obtain ⟨x, h⟩ := map_fst (r := s.acknowledge p) h
    exact acknowledge_calls hs h
  | watch c hd hn bits =>
    have hq : s.Quiet := hp.2
    exact watch_calls hq h

end Krepi.Proofs.Lifecycle.EntryLemmas
