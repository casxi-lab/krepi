module

public import Krepi.Proofs.Lifecycle.LeaveLemmas
public import Krepi.Proofs.Lifecycle.ReleaseLemmas
public import Krepi.SpecProperties.Lifecycle.Properties
import Krepi.Proofs.BudgetLedger.StateLemmas
import Krepi.Proofs.Creation.OccupyLemmas
import Krepi.Proofs.Creation.SpawnLemmas
import Krepi.Proofs.Ipc.IpcStateLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Lifecycle: the first cause decides

`first_cause` is the statement `Krepi.SpecProperties.Lifecycle.FirstCauseDecides`.

- `leave_processes`: the end of a process writes its record alone among the records, as the
  statement says it.
- `Stays r r'`: a record that is not alive stays so, with its reason, its code and its fault record.
  `step_stays`: it does over every call of an entry, for a process that stays in its slot.

None of this needs `State.PartsHold`. Mathlib is imported so that the gate counts the heartbeats of
each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Lifecycle.FirstCauseLemmas

open Krepi.Spec
open Krepi.Spec.Lifecycle
open Krepi.Spec.Objects (ObjectRef Owner)
open Krepi.SpecProperties.Lifecycle
open Krepi.Proofs.BudgetLedger (exc_bind_ok exc_pure_ok exc_mapError_ok)
open Krepi.Proofs.Ipc.IpcStateLemmas (ipc_map_ok)
open Krepi.Proofs.Lifecycle.FrameLemmas Krepi.Proofs.Lifecycle.EntryLemmas
open Krepi.Proofs.Lifecycle.LinkLemmas Krepi.Proofs.Lifecycle.WaitLemmas
open Krepi.Proofs.Lifecycle.LeaveLemmas Krepi.Proofs.Lifecycle.KernelLemmas
open Krepi.Proofs.Lifecycle.ReapLemmas Krepi.Proofs.Lifecycle.ReleaseLemmas

variable {s s' u : State} {i j : Nat} {now : UInt64} {c : Ipc.Party} {p : ObjectRef}

/-! ## The records after an inner step -/

private theorem calls_processes {α : Type} {r : Except Ipc.IpcError (Ipc.State × α)}
    {o : Waits.Outcome} {a : α} (h : s.afterIpc r o = .ok (s', a)) :
    s'.processes = s.processes := by
  obtain ⟨_, _, -, rfl⟩ := afterIpc_frame h
  rfl

private theorem replies_processes : ∀ (l : List (ObjectRef × UInt64)) {s s' : State},
    l.foldlM (fun s e => s.replyDeleted e.1 e.2 now) s = .ok s' → s'.processes = s.processes
  | [], _, _, h => by obtain rfl := exc_pure_ok.1 h; rfl
  | e :: l, _, _, h => by
    rw [List.foldlM_cons] at h
    obtain ⟨_, h1, h2⟩ := exc_bind_ok.1 h
    obtain ⟨⟨_, _⟩, h3, rfl⟩ := ipc_map_ok.1 h1
    exact (replies_processes l h2).trans (calls_processes h3)

/-- **The end of a process writes its record alone** among the records. -/
theorem leave_processes {x : Cause} (h : s.leave i x now false = .ok s') :
    s'.processes = s.processes.modify i (·.leave x) := by
  obtain ⟨-, t, s1, s2, -, h1, h2, h3⟩ := leave_ok.1 h
  have e1 : s1.processes = s.processes := by
    unfold State.endWait at h1
    split at h1
    · obtain ⟨⟨_, _⟩, h4, rfl⟩ := ipc_map_ok.1 h1; exact calls_processes h4
    · obtain ⟨⟨_, _⟩, h4, rfl⟩ := ipc_map_ok.1 h1; exact calls_processes h4
    all_goals exact (congrArg State.processes (entries_keep (.inr (.inr (.inl ⟨_, h1⟩)))).1 :)
  have e2 : s2.processes = s1.processes := by
    unfold State.remove at h2
    split at h2 <;> cases h2
    rfl
  refine (congrArg State.processes (entries_keep (.inr (.inl ⟨_, h3⟩))).1 :).trans ?_
  change s2.processes.modify i _ = _
  rw [e2, e1]

/-- The record of a process after its end. -/
private theorem leave_record (hs : s.Holds) (ho : s.occupied .process i = true) {x : Cause}
    (h : s.leave i x now false = .ok s') : s'.recordAt i = (s.recordAt i).leave x := by
  have hi : i < s.processes.length := Nat.lt_of_lt_of_eq (occupied_lt ho) hs.1.1.1.symm
  have e : s'.recordAt = (s.modifyRecord i (·.leave x)).recordAt := by
    funext j; simp only [State.recordAt, leave_processes h, State.modifyRecord]
  rw [e, recordAt_modifyRecord hi, ite_eq_left rfl]

/-! ## What stays of a record -/

/-- A process that is not alive stays so, and its reason, its code and its fault record stay. -/
def Stays (r r' : Record) : Prop :=
  (r.state ≠ .alive → r'.state ≠ .alive) ∧ r'.reason = r.reason ∧ r'.code = r.code ∧
    r'.fault = r.fault

private theorem Stays.refl (r : Record) : Stays r r := ⟨id, rfl, rfl, rfl⟩

private theorem Stays.trans {a b d : Record} (h : Stays a b) (h' : Stays b d) : Stays a d :=
  ⟨fun e => h'.1 (h.1 e), h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, h'.2.2.2.trans h.2.2.2⟩

private theorem stays_eq (h : s'.processes = s.processes) (j : Nat) :
    Stays (s.recordAt j) (s'.recordAt j) := by
  rw [State.recordAt, State.recordAt, h]; exact Stays.refl _

/-- The write of a record that stays. -/
private theorem stays_modify {f : Record → Record} (hf : ∀ r, Stays r (f r))
    (h : u.processes = s.processes) (i j : Nat) :
    Stays (s.recordAt j) ((u.modifyRecord i f).recordAt j) := by
  simp only [State.recordAt, State.modifyRecord, List.getD_eq_getElem?_getD,
    List.getElem?_modify, h]
  cases s.processes[j]? with
  | none => exact Stays.refl _
  | some r =>
    by_cases e : i = j
    · simpa [e] using hf r
    · simpa [e] using Stays.refl r

private theorem stays_progress (h : u.processes = s.processes) (i : Nat) (p : Progress)
    (j : Nat) : Stays (s.recordAt j) ((u.setProgress i p).recordAt j) :=
  stays_modify (f := ({ · with progress := some p })) (fun r => Stays.refl r) h i j

/-- Over a step of a destruction of a dying process every record stays. -/
private theorem advance_stays {target : Nat} {q : Progress} {x : Step}
    (h : Advanced s target i now q s' x) (j : Nat) : Stays (s.recordAt j) (s'.recordAt j) := by
  have waits : ∀ {u v : State} {d}, u.drain d = .ok v → v.processes = u.processes := fun e =>
    (congrArg State.processes (entries_keep (.inr (.inr (.inr (.inr (.inl ⟨_, _, e⟩)))))).1 :)
  have object : ∀ {u v : State} {a}, u.objectStep a = .ok v → v.processes = u.processes :=
    fun e => by obtain ⟨_, -, -, -, -, rfl⟩ := objectStep_ok e; rfl
  cases h with
  | endpointMore _ h1 => exact stays_progress (calls_processes h1) _ _ _
  | endpointDrained _ h1 h2 h3 =>
    exact stays_progress (((object h3).trans (waits h2)).trans (calls_processes h1)) _ _ _
  | bindingMore _ _ h1 => exact stays_progress (calls_processes h1) _ _ _
  | bindingDrained _ _ h1 => exact stays_progress (calls_processes h1) _ _ _
  | notification _ h1 h2 => exact stays_progress ((object h2).trans (waits h1)) _ _ _
  | table h1 =>
    obtain ⟨c, v, s2, -, h2, rfl⟩ := stepTable_ok h1
    refine stays_progress ?_ _ _ _
    rcases h2 with ⟨_, -, h2⟩ | ⟨-, h2⟩
    · exact (congrArg State.processes
        (entries_keep (.inr (.inr (.inr (.inr (.inr ⟨_, h2⟩)))))).1 :)
    · exact (replies_processes _ h2 :)
  | frame _ => exact stays_eq rfl j
  | dead =>
    exact stays_modify (f := ({ · with state := .dead, progress := none }))
      (fun _ => ⟨fun _ => nofun, rfl, rfl, rfl⟩) rfl i j
  | _ => exact stays_progress rfl _ _ _

/-- Over a release every record stays, of a process that stays in its slot. -/
private theorem release_stays {t o : Nat} {q : ObjectRef} (hs : s.Holds)
    (hr : Reaped s s' i t o q now) (hj : s'.occupied .process j = true) :
    Stays (s.recordAt j) (s'.recordAt j) := by
  have r := hr.reads hs
  have hne : j ≠ i := fun e => by
    rw [State.occupied, r.ownerAt, ite_eq_left (.inl ⟨rfl, e⟩)] at hj
    cases hj
  have e := r.records j hne
  have hst : (s'.recordAt j).state = (s.recordAt j).state := (congrArg Record.state e :)
  exact ⟨fun h => by rw [hst]; exact h, (congrArg Record.reason e :), (congrArg Record.code e :),
    (congrArg Record.fault e :)⟩

private theorem link_stays (s : State) (a b j : Nat) :
    Stays (s.recordAt j) ((s.link a b).recordAt j) := by
  have keep : ∀ {u : State} {f : Record → Record} (i : Nat),
      Stays (s.recordAt j) (u.recordAt j) → (∀ r, Stays r (f r)) →
        Stays (s.recordAt j) ((u.modifyRecord i f).recordAt j) :=
    fun i h hf => h.trans (stays_modify hf rfl i j)
  simp only [State.link]
  refine keep _ ?_ (by exact fun r => Stays.refl r)
  have h1 := keep (f := ({ · with previousSibling := (s.recordAt b).lastChild })) a
    (Stays.refl _) fun r => Stays.refl r
  split <;> exact keep _ h1 (by exact fun r => Stays.refl r)

private theorem takes_processes {q : ObjectRef} : ∀ (l : List Nat) {s s' : State},
    l.foldlM (fun s _ => s.takePage q) s = .ok s' → s'.processes = s.processes
  | [], _, _, h => by obtain rfl := exc_pure_ok.1 h; rfl
  | _ :: l, _, _, h => by
    rw [List.foldlM_cons] at h
    obtain ⟨_, h1, h2⟩ := exc_bind_ok.1 h
    refine (takes_processes l h2).trans ?_
    unfold State.takePage at h1
    split at h1 <;> cases h1
    rfl

/-- Over the commit of a creation the record of every process stays. -/
private theorem commit_stays {a : Commit} {r : Creation.FirstCaps.Spawned} (hs : s.Holds)
    (hc : s.Running c) (h : s.commit c a now = .ok (s', r)) (hj : s.occupied .process j = true) :
    Stays (s.recordAt j) (s'.recordAt j) := by
  unfold State.commit at h
  obtain ⟨s1, h1, h⟩ := exc_bind_ok.1 h
  have C := charged_of_requeueOwner hs hc h1
  have hl := (charged_holds hs C).2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨⟨caps, new⟩, h2, h⟩ := exc_bind_ok.1 h
  obtain ⟨_, _, _, _, st⟩ := Creation.SpawnLemmas.spawnCommit_ok hl.1 (exc_mapError_ok.1 h2)
  obtain ⟨_, x, _, q, _, F, -, e, -⟩ := st.occupied.facts
  have ht : s1.table = s.table := (congrArg State.table C.state :)
  have hne : j ≠ new.child.slot.toNat := fun e' => by
    have hx : s1.table.slot? .process j = some x := by
      rw [e', show new.child.slot = q from congrArg ObjectRef.slot e]; exact F.processVacant
    have hf := F.processFree
    rw [State.occupied, State.ownerAt, ← ht, hx, Option.bind_some] at hj
    unfold Objects.Slot.owner? at hj
    unfold Objects.Slot.isFree at hf
    split at hj <;> simp_all
  obtain ⟨l, -, h⟩ := exc_bind_ok.1 h
  obtain ⟨s2, h3, h⟩ := exc_bind_ok.1 h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (exc_pure_ok.1 h)
  unfold State.start at h3
  obtain ⟨_, -, h3⟩ := exc_bind_ok.1 h3
  obtain ⟨s3, h4, h3⟩ := exc_bind_ok.1 h3
  obtain rfl := exc_pure_ok.1 h3
  have hp : s3.processes = s.processes :=
    (takes_processes _ h4).trans (congrArg State.processes C.state :)
  have e : s3.init new.child (.process c.process) =
      (s3.modifyRecord new.child.slot.toNat fun _ => .new).link new.child.slot.toNat
        c.process.slot.toNat := rfl
  change Stays _ ((s3.init new.child (.process c.process)).recordAt j)
  rw [e]
  refine .trans ?_ (link_stays _ _ _ j)
  rw [recordAt_modifyRecord_ne hne]
  exact stays_eq hp j

/-- **No call of an entry makes a process alive again, and none changes its cause**, for a process
that is not alive and stays in its slot. -/
theorem step_stays (hs : s.Holds) {e : EntryPoint} (h : State.StepBy e s s')
    (hj : staysIn s s' .process j) (ha : (s.recordAt j).state ≠ .alive) :
    Stays (s.recordAt j) (s'.recordAt j) := by
  by_cases h1 : e = .init
  · subst h1
    obtain ⟨x, hx, hp, h⟩ := h
    cases x <;> cases hx
    obtain ⟨⟨_, _⟩, h3, rfl⟩ := ipc_map_ok.1 h
    exact commit_stays hs hp.1 h3 hj.1
  by_cases h2 : e = .reap
  · subst h2
    obtain ⟨_, _, _, _, _, _, hr⟩ := ran_of_step hs h
    exact (release_stays hr.holds hr.release hj.2.1 :)
  cases callCases hs h1 h2 h with
  | same => exact Stays.refl _
  | @leave i x _ _ _ _ ha' _ h =>
    have hne : j ≠ i := fun e => ha (e ▸ ha')
    have e : s'.recordAt j = (s.modifyRecord i (·.leave x)).recordAt j := by
      simp only [State.recordAt, leave_processes h, State.modifyRecord]
    rw [e, recordAt_modifyRecord_ne hne]
    exact Stays.refl _
  | advance _ _ _ _ A => exact advance_stays A j
  | @release i o _ _ _ _ hd ho _ hw h =>
    have hso : (s.processRef o).slot.toNat = o := refAt_slot (occupied_lt ho)
    obtain ⟨_, _, hr⟩ := reaped_of_release hs hd hw (by rw [hso]; exact h)
    exact release_stays hs hr hj.2.1
  | asid _ _ _ => exact stays_progress rfl _ _ _
  | tables _ _ _ _ => exact stays_progress rfl _ _ _
  | frame _ _ _ _ => exact stays_eq rfl j
  | @register i _ _ _ ws _ _ _ _ _ _ =>
    exact stays_modify (f := ({ · with watches := ws })) (fun r => Stays.refl r) rfl i j
  | signal _ _ _ h =>
    exact stays_eq (congrArg State.processes (entries_keep (.inl ⟨_, _, h⟩)).1 :) j

/-! ## The statement -/

/-- The end of a process that is alive and not the root by its own thread. -/
private theorem self_record (hs : s.Holds) (ha : s.alive p = true) (hr : isTheRoot s p = false)
    {x : Cause} {step : Step} (h : s.endSelf p x now false = .ok (s', step)) :
    s'.recordAt p.slot.toNat = (s.recordAt p.slot.toNat).leave x ∧ step = .noReturn := by
  rw [isTheRoot_eq] at hr
  simp only [State.endSelf, hr, ha, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨_, h1, e⟩ := ipc_map_ok.1 h
  cases e
  simp only [State.alive, Bool.and_eq_true] at ha
  exact ⟨leave_record hs (processRef_of_live ha.1).2.2 h1, rfl⟩

/-- **`FirstCauseDecides`.** -/
theorem first_cause : FirstCauseDecides := by
  intro s hs
  have hw := hs.1
  have hq := hs.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨fun c code now s' step hp hr h => ?_, fun p record now s' step hp hr h => ?_,
    fun c h now s' step hp e => ?_, fun e s' h i _ hi ha => ?_, fun p now armed ha => ?_⟩
  · unfold State.exit at h
    split at h
    · cases h
    · obtain ⟨h1, h2⟩ := self_record hs hp.1.1 hr h
      exact ⟨h1, h2⟩
  · obtain ⟨h1, h2⟩ := self_record hs hp.1.1 hr h
    exact ⟨h1, h2⟩
  · unfold State.kill at e
    obtain ⟨p, hl, e⟩ := exc_bind_ok.1 e
    obtain rfl := objectOf_lookup hl
    have hv : s.live (objectOf s c.process h) = true := (live_eq_named _).trans (lookup_ok hl rfl)
    generalize objectOf s c.process h = p at *
    obtain ⟨hpr, hlt, ho⟩ := processRef_of_live hv
    dsimp only
    have root : (s.recordAt p.slot.toNat).state ≠ .alive → s.isRoot p = false := fun hn =>
      Bool.eq_false_iff.2 fun hr => hn (hs.2.2.2.2.2.2.2.1 _ hlt
        (by simpa only [State.isRoot, hv, Bool.true_and, beq_iff_eq] using hr))
    refine ⟨fun ha hr => ?_, fun hd => ?_, fun hd => ?_⟩
    · rw [isTheRoot_eq] at hr
      simp only [hr, ha, Bool.false_eq_true, ↓reduceIte] at e
      obtain ⟨t, ht, hl, rfl⟩ := killed_ok.1 e
      refine ⟨leave_record hs ho hl, ?_⟩
      obtain ⟨d, hd, -, -, -, hh, hu, -⟩ := running_thread hw hq hp.1
      rw [hpr] at ht
      have hc : s.isCurrent t = decide (p = c.process) := by
        simp only [State.isCurrent, hd, Option.any_some]
        by_cases e : d.thread = t
        · have : p = c.process :=
            Option.some.inj ((threadOf_some ht).2.symm.trans (e ▸ hh))
          simp [e, this]
        · have : p ≠ c.process := fun e' => e (Option.some.inj (hu.symm.trans (e' ▸ ht)))
          simp [e, this]
      by_cases e : p = c.process <;> simp [hc, e]
    · simp only [root (by rw [hd]; decide), hd, Bool.false_eq_true, ↓reduceIte] at e
      exact e
    · simp only [root (by rw [hd]; decide), hd, Bool.false_eq_true, ↓reduceIte] at e
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (exc_pure_ok.1 e)
      exact ⟨rfl, rfl⟩
  · obtain ⟨h1, h2⟩ := step_stays hs h hi ha
    exact ⟨h1 ha, h2⟩
  · have ha : s.alive p = false := by rw [State.alive, live_eq_named]; exact ha
    have hr : s.isRoot p = false := Bool.eq_false_iff.2 fun hr => by
      simp only [State.isRoot, Bool.and_eq_true, beq_iff_eq] at hr
      have hx := hs.2.2.2.2.2.2.2.1 _ (processRef_of_live hr.1).2.1 hr.2
      simp [State.alive, hr.1, hx] at ha
    have key : ∀ x, s.endSelf p x now armed = .ok (s, .noReturn) := fun x => by
      simp only [State.endSelf, hr, ha, Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun t code hc => ?_, fun record => key _⟩
    unfold State.exit
    rw [ite_eq_right (by unfold EXIT_CODE_MAX; omega)]
    exact key _

end Krepi.Proofs.Lifecycle.FirstCauseLemmas
