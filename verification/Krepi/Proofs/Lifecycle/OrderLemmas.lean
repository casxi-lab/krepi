module

public import Krepi.Proofs.Lifecycle.FirstCauseLemmas
public import Krepi.Proofs.Lifecycle.TableLemmas
public import Krepi.SpecProperties.Lifecycle.AlignParts
import Krepi.Proofs.Lifecycle.DrainLemmas
import Krepi.Proofs.Lifecycle.InitLemmas
import Krepi.Proofs.Lifecycle.ReapStatementLemmas
import Krepi.Proofs.Vm.OperationLemmas
import Krepi.Proofs.Vm.OtherLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Lifecycle: the order of the children and the homes

- `calls_acts`: a call of an entry other than `init` and `reap` acts on one record and keeps the
  processes, the threads and the links, or it releases a dead process.
- `children_order`: the children stay in the order of their creation, and what a step of a
  destruction does to the process that it reaches.
- `homes_match`: the homes match the thread pools.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Lifecycle.OrderLemmas

open Krepi.Spec
open Krepi.Spec.Lifecycle
open Krepi.Spec.Objects (ObjectRef)
open Krepi.SpecProperties.Lifecycle
open Krepi.Proofs.BudgetLedger (exc_bind_ok)
open Krepi.Proofs.Lifecycle.RelationLemmas Krepi.Proofs.Lifecycle.FrameLemmas
open Krepi.Proofs.Lifecycle.DescentLemmas Krepi.Proofs.Lifecycle.EntryLemmas
open Krepi.Proofs.Lifecycle.KernelLemmas Krepi.Proofs.Lifecycle.AcknowledgeLemmas
open Krepi.Proofs.Lifecycle.LedgerLemmas Krepi.Proofs.Lifecycle.ChainLemmas
open Krepi.Proofs.Lifecycle.FadesLemmas Krepi.Proofs.Lifecycle.LeaveLemmas
open Krepi.Proofs.Lifecycle.DrainLemmas Krepi.Proofs.Lifecycle.TableLemmas
open Krepi.Proofs.Lifecycle.ReapLemmas Krepi.Proofs.Lifecycle.ReleaseLemmas
open Krepi.Proofs.Lifecycle.ReapStatementLemmas Krepi.Proofs.Lifecycle.FirstCauseLemmas

variable {s s' : State} {i : Nat} {now : UInt64}

/-! ## What a call acts on -/

private theorem progress_state (b : State) (i : Nat) (p : Progress) :
    ((b.setProgress i p).recordAt i).state = (b.recordAt i).state := by
  simp only [State.setProgress, State.modifyRecord, State.recordAt, List.getD_eq_getElem?_getD,
    List.getElem?_modify]
  cases b.processes[i]? <;> simp

/-- **A step of a destruction acts on the record of its process**, which stays dying but for the
step of phase 7, whose state is explicit. -/
theorem advanced_acts (hs : s.Holds) (ho : s.occupied .process i = true) {target : Nat}
    {q : Progress} {x : Step} (hq : (s.recordAt i).progress = some q)
    (h : Advanced s target i now q s' x) :
    Acts s s' i ∧ (q ≠ .children → (s'.recordAt i).state = (s.recordAt i).state) := by
  by_cases h4 : q.stage ≤ 4
  · obtain ⟨a, b, p, rfl, R⟩ := drain_run hs ho hq h4 h
    refine ⟨Acts.trans (R.inner.acts i) (Acts.trans (R.released.acts i) (acts_setProgress b i p)),
      fun _ => (progress_state b i p).trans ?_⟩
    have h1 := (R.inner.acts (i + 1)).records i (by omega)
    have h2 := (R.released.acts (i + 1)).records i (by omega)
    rw [h2, h1]
  have hl := hs.2.2.2.2.2.2.2.2.2.2.2
  cases h with
  | table e =>
    obtain ⟨c, v, d, R, rfl⟩ := table_run hs ho e
    refine ⟨Acts.trans (R.released.acts i) (Acts.trans (R.inner.acts i) (acts_setProgress d i _)),
      fun _ => (progress_state d i _).trans ?_⟩
    have h1 := (R.released.acts (i + 1)).records i (by omega)
    have h2 := (R.inner.acts (i + 1)).records i (by omega)
    rw [h2, h1]
  | asid => exact ⟨acts_setProgress s i _, fun _ => progress_state s i _⟩
  | tables => exact ⟨acts_setProgress s i _, fun _ => progress_state s i _⟩
  | frame e =>
    obtain ⟨-, -, -, ⟨-, rfl, -⟩ | ⟨_, _, -, rfl, -⟩⟩ :=
      Vm.OperationLemmas.revokeStep_ok hl.2.2.2.1 e <;>
    exact ⟨by apply acts_of_processes <;> rfl, fun _ => rfl⟩
  | framesDone e =>
    obtain ⟨-, -, -, ⟨-, rfl, -⟩ | ⟨_, _, -, rfl, -⟩⟩ :=
      Vm.OperationLemmas.revokeStep_ok hl.2.2.2.1 e <;>
    exact ⟨Acts.trans (by apply acts_of_processes <;> rfl) (acts_setProgress _ i _),
      fun _ => progress_state _ i _⟩
  | release _ =>
    exact ⟨Acts.trans (by apply acts_of_processes <;> rfl) (acts_setProgress _ i _),
      fun _ => progress_state _ i _⟩
  | dead => exact ⟨acts_modifyRecord s i fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun e => absurd rfl e⟩
  | _ => exact absurd (by simp [Progress.stage]) h4

/-- The end of a process acts on its record. -/
theorem left_acts (hs : s.Holds) {c : Cause} (h : s.leave i c now false = .ok s') :
    Acts s s' i := by
  have hb := booked_of_layers hs.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨-, t, s1, s2, -, h1, h2, h3⟩ := leave_ok.1 h
  have n1 : Inner s s1 := by
    unfold State.endWait at h1
    split at h1 <;> first
      | exact inner_calls hb hs.1.1.2.2.2.2.2.2.1 (.inl h1)
      | exact inner_waits hb (.inl ⟨t, h1⟩)
  have R := removed_of_ok n1.booked h2
  have b2 := R.booked
  have n3 := inner_notify _ (s := s2.modifyRecord i (·.leave c))
    ⟨b2.wellFormed, b2.holds, b2.root⟩ h3
  exact Acts.trans ((n1.trans (inner_removed R)).acts i)
    (Acts.trans (acts_modifyRecord s2 i (f := (·.leave c)) fun _ => ⟨rfl, rfl, rfl, rfl⟩)
      (n3.acts i))

/-- **A call of an entry other than `init` and `reap`** acts on one record, or releases a dead
process. -/
theorem calls_acts (hs : s.Holds) (h : Calls s s') :
    (∃ i, Acts s s' i) ∨ ∃ i t u q now, Reaped s s' i t u q now := by
  have hb := booked_of_layers hs.2.2.2.2.2.2.2.2.2.2.2
  cases h with
  | same => exact .inl ⟨0, (Inner.refl hb).acts 0⟩
  | leave _ _ _ _ h => exact .inl ⟨_, left_acts hs h⟩
  | advance _ ho _ hq h => exact .inl ⟨_, (advanced_acts hs ho hq h).1⟩
  | @release _ o _ _ _ _ hd ho _ hw h =>
    have e : (s.processRef o).slot.toNat = o := refAt_slot (occupied_lt ho)
    obtain ⟨t, u, R⟩ := reaped_of_release hs hd hw (by rw [e]; exact h)
    exact .inr ⟨_, t, u, _, _, R⟩
  | asid _ _ _ => exact .inl ⟨_, acts_setProgress s _ _⟩
  | tables _ _ _ hv =>
    obtain ⟨-, rfl⟩ := Vm.OtherLemmas.other_reset hv
    exact .inl ⟨_, Acts.trans (by apply acts_of_processes <;> rfl) (acts_setProgress _ _ _)⟩
  | @frame i v x ho _ hp e =>
    obtain ⟨_, _, _, _, -, -, hk, -⟩ := frame_ok hs ho hp e
    exact .inl ⟨i, acts_of_sheds (s := s) (s' := s.putVm v) (count_sheds hk) rfl rfl rfl rfl rfl i⟩
  | register _ _ _ _ _ _ => exact .inl ⟨_, acts_modifyRecord s _ fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩
  | signal _ _ _ h => exact .inl ⟨0, (inner_signal hb h).acts 0⟩

/-! ## The homes -/

/-- **The whole of `HomesMatchPools`.** -/
theorem homes_match : HomesMatchPools := by
  refine ⟨fun s hs => homes_agree hs, fun s s' i t hs h ho ho' ht => ?_⟩
  rcases h with h | h
  · obtain ⟨_, _, _, _, _, _, hr⟩ := ran_of_step hs h
    exact homes_released hr.holds hr.release ho ho' ht
  · have C := callCases hs (e := .destroyStep) (by decide) (by decide) h
    rcases calls_acts hs C with ⟨_, A⟩ | ⟨_, _, _, _, _, R⟩
    · rw [(SameRoles.reads A.roles).2.2.2.2.2.2.2.2.2.2.1, ho] at ho'
      cases ho'
    · exact homes_released hs R ho ho' ht

/-! ## The children -/

/-- The dispatch runs on the thread of a process exactly when it runs on a thread of it. -/
private theorem current_home (hs : s.Holds) {p : ObjectRef} {t : Nat}
    (ht : s.threadOf p = some t) :
    s.isCurrent t = s.dispatch.any fun d => s.homeAt d.thread == some p := by
  unfold State.isCurrent
  cases s.dispatch with
  | none => rfl
  | some d =>
    rw [Option.any_some, Option.any_some, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    exact ⟨fun e => e ▸ (threadOf_some ht).2, fun e => Option.some.inj
      ((home_unique hs.1 hs.2.2.2.2.2.2.2.2.2.2.1 e).2.2.1.symm.trans ht)⟩

private theorem map_again {r : Except Error State} {x : Step}
    (h : r.map (·, Step.again) = .ok (s', x)) : r = .ok s' ∧ Step.again = x := by
  cases r with
  | error _ => cases h
  | ok _ => cases h; exact ⟨rfl, rfl⟩

/-- **The whole of `ChildrenInOrder`.** -/
theorem children_order : ChildrenInOrder := by
  refine ⟨fun e s s' hs h o ho hst => ?_, fun s s' target now step hs hQ h => ?_⟩
  · intro rest
    by_cases hi : e = .init
    · subst hi
      rw [ite_eq_left rfl]
      exact InitLemmas.init_children hs h hst
    rw [ite_eq_right hi]
    by_cases hr : e = .reap
    · subst hr
      exact childrenInOrder_reap hs h hst
    rcases calls_acts hs (callCases hs hi hr h) with ⟨_, A⟩ | ⟨_, _, _, _, _, R⟩
    · rw [childrenAt_congr A.roles.caps fun j =>
        ⟨(Acts.linksAt A j).1, (Acts.linksAt A j).2.2.2⟩]
      refine (List.filter_eq_self.2 fun x hx => ?_).symm
      rw [(SameRoles.reads A.roles).2.2.2.2.2.2.2.2.2.2.1, State.occupied,
        (mem_childrenAt hs.1 (hs.2.2.2.1 o ho hst.1)).1 hx]
      rfl
    · exact childrenInOrder_released hs R hst
  · unfold State.destroyStep at h
    obtain ⟨t, ht, h⟩ := exc_bind_ok.1 h
    obtain ⟨⟨v, a⟩, hr, h⟩ := exc_bind_ok.1 h
    obtain ⟨hd, hv, -, htop⟩ := (dying_descend hs ht).2 _ hr
    obtain ⟨rfl, -, -⟩ := dying_ok ht
    intro w r
    obtain rfl : v = w := hv
    have ho : s.occupied .process w = true := hd.occupied
    have hl : w < s.processes.length := Nat.lt_of_lt_of_eq (occupied_lt ho) hs.1.1.1.symm
    have hf := inFlight_false hQ w
    have hp : ∀ {q}, r.progress = some q → r.state = .dying := dying_of_progress hs.2.1 ho
    have alt : ∀ {a b : ProcessState}, r.state = a → a ≠ b → r.state ≠ b := fun e n e' =>
      n (e.symm.trans e')
    have cases3 : r.state = .alive ∨ r.state = .dead ∨ r.state = .dying := by
      cases r.state <;> simp
    rcases cases3 with hst | hst | hst
    · have kind : (s.recordAt w).state = .alive := hst
      have no : r.state ≠ .dying := alt hst (by decide)
      cases a with
      | none => exact absurd (htop rfl) no
      | some o =>
        simp only [hf, kind, Bool.false_eq_true,
          ↓reduceIte] at h
        obtain ⟨u, hu, h1, rfl⟩ := killed_ok.1 h
        have A := left_acts hs h1
        have e : s'.recordAt = (s.modifyRecord w (·.leave .kill)).recordAt := by
          funext j; simp only [State.recordAt, leave_processes h1, State.modifyRecord]
        refine ⟨fun j _ hj => congrArg Record.state (A.records j hj), fun _ => ⟨?_, ?_⟩,
          fun e => absurd e (alt hst (by decide)), fun e => ?_⟩
        · rw [e, recordAt_modifyRecord hl, ite_eq_left rfl]; rfl
        · rw [current_home hs hu]
        · exact absurd (e.elim hp fun h => h.2) no
    · have kind : (s.recordAt w).state = .dead := hst
      have no : r.state ≠ .dying := alt hst (by decide)
      cases a with
      | none => exact absurd (htop rfl) no
      | some o =>
        simp only [hf, kind, Bool.false_eq_true,
          ↓reduceIte] at h
        obtain ⟨h1, rfl⟩ := map_again (injected_ok.1 h).2
        obtain ⟨hoo, -, hw⟩ := hd.above o rfl
        have e : (s.processRef o).slot.toNat = o := refAt_slot (occupied_lt hoo)
        obtain ⟨_, _, R⟩ := reaped_of_release hs hst hw (by rw [e]; exact h1)
        have R := R.reads hs
        refine ⟨fun j _ hj => (fields_of_unchained (R.records j hj)).1,
          fun e => absurd e (alt hst (by decide)), fun _ => ⟨?_, rfl⟩,
          fun e => absurd (e.elim hp fun h => h.2) no⟩
        rw [State.occupied, R.ownerAt, ite_eq_left (.inl ⟨rfl, rfl⟩)]; rfl
    · have kind : (s.recordAt w).state = .dying := hst
      simp only [hf, kind, Bool.false_eq_true,
        ↓reduceIte] at h
      obtain ⟨q, hq, h1⟩ := advance_ok h
      obtain ⟨A, stays⟩ := advanced_acts hs ho hq h1
      refine ⟨fun j _ hj => congrArg Record.state (A.records j hj),
        fun e => absurd e (alt hst (by decide)), fun e => absurd e (alt hst (by decide)),
        fun e => ?_⟩
      obtain rfl : q = .children := by
        refine Classical.byContradiction fun hn => ?_
        rcases e with e | ⟨e, -⟩
        · exact hn (Option.some.inj (hq.symm.trans e))
        · exact absurd (show r.state = .dead from (stays hn).symm.trans e) (alt hst (by decide))
      cases h1
      refine ⟨childrenAt_of_first ?_, (recordAt_modifyRecord hl _ w).trans (ite_eq_left rfl), rfl⟩
      have hb : s.below w = none := hd.below
      simpa [State.below, kind, hq] using hb

end Krepi.Proofs.Lifecycle.OrderLemmas
