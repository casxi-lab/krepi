module

public import Krepi.Statements.BudgetLedger.Charge
public import Krepi.Statements.BudgetLedger.Replenish
public import Krepi.Statements.BudgetLedger.Ledger
public import Krepi.Proofs.BudgetLedger.Refinement.AccountsLemmas
public import Krepi.Proofs.BudgetLedger.Refinement.StagingLemmas
import Krepi.Proofs.BudgetLedger.ChargeLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Budget ledger: refinement of the charging entries

The entries that charge a dispatch, bring credit up to date or read it, and
the building of a ledger. Each function of the code has its theorem: the
body, which reads the resolutions that the entry passes to it, and the entry,
which resolves its references and stages its keys before.

- `charge`: `charge_body_spec` and `charge_spec`. The body writes the record
  of the owner and the class ledger of its class and reads the record of the
  thread after both, which may be that of the owner; the two writes keep the
  `cpu` of every record, so the sum of the CPU time stays in 64 bits.
- `replenish`: `replenish_class_spec` and `replenish_thread_spec` for the two
  forms of the target, `replenish_body_spec` and `replenish_spec`. A class is
  staged twice and no record is written for it.
- `available`: `available_body_spec` and `available_spec`. The record of the
  owner of a source is read by its slot number alone.
- `cpu_time`: `cpu_time_body_spec` and `cpu_time_spec`.
- `Ledger::new`: `new_spec`.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.BudgetLedger Krepi.Spec.BudgetLedger
open Krepi.Statements Krepi.Statements.BudgetLedger
open Krepi.Statements.BudgetLedger.Objects (refOf)
open Krepi.Proofs.Objects.Refinement
open Krepi.Proofs.BudgetLedger.Refinement.ValuesLemmas
open Krepi.Proofs.BudgetLedger.Refinement.AccountsLemmas
open Krepi.Proofs.BudgetLedger.Refinement.CopiesLemmas
open Krepi.Proofs.BudgetLedger.Refinement.StagingLemmas

namespace Krepi.Proofs.BudgetLedger.Refinement.EntryChargingLemmas

variable {l : ledger.Ledger} {t : objects.ObjectTable} {s : State}

/-! ## `charge` -/

/-- The body of `charge`: on resolutions of the thread and of the owner that
stand for those of the state, it gives the state of `State.charge`, or its
error with the ledger unchanged. -/
theorem charge_body_spec (thread owner : objects.ObjectRef)
    (x y : core.result.Result objects.Slot objects.ObjectError) (since now : U64)
    (hs : StateRepr l t s) (hx : Resolved s thread x) (hy : Resolved s owner y)
    (hP : 1 ≤ s.ledger.P) (hn : since.val ≤ now.val)
    (ho : (s.recordAt owner.slot.val).spent.toNat ≤ since.val - s.ledger.E)
    (hc : (s.ledger.classes.get (s.recordAt owner.slot.val).cls).spent.toNat ≤
      since.val - s.ledger.E)
    (hu : (s.recordAt thread.slot.val).cpu.toNat ≤ since.val - s.ledger.E) :
    ledger.charging.charge l thread x owner y since now ⦃ r l' =>
      Writes (StateRepr · t ·) (fun _ _ => True) (errorOf · = ·) l r l'
          ((s.charge (refOf thread) (refOf owner) (word64 since) (word64 now)).map (·, ())) ∧
        (r = .Ok () → Frame [owner.slot.val, thread.slot.val] l l') ⦄ := by
  unfold ledger.charging.charge
  obtain ⟨h1, h2, hi⟩ | ⟨e, h1, h2⟩ := resolve_slot_cases hs hx
  · obtain ⟨h3, h4, hj⟩ | ⟨e, h3, h4⟩ := resolve_slot_cases hs hy
    · simp only [h1, h3, bind_ok, branch_ok]
      simp only [State.charge, h2, h4, exc_ok_bind, exc_pure, word64_toNat]
      step with period_of_spec l as ⟨p, hp⟩
      rw [hs.ledger_eq] at hp
      step as ⟨record, hrec⟩
      have hk : classOf record.class = (s.recordAt owner.slot.val).cls := by rw [← hrec]; rfl
      rw [← hrec] at ho
      step as ⟨r2, hr2⟩
      step as ⟨l1, hl1, hf1⟩
      step as ⟨cl, hcl⟩
      replace hcl : classLedgerOf cl = s.ledger.classes.get (classOf record.class) := hcl
      rw [← hk, ← hcl] at hc
      step as ⟨charged, hch⟩
      step as ⟨l2, hl2, hf2⟩
      replace hl2 : StateRepr l2 t (chargeOwner s owner.slot.val since.val now.val) := by
        rw [hr2, hch, hcl, hk, hrec] at hl2
        exact hl2
      step as ⟨ran, hran⟩
      have hcpu : ran.cpu.val ≤ since.val := by
        have h : (recordOf ran).cpu.toNat ≤ since.val := by
          rw [hran, chargeOwner_cpu]; exact hu.trans (Nat.sub_le _ _)
        rwa [recordOf_cpu, word64_toNat] at h
      step as ⟨i, hiv⟩
      step as ⟨i1, hi1⟩
      step as ⟨l3, hl3, hf3⟩
      simp only [Except.map, writes_ok_ok]
      refine ⟨⟨trivial, ?_⟩, fun _ => frame_two (frame_skip hf1 hf2) hf3⟩
      have hsum : i1.val = (recordOf ran).cpu.toNat + (now.val - since.val) := by
        rw [recordOf_cpu, word64_toNat, hi1, hiv]
      rw [recordOf_with_cpu, word64_of_val hsum, hran] at hl3
      exact hl3
    · simp only [h1, h3, bind_ok, branch_ok, branch_err, from_residual_err, State.charge, h2, h4,
        exc_ok_bind, exc_error_bind, Except.map, spec_ok, uncurry'_eq, writes_err_error]
      exact ⟨⟨trivial, trivial⟩, nofun⟩
  · simp only [h1, bind_ok, branch_err, from_residual_err, State.charge, h2, exc_error_bind,
      Except.map, spec_ok, uncurry'_eq, writes_err_error]
    exact ⟨⟨trivial, trivial⟩, nofun⟩

/-- `ledger::charge` refines `State.charge`, with its three stagings. -/
theorem charge_spec : LedgerCharge := by
  intro hU l t s buffer B thread owner since now hs hB hP hn ho hc hu
  have ht := hs.table_eq
  unfold ledger.charge
  step with resolve_thread_spec thread hs as ⟨x, hx⟩
  step with resolve_thread_spec owner hs as ⟨y, hy⟩
  step as ⟨k, hk⟩
  step as ⟨wk, hwk⟩
  step with staged_one hB ht hwk hU as ⟨r1, b1, hb1⟩
  step as ⟨wk1, hwk1⟩
  rw [hk] at hwk1
  step with staged_two hB hb1 ht hwk1 hU as ⟨r2, b2, hb2⟩
  step as ⟨wk2, hwk2⟩
  step with staged_three hB hb2 ht hwk2 hU as ⟨r3, b3, hb3⟩
  step with charge_body_spec thread owner x y since now hs hx hy hP hn ho hc hu as
    ⟨r, l', hW, hF⟩
  exact ⟨hW, hb3, hF⟩

/-! ## `replenish` -/

/-- The class ledger of a class is written brought up to date at `now`, and no
record is written. -/
theorem replenish_class_spec (k : ledger.Class) (now : U64) (hs : StateRepr l t s)
    (hP : 1 ≤ s.ledger.P) :
    ledger.charging.replenish_class l k now ⦃ l' =>
      StateRepr l' t (s.setClass (classOf k)
          (s.ledger.classUpToDate (classOf k) (s.ledger.classes.get (classOf k)) now.val)) ∧
        Frame [] l l' ⦄ := by
  unfold ledger.charging.replenish_class
  step with period_of_spec l as ⟨p, hp⟩
  rw [hs.ledger_eq] at hp
  step as ⟨cl, hcl⟩
  step as ⟨c, hc⟩
  step as ⟨l', hl', hf⟩
  rw [← hcl, ← hc]
  exact ⟨hl', hf⟩

/-- The body of `replenish` for a thread: its record and then the class ledger
of its class. -/
theorem replenish_thread_spec (thread : objects.ObjectRef)
    (x : core.result.Result objects.Slot objects.ObjectError) (now : U64) (hs : StateRepr l t s)
    (hx : Resolved s thread x) (hP : 1 ≤ s.ledger.P) :
    ledger.charging.replenish_thread l thread x now ⦃ r l' =>
      Writes (StateRepr · t ·) (fun _ _ => True) (errorOf · = ·) l r l'
          ((s.replenish (.thread (refOf thread)) (word64 now)).map (·, ())) ∧
        (r = .Ok () → Frame [thread.slot.val] l l') ⦄ := by
  unfold ledger.charging.replenish_thread
  obtain ⟨h1, h2, hi⟩ | ⟨e, h1, h2⟩ := resolve_slot_cases hs hx
  · simp only [h1, bind_ok, branch_ok]
    simp only [State.replenish, h2, exc_ok_bind, exc_pure, word64_toNat]
    step as ⟨record, hrec⟩
    step with period_of_spec l as ⟨p, hp⟩
    rw [hs.ledger_eq] at hp
    step as ⟨r1, hr1⟩
    step as ⟨l1, hl1, hf1⟩
    step with replenish_class_spec record.class now hl1 hP as ⟨l2, hl2, hf2⟩
    simp only [Except.map, writes_ok_ok]
    refine ⟨⟨trivial, ?_⟩, fun _ => frame_skip hf1 hf2⟩
    rw [← hrec, ← hr1]
    exact hl2
  · simp only [h1, bind_ok, branch_err, from_residual_err, State.replenish, h2, exc_error_bind,
      Except.map, spec_ok, uncurry'_eq, writes_err_error]
    exact ⟨⟨trivial, trivial⟩, nofun⟩

/-- The body of `replenish`, which reads the resolution for a thread alone. -/
theorem replenish_body_spec (target : ledger.ReplenishTarget)
    (x : core.result.Result objects.Slot objects.ObjectError) (now : U64) (hs : StateRepr l t s)
    (hx : ∀ thread, target = .Thread thread → Resolved s thread x) (hP : 1 ≤ s.ledger.P) :
    ledger.charging.replenish l target x now ⦃ r l' =>
      Writes (StateRepr · t ·) (fun _ _ => True) (errorOf · = ·) l r l'
          ((s.replenish (targetOf target) (word64 now)).map (·, ())) ∧
        (r = .Ok () → Frame
          (match target with
            | .Thread thread => [thread.slot.val]
            | .Class _ => []) l l') ⦄ := by
  unfold ledger.charging.replenish
  cases target with
  | Thread thread => exact replenish_thread_spec thread x now hs (hx thread rfl) hP
  | Class k =>
    dsimp only
    step with replenish_class_spec k now hs hP as ⟨l', hl', hf⟩
    simp only [targetOf, State.replenish, exc_pure, Except.map, writes_ok_ok, word64_toNat]
    exact ⟨⟨trivial, hl'⟩, fun _ => hf⟩

/-- `ledger::replenish` refines `State.replenish` for both forms of its
target, with its two stagings. -/
theorem replenish_spec : LedgerReplenish := by
  intro hU l t s buffer B target now hs hB hP
  have ht := hs.table_eq
  unfold ledger.replenish
  step as ⟨thread, hthread⟩
  step with resolve_thread_spec thread hs as ⟨x, hx⟩
  step as ⟨k, hk⟩
  step as ⟨wk, hwk⟩
  step with staged_one hB ht hwk hU as ⟨r1, b1, hb1⟩
  step as ⟨wk1, hwk1⟩
  rw [hk] at hwk1
  step with staged_two hB hb1 ht hwk1 hU as ⟨r2, b2, hb2⟩
  step with replenish_body_spec target x now hs
    (fun r h => by subst h; subst hthread; exact hx) hP as
    ⟨r, l', hW, hF⟩
  cases target <;> exact ⟨hW, hb2, hF⟩

/-! ## `available` -/

/-- The body of `available`: the owner of the context of the thread, the
smaller of the two remaining credits, the end of the period and the effective
class, or the error of the resolution. -/
theorem available_body_spec (thread : objects.ObjectRef)
    (x : core.result.Result objects.Slot objects.ObjectError) (now : U64) (hs : StateRepr l t s)
    (hx : Resolved s thread x) (hP : 1 ≤ s.ledger.P) (hP' : s.ledger.P < 2 ^ 62)
    (hE : s.ledger.E ≤ now.val) (hn : now.val < 2 ^ 63) :
    ledger.charging.available l thread x now ⦃ r =>
      Agrees (availableOf · = ·) errorOf r (s.available (refOf thread) (word64 now)) ⦄ := by
  unfold ledger.charging.available
  obtain ⟨h1, h2, hi⟩ | ⟨e, h1, h2⟩ := resolve_slot_cases hs hx
  · simp only [h1, bind_ok, branch_ok]
    simp only [State.available, h2, exc_ok_bind, exc_pure, word64_toNat]
    step as ⟨record, hrec⟩
    step as ⟨owner, howner⟩
    have ho := howner (recordOf record) rfl
    have hslot : (contextOwner (refOf thread) (recordOf record)).slot.toNat = owner.slot.val := by
      rw [← ho]; exact word32_toNat _
    step with period_of_spec l as ⟨p, hp⟩
    rw [hs.ledger_eq] at hp
    step as ⟨r1, hr1⟩
    step as ⟨context, hcontext⟩
    step as ⟨cl, hcl⟩
    step as ⟨c, hc⟩
    step as ⟨b, hb⟩
    step as ⟨m, hm⟩
    step as ⟨q, hq⟩
    step as ⟨m', hm'⟩
    step as ⟨credit, hcredit⟩
    step as ⟨last, hlast⟩
    simp only [agrees_ok_ok]
    rw [← hrec, hslot, ← hr1, ← hcontext, recordOf_cls, ← hcl, ← hc, recordOf_remaining,
      classRemaining_classLedgerOf, ← hb, ← hm, ← hq, ← hm', ← hcredit, ← hlast, ← ho]
    rfl
  · simp only [h1, bind_ok, branch_err, from_residual_err, State.available, h2, exc_error_bind,
      spec_ok, agrees_err_error]

/-- `ledger::available` refines `State.available`. -/
theorem available_spec : LedgerAvailable := by
  intro _ l t s thread now hs hP hP' hE hn
  unfold ledger.available
  step with resolve_thread_spec thread hs as ⟨x, hx⟩
  exact available_body_spec thread x now hs hx hP hP' hE hn

/-! ## `cpu_time` -/

/-- The body of `cpu_time`: the `cpu` of the record of the thread, or the
error of the resolution. -/
theorem cpu_time_body_spec (thread : objects.ObjectRef)
    (x : core.result.Result objects.Slot objects.ObjectError) (hs : StateRepr l t s)
    (hx : Resolved s thread x) :
    ledger.charging.cpu_time l thread x ⦃ r =>
      Agrees (word64 · = ·) errorOf r (s.cpuTime (refOf thread)) ⦄ := by
  unfold ledger.charging.cpu_time
  obtain ⟨h1, h2, hi⟩ | ⟨e, h1, h2⟩ := resolve_slot_cases hs hx
  · simp only [h1, bind_ok, branch_ok]
    simp only [State.cpuTime, h2, exc_ok_bind, exc_pure]
    step as ⟨r, hr⟩
    rw [← hr]
    rfl
  · simp only [h1, bind_ok, branch_err, from_residual_err, State.cpuTime, h2, exc_error_bind,
      spec_ok, agrees_err_error]

/-- `ledger::cpu_time` refines `State.cpuTime`. -/
theorem cpu_time_spec : LedgerCpuTime := by
  intro _ l t s thread hs
  unfold ledger.cpu_time
  step with resolve_thread_spec thread hs as ⟨x, hx⟩
  exact cpu_time_body_spec thread x hs hx

/-! ## `Ledger::new` -/

/-- `Ledger::new` refines `Ledger.new`, on the triple of the function of the
accounts that it calls. -/
theorem new_spec : LedgerNew := by
  intro _ p frequency now
  unfold ledger.Ledger.new
  exact new_ledger_spec p frequency now

end Krepi.Proofs.BudgetLedger.Refinement.EntryChargingLemmas
