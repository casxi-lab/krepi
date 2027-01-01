module

public import Krepi.SpecProperties.Lifecycle.Align
public import Krepi.Proofs.Lifecycle.FrameLemmas
public import Krepi.Proofs.Creation.LedgerLemmas
import Krepi.Proofs.BudgetLedger.AccountLemmas
import Krepi.Proofs.BudgetLedger.ChargeLemmas
import Krepi.Proofs.BudgetLedger.FinishLemmas
import Krepi.Proofs.BudgetLedger.SameTableLemmas
import Krepi.Proofs.BudgetLedger.StateLemmas
import Krepi.Proofs.BudgetLedger.ThreadSlotLemmas
import Krepi.Proofs.Ipc.IpcLedgerLemmas
import Krepi.Proofs.Ipc.IpcStateLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Lifecycle: the ledger and the dispatch under the end of a call and under a removal

The end of a delivered call withdraws the context that its server borrows, and charges the dispatch
of the current thread when this loses a context by it. The removal of the current thread charges
and ends its dispatch.

- `LedgerRun s s' l now`: from `s` to `s'` the ledger takes the steps `l`, and the dispatch goes on
  as `dispatchAfter` says. It holds of nothing (`LedgerRun.refl`) and of one run after another
  (`LedgerRun.append`).
- `withdrawChain_run`: a withdrawal that succeeds is such a run, with the steps of `endSteps`.
- `removed_of_ok` and `LedgerRun.remove`: a removal, alone and after a run, as in `leaveSteps`.
- `withdrawChain_succeeds` and `remove_succeeds`: from a state that is `Synced` both succeed.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Lifecycle.LedgerLemmas

open Krepi.Spec
open Krepi.Spec.Lifecycle
open Krepi.Spec.Objects (ObjectRef ObjectTable Pool)
open Krepi.SpecProperties.Lifecycle
open Krepi.Proofs.BudgetLedger
open Krepi.Proofs.Creation.LedgerLemmas (Live charged charge_eq)
open Krepi.Proofs.Ipc.IpcLedgerLemmas (ledgerFinish_ok withdrawChain_ok block_ok account_frame)
open Krepi.Proofs.Ipc.IpcStateLemmas (ipc_map_ok)
open Krepi.Proofs.Lifecycle.RelationLemmas
open Krepi.Proofs.Lifecycle.FrameLemmas

variable {s s' s'' : State} {now : UInt64} {l l' : List BudgetLedger.Action} {v t : Nat}

/-! ## Steps of the ledger -/

/-- Whether one of the steps is a charge, as `dispatchAfter` asks it. -/
def charges (l : List BudgetLedger.Action) : Bool :=
  l.any fun
    | .account _ => true
    | _ => false

/-- The dispatch after steps, over `charges`. -/
theorem dispatchAfter_eq (s s' : State) (l : List BudgetLedger.Action) (now : UInt64) :
    dispatchAfter s s' l now = s.dispatch.map fun d =>
      if charges l then ⟨d.thread, now, s'.ipc.contextOwner d.thread⟩ else d := rfl

/-- The steps of two lists one after the other. -/
theorem ledgerAfter_append {a b : BudgetLedger.Composed} (h : ledgerAfter a l = some b) :
    ledgerAfter a (l ++ l') = ledgerAfter b l' := by
  induction l generalizing a with
  | nil => rw [← Option.some.inj h]; rfl
  | cons x l ih =>
    simp only [List.cons_append, ledgerAfter] at h ⊢
    split at h
    · exact ih h
    · exact absurd h (by simp)

/-- The ledger has its invariants and the root has been admitted: what its steps need. -/
structure Booked (s : State) : Prop where
  wellFormed : s.ledger.WellFormed
  holds : s.ledger.Holds
  root : s.ledger.state.ledger.rootAdmitted = true

/-- The invariants of the layers give those of the ledger. -/
theorem booked_of_layers (h : s.LayersHold) : Booked s :=
  ⟨h.2.2.1.1, h.2.2.1.2, h.2.2.2.2.2.1⟩

/-- `Synced` gives the invariants of the ledger. -/
theorem booked_of_synced (h : Synced s) : Booked s :=
  ⟨h.ledger.1, h.ledger.2, h.calls.2.1⟩

/-- From `s` to `s'` the ledger takes the steps `l` at the time `now`, which only end loans, and the
dispatch goes on, after a charge from `now` on the own context of its thread. -/
structure LedgerRun (s s' : State) (l : List BudgetLedger.Action) (now : UInt64) : Prop where
  steps : ledgerAfter s.ledger l = some s'.ledger
  booked : Booked s'
  table : s'.ledger.state.table = s.ledger.state.table
  creator : s'.ledger.creator = s.ledger.creator
  refs : s'.threadRef = s.threadRef
  source : ∀ j, (s.ledger.state.recordAt j).source = none →
    (s'.ledger.state.recordAt j).source = none
  lent : ∀ j, s.ledger.lentAt j = none → s'.ledger.lentAt j = none
  dispatch : s'.dispatch = s.dispatch.map fun d =>
    if charges l then ⟨d.thread, now, s'.threadRef d.thread⟩ else d
  own : charges l = true → ∀ d, s.dispatch = some d →
    (s'.ledger.state.recordAt d.thread).source = none ∧
      Live s'.ledger (s'.threadRef d.thread)

/-- No step. -/
theorem LedgerRun.refl (h : Booked s) : LedgerRun s s [] now :=
  ⟨rfl, h, rfl, rfl, rfl, fun _ h => h, fun _ h => h, by simp [charges], fun h => by cases h⟩

/-- A run reads only the ledger, the dispatch and the references of the state after it. -/
theorem LedgerRun.congr (h : LedgerRun s s' l now) (hl : s''.ledger = s'.ledger)
    (hd : s''.dispatch = s'.dispatch) (ht : s''.threadRef = s'.threadRef) :
    LedgerRun s s'' l now := by
  obtain ⟨h1, ⟨h2, h3, h4⟩, h5, h6, h7, h8, h9, h10, h11⟩ := h
  exact ⟨by rw [hl]; exact h1, ⟨by rw [hl]; exact h2, by rw [hl]; exact h3, by rw [hl]; exact h4⟩,
    by rw [hl]; exact h5, by rw [hl]; exact h6, ht.trans h7, by rw [hl]; exact h8,
    by rw [hl]; exact h9, by rw [hd, ht]; exact h10, by rw [hl, ht]; exact h11⟩

/-- One run after another. -/
theorem LedgerRun.append (h : LedgerRun s s' l now) (h' : LedgerRun s' s'' l' now) :
    LedgerRun s s'' (l ++ l') now := by
  have hc : charges (l ++ l') = (charges l || charges l') := List.any_append
  refine ⟨(ledgerAfter_append h.steps).trans h'.steps, h'.booked, h'.table.trans h.table,
    h'.creator.trans h.creator, h'.refs.trans h.refs, fun j e => h'.source j (h.source j e),
    fun j e => h'.lent j (h.lent j e), ?_, fun e d hd => ?_⟩
  · rw [h'.dispatch, h.dispatch, hc]
    cases s.dispatch with
    | none => rfl
    | some d => cases charges l <;> cases charges l' <;> simp [h'.refs]
  · rw [hc] at e
    cases h1 : charges l with
    | true =>
      obtain ⟨a, b⟩ := h.own h1 d hd
      refine ⟨h'.source _ a, ?_⟩
      unfold Live BudgetLedger.State.resolve at b ⊢
      rw [h'.refs, h'.table]
      exact b
    | false =>
      have hd' : s'.dispatch = some d := by rw [h.dispatch, hd, h1]; rfl
      rw [h1, Bool.false_or] at e
      exact h'.own e d hd'

/-- After a run the dispatch is that of the statements. -/
theorem LedgerRun.dispatchAfter (h : LedgerRun s s' l now) :
    s'.dispatch = Krepi.SpecProperties.Lifecycle.dispatchAfter s s' l now := by
  rw [h.dispatch, dispatchAfter_eq]
  cases hd : s.dispatch with
  | none => rfl
  | some d =>
    cases hc : charges l with
    | false => rfl
    | true =>
      have e : s'.ipc.contextOwner d.thread = s'.threadRef d.thread := by
        have := (h.own hc d hd).1
        unfold Ipc.State.contextOwner
        change (match (s'.ledger.state.recordAt d.thread).source with
          | some src => src.owner
          | none => s'.threadRef d.thread) = _
        rw [this]
      simp only [Option.map_some, ↓reduceIte, e]

/-! ## The withdrawal of the context of a server -/

/-- The steps for the withdrawal from thread slot `v`; those of `endSteps` for a call that `v`
serves. -/
def withdrawSteps (s : State) (v : Nat) (now : UInt64) : List BudgetLedger.Action :=
  if s.ledger.lentTo.any (· == some v) then
    .finish (s.threadRef v) :: (s.dispatch.toList.filter fun d =>
      (lentFrom s 8 v).getLast? == some d.thread && (s.ipc.threadAt d.thread).run == .running).map
        fun d => .account (.charge (s.threadRef d.thread) d.owner d.since now)
  else []

/-- The steps for the end of a call are those of the withdrawal from its server. -/
theorem endSteps_eq (s : State) (c : Nat) (now : UInt64) :
    endSteps s c now = withdrawSteps s (s.ipc.serverOf c) now := rfl

/-- The steps for the end of a call are two exactly when they charge. -/
theorem endSteps_length (s : State) (c : Nat) (now : UInt64) :
    (endSteps s c now).length = 2 ↔ charges (endSteps s c now) = true := by
  rw [endSteps_eq, withdrawSteps]
  split
  · cases s.dispatch with
    | none => simp [charges]
    | some d =>
      simp only [Option.toList_some, List.filter_cons, List.filter_nil]
      split <;> simp [charges]
  · simp [charges]

private theorem lentFrom_eq (s : State) : ∀ n i, lentFrom s n i = s.ledger.chain i n
  | 0, _ => rfl
  | n + 1, i => by
    cases h : s.ledger.lentAt i with
    | none =>
      rw [finish_chain_succ_none h]
      simp only [lentFrom, h, Option.map_none, Option.getD_none]
    | some j =>
      rw [finish_chain_succ_some h]
      simp only [lentFrom, h, Option.map_some, Option.getD_some, lentFrom_eq s n j]

/-- A requeue taken apart, with the reason for which it charges nothing. -/
private theorem requeue_cases {i i' : Ipc.State} {j : Nat} (h : i.requeue j now = .ok i') :
    (∀ d, i.dispatch = some d →
      (d.thread == j && (i.threadAt j).run == .running) = false) ∧ i' = i ∨
      ∃ d c, i.dispatch = some d ∧ d.thread = j ∧ (i.threadAt j).run = .running ∧
        i.ledger.account (.charge (i.threadRef j) d.owner d.since now) = .ok c ∧
        i' = { i with
          ledger := c
          dispatch := some ⟨j, now, ({ i with ledger := c } : Ipc.State).contextOwner j⟩ } := by
  unfold Ipc.State.requeue at h
  split at h
  · rename_i d hd
    split at h
    · rename_i hj
      simp only [Bool.and_eq_true, beq_iff_eq] at hj
      obtain ⟨_, h2, rfl⟩ := ipc_map_ok.1 h
      obtain ⟨c, hc, rfl⟩ := Ipc.IpcLedgerLemmas.charge_ok h2
      obtain ⟨rfl, hr⟩ := hj
      exact Or.inr ⟨d, c, hd, rfl, hr, hc, rfl⟩
    · rename_i hj
      refine Or.inl ⟨fun d' e => ?_, (Except.ok.inj h).symm⟩
      rw [hd, Option.some.injEq] at e
      subst e
      exact Bool.eq_false_of_ne_true hj
  · rename_i hd
    exact Or.inl ⟨fun d e => by simp [hd] at e, (Except.ok.inj h).symm⟩

/-- A thread that holds a lent context has a source and is in the pool. -/
private theorem borrower (hb : Booked s) (hr : s.ledger.lentTo.any (· == some v) = true) :
    (s.ledger.state.recordAt v).source ≠ none ∧
      ∀ j ∈ s.ledger.chain v 8, (s.ledger.state.recordAt j).source ≠ none ∧ j < s.ledger.slots := by
  obtain ⟨y, hy, e⟩ := List.any_eq_true.1 hr
  obtain ⟨x, hx, rfl⟩ := List.getElem_of_mem hy
  have hl : s.ledger.lentAt x = some v := by
    rw [BudgetLedger.Composed.lentAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx,
      beq_iff_eq.1 e]
    rfl
  have hv : (s.ledger.state.recordAt v).source ≠ none := by
    rw [(sameTable_loanOk_some hb.wellFormed hb.holds.2.2.2 hl).2]
    simp
  refine ⟨hv, fun j hj => ?_⟩
  have h := finish_chain_source hb.wellFormed hb.holds.2.2.2 hv hj
  exact ⟨h, Nat.lt_of_lt_of_eq (sameTable_source_lt h) hb.wellFormed.1.2⟩

/-- A withdrawal that succeeds takes the steps of `withdrawSteps`. -/
theorem withdrawChain_run (hb : Booked s) {i : Ipc.State}
    (h : s.ipc.withdrawChain v now = .ok i) :
    LedgerRun s (s.putIpc i) (withdrawSteps s v now) now := by
  rcases withdrawChain_ok h with ⟨hn, rfl⟩ | ⟨last, c, hr, hl, hf, hq⟩
  · have hn' : s.ledger.lentTo.any (· == some v) = false := hn
    have e : withdrawSteps s v now = [] := by
      simp only [withdrawSteps, hn', Bool.false_eq_true, ↓reduceIte]
    rw [e]
    exact .refl hb
  have hr : s.ledger.lentTo.any (· == some v) = true := hr
  have hl : (s.ledger.chain v 8).getLast? = some last := hl
  have hf : s.ledger.finish (s.threadRef v) = .ok c := hf
  obtain ⟨hv, hch⟩ := borrower hb hr
  have hvs : (s.threadRef v).slot.toNat = v :=
    show (UInt32.ofNat v).toNat = v from threadRef_slot (t := s.ledger.state.table)
      (hch v (finish_mem_chain_self _ _ (by omega))).2
  have ha : s.ledger.apply (.finish (s.threadRef v)) = some (.ok c) := by
    simp only [BudgetLedger.Composed.apply, hb.root, ↓reduceIte, hf]
  obtain ⟨-, f1, f2, -, f4, -, f6, f7⟩ := ledgerFinish_ok hf
  rw [hvs] at f6 f7
  obtain ⟨-, -, f7⟩ := f7 (fun j hj => (hch j hj).2) hb.wellFormed.1 hb.holds.1
  obtain ⟨k1, k2⟩ := finish_step_keeps hb.wellFormed hb.holds ha
  have k3 : c.state.ledger.rootAdmitted = true := by rw [f2]; exact hb.root
  have hs : ∀ j, (s.ledger.state.recordAt j).source = none →
      (c.state.recordAt j).source = none := fun j e => by
    rw [f7]
    split
    · rfl
    · exact e
  have hls : ∀ j, s.ledger.lentAt j = none → c.lentAt j = none := fun j e => by
    rw [f6, e]
    simp
  have hlast : (c.state.recordAt last).source = none := by
    rw [f7, ite_eq_left (show last ∈ s.ledger.chain v BudgetLedger.MAX_LOAN_DEPTH from
      List.mem_of_getLast? hl)]
  rcases requeue_cases hq with ⟨hno, rfl⟩ | ⟨d, c2, hd, rfl, hrun, hacc, rfl⟩
  · have hst : withdrawSteps s v now = [.finish (s.threadRef v)] := by
      simp only [withdrawSteps, hr, ↓reduceIte, lentFrom_eq, hl]
      cases hd : s.dispatch with
      | none => rfl
      | some d =>
        have hp : (some last == some d.thread && (s.ipc.threadAt d.thread).run == .running) =
            false := by
          by_cases e : d.thread = last
          · have : (d.thread == last && (s.ipc.threadAt last).run == .running) = false :=
              hno d hd
            rw [e] at this ⊢
            simpa using this
          · rw [show (some last == some d.thread) = false by simpa using Ne.symm e, Bool.false_and]
        simp only [Option.toList_some, List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte,
          List.filter_nil, List.map_nil]
    rw [hst]
    exact ⟨by simp only [ledgerAfter, ha]; rfl, ⟨k1, k2, k3⟩, f4, f1, rfl, hs, hls,
      by simp [charges, State.putIpc, State.ipc], fun h => by simp [charges] at h⟩
  · have hd : s.dispatch = some d := hd
    have hrun : (s.ipc.threadAt d.thread).run = .running := hrun
    have hacc : c.account (.charge (s.threadRef d.thread) d.owner d.since now) = .ok c2 := hacc
    have hst : withdrawSteps s v now = [.finish (s.threadRef v),
        .account (.charge (s.threadRef d.thread) d.owner d.since now)] := by
      simp only [withdrawSteps, hr, ↓reduceIte, lentFrom_eq, hl, hd, Option.toList_some,
        List.filter_cons, hrun, beq_self_eq_true, Bool.and_self, List.filter_nil, List.map_cons,
        List.map_nil]
    have ha2 : c.apply (.account (.charge (s.threadRef d.thread) d.owner d.since now)) =
        some (.ok c2) := by
      simp only [BudgetLedger.Composed.apply, k3, ↓reduceIte, hacc]
    obtain ⟨g1, g2, g3, -, -, g6, -⟩ := account_state ha2
    obtain ⟨m1, m2⟩ := account_step_keeps k1 k2 ha2
    have hlast2 : (c2.state.recordAt d.thread).source = none := (g6 _).2.trans hlast
    obtain ⟨st, hst2, rfl⟩ := Ipc.IpcLedgerLemmas.ledgerAccount_ok hacc
    obtain ⟨ti, oi, hti, -, -⟩ := BudgetLedger.charge_ok hst2
    have hlive : Live ({ c with state := st } : BudgetLedger.Composed) (s.threadRef d.thread) := by
      rw [(resolve_ok hti).1] at hti
      unfold Live
      unfold BudgetLedger.State.resolve at hti ⊢
      rw [g3]
      exact hti
    have hown : ({ s.ipc with ledger := { c with state := st } } : Ipc.State).contextOwner
        d.thread = s.threadRef d.thread := by
      simp only [Ipc.State.contextOwner, hlast2]
      rfl
    rw [hst]
    refine ⟨by simp only [ledgerAfter, ha, ha2]; rfl,
      ⟨m1, m2, (account_frame hacc).2.2.2.trans k3⟩, g3.trans f4, g1.trans f1, rfl,
      fun j e => (g6 j).2.trans (hs j e),
      fun j e => (congrArg (fun x : List (Option Nat) => x.getD j none) g2).trans (hls j e), ?_,
      fun _ d' e => ?_⟩
    · rw [hd]
      change some (⟨d.thread, now, _⟩ : Ipc.Dispatch) = some ⟨d.thread, now, s.threadRef d.thread⟩
      rw [hown]
    · rw [hd, Option.some.injEq] at e
      subst e
      exact ⟨hlast2, hlive⟩

/-! ## The removal of a thread -/

/-- `s'` is `s` without the thread of slot `t` in the scheduler: the thread is blocked, and its
dispatch has been charged at `now` and has ended, when it was the current one. -/
structure Removed (s s' : State) (t : Nat) (now : UInt64) : Prop where
  frame : { s' with ledger := s.ledger, threads := s.threads, dispatch := s.dispatch } = s
  length : s'.threads.length = s.threads.length
  thread : ∀ x, s'.ipc.threadAt x = if x = t ∧ t < s.threads.length then
    { s.ipc.threadAt t with run := .blocked } else s.ipc.threadAt x
  dispatch : s'.dispatch = if s.dispatch.any (·.thread == t) then none else s.dispatch
  steps : ledgerAfter s.ledger ((s.dispatch.toList.filter (·.thread == t)).map fun d =>
    .account (.charge (s.threadRef t) d.owner d.since now)) = some s'.ledger
  booked : Booked s'
  table : s'.ledger.state.table = s.ledger.state.table
  creator : s'.ledger.creator = s.ledger.creator
  lent : s'.ledger.lentTo = s.ledger.lentTo
  source : ∀ j, (s'.ledger.state.recordAt j).source = (s.ledger.state.recordAt j).source

/-- A removal that succeeds. -/
theorem removed_of_ok (hb : Booked s) (h : s.remove t now = .ok s') : Removed s s' t now := by
  unfold State.remove at h
  split at h
  · rename_i i hi
    obtain rfl := Except.ok.inj h
    obtain ⟨i1, ⟨hn, rfl⟩ | ⟨d, c, hd, rfl, hc, rfl⟩, rfl⟩ := block_ok hi
    · have hf : s.dispatch.toList.filter (·.thread == t) = [] ∧
          s.dispatch.any (·.thread == t) = false := by
        cases e : s.dispatch with
        | none => exact ⟨rfl, rfl⟩
        | some d =>
          have : (d.thread == t) = false := by simpa using hn d e
          simp [this]
      refine ⟨rfl, List.length_set, Ipc.IpcStateLemmas.threadAt_modifyThread s.ipc t
        fun x => { x with run := .blocked }, ?_, by rw [hf.1]; rfl,
        ⟨hb.wellFormed, hb.holds, hb.root⟩, rfl, rfl, rfl, fun _ => rfl⟩
      rw [hf.2]
      rfl
    · have hd : s.dispatch = some d := hd
      have hc : s.ledger.account (.charge (s.threadRef d.thread) d.owner d.since now) = .ok c := hc
      have ha : s.ledger.apply (.account (.charge (s.threadRef d.thread) d.owner d.since now)) =
          some (.ok c) := by
        simp only [BudgetLedger.Composed.apply, hb.root, ↓reduceIte, hc]
      obtain ⟨g1, g2, g3, -, -, g6, -⟩ := account_state ha
      obtain ⟨m1, m2⟩ := account_step_keeps hb.wellFormed hb.holds ha
      refine ⟨rfl, List.length_set, Ipc.IpcStateLemmas.threadAt_modifyThread
        { s.ipc with ledger := c, dispatch := none } d.thread
        fun x => { x with run := .blocked }, ?_, ?_,
        ⟨m1, m2, (account_frame hc).2.2.2.trans hb.root⟩, g3, g1, g2, fun j => (g6 j).2⟩
      · simp [hd, State.putIpc, Ipc.State.modifyThread]
      · simp only [hd, Option.toList_some, List.filter_cons, beq_self_eq_true, ↓reduceIte,
          List.filter_nil, List.map_cons, List.map_nil, ledgerAfter, ha]
        rfl
  · exact absurd h (by simp)

/-- A removal after a run that charges when it has two steps, as `leaveSteps` lists the steps and
with the dispatch that the statements ask. -/
theorem LedgerRun.remove (h : LedgerRun s s' l now) (hn : l.length = 2 ↔ charges l = true)
    (hr : Removed s' s'' t now) {m : List BudgetLedger.Action}
    (hm : m = l ++ (s.dispatch.toList.filter (·.thread == t)).map fun d =>
      if l.length = 2 then .account (.charge (s.threadRef t) (s.threadRef t) now now)
      else .account (.charge (s.threadRef t) d.owner d.since now)) :
    ledgerAfter s.ledger m = some s''.ledger ∧
      s''.dispatch = if s.dispatch.any (·.thread == t) then none
        else Krepi.SpecProperties.Lifecycle.dispatchAfter s s'' m now := by
  have ht := congrArg State.threadRef hr.frame
  change s''.threadRef = s'.threadRef at ht
  have hst := hr.steps
  have hdi := hr.dispatch
  rw [h.dispatch] at hst hdi
  by_cases hc : s.dispatch.any (·.thread == t) = true
  · obtain ⟨d, hd, e⟩ := (Option.any_eq_true _ _).1 hc
    have e : d.thread = t := by simpa using e
    subst e
    subst hm
    refine ⟨(ledgerAfter_append h.steps).trans ?_, ?_⟩
    · rw [← hst, hd, h.refs]
      simp only [hn]
      cases charges l <;> simp
    · rw [hdi, hd]
      cases charges l <;> simp
  · have hf : s.dispatch.toList.filter (·.thread == t) = [] := by
      cases e : s.dispatch with
      | none => rfl
      | some d =>
        rw [e] at hc
        simpa using hc
    have hs' : s'.dispatch.toList.filter (·.thread == t) = [] ∧
        s'.dispatch.any (·.thread == t) = false := by
      rw [h.dispatch]
      cases e : s.dispatch with
      | none => exact ⟨rfl, rfl⟩
      | some d =>
        rw [e] at hc
        have : (d.thread == t) = false := by simpa using hc
        cases charges l <;> simp [this]
    have hl : s''.ledger = s'.ledger := by
      have := hr.steps
      rw [hs'.1] at this
      exact (Option.some.inj this).symm
    have hd : s''.dispatch = s'.dispatch := by
      rw [hr.dispatch, hs'.2]
      rfl
    rw [hf, List.map_nil, List.append_nil] at hm
    subst hm
    have h' := h.congr hl hd ht
    exact ⟨h'.steps, by rw [ite_eq_right hc]; exact h'.dispatchAfter⟩

/-! ## Success -/

/-- With one thread pool a reference is live in the ledger when it is in the object table. -/
theorem live_iff (h : s.PoolsAgree) {r : ObjectRef} :
    Live s.ledger r ↔ Waits.isOk (s.table.resolve r .thread) = true := by
  have hn : s.ledger.state.table.numberNat .thread = s.table.numberNat .thread := by
    simp only [ObjectTable.numberNat, h.1]
  have e : s.ledger.state.resolve r =
      ({ s.ledger.state with table := s.table } : BudgetLedger.State).resolve r :=
    threadSlot_resolve_congr hn ((threadPoolsAgree h).2.2 _)
  rw [Live, e]
  cases hx : s.table.resolve r .thread <;>
    simp [BudgetLedger.State.resolve, hx, Waits.isOk]

/-- After a run the owner of the dispatch is a live thread, as before it. -/
theorem LedgerRun.owned (h : LedgerRun s s' l now) (ho : s.DispatchOwned) (hp : s'.PoolsAgree)
    (ht : s'.table = s.table) : s'.DispatchOwned := by
  unfold State.DispatchOwned at ho ⊢
  rw [h.dispatch]
  cases hd : s.dispatch with
  | none => rfl
  | some d =>
    rw [hd] at ho
    cases hc : charges l with
    | false => rw [ht]; exact ho
    | true => exact (live_iff hp).1 (h.own hc d hd).2

/-- The thread of an occupied slot is live in the ledger. -/
theorem live_thread (h : Synced s) (ho : s.occupied .thread t = true) :
    Live s.ledger (s.threadRef t) :=
  (live_iff h.pools).2 ((named_eq (k := .thread) rfl _).symm.trans (named_refAt h.table ho))

private theorem occupied_of_source (h : Synced s)
    (hj : (s.ledger.state.recordAt t).source ≠ none) : s.occupied .thread t = true := by
  have hl : t < s.ledger.slots := Nat.lt_of_lt_of_eq (sameTable_source_lt hj) h.ledger.1.1.2
  cases ha : s.ledger.allocatedAt t with
  | false =>
    rw [(h.ledger.2.2.1 t hl ha).1] at hj
    exact absurd rfl hj
  | true =>
    have e := (threadPoolsAgree h.pools).2.2 t
    change s.ledger.state.table.slot? .thread t = s.table.slot? .thread t at e
    rw [BudgetLedger.Composed.allocatedAt, e] at ha
    unfold State.occupied State.ownerAt
    cases hs : s.table.slot? .thread t with
    | none => rw [hs] at ha; exact ha
    | some x => rw [hs] at ha; exact ha

private theorem fold_succeeds {F : BudgetLedger.State → Nat →
      Except BudgetLedger.Error BudgetLedger.State} {T : ObjectTable} {L : List Nat}
    (hF : ∀ u j, u.table = T → j ∈ L → ∃ u', F u j = .ok u' ∧ u'.table = T)
    (u : BudgetLedger.State) (hu : u.table = T) : ∃ u', L.foldlM F u = .ok u' := by
  induction L generalizing u with
  | nil => exact ⟨u, rfl⟩
  | cons j L ih =>
    obtain ⟨u1, h1, h2⟩ := hF u j hu List.mem_cons_self
    rw [List.foldlM_cons, h1]
    exact ih (fun u j e m => hF u j e (List.mem_cons_of_mem _ m)) u1 h2

private theorem exists_bind {ε ε' α β : Type} {x : Except ε α} {g : ε → ε'}
    {f : α → Except ε' β} (hx : ∃ a, x = .ok a) (hf : ∀ a, ∃ b, f a = .ok b) :
    ∃ b, (x.mapError g >>= f) = .ok b := by
  obtain ⟨a, rfl⟩ := hx
  exact hf a

private theorem finish_succeeds (h : Synced s)
    (hr : s.ledger.lentTo.any (· == some v) = true) :
    ∃ c, s.ledger.finish (s.threadRef v) = .ok c := by
  have hch := (borrower (booked_of_synced h) hr).2
  have hslot : ∀ j ∈ s.ledger.chain v 8, (s.threadRef j).slot.toNat = j := fun j hj =>
    show (UInt32.ofNat j).toNat = j from threadRef_slot (t := s.ledger.state.table) (hch j hj).2
  have hv := hslot v (finish_mem_chain_self _ _ (by omega))
  unfold BudgetLedger.Composed.finish
  simp only [hv, hr, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine exists_bind (fold_succeeds (T := s.ledger.state.table) (fun u j hu hj => ?_) _ rfl)
    fun _ => ⟨_, rfl⟩
  have hl := live_thread h (occupied_of_source h (hch j hj).1)
  have hres : u.resolve (s.threadRef j) = .ok (s.threadRef j).slot.toNat := by
    unfold Live at hl
    unfold BudgetLedger.State.resolve at hl ⊢
    rw [hu]
    exact hl
  have e : (if j = v then s.threadRef v else BudgetLedger.threadRef u.table j) = s.threadRef j := by
    split
    · rename_i e
      rw [e]
    · have := threadRef_of_resolve hl
      rw [hslot j hj] at this
      rw [hu, this]
  rw [e]
  simp only [BudgetLedger.State.withdraw, hres, bind, Except.bind]
  cases (u.recordAt (s.threadRef j).slot.toNat).source with
  | none => exact ⟨_, rfl, hu⟩
  | some _ => exact ⟨_, rfl, hu⟩

private theorem charge_succeeds {i : Ipc.State} {d : Ipc.Dispatch}
    (h1 : Live i.ledger (i.threadRef d.thread)) (h2 : Live i.ledger d.owner) (now : UInt64) :
    ∃ i', i.charge d now = .ok i' := by
  simp only [Ipc.State.charge, Ipc.State.withLedger, charge_eq h1 h2]
  exact ⟨_, rfl⟩

/-- From a state that is `Synced` the withdrawal from any thread slot succeeds. -/
theorem withdrawChain_succeeds (h : Synced s) (v : Nat) (now : UInt64) :
    ∃ i, s.ipc.withdrawChain v now = .ok i := by
  unfold Ipc.State.withdrawChain
  split
  · rename_i last hl
    have hl := List.mem_of_getLast? hl
    unfold Ipc.State.chainOf at hl
    split at hl
    · rename_i hr
      have hr : s.ledger.lentTo.any (· == some v) = true := hr
      obtain ⟨c, hc⟩ := finish_succeeds h hr
      have hc' : s.ipc.withLedger (fun l => l.finish (s.ipc.threadRef v)) =
          .ok { s.ipc with ledger := c } := by
        have hf : s.ipc.ledger.finish (s.ipc.threadRef v) = .ok c := hc
        simp only [Ipc.State.withLedger, hf]
      have hlive : ∀ r, Live s.ledger r → Live c r := fun r hr => by
        unfold Live at hr ⊢
        unfold BudgetLedger.State.resolve at hr ⊢
        rw [(ledgerFinish_ok hc).2.2.2.2.1]
        exact hr
      rw [hc']
      change ∃ i, ({ s.ipc with ledger := c } : Ipc.State).requeue last now = .ok i
      unfold Ipc.State.requeue
      split
      · rename_i d hd
        split
        · rename_i hj
          simp only [Bool.and_eq_true, beq_iff_eq] at hj
          have ho : s.dispatch.all (fun d => Waits.isOk (s.table.resolve d.owner .thread)) = true :=
            h.owned
          rw [show s.dispatch = some d from hd] at ho
          have hoc := occupied_of_source h ((borrower (booked_of_synced h) hr).2 last hl).1
          obtain ⟨i', hi⟩ := charge_succeeds (i := { s.ipc with ledger := c }) (d := d)
            (hlive _ (by rw [hj.1]; exact live_thread h hoc))
              (hlive _ ((live_iff h.pools).2 ho)) now
          rw [hi]
          exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    · exact absurd hl (by simp)
  · exact ⟨_, rfl⟩

/-- From a state that is `Synced` the removal of a thread succeeds. -/
theorem remove_succeeds (h : Synced s) (ht : s.occupied .thread t = true) (now : UInt64) :
    ∃ s', s.remove t now = .ok s' := by
  have hb : ∃ i, s.ipc.block t now = .ok i := by
    unfold Ipc.State.block
    split
    · rename_i d hd
      have ho : s.dispatch.all (fun d => Waits.isOk (s.table.resolve d.owner .thread)) = true :=
        h.owned
      rw [show s.dispatch = some d from hd] at ho
      split
      · rename_i e
        obtain ⟨i, hi⟩ := charge_succeeds (i := s.ipc) (d := d)
          (by rw [beq_iff_eq.1 e]; exact live_thread h ht) ((live_iff h.pools).2 ho) now
        rw [hi]
        exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  obtain ⟨i, hi⟩ := hb
  exact ⟨_, by unfold State.remove; rw [hi]⟩

end Krepi.Proofs.Lifecycle.LedgerLemmas
