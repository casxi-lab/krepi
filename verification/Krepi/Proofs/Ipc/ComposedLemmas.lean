module

public import Krepi.SpecProperties.Ipc.Properties
public import Mathlib.Logic.Relation
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.BudgetLedger.StateLemmas
import Krepi.Proofs.BudgetLedger.LendLemmas
import Krepi.Proofs.BudgetLedger.WithdrawLemmas
import Krepi.Proofs.BudgetLedger.FinishLemmas
import Krepi.Proofs.BudgetLedger.ChargeLemmas
import Krepi.Proofs.BudgetLedger.InitLemmas
import Krepi.Proofs.BudgetLedger.SameTableLemmas

/-!
# IPC: the write entries on the composed layer of the budget ledger

How each write entry of the `ipc` component changes the state of the
composed layer of the budget-ledger component, `State.ledger`:

- `LedgerMove`, a call of `deliver`, `finish` or the `account` of a charge
  of that layer that succeeds, and `Moves`, a finite sequence of them from
  the layer of one state to that of another;
- `move_frame`: a move keeps every field of the ledger but its class
  ledgers, the holdings of every record, the creators and the number of
  loans;
- `Moves.projects`: from a booted root, a sequence of moves is a projection
  (`Projects`) and keeps the root booted; `Moves.holdings_eq` keeps `holdings`,
  and `Moves.shape` the creators and the numbers of records and loans;
- `<op>_moves` for each write entry and each sub-step that touches the
  layer (`charge`, `block`, `requeue`, `deliver`, `withdrawChain`,
  `endDelivered`, `deliverAtOnce`, `queueCall`, `blockReceive`,
  `deliverQueued`, `takeCall`), and `step_moves`, `writes_moves`;
- `loanSteps_reachable` and `boot_reachable`: the reachable states of the
  layer.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Ipc.ComposedLemmas

open Krepi.Spec Krepi.Spec.Ipc Krepi.SpecProperties.Ipc
open Krepi.Proofs.BudgetLedger (exc_bind_ok exc_pure_ok exc_mapError_ok exc_throw_bind_ne lend_ok
  finish_fold_frame charge_frame charge_ok new_rootAdmitted sameTable_length_foldl_set)

/-! ## Moves of the composed layer -/

/-- One call of `deliver`, `finish` or the `account` of a charge of the
composed layer of the budget ledger that succeeds. -/
inductive LedgerMove : BudgetLedger.Composed → BudgetLedger.Composed → Prop
  | deliver {c c' : BudgetLedger.Composed} (a b : Objects.ObjectRef) :
      c.deliver a b = .ok c' → LedgerMove c c'
  | finish {c c' : BudgetLedger.Composed} (r : Objects.ObjectRef) :
      c.finish r = .ok c' → LedgerMove c c'
  | charge {c c' : BudgetLedger.Composed} (t o : Objects.ObjectRef) (since now : UInt64) :
      c.account (.charge t o since now) = .ok c' → LedgerMove c c'

/-- The effect of a transaction on the composed layer: a finite sequence of
moves from the layer of `s` to that of `s'`. -/
def Moves (s s' : State) : Prop := Relation.ReflTransGen LedgerMove s.ledger s'.ledger

theorem Moves.of_ledger {s s' : State} (h : s'.ledger = s.ledger) : Moves s s' :=
  (congrArg (Relation.ReflTransGen LedgerMove s.ledger) h).mpr .refl

theorem Moves.move {s s' : State} (h : LedgerMove s.ledger s'.ledger) : Moves s s' :=
  Relation.ReflTransGen.single h

theorem Moves.trans {a b c : State} (h1 : Moves a b) (h2 : Moves b c) : Moves a c :=
  Relation.ReflTransGen.trans h1 h2

/-- A record replaced by one with the same holdings keeps the holdings of
every record. -/
theorem holdings_setRecord (s : BudgetLedger.State) (i : Nat) (r : BudgetLedger.Record)
    (h : r.holdings = (s.recordAt i).holdings) :
    (s.setRecord i r).records.map (·.holdings) = s.records.map (·.holdings) := by
  simp only [BudgetLedger.State.setRecord, List.map_set]
  by_cases hi : i < s.records.length
  · have e : r.holdings = (s.records.map (·.holdings))[i]'(by simpa using hi) := by
      simp [h, BudgetLedger.State.recordAt, List.getD_eq_getElem?_getD, hi]
    rw [e, List.set_getElem_self]
  · exact List.set_eq_of_length_le (by simp; omega)

private theorem fold_frame {F : BudgetLedger.State → Nat → Except BudgetLedger.Error
      BudgetLedger.State} {L : List Nat} {s s' : BudgetLedger.State} (h : L.foldlM F s = .ok s')
    (hF : ∀ t j t', F t j = .ok t' → ∃ b w, t.withdraw b = .ok (w, t')) :
    s'.ledger = s.ledger ∧ s'.records.map (·.holdings) = s.records.map (·.holdings) := by
  refine ⟨(finish_fold_frame h hF).1, ?_⟩
  induction L generalizing s with
  | nil => rw [List.foldlM_nil, exc_pure_ok] at h; rw [h]
  | cons j L ih =>
    rw [List.foldlM_cons] at h
    obtain ⟨s1, h1, h⟩ := exc_bind_ok.1 h
    obtain ⟨b, w, hb⟩ := hF s j s1 h1
    rw [ih h]
    obtain ⟨bi, -, ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩⟩ := Krepi.Proofs.BudgetLedger.withdraw_ok hb
    · rfl
    · exact holdings_setRecord _ _ _ rfl

/-- A move keeps every field of the ledger but its class ledgers, the
holdings of every record, the creators and the number of loans. -/
theorem move_frame {c c' : BudgetLedger.Composed} (h : LedgerMove c c') :
    c'.state.ledger = { c.state.ledger with classes := c'.state.ledger.classes } ∧
      c'.state.records.map (·.holdings) = c.state.records.map (·.holdings) ∧
      c'.creator = c.creator ∧ c'.lentTo.length = c.lentTo.length := by
  cases h with
  | deliver a b h =>
    unfold BudgetLedger.Composed.deliver at h
    obtain ⟨s, h1, h⟩ := exc_bind_ok.1 h
    rw [exc_mapError_ok] at h1
    simp only at h
    split at h
    · exact absurd h (exc_throw_bind_ne _ _ _)
    rw [exc_pure_ok] at h
    subst h
    obtain ⟨_, _, _, -, -, -, -, -, -, -, rfl⟩ := lend_ok h1
    exact ⟨rfl, holdings_setRecord _ _ _ rfl, rfl, by simp⟩
  | finish r h =>
    unfold BudgetLedger.Composed.finish at h
    simp only at h
    split at h
    · exact absurd h (exc_throw_bind_ne _ _ _)
    obtain ⟨s, h1, h⟩ := exc_bind_ok.1 h
    rw [exc_mapError_ok] at h1
    rw [exc_pure_ok] at h
    subst h
    obtain ⟨e1, e2⟩ := fold_frame h1 fun t j t' hF => by
      obtain ⟨p, hp, he⟩ := exc_bind_ok.1 hF
      rw [exc_pure_ok] at he
      subst he
      exact ⟨_, p.1, hp⟩
    refine ⟨?_, e2, rfl, by simp [sameTable_length_foldl_set]⟩
    show s.ledger = { c.state.ledger with classes := s.ledger.classes }
    rw [e1]
  | charge t o since now h =>
    unfold BudgetLedger.Composed.account at h
    obtain ⟨s, h1, h⟩ := exc_bind_ok.1 h
    rw [exc_mapError_ok] at h1
    rw [exc_pure_ok] at h
    subst h
    refine ⟨(charge_frame h1).2.2, ?_, rfl, rfl⟩
    obtain ⟨ti, oi, -, -, rfl⟩ := charge_ok h1
    exact (holdings_setRecord _ _ _ (by rfl)).trans (holdings_setRecord _ _ _ (by rfl))

private theorem moves_projects {c c' : BudgetLedger.Composed}
    (h : Relation.ReflTransGen LedgerMove c c') (hr : c.state.ledger.rootAdmitted = true) :
    LoanSteps c c' ∧ c'.state.ledger.rootAdmitted = true := by
  induction h with
  | refl => exact ⟨.refl _, hr⟩
  | tail _ hm ih =>
    obtain ⟨hs, hr'⟩ := ih
    refine ⟨.step hs ?_, by rw [(move_frame hm).1]; exact hr'⟩
    cases hm with
    | deliver a b h =>
      exact .inl ⟨a, b, by simp only [BudgetLedger.Composed.apply, hr', ↓reduceIte, h]⟩
    | finish r h =>
      exact .inr (.inl ⟨r, by simp only [BudgetLedger.Composed.apply, hr', ↓reduceIte, h]⟩)
    | charge t o since now h =>
      exact .inr (.inr ⟨.charge t o since now,
        by simp only [BudgetLedger.Composed.apply, hr', ↓reduceIte, h]⟩)

/-- From a booted root, a sequence of moves is a projection, and keeps the
root booted. -/
theorem Moves.projects {s s' : State} (h : Moves s s') (hr : s.RootBooted) :
    Projects s s' ∧ s'.RootBooted :=
  moves_projects h hr

private theorem moves_holdings {c c' : BudgetLedger.Composed}
    (h : Relation.ReflTransGen LedgerMove c c') :
    (c'.state.ledger.unallocated, c'.state.records.map (·.holdings)) =
      (c.state.ledger.unallocated, c.state.records.map (·.holdings)) := by
  induction h with
  | refl => rfl
  | tail _ hm ih => rw [← ih, (move_frame hm).2.1, (move_frame hm).1]

/-- A sequence of moves keeps the holdings of the ledger. -/
theorem Moves.holdings_eq {s s' : State} (h : Moves s s') : holdings s' = holdings s :=
  moves_holdings h

private theorem moves_shape {c c' : BudgetLedger.Composed}
    (h : Relation.ReflTransGen LedgerMove c c') :
    c'.creator = c.creator ∧ c'.lentTo.length = c.lentTo.length ∧
      c'.state.records.length = c.state.records.length := by
  induction h with
  | refl => exact ⟨rfl, rfl, rfl⟩
  | tail _ hm ih =>
    obtain ⟨-, e2, e3, e4⟩ := move_frame hm
    refine ⟨e3.trans ih.1, e4.trans ih.2.1, ?_⟩
    rw [← ih.2.2, ← List.length_map (f := (·.holdings)), e2, List.length_map]

/-- A sequence of moves keeps the creators and the numbers of records and of
loans of the composed layer. -/
theorem Moves.shape {s s' : State} (h : Moves s s') :
    s'.ledger.creator = s.ledger.creator ∧ s'.ledger.lentTo.length = s.ledger.lentTo.length ∧
      s'.ledger.state.records.length = s.ledger.state.records.length :=
  moves_shape h

/-! ## The sub-steps -/

private theorem exc_map_ok {ε α β : Type} {x : Except ε α} {f : α → β} {b : β} :
    Except.map f x = .ok b ↔ ∃ a, x = .ok a ∧ f a = b := by
  cases x <;> simp [Except.map]

private theorem pair_ok {ε α β : Type} {a : α} {b : β} {x : α} {y : β} :
    (pure (a, b) : Except ε (α × β)) = .ok (x, y) ↔ a = x ∧ b = y := by
  simp [pure, Except.pure]

@[simp] private theorem modifyThread_ledger (s : State) (i : Nat) (f : ThreadSlot → ThreadSlot) :
    (s.modifyThread i f).ledger = s.ledger := rfl
@[simp] private theorem setEndpoint_ledger (s : State) (i : Nat) (e : Endpoint) :
    (s.setEndpoint i e).ledger = s.ledger := rfl
@[simp] private theorem modifyEndpoint_ledger (s : State) (i : Nat) (f : Endpoint → Endpoint) :
    (s.modifyEndpoint i f).ledger = s.ledger := rfl
@[simp] private theorem modifyReply_ledger (s : State) (i : Nat) (f : ReplyRecord → ReplyRecord) :
    (s.modifyReply i f).ledger = s.ledger := rfl
@[simp] private theorem modifyWait_ledger (s : State) (i : Nat) (f : WaitRecord → WaitRecord) :
    (s.modifyWait i f).ledger = s.ledger := rfl
@[simp] private theorem begin_ledger (s : State) i k src es d :
    (s.begin i k src es d).ledger = s.ledger := rfl
@[simp] private theorem deliverWait_ledger (s : State) i : (s.deliverWait i).ledger = s.ledger :=
  rfl
@[simp] private theorem complete_ledger (s : State) i r p : (s.complete i r p).ledger = s.ledger :=
  rfl
@[simp] private theorem enqueue_ledger (s : State) i : (s.enqueue i).ledger = s.ledger := rfl

@[simp] private theorem pushQueue_ledger (s : State) (i c : Nat) :
    (s.pushQueue i c).ledger = s.ledger := by
  unfold State.pushQueue; dsimp only; split <;> rfl

@[simp] private theorem unlinkQueue_ledger (s : State) (i c : Nat) :
    (s.unlinkQueue i c).ledger = s.ledger := by
  unfold State.unlinkQueue; dsimp only; split <;> split <;> rfl

@[simp] private theorem sourceReady_ledger (s : State) ep b :
    (s.sourceReady ep b).ledger = s.ledger := by
  unfold State.sourceReady; split
  · split <;> rfl
  · rfl

/-- The end of a queued call keeps the composed layer. -/
@[simp] theorem endQueued_ledger (s : State) c r p w : (s.endQueued c r p w).ledger = s.ledger := by
  unfold State.endQueued; split <;> simp

/-- The end of a receive keeps the composed layer. -/
@[simp] theorem endReceive_ledger (s : State) c r p w :
    (s.endReceive c r p w).ledger = s.ledger := by
  unfold State.endReceive; split <;> simp

private theorem withLedger_ok {s s' : State} {f : BudgetLedger.Composed →
      Except BudgetLedger.StepError BudgetLedger.Composed}
    (h : s.withLedger f = .ok s') : ∃ c, f s.ledger = .ok c ∧ s' = { s with ledger := c } := by
  unfold State.withLedger at h
  split at h
  · rename_i c hc; simp only [Except.ok.injEq] at h; exact ⟨c, hc, h.symm⟩
  · simp at h

theorem charge_moves {s s' : State} {d : Dispatch} {now : UInt64} (h : s.charge d now = .ok s') :
    Moves s s' := by
  obtain ⟨c, hc, rfl⟩ := withLedger_ok h
  exact .move (.charge _ _ _ _ hc)

theorem block_moves {s s' : State} {i : Nat} {now : UInt64} (h : s.block i now = .ok s') :
    Moves s s' := by
  unfold State.block at h
  obtain ⟨s1, h1, rfl⟩ := exc_map_ok.1 h
  refine Moves.trans (b := s1) ?_ (.of_ledger rfl)
  split at h1
  · split at h1
    · obtain ⟨s2, h2, rfl⟩ := exc_map_ok.1 h1
      exact (charge_moves h2).trans (.of_ledger rfl)
    · simp only [Except.ok.injEq] at h1; exact .of_ledger (by rw [h1])
  · simp only [Except.ok.injEq] at h1; exact .of_ledger (by rw [h1])

theorem requeue_moves {s s' : State} {i : Nat} {now : UInt64} (h : s.requeue i now = .ok s') :
    Moves s s' := by
  unfold State.requeue at h
  split at h
  · split at h
    · obtain ⟨s2, h2, rfl⟩ := exc_map_ok.1 h
      exact (charge_moves h2).trans (.of_ledger rfl)
    · simp only [Except.ok.injEq] at h; exact .of_ledger (by rw [h])
  · simp only [Except.ok.injEq] at h; exact .of_ledger (by rw [h])

theorem deliver_moves {s s' : State} {c : Nat} {cr : Objects.ObjectRef} {r : Nat}
    {rp : Objects.ObjectRef} {slots : UInt64 × UInt64} {badge : UInt64} {w : Words}
    {t : Option QueuedTransfer} {res : Results}
    (h : s.deliver c cr r rp slots badge w t = .ok (s', res)) : Moves s s' := by
  unfold State.deliver at h
  obtain ⟨⟨caps', rh, th, ks⟩, -, h⟩ := exc_bind_ok.1 h
  obtain ⟨s1, h1, h⟩ := exc_bind_ok.1 h
  obtain ⟨rfl, -⟩ := pair_ok.1 h
  obtain ⟨l, hl, rfl⟩ := withLedger_ok h1
  exact .move (.deliver _ _ hl)

theorem withdrawChain_moves {s s' : State} {r : Nat} {now : UInt64}
    (h : s.withdrawChain r now = .ok s') : Moves s s' := by
  unfold State.withdrawChain at h
  split at h
  · obtain ⟨s1, h1, h⟩ := exc_bind_ok.1 h
    obtain ⟨l, hl, rfl⟩ := withLedger_ok h1
    exact Moves.trans (b := { s with ledger := l }) (.move (.finish _ hl)) (requeue_moves h)
  · simp only [Except.ok.injEq] at h; exact .of_ledger (by rw [h])

theorem endDelivered_moves {s s' : State} {c : Nat} {r : Option Results} {p} {w : Bool}
    {now : UInt64} (h : s.endDelivered c r p w now = .ok s') : Moves s s' := by
  unfold State.endDelivered at h
  obtain ⟨s1, h1, h⟩ := exc_bind_ok.1 h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  exact (withdrawChain_moves h1).trans (.of_ledger (by split <;> simp))

theorem deliverAtOnce_moves {s s' : State} {p : Party} {f : Capabilities.Found} {r : Nat}
    {words : Words} {t : Option QueuedTransfer} {deadline now : UInt64} {ret : CallReturn}
    (h : s.deliverAtOnce p f r words t deadline now = .ok (s', ret)) : Moves s s' := by
  unfold State.deliverAtOnce at h
  obtain ⟨⟨s1, res⟩, h1, h⟩ := exc_bind_ok.1 h
  obtain ⟨s4, h4, h⟩ := exc_bind_ok.1 h
  obtain ⟨rfl, -⟩ := pair_ok.1 h
  exact (deliver_moves h1).trans ((Moves.of_ledger (by simp)).trans (block_moves h4))

theorem queueCall_moves {s s' : State} {p : Party} {f : Capabilities.Found}
    {words : Words} {t : Option QueuedTransfer} {deadline now : UInt64} {ret : CallReturn}
    (h : s.queueCall p f words t deadline now = .ok (s', ret)) : Moves s s' := by
  unfold State.queueCall at h
  obtain ⟨s4, h4, h⟩ := exc_bind_ok.1 h
  obtain ⟨rfl, -⟩ := pair_ok.1 h
  exact (Moves.of_ledger (by simp)).trans (block_moves h4)

theorem blockReceive_moves {s s' : State} {p : Party} {f : Capabilities.Found}
    {deadline : UInt64} {slots : UInt64 × UInt64} {now : UInt64} {ret : ReceiveReturn}
    (h : s.blockReceive p f deadline slots now = .ok (s', ret)) : Moves s s' := by
  unfold State.blockReceive at h
  obtain ⟨s2, h2, h⟩ := exc_bind_ok.1 h
  obtain ⟨rfl, -⟩ := pair_ok.1 h
  exact (Moves.of_ledger (by simp)).trans (block_moves h2)

theorem deliverQueued_moves {s s' : State} {p : Party} {f : Capabilities.Found} {c : Nat}
    {slots : UInt64 × UInt64} {now : UInt64} {ret : ReceiveReturn}
    (h : s.deliverQueued p f c slots now = .ok (s', ret)) : Moves s s' := by
  unfold State.deliverQueued at h
  obtain ⟨⟨s1, res⟩, h1, h⟩ := exc_bind_ok.1 h
  obtain ⟨s2, h2, h⟩ := exc_bind_ok.1 h
  obtain ⟨rfl, -⟩ := pair_ok.1 h
  exact (Moves.of_ledger (by simp)).trans ((deliver_moves h1).trans
    ((Moves.of_ledger (by simp)).trans (requeue_moves h2)))

theorem takeCall_moves {p : Party} {f : Capabilities.Found} {deadline : UInt64}
    {slots : UInt64 × UInt64} {now : UInt64} :
    ∀ (n : Nat) {s s' : State} {r : ReceiveReturn},
      s.takeCall p f deadline slots now n = .ok (s', r) → Moves s s'
  | 0, s, s', r, h => by
    simp only [State.takeCall] at h; exact blockReceive_moves h
  | n + 1, s, s', r, h => by
    simp only [State.takeCall] at h
    split at h
    · exact blockReceive_moves h
    · split at h
      · exact deliverQueued_moves h
      · exact (Moves.of_ledger (by simp)).trans (takeCall_moves n h)

/-! ## The write entries -/

theorem initEndpoint_moves {s s' : State} {ep t : Objects.ObjectRef}
    (h : s.initEndpoint ep t = .ok s') : Moves s s' := by
  unfold State.initEndpoint at h
  obtain ⟨_, -, h⟩ := exc_bind_ok.1 h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  exact .of_ledger rfl

theorem call_moves {s s' : State} {p : Party} {hd : UInt64} {w : Words} {d : UInt64}
    {x : Option TransferArg} {sv : Bool} {now : UInt64} {r : CallReturn}
    (h : s.call p hd w d x sv now = .ok (s', r)) : Moves s s' := by
  unfold State.call at h
  simp only [bind, Except.bind] at h
  repeat' split at h
  all_goals first
    | (simp [Except.pure, pure] at h; done)
    | exact deliverAtOnce_moves h
    | exact queueCall_moves h
    | (simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
       obtain ⟨rfl, -⟩ := h; exact .of_ledger rfl)

theorem receive_moves {s s' : State} {p : Party} {hd d rs ts : UInt64} {sv : Bool}
    {now : UInt64} {r : ReceiveReturn}
    (h : s.receive p hd d rs ts sv now = .ok (s', r)) : Moves s s' := by
  unfold State.receive at h
  simp only [bind, Except.bind] at h
  repeat' split at h
  all_goals first
    | (simp [Except.pure, pure] at h; done)
    | exact takeCall_moves _ h
    | (simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
       obtain ⟨rfl, -⟩ := h; exact .of_ledger rfl)

theorem reply_moves {s s' : State} {p : Party} {hd : UInt64} {w : Words} {now : UInt64}
    {r : Results} (h : s.reply p hd w now = .ok (s', r)) : Moves s s' := by
  unfold State.reply at h
  obtain ⟨f, -, h⟩ := exc_bind_ok.1 h
  simp only at h
  split at h
  · exact absurd h (exc_throw_bind_ne _ _ _)
  obtain ⟨s1, h1, h⟩ := exc_bind_ok.1 h
  obtain ⟨caps', -, h⟩ := exc_bind_ok.1 h
  obtain ⟨rfl, -⟩ := pair_ok.1 h
  exact (withdrawChain_moves h1).trans (.of_ledger rfl)

theorem settle_moves {s s' : State} {t : Objects.ObjectRef} {o : SettleOutcome} {now : UInt64}
    {r : SettleResult} (h : s.settle t o now = .ok (s', r)) : Moves s s' := by
  unfold State.settle at h
  obtain ⟨i, -, h⟩ := exc_bind_ok.1 h
  split at h
  · obtain ⟨rfl, -⟩ := pair_ok.1 h; exact .of_ledger (by simp)
  · obtain ⟨s1, h1, h⟩ := exc_bind_ok.1 h
    obtain ⟨rfl, -⟩ := pair_ok.1 h; exact endDelivered_moves h1
  · split at h <;> obtain ⟨rfl, -⟩ := pair_ok.1 h <;> exact .of_ledger (by simp)

theorem replyDeleted_moves {s s' : State} {c : Objects.ObjectRef} {g now : UInt64}
    {r : SettleResult} (h : s.replyDeleted c g now = .ok (s', r)) : Moves s s' := by
  unfold State.replyDeleted at h
  dsimp only at h
  split at h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h; exact .of_ledger rfl
  · split at h
    · obtain ⟨s1, h1, h⟩ := exc_map_ok.1 h
      simp only [Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; exact endDelivered_moves h1
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h; exact .of_ledger rfl

theorem drainStep_moves {s s' : State} {ep : Objects.ObjectRef} {now : UInt64}
    {r : DrainResult} (h : s.drainStep ep now = .ok (s', r)) : Moves s s' := by
  unfold State.drainStep at h
  obtain ⟨i, -, h⟩ := exc_bind_ok.1 h
  simp only at h
  split at h
  · obtain ⟨rfl, -⟩ := pair_ok.1 h; exact .of_ledger (by simp)
  · obtain ⟨rfl, -⟩ := pair_ok.1 h; exact .of_ledger (by simp)
  · obtain ⟨s1, h1, h⟩ := exc_bind_ok.1 h
    obtain ⟨rfl, -⟩ := pair_ok.1 h; exact endDelivered_moves h1
  · obtain ⟨rfl, -⟩ := pair_ok.1 h; exact .of_ledger rfl

/-- Each write entry changes the composed layer by a sequence of moves. -/
theorem step_moves {op : WriteEntry} {s s' : State} (h : State.Step op s s') : Moves s s' := by
  cases op with
  | initEndpoint => obtain ⟨_, _, -, h⟩ := h; exact initEndpoint_moves h
  | call => obtain ⟨_, _, _, _, _, _, _, _, -, h⟩ := h; exact call_moves h
  | receive => obtain ⟨_, _, _, _, _, _, _, _, -, h⟩ := h; exact receive_moves h
  | reply => obtain ⟨_, _, _, _, _, -, h⟩ := h; exact reply_moves h
  | settle => obtain ⟨_, _, _, _, h⟩ := h; exact settle_moves h
  | replyDeleted => obtain ⟨_, _, _, _, h⟩ := h; exact replyDeleted_moves h
  | drainStep => obtain ⟨_, _, _, h⟩ := h; exact drainStep_moves h

/-- Each write entry, with any premises, changes the composed layer by a
sequence of moves. -/
theorem writes_moves {s s' : State} (h : Writes s s') : Moves s s' := by
  rcases h with ⟨_, _, h⟩ | ⟨_, _, _, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, _, _, _, h⟩ |
    ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, h⟩
  · exact initEndpoint_moves h
  · exact call_moves h
  · exact receive_moves h
  · exact reply_moves h
  · exact settle_moves h
  · exact replyDeleted_moves h
  · exact drainStep_moves h

/-! ## Reachable states of the composed layer -/

/-- Steps of a projection keep the state of the composed layer reachable. -/
theorem loanSteps_reachable {c c' : BudgetLedger.Composed} (h : LoanSteps c c')
    (hr : BudgetLedger.Composed.Reachable c) : BudgetLedger.Composed.Reachable c' := by
  induction h with
  | refl => exact hr
  | step _ hs ih =>
    rcases hs with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> exact .step ih ⟨_, h⟩

/-- After the boot the state of the composed layer is reachable. -/
theorem boot_reachable {s : State} (h : s.Boot) : BudgetLedger.Composed.Reachable s.ledger := by
  obtain ⟨_, _, _, t, _, _, _, _, now, l, i, c, ht, -, hl, hc, rfl⟩ := h
  refine .step (.init ht hl) ⟨.bootRoot i now, ?_⟩
  show (BudgetLedger.Composed.init t l).apply (.bootRoot i now) = some (.ok c)
  simp only [BudgetLedger.Composed.apply, BudgetLedger.Composed.init, new_rootAdmitted hl,
    Bool.false_eq_true, ↓reduceIte]
  exact congrArg some hc

end Krepi.Proofs.Ipc.ComposedLemmas
