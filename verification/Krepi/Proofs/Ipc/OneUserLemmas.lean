module

public import Krepi.SpecProperties.Ipc.Composition
public import Mathlib.Logic.Relation
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.BudgetLedger.SameTableLemmas
import Krepi.Proofs.BudgetLedger.ComposedReapLemmas
import Krepi.Proofs.Ipc.IpcStateLemmas

/-!
# IPC: a budget has one user

The owner of the context of a thread is reached from the thread back along the loans:
some thread is that owner, and a path of loans leads from it to the thread
(`owner_path`). A thread that can run waits in no call, so it has lent its context to
none; and each thread lends to one thread at most, so of two threads on the paths from
one owner the first has lent or the two are one (`one_user`). A thread without a
delivered call has lent to none either, so it owns no source (`source_owner_delivered`).

Each lemma takes the single invariants that it reads. Mathlib is imported so that the
gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Ipc.OneUserLemmas

open Krepi.Spec Krepi.Spec.Ipc
open Krepi.Proofs.BudgetLedger (reap_lender reap_owner_lent sameTable_source_lt)
open Krepi.Proofs.Ipc.IpcStateLemmas (threadRef_slot)
open Relation (ReflTransGen)

variable {s : State}

/-- The ledger layer names the threads as the state does, and has as many. -/
theorem pools_reads (h : s.ThreadPoolsAgree) :
    (∀ i, BudgetLedger.threadRef s.ledger.state.table i = s.threadRef i) ∧
      s.ledger.slots = s.threadCapacity := by
  obtain ⟨hf, hc, hs⟩ := h
  refine ⟨fun i => ?_, hc⟩
  simp only [State.threadRef, State.table, BudgetLedger.threadRef, Objects.ObjectTable.number,
    Objects.ObjectTable.numberNat, hf, hs]

/-- The owner of the context of a thread is a thread from which the loans lead to it. -/
theorem owner_path (hp : s.ThreadPoolsAgree) (hm : s.ledger.LoansMatch) {k : Nat}
    (hk : k < s.threadCapacity) :
    ∃ o < s.threadCapacity, s.contextOwner k = s.threadRef o ∧
      ReflTransGen (fun a b => s.ledger.lentAt a = some b) o k := by
  obtain ⟨hr, hn⟩ := pools_reads hp
  have key : ∀ d k X, k < s.threadCapacity →
      (s.ledger.state.recordAt k).source = some ⟨X, d⟩ → ∃ o < s.threadCapacity,
        X = s.threadRef o ∧ ReflTransGen (fun a b => s.ledger.lentAt a = some b) o k := by
    intro d
    induction d using Nat.strongRecOn with
    | _ d ih =>
      intro k X hk hs
      obtain ⟨i, hi, hl, hc⟩ := reap_lender hm (hn ▸ hk) hs
      unfold BudgetLedger.Composed.lentContext at hc
      split at hc
      · cases hc
        exact ⟨i, hn ▸ hi, hr i, .single hl⟩
      · rename_i src hsi
        cases hc
        obtain ⟨o, ho, h1, h2⟩ := ih src.depth (Nat.lt_succ_self _) i src.owner (hn ▸ hi) hsi
        exact ⟨o, ho, h1, h2.tail hl⟩
  unfold State.contextOwner
  split
  · rename_i src hs
    exact key src.depth k src.owner hk hs
  · exact ⟨k, hk, rfl, .refl⟩

/-- A thread without a delivered call has lent its context to none. -/
theorem lentAt_of_not_delivered (hf : s.LoansFollowCalls) {c : Nat} (hc : c < s.threadCapacity)
    (h : (s.replyAt c).call ≠ .delivered) : s.ledger.lentAt c = none := by
  have h1 := hf c hc
  cases hl : s.ledger.lentAt c with
  | none => rfl
  | some j =>
    rw [hl, Option.all_some, Bool.and_eq_true, beq_iff_eq] at h1
    exact absurd h1.1 h

/-- Of the live threads whose contexts belong to one thread, at most one can run. -/
theorem one_user (hp : s.ThreadPoolsAgree) (hm : s.ledger.LoansMatch) (hf : s.LoansFollowCalls)
    (hc : s.CallsWait) (hb : s.WaitsBlock) : s.OneUser := by
  have stop : ∀ i < s.threadCapacity, s.runnable i = true → ∀ j,
      ReflTransGen (fun a b => s.ledger.lentAt a = some b) i j → i = j := by
    intro i hi hr j hj
    have hl : s.ledger.lentAt i = none := lentAt_of_not_delivered hf hi fun hd => by
      rw [State.runnable, hb i hi (.inl ((hc i hi).1.1 (by rw [hd]; decide)))] at hr
      simp at hr
    refine hj.cases_head.resolve_right ?_
    rintro ⟨_, hx, -⟩
    rw [hl] at hx
    cases hx
  intro i hi j hj ri rj he
  obtain ⟨o, ho, h1, p⟩ := owner_path hp hm hi
  obtain ⟨o', ho', h2, p'⟩ := owner_path hp hm hj
  have ho : o = o' := by
    rw [← threadRef_slot ho, ← h1, he, h2, threadRef_slot ho']
  subst ho
  exact (p.total_of_right_unique (fun _ _ _ h h' => Option.some.inj (h.symm.trans h')) p').elim
    (stop i hi ri j) fun q => (stop j hj rj i q).symm

/-- A thread without a delivered call is the owner of no source. -/
theorem source_owner_delivered (hw : s.ledger.WellFormed) (hp : s.ThreadPoolsAgree)
    (hm : s.ledger.LoansMatch) (hf : s.LoansFollowCalls) {c : Nat} (hc : c < s.threadCapacity)
    (h : (s.replyAt c).call ≠ .delivered) (i : Nat) :
    (s.ledger.state.recordAt i).source.all (·.owner.slot.toNat != c) = true := by
  obtain ⟨hr, hn⟩ := pools_reads hp
  cases hs : (s.ledger.state.recordAt i).source with
  | none => rfl
  | some src =>
    have hi : i < s.ledger.slots := lt_of_lt_of_eq (sameTable_source_lt (by rw [hs]; simp)) hw.1.2
    obtain ⟨o, ho, hl, hX⟩ := reap_owner_lent hm src.depth i src.owner hi hs
    rw [Option.all_some, hX, hr, threadRef_slot (hn ▸ ho), bne_iff_ne]
    rintro rfl
    exact hl (lentAt_of_not_delivered hf hc h)

end Krepi.Proofs.Ipc.OneUserLemmas
