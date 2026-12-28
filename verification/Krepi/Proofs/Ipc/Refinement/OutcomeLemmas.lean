module

public import Krepi.Proofs.Ipc.Refinement.TransactEntryLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Ipc.ReceiveFrameLemmas
import Krepi.Proofs.Ipc.StepFrameLemmas
import Krepi.Proofs.Ipc.Refinement.BudgetsLemmas
import Krepi.Proofs.Ipc.Refinement.FatesLemmas
import Krepi.Proofs.Ipc.Refinement.TransactPremiseLemmas
import Krepi.Proofs.Ipc.Refinement.ViewSpecLemmas

/-!
# IPC: one outcome for each wait

`one_of_closed` is the conclusion of `OneOutcome` from what a transaction leaves
(`Closed`). After an entry that is written back the thread of each slot has kept its wait,
has begun or ended one, or was woken from its wait set (`entered_fates`). One that is not
written back leaves every wait but those of the calls that a receive has refused
(`left_fates`), and one that comes too late changes nothing (`late_answer`).
-/

@[expose] public section

open Aeneas Aeneas.Std
open KrepiGen.Ipc
open Krepi.Spec.Ipc
open Krepi.Statements Krepi.Statements.Ipc
open Krepi.Statements.Ipc.Objects (refOf)
open Krepi.Proofs.Ipc.IpcDeliverLemmas (reads_of_threadsKept)
open Krepi.Proofs.Ipc.IpcStateLemmas Krepi.Proofs.Ipc.QueueLemmas
open Krepi.Proofs.Ipc.Refinement.BudgetsLemmas (after_cases)
open Krepi.Proofs.Ipc.Refinement.EndFatesLemmas Krepi.Proofs.Ipc.Refinement.FatesLemmas
open Krepi.Proofs.Ipc.Refinement.ObjectsLemmas (refOf_slot_toNat)
open Krepi.Proofs.Ipc.Refinement.SpecLemmas
open Krepi.Proofs.Ipc.Refinement.TransactEntryLemmas
open Krepi.Proofs.Ipc.Refinement.TransactPremiseLemmas

namespace Krepi.Proofs.Ipc.Refinement.OutcomeLemmas

variable {own : Homes} {o : Op} {env : Env} {x x' y : Values} {s s' : State} {a : Answer}

/-! ## The receive -/

/-- A receive that looks at the queue refuses the calls ahead of the first that it can
take, if any, and then takes that call, whose wait goes on, or begins the wait of its
thread. -/
private theorem receive_fates {p : ipc.Party} {k d rs ts now : U64} {sv : Bool} {r : ReceiveReturn}
    {f : Krepi.Spec.Capabilities.Found} (hR : Rests own x s)
    (hG : Given own (.receive p k d rs ts sv now) env x s)
    (hr : s.receive (partyOf p) (word64 k) (word64 d) (word64 rs) (word64 ts) sv (word64 now) =
      .ok (s', r)) (hf : s.receiveChecks (partyOf p) (word64 k) (word64 rs) (word64 ts) = .ok f)
    (hc : passed (word64 d) (word64 now) = false ∧ sv = true)
    (hA : ContextsAfter env.bounds env.codes s
      (refusals s f.object.slot.toNat s.threadCapacity).1 x.contexts x'.contexts) (j : Nat) :
    Stays x x' s s' j ∨ Begins x x' s s' j ∨
      Ends (.receive p k d rs ts sv now) env x x' s s' j := by
  obtain ⟨-, -, -, hP, -, hT, -⟩ := hG
  have hH := callsHold hR
  have hP := runs_of_party hP
  have hi₀ := idle_of_runs hR hP
  have hi := (ReceiveFrameLemmas.lookup_facts (ReceiveFrameLemmas.receiveChecks_ok hf).1).1
  have hrf := (reads_of_threadsKept (StepFrameLemmas.receive_framed hP.1 hr).1).2.1
  obtain ⟨f', hf', ⟨h, -⟩ | ⟨-, -, hg, ht⟩⟩ := IpcEntryLemmas.receive_ok hr
  · rw [hc.1, hc.2] at h; rcases h with h | h <;> cases h
  obtain rfl := Except.ok.inj (hf.symm.trans hf')
  have hb := fun h => hg (receiveBlocks_of_refusals hH hi h)
  have hk := refused_fates (o := .receive p k d rs ts sv now) hR hT hi rfl hA rfl j
  obtain ⟨h1, -, -, h4⟩ := refusals_rest _ (rest_refl hH hi) (queue_length s _)
  rw [h4 _ _ _ _ _ rfl] at ht
  have hl := lt_of_liveThread hP.1
  have hd := hP.2.1
  generalize (refusals s f.object.slot.toNat s.threadCapacity).2 = z at *
  generalize hp : (partyOf p).thread.slot.toNat = c at *
  -- the thread that receives is in no queue
  have ho := h1.others c fun hm => by
    rw [((queueOk_of_linked (hH.queues.1 _ hi)).queued _ hm).2.1] at hi₀; cases hi₀
  have hl : c < z.threads.length := by
    rw [h1.holds.sized.threads, State.threadCapacity, State.table, h1.caps]; exact hl
  -- the last step keeps what the refusals have left
  have hS : (s'.waitAt j).kind = (z.waitAt j).kind ∧
      (s'.waitAt j).generation = (z.waitAt j).generation ∧
      (s'.threadAt j).results = (z.threadAt j).results → Stays x x' s s' j ∨ Begins x x' s s' j ∨
        Ends (.receive p k d rs ts sv now) env x x' s s' j := fun ⟨e1, e2, e3⟩ => by
    rcases hk with ⟨k1, k2⟩ | ⟨⟨-, k2, k3, k4, k5⟩, -⟩
    · exact .inl (stays_of hrf rfl (e1.trans (congrArg (·.2.1) k1))
        (e2.trans (congrArg (·.2.2) k1)) k2)
    · exact .inr (.inr ⟨congrFun hrf j, k2, e1.trans k3, e2.trans k4, by rw [e3]; exact k5⟩)
  cases hq : (z.endpointAt f.object.slot.toNat).first with
  | some q =>
    rw [hq] at ht
    obtain ⟨l, hc, -⟩ := queue_head h1.ok hq
    have hm : q ∈ z.queue f.object.slot.toNat := by rw [hc]; exact List.mem_cons_self
    exact hS (deliverQueued_view ht (queue_mem h1.ok hm).2 (hp ▸ hl) (fun h => by
      have hk := (h1.ok.queued q hm).2.1
      rw [← h, hp, State.waitAt, ho] at hk; cases hi₀.symm.trans hk) j)
  | none =>
    rw [hq] at ht
    have hT := (blockReceive_view ht hp rfl hl (by
      rw [h1.holds.sized.endpoints, State.table, h1.caps]; exact hi) (h1.dispatch ▸ hd)).2.2.2 j
    by_cases hj : j = c
    · rw [ite_eq_left hj] at hT
      subst hj
      refine .inr (.inl ⟨congrFun hrf _, hi₀, .inr (congrArg (·.wait.kind) hT), ?_, ?_⟩)
      · rw [← gen_succ (hb hq), State.waitAt, hT, State.waitAt, ho]; rfl
      · rcases hk with h | ⟨⟨-, h, -⟩, -⟩
        · exact h.2
        · rcases h with h | h <;> cases hi₀.symm.trans h
    · rw [ite_eq_right hj] at hT
      exact hS (by rw [State.waitAt, hT]; exact ⟨rfl, rfl, rfl⟩)

/-- A receive that fails or ends at once leaves its values and the state. One that looks at
the queue leaves no completion and the contexts of the calls that it refuses written, and,
when its own result is not written back, the state after its refusals. -/
private theorem receive_cases {p : ipc.Party} {k d rs ts now : U64} {sv : Bool}
    (hE : Entered own (.receive p k d rs ts sv now) env x s a y) :
    y = x ∧ (Op.receive p k d rs ts sv now).left s = s ∧
        (∀ z, (Op.receive p k d rs ts sv now).next s = .ok z → z = s) ∨
      ∃ f, s.receiveChecks (partyOf p) (word64 k) (word64 rs) (word64 ts) = .ok f ∧
        (Op.receive p k d rs ts sv now).left s =
          (refusals s f.object.slot.toNat s.threadCapacity).2 ∧
        ContextsAfter env.bounds env.codes s (refusals s f.object.slot.toNat s.threadCapacity).1
          x.contexts y.contexts ∧
        y.wc.completion = none ∧ passed (word64 d) (word64 now) = false ∧ sv = true := by
  cases ha : a.passed with
  | false =>
    obtain ⟨h1, _, h2⟩ := hE.failed ha
    exact .inl ⟨h1, left_of_error h2, fun z hz => by rw [h2] at hz; cases hz⟩
  | true =>
    obtain ⟨_, _, hn, -⟩ := hE.stands ha
    obtain ⟨⟨z, b⟩, hr, rfl⟩ := ipc_map_ok.1 hn
    have hD := hE.detail.2
    rcases a with (v | e) | _ | _ <;> [skip; cases ha; exact hD.elim; exact hD.elim]
    dsimp only at hD
    rw [hr] at hD
    replace hD := hD.2
    by_cases hc : (passed (word64 d) (word64 now) || !sv) = true
    · rw [ite_eq_left hc] at hD
      refine .inl ⟨hD.2, ?_, fun z' hz => ?_⟩
      · unfold Op.left State.left
        dsimp only
        rw [hr]
        split
        · exact ite_eq_left hc
        · rfl
      · exact (Except.ok.inj (hz.symm.trans hn)).trans hD.1
    · rw [ite_eq_right hc] at hD
      obtain ⟨hw, f, hf, hA⟩ := hD
      refine .inr ⟨f, hf, ?_, hA, hw, by simpa using hc⟩
      unfold Op.left State.left
      dsimp only
      rw [hr, hf]
      exact (ite_eq_right hc).trans (refusals_snd ..).symm

/-! ## One transaction -/

/-- What an entry that is written back does to each wait. -/
private theorem entered_fates (hR : Rests own x s) (hG : Given own o env x s)
    (hE : Entered own o env x s a y) (hn : o.next s = .ok s')
    (hC : ContextsWritten env.bounds env.codes y.wc.completion y.contexts x'.contexts) (i : Nat) :
    Stays x x' s s' i ∨ Begins x x' s s' i ∨ Ends o env x x' s s' i ∨
      Woken o env x x' s s' i := by
  have hs := hR.2.2.2
  have hq : s' = s → y = x → Stays x x' s s' i := by
    rintro rfl rfl
    rw [show y.wc.completion = none from hR.2.2.1.2.2.2.2.2.2.2.1] at hC
    exact ⟨rfl, written_stays hC nofun⟩
  have h2 : Stays x x' s s' i ∨ Ends o env x x' s s' i → Stays x x' s s' i ∨
      Begins x x' s s' i ∨ Ends o env x x' s s' i ∨ Woken o env x x' s s' i :=
    fun h => h.imp_right fun h => .inr (.inl h)
  have ⟨hy, hD⟩ := hE.detail
  cases o with
  | receive p k d rs ts sv now =>
    rcases receive_cases hE with ⟨h, -, h'⟩ | ⟨f, hf, -, hA, hw, hc⟩
    · exact .inl (hq (h' _ hn) h)
    · obtain ⟨⟨_, _⟩, hr, rfl⟩ := ipc_map_ok.1 hn
      rw [hw] at hC
      rw [← written_none hC] at hA
      exact (receive_fates hR hG hr hf hc hA i).imp_right (·.imp_right .inl)
  | call p k m d t sv now =>
    rw [hy rfl] at hC
    obtain ⟨⟨s', b⟩, hr, rfl⟩ := ipc_map_ok.1 hn
    rcases a with r | _ | _ <;> [skip; exact hD.elim; exact hD.elim]
    dsimp only at hD
    rw [hr] at hD
    rcases r with (_ | _) | _ <;> rcases b with _ | _ <;> try exact hD.elim
    · exact .inl (hq hD.2.1 hD.2.2)
    · exact call_fates hR hG hE hr hC i
  | reply p k m now =>
    rw [hy rfl] at hC
    obtain ⟨⟨s', b⟩, hr, rfl⟩ := ipc_map_ok.1 hn
    rcases a with r | _ | _ <;> [skip; exact hD.elim; exact hD.elim]
    dsimp only at hD
    rw [hr] at hD
    rcases r with (_ | _) | _ <;> try exact hD.elim
    obtain ⟨-, f, hf, hD⟩ := hD
    exact h2 (fates_of_end (reply_endsAt hs hf hr) hD rfl hC i)
  | settle t v now =>
    rw [hy rfl] at hC
    obtain ⟨⟨s', b⟩, hr, rfl⟩ := ipc_map_ok.1 hn
    rcases a with _ | r | _ <;> [exact hD.elim; skip; exact hD.elim]
    dsimp only at hD
    rw [hr] at hD
    rcases settle_endsAt hs hr with ⟨rfl, -⟩ | ⟨rfl, -, h, -⟩ <;>
      rcases r with (_ | _) | _ <;> try exact hD.elim
    · exact .inl (hq hD.1 hD.2)
    · rw [refOf_slot_toNat] at h
      exact h2 (fates_of_end h hD (by cases v <;> rfl) hC i)
  | replyDeleted t g now =>
    rw [hy rfl] at hC
    obtain ⟨⟨s', b⟩, hr, rfl⟩ := ipc_map_ok.1 hn
    rcases a with _ | r | _ <;> [exact hD.elim; skip; exact hD.elim]
    dsimp only at hD
    rw [hr] at hD
    rcases replyDeleted_endsAt hs hr with ⟨rfl, -⟩ | ⟨rfl, h⟩ <;>
      rcases r with (_ | _) | _ <;> try exact hD.elim
    · exact .inl (hq hD.1 hD.2)
    · rw [refOf_slot_toNat] at h
      exact h2 (fates_of_end h hD rfl hC i)
  | drainStep t now =>
    rw [hy rfl] at hC
    obtain ⟨⟨s', b⟩, hr, rfl⟩ := ipc_map_ok.1 hn
    rcases a with _ | _ | r <;> [exact hD.elim; exact hD.elim; skip]
    dsimp only at hD
    rw [hr] at hD
    rcases drainStep_endsAt hs hr with ⟨⟨_, rfl⟩, -⟩ | ⟨rfl, c, hc, h⟩ <;>
      rcases r with (_ | _) | _ <;> try exact hD.elim
    · exact .inl (hq hD.2.1 hD.2.2)
    · obtain ⟨c', hc', hD⟩ := hD
      obtain rfl := Option.some.inj (hc.symm.trans hc')
      exact h2 (fates_of_end h hD rfl hC i)

/-- An entry that is not written back leaves every wait and every context, but for the
calls that a receive has refused. -/
private theorem left_fates (hR : Rests own x s) (hG : Given own o env x s)
    (hE : Entered own o env x s a y) (hC : x'.contexts = y.contexts) :
    x'.contexts.val.length = x.contexts.val.length ∧
      ∀ i, Stays x x' s (o.left s) i ∨ o.receives = true ∧ Ends o env x x' s (o.left s) i ∧
        ∃ e, ((o.left s).threadAt i).results = some (.status (.refused e)) := by
  cases o with
  | receive p k d rs ts sv now =>
    rcases receive_cases hE with ⟨rfl, h, -⟩ | ⟨f, hf, h, hA, -⟩
    · rw [h, hC]; exact ⟨rfl, fun i => .inl ⟨rfl, congrArg (·.val[i]?) hC⟩⟩
    · rw [h]
      rw [← hC] at hA
      have hi := (ReceiveFrameLemmas.lookup_facts (ReceiveFrameLemmas.receiveChecks_ok hf).1).1
      exact ⟨hA.1, fun i => (refused_fates hR hG.2.2.2.2.2.1 hi rfl hA rfl i).imp_right
        fun h => ⟨rfl, h⟩⟩
  | _ =>
    have h := hC.trans (hE.detail.1 rfl)
    exact ⟨by rw [h], fun i => .inl ⟨rfl, congrArg (·.val[i]?) h⟩⟩

/-- An entry that comes too late finds nothing to end: it says so and changes nothing. -/
private theorem late_answer (hs : s.Sound own) (hE : Entered own o env x s a y) (hl : o.late s) :
    o.lateAnswer s a ∧ y = x ∧ o.left s = s ∧ ∀ z, o.next s = .ok z → z = s := by
  have hD := hE.detail.2
  cases o with
  | call | receive | drainStep => exact hl.elim
  | settle t v now =>
    rcases a with _ | r | _ <;> [exact hD.elim; skip; exact hD.elim]
    dsimp only at hD
    unfold Op.lateAnswer Op.next
    dsimp only
    rw [settle_late hs (by rw [refOf_slot_toNat]; exact hl)] at hD ⊢
    generalize s.resolveThread (refOf t) = u at hD ⊢
    cases u <;> rcases r with (_ | _) | _ <;> try exact hD.elim
    · exact ⟨hD, (hE.failed rfl).1, rfl, fun _ h => by cases h⟩
    · exact ⟨trivial, hD.2, rfl, fun _ h => (Except.ok.inj h).symm⟩
  | replyDeleted t g now =>
    rcases a with _ | r | _ <;> [exact hD.elim; skip; exact hD.elim]
    dsimp only at hD
    unfold Op.lateAnswer Op.next
    dsimp only
    rw [replyDeleted_late (by rw [refOf_slot_toNat]; exact hl)] at hD ⊢
    rcases r with (_ | _) | _ <;> try exact hD.elim
    exact ⟨rfl, hD.2, rfl, fun _ h => (Except.ok.inj h).symm⟩
  | reply p k m now =>
    rcases a with r | _ | _ <;> [skip; exact hD.elim; exact hD.elim]
    dsimp only at hD
    have hr := reply_late hl (wordsOf m) (word64 now)
    unfold Op.lateAnswer Op.next
    dsimp only
    cases hf : s.caps.lookupFor (partyOf p).process (word64 k) .reply <;> rw [hf] at hr <;>
      rw [hr] at hD ⊢ <;> rcases r with (_ | _) | e <;> (try exact hD.elim) <;>
      refine ⟨?_, (hE.failed rfl).1, rfl, fun _ h => by cases h⟩ <;> dsimp only <;> rw [hf]
    · exact hD
    · cases e <;> first | rfl | cases hD

/-- The conclusion of `OneOutcome`, from what a transaction leaves. -/
theorem one_of_closed {keep : Bool} {point : objects.FaultPoint} {done : Bool}
    (hR : Rests own x s) (hG : Given own o env x s)
    (hc : Closed own o env keep point x s a done x') : ∃ s',
      Rests own x' s' ∧ After o keep point s done s' ∧
        x'.contexts.val.length = x.contexts.val.length ∧
        (∀ i, Stays x x' s s' i ∨ Begins x x' s s' i ∨ Ends o env x x' s s' i ∨
          Woken o env x x' s s' i) ∧
        (done = false → ∀ i, Stays x x' s s' i ∨
          o.receives = true ∧ Ends o env x x' s s' i ∧
            ∃ e, (s'.threadAt i).results = some (.status (.refused e))) ∧
        (o.late s → o.lateAnswer s a ∧ s' = s ∧ x'.contexts = x.contexts) := by
  obtain ⟨y, s', hE, hR', hA, hC⟩ := hc
  refine ⟨s', hR', hA, ?_⟩
  rcases after_cases hA with ⟨rfl, hn⟩ | ⟨rfl, rfl, -⟩
  · replace hC : ContextsWritten _ _ _ _ _ := hC
    have hy : y.contexts.val.length = x.contexts.val.length := (left_fates hR hG hE rfl).1
    refine ⟨hC.1.trans hy, entered_fates hR hG hE hn hC, nofun, fun hl => ?_⟩
    obtain ⟨h1, rfl, -, h2⟩ := late_answer hR.2.2.2 hE hl
    rw [show y.wc.completion = none from hR.2.2.1.2.2.2.2.2.2.2.1] at hC
    exact ⟨h1, h2 _ hn, written_none hC⟩
  · replace hC : x'.contexts = y.contexts := hC
    obtain ⟨h1, h2⟩ := left_fates hR hG hE hC
    refine ⟨h1, fun i => (h2 i).imp_right fun h => .inr (.inl h.2.1), fun _ => h2, fun hl => ?_⟩
    obtain ⟨h3, rfl, h4, -⟩ := late_answer hR.2.2.2 hE hl
    exact ⟨h3, h4, hC⟩

end Krepi.Proofs.Ipc.Refinement.OutcomeLemmas
