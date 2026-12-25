module

public import Krepi.Proofs.Ipc.Refinement.CapsCountsLemmas
public import Krepi.Proofs.Ipc.Refinement.CommitCopiesLemmas
public import Krepi.Proofs.Ipc.Refinement.IpcCopiesLemmas
public import Krepi.Proofs.Ipc.Refinement.LedgerCommitLemmas
public import Krepi.Proofs.Ipc.Refinement.ObjectsCommitLemmas
public import Krepi.Proofs.Ipc.Refinement.PartsLemmas
public import Krepi.Proofs.Ipc.Refinement.QueueSpecLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Capabilities.RemoveHoldsLemmas
import Krepi.Proofs.Ipc.PropStepLemmas
import Krepi.Proofs.Ipc.Refinement.CapsReadsLemmas
import Krepi.Proofs.Ipc.Refinement.CapsStateLemmas
import Krepi.Proofs.Objects.PropertiesLemmas
import Krepi.Proofs.Objects.TableLemmas
import Krepi.Proofs.Objects.WriteSetLemmas

/-!
# IPC: the write-back between two write sets

`write_results_spec`, `write_back_armed` and `write_back_spec` give what the
functions of `ipc.transaction` return on every path: `CodeState.after` the
records and the empty copies, `Committed` the object table and the audit
counters, `ResultsWritten` the saved contexts. The code then stands for the same
state, at rest (`restsAt_after`), and reads every record as before (`SameReads`).
What stays from step to step stays over two steps when no thread changes in both
(`ChangedOnce`). `AfterRefusals` is the invariant of the loop of `receive`:
`AfterRefusals.next` is one refusal with its write-back.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Ipc
open Krepi.Spec.Ipc
open Krepi.Spec.Objects (ObjectTable WriteSet)
open Krepi.Statements Krepi.Statements.Ipc
open Krepi.Statements.Ipc.Objects (InPlace refOf tableOf)
open Krepi.Proofs.Objects (empty_wellFormed find?_of_mem item_result mem_pool_all
  props_result_caps result_empty)
open Krepi.Proofs.Objects.Refinement (spec_iff spec_of_eq)
open Krepi.Proofs.Ipc.Refinement.CapsLemmas Krepi.Proofs.Ipc.Refinement.CopiesLemmas
open Krepi.Proofs.Ipc.Refinement.LedgerLemmas Krepi.Proofs.Ipc.Refinement.ObjectsLemmas
open Krepi.Proofs.Ipc.Refinement.RelationLemmas Krepi.Proofs.Ipc.Refinement.SpecLemmas

namespace Krepi.Proofs.Ipc.Refinement.EntryLemmas

/-! ## The saved contexts -/

/-- The saved contexts `y'` hold the results of the completion `o`: that of its
thread is what `Completion::write` gives, and every other is that of `y`. -/
structure ResultsWritten (bounds : context.Bounds) (codes : ipc.Codes)
    (o : Option waits.Completion) (y y' : Slice context.Context) : Prop where
  length : y'.val.length = y.val.length
  other : ∀ j, (∀ d, o = some d → d.thread.slot.val ≠ j) → y'.val[j]? = y.val[j]?
  own : ∀ d x, o = some d → y.val[d.thread.slot.val]? = some x → ∃ x',
    waits.records.Completion.write d x bounds (codeOf codes d.outcome) = ok x' ∧
      y'.val[d.thread.slot.val]? = some x'

theorem write_results_spec {bounds : context.Bounds} (hU : Usize64)
    (hA : CompletionWriteReturns) (hd : BoundsWellFormed bounds) (codes : ipc.Codes)
    (o : Option waits.Completion) (y : Slice context.Context) :
    ipc.transaction.write_results o y bounds codes ⦃ y' =>
      ResultsWritten bounds codes o y y' ⦄ := by
  unfold ipc.transaction.write_results
  cases o with
  | none => exact spec_of_eq rfl ⟨rfl, fun _ _ => rfl, nofun⟩
  | some d =>
    have hv := ix_val d.thread.slot
    by_cases hi : d.thread.slot.val < y.val.length
    · have hx : (ix d.thread.slot).val < y.val.length := by rw [hv]; exact hi
      have hl : ix d.thread.slot < Slice.len y := by scalar_tac
      have hs := slice_index_mut_eq hx
      have hg := List.getElem?_eq_getElem hx
      generalize y.val[(ix d.thread.slot).val] = x₀ at hs hg
      obtain ⟨x', hw, -⟩ := spec_iff.1 (hA hU d x₀ bounds (codeOf codes d.outcome) hd)
      simp only [lift, bind_ok, hl, ↓reduceIte, code_of_eq, hs, uncurry_apply_pair, hw]
      refine spec_of_eq rfl ⟨?_, fun j hj => ?_, fun d' x he hx' => ?_⟩
      · rw [Slice.set_val_eq, List.length_set]
      · rw [Slice.set_val_eq, List.getElem?_set_ne (by rw [hv]; exact hj d rfl)]
      · cases he
        rw [← hv, hg, Option.some.injEq] at hx'
        exact ⟨x', hx' ▸ hw, by rw [Slice.set_val_eq, ← hv, List.getElem?_set_self hx]⟩
    · have hl : ¬ ix d.thread.slot < Slice.len y := by scalar_tac
      simp only [lift, bind_ok, hl, ↓reduceIte]
      refine spec_of_eq rfl ⟨rfl, fun _ _ => rfl, fun d' x he hx => ?_⟩
      cases he
      exact absurd (List.getElem?_eq_some_iff.1 hx).1 hi

/-! ## The write-back -/

/-- What a write-back takes and gives: the records, each with its copies, the
object table, the buffer, the audit counters and the saved contexts. -/
structure CodeState where
  I : ipc.Ipc
  c : ipc.IpcCopies
  w : waits.Waits
  wc : waits.WaitCopies
  T : capabilities.Tables
  q : scheduler.RunQueues
  l : ledger.Ledger
  t : objects.ObjectTable
  ws : objects.WriteSet
  a : objects.Audit
  y : Slice context.Context

/-- Every record with its copies written back, the copies and the buffer empty,
beside the object table, the counters and the contexts of the write-back. -/
def CodeState.after (x : CodeState) (t : objects.ObjectTable) (a : objects.Audit)
    (y : Slice context.Context) : CodeState :=
  ⟨ipcWritten x.I x.c, ipcEmptied x.c, waitsWritten x.w x.wc, waitsEmptied x.wc,
    { x.T with changes := { x.T.changes with len := 0#usize } }, runWritten x.q, written x.l, t,
    { x.ws with len := 0#usize }, a, y⟩

/-- The object table `t'` and the audit counters `a'` after the commit of the
buffer of `x`, which stands for `B`, and of the changed counts. -/
def Committed (x : CodeState) (B : WriteSet) (t' : objects.ObjectTable) (a' : objects.Audit) :
    Prop :=
  (∃ t₁, tableOf t₁ = B.result (tableOf x.t) ∧ EntriesFrame x.t (Caps.itemsOf x.ws) t₁ ∧
    CountsFrame x.t B t₁ ∧ CountsWritten t₁ (Caps.changesOf x.T) t') ∧
  auditOf a' = B.entries.foldl (fun a e => a.count (tableOf x.t) e.1 e.2) (auditOf x.a)

variable {bounds : context.Bounds} {codes : ipc.Codes} {point : objects.FaultPoint}

/-- At an armed fault point the write-back empties the buffer alone. -/
theorem write_back_armed (x : CodeState) (hp : point.armed = true) :
    ipc.transaction.write_back x.I x.c x.w x.wc x.T x.q x.l x.t x.ws x.a x.y bounds codes point
      ⦃ r I' c' w' wc' T' q' l' t' back ws' a' y' =>
      r = .Err (.Object .InjectedFault) ∧ InPlace x.t back ∧
        (⟨I', c', w', wc', T', q', l', t', ws', a', y'⟩ : CodeState) =
          { x with ws := { x.ws with len := 0#usize } } ⦄ := by
  unfold ipc.transaction.write_back objects.write_set.WriteSet.commit
  simp only [hp, ↓reduceIte, bind_ok, uncurry_apply_pair]
  exact spec_of_eq rfl ⟨rfl, fun _ => rfl, rfl⟩

/-- Otherwise it writes back every copy, and does not fail. -/
theorem write_back_spec (x : CodeState) {B : WriteSet} (hU : Usize64)
    (hA : CompletionWriteReturns) (hd : BoundsWellFormed bounds) (hb : Buffered x.t x.ws B)
    (hf : B.Fits (tableOf x.t)) (hp : point.armed = false) :
    ipc.transaction.write_back x.I x.c x.w x.wc x.T x.q x.l x.t x.ws x.a x.y bounds codes point
      ⦃ r I' c' w' wc' T' q' l' t' back ws' a' y' =>
      r = .Ok () ∧ InPlace x.t back ∧
        (⟨I', c', w', wc', T', q', l', t', ws', a', y'⟩ : CodeState) = x.after t' a' y' ∧
        Committed x B t' a' ∧ ResultsWritten bounds codes x.wc.completion x.y y' ⦄ := by
  obtain ⟨⟨r, ws₁, t₁, b₁, a₁⟩, h1, rfl, hb₁, -, hc⟩ := spec_iff.1
    (commit_spec x.a point hb.repr hb.formed hf hU)
  obtain ⟨rfl, ho, hE, hN, ha⟩ := hc hp
  obtain ⟨⟨T', t', b₂⟩, h2, rfl, hw, hb₂⟩ := spec_iff.1 (tables_write_counts_spec x.T t₁)
  obtain ⟨y', h3, hy⟩ := spec_iff.1 (write_results_spec hU hA hd codes x.wc.completion x.y)
  replace hb₁ : ∀ t, b₁ t = _ := hb₁
  replace hb₂ : ∀ t, b₂ t = _ := hb₂
  unfold ipc.transaction.write_back
  simp only [h1, h2, h3, bind_ok, uncurry_apply_pair, ledger_commit_eq, run_commit_eq,
    ipc_commit_eq, waits_commit_eq]
  exact spec_of_eq rfl
    ⟨rfl, fun _ => by simp only [hb₁, hb₂], rfl, ⟨⟨t₁, ho, hE, hN, hw⟩, ha⟩, hy⟩

/-! ## The object table and the capability tables after it -/

/-- A buffer that leaves the table as it is counts nothing. -/
theorem Committed.audit {x : CodeState} {B : WriteSet} {t' : objects.ObjectTable}
    {a' : objects.Audit} (h : Committed x B t' a') (hw : B.WellFormed (tableOf x.t))
    (hr : B.result (tableOf x.t) = tableOf x.t) : a' = x.a :=
  commit_audit (fun e he => by
    have hi := item_result hw (find?_of_mem hw.2.1 (k := e.1) (c := e.2) he)
    rw [hr] at hi; exact hi.symm) h.2

section Caps

variable {x : CodeState} {B : WriteSet} {t' : objects.ObjectTable} {a' : objects.Audit}
  {s : Krepi.Spec.Capabilities.State}

/-- The storage has an entry where the state has one. -/
theorem storedEntry_isSome (h : Caps.StateRepr x.T x.t x.ws B s) (hW : s.WellFormed) (p i : Nat) :
    (Caps.readEntry x.t x.ws p i).isSome = (Caps.storedEntry x.t p i).isSome := by
  have he := h.entry_eq p i
  cases hx : s.entry? p i with
  | none =>
    rw [hx] at he; rw [storedEntry_eq_none h.toTablesRepr hx]
    revert he; cases Caps.readEntry x.t x.ws p i <;> simp [OptionRel]
  | some e =>
    rw [hx] at he
    obtain ⟨hp, hi⟩ := Krepi.Proofs.Capabilities.CapTableLemmas.entry?_lt hW hx
    have hl := h.table_eq _ (List.getElem_mem hp)
    rw [hW.2.2.1 _ (List.getElem_mem hp)] at hl
    have hm := Nat.mul_le_mul_right x.t.capacities.capability_slots.val
      (show p + 1 ≤ x.t.capacities.processes.val by rw [← h.tables_eq]; exact hp)
    rw [Nat.succ_mul] at hm
    rw [Caps.storedEntry, ite_eq_left (hl ▸ hi),
      List.getElem?_eq_getElem (by rw [h.storage_eq]; omega)]
    revert he; cases Caps.readEntry x.t x.ws p i <;> simp [OptionRel]

/-- The tables and the counts stand for the state that they stood for beside the
buffer. The commit clears the count of a slot that is not allocated, so the
state must have none there. -/
theorem Committed.stored (h : Committed x B t' a') (hr : Caps.StateRepr x.T x.t x.ws B s)
    (hF : s.objects.WellFormed) (hW : s.WellFormed) (hC : s.Counted) :
    Caps.Stored { x.T with changes := { x.T.changes with len := 0#usize } } t' s := by
  obtain ⟨⟨t₁, ht, hE, hN, hw⟩, -⟩ := h
  have ho := ht.trans hr.objects_eq
  have hcap := hw.capacities.trans hE.1
  refine
    { slots_eq := by rw [hcap]; exact hr.slots_eq
      storage_eq := by rw [hcap, hw.entries, hE.2.1]; exact hr.storage_eq
      tables_eq := by rw [hcap]; exact hr.tables_eq
      table_eq := by rw [hcap]; exact hr.table_eq
      entry_eq := fun p i => ?_
      count_eq := fun q i => ?_
      objects_eq := hw.table.trans ho }
  · rw [show Caps.storedEntry t' p i = Caps.storedEntry t₁ p i by
        simp only [Caps.storedEntry, hw.capacities, hw.entries],
      commit_entries hE hr.storage_eq (storedEntry_isSome hr hW)]
    exact hr.entry_eq p i
  · have hq := mem_pool_all q
    have hc := hr.count_eq q i
    rw [write_counts_reads hw hr.changes_shaped, poolLength, ho, (hF.2.2.2.1 q hq).1]
    by_cases hi : i < s.objects.capacity q
    · rw [ite_eq_left hi]
      unfold Caps.readCount at hc ⊢
      cases hf : (Caps.changesOf x.T).find? _ with
      | some c => rw [hf] at hc; exact hc
      | none =>
        rw [hf] at hc
        simp only at hc ⊢
        rw [hN]
        split
        · next hz =>
          obtain ⟨o, hs, hn⟩ := Option.any_eq_true .. |>.1 hz.2.2
          refine ((hC q hq i hi).trans ?_).symm
          refine Krepi.Proofs.Capabilities.RemoveHoldsLemmas.holders_dead (y := o) ?_
            (Option.isNone_iff_eq_none.1 hn)
          rw [← hr.objects_eq, reads_result_slot hr.buffer_shaped, hs]; rfl
        · exact hc
    · rw [ite_eq_right hi, Krepi.Spec.Capabilities.State.countAt, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by rw [hW.2.2.2.1 q hq]; omega)]
      rfl

end Caps

/-! ## At rest, for the same state -/

/-- The code reads the same endpoint, reply and wait records, wait sets and
scheduling states. -/
structure SameReads (I I' : ipc.Ipc) (c c' : ipc.IpcCopies) (w w' : waits.Waits)
    (wc wc' : waits.WaitCopies) (q q' : scheduler.RunQueues) : Prop where
  endpoints : rawEndpoint I' c' = rawEndpoint I c
  replies : rawReply I' c' = rawReply I c
  waits : rawWait w' wc' = rawWait w wc
  sets : rawSet w' wc' = rawSet w wc
  states : rawState q' = rawState q

section Reads

variable {I I' I₁ : ipc.Ipc} {c c' c₁ : ipc.IpcCopies} {w w' w₁ : waits.Waits}
  {wc wc' wc₁ : waits.WaitCopies} {q q' q₁ : scheduler.RunQueues} {s s₁ s₂ : State}

theorem SameReads.view (h : SameReads I I' c c' w w' wc wc' q q') :
    viewOf I' c' w' wc' q' = viewOf I c w wc q := by
  have h1 : endpointsOf w' wc' = endpointsOf w wc := by
    funext r; simp only [endpointsOf, heldAt, h.sets]
  have h2 : waitView w' wc' = waitView w wc := by funext i; simp only [waitView, h.waits]
  have h3 : runView q' = runView q := by funext i; simp only [runView, h.states]
  simp only [viewOf, h.replies, h1, h2, h3]

theorem SameReads.records (h : SameReads I₁ I' c₁ c' w₁ w' wc₁ wc' q₁ q') :
    RecordsKept I I' c c' w w' wc wc' s s₁ ↔ RecordsKept I I₁ c c₁ w w₁ wc wc₁ s s₁ := by
  simp only [RecordsKept, h.endpoints, h.replies, h.waits]

theorem SameReads.run (h : SameReads I₁ I' c₁ c' w₁ w' wc₁ wc' q₁ q') :
    RunKept q q' s s₁ ↔ RunKept q q₁ s s₁ := by
  simp only [RunKept, h.states]

/-- Beside an empty buffer no copy is read, so any two copies read alike. -/
theorem sameReads_empty (hi : IpcHeld c [] ∧ WaitsHeld wc .empty ∧ RunHeld q .empty)
    (hi' : IpcHeld c' [] ∧ WaitsHeld wc' .empty ∧ RunHeld q' .empty)
    (hs : q'.states = q.states) : SameReads I I c c' w w wc wc' q q' := by
  have h0 : ∀ {p : Nat → Nat} {K : Nat → Krepi.Spec.Objects.Key},
      (∀ i, p i ≠ 0 → K i ∈ []) → ∀ i, p i = 0 :=
    fun h i => Decidable.not_not.1 fun hn => List.not_mem_nil (h i hn)
  obtain ⟨⟨-, -, a1, a2⟩, ⟨-, a3, -⟩, ⟨-, a4⟩⟩ := hi
  obtain ⟨⟨-, -, b1, b2⟩, ⟨-, b3, -⟩, ⟨-, b4⟩⟩ := hi'
  constructor <;> funext i <;>
    simp only [rawEndpoint, rawReply, rawWait, rawSet, rawState, rawAt, h0 a1, h0 b1, h0 a2, h0 b2,
      h0 fun i hi => a3 i (.inl hi), h0 fun i hi => b3 i (.inl hi), h0 fun i hi => a3 i (.inr hi),
      h0 fun i hi => b3 i (.inr hi), h0 a4, h0 b4, hs, ↓reduceIte]

/-! ## What stays over two steps -/

/-- No thread changes the kind of its wait or its state both from `s` to `s₁` and
from `s₁` to `s₂`. Without this a value may come back, and the records with it. -/
def ChangedOnce (s s₁ s₂ : State) : Prop := ∀ i,
  (s₁.waitAt i).kind = (s.waitAt i).kind ∧ (s₁.threadAt i).run = (s.threadAt i).run ∨
    (s₂.waitAt i).kind = (s₁.waitAt i).kind ∧ (s₂.threadAt i).run = (s₁.threadAt i).run

theorem recordsKept_trans (h : RecordsKept I I₁ c c₁ w w₁ wc wc₁ s s₁)
    (h' : RecordsKept I₁ I' c₁ c' w₁ w' wc₁ wc' s₁ s₂) (ht : s₁.caps.objects = s.caps.objects)
    (hs : ChangedOnce s s₁ s₂) : RecordsKept I I' c c' w w' wc wc' s s₂ := by
  have ht : s₁.table = s.table := ht
  intro i
  obtain ⟨h1, h2, h3, h4⟩ := h i
  obtain ⟨k1, k2, k3, k4⟩ := h' i
  simp only [Current, State.threadRef, State.liveThread, endpointRef, ht] at h1 h2 h3 k1 k2 k3 ⊢
  refine ⟨k1.elim (fun e => by rw [e]; exact h1) .inr,
    k2.elim (fun e => by rw [e]; exact h2) .inr, k3.elim (fun ⟨l, e⟩ => ?_) .inr, fun hk => ?_⟩
  · exact h3.imp (fun ⟨_, e'⟩ => ⟨l, by rw [e, e']⟩) fun h => by rw [e]; exact h
  · rcases hs i with ⟨e, -⟩ | ⟨e, -⟩
    · exact (k4 (hk.trans e.symm)).trans (h4 e)
    · exact (k4 e).trans (h4 (e.symm.trans hk))

theorem runKept_trans (h : RunKept q q₁ s s₁) (h' : RunKept q₁ q' s₁ s₂)
    (hs : ChangedOnce s s₁ s₂) : RunKept q q' s s₂ := fun i hk => by
  rcases hs i with ⟨-, e⟩ | ⟨-, e⟩
  · exact (h' i (hk.trans e.symm)).imp (·.trans (h i e).1) (·.trans (h i e).2)
  · have h1 := h i (e.symm.trans hk)
    exact (h' i e).imp (·.trans h1.1) (·.trans h1.2)

end Reads

/-- The code `x`, whose buffer stands for `B`, stands for `s`. -/
structure CodeState.Stands (x : CodeState) (B : WriteSet) (s : State) : Prop where
  parts : Parts x.I x.c x.w x.wc x.q x.l x.t x.ws B s
  party : PartiesStand (rawReply x.I x.c) s
  caps : Caps.StateRepr x.T x.t x.ws B s.caps

/-- The code `x` is between two write sets, and stands for `s`. -/
structure CodeState.RestsAt (x : CodeState) (s : State) : Prop extends x.Stands .empty s where
  rest : AtRest x.c x.wc x.T x.q x.l x.ws

section After

variable {x : CodeState} {B : WriteSet} {s : State} {t' : objects.ObjectTable} {a' : objects.Audit}
  {y' : Slice context.Context}

theorem sameReads_after (h : Parts x.I x.c x.w x.wc x.q x.l x.t x.ws B s) :
    let z := x.after t' a' y'
    SameReads x.I z.I x.c z.c x.w z.w x.wc z.wc x.q z.q :=
  ⟨(raw_ipc_commit x.I h.ipcHeld).1, (raw_ipc_commit x.I h.ipcHeld).2,
    funext (rawWait_commit h.waitsHeld.shaped), funext (rawSet_commit h.waitsHeld.shaped),
    funext (rawState_commit h.runHeld.shaped)⟩

/-- Without copies of the wait sets and of the notifications these stay. -/
theorem sources_after (h1 : x.wc.sets.len.val = 0) (h2 : x.wc.notifications.len.val = 0) :
    let z := x.after t' a' y'
    z.w.sets = x.w.sets ∧ z.w.notifications = x.w.notifications ∧ SourcesKept x.wc z.wc := by
  simp only [CodeState.after, waitsWritten, waitsEmptied, SourcesKept, h1, h2, List.take_zero]
  exact ⟨rfl, rfl,
    congrArg (waits.WaitSetCopies.mk _ _) (UScalar.eq_of_val_eq (i := 0#usize) h1.symm),
    congrArg (waits.NotificationCopies.mk _ _)
      (UScalar.eq_of_val_eq (i := 0#usize) h2.symm)⟩

/-- After a write-back the code stands for the same state, at rest. -/
theorem restsAt_after (h : x.Stands B s) (hm : Committed x B t' a')
    (hF : s.caps.objects.WellFormed) (hW : s.caps.WellFormed) (hC : s.caps.Counted) :
    (x.after t' a' y').RestsAt s := by
  obtain ⟨hr, hp, hc⟩ := h
  have hS := hm.stored hc hF hW hC
  have hR := sameReads_after (t' := t') (a' := a') (y' := y') hr
  have hw := waitsEmptied_rest hr.waitsHeld.shaped
  have hq := runWritten_rest hr.runHeld.shaped
  have hl := stateRepr_table (t' := t') (stateRepr_written hr.ledger.repr) (by
    show (tableOf t').capacity .thread = (tableOf x.t).capacity .thread
    rw [hS.objects_eq, ← hr.objects]
    simp only [ObjectTable.capacity, (props_result_caps B (tableOf x.t)).1])
  refine ⟨⟨⟨⟨writeSetRepr_empty x.ws, empty_wellFormed _⟩, hS.objects_eq,
    ipcEmptied_held hr.ipcHeld _, ⟨hw.1, hw.2 _⟩, ⟨hq.1, hq.2 _⟩,
    fun i hn => absurd (atOf_written hr.ledger.repr.shaped i) hn, ?_, ?_, hr.dispatch,
    ⟨hl, hr.ledger.pools, hr.ledger.loans⟩⟩, ?_, stateRepr_of_stored hS rfl rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · rw [hR.endpoints]; exact hr.endpoints
  · rw [hR.view]; exact hr.threads
  · rw [hR.replies]; exact hp

/-- The code at rest is what a write-back left. -/
theorem CodeState.RestsAt.written (h : x.RestsAt s) : Written x.I x.w x.T x.q x.l x.t s :=
  ⟨x.c, x.wc, x.T, x.q.copies, x.l.copies, x.ws, rfl, h.rest,
    stateRepr_parts.2 ⟨h.parts, h.party⟩, h.caps⟩

end After

/-- Writes to the copies alone leave what the last write-back left. -/
theorem written_frame {I : ipc.Ipc} {w : waits.Waits} {T T' : capabilities.Tables}
    {q q' : scheduler.RunQueues} {l l' : ledger.Ledger} {t : objects.ObjectTable} {s : State}
    (h : Written I w T q l t s) (hf : Frame T T' q q' l l') : Written I w T' q' l' t s := by
  obtain ⟨c₀, wc₀, T₀, cq, cl, ws₀, hT, h⟩ := h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hf
  have hq : ({ q' with copies := cq } : scheduler.RunQueues) = { q with copies := cq } := by
    rw [h1, h2, h3]
  have hl : ({ l' with copies := cl } : ledger.Ledger) = { l with copies := cl } := by
    rw [h4, h5, h6, h7, h8, h9, h10, h11]
  exact ⟨c₀, wc₀, T₀, cq, cl, ws₀, hT.trans h0.symm, by rw [hq, hl]; exact h⟩

/-! ## The contexts of the refused calls -/

section Contexts

variable {s : State} {y y₁ y₂ : Slice context.Context} {done : List (Nat × IpcError)}

theorem contextsAfter_nil : ContextsAfter bounds codes s [] y y := ⟨rfl, fun _ _ h => h⟩

/-- One more refusal, of a thread that was not refused before. -/
theorem contextsAfter_snoc (h : ContextsAfter bounds codes s done y y₁) {r : objects.ObjectRef}
    {e : IpcError} {er : waits.DeliveryError}
    (hw : ResultsWritten bounds codes (some ⟨r, .Refused er, .Six⟩) y₁ y₂)
    (he : e = .staleReference ∧ er = .StaleReference ∨ e = .loanDepth ∧ er = .LoanDepth) {j : Nat}
    (hr : refOf r = s.threadRef j) (hj : r.slot.val = j) (hn : j ∉ done.map (·.1)) :
    ContextsAfter bounds codes s (done ++ [(j, e)]) y y₂ := by
  subst hj
  refine ⟨hw.length.trans h.1, fun j x hx => ?_⟩
  have hj := h.2 j x hx
  rw [List.lookup_append]
  by_cases hd : r.slot.val = j
  · subst hd
    have h0 : done.lookup r.slot.val = none := List.lookup_eq_none_iff.2 fun p hp => by
      rw [bne_iff_ne]; exact fun e => hn (List.mem_map.2 ⟨p, hp, e.symm⟩)
    rw [h0] at hj ⊢
    obtain ⟨x', hx', hy⟩ := hw.own _ x rfl hj
    simp only [Option.none_or, List.lookup_cons_self]
    refine ⟨r, er, _, x', hr, ?_, hx', hy⟩
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [.inl ⟨rfl, rfl, rfl⟩, .inr ⟨rfl, rfl, rfl⟩]
  · rw [List.lookup_cons, beq_eq_false_iff_ne.2 (Ne.symm hd), List.lookup_nil, Option.or_none,
      hw.other j fun d hd' => by cases hd'; exact hd]
    exact hj

end Contexts

/-! ## The loop of a receive -/

/-- A receive on endpoint slot `i` that began with the code `x₀` at the state `s`
has refused the calls `done`, each written back: its code is `x`, at rest and at
the state `u`. -/
structure AfterRefusals (bounds : context.Bounds) (codes : ipc.Codes) (s : State) (i : Nat)
    (x₀ : CodeState) (done : List (Nat × IpcError)) (x : CodeState) (u : State) : Prop extends
    x.RestsAt u where
  calls : Rest s i (done.map (·.1)) u
  records : RecordsKept x₀.I x.I x₀.c x.c x₀.w x.w x₀.wc x.wc s u
  run : RunKept x₀.q x.q s u
  sources : x.w.sets = x₀.w.sets ∧ x.w.notifications = x₀.w.notifications ∧
    SourcesKept x₀.wc x.wc
  fixed : x.q.slice = x₀.q.slice ∧ x.T.slots = x₀.T.slots ∧ x.a = x₀.a
  contexts : ContextsAfter bounds codes s done x₀.y x.y
  first : done = [] → x = x₀

section Loop

variable {s u u' : State} {i : Nat} {x₀ x : CodeState} {done : List (Nat × IpcError)}

theorem afterRefusals_nil (h : x₀.RestsAt s) (hr : Rest s i [] s) :
    AfterRefusals bounds codes s i x₀ [] x₀ s :=
  ⟨h, hr, fun _ => ⟨.inl rfl, .inl rfl, .inl ⟨_, rfl⟩, fun _ => rfl⟩, fun _ _ => ⟨rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, contextsAfter_nil, fun _ => rfl⟩

/-- A step after the refusals that leaves the refused calls alone. -/
theorem changedOnce_of_rest {done : List Nat} (h : Rest s i done u)
    (hd : ∀ j ∈ done, u'.threadAt j = u.threadAt j) : ChangedOnce s u u' := fun j => by
  by_cases hj : j ∈ done
  · exact .inr ⟨congrArg (·.wait.kind) (hd j hj), congrArg (·.run) (hd j hj)⟩
  · exact .inl ⟨congrArg (·.wait.kind) (h.kept j hj), congrArg (·.run) (h.kept j hj)⟩

/-- One more refusal: the end of the first call `j`, as `ending::queued` leaves it
on the copies `c₁`, `wc₁` and `q₁` and in the buffer `ws₁`, written back. -/
theorem AfterRefusals.next (hU : Usize64) (hA : CompletionWriteReturns)
    (hd : BoundsWellFormed bounds) (hF : s.caps.objects.WellFormed) (hW : s.caps.WellFormed)
    (hC : s.caps.Counted) (h : AfterRefusals bounds codes s i x₀ done x u) {j : Nat}
    (hf : (u.endpointAt i).first = some j) {e : IpcError} {er : waits.DeliveryError}
    (he : e = .staleReference ∧ er = .StaleReference ∨ e = .loanDepth ∧ er = .LoanDepth)
    (hu : u' = u.endQueued j (some (.status (.refused e))) none true)
    {c₁ : ipc.IpcCopies} {wc₁ : waits.WaitCopies} {q₁ : scheduler.RunQueues}
    {ws₁ : objects.WriteSet} {B : WriteSet}
    (hP : Parts x.I c₁ x.w wc₁ q₁ x.l x.t ws₁ B u') (hR : PartiesStand (rawReply x.I c₁) u')
    (hK : Caps.StateRepr x.T x.t ws₁ B u.caps)
    (hm : RecordsKept x.I x.I x.c c₁ x.w x.w x.wc wc₁ u u' ∧ RunKept x.q q₁ u u')
    (hs : SourcesKept x.wc wc₁) (hq : q₁.slice = x.q.slice) {r : objects.ObjectRef}
    (ho : wc₁.completion = some ⟨r, .Refused er, .Six⟩) (hr : refOf r = u.threadRef j)
    (hj : r.slot.val = j) :
    ipc.transaction.write_back x.I c₁ x.w wc₁ x.T q₁ x.l x.t ws₁ x.a x.y bounds codes
        objects.FaultPoint.NONE ⦃ r I' c' w' wc' T' q' l' t' back ws' a' y' =>
      r = .Ok () ∧ InPlace x.t back ∧ AfterRefusals bounds codes s i x₀ (done ++ [(j, e)])
        ⟨I', c', w', wc', T', q', l', t', ws', a', y'⟩ u' ⦄ := by
  obtain ⟨_, hl, -⟩ := queue_head h.calls.ok hf
  have hjq : j ∈ u.queue i := by rw [hl]; exact List.mem_cons_self
  obtain ⟨hsr, hlt⟩ := queue_mem h.calls.ok hjq
  have hcu := (PropStepLemmas.endQueued_frame u j (some (.status (.refused e))) none true).1
  have hn := (rest_step h.calls hf (some (.status (.refused e)))).1
  have hone := changedOnce_of_rest (u' := u') h.calls fun k hk => by
    have hkq := fun hm => h.calls.distinct.2 k hm hk
    rw [hu, endQueued_threadAt hlt, ite_eq_right (show k ≠ j from fun e => hkq (e ▸ hjq)), hsr,
      unlinkQueue_other h.calls.ok hjq hkq]
  rw [← hu] at hcu hn
  have hcs := hcu.trans h.calls.caps
  let x₁ : CodeState := ⟨x.I, c₁, x.w, wc₁, x.T, q₁, x.l, x.t, ws₁, x.a, x.y⟩
  obtain ⟨⟨_, I', c', w', wc', T', q', l', t', b, ws', a', y'⟩, hv, rfl, hback, hx, hc, hy⟩ :=
    spec_iff.1 (write_back_spec (codes := codes) x₁ hU hA hd hP.buffered
      (by rw [WriteSet.Fits, hP.objects, hcs]; exact hF)
      (show objects.FaultPoint.NONE.armed = false by unfold objects.FaultPoint.NONE; rfl))
  refine spec_of_eq hv ⟨rfl, hback, ?_⟩
  rw [hx]
  have hA := sameReads_after (x := x₁) (t' := t') (a' := a') (y' := y') hP
  obtain ⟨k1, k2, k3, k4⟩ := sources_after (x := x₁) (t' := t') (a' := a') (y' := y')
    (hs.1 ▸ h.rest.2.2.2.2.1) (hs.2 ▸ h.rest.2.2.2.2.2.1)
  exact
    { toRestsAt := restsAt_after ⟨hP, hR, hcu ▸ hK⟩ hc (hcs ▸ hF) (hcs ▸ hW)
        (hcs ▸ hC)
      calls := by rw [List.map_append]; exact hn
      records := recordsKept_trans h.records (hA.records.2 hm.1)
        (congrArg (·.objects) h.calls.caps) hone
      run := runKept_trans h.run (hA.run.2 hm.2) hone
      sources := ⟨k1.trans h.sources.1, k2.trans h.sources.2.1,
        k3.trans (hs.1.trans h.sources.2.2.1), k4.trans (hs.2.trans h.sources.2.2.2)⟩
      fixed := ⟨hq.trans h.fixed.1, h.fixed.2.1,
        (hc.audit hK.buffer_shaped
          (hK.objects_eq.trans h.caps.objects_eq.symm)).trans h.fixed.2.2⟩
      contexts := contextsAfter_snoc h.contexts (ho ▸ hy) he
        (hr.trans (by simp only [State.threadRef, State.table, h.calls.caps])) hj
        (h.calls.distinct.2 j hjq)
      first := fun h => absurd h (by simp) }

/-- The tables alone, read under the copies of the call, which are empty. -/
theorem AfterRefusals.tables (h : AfterRefusals bounds codes s i x₀ done x u)
    (h₀ : x₀.RestsAt s) : RecordsKept x₀.I x.I x₀.c x₀.c x₀.w x.w x₀.wc x₀.wc s u ∧
      RunKept x₀.q { x.q with copies := x₀.q.copies } s u := by
  have hR := sameReads_empty (I := x.I) (w := x.w) (q' := { x.q with copies := x₀.q.copies })
    ⟨h.parts.ipcHeld, h.parts.waitsHeld, h.parts.runHeld⟩
    ⟨h₀.parts.ipcHeld, h₀.parts.waitsHeld, h₀.parts.runHeld.1, h₀.parts.runHeld.2⟩ rfl
  exact ⟨hR.records.2 h.records, hR.run.2 h.run⟩

end Loop

end Krepi.Proofs.Ipc.Refinement.EntryLemmas
