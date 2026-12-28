module

public import Krepi.Proofs.Ipc.Refinement.WriteBackLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Objects.WriteSetLemmas

/-!
# IPC: the discard of a write set

What the functions that discard a write set return, each as one equation
`f a = ok v` for all arguments: the buffer and the changed counts
(`write_set_discard_eq`, `drop_counts_eq`), the scheduling states
(`run_queues_discard_eq`), the ledger (`ledger_discard_eq`) with the loop over its
copies (`ledger_forget_loop_eq`, from any place), and all of them with the copies of
the waits and of `ipc` (`transaction_discard_eq`). The tables stay as they are and the
copies are dropped, `dropped`: if the copies stood for any state, the code is then at
rest for the state that the last write-back left (`dropped_rests`).
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open KrepiGen.Ipc
open Krepi.Spec.Ipc
open Krepi.Spec.Objects (WriteSet)
open Krepi.Statements.Ipc
open Krepi.Proofs.Objects (empty_wellFormed)
open Krepi.Proofs.Ipc.Refinement.CapsLemmas Krepi.Proofs.Ipc.Refinement.CopiesLemmas
open Krepi.Proofs.Ipc.Refinement.EntryLemmas Krepi.Proofs.Ipc.Refinement.LedgerLemmas
open Krepi.Proofs.Ipc.Refinement.ObjectsLemmas Krepi.Proofs.Ipc.Refinement.RelationLemmas

namespace Krepi.Proofs.Ipc.Refinement.DiscardLemmas

/-! ## The buffer, the counts and the scheduling states -/

theorem write_set_discard_eq (ws : objects.WriteSet) :
    objects.write_set.WriteSet.discard ws = ok { ws with len := 0#usize } := rfl

theorem drop_counts_eq (T : capabilities.Tables) : capabilities.Tables.drop_counts T =
    ok { T with changes := { T.changes with len := 0#usize } } := rfl

/-- The run queues without copies, the record of the copies that of the tables. -/
def runDropped (q : scheduler.RunQueues) : scheduler.RunQueues :=
  runEmptied { q with copies := { q.copies with record := q.record } } false

theorem run_copies_discard_eq (q : scheduler.RunQueues) :
    scheduler.copies.discard q = ok (runDropped q) := run_empty_eq _ false

theorem run_queues_discard_eq (q : scheduler.RunQueues) :
    scheduler.RunQueues.discard q = ok (runDropped q) := run_empty_eq _ false

/-! ## The ledger -/

/-- The loop of `forget` from the place `i`: the index forgets the copies from there on. -/
theorem ledger_forget_loop_eq (l : ledger.Ledger) (i : Usize) :
    ledger.copies.forget_loop l i = ok (l.epoch, l.period, l.caps, l.margin, l.classes,
      l.unallocated, l.root, l.records, l.copies.classes, l.copies.unallocated, l.copies.root,
      zeroed l.copies.at ((l.copies.slots.val.take l.copies.len.val).drop i.val),
      l.copies.slots, l.copies.records, l.copies.len) := by
  have hs : l.copies.slots.val.length = 64 := l.copies.slots.property
  unfold ledger.copies.forget_loop
  rw [loop]
  by_cases h : i < l.copies.len ∧ i < 64#usize
  · obtain ⟨h1, h2⟩ := h
    have v1 : i.val < l.copies.len.val := h1
    have v2 : i.val < 64 := h2
    have hv := place_val (k := i.val + 1) (by omega)
    have hb : ledger.copies.forget_loop.body l i = ok (.cont ({ l with copies := { l.copies with
        «at» := l.copies.at.set (ix (l.copies.slots.val.getD i.val 0#u32)) 0#u8 } },
          scalarOf .Usize (i.val + 1))) := by
      simp only [ledger.copies.forget_loop.body, h1, h2, ledger_stage_eq, records_eq, ↓reduceIte,
        read_getD _ h2 0#u32, lift, bind_ok, update_guard, next_eq h2]
    refine bind_of_eq hb ((ledger_forget_loop_eq _ _).trans ?_)
    have hi : i.val < (l.copies.slots.val.take l.copies.len.val).length := by
      rw [List.length_take]; omega
    rw [hv, List.drop_eq_getElem_cons hi, List.getElem_take,
      List.getD_eq_getElem _ _ (by omega)]
    rfl
  · have hd : (l.copies.slots.val.take l.copies.len.val).drop i.val = [] := by
      refine List.drop_eq_nil_of_le ?_
      rw [List.length_take]
      have h : ¬(i.val < l.copies.len.val ∧ i.val < 64) := h
      omega
    rw [hd, show zeroed l.copies.at [] = l.copies.at from rfl]
    refine bind_of_eq (a := .done _) (by
      unfold ledger.copies.forget_loop.body
      dsimp only
      by_cases h1 : i < l.copies.len
      · rw [ite_eq_left h1, ledger_stage_eq, ite_eq_right fun h2 => h ⟨h1, h2⟩]
      · rw [ite_eq_right h1]) rfl
termination_by 64 - i.val
decreasing_by rw [hv]; omega

theorem ledger_forget_eq (l : ledger.Ledger) : ledger.copies.forget l = ok { l with
    copies := { l.copies with
      «at» := zeroed l.copies.at (l.copies.slots.val.take l.copies.len.val) } } :=
  bind_of_eq (ledger_forget_loop_eq l 0#usize) rfl

/-- The ledger without copies of records, its other copies those of the tables. -/
def ledgerDropped (l : ledger.Ledger) : ledger.Ledger :=
  { l with copies := { l.copies with
      classes := l.classes, unallocated := l.unallocated, root := l.root
      «at» := zeroed l.copies.at (l.copies.slots.val.take l.copies.len.val), len := 0#usize } }

theorem ledger_copies_discard_eq (l : ledger.Ledger) :
    ledger.copies.discard l = ok (ledgerDropped l) := bind_of_eq (ledger_forget_eq _) rfl

theorem ledger_discard_eq (l : ledger.Ledger) : ledger.Ledger.discard l = ok (ledgerDropped l) :=
  ledger_copies_discard_eq l

/-! ## The whole write set -/

/-- `ipc::transaction::discard`: every copy and the buffer are discarded. -/
theorem transaction_discard_eq (c : ipc.IpcCopies) (wc : waits.WaitCopies)
    (T : capabilities.Tables) (q : scheduler.RunQueues) (l : ledger.Ledger)
    (ws : objects.WriteSet) : ipc.transaction.discard c wc T q l ws =
      ok (ipcEmptied c, waitsEmptied wc, { T with changes := { T.changes with len := 0#usize } },
        runDropped q, ledgerDropped l, { ws with len := 0#usize }) := by
  simp only [ipc.transaction.discard, write_set_discard_eq, drop_counts_eq, ledger_discard_eq,
    run_queues_discard_eq, ipc_discard_eq, waits_discard_eq, bind_ok]

/-- The code after the discard of its write set. -/
def dropped (x : CodeState) : CodeState :=
  { x with
    c := ipcEmptied x.c
    wc := waitsEmptied x.wc
    T := { x.T with changes := { x.T.changes with len := 0#usize } }
    q := runDropped x.q
    l := ledgerDropped x.l
    ws := { x.ws with len := 0#usize } }

/-- Whatever state the copies stood for, after the discard the code rests at the state
that the last write-back left. -/
theorem dropped_rests {x : CodeState} {B : WriteSet} {s s₀ : State} (h : x.Stands B s)
    (hW : Written x.I x.w x.T x.q x.l x.t s₀) : (dropped x).RestsAt s₀ ∧
      Frame x.T (dropped x).T x.q (dropped x).q x.l (dropped x).l := by
  obtain ⟨c₀, wc₀, T₀, cq, cl, ws₀, hT, hA, hS, hC⟩ := hW
  obtain ⟨-, -, -, -, -, -, -, -, -, -, a1, -, a2, a3, a4⟩ := hA
  dsimp only at a1 a2 a3 a4
  obtain ⟨hr, hp⟩ := stateRepr_parts.1 hS
  have hq0 := zeroed_rest h.parts.runHeld.shaped x.q.copies.slots.property
  have hl0 : ∀ i, Ledger.atOf (ledgerDropped x.l).copies i = 0 :=
    zeroed_rest h.parts.ledger.repr.shaped x.l.copies.slots.property
  have hw := waitsEmptied_rest h.parts.waitsHeld.shaped
  have hq : RunHeld (runDropped x.q) .empty :=
    ⟨rest_shaped hq0 _, fun i hi => absurd (hq0 i) hi⟩
  have hc := ipcEmptied_held h.parts.ipcHeld []
  have hR := sameReads_empty (I := x.I) (w := x.w) (q' := runDropped x.q)
    ⟨hr.ipcHeld, hr.waitsHeld, hr.runHeld⟩ ⟨hc, ⟨hw.1, hw.2 _⟩, hq⟩ rfl
  have hl : Ledger.StateRepr (ledgerDropped x.l) x.t
      { s₀.ledger.state with table := Objects.tableOf x.t } :=
    { hr.ledger.repr with
      ledger_eq := by
        rw [← hr.ledger.repr.ledger_eq]
        simp only [Ledger.ledgerOf, ledgerDropped, a2, a3, a4]
      record_eq := fun i => by
        have h0 : Ledger.atOf cl i = 0 :=
          Decidable.not_not.1 fun hn => List.not_mem_nil (hr.ledgerHeld i hn)
        rw [← hr.ledger.repr.record_eq i, Ledger.readRecord, Ledger.readRecord, hl0, h0]; rfl
      shaped := rest_shaped hl0 _ }
  refine ⟨⟨⟨⟨⟨writeSetRepr_empty x.ws, empty_wellFormed _⟩, hr.objects, hc, ⟨hw.1, hw.2 _⟩, hq,
    fun i hn => absurd (hl0 i) hn, ?_, ?_, ?_, ⟨hl, hr.ledger.pools, hr.ledger.loans⟩⟩, ?_, ?_⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · exact hR.endpoints ▸ hr.endpoints
  · exact hR.view ▸ hr.threads
  · have hd := hr.dispatch
    rw [show cq.record = x.q.record from a1] at hd; exact hd
  · exact hR.replies ▸ hp
  · have hs := stored_of_empty hC
    exact stateRepr_of_stored { hs with slots_eq := hT ▸ hs.slots_eq } rfl rfl

end Krepi.Proofs.Ipc.Refinement.DiscardLemmas
