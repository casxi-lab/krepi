module

public import Krepi.Proofs.Ipc.Refinement.ChecksLemmas
public import Krepi.Proofs.Ipc.Refinement.IpcCopiesLemmas
public import Krepi.Statements.Ipc.Premises
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Ipc.Refinement.ConclusionLemmas
import Krepi.Proofs.Ipc.Refinement.StandsLemmas
import Krepi.Proofs.Ipc.Refinement.WaitCopiesLemmas
import Krepi.Proofs.Objects.PropertiesLemmas

/-!
# IPC: the walk of the call graph

What `edge`, `reaches` and `check` return, by the records that the code reads:
`edgeFor`, the bound thread of the endpoint of a live call, and `walkFor`, the
walk along these edges. Where the records stand for those of a state they are its
`edge?` and `reaches` (`edgeFor_live`, `walkFor_eq`), so the check of the code is
`State.checkCycle` (`check_checkCycle`): a live call has a wait with the
reference of its endpoint, and that endpoint is live. The number of steps is the
capacity of the thread pool, which its counts add up to
(`thread_capacity_spec`); the loop over a queue in `receive` has the same bound.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Ipc
open Krepi.Spec.Ipc
open Krepi.Statements.Ipc
open Krepi.Statements.Ipc.Objects (refOf tableOf)
open Krepi.Proofs.Objects (props_countsAddUp)
open Krepi.Proofs.Objects.Refinement (spec_iff)
open Krepi.Proofs.Ipc.Refinement.CopiesLemmas (bind_of_eq waiting_eq)
open Krepi.Proofs.Ipc.Refinement.ObjectsLemmas (countsIn countsOf_countsIn counts_eq resolve_spec)
open Krepi.Proofs.Ipc.Refinement.RelationLemmas

namespace Krepi.Proofs.Ipc.Refinement.EntryLemmas

/-! ## The capacity of the thread pool -/

/-- The counts of the thread pool of a well-formed table, which `counts_eq` reads,
add up to its capacity. -/
theorem thread_capacity_spec {t : objects.ObjectTable} (h : (tableOf t).WellFormed) :
    ipc.walk.capacity (countsIn t .Thread) ⦃ n => n.val = (tableOf t).capacity .thread ⦄ := by
  have hs := props_countsAddUp (tableOf t) h .thread (by decide)
  rw [← show _ = (tableOf t).counts .thread from countsOf_countsIn t .Thread] at hs
  have hb : (tableOf t).capacity .thread < 2 ^ 64 :=
    Nat.lt_trans (UInt32.toNat_lt _) (by decide)
  obtain ⟨n, hn, hv⟩ := spec_iff.1 (capacity_spec _ (Nat.lt_of_le_of_lt (Nat.le_of_eq hs) hb))
  exact spec_iff.2 ⟨n, hn, hv.trans hs⟩

/-! ## The functions on the records of the code -/

section Records

variable (I : ipc.Ipc) (c : ipc.IpcCopies) (w : waits.Waits) (wc : waits.WaitCopies)
  (t : objects.ObjectTable)

/-- The bound thread of the endpoint of the live call of `r`, by the records that the
code reads. A live call whose wait has no source has no edge. -/
def edgeFor (r : objects.ObjectRef) : Option objects.ObjectRef :=
  match (replyFor I c r).call with
  | .None => none
  | _ => (waitFor w wc r).source.map fun e => (endpointFor I c e).bound

/-- Whether the walk along these edges from `r` reaches `caller` within `n` steps, each
from a live thread. -/
def walkFor (caller : objects.ObjectRef) : Nat → objects.ObjectRef → Bool
  | 0, _ => false
  | n + 1, r => isOk ((tableOf t).resolve (refOf r) .thread) &&
      (edgeFor I c w wc r).any fun b => decide (refOf b = refOf caller) || walkFor caller n b

variable {I c w wc t} {K : List Krepi.Spec.Objects.Key} (hi : IpcHeld c K) (hw : WaitsShaped wc)
include hi hw

theorem edge_eq (r : objects.ObjectRef) :
    ipc.walk.edge I c w wc r = ok (edgeFor I c w wc r) := by
  unfold ipc.walk.edge edgeFor
  rw [reply_of_eq hi.replies, bind_ok, waiting_eq hw.1]
  cases (replyFor I c r).call <;> cases (waitFor w wc r).source <;>
    simp only [bind_ok, endpoint_of_eq hi.endpoints, Option.map]

/-- The loop with `n` steps left. The test of `steps` keeps their sum in range. -/
theorem reaches_loop_eq (caller : objects.ObjectRef) (threads : U64) (n : Nat) :
    ∀ (r : objects.ObjectRef) (steps : U64), threads.val - steps.val = n →
      ipc.walk.reaches_loop I c w wc t.capacities t.first t.processes t.threads t.endpoints
        t.notifications t.device_grants t.capability_tables t.directory t.counts t.kernel caller
        threads r steps = ok (walkFor I c w wc t caller n r) := by
  induction n with
  | zero =>
    intro r steps hn
    have hlt : ¬steps < threads := Nat.not_lt.2 (Nat.le_of_sub_eq_zero hn)
    unfold ipc.walk.reaches_loop
    rw [loop]
    simp only [ipc.walk.reaches_loop.body, hlt, ↓reduceIte, bind_ok, walkFor]
  | succ n ih =>
    intro r steps hn
    have hlt : steps < threads := show steps.val < threads.val by omega
    obtain ⟨x, hx, hR⟩ := spec_iff.1 (resolve_spec t r .Thread)
    have hl : ipc.walk.is_live x = ok (isOk ((tableOf t).resolve (refOf r) .thread)) :=
      is_live_eq hR
    obtain ⟨m, hm, hv⟩ := spec_iff.1 (U64.add_spec (x := steps) (y := 1#u64) (by scalar_tac))
    have hv : m.val = steps.val + 1 := hv
    have hb : ipc.walk.reaches_loop.body I c w wc t.capacities t.first t.processes t.threads
        t.endpoints t.notifications t.device_grants t.capability_tables t.directory t.counts
        t.kernel caller threads r steps = ok (if isOk ((tableOf t).resolve (refOf r) .thread) then
          (edgeFor I c w wc r).elim (.done false) fun b =>
            if refOf b = refOf caller then .done true else .cont (b, m)
        else .done false) := by
      simp only [ipc.walk.reaches_loop.body, hlt, ↓reduceIte]
      rw [show objects.table.ObjectTable.resolve _ r .Thread = ok x from hx]
      simp only [bind_ok, hl, edge_eq hi hw, same_eq, hm]
      cases isOk ((tableOf t).resolve (refOf r) .thread) <;> cases edgeFor I c w wc r <;>
        try rfl
      rename_i b
      by_cases h : refOf b = refOf caller <;>
        simp only [h, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, Option.elim]
    unfold ipc.walk.reaches_loop at ih ⊢
    rw [loop]
    refine bind_of_eq hb ?_
    rw [walkFor]
    cases isOk ((tableOf t).resolve (refOf r) .thread) <;> cases edgeFor I c w wc r <;> try rfl
    rename_i b
    by_cases h : refOf b = refOf caller <;>
      simp only [h, decide_true, decide_false, ↓reduceIte, Option.elim, Option.any_some,
        Bool.true_or, Bool.false_or, Bool.true_and]
    exact ih b m (by omega)

/-- `reaches`: the walk of at most one step less than the pool has slots. -/
theorem reaches_spec (h : (tableOf t).WellFormed) (caller bound : objects.ObjectRef) :
    ipc.walk.reaches I c w wc t caller bound ⦃ b t' back => TableKept t t' back ∧
      b = walkFor I c w wc t caller ((tableOf t).capacity .thread - 1) bound ⦄ := by
  obtain ⟨n, hn, hv⟩ := spec_iff.1 (thread_capacity_spec h)
  unfold ipc.walk.reaches
  simp only [counts_eq, bind_ok, hn, reaches_loop_eq hi hw caller n _ bound 1#u64 rfl, spec_ok]
  exact ⟨tableKept_refl t, by rw [hv]; rfl⟩

/-- `check`: a call to oneself, then a walk that reaches the caller. -/
theorem walk_check_spec (h : (tableOf t).WellFormed) (caller bound : objects.ObjectRef) :
    ipc.walk.check I c w wc t caller bound ⦃ r t' back => TableKept t t' back ∧
      r = if refOf bound = refOf caller then .Err .SelfCall
        else if walkFor I c w wc t caller ((tableOf t).capacity .thread - 1) bound = true then
          .Err .Cycle
        else .Ok () ⦄ := by
  unfold ipc.walk.check
  by_cases hs : refOf bound = refOf caller
  · simp only [same_eq, hs, decide_true, ↓reduceIte, bind_ok, spec_ok]
    exact ⟨tableKept_refl t, rfl⟩
  · obtain ⟨⟨b, t', back⟩, hr, hk⟩ := spec_iff.1 (reaches_spec hi hw h caller bound)
    obtain ⟨hk, hb⟩ : TableKept t t' back ∧ b = _ := hk
    simp only [same_eq, hs, decide_false, Bool.false_eq_true, ↓reduceIte, bind_ok]
    cases b <;> exact spec_iff.2 ⟨_, bind_of_eq hr rfl, tableKept_wrap hk,
      congrArg (fun b : Bool => if b = true then _ else _) hb⟩

end Records

/-! ## The walk of the specification -/

section Walk

variable {I : ipc.Ipc} {c : ipc.IpcCopies} {w : waits.Waits} {wc : waits.WaitCopies}
  {q : scheduler.RunQueues} {t : objects.ObjectTable} {s : State}
  (ht : ThreadsStand (viewOf I c w wc q) s) (he : EndpointsStand (rawEndpoint I c) s)
  (hc : s.CallsWait) (hs : SourcesCurrent s)
include ht he hc hs

/-- The edge that the code reads for a live thread. -/
theorem edgeFor_live {r : objects.ObjectRef} (hl : s.liveThread (refOf r) = true) :
    (edgeFor I c w wc r).map refOf = s.edge? r.slot.val := by
  have hr := ht.at_ref hl
  have hx := congrArg ReplyRecord.call hr.replyFor.2
  have hx : callOf (replyFor I c r).call = (s.replyAt r.slot.val).call := hx.trans (clear_call _)
  unfold edgeFor State.edge? State.callEndpoint?
  by_cases hn : (replyFor I c r).call = .None
  · rw [hn] at hx ⊢
    rw [← hx]; rfl
  have hn' : (s.replyAt r.slot.val).call ≠ .none := by
    rw [← hx]; cases h : (replyFor I c r).call <;> first | exact absurd h hn | nofun
  have hi := (liveThread_reads hl).2.2.1
  have hk : (s.waitAt r.slot.val).kind = .call := (hc _ hi).1.1 hn'
  obtain ⟨-, ho, -⟩ := hr.waiting fun h => by cases hk.symm.trans h
  have hw : waitFor w wc r = (rawWait w wc r.slot.val).wait := ite_eq_left ho
  obtain ⟨e, hsome⟩ : ∃ e, (waitFor w wc r).source = some e := by
    rw [hw]; exact Option.isSome_iff_exists.1 (hr.record (.inl hk)).1
  have hsrc := hr.waitFor.2.1
  rw [hsome] at hsrc
  have hsrc : refOf e = (s.waitAt r.slot.val).source := hsrc
  have hb := (he.endpointFor (hsrc ▸ hs _ hi (.inl hk))).2
  have hb : refOf (endpointFor I c e).bound = (s.endpointAt e.slot.val).bound :=
    congrArg Endpoint.bound hb
  have hb' : e.slot.val = (s.waitAt r.slot.val).source.slot.toNat := by
    rw [← hsrc]; exact (ObjectsLemmas.refOf_slot_toNat e).symm
  have hq : ((s.replyAt r.slot.val).call == .none) = false := beq_eq_false_iff_ne.2 hn'
  rw [hsome, hq, ← hb']
  cases h : (replyFor I c r).call
  · exact absurd h hn
  all_goals exact congrArg some hb

/-- The walk of the code is that of the specification. -/
theorem walkFor_eq (hT : tableOf t = s.table) (caller : objects.ObjectRef) (n : Nat) :
    ∀ r, walkFor I c w wc t caller n r = s.reaches (refOf caller) n (refOf r) := by
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih =>
    intro r
    have hl : isOk ((tableOf t).resolve (refOf r) .thread) = s.liveThread (refOf r) := by
      rw [hT]; unfold State.liveThread isOk; cases s.table.resolve (refOf r) .thread <;> rfl
    simp only [walkFor, State.reaches, State.walkStep, hl]
    cases h : s.liveThread (refOf r); · rfl
    rw [ObjectsLemmas.refOf_slot_toNat, ← edgeFor_live ht he hc hs h]
    cases edgeFor I c w wc r with
    | none => rfl
    | some b =>
      simp only [Option.any_some, Bool.true_and, ↓reduceIte, Option.map_some, ih,
        beq_eq_decide]

/-- `check` is the check of `call` for a cycle. -/
theorem check_checkCycle {K : List Krepi.Spec.Objects.Key} (hi : IpcHeld c K)
    (hw : WaitsShaped wc) (hT : tableOf t = s.table) (h : s.table.WellFormed)
    (caller bound : objects.ObjectRef) :
    ipc.walk.check I c w wc t caller bound ⦃ r t' back => TableKept t t' back ∧
      Meets (fun _ _ => True) r (s.checkCycle (refOf caller) (refOf bound)) ⦄ := by
  obtain ⟨⟨r, t', back⟩, hr, hk⟩ := spec_iff.1 (walk_check_spec hi hw (hT ▸ h) caller bound)
  obtain ⟨hk, hv⟩ : TableKept t t' back ∧ r = _ := hk
  refine spec_iff.2 ⟨_, hr, hk, ?_⟩
  rw [walkFor_eq ht he hc hs hT, hT] at hv
  subst hv
  unfold State.checkCycle State.walkBound State.threadCapacity
  simp only [beq_iff_eq]
  split; · exact rfl
  split <;> first | exact rfl | trivial

end Walk

end Krepi.Proofs.Ipc.Refinement.EntryLemmas
