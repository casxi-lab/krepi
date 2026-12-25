module

public import Krepi.Proofs.Ipc.Refinement.IpcCopiesLemmas
public import Krepi.Proofs.Ipc.Refinement.PartsLemmas
public import Krepi.Proofs.Ipc.Refinement.WaitStepLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Ipc.Refinement.ConclusionLemmas
import Krepi.Proofs.Ipc.Refinement.GrowthLemmas
import Krepi.Proofs.Ipc.Refinement.LedgerPartLemmas
import Krepi.Proofs.Ipc.Refinement.ViewSpecLemmas

/-!
# IPC: the block of a receive

`ipc.waiting.block_receive`. `block_receive_eq` gives it on every path by the two
stagings, the two writes and `suspend`, whose error it carries. `block_receive_spec`
is the path that a receive takes, against `State.blockReceive`: the relation after,
the exact keys and what stays. The step shows what the reply record says of the
receiver itself: the entry that the lookup found is one of the process of the
receiver.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Ipc
open Krepi.Spec.Ipc
open Krepi.Spec.Objects (WriteSet)
open Krepi.Statements Krepi.Statements.Ipc
open Krepi.Statements.Ipc.Objects (refOf tableOf)
open Krepi.Proofs.Objects.Refinement (spec_iff spec_of_eq word32_toNat)
open Krepi.Proofs.Ipc.Refinement.RelationLemmas
open Krepi.Proofs.Ipc.Refinement.SpecLemmas (LiveAt chargedState block_fwd blockReceive_view)

namespace Krepi.Proofs.Ipc.Refinement.EntryLemmas

variable {I : ipc.Ipc} {c : ipc.IpcCopies} {w : waits.Waits} {wc : waits.WaitCopies}
  {q : scheduler.RunQueues} {l : ledger.Ledger} {t : objects.ObjectTable} {ws : objects.WriteSet}
  {B : WriteSet} {s : State} {rc : ipc.Receiver} {found : capabilities.Found} {dl now : U64}

/-- `block_receive` on every path: the two keys staged, whether the buffer takes them or
not, the two records written, and what `suspend` gives, with its error. -/
theorem block_receive_eq (he : ShapedPlaces c.endpoint_places) (hr : ShapedPlaces c.reply_places)
    (rc : ipc.Receiver) (found : capabilities.Found) (dl now : U64) :
    ipc.waiting.block_receive I c w wc q l t ws rc found dl now = (do
      let (_, ws₁) ← objects.write_set.WriteSet.stage ws t (.Slot .Thread rc.party.thread.slot)
      let (_, ws₂) ← objects.write_set.WriteSet.stage ws₁ t (.Slot .Endpoint found.object.slot)
      let c₁ ← ipc.copies.set_endpoint c
        { endpointFor I c found.object with receiver := some rc.party.thread.slot }
      let c₂ ← ipc.copies.set_reply c₁ { replyFor I c rc.party.thread with receive := some rc }
      let (r, wc', q', l', t', b, ws') ← ipc.waiting.suspend w wc q l t ws₂ rc.party.thread
        .Receive found.object found.entry none dl now
      ok (mapResult (fun _ => .Blocked) id r, c₂, wc', q', l', t', reborrow t b, ws')) := by
  have h1 : ∀ (P : Prop) [Decidable P] (e : ipc.Endpoint), ipc.copies.reply_of I
      (if P then withEndpoint c e else c) rc.party.thread = ok (replyFor I c rc.party.thread) := by
    intro P _ e
    split
    · exact reply_of_eq (c := withEndpoint c e) hr _
    · exact reply_of_eq hr _
  unfold ipc.waiting.block_receive
  simp only [thread_key_eq, endpoint_key_eq, endpoint_of_eq he, set_endpoint_eq he, h1, bind_ok]
  congr 1; funext ⟨_, ws₁⟩; simp only [uncurry_apply_pair]
  congr 1; funext ⟨_, ws₂⟩; simp only [uncurry_apply_pair]
  congr 1; funext c₂
  congr 1; funext ⟨r, wc', q', l', t', b, ws'⟩
  cases r <;> simp only [uncurry_apply_pair, ObjectsLemmas.branch_ok, ObjectsLemmas.branch_err,
    ObjectsLemmas.from_residual_err, bind_ok] <;> rfl

/-- The block of the current thread at an endpoint succeeds. -/
private theorem blockReceive_fwd {d : Dispatch} {p : Party}
    (hp : ThreadPoolsAgree s.ledger.state.table s.caps.objects) (hd : s.dispatch = some d)
    (hk : p.thread.slot.toNat = d.thread) (ht : LiveAt s d.thread) (ho : DispatchOwnerLive s)
    (f : Krepi.Spec.Capabilities.Found) (dl now : UInt64) (sl : UInt64 × UInt64) :
    ∃ s', s.blockReceive p f dl sl now = .ok (s', .blocked) ∧
      s'.ledger = (chargedState s d now).ledger ∧
      s'.endpoints.length = s.endpoints.length ∧ s'.threads.length = s.threads.length := by
  unfold State.blockReceive
  dsimp only
  rw [hk, block_fwd (d := d)]
  exacts [⟨_, rfl, rfl, List.length_set ..,
    (List.length_set ..).trans ((List.length_set ..).trans (List.length_set ..))⟩, hp, hd, ht, ho]

/-- `block_receive` of the running thread, whose deadline has not passed, at a live endpoint,
with an entry of its process: `State.blockReceive`, which succeeds. -/
theorem block_receive_spec (hU : Usize64) (hW : WaitsBegin) (hS : SchedulerBlock)
    (h : Parts I c w wc q l t ws B s) (hP : PartiesStand (rawReply I c) s)
    (hT : SameLive t s .thread) (hO : DispatchOwnerLive s) (hN : Times s now.val)
    (hr : Runs s (partyOf rc.party)) (hp : NoPause s rc.party.thread.slot.val)
    (hep : isOk (s.table.resolve (refOf found.object) .endpoint) = true)
    (h1 : (Caps.foundOf found).entry.process = (partyOf rc.party).process.slot)
    (h2 : (Caps.foundOf found).entry.epoch = (partyOf rc.party).process.generation)
    (hg : (s.waitAt rc.party.thread.slot.val).generation.toNat < 2 ^ 64 - 1)
    (hdl : dl.val = 0 ∨ now.val < dl.val)
    (hR : Room B (blockKeys s rc.party.thread.slot.val found.object.slot.val [])
      (if dl.val = 0 then 0 else 2)) :
    ipc.waiting.block_receive I c w wc q l t ws rc found dl now ⦃ r c' wc' q' l' t' back ws' =>
      r = .Ok .Blocked ∧ TableKept t t' back ∧ ∃ (s' : State) (B' : WriteSet),
        s.blockReceive (partyOf rc.party) (Caps.foundOf found) (word64 dl)
          (word64 rc.reply, word64 rc.transfer) (word64 now) = .ok (s', .blocked) ∧
        Staging t ws ws' B B' (blockKeys s rc.party.thread.slot.val found.object.slot.val
          (deadlineKeys (rawWait w wc' rc.party.thread.slot.val).wait)) ∧
        Parts I c' w wc' q' l' t ws' B' s' ∧ PartiesStand (rawReply I c') s' ∧
        s'.caps = s.caps ∧ wc'.completion = wc.completion ∧ SourcesKept wc wc' ∧
        Frame' q q' l l' ∧ ∀ j, Moved (rawEndpoint I c) (rawEndpoint I c') (viewOf I c w wc q)
          (viewOf I c' w wc' q') s s' j ⦄ := by
  have hl : s.liveThread (refOf rc.party.thread) = true := hr.1
  obtain ⟨-, hd, hrun⟩ := hr
  have hk : (partyOf rc.party).thread.slot.toNat = rc.party.thread.slot.val := word32_toNat _
  rw [hk] at hd hrun
  obtain ⟨t1, t2, t3, -⟩ := liveThread_reads hl
  obtain ⟨e1, e2, e3, -⟩ := endpoint_reads hep
  have t4 := Nat.lt_of_lt_of_le t3 h.threads.le
  have e4 := Nat.lt_of_lt_of_le e3 h.endpoints.le
  obtain ⟨-, hz, -, hw⟩ := (h.threads.at_ref hl).running (by rw [hrun]; nofun)
  -- the two keys
  have hm : ∀ L x, x ∈ blockKeys s rc.party.thread.slot.val found.object.slot.val L ↔
      x = T rc.party.thread.slot.val ∨ x = E found.object.slot.val ∨ x ∈ chargeItems s ∨ x ∈ L :=
    fun L x => by simp only [blockKeys, List.mem_append, List.mem_cons, or_assoc]
  obtain ⟨ws₁, B₁, a1, g1⟩ := stage_step hU h.buffered (.Slot .Thread rc.party.thread.slot)
    (T rc.party.thread.slot.val) rfl
    (Room.mono hR (fun x hx => .inr ((hm _ x).2 (.inl (List.mem_singleton.1 hx)))) (Nat.zero_le _))
  obtain ⟨ws₂, B₂, a2, g2⟩ := stage_step hU g1.buffered (.Slot .Endpoint found.object.slot)
    (E found.object.slot.val) rfl (g1.room (M := []) hR
      (fun x hx => .inr (.inl ((hm _ x).2 (.inl (List.mem_singleton.1 hx)))))
      (fun x hx => .inr (.inl ((hm _ x).2 (.inr (.inl (List.mem_singleton.1 hx))))))
      (Nat.zero_le _))
  have g := g1.trans g2
  -- the two records, and the wait
  have hq := block_receive_eq (I := I) (w := w) (wc := wc) (q := q) (l := l) (t := t) (ws := ws)
    h.ipcHeld.endpoints h.ipcHeld.replies rc found dl now
  obtain ⟨he, hev⟩ : (endpointFor I c found.object).endpoint = found.object ∧
    endpointVal (endpointFor I c found.object) = _ := h.endpoints.endpointFor hep
  obtain ⟨hx, hxv⟩ : (replyFor I c rc.party.thread).thread = rc.party.thread ∧
    replyVal (replyFor I c rc.party.thread) = _ := (h.threads.at_ref hl).replyFor
  generalize endpointFor I c found.object = e at he hev hq
  generalize replyFor I c rc.party.thread = x at hx hxv hq
  obtain ⟨c₁, b1, b2, b3, b4⟩ := spec_iff.1 (set_endpoint_put g.buffered (h.ipcHeld.mono g.sub)
    { e with receiver := some rc.party.thread.slot } (by simp only [he, e4])
    (by simp only [he]; exact (g.keys _).2 (.inr (by simp))))
  obtain ⟨c₂, d1, d2, d3, d4⟩ := spec_iff.1 (set_reply_put (few_keys g.buffered) b4
    { x with receive := some rc } (by simp only [hx, t4])
    (by simp only [hx]; exact (g.keys _).2 (.inr (by simp))))
  obtain ⟨⟨r, wc', q', l', t', b, ws'⟩, f1, rfl, f2, B', n, d, -, g3, f3, f4, f5, f6, f7, f8, f9,
      f10, f11, f12, f13, f14⟩ := spec_iff.1 (suspend_spec hU hW hS g.buffered
    (h.waitsHeld.mono g.sub) (h.runHeld.mono g.sub) h.dispatch h.ledger hT hO hN hl hd
    (ThreadsStand.idle h.threads hl rfl hw hp hg) .Receive found.object found.entry none hdl
    (g.room (M := []) hR (fun y hy => .inr (.inl ((hm _ y).2 ((List.mem_append.1 hy).imp
        List.mem_singleton.1 fun h => .inl (List.mem_singleton.1 h)))))
      (fun y hy => .inr (.inl ((hm _ y).2 ((List.mem_cons.1 hy).imp_right fun h => .inr (.inl h)))))
      (by simp)))
  obtain rfl : t = t' := f2.1.symm
  simp only [a1, a2, b1, d1, f1, bind_ok, uncurry_apply_pair, mapResult] at hq
  have g4 := g.trans g3
  have hF := (d3 I).trans (b2 I)
  have hY := d2 I
  simp only [he] at hF
  simp only [hx, b3] at hY
  -- the state after
  have hdk : d.thread = rc.party.thread.slot.val := by
    rw [f12] at hd; exact Option.some.inj hd
  obtain ⟨s', hs, i1, i2, i3⟩ := blockReceive_fwd h.ledger.pools f12 (hk.trans hdk.symm)
    (by rw [hdk]; exact ⟨t3, by rw [← t1]; exact hl⟩) hO (Caps.foundOf found) (word64 dl)
    (word64 now) (word64 rc.reply, word64 rc.transfer)
  obtain ⟨v1, v2, v3, v4⟩ := blockReceive_view hs hk (word32_toNat _)
    (by rw [h.threads.len]; exact t3) (by rw [h.endpoints.len]; exact e3) hd
  have hp : PoolsKept s.table s'.table := by
    rw [show s'.table = s.table from congrArg (·.objects) v1]; exact poolsKept_refl _
  obtain ⟨j1, j2, j3⟩ := h.ledger.step (c := (chargedState s d (word64 now)).ledger) h.ledgerHeld
    g4.toGrown f13 f14 (by simp [chargeItems, f12]) ⟨rfl, rfl, _, rfl⟩
  obtain ⟨y1, y2, -, y4, y5⟩ := replyVal_iff.1 hxv
  refine spec_of_eq hq ⟨rfl, tableKept_wrap f2, s', B', hs,
    ⟨⟨g4.buffered, fun y => ?_, g4.kept⟩, g4.result⟩,
    ⟨g4.buffered, g4.result.trans (h.objects.trans (congrArg (·.objects) v1.symm)), d4.mono g3.sub,
      f3, f4, j2, ?_, h.threads.of_slots hp i3 fun j _ => ?_, by rw [f11]; exact ⟨v2, nofun⟩,
      j1.congr i1 hp⟩,
    .of_slots h.threads hp i3 fun j _ => ?_, v1, f9, f8, j3.frame f10, fun j => ?_⟩
  · rw [g4.keys, hm]; clear * -
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; tauto
  · rw [hF]
    exact h.endpoints.write hp i2 e1 e2 fun j => by rw [v3 j, ← hev]; rfl
  · simp only [viewOf, hY, f6, f7, endpointsOf_kept f8, v4 j]
    by_cases hj : j = rc.party.thread.slot.val
    · subst hj
      simp only [put_self t4, ↓reduceIte, ← t1, t2]
      exact SlotRepr.begun UNLINKED _ rfl rfl (replyVal_iff.2 ⟨y1, y2, rfl, y4, y5⟩) rfl hz
        (.inr ⟨rfl, rfl⟩) f5
    · simp only [put_ne hj, hj, ↓reduceIte]; exact h.threads.slot j
  · rw [hY, v4 j]
    by_cases hj : j = rc.party.thread.slot.val
    · subst hj
      simp only [put_self t4, ↓reduceIte]
      exact PartyRepr.receives (v := rc) rfl t1 rfl h1.symm h2.symm
    · simp only [put_ne hj, hj, ↓reduceIte]; exact hP j
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [viewOf, hF, hY, f6, f7, State.waitAt, v4 j]
    · by_cases hj : j = found.object.slot.val
      · subst hj; rw [put_self e4]; exact .inr ⟨e1, e2⟩
      · exact .inl (put_ne hj)
    all_goals
      by_cases hj : j = rc.party.thread.slot.val
      · subst hj
        simp only [put_self t4, ↓reduceIte, hw, hrun]
        first | exact .inr ⟨t1, hl⟩ | nofun
      · simp only [put_ne hj, true_or, implies_true]

end Krepi.Proofs.Ipc.Refinement.EntryLemmas
