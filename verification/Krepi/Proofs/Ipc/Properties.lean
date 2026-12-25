module

public import Krepi.SpecProperties.Ipc.Properties
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Ipc.ComposedLemmas
import Krepi.Proofs.Ipc.IpcEntryLemmas
import Krepi.Proofs.Ipc.IpcStateLemmas
import Krepi.Proofs.Ipc.IpcLedgerLemmas
import Krepi.Proofs.Ipc.PropStepLemmas
import Krepi.Proofs.Ipc.PropBadgeLemmas
import Krepi.Proofs.Ipc.PropKeysLemmas
import Krepi.Proofs.Ipc.PropDeliverKeysLemmas
import Krepi.Proofs.Capabilities.CapPropertiesLemmas

/-!
# IPC: proofs of the properties

One theorem for each property of `Krepi.SpecProperties.Ipc.Properties`,
whose type is exactly that property, in the order of that module.

Every theorem here is proved, from the lemmas of
`Krepi.Proofs.Ipc.PropStepLemmas` (what the ends of a wait change),
`Krepi.Proofs.Ipc.PropBadgeLemmas` (where a delivered badge comes from),
`Krepi.Proofs.Ipc.PropKeysLemmas` and
`Krepi.Proofs.Ipc.PropDeliverKeysLemmas` (the writes of each entry stay
within its keys), with the decompositions of the entries in
`Krepi.Proofs.Ipc.IpcEntryLemmas` and, for `loansKeepBudgets`, the moves of
the ledger layer in `Krepi.Proofs.Ipc.ComposedLemmas`. No proof module
imports this one; lemmas that several proof modules share go into modules
of their own that hold no registered theorem. Mathlib is imported so that
the gate counts the heartbeats of each theorem.
-/

namespace Krepi.Proofs.Ipc.Properties

open Krepi.SpecProperties.Ipc
open Krepi.Spec.Ipc
open Krepi.Proofs.Ipc.IpcStateLemmas
open Krepi.Proofs.Ipc.PropStepLemmas

/-- Proves `LoansKeepBudgets`. Feature: `krepi.kernel.ipc`. -/
public theorem loansKeepBudgets : LoansKeepBudgets :=
  fun _ _ h => (ComposedLemmas.writes_moves h).holdings_eq

/-- Proves `WalkBounded`. Feature: `krepi.kernel.ipc`. -/
public theorem walkBounded : WalkBounded := fun s n t => by
  have := walkPath_length s n t
  refine ⟨this, ?_⟩
  unfold State.walkReads
  exact Nat.le_trans (flatMap_length _ (fun u => by split <;> simp) _) (by omega)

/-- Proves `DrainTerminates`. Feature: `krepi.kernel.ipc`. -/
public theorem drainTerminates : DrainTerminates := by
  intro s s' ep now hr h
  refine ⟨?_, measure_le s _⟩
  obtain ⟨i, hi, hc⟩ := IpcEntryLemmas.drainStep_ok h
  obtain rfl := resolveEndpoint_slot hi
  simp only [drainReady, Bool.and_eq_true] at hr
  obtain ⟨⟨hrv, hfst⟩, hsc⟩ := hr
  rcases hc with ⟨rv, hrv', rfl, -⟩ | ⟨c, -, hf, rfl, -⟩ | ⟨c, -, -, hs, hd, -⟩ | ⟨-, -, -, -, hb⟩
  · simp only [hrv', Option.all_some, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hrv
    obtain ⟨⟨⟨hlt, hsrc⟩, hk⟩, hcall⟩ := hrv
    obtain ⟨a, b, c', d'⟩ := endReceive_facts s rv _ _ _ (by rw [hk]; simp)
    exact measure_lt a hlt b hsrc (Or.inr hk) ⟨c'.trans hcall, d'⟩
  · simp only [hf, Option.all_some, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hfst
    obtain ⟨⟨hlt, hsrc⟩, hq⟩ := hfst
    obtain ⟨a, b, c', d'⟩ := endQueued_facts s c _ _ _ (by rw [hq]; simp)
    exact measure_lt a hlt b hsrc (Or.inl (by rw [hq]; simp)) ⟨c', d'⟩
  · simp only [hs, Option.all_some, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hsc
    have hdl := servedCall_some hs
    obtain ⟨a, b, c', d', -⟩ := endDelivered_facts hd (by rw [hdl]; simp)
    exact measure_lt a hsc.1 b hsc.2 (Or.inl (by rw [hdl]; simp)) ⟨c', d'⟩
  · cases hb

/-- Proves `WritesWithinKeys`. Feature: `krepi.kernel.ipc`. -/
public theorem writesWithinKeys : WritesWithinKeys :=
  ⟨fun _ _ _ _ _ _ h => PropKeysLemmas.initEndpoint_so h,
    fun _ _ _ _ _ _ _ _ _ _ hw _ hc h =>
      PropDeliverKeysLemmas.call_so hw (PropDeliverKeysLemmas.zero_of_reachable hc) h,
    fun _ _ _ _ _ _ _ _ _ _ hw hh hc h =>
      PropDeliverKeysLemmas.receive_so hw hh (PropDeliverKeysLemmas.zero_of_reachable hc) h,
    fun _ _ _ _ _ _ _ hw hh h => PropKeysLemmas.reply_so hw hh h,
    fun _ _ _ _ _ _ hw hh h => PropKeysLemmas.settle_so hw hh h,
    fun _ _ _ _ _ _ hw hh h => PropKeysLemmas.replyDeleted_so hw hh h,
    fun _ _ _ _ _ hw hh h => PropKeysLemmas.drainStep_so hw hh h⟩

/-- Proves `OutcomesFinal`. Feature: `krepi.kernel.ipc`. -/
public theorem outcomesFinal : OutcomesFinal := by
  refine ⟨fun s t o now i hi hc hk => ?_, fun s c g now i hi hc => ?_, fun s s' ep now b h => ?_⟩
  · unfold State.settle; rw [hi]
    simp [bind, Except.bind, pure, Except.pure, hc, hk]
  · unfold State.replyDeleted; rw [hi]
    have : ((s.replyAt i).call == .delivered && (s.replyAt i).generation == g) = false := by
      rcases hc with hc | hc <;> simp [hc]
    simp only [this, Bool.false_eq_true, ↓reduceIte]
  · obtain ⟨i, -, hc⟩ := IpcEntryLemmas.drainStep_ok h
    rcases hc with ⟨_, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ | ⟨-, -, -, h, -⟩ <;>
      first | exact h | cases h

/-- Proves `RepliesOneShot`. Feature: `krepi.kernel.ipc`. -/
public theorem repliesOneShot : RepliesOneShot := by
  refine ⟨fun s s' p hd w now r h => ?_, fun s s' t o now i hi hd h => ?_, fun s s' c g now h => ?_⟩
  · obtain ⟨f, s1, caps', hf, hc, -, h1, h2, rfl, -⟩ := IpcEntryLemmas.reply_ok h
    obtain ⟨-, -, hth, -⟩ := IpcLedgerLemmas.withdrawChain_frame h1
    have hl : f.object.slot.toNat < s1.threads.length :=
      hth ▸ lt_length (Or.inl (by rw [hc]; simp))
    obtain ⟨g1, g2⟩ := replyTail_facts s1 f.object.slot.toNat p.thread.slot.toNat w hl
    have e1 : s1.replyAt f.object.slot.toNat = s.replyAt f.object.slot.toNat := by
      simp [State.replyAt, State.threadAt, hth]
    obtain ⟨e, he⟩ := (Capabilities.CapPropertiesLemmas.close_refused h2).1
      Krepi.Spec.Capabilities.Use.reply.kind (UInt8.ofNat Krepi.Spec.Capabilities.Use.reply.right)
    refine ⟨?_, f, hf, hc, ?_, ?_⟩
    · simp only [State.enqueue, modifyThread_caps, Krepi.Spec.Capabilities.State.lookupFor, he]; rfl
    · simp only [replyAt_enqueue, mk_replyAt, g2, e1]
    · simp only [replyAt_enqueue, mk_replyAt, g1]
  · obtain ⟨i', hi', hc⟩ := IpcEntryLemmas.settle_ok h
    rw [hi] at hi'; cases hi'
    rcases hc with ⟨hq, -⟩ | ⟨-, hd', -⟩ | ⟨hn, -⟩ | ⟨hn, -⟩
    · rw [hd] at hq; cases hq
    · exact (endDelivered_facts hd' (by rw [hd]; simp)).2.2.2.2
    · rw [hd] at hn; cases hn
    · rw [hd] at hn; cases hn
  · rcases IpcEntryLemmas.replyDeleted_ok h with ⟨-, hr⟩ | ⟨i, hi, hd, hg, he, -⟩
    · cases hr
    · obtain ⟨rfl, -⟩ := resolveThread_ok hi
      rw [(endDelivered_facts he (by rw [hd]; simp)).2.2.2.2, hg]

/-- Proves `BadgesFromCapability`. Feature: `krepi.kernel.ipc`. -/
public theorem badgesFromCapability : BadgesFromCapability := by
  refine ⟨fun s s' p hd w d x sv now f src r hw hh hp hl hr h => ?_,
    fun s s' p hd w d x sv now f src hw hh hp hl hr h => ?_,
    fun s s' p hd d rs ts sv now rh b w th hw hh hp h => ?_⟩
  · obtain ⟨hpass, hsv⟩ := PropBadgeLemmas.call_blocked h
    obtain ⟨f', src', t, -, hl', -, -, -, ⟨hps, -⟩ | ⟨-, -, -, ⟨rv, hrv, -, h'⟩ | ⟨hrv, -⟩⟩⟩ :=
      IpcEntryLemmas.call_ok h
    · rcases hps with hps | hps <;> simp_all
    · rw [hl] at hl'; cases hl'
      rw [hr] at hrv; cases hrv
      have := shaped_endpointAt hw f.object.slot.toNat
      simp only [Endpoint.shaped, hr, Option.all_some, Bool.and_eq_true, decide_eq_true_eq] at this
      exact PropBadgeLemmas.deliverAtOnce_results h' (hw.2.2.1 ▸ this.2)
    · rw [hl] at hl'; cases hl'; rw [hr] at hrv; cases hrv
  · obtain ⟨hpass, hsv⟩ := PropBadgeLemmas.call_blocked h
    obtain ⟨f', src', t, -, hl', -, -, -, ⟨hps, -⟩ | ⟨-, -, -, ⟨rv, hrv, -, h'⟩ | ⟨hrv, h'⟩⟩⟩ :=
      IpcEntryLemmas.call_ok h
    · rcases hps with hps | hps <;> simp_all
    · rw [hl] at hl'; cases hl'; rw [hr] at hrv; cases hrv
    · rw [hl] at hl'; cases hl'
      exact PropBadgeLemmas.queueCall_reply h' (hw.2.2.1 ▸ lt_of_liveThread hp.1)
  · obtain ⟨f, hf, -, -, h⟩ := PropBadgeLemmas.receive_taken h
    have hfl := PropBadgeLemmas.receiveChecks_lookup hf
    obtain ⟨c, hq, hc, hs, hb, hw'⟩ := PropBadgeLemmas.takeCall_badge
      (hw.2.2.1 ▸ lt_of_liveThread hp.1) _ s _ (PropBadgeLemmas.taken_init hw hh) h
    exact ⟨f, c, hfl, hq, lt_of_call hw (by rw [hc]; simp), hc, hs, hb, hw'⟩

end Krepi.Proofs.Ipc.Properties
