module

public import Krepi.Proofs.Ipc.InFlightLemmas
public import Krepi.Proofs.Ipc.EndQueuedLemmas
public import Krepi.Proofs.Ipc.IpcEntryLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Ipc.EndDeliveredLemmas
import Krepi.Proofs.Ipc.EndReceiveLemmas
import Krepi.Proofs.Ipc.StepFrameLemmas

/-!
# IPC: the ends of a wait keep a sound state

Each end of a wait leaves its thread slot idle and the wait and the call of every other
as they were (`endQueued_quiet`, `endReceive_quiet`, `endDelivered_quiet`). The end of a
queued call keeps a sound state sound with any results, pause and wake
(`endQueued_sound`), and so does the run of calls that a receive refuses, after which no
thread waits through an entry through which it did not before (`afterRefusals_sound`,
`afterRefusals_through`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Ipc.EndSoundLemmas

open Krepi.Spec.Ipc
open Krepi.Spec.Capabilities (EntryRef)
open Krepi.Proofs.Ipc.IpcStateLemmas Krepi.Proofs.Ipc.HomesLemmas
open Krepi.Proofs.Ipc.InFlightLemmas Krepi.Proofs.Ipc.EndQueuedLemmas

variable {own : Homes} {s s' : State} {c i : Nat}

/-- The writes that every end of a wait makes last, after ones that end the call of `c`. -/
theorem wakeTail_quiet {s0 : State} (hc : c < s0.threads.length)
    (h : ∀ x, x ≠ c → Same s s0 x) (h0 : (s0.replyAt c).call = .none) (r p wake) :
    Quiet s (wakeTail s0 c r p wake) := fun x => by
  obtain ⟨h1, h2, -⟩ := wakeTail_reads hc r p wake x
  by_cases hx : x = c
  · subst hx; left; unfold Idle; rw [h1, h2, ite_eq_left rfl]; exact ⟨rfl, h0⟩
  · right; unfold Same; rw [h1, h2, ite_eq_right hx]; exact h x hx

theorem endQueued_quiet (hw : s.WellFormed) (hc : c < s.threadCapacity) (r p wake) :
    Quiet s (s.endQueued c r p wake) := by
  obtain ⟨-, -, -, hl, -, hr⟩ := unlink_frame s (s.waitAt c).source.slot.toNat c
  rw [endQueued_eq]
  refine wakeTail_quiet (by simp [hl, hw.2.2.1, hc]) (fun x hx => ?_)
    (by simp [replyAt_modifyReply, hl, hw.2.2.1, hc]) r p wake
  have hx' : ((s.unlinkQueue (s.waitAt c).source.slot.toNat c).replyAt x) = s.replyAt x := (hr x).1
  unfold Same
  rw [replyAt_modifyReply, ite_eq_right fun h => hx h.1, hx', (modifyReply_reads ..).1,
    unlink_waitAt hw _ hc, ite_eq_right hx]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem endReceive_quiet (hc : c < s.threads.length) (h : (s.replyAt c).call = .none)
    (r p wake) : Quiet s (s.endReceive c r p wake) := by
  rw [EndReceiveLemmas.endReceive_eq]
  refine wakeTail_quiet (by simp [State.modifyEndpoint, hc]) (fun x hx => ?_) ?_ r p wake
  · unfold Same
    rw [replyAt_modifyReply, ite_eq_right fun h => hx h.1, (modifyReply_reads ..).1]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · rw [replyAt_modifyReply]; split <;> exact h

theorem endTail_quiet {s1 : State} (h1 : s1.threads = s.threads) (hc : c < s.threads.length)
    (v r p wake) : Quiet s (IpcEntryLemmas.endTail s1 c v r p wake) := by
  have hc1 : c < s1.threads.length := by rw [h1]; exact hc
  rw [EndDeliveredLemmas.endTail_eq]
  generalize h2 : (s1.modifyReply c fun x =>
    { x with generation := x.generation + 1, call := .none }) = s2
  have e : ∀ x, ((s2.modifyReply v fun x => if x.serving == some c then
      { x with serving := none } else x).replyAt x).call = (s2.replyAt x).call ∧
      ((s2.modifyReply v fun x => if x.serving == some c then
        { x with serving := none } else x).replyAt x).transfer = (s2.replyAt x).transfer := by
    intro x
    rw [replyAt_modifyReply]
    split
    · rename_i h; rw [h.1]; split <;> exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  subst h2
  refine wakeTail_quiet (by simpa using hc1) (fun x hx => ?_) ?_ r p wake
  · have h2 : s1.threadAt x = s.threadAt x := by unfold State.threadAt; rw [h1]
    unfold Same
    rw [(e x).1, (e x).2, replyAt_modifyReply, ite_eq_right fun h => hx h.1,
      (modifyReply_reads ..).1, (modifyReply_reads ..).1]
    simp only [State.replyAt, State.waitAt, h2, and_self]
  · rw [(e c).1, replyAt_modifyReply, ite_eq_left ⟨rfl, hc1⟩]

theorem endDelivered_quiet {r p wake now} (hc : c < s.threads.length)
    (h : s.endDelivered c r p wake now = .ok s') : Quiet s s' ∧ s'.caps = s.caps := by
  obtain ⟨s1, h1, rfl⟩ := IpcEntryLemmas.endDelivered_ok h
  obtain ⟨f1, -, f3, -⟩ := IpcLedgerLemmas.withdrawChain_frame h1
  exact ⟨endTail_quiet f3 hc _ r p wake, by cases wake <;> exact f1⟩

/-! ## The end of a queued call -/

/-- The end of a queued call keeps the state sound, with any results, pause and wake. -/
theorem endQueued_sound (hs : s.Sound own) (hq : (s.replyAt c).call = .queued) (r p wake) :
    (s.endQueued c r p wake).Sound own := by
  have hc : c < s.threadCapacity := lt_of_call hs.1.1 (by rw [hq]; simp)
  have hf := StepFrameLemmas.endQueued_framed s c r p wake
  obtain ⟨k1, k2, -⟩ := endQueued_keepsFor hs.1.1 (holdsFor_of_sound hs) hq r p wake
  obtain ⟨c1, c2, -⟩ := endQueued_views hs.1.1 hc r p wake
  refine ((endQueued_quiet hs.1.1 hc r p wake).advance hs c1).sound hs (fun x _ _ => (hf.2 _).1)
    ⟨k1, k2⟩ (hf.receiversLive (receiversLive_of_sound hs)) ?_
  unfold State.ThreadPoolsAgree
  rw [c1, c2]; exact ⟨hs.1.2.2.2, hs.2.1.2.1, hs.2.1.2.2.1⟩

/-- The first call of the queue of an endpoint slot is queued on it. -/
theorem first_queued (hs : s.Sound own) (h : (s.endpointAt i).first = some c) :
    i < s.table.capacity .endpoint ∧ (s.replyAt c).call = .queued ∧
      (s.waitAt c).kind = .call ∧ (s.waitAt c).source.slot.toNat = i := by
  have hi : i < s.table.capacity .endpoint := by
    rw [← hs.1.1.2.1]
    refine Nat.lt_of_not_le fun hle => ?_
    rw [endpointAt_of_le hle] at h; cases h
  have hq := QueueLemmas.queueOk_of_linked (hs.2.2.1.2.1.1 i hi)
  obtain ⟨h1, h2, h3⟩ := hq.queued c (List.mem_of_mem_head? (by rw [← hq.first]; exact h))
  exact ⟨hi, h1, h2, by simpa [State.waitsOn] using h3⟩

/-! ## The calls that a receive refuses -/

theorem afterRefusals_keeps (i n : Nat) : ∀ {s : State}, s.Sound own →
    (s.afterRefusals i n).Sound own ∧
      ∀ r j, (s.afterRefusals i n).Through r j → s.Through r j := by
  induction n with
  | zero => exact fun hs => ⟨hs, fun _ _ => id⟩
  | succ n ih =>
    intro s hs
    unfold State.afterRefusals
    split
    · exact ⟨hs, fun _ _ => id⟩
    · rename_i c hf
      split
      · exact ⟨hs, fun _ _ => id⟩
      · rename_i e _
        obtain ⟨-, hq, -⟩ := first_queued hs hf
        have hc : c < s.threadCapacity := lt_of_call hs.1.1 (by rw [hq]; simp)
        obtain ⟨h1, h2⟩ := ih (endQueued_sound hs hq (some (.status (.refused e))) none true)
        exact ⟨h1, fun r j h => (endQueued_quiet hs.1.1 hc _ _ _).through
          (endQueued_views hs.1.1 hc _ _ _).1 (h2 r j h)⟩

/-- The calls that a receive refuses end one by one from a sound state to a sound state. -/
theorem afterRefusals_sound {n : Nat} (hs : s.Sound own) : (s.afterRefusals i n).Sound own :=
  (afterRefusals_keeps i n hs).1

/-- No thread waits through an entry below `r` for the refusals of a receive. -/
theorem afterRefusals_through {n j : Nat} {r : EntryRef} (hs : s.Sound own)
    (h : (s.afterRefusals i n).Through r j) : s.Through r j := (afterRefusals_keeps i n hs).2 r j h

end Krepi.Proofs.Ipc.EndSoundLemmas
