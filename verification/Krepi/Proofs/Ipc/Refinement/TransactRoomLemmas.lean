module

public import Krepi.Statements.Ipc.WriteSets
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Ipc.Refinement.CapsDeliverySpecLemmas
import Krepi.Proofs.Ipc.Refinement.TakeLemmas

/-!
# IPC: the room of the entries in an empty buffer

The end of a wait, a reply and a call each stage at most 31 keys, the neighbours in the
run queues included, so an empty buffer has room for them (`endKeys_room`,
`replyKeys_room`, `callRoom_empty`). The statement of a receive asks for no room. The
bounds count the keys of the lists, equal ones included.
-/

@[expose] public section

open KrepiGen.Ipc
open Krepi.Spec.Ipc
open Krepi.Spec.Capabilities (Found)
open Krepi.Statements.Ipc
open Krepi.Proofs.Ipc.Refinement.CapsLemmas (deliverCaps_length removeKeys_length)
open Krepi.Proofs.Ipc.Refinement.EntryLemmas (chargeItems_length deliverItems_eq room_empty)

namespace Krepi.Proofs.Ipc.Refinement.TransactRoomLemmas

private theorem deadlineKeys_length (x : waits.Wait) : (deadlineKeys x).length ≤ 2 := by
  unfold deadlineKeys; split <;> simp

private theorem flatMap_length {α β : Type} {f : α → List β} {n : Nat}
    (h : ∀ x, (f x).length ≤ n) (xs : List α) : (xs.flatMap f).length ≤ n * xs.length := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have := h x
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]
    omega

private theorem noticeKeys_length (w : waits.Waits) (wc : waits.WaitCopies)
    (r : objects.ObjectRef) : (noticeKeys w wc r).length ≤ 8 :=
  flatMap_length (n := 2) (fun p => by
    dsimp only; repeat' split
    all_goals simp) (List.range 4)

private theorem probed_length (s : State) (v n : Nat) : (probed s v n).length ≤ n := by
  induction n generalizing v with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    rw [probed, List.length_cons]
    split
    · exact Nat.succ_le_succ (ih _)
    · exact Nat.succ_le_succ (Nat.zero_le n)

private theorem requeueKeys_length (s : State) (v : Nat) : (requeueKeys s v).length ≤ 6 := by
  have h := chargeItems_length s
  unfold requeueKeys
  repeat' split
  all_goals simp only [List.length_cons, List.length_nil]; omega

private theorem requeueNear_le (s : State) (v : Nat) : requeueNear s v ≤ 2 := by
  unfold requeueNear
  repeat' split
  all_goals omega

private theorem deliveredKeys_length (w : waits.Waits) (wc : waits.WaitCopies) (s : State)
    (c v : Nat) (b : Bool) : (deliveredKeys w wc s c v b).length ≤ 19 := by
  have h1 := probed_length s v 8
  have h2 := requeueKeys_length s v
  have h3 := deadlineKeys_length (rawWait w wc c).wait
  cases b <;> simp only [deliveredKeys, List.length_append, List.length_cons, List.length_nil,
    List.length_map, Bool.false_eq_true, ↓reduceIte] <;> omega

theorem endKeys_room (w : waits.Waits) (wc : waits.WaitCopies) (s : State) (i : Nat) (b : Bool) :
    Room .empty (endKeys w wc s i b).1 (endKeys w wc s i b).2 := by
  refine room_empty ?_
  have h1 : (s.waitAt i).prev.toList.length ≤ 1 := by cases (s.waitAt i).prev <;> simp
  have h2 : (s.waitAt i).next.toList.length ≤ 1 := by cases (s.waitAt i).next <;> simp
  have h3 := deadlineKeys_length (rawWait w wc i).wait
  have h4 := deliveredKeys_length w wc s i (s.serverOf i) b
  have h5 := requeueNear_le s (s.serverOf i)
  unfold endKeys
  cases (s.replyAt i).call <;> cases b <;> simp only [List.length_append, List.length_cons,
    List.length_map, List.length_nil, Bool.false_eq_true, ↓reduceIte] <;> omega

theorem replyKeys_room (w : waits.Waits) (wc : waits.WaitCopies) (s : State) (p : Party)
    (h : UInt64) (f : Found) : Room .empty (replyKeys w wc s p h f) 1 := by
  have h1 := deliveredKeys_length w wc s f.object.slot.toNat p.thread.slot.toNat true
  have h2 : (s.caps.closeKeys p.process h).length ≤ 10 := removeKeys_length _ _
  refine room_empty ?_
  simp only [replyKeys, capsKeys, List.length_append, List.length_map]
  omega

private theorem deliverKeysOf_length (s : State) (p : Party) (v : Nat)
    (x : Option QueuedTransfer) : (capsKeys (deliverKeysOf s p v x)).length ≤ 19 := by
  unfold deliverKeysOf
  dsimp only
  generalize (Option.map s.processOf (s.waitAt v).entries.head?).getD default = rp
  generalize (s.replyAt v).slots.getD (0, 0) = sl
  cases h : deliverCaps s.caps s.processOf rp p.thread sl
      (s.replyAt p.thread.slot.toNat).generation x with
  | error e => simp [State.deliverKeys, h, Key.capsKeys, capsKeys]
  | ok y =>
    obtain ⟨A, a, b, ks⟩ := y
    refine Nat.le_trans (Nat.le_of_eq ?_) (deliverCaps_length h)
    exact (congrArg List.length (deliverItems_eq h)).trans (List.length_map _)

theorem callRoom_empty (w : waits.Waits) (wc : waits.WaitCopies) (s : State) (p : Party)
    (f : Found) (x : Option QueuedTransfer) (deadline : Aeneas.Std.U64) :
    CallRoom w wc s p f x deadline .empty := by
  have hn : (if deadline.val = 0 then 0 else 2) ≤ 2 := by split <;> omega
  have h1 := chargeItems_length s
  have h2 : (s.endpointAt f.object.slot.toNat).last.toList.length ≤ 1 := by
    cases (s.endpointAt f.object.slot.toNat).last <;> simp
  unfold CallRoom
  dsimp only
  split
  · rename_i v _
    have h3 := deliverKeysOf_length s p v x
    have h4 := deadlineKeys_length (rawWait w wc v).wait
    refine room_empty ?_
    simp only [directKeys, List.length_append, List.length_cons, List.length_nil]
    omega
  · generalize (s.endpointAt f.object.slot.toNat).bound = b
    split <;> refine room_empty ?_
    · have h3 := deadlineKeys_length (rawWait w wc b.slot.toNat).wait
      have h4 := noticeKeys_length w wc (rawWait w wc b.slot.toNat).wait.thread
      simp only [queuedKeys, wokenKeys, List.length_append, List.length_cons, List.length_nil,
        List.length_map]
      omega
    · simp only [queuedKeys, List.length_append, List.length_cons, List.length_nil,
        List.length_map]
      omega

end Krepi.Proofs.Ipc.Refinement.TransactRoomLemmas
