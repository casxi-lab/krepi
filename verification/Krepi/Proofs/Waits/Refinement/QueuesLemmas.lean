module

public import Krepi.Proofs.Waits.Refinement.RegistrationsLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Waits: the queues

Each function of the code on the queues of the waits as one equation `f a = ok v`: the keys of a
neighbour without a premise, the reads over the view `viewOf w wc` and the writes over the store
`copies w`, for copies of the right shape. The premise says nothing of the place that a write
finds, so a write that is lost since all 64 copies are taken is a path of the equation. `join` and
`leave` are the same three writes with other values (`splice_eq`), each on the copies that the one
before left. The place of a wait in the deadline table and its keys are here too, since they read
the links and the keys of that queue.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open KrepiGen.Waits
open Krepi.Statements.Waits
open Krepi.Proofs.Waits.Refinement.CopiesLemmas
open Krepi.Proofs.Waits.Refinement.ViewLemmas

namespace Krepi.Proofs.Waits.Refinement.CodeLemmas

/-! ## Keys -/

section Keys

variable (q : waits.Queue)

theorem neighbour_key_eq (n : Option U32) :
    waits.queues.neighbour_key q n = ok (neighbour q n) := by
  cases n with
  | some _ => rfl
  | none =>
    cases q with
    | Waiters | Direct => rfl
    | Deadlines => exact congrArg (fun x => ok (objects.WriteKey.Other x)) waits_table_eq

theorem neighbour_keys_eq (l : waits.Links) : waits.queues.neighbour_keys q l =
    ok (Std.Array.make 2#usize [neighbour q l.prev, neighbour q l.next]) := by
  simp only [waits.queues.neighbour_keys, neighbour_key_eq, bind_ok]

end Keys

/-! ## Reads -/

section Reads

variable {w : waits.Waits} {wc : waits.WaitCopies} (h : WaitsShaped wc) (q : waits.Queue)
include h

theorem ends_of_eq : waits.queues.ends_of w wc q = ok ((viewOf w wc).endsIn q) := by
  cases q with
  | Waiters | Direct => rw [waits.queues.ends_of, notification_of_eq h, bind_ok]; rfl
  | Deadlines => rw [waits.queues.ends_of, ends_eq, bind_ok]; rfl

/-- `waiter_links`: the links of a waiter on its wait set stand there. -/
theorem waiter_links_eq (o : objects.ObjectRef) (i : U32) :
    waits.queues.waiter_links w wc o i = ok ((viewOf w wc).links (.Waiters o) i) := by
  simp only [waits.queues.waiter_links, wait_at_eq h, bind_ok, View.links]
  cases ((viewOf w wc).wait i.val).wait.kind with
  | WaitSet => exact links_of_eq h _ o
  | None | Notification | Call | Receive | Sleep => exact queue_eq h i

/-- `links_in` of the queues. -/
theorem queue_links_in_eq (i : U32) :
    waits.queues.links_in w wc q i = ok ((viewOf w wc).links q i) := by
  cases q with
  | Waiters o => exact waiter_links_eq h o i
  | Direct | Deadlines => rw [waits.queues.links_in, wait_at_eq h, bind_ok]; rfl

theorem after_eq (n : Option U32) :
    waits.queues.after w wc q n = ok ((viewOf w wc).after q n) := by
  cases n with
  | none => rw [waits.queues.after, ends_of_eq h, bind_ok]; rfl
  | some i => rw [waits.queues.after, queue_links_in_eq h, bind_ok]; rfl

theorem tail_eq : waits.queues.tail w wc q = ok ((viewOf w wc).tail q) := by
  rw [waits.queues.tail, ends_of_eq h, bind_ok]
  exact after_eq h q _

theorem leave_keys_eq (i : U32) :
    waits.queues.leave_keys w wc q i = ok ((viewOf w wc).cellKeys i (some q)) := by
  rw [waits.queues.leave_keys, queue_links_in_eq h, bind_ok]
  exact neighbour_keys_eq q _

end Reads

/-! ## Writes -/

section Writes

variable {w : waits.Waits} {wc : waits.WaitCopies} (h : WaitsShaped wc) (q : waits.Queue)
include h

theorem set_ends_of_eq (e : waits.Ends) :
    waits.queues.set_ends_of w wc q e = ok (setEnds (copies w) wc q e) := by
  cases q with
  | Waiters | Direct =>
    rw [waits.queues.set_ends_of, notification_of_eq h, bind_ok]
    exact set_notification_eq h _
  | Deadlines => exact set_ends_eq w wc _ _

/-- `set_waiter_links`: those of a waiter on its wait set are written there. -/
theorem set_waiter_links_eq (o : objects.ObjectRef) (i : U32) (l : waits.Links) :
    waits.queues.set_waiter_links w wc o i l = ok (setLinks (copies w) wc (.Waiters o) i l) := by
  rw [waits.queues.set_waiter_links, wait_at_eq h, bind_ok]
  show _ = ok (if onSet ((viewOf w wc).wait i.val).wait.kind then
    setRegLinks (copies w) wc ((viewOf w wc).wait i.val).wait.thread o l
    else (copies w).put wc i { (viewOf w wc).wait i.val with queue := l })
  cases ((viewOf w wc).wait i.val).wait.kind with
  | WaitSet => exact reg_set_links_eq h _ o l
  | None | Notification | Call | Receive | Sleep => exact set_queue_eq h i l

/-- `set_links` of the queues. -/
theorem queue_set_links_eq (i : U32) (l : waits.Links) :
    waits.queues.set_links w wc q i l = ok (setLinks (copies w) wc q i l) := by
  cases q with
  | Waiters o => exact set_waiter_links_eq h o i l
  | Direct | Deadlines =>
    rw [waits.queues.set_links, wait_at_eq h, bind_ok]
    exact set_wait_eq h i _

theorem set_next_eq (p n : Option U32) :
    waits.queues.set_next w wc q p n = ok (setNext (copies w) wc q p n) := by
  cases p with
  | none =>
    rw [waits.queues.set_next, ends_of_eq h, bind_ok]
    exact set_ends_of_eq h q _
  | some j =>
    rw [waits.queues.set_next, queue_links_in_eq h, bind_ok]
    exact queue_set_links_eq h q j _

theorem set_prev_eq (n p : Option U32) :
    waits.queues.set_prev w wc q n p = ok (setPrev (copies w) wc q n p) := by
  cases n with
  | none =>
    rw [waits.queues.set_prev, ends_of_eq h, bind_ok]
    exact set_ends_of_eq h q _
  | some j =>
    rw [waits.queues.set_prev, queue_links_in_eq h, bind_ok]
    exact queue_set_links_eq h q j _

/-- The three writes of `join` and of `leave`. -/
theorem splice_eq (p n u v : Option U32) (t : U32) (l : waits.Links) :
    (do
      let c ← waits.queues.set_next w wc q p u
      let c ← waits.queues.set_prev w c q n v
      waits.queues.set_links w c q t l) = ok (splice (copies w) wc q p n u v t l) := by
  have h1 := (shaped_stable w q).setNext h p u
  have h2 := (shaped_stable w q).setPrev h1 n v
  rw [set_next_eq h, bind_ok, set_prev_eq h1, bind_ok]
  exact queue_set_links_eq h2 q t l

theorem join_eq (l : waits.Links) (i : U32) :
    waits.queues.join w wc q l i = ok (join (copies w) wc q l i) :=
  splice_eq h q l.prev l.next (some i) (some i) i l

theorem leave_eq (i : U32) : waits.queues.leave w wc q i = ok (leave (copies w) wc q i) := by
  rw [waits.queues.leave, queue_links_in_eq h, bind_ok, waits_unlinked_eq]
  exact splice_eq h q _ _ _ _ i UNLINKED

end Writes

/-! ## The place in the deadline table -/

theorem keys_eq (place : Option waits.Links) (i : U32) :
    waits.deadlines.keys place i = ok (tableKeys place i) := by
  cases place <;> simp only [waits.deadlines.keys, slot_key_eq, neighbour_keys_eq, bind_ok,
    make_read0, make_read1, tableKeys]

/-- `place_of`: behind the last thread whose deadline is not later than `d`. -/
theorem place_of_eq {w : waits.Waits} {wc : waits.WaitCopies} (h : WaitsShaped wc) (d : U64) :
    waits.deadlines.place_of w wc d = ok ((viewOf w wc).placeFor d) := by
  simp only [waits.deadlines.place_of, last_not_later_eq h, bind_ok, after_eq h, View.placeFor]
  split <;> rfl

end Krepi.Proofs.Waits.Refinement.CodeLemmas
