module

public import Krepi.Statements.Ipc.Representation
public import Krepi.Proofs.Ipc.Refinement.PlacesLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Ipc.Refinement.WaitCopiesLemmas

/-!
# IPC: the write-back of the waits and of the scheduling states

The functions that write the copies of the waits and of the run queues back
into their tables, and those that forget copies, each as one equation
`f a = ok v` on every path. The value of a commit is `waitsWritten` or
`runWritten`, with `waitsEmptied` or the copies of `runWritten` for what
remains of the copies. For shaped copies these read as before
(`rawWait_commit`, `rawSet_commit`, `notice_commit`, `rawState_commit`) and
hold no slot (`waitsEmptied_rest`, `runWritten_rest`).
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open KrepiGen.Ipc
open Krepi.Statements.Ipc

namespace Krepi.Proofs.Ipc.Refinement.CopiesLemmas

/-! ## Constants of the code -/

theorem waits_notifications_eq : waits.NOTIFICATIONS = 256#usize := by
  unfold waits.NOTIFICATIONS; rfl

theorem run_records_eq : ledger.RECORDS = 256#usize := by unfold ledger.RECORDS; rfl

theorem run_stage_eq : scheduler.STAGE = 64#usize := by
  unfold scheduler.STAGE objects.WRITE_SET_CAPACITY; rfl

/-! ## The values -/

/-- The slot of each copy of a wait set. -/
abbrev setSlots (x : waits.WaitSetCopies) : List U32 := x.fields.val.map (·.thread.slot)

/-- The slot of each copy of a notification. -/
abbrev noticeSlots (x : waits.NotificationCopies) : List U32 :=
  x.fields.val.map (·.object.slot)

/-- The copies of the waits after a write-back or a discard. -/
def waitsEmptied (wc : waits.WaitCopies) : waits.WaitCopies :=
  { wc with
    index := zeroed wc.index (wc.slots.val.take wc.len.val)
    len := 0#usize
    sets := ⟨zeroed wc.sets.index ((setSlots wc.sets).take wc.sets.len.val), wc.sets.fields,
      0#usize⟩
    notifications := ⟨zeroed wc.notifications.index
      ((noticeSlots wc.notifications).take wc.notifications.len.val), wc.notifications.fields,
      0#usize⟩
    changed := false
    completion := none }

/-- The tables of the waits with the copies written back. -/
def waitsWritten (w : waits.Waits) (wc : waits.WaitCopies) : waits.Waits where
  records := stored w.records ((wc.slots.val.zip wc.records.val).take wc.len.val)
  sets := stored w.sets
    (((setSlots wc.sets).zip wc.sets.fields.val).take wc.sets.len.val)
  notifications := ⟨stored w.notifications.slots
    (((noticeSlots wc.notifications).zip wc.notifications.fields.val).take
      wc.notifications.len.val)⟩
  deadlines := if wc.changed then wc.deadlines else w.deadlines

/-- The run queues without copies of the states, written back or not. -/
def runEmptied (q : scheduler.RunQueues) (write : Bool) : scheduler.RunQueues :=
  { q with
    states := if write then
        stored q.states ((q.copies.slots.val.zip q.copies.states.val).take q.copies.len.val)
      else q.states
    copies := { q.copies with
      «at» := zeroed q.copies.at (q.copies.slots.val.take q.copies.len.val)
      len := 0#usize } }

/-- The run queues with their copies written back. -/
def runWritten (q : scheduler.RunQueues) : scheduler.RunQueues :=
  runEmptied { q with record := q.copies.record } true

/-! ## The waits -/

section Waits

/-- The place of a copy in the lists of the three tables. -/
theorem copy_lt {α : Type} {i : Usize} (h : i < 64#usize) (v : Std.Array α 64#usize) :
    i.val < v.val.length := by rw [v.property]; exact h

theorem waits_forget_eq (wc : waits.WaitCopies) : waits.copies.forget wc =
    ok { wc with index := zeroed wc.index (wc.slots.val.take wc.len.val) } := by
  have h := loop_places (body := waits.copies.forget_loop.body)
    (fun k => { wc with index := zeroed wc.index (wc.slots.val.take k) })
    (fun c => (c.index, c.slots, c.records, c.len, c.sets, c.notifications, c.deadlines,
      c.changed, c.completion)) wc.len waits_stage_eq (fun _ _ => rfl) fun i h => by
      simp only [waits_records_eq, read_getD _ h 0#u32, lift, bind_ok, update_guard, next_eq h,
        zeroed_succ _ (copy_lt h _) 0#u32]
  rw [take_steps wc.slots.property] at h
  exact bind_of_eq h rfl

theorem waits_write_back_eq (wc : waits.WaitCopies) (w : waits.Waits) :
    waits.copies.write_back wc w = ok { w with
      records := stored w.records ((wc.slots.val.zip wc.records.val).take wc.len.val) } := by
  have h := loop_places (body := waits.copies.write_back_loop.body wc)
    (fun k => { w with records := stored w.records ((wc.slots.val.zip wc.records.val).take k) })
    id wc.len waits_stage_eq (fun _ _ => rfl) fun i h => by
      by_cases hs : ix (wc.slots.val.getD i.val 0#u32) < 256#usize <;>
        simp only [waits_records_eq, read_getD _ h 0#u32, read_getD _ h noWait, lift, bind_ok, hs,
          ↓reduceIte, index_mut_eq _ _ noWait, uncurry_apply_pair, set_getD, and_self, set_set,
          set_beyond, not_false_eq_true, next_eq h,
          stored_succ _ (copy_lt h _) (copy_lt h _) 0#u32 noWait]
  rw [take_steps (by simp)] at h
  exact h

theorem registrations_forget_eq (x : waits.WaitSetCopies) : waits.registrations.forget x =
    ok ⟨zeroed x.index ((setSlots x).take x.len.val), x.fields, 0#usize⟩ := by
  have h := loop_places (body := waits.registrations.forget_loop.body)
    (fun k => { x with index := zeroed x.index ((setSlots x).take k) })
    (fun c => (c.index, c.fields)) x.len waits_stage_eq (fun _ _ => rfl) fun i h => by
      simp only [waits_records_eq, read_getD _ h NO_SET, lift, bind_ok, update_guard, next_eq h,
        zeroed_succ _ (List.length_map _ ▸ copy_lt h _) NO_SET.thread.slot, List.getD_map]
  rw [take_steps (by simp)] at h
  exact bind_of_eq h rfl

/-- The four positions of a wait set written one by one. -/
theorem positions_eq (p q : Std.Array waits.Registration 4#usize) (d : waits.Registration) :
    (((p.set 0#usize (q.val.getD (0#usize : Usize).val d)).set 1#usize
      (q.val.getD (1#usize : Usize).val d)).set 2#usize (q.val.getD (2#usize : Usize).val d)).set
      3#usize (q.val.getD (3#usize : Usize).val d) = q := by
  have hp : p.val.length = 4 := p.property
  have hq : q.val.length = 4 := q.property
  simp only [Array.eq_iff, Array.set_val_eq]
  generalize p.val = l at hp
  generalize q.val = l' at hq
  match l, l', hp, hq with
  | [_, _, _, _], [_, _, _, _], _, _ => rfl

theorem registrations_write_back_eq (x : waits.WaitSetCopies)
    (sets : Std.Array waits.WaitSet 256#usize) : waits.registrations.write_back x sets =
      ok (stored sets (((setSlots x).zip x.fields.val).take x.len.val)) := by
  have h (p : Std.Array waits.Registration 4#usize) (i : Usize) (hi : i < 4#usize) :=
    And.intro (read_getD p hi ⟨none⟩) (update_eq p hi)
  have h0 := fun p => h p 0#usize (show 0 < 4 by omega)
  have h1 := fun p => h p 1#usize (show 1 < 4 by omega)
  have h2 := fun p => h p 2#usize (show 2 < 4 by omega)
  have h3 := fun p => h p 3#usize (show 3 < 4 by omega)
  have h := loop_places (body := waits.registrations.write_back_loop.body x)
    (fun k => stored sets (((setSlots x).zip x.fields.val).take k)) id x.len waits_stage_eq
    (fun _ _ => rfl) fun i h => by
      by_cases hs : ix (x.fields.val.getD i.val NO_SET).thread.slot < 256#usize <;>
        simp only [waits_records_eq, read_getD _ h NO_SET, lift, bind_ok, hs, ↓reduceIte,
          index_mut_eq _ _ NO_SET, uncurry_apply_pair, h0, h1, h2, h3, set_getD, and_self,
          set_set, positions_eq, set_beyond, not_false_eq_true, next_eq h,
          stored_succ _ (List.length_map _ ▸ copy_lt h _) (copy_lt h _) NO_SET.thread.slot NO_SET,
          List.getD_map]
  rw [take_steps (by simp)] at h
  exact h

/-- A notification that no thread waits on. -/
def noNotice : waits.Notification := ⟨NOREF, 0#u64, ⟨none, none⟩, ⟨none, none⟩⟩

theorem notifications_forget_eq (x : waits.NotificationCopies) : waits.notifications.forget x =
    ok ⟨zeroed x.index ((noticeSlots x).take x.len.val), x.fields, 0#usize⟩ := by
  have h := loop_places (body := waits.notifications.forget_loop.body)
    (fun k => { x with index := zeroed x.index ((noticeSlots x).take k) })
    (fun c => (c.index, c.fields)) x.len waits_stage_eq (fun _ _ => rfl) fun i h => by
      simp only [waits_notifications_eq, read_getD _ h noNotice, lift, bind_ok, update_guard,
        next_eq h, zeroed_succ _ (List.length_map _ ▸ copy_lt h _) noNotice.object.slot,
        List.getD_map]
  rw [take_steps (by simp)] at h
  exact bind_of_eq h rfl

theorem notifications_write_back_eq (x : waits.NotificationCopies) (n : waits.Notifications) :
    waits.notifications.write_back x n =
      ok ⟨stored n.slots (((noticeSlots x).zip x.fields.val).take x.len.val)⟩ := by
  have h := loop_places (body := waits.notifications.write_back_loop.body x)
    (fun k => ⟨stored n.slots (((noticeSlots x).zip x.fields.val).take k)⟩) id x.len
    waits_stage_eq (fun _ _ => rfl) fun i h => by
      by_cases hs : ix (x.fields.val.getD i.val noNotice).object.slot < 256#usize <;>
        simp only [waits_notifications_eq, read_getD _ h noNotice, lift, bind_ok, hs, ↓reduceIte,
          update_eq, set_beyond, not_false_eq_true, next_eq h,
          stored_succ _ (List.length_map _ ▸ copy_lt h _) (copy_lt h _) noNotice.object.slot
            noNotice, List.getD_map]
  rw [take_steps (by simp)] at h
  exact h

theorem waits_discard_eq (wc : waits.WaitCopies) :
    waits.copies.WaitCopies.discard wc = ok (waitsEmptied wc) := by
  simp only [waits.copies.WaitCopies.discard, waits_forget_eq, registrations_forget_eq,
    notifications_forget_eq, bind_ok, waitsEmptied]

theorem waits_commit_eq (wc : waits.WaitCopies) (w : waits.Waits) :
    waits.copies.WaitCopies.commit wc w =
      ok (wc.completion, waitsEmptied wc, waitsWritten w wc) := by
  unfold waits.copies.WaitCopies.commit waitsWritten
  cases wc.changed <;>
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair, waits_write_back_eq,
      registrations_write_back_eq, notifications_write_back_eq, waits_discard_eq, waitsEmptied]

variable {w : waits.Waits} {wc : waits.WaitCopies} (h : WaitsShaped wc)
include h

theorem rawWait_commit (i : Nat) :
    rawWait (waitsWritten w wc) (waitsEmptied wc) i = rawWait w wc i :=
  raw_written h.1 wc.slots.property _ _ _ i _

theorem rawSet_commit (i : Nat) :
    rawSet (waitsWritten w wc) (waitsEmptied wc) i = rawSet w wc i :=
  raw_written h.2.1 (by simp) _ _ _ i _

theorem notice_commit (i : Nat) (d : waits.Notification) :
    rawAt (placeOf (waitsEmptied wc).notifications.index i)
        (waitsWritten w wc).notifications.slots.val
        (waitsEmptied wc).notifications.fields.val i d =
      rawAt (placeOf wc.notifications.index i) w.notifications.slots.val
        wc.notifications.fields.val i d :=
  raw_written h.2.2 (by simp) _ _ _ i _

/-- No copy is left. -/
theorem waitsEmptied_rest :
    WaitsShaped (waitsEmptied wc) ∧ ∀ B, WaitsStaged (waitsEmptied wc) B := by
  have h1 := zeroed_rest h.1 wc.slots.property
  have h2 := zeroed_rest h.2.1 (by simp)
  have h3 := zeroed_rest h.2.2 (by simp)
  exact ⟨⟨rest_shaped h1 _, rest_shaped h2 _, rest_shaped h3 _⟩,
    fun B => ⟨fun i hi => (hi.elim (· (h1 i)) (· (h2 i))).elim, fun i hi => (hi (h3 i)).elim⟩⟩

end Waits

/-! ## The scheduling states -/

section Run

theorem run_record_eq (q : scheduler.RunQueues) :
    scheduler.copies.record q = ok q.copies.record := rfl

theorem run_empty_eq (q : scheduler.RunQueues) (write : Bool) :
    scheduler.copies.empty_copies q write = ok (runEmptied q write) := by
  have h := loop_places (body := scheduler.copies.empty_copies_loop.body write)
    (fun k => { q with
      states := if write then
          stored q.states ((q.copies.slots.val.zip q.copies.states.val).take k)
        else q.states
      copies := { q.copies with «at» := zeroed q.copies.at (q.copies.slots.val.take k) } })
    (fun q => (q.slice, q.record, q.states, q.copies.record, q.copies.at, q.copies.slots,
      q.copies.states)) q.copies.len run_stage_eq (fun _ _ => rfl) fun i h => by
      by_cases hs : ix (q.copies.slots.val.getD i.val 0#u32) < 256#usize <;> cases write <;>
        simp only [run_records_eq, read_getD _ h 0#u32, read_getD _ h NEW_STATE, lift, bind_ok, hs,
          Bool.false_eq_true, ↓reduceIte, update_eq, set_beyond, not_false_eq_true,
          uncurry_apply_pair, next_eq h, zeroed_succ _ (copy_lt h _) 0#u32,
          stored_succ _ (copy_lt h _) (copy_lt h _) 0#u32 NEW_STATE]
  rw [take_steps q.copies.slots.property, take_steps (by simp)] at h
  cases write <;> exact bind_of_eq h rfl

theorem run_copies_commit_eq (q : scheduler.RunQueues) :
    scheduler.copies.commit q = ok (runWritten q) := run_empty_eq _ true

theorem run_commit_eq (q : scheduler.RunQueues) :
    scheduler.RunQueues.commit q = ok (runWritten q) := run_empty_eq _ true

variable {q : scheduler.RunQueues} (h : RunShaped q)
include h

theorem rawState_commit (i : Nat) : rawState (runWritten q) i = rawState q i :=
  raw_written h q.copies.slots.property _ _ _ i _

/-- No copy of a state is left. -/
theorem runWritten_rest : RunShaped (runWritten q) ∧ ∀ B, RunStaged (runWritten q) B :=
  have h0 := zeroed_rest h q.copies.slots.property
  ⟨rest_shaped h0 _, fun _ i hi => (hi (h0 i)).elim⟩

end Run

end Krepi.Proofs.Ipc.Refinement.CopiesLemmas
