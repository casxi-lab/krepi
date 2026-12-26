module

public import Krepi.Proofs.Waits.Refinement.ViewLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Waits: the copies, the notifications and the deadline table

Each function of the code that reads or writes a wait record or a notification through its copy,
or the ends of the deadline table, as one equation `f a = ok v` over the view `viewOf w wc` and
the store `copies w`: a write that finds all 64 places taken is a path of the equation. The five
that access the copies themselves have an equation without a premise (`queue_all`, `wait_at_all`,
`copy_of_eq`, `notification_at_all`, `set_notification_all`), in which an index entry beyond the
copies is an access out of bounds; the others need the shape of the copies alone. The walk of the
deadline table ends after 256 steps whatever its links are (`last_not_later_loop_eq`).

`Stable S P q` says that the writes of the operations on the queue `q` keep `P`; so the shape
holds of every intermediate copy (`shaped_stable`), and the deadline table shares nothing with the
wait sets and the notifications (`parts_stable`).
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open KrepiGen.Waits
open Krepi.Statements.Waits
open Krepi.Statements.Waits.Objects (refOf)
open Krepi.Proofs.Waits.Refinement.ObjectsLemmas (scalarOf eq_scalarOf cast_eq_scalarOf)
open Krepi.Proofs.Waits.Refinement.CopiesLemmas
open Krepi.Proofs.Waits.Refinement.ViewLemmas

namespace Krepi.Proofs.Waits.Refinement.CodeLemmas

/-! ## Constants of the code -/

theorem waits_records_eq : waits.RECORDS = 256#usize := by unfold waits.RECORDS; rfl

theorem waits_notifications_eq : waits.NOTIFICATIONS = 256#usize := by
  unfold waits.NOTIFICATIONS; rfl

theorem waits_stage_eq : waits.STAGE = 64#usize := by
  unfold waits.STAGE objects.WRITE_SET_CAPACITY; rfl

theorem waits_unlinked_eq : waits.copies.UNLINKED = UNLINKED := by
  unfold waits.copies.UNLINKED; rfl

theorem waits_new_eq : waits.copies.NEW = NEW := by
  unfold waits.copies.NEW waits.copies.UNLINKED; rfl

theorem waits_cleared_eq : waits.notifications.CLEARED = CLEARED := by
  unfold waits.notifications.CLEARED waits.notifications.NO_THREAD; rfl

theorem waits_table_eq : waits.queues.TABLE = 6287387181304512512#u64 := by
  unfold waits.queues.TABLE; rfl

/-! ## Stores -/

section Stores

variable (w : waits.Waits) (wc : waits.WaitCopies)

theorem copies_put (i : U32) (x : waits.WaitRecord) : (copies w).put wc i x =
    if HasPlace wc.index wc.len.val i.val then withWait wc i x else wc := rfl

theorem copies_putNotice (n : waits.Notification) : (copies w).putNotice wc n =
    if HasPlace wc.notifications.index wc.notifications.len.val n.object.slot.val then
      withNotice wc n else wc := rfl

theorem copies_putSet (r : objects.ObjectRef) (h : Nat → Option waits.Registered) :
    (copies w).putSet wc r h =
      if HasPlace wc.sets.index wc.sets.len.val r.slot.val then withSet wc r h else wc := rfl

/-- The entry of the index for a new copy, the number of the copies then. -/
theorem new_entry {n : Usize} (h : n.val < 64) :
    UScalar.cast .U8 (scalarOf .Usize (n.val + 1)) = scalarOf .U8 (n.val + 1) := by
  rw [cast_eq_scalarOf, place_val (by omega)]

end Stores

/-! ## What the writes of a queue keep -/

section Stable

variable {σ : Type}

/-- `P` stays under each write that the operations on the queue `q` make: of a record always, of
the ends of the deadline table for that queue, and of the others for those of a notification. -/
structure Stable (S : Store σ) (P : σ → Prop) (q : waits.Queue) : Prop where
  put : ∀ c i x, P c → P (S.put c i x)
  ends : q = .Deadlines → ∀ c e, P c → P (S.putEnds c e)
  notice : q ≠ .Deadlines → ∀ c n, P c → P (S.putNotice c n)
  set : q ≠ .Deadlines → ∀ c r f, P c → P (S.putSet c r f)

namespace Stable

variable {S : Store σ} {P : σ → Prop} {q : waits.Queue} {c : σ}

section One

variable (hs : Stable S P q) (h : P c)
include hs h

theorem setEnds (e : waits.Ends) : P (ViewLemmas.setEnds S c q e) := by
  cases q with
  | Deadlines => exact hs.ends rfl _ _ h
  | Waiters | Direct => exact hs.notice nofun _ _ h

theorem setLinks (i : U32) (l : waits.Links) : P (ViewLemmas.setLinks S c q i l) := by
  cases q with
  | Direct | Deadlines => exact hs.put _ _ _ h
  | Waiters o =>
    unfold ViewLemmas.setLinks setRegLinks
    dsimp only
    split
    · split
      · exact h
      · exact hs.set nofun _ _ _ h
    · exact hs.put _ _ _ h

theorem setNext (p n : Option U32) : P (ViewLemmas.setNext S c q p n) := by
  cases p with
  | none => exact hs.setEnds h _
  | some => exact hs.setLinks h _ _

theorem setPrev (n p : Option U32) : P (ViewLemmas.setPrev S c q n p) := by
  cases n with
  | none => exact hs.setEnds h _
  | some => exact hs.setLinks h _ _

theorem splice (p n u v : Option U32) (t : U32) (l : waits.Links) :
    P (ViewLemmas.splice S c q p n u v t l) :=
  hs.setLinks (hs.setPrev (hs.setNext h _ _) _ _) _ _

theorem join (l : waits.Links) (i : U32) : P (ViewLemmas.join S c q l i) := hs.splice h ..

theorem leave (i : U32) : P (ViewLemmas.leave S c q i) := hs.splice h ..

end One

/-- The beginning of a wait writes its record and the deadline table. -/
theorem start (hs : Stable S P .Deadlines) (h : P c) (x : waits.Wait)
    (place : Option waits.Links) : P (ViewLemmas.start S c x place) := by
  cases place with
  | none => exact hs.put _ _ _ (hs.put _ _ _ h)
  | some => exact hs.join (hs.put _ _ _ (hs.put _ _ _ h)) _ _

section All

variable (hs : ∀ q, Stable S P q) (h : P c)
include hs h

theorem putHeld (r : objects.ObjectRef) (p : Nat) (x : Option waits.Registered) :
    P (ViewLemmas.putHeld S c r p x) :=
  (hs (.Waiters r)).set nofun _ _ _ h

theorem leaveAt (r : objects.ObjectRef) (p : Nat) : P (ViewLemmas.leaveAt S c r p) := by
  unfold ViewLemmas.leaveAt
  split
  · exact h
  · exact (hs _).leave h _

theorem leaveSources (r : objects.ObjectRef) (ps : List Nat) :
    P (ViewLemmas.leaveSources S c r ps) := by
  induction ps generalizing c with
  | nil => exact h
  | cons p ps ih => exact ih (leaveAt hs h r p)

theorem clear (r : objects.ObjectRef) (a : Std.Array Bool 4#usize) (ps : List Nat) :
    P (ViewLemmas.clear S c r a ps) := by
  induction ps generalizing c with
  | nil => exact h
  | cons p ps ih =>
    refine ih (c := if marked a p then _ else c) ?_
    split
    · exact putHeld hs h r p none
    · exact h

theorem leaveCells (x : waits.Wait) : P (ViewLemmas.leaveCells S c x) := by
  unfold ViewLemmas.leaveCells
  split
  · exact (hs _).leave ((hs _).leave h _) _
  · exact leaveSources hs h _ _
  · exact h

theorem leaveQueues (x : waits.Wait) : P (ViewLemmas.leaveQueues S c x) := by
  unfold ViewLemmas.leaveQueues
  split
  · exact leaveCells hs h x
  · exact (hs _).leave (leaveCells hs h x) _

end All

/-- The end of a wait, for a `P` that its queues of a source and its removed positions keep. -/
theorem finish (hs : Stable S P .Deadlines) (hd : ∀ c o, P c → P (S.putDone c o))
    {x : waits.Wait} {e : waits.Ending} (hc : P (ViewLemmas.leaveCells S c x))
    (hr : ∀ c, P c → P (ViewLemmas.clear S c x.thread e.removed (List.range 4))) :
    P (ViewLemmas.finish S c x e) := by
  refine hd _ _ (hs.put _ _ _ (hr _ ?_))
  unfold ViewLemmas.leaveQueues
  split
  · exact hc
  · exact hs.leave hc _

end Stable

/-- Without a mark no position is freed. -/
theorem clear_noMarks (S : Store σ) (c : σ) (r : objects.ObjectRef) (ps : List Nat) :
    clear S c r noMarks ps = c := by
  have hm : ∀ p, marked noMarks p = false
    | 0 | 1 | 2 | 3 | _ + 4 => rfl
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [clear, List.foldl_cons, hm p, ite_eq_right Bool.false_ne_true]
    exact ih

variable (w : waits.Waits)

/-- Every write of the code keeps the shape of the copies. -/
theorem shaped_stable (q : waits.Queue) : Stable (copies w) WaitsShaped q where
  put c i x h := by
    rw [copies_put]
    split
    · next hp => exact ⟨(taken_slots h.1 hp).shaped, h.2⟩
    · exact h
  ends _ _ _ h := h
  notice _ c n h := by
    rw [copies_putNotice]
    split
    · next hp => exact ⟨h.1, h.2.1, (taken_fields h.2.2 hp rfl).shaped⟩
    · exact h
  set _ c r f h := by
    rw [copies_putSet]
    split
    · next hp => exact ⟨h.1, (taken_fields h.2.1 hp rfl).shaped, h.2.2⟩
    · exact h

/-- The writes of the deadline table leave the copies of wait sets and notifications. -/
theorem parts_stable (wc : waits.WaitCopies) : Stable (copies w)
    (fun c => c.sets = wc.sets ∧ c.notifications = wc.notifications) .Deadlines where
  put c i x h := by rw [copies_put]; split <;> exact h
  ends _ _ _ h := h
  notice h := absurd rfl h
  set h := absurd rfl h

end Stable

/-! ## Wait records -/

section Records

/-- The record that the code reads beyond its tables. -/
abbrev noWait : waits.WaitRecord := ⟨NEW, UNLINKED⟩

variable (w : waits.Waits) (wc : waits.WaitCopies)

theorem same_eq (a b : objects.ObjectRef) :
    waits.copies.same a b = ok (decide (refOf a = refOf b)) := same_refs a b

theorem slot_key_eq (i : U32) : waits.copies.slot_key i = ok (.Slot .Thread i) := rfl

theorem ends_eq :
    waits.copies.ends w wc = ok ((viewOf w wc).ends.first, (viewOf w wc).ends.last) := by
  unfold waits.copies.ends viewOf
  cases wc.changed <;> rfl

theorem set_ends_eq (a b : Option U32) :
    waits.copies.set_ends wc a b = ok ((copies w).putEnds wc ⟨a, b⟩) := rfl

/-- `Waits::queue` for all arguments. -/
theorem queue_all (i : U32) : waits.copies.Waits.queue w wc i =
    if placeOf wc.index i.val ≤ 64 then ok ((viewOf w wc).wait i.val).queue
    else fail .arrayOutOfBounds := by
  unfold waits.copies.Waits.queue
  rw [waits_records_eq, waits_unlinked_eq]
  exact read_all w.records wc.records i noWait (fun x => ok x.queue) fun _ => rfl

/-- `wait_at` for all arguments. -/
theorem wait_at_all (i : U32) : waits.copies.wait_at w wc i =
    if placeOf wc.index i.val ≤ 64 then ok ((viewOf w wc).wait i.val).wait
    else fail .arrayOutOfBounds := by
  unfold waits.copies.wait_at
  rw [waits_records_eq, waits_new_eq]
  exact read_all w.records wc.records i noWait (fun x => ok x.wait) fun _ => rfl

/-- `copy_of` for all arguments: the place of the copy of the slot, which it has or takes with the
record that the code reads there; nothing beyond the table and where the 64 copies are full. -/
theorem copy_of_eq (i : U32) : waits.copies.copy_of w wc i =
    ok (if HasPlace wc.index wc.len.val i.val then
      (some (scalarOf .Usize (placeTo wc.index wc.len.val i.val)),
        withWait wc i ((viewOf w wc).wait i.val)) else (none, wc)) := by
  unfold waits.copies.copy_of
  simp only [waits_records_eq, waits_stage_eq, lift, bind_ok]
  by_cases hi : i.val < 256
  · have hg : ¬UScalar.cast .Usize i ≥ 256#usize := Nat.not_le.2 (ix_lt hi)
    simp only [hg, ↓reduceIte, index_place wc.index hi, bind_ok, bne_iff_ne, ne_eq, place_zero,
      hi, true_and, HasPlace]
    by_cases h0 : placeOf wc.index i.val = 0
    · by_cases hl : wc.len ≥ 64#usize
      · have hl' : ¬wc.len.val < 64 := Nat.not_lt.2 hl
        simp only [h0, not_true_eq_false, ↓reduceIte, hl, hl', or_self]
      · have hl' : wc.len < 64#usize := Nat.not_le.1 hl
        have hn : wc.len.val < 64 := hl'
        have hr : scalarOf .Usize wc.len.val = wc.len := (eq_scalarOf rfl).symm
        simp only [h0, not_true_eq_false, ↓reduceIte, hl, hn, or_true, update_eq _ hl',
          read_getD w.records (ix_lt hi) noWait, index_mut_eq _ hl' noWait,
          bind_ok, uncurry_apply_pair, next_eq (show wc.len.val < 256 by omega), new_entry hn,
          update_eq _ (ix_lt hi), set_set, set_getD, hl', and_self, withWait, takeIndex,
          takeSlots, takeLen, placeTo, hr, viewOf, rawWait, rawAt, ix_val]
    · obtain ⟨x, hx, hc⟩ := place_sub h0
      simp only [h0, not_false_eq_true, ↓reduceIte, hx, bind_ok, hc, true_or, withWait,
        takeIndex, takeSlots, takeLen, placeTo, viewOf, rawWait, rawAt]
      have hp : placeOf wc.index i.val - 1 ≤ 256 :=
        Nat.le_trans (Nat.sub_le _ _) (Nat.le_of_lt (wc.index.val.getD i.val 0#u8).hmax)
      rw [← congrArg (wc.records.val.getD · _) (place_val hp), set_self]
  · have hg : UScalar.cast .Usize i ≥ 256#usize :=
      show 256 ≤ (ix i).val from ix_val i ▸ Nat.not_lt.1 hi
    simp only [hg, ↓reduceIte, hi, HasPlace, false_and]

variable {w wc} (h : WaitsShaped wc)
include h

theorem queue_eq (i : U32) :
    waits.copies.Waits.queue w wc i = ok ((viewOf w wc).wait i.val).queue :=
  (queue_all w wc i).trans (ite_eq_left (place_le h.1 _))

theorem wait_at_eq (i : U32) :
    waits.copies.wait_at w wc i = ok ((viewOf w wc).wait i.val).wait :=
  (wait_at_all w wc i).trans (ite_eq_left (place_le h.1 _))

theorem wait_of_eq (r : objects.ObjectRef) :
    waits.copies.wait_of w wc r = ok ((viewOf w wc).waitOf r) := by
  simp only [waits.copies.wait_of, wait_at_eq h, bind_ok, same_eq, waits_new_eq, View.waitOf,
    decide_eq_true_eq]
  split <;> rfl

omit h in
/-- The write of an item at the place that a slot has taken. -/
theorem write_taken (h : WaitsShaped wc) {i : U32} (hp : HasPlace wc.index wc.len.val i.val)
    (x : waits.WaitRecord) :
    Array.index_mut_usize (withWait wc i x).records
        (scalarOf .Usize (placeTo wc.index wc.len.val i.val)) =
      ok (x, fun y => (withWait wc i y).records) := by
  have hk := placeTo_lt h.1 hp
  have hk' : scalarOf .Usize (placeTo wc.index wc.len.val i.val) < 64#usize :=
    show (scalarOf .Usize (placeTo wc.index wc.len.val i.val)).val < 64 by
      rw [place_val (by omega)]; exact hk
  rw [index_mut_eq _ hk' x]
  simp only [withWait, set_getD, hk', and_self, ↓reduceIte]
  exact congrArg (fun f => ok (x, f)) (funext fun y => set_set _ _ _ _)

/-- `set_queue`: the links of a slot in the queue of its source, the rest of its record as the code
reads it. -/
theorem set_queue_eq (i : U32) (l : waits.Links) : waits.copies.WaitCopies.set_queue wc w i l =
    ok ((copies w).put wc i { (viewOf w wc).wait i.val with queue := l }) := by
  unfold waits.copies.WaitCopies.set_queue
  rw [copy_of_eq, copies_put]
  by_cases hp : HasPlace wc.index wc.len.val i.val
  · simp only [ite_eq_left hp, bind_ok, uncurry_apply_pair, write_taken h hp]; rfl
  · simp only [ite_eq_right hp, bind_ok, uncurry_apply_pair]

/-- `set_wait`: the wait of a slot, its links in the queue of its source as they were. -/
theorem set_wait_eq (i : U32) (x : waits.Wait) : waits.copies.set_wait w wc i x =
    ok ((copies w).put wc i { (viewOf w wc).wait i.val with wait := x }) := by
  unfold waits.copies.set_wait
  rw [copy_of_eq, copies_put]
  by_cases hp : HasPlace wc.index wc.len.val i.val
  · simp only [ite_eq_left hp, bind_ok, uncurry_apply_pair, write_taken h hp]; rfl
  · simp only [ite_eq_right hp, bind_ok, uncurry_apply_pair]

end Records

/-! ## Notifications -/

section Notifications

variable (w : waits.Waits) (wc : waits.WaitCopies)

theorem notification_key_eq (i : U32) :
    waits.notifications.notification_key i = ok (.Slot .Notification i) := rfl

/-- `notification_at` for all arguments. -/
theorem notification_at_all (i : U32) : waits.notifications.notification_at w wc i =
    if placeOf wc.notifications.index i.val ≤ 64 then ok ((viewOf w wc).notice i.val)
    else fail .arrayOutOfBounds := by
  unfold waits.notifications.notification_at
  rw [waits_notifications_eq, waits_cleared_eq]
  refine Eq.trans ?_ (read_all w.notifications.slots wc.notifications.fields i CLEARED ok
    fun _ => rfl)
  simp only [Aeneas.Std.bind_pure]

/-- `set_notification` for all arguments; the write is lost beyond the table and where the 64
copies are full. -/
theorem set_notification_all (n : waits.Notification) :
    waits.notifications.set_notification wc n =
      if placeOf wc.notifications.index n.object.slot.val ≤ 64 then
        ok ((copies w).putNotice wc n) else fail .arrayOutOfBounds := by
  obtain ⟨i, hn⟩ : ∃ i, i = n.object.slot := ⟨_, rfl⟩
  unfold waits.notifications.set_notification
  simp only [copies_putNotice, withNotice, waits_notifications_eq, waits_stage_eq, lift, bind_ok,
    ← hn]
  by_cases hi : i.val < 256
  · have hg : ¬UScalar.cast .Usize i ≥ 256#usize := Nat.not_le.2 (ix_lt hi)
    simp only [hg, ↓reduceIte, index_place _ hi, bind_ok, bne_iff_ne, ne_eq, place_zero,
      hi, true_and, HasPlace]
    by_cases h0 : placeOf wc.notifications.index i.val = 0
    · by_cases hl : wc.notifications.len < 64#usize
      · have hl' : wc.notifications.len.val < 64 := hl
        have hr : scalarOf .Usize wc.notifications.len.val = wc.notifications.len :=
          (eq_scalarOf rfl).symm
        simp only [h0, not_true_eq_false, ↓reduceIte, hl, hl', or_true, Nat.zero_le,
          update_eq _ hl, update_eq _ (ix_lt hi), bind_ok,
          next_eq (show wc.notifications.len.val < 256 by omega), new_entry hl', takeIndex,
          takeLen, placeTo, hr]
      · have hl' : ¬wc.notifications.len.val < 64 := hl
        simp only [h0, not_true_eq_false, ↓reduceIte, hl, hl', or_self, Nat.zero_le]
    · obtain ⟨x, hx, hc⟩ := place_sub h0
      have hm : placeOf wc.notifications.index i.val < 256 :=
        (wc.notifications.index.val.getD i.val 0#u8).hmax
      have hv := place_val (k := placeOf wc.notifications.index i.val - 1) (by omega)
      have hk : scalarOf .Usize (placeOf wc.notifications.index i.val - 1) < 64#usize ↔
          placeOf wc.notifications.index i.val ≤ 64 :=
        show (scalarOf .Usize (placeOf wc.notifications.index i.val - 1)).val < 64 ↔ _ by
          rw [hv]; omega
      simp only [h0, not_false_eq_true, ↓reduceIte, hx, bind_ok, hc, true_or, update_total, hk,
        takeIndex, takeLen, placeTo]
      split
      · exact bind_ok _ _
      · exact bind_fail _ _
  · have hg : UScalar.cast .Usize i ≥ 256#usize :=
      show 256 ≤ (ix i).val from ix_val i ▸ Nat.not_lt.1 hi
    have h0 : placeOf wc.notifications.index i.val = 0 :=
      Decidable.byContradiction fun hn => hi (placeOf_lt hn)
    simp only [hg, h0, ↓reduceIte, hi, HasPlace, false_and, Nat.zero_le]

variable {w wc} (h : WaitsShaped wc)
include h

theorem notification_at_eq (i : U32) :
    waits.notifications.notification_at w wc i = ok ((viewOf w wc).notice i.val) :=
  (notification_at_all w wc i).trans (ite_eq_left (place_le h.2.2 _))

theorem set_notification_eq (n : waits.Notification) :
    waits.notifications.set_notification wc n = ok ((copies w).putNotice wc n) :=
  (set_notification_all w wc n).trans (ite_eq_left (place_le h.2.2 _))

theorem notification_of_eq (o : objects.ObjectRef) :
    waits.notifications.notification_of w wc o = ok ((viewOf w wc).noticeOf o) := by
  simp only [waits.notifications.notification_of, notification_at_eq h, bind_ok, same_eq,
    waits_cleared_eq, View.noticeOf, decide_eq_true_eq]
  split <;> rfl

theorem set_word_eq (o : objects.ObjectRef) (x : U64) :
    waits.notifications.set_word w wc o x =
      ok ((copies w).putNotice wc { (viewOf w wc).noticeOf o with word := x }) := by
  simp only [waits.notifications.set_word, notification_of_eq h, bind_ok,
    set_notification_eq (w := w) h]

end Notifications

/-! ## The deadline table -/

section Deadlines

theorem place_in_eq (x : waits.Wait) : waits.deadlines.place_in x =
    ok (if x.deadline = 0#u64 then none else some x.deadlines) := by
  unfold waits.deadlines.place_in
  split <;> rfl

theorem keys_eq (place : Option waits.Links) (i : U32) :
    waits.deadlines.keys place i = ok (tableKeys place i) := by
  have hn : ∀ n, waits.queues.neighbour_key .Deadlines n = ok (neighbour .Deadlines n)
    | none => congrArg (fun x => ok (objects.WriteKey.Other x)) waits_table_eq
    | some _ => rfl
  cases place <;> simp only [waits.deadlines.keys, slot_key_eq, waits.queues.neighbour_keys, hn,
    bind_ok, make_read0, make_read1, tableKeys]

/-- The walk visits at most `n` threads, whatever the links are. -/
theorem back_length (V : View) (n : Nat) (cur : Option U32) : (V.back n cur).length ≤ n := by
  induction n generalizing cur with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    cases cur with
    | none => exact Nat.zero_le _
    | some j => exact Nat.succ_le_succ (ih _)

variable {w : waits.Waits} {wc : waits.WaitCopies} (h : WaitsShaped wc)
include h

/-- The loop of `last_not_later` from any thread `cur` after `n` of its 256 steps. -/
theorem last_not_later_loop_eq (d : U64) (cur : Option U32) (n : Usize) :
    waits.deadlines.last_not_later_loop w wc d cur n =
      ok ((viewOf w wc).notLater d (256 - n.val) cur) := by
  unfold waits.deadlines.last_not_later_loop
  obtain ⟨m, hm⟩ : ∃ m, m = 256 - n.val := ⟨_, rfl⟩
  rw [← hm]
  induction m generalizing cur n with
  | zero =>
    have hn : ¬n < 256#usize := show ¬n.val < 256 by omega
    rw [loop]
    simp only [waits.deadlines.last_not_later_loop.body, waits_records_eq, hn, ↓reduceIte, bind_ok]
    rfl
  | succ m ih =>
    have hn : n < 256#usize := show n.val < 256 by omega
    rw [loop]
    cases cur with
    | none =>
      simp only [waits.deadlines.last_not_later_loop.body, waits_records_eq, hn, ↓reduceIte, bind_ok]
      rfl
    | some j =>
      have hv := place_val (k := n.val + 1) (by omega)
      have hb : waits.deadlines.last_not_later_loop.body w wc d (some j) n =
          if ((viewOf w wc).wait j.val).wait.deadline ≤ d then ok (.done (some j)) else
            ok (.cont (((viewOf w wc).wait j.val).wait.deadlines.prev,
              scalarOf .Usize (n.val + 1))) := by
        simp only [waits.deadlines.last_not_later_loop.body, waits_records_eq, hn, ↓reduceIte,
          wait_at_eq h, bind_ok, next_eq hn]
      by_cases hd : ((viewOf w wc).wait j.val).wait.deadline ≤ d
      · simp only [hb, hd, ↓reduceIte, bind_ok, View.notLater, View.back, List.find?_cons,
          decide_true]
      · simp only [hb, hd, ↓reduceIte, bind_ok, View.notLater, View.back, List.find?_cons,
          decide_false]
        exact ih _ _ (by omega)

theorem last_not_later_eq (d : U64) : waits.deadlines.last_not_later w wc d =
    ok ((viewOf w wc).notLater d 256 (viewOf w wc).ends.last) := by
  simp only [waits.deadlines.last_not_later, ends_eq, bind_ok, uncurry_apply_pair,
    last_not_later_loop_eq h]
  rfl

/-- `place_of`: behind the last thread whose deadline is not later than `d`. -/
theorem place_of_eq (d : U64) :
    waits.deadlines.place_of w wc d = ok ((viewOf w wc).placeFor d) := by
  have ha : ∀ n, waits.queues.after w wc .Deadlines n = ok ((viewOf w wc).after .Deadlines n) := by
    intro n
    cases n <;> simp only [waits.queues.after, waits.queues.ends_of, waits.queues.links_in,
      ends_eq, wait_at_eq h, bind_ok, uncurry_apply_pair, View.after, View.endsIn, View.links]
  simp only [waits.deadlines.place_of, last_not_later_eq h, bind_ok, ha, View.placeFor]
  split <;> rfl

end Deadlines

end Krepi.Proofs.Waits.Refinement.CodeLemmas
