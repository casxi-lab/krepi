module

public import Krepi.Proofs.Ipc.Refinement.ChecksLemmas
public import Krepi.Proofs.Ipc.Refinement.PlacesLemmas
public import Krepi.Proofs.Ipc.Refinement.RelationLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Ipc.Refinement.CommitCopiesLemmas
import Krepi.Proofs.Ipc.Refinement.GrowthLemmas

/-!
# IPC: the copies of the endpoint and reply records

The functions of the module on its copies, each as one equation `f a = ok v`:
the reads (`endpoint_of_eq` and `reply_of_eq`, with `endpointFor` and
`replyFor`), the writes (`set_endpoint_eq`, `set_reply_eq`) and the write-back
(`ipc_commit_eq`). Only those that read or write a copy ask for the shape of the
places. `set_endpoint_put` and `set_reply_put` are the writes as the entries use
them: one slot of the view is replaced. The second takes a list of keys, not a
buffer, so that a reply record can be written before its key is staged.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Ipc
open Krepi.Spec.Objects (Key WriteSet)
open Krepi.Statements.Ipc
open Krepi.Statements.Ipc.Objects (refOf)
open Krepi.Proofs.Objects.Refinement (spec_of_eq spec_iff)
open Krepi.Proofs.Ipc.Refinement.CapsLemmas (scalarOf eq_scalarOf cast_eq_scalarOf)
open Krepi.Proofs.Ipc.Refinement.CopiesLemmas Krepi.Proofs.Ipc.Refinement.RelationLemmas

namespace Krepi.Proofs.Ipc.Refinement.EntryLemmas

/-! ## Constants of the code -/

theorem ipc_records_eq : ipc.RECORDS = 256#usize := by unfold ipc.RECORDS; rfl

theorem ipc_stage_eq : ipc.STAGE = 64#usize := by
  unfold ipc.STAGE objects.WRITE_SET_CAPACITY; rfl

theorem ipc_cleared_eq : ipc.copies.CLEARED = CLEARED := by
  unfold ipc.copies.CLEARED ipc.copies.NOWHERE; rfl

theorem ipc_fresh_eq : ipc.copies.FRESH = FRESH := by
  have h : Std.Array.repeat 2#usize 0#u64 = Std.Array.make 2#usize [0#u64, 0#u64] :=
    Std.Array.ext _ _ (by simp [List.replicate])
  rw [ipc.copies.FRESH, h, ipc.copies.NOWHERE]; rfl

/-! ## Places -/

/-- The shape of the places of one table of copies. -/
abbrev ShapedPlaces (p : ipc.Places) : Prop := PlacesShaped p.index p.slots.val p.len.val

/-- A write of slot `i` finds a place. -/
abbrev FindsPlace (p : ipc.Places) (i : U32) : Prop := HasPlace p.index p.len.val i.val

/-- The place that it finds, as the code holds it. -/
def newPlace (p : ipc.Places) (i : U32) : Usize :=
  scalarOf .Usize (placeTo p.index p.len.val i.val)

/-- The places after slot `i` has taken its place. -/
def takePlace (p : ipc.Places) (i : U32) : ipc.Places :=
  ⟨takeIndex p.index p.len i, takeSlots p.index p.slots p.len i, takeLen p.index p.len i⟩

/-- The places with none taken, as a write-back and a discard leave them. -/
def freePlaces (p : ipc.Places) : ipc.Places :=
  ⟨zeroed p.index (p.slots.val.take p.len.val), p.slots, 0#usize⟩

/-- The place of the copy of a slot, if it has one. -/
theorem place_of_eq (p : ipc.Places) (i : U32) : ipc.copies.place_of p i =
    ok (if placeOf p.index i.val = 0 then none
      else some (scalarOf .Usize (placeOf p.index i.val - 1))) := by
  unfold ipc.copies.place_of
  simp only [ipc_records_eq, lift, bind_ok]
  by_cases hi : i.val < 256
  · have hg : ¬UScalar.cast .Usize i ≥ 256#usize := Nat.not_le.2 (ix_lt hi)
    simp only [hg, ↓reduceIte, index_place p.index hi, bind_ok, place_zero]
    by_cases h0 : placeOf p.index i.val = 0
    · simp only [h0, ↓reduceIte]
    · obtain ⟨x, hx, hc⟩ := place_sub h0
      simp only [h0, ↓reduceIte, hx, bind_ok, hc]
  · have hg : UScalar.cast .Usize i ≥ 256#usize :=
      show 256 ≤ (ix i).val from ix_val i ▸ Nat.not_lt.1 hi
    have h0 : placeOf p.index i.val = 0 := Decidable.byContradiction fun h => hi (placeOf_lt h)
    simp only [hg, h0, ↓reduceIte]

/-- The place of the copy of a slot, or a new one; and nothing changed where there
is no such slot and where the 64 copies are full. -/
theorem place_for_eq (p : ipc.Places) (i : U32) : ipc.copies.place_for p i =
    ok (if FindsPlace p i then (some (newPlace p i), takePlace p i) else (none, p)) := by
  unfold ipc.copies.place_for
  simp only [ipc_records_eq, ipc_stage_eq, lift, bind_ok]
  by_cases hi : i.val < 256
  · have hg : ¬UScalar.cast .Usize i ≥ 256#usize := Nat.not_le.2 (ix_lt hi)
    simp only [hg, ↓reduceIte, index_place p.index hi, bind_ok, bne_iff_ne, ne_eq, place_zero,
      hi, true_and, FindsPlace, HasPlace, newPlace, takePlace, takeIndex, takeSlots, takeLen,
      placeTo]
    by_cases h0 : placeOf p.index i.val = 0
    · by_cases hl : p.len ≥ 64#usize
      · have hl' : ¬p.len.val < 64 := Nat.not_lt.2 hl
        simp only [h0, not_true_eq_false, ↓reduceIte, hl, hl', or_self]
      · have hl' : p.len < 64#usize := Nat.not_le.1 hl
        have hn : p.len.val < 64 := hl'
        have hv : UScalar.cast .U8 (scalarOf .Usize (p.len.val + 1)) =
            scalarOf .U8 (p.len.val + 1) := by rw [cast_eq_scalarOf, place_val (by omega)]
        have hr : scalarOf .Usize p.len.val = p.len := (eq_scalarOf rfl).symm
        simp only [h0, not_true_eq_false, ↓reduceIte, hl, hn, or_true, update_eq _ hl', bind_ok,
          next_eq hl', hv, update_eq _ (ix_lt hi), hr]
    · obtain ⟨x, hx, hc⟩ := place_sub h0
      simp only [h0, not_false_eq_true, ↓reduceIte, hx, bind_ok, hc, true_or]
  · have hg : UScalar.cast .Usize i ≥ 256#usize :=
      show 256 ≤ (ix i).val from ix_val i ▸ Nat.not_lt.1 hi
    simp only [hg, ↓reduceIte, hi, FindsPlace, HasPlace, false_and]

theorem newPlace_lt {p : ipc.Places} {i : U32} (h : ShapedPlaces p) (hp : FindsPlace p i) :
    newPlace p i < 64#usize := by
  have hk := placeTo_lt h hp
  exact show (scalarOf .Usize _).val < 64 by rw [place_val (by omega)]; exact hk

/-! ## Reads -/

section Reads

variable {I : ipc.Ipc} {c : ipc.IpcCopies}

/-- The endpoint record that the code reads for the endpoint `r`. -/
def endpointFor (I : ipc.Ipc) (c : ipc.IpcCopies) (r : objects.ObjectRef) : ipc.Endpoint :=
  if refOf (rawEndpoint I c r.slot.val).endpoint = refOf r then rawEndpoint I c r.slot.val
  else { CLEARED with endpoint := r }

/-- The reply record that the code reads for the thread `r`. -/
def replyFor (I : ipc.Ipc) (c : ipc.IpcCopies) (r : objects.ObjectRef) : ipc.Reply :=
  if refOf (rawReply I c r.slot.val).thread = refOf r then rawReply I c r.slot.val
  else { FRESH with thread := r }

theorem endpointFor_endpoint (r : objects.ObjectRef) : (endpointFor I c r).endpoint = r := by
  unfold endpointFor; split
  · next h => exact refOf_inj.1 h
  · rfl

theorem replyFor_thread (r : objects.ObjectRef) : (replyFor I c r).thread = r := by
  unfold replyFor; split
  · next h => exact refOf_inj.1 h
  · rfl

/-- The read of slot `i` as `endpoint_at` and `reply_at` do it. -/
theorem read_place {α β : Type} {p : ipc.Places} (h : ShapedPlaces p) (t : Std.Array α 256#usize)
    (c : Std.Array α 64#usize) (i : U32) (d : α) (f : α → β) :
    (do
      let number ← lift (UScalar.cast .Usize i)
      if number ≥ 256#usize then ok (f d)
      else
        let o ← ipc.copies.place_of p i
        match o with
        | none => let x ← Array.index_usize t number
                  ok (f x)
        | some place =>
          let x ← Array.index_usize c place
          ok (f x)) = ok (f (rawAt (placeOf p.index i.val) t.val c.val i.val d)) := by
  rw [← read_eq h t c i d f, place_of_eq]
  simp only [lift, bind_ok]
  split
  · rfl
  · next hg =>
    have hi : i.val < 256 := ix_val i ▸ Nat.not_le.1 hg
    simp only [index_place p.index hi, bind_ok, place_zero]
    by_cases h0 : placeOf p.index i.val = 0
    · simp only [h0, ↓reduceIte]
    · obtain ⟨x, hx, hc⟩ := place_sub h0
      simp only [h0, ↓reduceIte, hx, bind_ok, hc]

theorem rawEndpoint_eq (i : Nat) : rawEndpoint I c i = ipc.EndpointRecord.fields
    (rawAt (placeOf c.endpoint_places.index i) I.endpoints.val c.endpoints.val i ⟨CLEARED⟩) :=
  rawAt_map ipc.EndpointRecord.fields _ _ _ i ⟨CLEARED⟩

theorem rawReply_eq (i : Nat) : rawReply I c i = ipc.ReplyRecord.fields
    (rawAt (placeOf c.reply_places.index i) I.replies.val c.replies.val i ⟨FRESH⟩) :=
  rawAt_map ipc.ReplyRecord.fields _ _ _ i ⟨FRESH⟩

theorem endpoint_at_eq (h : ShapedPlaces c.endpoint_places) (i : U32) :
    ipc.copies.endpoint_at I c i = ok (rawEndpoint I c i.val) := by
  unfold ipc.copies.endpoint_at
  rw [ipc_records_eq, ipc_cleared_eq, rawEndpoint_eq]
  exact read_place h I.endpoints c.endpoints i ⟨CLEARED⟩ (·.fields)

theorem reply_at_eq (h : ShapedPlaces c.reply_places) (i : U32) :
    ipc.copies.reply_at I c i = ok (rawReply I c i.val) := by
  unfold ipc.copies.reply_at
  rw [ipc_records_eq, ipc_fresh_eq, rawReply_eq]
  exact read_place h I.replies c.replies i ⟨FRESH⟩ (·.fields)

theorem endpoint_of_eq (h : ShapedPlaces c.endpoint_places) (r : objects.ObjectRef) :
    ipc.copies.endpoint_of I c r = ok (endpointFor I c r) := by
  simp only [ipc.copies.endpoint_of, endpoint_at_eq h, bind_ok, same_eq, ipc_cleared_eq,
    endpointFor, decide_eq_true_eq]
  split <;> rfl

theorem reply_of_eq (h : ShapedPlaces c.reply_places) (r : objects.ObjectRef) :
    ipc.copies.reply_of I c r = ok (replyFor I c r) := by
  simp only [ipc.copies.reply_of, reply_at_eq h, bind_ok, same_eq, ipc_fresh_eq,
    replyFor, decide_eq_true_eq]
  split <;> rfl

end Reads

/-! ## Writes -/

section Writes

variable {c : ipc.IpcCopies}

/-- The copies with the record `e` at the place that its slot takes. -/
def withEndpoint (c : ipc.IpcCopies) (e : ipc.Endpoint) : ipc.IpcCopies :=
  { c with
    endpoint_places := takePlace c.endpoint_places e.endpoint.slot
    endpoints := c.endpoints.set (newPlace c.endpoint_places e.endpoint.slot) ⟨e⟩ }

/-- The copies with the record `x` at the place that its slot takes. -/
def withReply (c : ipc.IpcCopies) (x : ipc.Reply) : ipc.IpcCopies :=
  { c with
    reply_places := takePlace c.reply_places x.thread.slot
    replies := c.replies.set (newPlace c.reply_places x.thread.slot) ⟨x⟩ }

/-- `set_endpoint`: a record that finds no place is lost. -/
theorem set_endpoint_eq (h : ShapedPlaces c.endpoint_places) (e : ipc.Endpoint) :
    ipc.copies.set_endpoint c e =
      ok (if FindsPlace c.endpoint_places e.endpoint.slot then withEndpoint c e else c) := by
  rw [ipc.copies.set_endpoint, place_for_eq]
  by_cases hp : FindsPlace c.endpoint_places e.endpoint.slot
  · simp only [ite_eq_left hp, bind_ok, uncurry_apply_pair, update_eq _ (newPlace_lt h hp),
      withEndpoint]
  · simp only [ite_eq_right hp, bind_ok, uncurry_apply_pair]

/-- `set_reply`: a record that finds no place is lost. -/
theorem set_reply_eq (h : ShapedPlaces c.reply_places) (x : ipc.Reply) :
    ipc.copies.set_reply c x =
      ok (if FindsPlace c.reply_places x.thread.slot then withReply c x else c) := by
  rw [ipc.copies.set_reply, place_for_eq]
  by_cases hp : FindsPlace c.reply_places x.thread.slot
  · simp only [ite_eq_left hp, bind_ok, uncurry_apply_pair, update_eq _ (newPlace_lt h hp),
      withReply]
  · simp only [ite_eq_right hp, bind_ok, uncurry_apply_pair]

theorem rawEndpoint_with (h : ShapedPlaces c.endpoint_places) {e : ipc.Endpoint}
    (hp : FindsPlace c.endpoint_places e.endpoint.slot) (I : ipc.Ipc) :
    rawEndpoint I (withEndpoint c e) = put (rawEndpoint I c) e.endpoint.slot.val e := by
  funext j
  simp only [put, hp.1, and_true, rawEndpoint_eq]
  refine (congrArg ipc.EndpointRecord.fields
    (rawAt_taken h hp (taken h hp) _ _ ⟨e⟩ j _)).trans ?_
  split <;> rfl

theorem rawReply_with (h : ShapedPlaces c.reply_places) {x : ipc.Reply}
    (hp : FindsPlace c.reply_places x.thread.slot) (I : ipc.Ipc) :
    rawReply I (withReply c x) = put (rawReply I c) x.thread.slot.val x := by
  funext j
  simp only [put, hp.1, and_true, rawReply_eq]
  refine (congrArg ipc.ReplyRecord.fields (rawAt_taken h hp (taken h hp) _ _ ⟨x⟩ j _)).trans ?_
  split <;> rfl

end Writes

/-! ## Writes under a key -/

section Held

variable {c : ipc.IpcCopies} {K : List Key} {B : WriteSet}

/-- The list names at most 64 keys, so the copies have a place for each. -/
def Few (K : List Key) : Prop := ∃ L : List Key, L.length ≤ 64 ∧ ∀ k ∈ K, k ∈ L

/-- The keys of a buffer. -/
theorem few_keys {t : objects.ObjectTable} {ws : objects.WriteSet} (h : Buffered t ws B) :
    Few B.keys :=
  ⟨B.keys, Nat.le_trans (Nat.le_of_eq (List.length_map _)) h.formed.1, fun _ => id⟩

/-- The keys of a buffer and those that it has room for. -/
theorem few_room {n : Nat} (h : Room B K n) : Few (K ++ B.keys) := by
  refine ⟨(K.filter (· ∉ B.keys)).eraseDups ++ B.keys, ?_, fun k hk => ?_⟩
  · have hl : B.keys.length = B.entries.length := List.length_map _
    have h : B.entries.length + _ + n ≤ 64 := h
    rw [List.length_append, hl]
    unfold newKeys at h
    omega
  · simp only [List.mem_append, List.mem_eraseDups, List.mem_filter, decide_eq_true_eq] at hk ⊢
    tauto

/-- The places keep their shape, and the key of each slot with a copy is in `K`. -/
structure PlacesHeld (p : ipc.Places) (key : Nat → Key) (K : List Key) : Prop where
  shaped : ShapedPlaces p
  key : ∀ i, placeOf p.index i ≠ 0 → key i ∈ K

/-- A write under one of the keys finds a place, and the places stay held. -/
theorem PlacesHeld.take {p : ipc.Places} {key : Nat → Key} (h : PlacesHeld p key K)
    (hK : Function.Injective key) (hF : Few K) {i : U32} (hi : i.val < 256)
    (hk : key i.val ∈ K) : FindsPlace p i ∧ PlacesHeld (takePlace p i) key K := by
  obtain ⟨L, hl, hs⟩ := hF
  have he : (⟨L.map fun k => (k, .none)⟩ : WriteSet).keys = L := by
    rw [WriteSet.keys, List.map_map]; exact List.map_id L
  have hp : FindsPlace p i := places_room (B := ⟨L.map fun k => (k, .none)⟩) hK h.shaped
    (fun j hj => by rw [he]; exact hs _ (h.key j hj))
    (Nat.le_trans (Nat.le_of_eq (List.length_map _)) hl) hi (by rw [he]; exact hs _ hk)
  have ht := taken h.shaped hp
  refine ⟨hp, ht.shaped, fun j hj => ?_⟩
  rcases (ht.ne_zero j).1 hj with rfl | hj
  · exact hk
  · exact h.key j hj

/-- `set_endpoint` under the key of the endpoint, of copies whose reply records
nothing is known of. -/
theorem set_endpoint_kept (hF : Few K) (h : PlacesHeld c.endpoint_places E K) (e : ipc.Endpoint)
    (hi : e.endpoint.slot.val < 256) (hk : E e.endpoint.slot.val ∈ K) :
    ipc.copies.set_endpoint c e ⦃ c' =>
      c'.reply_places = c.reply_places ∧ c'.replies = c.replies ∧
        (∀ I, rawEndpoint I c' = put (rawEndpoint I c) e.endpoint.slot.val e) ∧
        PlacesHeld c'.endpoint_places E K ⦄ := by
  obtain ⟨hp, ht⟩ := h.take (fun _ _ he => (Key.slot.inj he).2) hF hi hk
  refine spec_of_eq (set_endpoint_eq h.shaped e) ?_
  rw [ite_eq_left hp]
  exact ⟨rfl, rfl, rawEndpoint_with h.shaped hp, ht⟩

/-- `set_endpoint` beside a buffer with the key of the endpoint: one record is
replaced. -/
theorem set_endpoint_put {t : objects.ObjectTable} {ws : objects.WriteSet}
    (hb : Buffered t ws B) (h : IpcHeld c B.keys) (e : ipc.Endpoint)
    (hi : e.endpoint.slot.val < 256) (hk : E e.endpoint.slot.val ∈ B.keys) :
    ipc.copies.set_endpoint c e ⦃ c' =>
      (∀ I, rawEndpoint I c' = put (rawEndpoint I c) e.endpoint.slot.val e) ∧
        (∀ I, rawReply I c' = rawReply I c) ∧ IpcHeld c' B.keys ⦄ := by
  obtain ⟨c', hc, h1, h2, h3, h4⟩ :=
    spec_iff.1 (set_endpoint_kept (few_keys hb) ⟨h.endpoints, h.endpoint_key⟩ e hi hk)
  exact spec_of_eq hc ⟨h3, fun I => by unfold rawReply; rw [h1, h2],
    h4.shaped, h1 ▸ h.replies, h4.key, h1 ▸ h.reply_key⟩

/-- `set_reply` under the key of the thread: one record is replaced. The keys are
those of the buffer (`few_keys`), or with them one that is staged later (`few_room`). -/
theorem set_reply_put (hF : Few K) (h : IpcHeld c K) (x : ipc.Reply)
    (hi : x.thread.slot.val < 256) (hk : T x.thread.slot.val ∈ K) :
    ipc.copies.set_reply c x ⦃ c' =>
      (∀ I, rawReply I c' = put (rawReply I c) x.thread.slot.val x) ∧
        (∀ I, rawEndpoint I c' = rawEndpoint I c) ∧ IpcHeld c' K ⦄ := by
  obtain ⟨hp, ht⟩ := PlacesHeld.take ⟨h.replies, h.reply_key⟩
    (fun _ _ he => (Key.slot.inj he).2) hF hi hk
  refine spec_of_eq (set_reply_eq h.replies x) ?_
  rw [ite_eq_left hp]
  exact ⟨rawReply_with h.replies hp, fun _ => rfl, h.endpoints, ht.shaped, h.endpoint_key, ht.key⟩

end Held

/-! ## The write-back -/

section WriteBack

variable (I : ipc.Ipc) (c : ipc.IpcCopies)

theorem ipc_forget_eq (p : ipc.Places) : ipc.copies.forget p = ok (freePlaces p) := by
  have h := loop_places (body := ipc.copies.forget_loop.body)
    (fun k => { p with index := zeroed p.index (p.slots.val.take k) })
    (fun p => (p.index, p.slots)) p.len ipc_stage_eq (fun _ _ => rfl) fun i h => by
      simp only [ipc_records_eq, read_getD _ h 0#u32, lift, bind_ok, update_guard, next_eq h,
        zeroed_succ _ (copy_lt h _) 0#u32]
  rw [take_steps p.slots.property] at h
  exact bind_of_eq h rfl

/-- The table `t` with the copies `a` at the places `p` written back. -/
def restored {α : Type} (t : Std.Array α 256#usize) (p : ipc.Places)
    (a : Std.Array α 64#usize) : Std.Array α 256#usize :=
  stored t ((p.slots.val.zip a.val).take p.len.val)

theorem write_endpoints_eq : ipc.copies.write_endpoints c I =
    ok { I with endpoints := restored I.endpoints c.endpoint_places c.endpoints } := by
  have h := loop_places (body := ipc.copies.write_endpoints_loop.body c)
    (fun k => { I with
      endpoints := stored I.endpoints
        ((c.endpoint_places.slots.val.zip c.endpoints.val).take k) })
    id c.endpoint_places.len ipc_stage_eq (fun _ _ => rfl) fun i h => by
      by_cases hs : ix (c.endpoint_places.slots.val.getD i.val 0#u32) < 256#usize <;>
        simp only [ipc_records_eq, read_getD _ h 0#u32, lift, bind_ok, hs, ↓reduceIte,
          read_getD _ h (⟨CLEARED⟩ : ipc.EndpointRecord), update_eq, set_beyond,
          not_false_eq_true, next_eq h,
          stored_succ _ (copy_lt h _) (copy_lt h _) 0#u32 (⟨CLEARED⟩ : ipc.EndpointRecord)]
  rw [take_steps (by simp)] at h
  exact h

theorem write_replies_eq : ipc.copies.write_replies c I =
    ok { I with replies := restored I.replies c.reply_places c.replies } := by
  have h := loop_places (body := ipc.copies.write_replies_loop.body c)
    (fun k => { I with
      replies := stored I.replies ((c.reply_places.slots.val.zip c.replies.val).take k) })
    id c.reply_places.len ipc_stage_eq (fun _ _ => rfl) fun i h => by
      by_cases hs : ix (c.reply_places.slots.val.getD i.val 0#u32) < 256#usize <;>
        simp only [ipc_records_eq, read_getD _ h 0#u32, lift, bind_ok, hs, ↓reduceIte,
          read_getD _ h (⟨FRESH⟩ : ipc.ReplyRecord), update_eq, set_beyond,
          not_false_eq_true, next_eq h,
          stored_succ _ (copy_lt h _) (copy_lt h _) 0#u32 (⟨FRESH⟩ : ipc.ReplyRecord)]
  rw [take_steps (by simp)] at h
  exact h

/-- The copies after a write-back or a discard. -/
def ipcEmptied : ipc.IpcCopies :=
  { c with
    endpoint_places := freePlaces c.endpoint_places
    reply_places := freePlaces c.reply_places }

/-- The records with the copies written back. -/
def ipcWritten : ipc.Ipc :=
  ⟨restored I.endpoints c.endpoint_places c.endpoints, restored I.replies c.reply_places c.replies⟩

theorem ipc_discard_eq : ipc.copies.discard c = ok (ipcEmptied c) := by
  simp only [ipc.copies.discard, ipc_forget_eq, bind_ok, ipcEmptied]

theorem ipc_commit_eq : ipc.copies.commit c I = ok (ipcEmptied c, ipcWritten I c) := by
  simp only [ipc.copies.commit, write_endpoints_eq, write_replies_eq, ipc_discard_eq, bind_ok,
    ipcWritten]

variable {c} {K : List Key} (h : IpcHeld c K)
include h

/-- The write-back changes no read. -/
theorem raw_ipc_commit : rawEndpoint (ipcWritten I c) (ipcEmptied c) = rawEndpoint I c ∧
    rawReply (ipcWritten I c) (ipcEmptied c) = rawReply I c := by
  constructor <;> funext i
  · rw [rawEndpoint_eq, rawEndpoint_eq]
    exact congrArg ipc.EndpointRecord.fields
      (raw_written h.endpoints (Array.property _) _ _ _ i _)
  · rw [rawReply_eq, rawReply_eq]
    exact congrArg ipc.ReplyRecord.fields (raw_written h.replies (Array.property _) _ _ _ i _)

/-- The copies are then held under any keys. -/
theorem ipcEmptied_held (K' : List Key) : IpcHeld (ipcEmptied c) K' := by
  have h1 := zeroed_rest h.endpoints c.endpoint_places.slots.property
  have h2 := zeroed_rest h.replies c.reply_places.slots.property
  exact ⟨rest_shaped h1 _, rest_shaped h2 _, fun i hi => absurd (h1 i) hi,
    fun i hi => absurd (h2 i) hi⟩

end WriteBack

end Krepi.Proofs.Ipc.Refinement.EntryLemmas
