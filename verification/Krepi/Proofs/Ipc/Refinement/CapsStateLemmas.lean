module

public import Krepi.Proofs.Ipc.Refinement.CapsRunLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Capabilities.CapFrameLemmas
import Krepi.Proofs.Capabilities.CapTableLemmas
import Krepi.Proofs.Objects.PropertiesLemmas
import Krepi.Proofs.Objects.Refinement.BufferSpecLemmas
import Krepi.Proofs.Objects.TableLemmas
import Krepi.Proofs.Objects.WriteSetLemmas
import Krepi.Proofs.Ipc.Refinement.StagedLemmas

/-!
# IPC: the state while a call on the capability tables runs

- What each step of a call does to `Run`: a key staged (`run_stage`,
  `run_stages`), a copy written (`run_putCopy` for any copy of the kind of its
  key), a count changed (`run_setCount`), an object released (`run_release`,
  `run_release_refused`). A write takes its key among the staged and the
  changed ones and keeps both lists, so a call fixes them once, with
  `run_congr`, before its first write.
- The room: `roomFor_sub` takes that of several calls to each of them.
- What a reader finds: `reads_of_run`, `heldEntry_of_run`, and `Run.tables`
  for the counts.
- The end of a call: `wrote_ok`, `wrote_err` and `wrote_err_object`.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Ipc
open Krepi.Spec.Capabilities
open Krepi.Spec.Objects (Pool Slot Counts Copy ObjectTable WriteSet W)
open Krepi.Statements Krepi.Statements.Ipc Krepi.Statements.Ipc.Caps
open Krepi.Statements.Ipc.Objects (keyOf copyOf poolOf kindOf refOf slotOf recordOf tableOf
  WriteSetRepr)
open Krepi.Proofs.Objects Krepi.Proofs.Objects.Refinement
open Krepi.Proofs.Capabilities.CapTableLemmas
open Krepi.Proofs.Capabilities
open Krepi.Proofs.Ipc.Refinement.ObjectsLemmas

namespace Krepi.Proofs.Ipc.Refinement.CapsLemmas

variable {t : objects.ObjectTable} {ws₀ ws ws' : objects.WriteSet} {B B' : WriteSet}
  {staged staged' changed changed' K K' : List Krepi.Spec.Objects.Key} {T T' : capabilities.Tables}
  {s s' : State} {entry entry' : Nat → Nat → Option objects.CapabilityEntry}
  {count count' : Pool → Nat → Nat}

/-! ## The tables after a change -/

/-- The same tables and counts, read alike. -/
theorem tablesRepr_congr (h : TablesRepr T t entry count s) (ht : s'.tables = s.tables)
    (hc : s'.counts = s.counts) (he : ∀ p i, entry' p i = entry p i) :
    TablesRepr T t entry' count s' where
  slots_eq := h.slots_eq
  storage_eq := h.storage_eq
  tables_eq := by rw [ht]; exact h.tables_eq
  table_eq := by rw [ht]; exact h.table_eq
  entry_eq p i := by rw [he, State.entry?, ht]; exact h.entry_eq p i
  count_eq q i := by rw [State.countAt, hc]; exact h.count_eq q i

/-- One entry changed. -/
theorem tablesRepr_setEntry (h : TablesRepr T t entry count s) {p i : Nat} {E : Entry}
    {x : objects.CapabilityEntry} (hs : (s.entry? p i).isSome) (hx : EntryRepr x E)
    (he : ∀ q j, entry' q j = if q = p ∧ j = i then some x else entry q j) :
    TablesRepr T t entry' count (s.setEntry p i E) where
  slots_eq := h.slots_eq
  storage_eq := h.storage_eq
  tables_eq := (length_setEntry ..).trans h.tables_eq
  table_eq table hm := by
    obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.1 hm
    have hq' : q < s.tables.length := by rwa [length_setEntry] at hq
    have hl := setEntry_lengths s p i E q
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq,
      List.getElem?_eq_getElem hq'] at hl
    exact hl.trans (h.table_eq _ (List.getElem_mem hq'))
  entry_eq q j := by
    rw [he, entry?_setEntry]
    by_cases hc : q = p ∧ j = i
    · obtain ⟨rfl, rfl⟩ := hc
      simp only [hs, and_self, ↓reduceIte]
      exact hx
    · have hc' : ¬ (q = p ∧ j = i ∧ (s.entry? p i).isSome = true) := fun h' => hc ⟨h'.1, h'.2.1⟩
      rw [ite_eq_right hc, ite_eq_right hc']
      exact h.entry_eq q j
  count_eq := h.count_eq

/-- One count changed, within the list of its pool. -/
theorem tablesRepr_setCount (h : TablesRepr T t entry count s) {q : Pool} {i n : Nat}
    (hs : T'.slots = T.slots) (hi : i < (s.counts.get q).length)
    (hc : ∀ r j, count' r j = if r = q ∧ j = i then n else count r j) :
    TablesRepr T' t entry count' (s.setCount q i n) where
  slots_eq := hs.trans h.slots_eq
  storage_eq := h.storage_eq
  tables_eq := h.tables_eq
  table_eq := h.table_eq
  entry_eq := h.entry_eq
  count_eq r j := by
    rw [hc, CapFrameLemmas.countAt_setCount, h.count_eq]
    simp only [hi, and_true]

/-- An entry that the state lacks is beyond the storage. -/
theorem storedEntry_eq_none (h : TablesRepr T t entry count s) {p i : Nat}
    (hn : s.entry? p i = none) : storedEntry t p i = none := by
  unfold storedEntry
  split
  · rename_i hi
    rw [List.getElem?_eq_none_iff, h.storage_eq]
    refine Nat.not_lt.1 fun hlt => ?_
    have hp : p < s.tables.length := by
      rw [h.tables_eq]
      refine Nat.not_le.1 fun hp => ?_
      have := Nat.mul_le_mul_right t.capacities.capability_slots.val hp
      omega
    have hl := h.table_eq _ (List.getElem_mem hp)
    rw [entry?_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, Option.getD_some,
      List.getElem?_eq_none_iff] at hn
    omega
  · rfl

/-! ## A run -/

theorem Run.tables (h : Run t ws₀ staged changed T ws s) :
    TablesRepr T t (readEntry t ws) (readCount T t) s :=
  let ⟨_, hB⟩ := h.repr
  hB.toTablesRepr

theorem Run.held (h : Run t ws₀ staged changed T ws s) {k : Krepi.Spec.Objects.Key}
    (hk : k ∈ staged) : k ∈ keysOf ws :=
  (h.keys k).2 (.inr hk)

theorem run_start (h : StateRepr T t ws B s) : Run t ws [] [] T ws s :=
  ⟨⟨B, h⟩, fun _ => ⟨.inl, fun h' => h'.elim id fun h' => absurd h' List.not_mem_nil⟩,
    kept_refl ws _⟩

/-- The staged keys as a set, and more keys that may have changed. -/
theorem run_congr (h : Run t ws₀ staged changed T ws s) (hs : ∀ k, k ∈ staged ↔ k ∈ staged')
    (hc : ∀ k ∈ changed, k ∈ changed') : Run t ws₀ staged' changed' T ws s :=
  ⟨h.repr, fun k => by rw [h.keys, hs], kept_mono h.kept hc⟩

theorem state_changes (h : ChangesShaped T B) (hk : ∀ k ∈ B.keys, k ∈ B'.keys) :
    ChangesShaped T B' :=
  ⟨h.1, h.2.1, fun k h' => hk k (h.2.2 k h')⟩

/-- The capacities and the first pool number of the state are those of the table. -/
theorem state_frame (h : StateRepr T t ws B s) :
    s.objects.caps = (tableOf t).caps ∧ s.objects.first = (tableOf t).first := by
  rw [← h.objects_eq]; exact props_result_caps B _

/-- The copy that the buffer of the state holds under a key is its item. -/
theorem state_find (h : StateRepr T t ws B s) {k : Krepi.Spec.Objects.Key} (hk : k ∈ keysOf ws) :
    B.find? k = some (s.objects.item k) := by
  rw [← writeSetRepr_keysOf h.buffer_eq] at hk
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (find?_isSome_iff.2 hk)
  rw [hc, ← h.objects_eq, item_result h.buffer_shaped hc]

/-! ## Reading -/

/-- The item of the state under a key that the buffer holds is its copy. -/
theorem run_item (h : Run t ws₀ staged changed T ws s) {k : Krepi.Spec.Objects.Key}
    {c : objects.WriteCopy} (hc : heldCopy ws k = some c) : s.objects.item k = copyOf c := by
  obtain ⟨B, hB⟩ := h.repr
  have hf := state_find hB (heldCopy_isSome.1 (by rw [hc]; rfl))
  rw [writeSetRepr_find? hB.buffer_eq, hc] at hf
  exact (Option.some.inj hf).symm

theorem heldEntry_of_run (h : Run t ws₀ staged changed T ws s) {p i : U32} {E : Entry}
    (hk : keyOf (.Entry p i) ∈ keysOf ws) (he : s.entry? p.val i.val = some E) :
    ∃ x, heldEntry ws p.val i.val = some x ∧ EntryRepr x E := by
  have hr := h.tables.entry_eq p.val i.val
  have hk' : itemKey (.entry p.val i.val) ∈ keysOf ws := hk
  rw [readEntry_eq, ite_eq_left (And.intro (u32_lt i) hk'), he] at hr
  cases hx : heldEntry ws p.val i.val with
  | none => rw [hx] at hr; exact False.elim hr
  | some x => rw [hx] at hr; exact ⟨x, rfl, hr⟩

/-- The storage with the copies over it holds the entries of the state. -/
theorem reads_of_run (h : Run t ws₀ staged changed T ws s) :
    Reads ⟨t.capability_tables, T.slots⟩ ws s := by
  obtain ⟨B, hB⟩ := h.repr
  constructor
  · rw [State.slots, (state_frame hB).1]
    exact (congrArg UScalar.val hB.slots_eq).trans (word32_toNat _).symm
  · intro p i
    have ht : tableEntry ⟨t.capability_tables, T.slots⟩ p i = storedEntry t p i := by
      unfold tableEntry storedEntry; rw [hB.slots_eq]
    have hr := hB.entry_eq p i
    rw [readEntry_eq] at hr
    rw [seenEntry, ht]
    by_cases hk : i < 2 ^ 32 ∧ itemKey (.entry p i) ∈ keysOf ws
    · rw [ite_eq_left hk] at hr
      cases hx : heldEntry ws p i with
      | some x => rw [hx] at hr; exact hr
      | none =>
        rw [hx] at hr
        cases hE : s.entry? p i with
        | none => rw [storedEntry_eq_none hB.toTablesRepr hE]; exact True.intro
        | some E => rw [hE] at hr; exact False.elim hr
    · rw [ite_eq_right hk] at hr
      have hn : heldEntry ws p i = none := by
        rw [heldEntry_eq]
        split
        · rename_i hi
          rw [heldCopy_eq_none.2 fun hm => hk ⟨hi, hm⟩]; rfl
        · rfl
      rw [hn, Option.none_or]; exact hr

/-! ## Room -/

/-- The room of the statements of the entries, with that of `n` more keys, gives the room of
`RoomFor` for the same keys. -/
theorem roomFor_of_room (hB : WriteSetRepr ws B) {K : List Krepi.Spec.Objects.Key} {n : Nat}
    (h : B.entries.length + (K.filter (· ∉ B.keys)).eraseDups.length + n ≤ W) : RoomFor ws K := by
  have hl : (keysOf ws).length = B.entries.length := by
    rw [← writeSetRepr_keysOf hB, WriteSet.keys, List.length_map]
  rw [writeSetRepr_keysOf hB] at h
  unfold RoomFor
  rw [hl]
  exact Nat.le_trans (Nat.le_add_right ..) h

/-- The keys of the buffer of a state are distinct. -/
theorem keysOf_nodup (h : StateRepr T t ws B s) : (keysOf ws).Nodup := by
  rw [← writeSetRepr_keysOf h.buffer_eq]; exact h.buffer_shaped.2.1

/-- Distinct keys among those of a buffer with room for `K` and those of `K` are at most 64. -/
theorem roomFor_length (h : RoomFor ws K) {l : List Krepi.Spec.Objects.Key} (hl : l.Nodup)
    (hs : ∀ k ∈ l, k ∈ keysOf ws ∨ k ∈ K) : l.length ≤ 64 := by
  have hsub : l ⊆ keysOf ws ++ (K.filter (· ∉ keysOf ws)).eraseDups := by
    intro x hx
    by_cases hw : x ∈ keysOf ws
    · exact List.mem_append_left _ hw
    · exact List.mem_append_right _ (List.mem_eraseDups.2 (List.mem_filter.2
        ⟨(hs x hx).resolve_left hw, decide_eq_true hw⟩))
  exact Nat.le_trans (hl.length_le_of_subset hsub) (by rw [List.length_append]; exact h)

/-- The room for the keys `K` of several calls is room for those of each, on the buffer that the
calls before it leave. -/
theorem roomFor_sub (h : RoomFor ws K) (hn : (keysOf ws').Nodup)
    (hk : ∀ k ∈ keysOf ws', k ∈ keysOf ws ∨ k ∈ K) (hK : ∀ k ∈ K', k ∈ K) : RoomFor ws' K' := by
  unfold RoomFor
  rw [← List.length_append]
  refine roomFor_length h (List.nodup_append.2 ⟨hn, nodup_eraseDups _, ?_⟩) fun k hm => ?_
  · intro a ha b hb he
    have hb' := (List.mem_filter.1 (List.mem_eraseDups.1 hb)).2
    exact of_decide_eq_true hb' (he ▸ ha)
  · rcases List.mem_append.1 hm with hm | hm
    · exact hk k hm
    · exact .inr (hK k (List.mem_filter.1 (List.mem_eraseDups.1 hm)).1)

theorem roomFor_of_length (h : ws.len.val + K.length ≤ 64) : RoomFor ws K := by
  have hl := eraseDups_length_le (l := K.filter (· ∉ keysOf ws)) fun x hx =>
    (List.mem_filter.1 hx).1
  unfold RoomFor
  rw [keysOf_length]
  omega

/-! ## The keys that a call stages -/

/-- A call with an item stages the keys of its items alone. The lemmas after this one name an item
of each entry. -/
theorem stagedKeys_of_mem {p : Nat} {k : Key} {keys : List Key} (h : k ∈ keys) :
    stagedKeys p keys = keys.map itemKey := by
  cases keys
  exacts [absurd h List.not_mem_nil, rfl]

theorem record_mem_installKeys {o r : Krepi.Spec.Objects.ObjectRef} {slot : UInt64}
    {k : Krepi.Spec.Objects.Kind} : .record o.slot.toNat ∈ State.installKeys o slot k r :=
  List.mem_append_right _ (List.mem_singleton.2 rfl)

theorem record_mem_reserveKeys {sender receiver : Krepi.Spec.Objects.ObjectRef}
    {source slot : UInt64} {x : EntryRef × Entry} (h : s.childOf sender source = some x) :
    .record receiver.slot.toNat ∈ s.reserveKeys sender source receiver slot := by
  unfold State.reserveKeys
  rw [h]
  exact List.mem_append_right _ (List.mem_singleton.2 rfl)

theorem record_mem_closeKeys {caller : Krepi.Spec.Objects.ObjectRef} {h : UInt64} {e : Entry}
    (he : s.entry? caller.slot.toNat (Handle.slot h) = some e) (hf : e.filled = true) :
    .record caller.slot.toNat ∈ s.closeKeys caller h := by
  simp only [State.closeKeys, State.removeKeys, he, hf, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte]
  exact List.mem_append_right _ List.mem_cons_self

theorem key_mem_commitKeys {r : EntryRef} {e : Entry} (h : s.checkCommit r = .ok e) :
    r.key ∈ s.commitKeys r := by
  simp only [State.commitKeys, h]
  split <;> exact List.mem_cons_self

/-- Every call stages the process slot of its table. -/
theorem process_mem_staged {p : Nat} {keys : List Key} (h : keys = [] ∨ .record p ∈ keys) :
    .slot .process p ∈ stagedKeys p keys := by
  rcases h with rfl | h
  · exact List.mem_singleton.2 rfl
  · rw [stagedKeys_of_mem h]
    exact List.mem_map.2 ⟨_, h, rfl⟩

/-! ## Staging -/

/-- A buffer with room for the keys of a call is not full while one of them is missing. -/
theorem run_room (h : Run t ws₀ staged changed T ws s) (hr : RoomFor ws₀ K)
    (hs : ∀ k ∈ staged, k ∈ K) {k : Krepi.Spec.Objects.Key} (hk : k ∈ K) (hn : k ∉ keysOf ws) :
    ws.len.val < 64 := by
  obtain ⟨B, hB⟩ := h.repr
  have hl := roomFor_length hr (List.nodup_cons.2 ⟨hn, keysOf_nodup hB⟩) fun x hx =>
    (List.mem_cons.1 hx).elim (fun e => .inr (e ▸ hk)) fun hx => ((h.keys x).1 hx).imp_right (hs x)
  rw [List.length_cons, keysOf_length] at hl
  omega

/-- A key that the call stages: held already or added at the end. -/
theorem run_stage (hU : Usize64) (h : Run t ws₀ staged changed T ws s) (hr : RoomFor ws₀ K)
    (hs : ∀ k ∈ staged, k ∈ K) {k : objects.WriteKey} (hk : keyOf k ∈ K) :
    ∃ ws', objects.write_set.WriteSet.stage ws t k = ok (.Ok (), ws') ∧
      Run t ws₀ (keyOf k :: staged) changed T ws' s := by
  rw [stage_eq ws t k hU]
  by_cases hm : keyOf k ∈ keysOf ws
  · rw [ite_eq_left hm]
    refine ⟨ws, rfl, h.repr, fun x => ?_, h.kept⟩
    rw [h.keys, List.mem_cons]
    exact ⟨Or.imp_right Or.inr, fun h' => h'.elim .inl fun h' =>
      h'.elim (fun e => e ▸ (h.keys (keyOf k)).1 hm) .inr⟩
  · have hl := run_room h hr hs hk hm
    rw [ite_eq_right hm, ite_eq_right (Nat.not_le.2 hl)]
    obtain ⟨B, hB⟩ := h.repr
    obtain ⟨B', hB', hst⟩ := writeSetRepr_push hB.buffer_eq t hl hm
    refine ⟨_, rfl, ⟨B', { tablesRepr_congr hB.toTablesRepr rfl rfl
        (readEntry_pushItem t hl k hB.storage_eq) with
      buffer_eq := hB'
      buffer_shaped := stage_wellFormed hB.buffer_shaped hst
      objects_eq := (stage_result hst).trans hB.objects_eq
      changes_shaped := state_changes hB.changes_shaped fun x hx => ?_ }⟩, fun x => ?_,
      kept_trans h.kept (kept_pushItem t hl k _)⟩
    · rw [writeSetRepr_keysOf hB.buffer_eq] at hx
      rw [writeSetRepr_keysOf hB', keysOf_pushItem t hl]
      exact List.mem_append_left _ hx
    · rw [keysOf_pushItem t hl, List.mem_append, h.keys, List.mem_singleton, List.mem_cons,
        or_assoc, or_comm (a := x ∈ staged)]

/-- The keys staged one after the other from `ws`, none refused, lead to `ws'`. -/
def Stages (t : objects.ObjectTable) :
    objects.WriteSet → List objects.WriteKey → objects.WriteSet → Prop
  | ws, [], ws' => ws' = ws
  | ws, k :: ks, ws' =>
    ∃ u, objects.write_set.WriteSet.stage ws t k = ok (.Ok (), u) ∧ Stages t u ks ws'

theorem run_stages (hU : Usize64) (hr : RoomFor ws₀ K) (ks : List objects.WriteKey) :
    ∀ {ws : objects.WriteSet} {staged : List Krepi.Spec.Objects.Key},
      Run t ws₀ staged changed T ws s → (∀ k ∈ staged, k ∈ K) → (∀ k ∈ ks, keyOf k ∈ K) →
      ∃ ws', Stages t ws ks ws' ∧ Run t ws₀ (ks.map keyOf ++ staged) changed T ws' s := by
  induction ks with
  | nil => exact fun h _ _ => ⟨_, rfl, h⟩
  | cons k ks ih =>
    intro ws staged h hs hk
    obtain ⟨u, hu, h'⟩ := run_stage hU h hr hs (hk k List.mem_cons_self)
    obtain ⟨ws', hw, h'⟩ := ih h'
      (fun x hx => (List.mem_cons.1 hx).elim (· ▸ hk k List.mem_cons_self) (hs x))
      fun x hx => hk x (List.mem_cons_of_mem _ hx)
    exact ⟨ws', ⟨u, hu, hw⟩, run_congr h' (fun x => by
      simp only [List.map_cons, List.cons_append, List.mem_append, List.mem_cons, or_left_comm])
      fun _ => id⟩

/-! ## The write of a copy -/

/-- A copy of the kind of its key replaced: the object table of the state with the copy written
back, and the tables that the buffer then gives. -/
theorem run_putCopy (h : Run t ws₀ staged changed T ws s) {k : objects.WriteKey}
    {c : objects.WriteCopy} (hk : keyOf k ∈ staged ∧ keyOf k ∈ changed)
    (hc : Copy.fits s.objects (keyOf k) (copyOf c) = true)
    (ho : s'.objects = s.objects.writeBack (keyOf k) (copyOf c))
    (ht : TablesRepr T t (readEntry t (putCopy ws k c)) (readCount T t) s') :
    Run t ws₀ staged changed T (putCopy ws k c) s' := by
  obtain ⟨B, hB⟩ := h.repr
  have hw := hB.buffer_shaped
  have hm : keyOf k ∈ B.keys := by rw [writeSetRepr_keysOf hB.buffer_eq]; exact h.held hk.1
  rw [← hB.objects_eq, fits_result] at hc
  refine ⟨⟨_, { ht with
    buffer_eq := writeSetRepr_putCopy hB.buffer_eq hw.2.1 k c
    buffer_shaped := wellFormed_update hw hc
    objects_eq := by rw [result_update hw hm hc, hB.objects_eq, ho]
    changes_shaped := state_changes hB.changes_shaped fun x hx => by rw [keys_update]; exact hx }⟩,
    by rw [keysOf_putCopy]; exact h.keys,
    kept_trans h.kept (kept_mono (kept_putCopy ws k c) fun x hx => ?_)⟩
  rw [List.mem_singleton.1 hx]; exact hk.2

/-- The write of an entry that the state holds. -/
theorem run_putEntry (h : Run t ws₀ staged changed T ws s) {p i : U32} {E : Entry}
    {x : objects.CapabilityEntry} (hk : keyOf (.Entry p i) ∈ staged ∧ keyOf (.Entry p i) ∈ changed)
    (he : (s.entry? p.val i.val).isSome) (hx : EntryRepr x E) :
    Run t ws₀ staged changed T (putCopy ws (.Entry p i) (.Entry x)) (s.setEntry p.val i.val E) :=
  run_putCopy h hk rfl rfl
    (tablesRepr_setEntry h.tables he hx (readEntry_putEntry t (h.held hk.1) x))

/-- The write of a slot of a pool, that of a process with its record. -/
theorem run_putSlot (h : Run t ws₀ staged changed T ws s) {q : objects.Pool} {i : U32}
    (hk : keyOf (.Slot q i) ∈ staged ∧ keyOf (.Slot q i) ∈ changed)
    (hs : (s.objects.slot? (poolOf q) i.val).isSome) (sl : objects.Slot) :
    Run t ws₀ staged changed T (putCopy ws (.Slot q i) (.Slot sl))
      { s with objects := s.objects.setSlot (poolOf q) i.val (slotOf sl) } :=
  run_putCopy h hk hs rfl (tablesRepr_congr h.tables rfl rfl
    (readEntry_putCopy_of_ne t ws (fun _ _ h' => by cases h') _))

/-- The write of the record of the kernel domain. -/
theorem run_putKernel (h : Run t ws₀ staged changed T ws s)
    (hk : .kernel ∈ staged ∧ .kernel ∈ changed) (r : objects.QuotaRecord) :
    Run t ws₀ staged changed T (putCopy ws .Kernel (.Record r))
      { s with objects := { s.objects with kernel := recordOf r } } :=
  run_putCopy h hk rfl rfl (tablesRepr_congr h.tables rfl rfl
    (readEntry_putCopy_of_ne t ws (fun _ _ h' => by cases h') _))

/-! ## A changed count -/

/-- What bounds the changed counts of a run: they are of distinct slots whose keys the buffer
holds, and it holds at most 64. -/
theorem run_changes (h : Run t ws₀ staged changed T ws s) :
    ∃ B : WriteSet, ChangesShaped T B ∧ B.keys = keysOf ws ∧ B.keys.length ≤ 64 := by
  obtain ⟨B, hB⟩ := h.repr
  exact ⟨B, hB.changes_shaped, writeSetRepr_keysOf hB.buffer_eq, by
    rw [WriteSet.keys, List.length_map]; exact hB.buffer_shaped.1⟩

/-- One changed count, in the place of that of its slot or at the end: `T'` reads it, and its
changed counts keep their shape beside the buffer. -/
theorem run_setCount (h : Run t ws₀ staged changed T ws s) {q : Pool} {i n : Nat}
    (hi : i < (s.counts.get q).length) (hs : T'.slots = T.slots)
    (hr : ∀ r j, readCount T' t r j = if r = q ∧ j = i then n else readCount T t r j)
    (hb : B'.keys = keysOf ws) (hc : ChangesShaped T' B') :
    Run t ws₀ staged changed T' ws (s.setCount q i n) := by
  obtain ⟨B, hB⟩ := h.repr
  exact ⟨⟨B, { tablesRepr_setCount hB.toTablesRepr hs hi hr with
    buffer_eq := hB.buffer_eq
    buffer_shaped := hB.buffer_shaped
    objects_eq := hB.objects_eq
    changes_shaped := state_changes hc fun k hk => by
      rw [writeSetRepr_keysOf hB.buffer_eq, ← hb]; exact hk }⟩, h.keys, h.kept⟩

/-! ## The release of an object -/

/-- The release of a live object whose slot and counts are staged: what `ObjectTable.releaseCopy`
gives on the state. -/
theorem run_release (h : Run t ws₀ staged changed T ws s) (hw : s.objects.WellFormed)
    {r : objects.ObjectRef} {k : objects.ObjectKind} {q : Pool} {sl sl' : Slot} {c' : Counts}
    (hq : (kindOf k).pool? = some q) (hr : s.objects.resolve (refOf r) (kindOf k) = .ok sl)
    (hc : ObjectTable.releaseCopy q (refOf r) sl (s.objects.counts q) = .ok (sl', c'))
    (hks : .slot q r.slot.val ∈ staged ∧ .slot q r.slot.val ∈ changed)
    (hkc : .counts q ∈ staged ∧ .counts q ∈ changed) :
    objects.table.ObjectTable.release t ws r k ⦃ x ws' => x = .Ok () ∧
      Run t ws₀ staged changed T ws'
        { s with objects := (s.objects.setSlot q r.slot.val sl').setCounts q c' } ⦄ := by
  obtain ⟨B, hB⟩ := h.repr
  have hwB := hB.buffer_shaped
  obtain ⟨q', hq', hN, hsl, -⟩ := resolve_ok hr
  obtain rfl : q = q' := Option.some.inj (hq.symm.trans hq')
  rw [refOf_slot_toNat] at hsl
  obtain ⟨hcaps, hfirst⟩ := state_frame hB
  have hrel : (tableOf t).release B (refOf r) (kindOf k) = .ok ((B.update (.slot q r.slot.val)
      (.slot sl')).update (.counts q) (.counts c')) := by
    have hn : (tableOf t).numberNat q = (refOf r).pool.toNat := by
      rw [← hN, ObjectTable.numberNat, ObjectTable.numberNat, hfirst]
    have hcap : (refOf r).slot.toNat < (tableOf t).capacity q := by
      rw [refOf_slot_toNat, ObjectTable.capacity, ← hcaps]; exact (slot?_eq_some_iff.1 hsl).1
    have hslot : B.slot? q (refOf r).slot.toNat = some sl := by
      rw [refOf_slot_toNat, ws_slot?_eq_some, state_find hB (h.held hks.1), item_slot_iff.2 hsl]
    have hcounts : B.counts? q = some (s.objects.counts q) :=
      ws_counts?_eq_some.2 (state_find hB (h.held hkc.1))
    rw [buffer_release_copy hq hn hcap hslot hcounts, hc, refOf_slot_toNat]
    rfl
  obtain ⟨⟨x, ws'⟩, hx, hR⟩ := spec_iff.1 (release_spec t ws r k hB.buffer_eq hwB
    (by rw [WriteSet.Fits, hB.objects_eq]; exact hw))
  have hW := hR.writes
  rw [hrel] at hW
  refine spec_of_eq hx ?_
  cases x with
  | Err _ => exact False.elim hW
  | Ok _ =>
  have hW' : True ∧ WriteSetRepr ws' _ := hW
  have hf : Copy.fits (tableOf t) (.slot q r.slot.val) (.slot sl') = true := by
    rw [← fits_result B, hB.objects_eq]; exact congrArg Option.isSome hsl
  have hw₁ := wellFormed_update hwB hf
  have hm {x : Krepi.Spec.Objects.Key} (hx : x ∈ staged) : x ∈ B.keys := by
    rw [writeSetRepr_keysOf hB.buffer_eq]; exact h.held hx
  have hr₁ := result_update hwB (hm hks.1) hf
  have hr₂ := result_update hw₁ (k := .counts q) (c := .counts c')
    (by rw [keys_update]; exact hm hkc.1) rfl
  have he : ∀ p i, readEntry t ws' p i = readEntry t ws p i := by
    intro p i
    have hcopy : heldCopy ws' (itemKey (.entry p i)) = heldCopy ws (itemKey (.entry p i)) := by
      cases hc : heldCopy ws (itemKey (.entry p i)) with
      | some c => exact heldCopy_of_kept (hR.kept q hq) hc (by simp [itemKey])
      | none => exact heldCopy_eq_none.2 (by rw [hR.keys]; exact heldCopy_eq_none.1 hc)
    rw [readEntry_eq, readEntry_eq, hR.keys, heldEntry_eq, heldEntry_eq, hcopy]
  refine ⟨rfl, ⟨_, { tablesRepr_congr hB.toTablesRepr rfl rfl he with
    buffer_eq := hW'.2
    buffer_shaped := wellFormed_update hw₁ rfl
    objects_eq := by rw [hr₂, hr₁, hB.objects_eq]; rfl
    changes_shaped := state_changes hB.changes_shaped fun x hx => by
      rw [keys_update, keys_update]; exact hx }⟩, by rw [hR.keys]; exact h.keys,
    kept_trans h.kept (kept_mono (hR.kept q hq) fun x hx => ?_)⟩
  rcases List.mem_cons.1 hx with rfl | hx
  · exact hks.2
  · rw [List.mem_singleton.1 hx]; exact hkc.2

/-- The release that the code asks of a reference of no pool of the kind is refused. -/
theorem run_release_refused (h : Run t ws₀ staged changed T ws s) (hw : s.objects.WellFormed)
    {r : objects.ObjectRef} {k : objects.ObjectKind}
    (hr : ∀ q, (kindOf k).pool? = some q → s.objects.numberNat q ≠ r.pool.val) :
    objects.table.ObjectTable.release t ws r k ⦃ x ws' => x = .Err .WrongPool ∧ ws' = ws ⦄ := by
  obtain ⟨B, hB⟩ := h.repr
  have hrel : (tableOf t).release B (refOf r) (kindOf k) = .error .wrongPool := by
    cases hq : (kindOf k).pool? with
    | none => exact buffer_release_noPool hq
    | some q =>
      refine buffer_release_wrongNumber hq ?_
      rw [refOf_pool_toNat, ObjectTable.numberNat, ← (state_frame hB).2]
      exact hr q hq
  obtain ⟨⟨x, ws'⟩, hx, hR⟩ := spec_iff.1 (release_spec t ws r k hB.buffer_eq hB.buffer_shaped
    (by rw [WriteSet.Fits, hB.objects_eq]; exact hw))
  have hW := hR.writes
  rw [hrel] at hW
  refine spec_of_eq hx ?_
  cases x with
  | Ok _ => exact False.elim hW
  | Err e =>
    have he : Objects.errorOf e = .wrongPool ∧ ws' = ws := hW
    exact ⟨by have := he.1; cases e <;> first | rfl | exact absurd this (by decide), he.2⟩

/-! ## The end of a call -/

section Wrote

variable {α β : Type} {rel : α → β → Prop} {p : Nat} {keys : List Key}
  {x : capabilities.CapabilityError} {y : CapabilityError}

theorem wrote_ok {a : α} {b : β} (hr : rel a b)
    (h : Run t ws (stagedKeys p keys) (keys.map itemKey) T' ws' s') :
    Wrote rel T t ws s p keys (.ok (s', b)) (.Ok a) T' ws' :=
  ⟨⟨hr, h.repr⟩, h.kept, h.keys⟩

/-- A call that a check refuses stages the process slot of its table and changes nothing. -/
theorem wrote_err (hx : errorOf x = y) (hy : ∀ o, y ≠ .object o)
    (h : Run t ws [.slot .process p] [] T ws' s) :
    Wrote rel T t ws s p keys (.error y) (.Err x) T ws' := by
  have hf : failedKeys y keys = [] := by cases y <;> first | rfl | exact absurd rfl (hy _)
  refine ⟨⟨hx, rfl⟩, h.kept, h.repr, ?_⟩
  rw [hf]
  exact h.keys

/-- A call that fails in its write phase has staged the keys of its write set. -/
theorem wrote_err_object {o : Krepi.Spec.Objects.ObjectError} (hx : errorOf x = .object o)
    (h : Run t ws (stagedKeys p keys) [] T ws' s) :
    Wrote rel T t ws s p keys (.error (.object o)) (.Err x) T ws' :=
  ⟨⟨hx, rfl⟩, h.kept, h.repr, h.keys⟩

end Wrote

end Krepi.Proofs.Ipc.Refinement.CapsLemmas
