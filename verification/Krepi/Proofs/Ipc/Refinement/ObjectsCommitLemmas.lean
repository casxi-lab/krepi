module

public import Krepi.Proofs.Ipc.Refinement.BufferLemmas
public import Krepi.Proofs.Ipc.Refinement.ObjectsStoreLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Objects.TableLemmas
import Krepi.Proofs.Objects.WriteSetLemmas

/-!
# IPC: the commit of a write set

`WriteSet::write_back` and `WriteSet::commit`: `commit_spec` gives the table,
the audit counters, the entries and the counts of capabilities after the commit
of a well-formed buffer whose copies fit the table, and the refusal at an armed
fault point. After it the storage holds the entries that the write set read
(`commit_entries`), and a buffer of staged items alone leaves the audit counters
as they are (`commit_audit`).
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Ipc Krepi.Spec.Objects Krepi.Statements
open Krepi.Statements.Ipc.Caps (itemsOf isEntry readEntry storedEntry storedCount)
open Krepi.Statements.Ipc.Objects Krepi.Proofs.Objects Krepi.Proofs.Objects.Refinement

namespace Krepi.Proofs.Ipc.Refinement.ObjectsLemmas

/-! ## One more item -/

/-- The items of a buffer of the code as those of the specification. -/
def itemsAs (l : List (objects.WriteKey × objects.WriteCopy)) : List (Key × Copy) :=
  l.map fun x => (keyOf x.1, copyOf x.2)

section Append

variable {t u v : objects.ObjectTable} {l : List (objects.WriteKey × objects.WriteCopy)}
  {e : objects.WriteKey × objects.WriteCopy}

theorem isEntry_key {p i : Nat} {k k' : objects.WriteKey} (h : isEntry p i k = true)
    (h' : isEntry p i k' = true) : keyOf k = keyOf k' := by
  cases k <;> cases k' <;> simp_all [isEntry, keyOf]

theorem entriesFrame_append (hn : ∀ x ∈ l, keyOf x.1 ≠ keyOf e.1) (h1 : EntriesFrame t l u)
    (h2 : EntriesFrame u [e] v) : EntriesFrame t (l ++ [e]) v := by
  refine ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, fun p i => ?_⟩
  rw [h2.2.2, h1.2.2, Option.map_map, h1.1]
  congr 1
  funext x
  by_cases hp : p < t.capacities.processes.val
  · simp only [Function.comp_apply, hp, ↓reduceIte, entryAmong, List.find?_append]
    cases hf : l.find? (isEntry p i ·.1) with
    | none => simp only [Option.none_or, Option.map_none, Option.bind_none, Option.getD_none]
    | some y =>
      have hy : isEntry p i y.1 = true := by have := List.find?_some hf; exact this
      have he : isEntry p i e.1 = false := Bool.eq_false_iff.2 fun he =>
        hn y (List.mem_of_find?_eq_some hf) (isEntry_key hy he)
      simp only [List.find?_cons, he, List.find?_nil, Option.map_none, Option.bind_none,
        Option.getD_none, Option.some_or]
  · simp only [Function.comp_apply, hp, ↓reduceIte]

theorem countsFrame_append {l : List (Key × Copy)} {e : Key × Copy}
    (hn : ((l ++ [e]).map (·.1)).Nodup)
    (hs : ∀ q i, ((tableOf u).slot? q i).isSome = ((tableOf t).slot? q i).isSome)
    (h1 : CountsFrame t ⟨l⟩ u) (h2 : CountsFrame u ⟨[e]⟩ v) : CountsFrame t ⟨l ++ [e]⟩ v := by
  intro q i
  rw [h2 q i, h1 q i, hs, commit_slot?_any_append hn]
  generalize ((⟨l⟩ : WriteSet).slot? q i).any (·.owner?.isNone) = x
  generalize ((⟨[e]⟩ : WriteSet).slot? q i).any (·.owner?.isNone) = y
  generalize ((tableOf t).slot? q i).isSome = z
  by_cases hq : q = .deviceDirectory <;> cases x <;> cases y <;> cases z <;> simp [hq]

end Append

/-! ## The loop -/

/-- The backward function of the six slices that the loop of `write_back`
carries. -/
abbrev SlicesBack : Type :=
  Slice objects.ProcessSlot → Slice objects.ObjectSlot → Slice objects.ObjectSlot →
    Slice objects.ObjectSlot → Slice objects.ObjectSlot → Slice objects.CapabilityEntry →
    (Slice objects.ProcessSlot) × (Slice objects.ObjectSlot) × (Slice objects.ObjectSlot) ×
      (Slice objects.ObjectSlot) × (Slice objects.ObjectSlot) × (Slice objects.CapabilityEntry)

/-- The table `t'` and the counters `audit'` after the write-back of the items
`l` over `t` and `audit`, with the slices given back as they are: the invariant
of the loop of `write_back`. -/
structure CommitInv (t : objects.ObjectTable) (audit : objects.Audit)
    (l : List (objects.WriteKey × objects.WriteCopy)) (back : SlicesBack)
    (t' : objects.ObjectTable) (audit' : objects.Audit) : Prop where
  back : ∀ s s1 s2 s3 s4 s5, back s s1 s2 s3 s4 s5 = (s, s1, s2, s3, s4, s5)
  table : tableOf t' = (⟨itemsAs l⟩ : WriteSet).result (tableOf t)
  audit : auditOf audit' =
    (itemsAs l).foldl (fun a e => a.count (tableOf t) e.1 e.2) (auditOf audit)
  entries : EntriesFrame t l t'
  counts : CountsFrame t ⟨itemsAs l⟩ t'

theorem commitInv_append {t x x' : objects.ObjectTable} {audit a a' : objects.Audit}
    {l : List (objects.WriteKey × objects.WriteCopy)} {k : objects.WriteKey} {c : objects.WriteCopy}
    {back back' : SlicesBack} (hn : ((itemsAs (l ++ [(k, c)])).map (·.1)).Nodup)
    (hr : copyAs (keyOf k) (copyOf c) = copyOf c) (h : CommitInv t audit l back x a)
    (hs : StoredItem x a k c x' a')
    (hb : ∀ s s1 s2 s3 s4 s5, back' s s1 s2 s3 s4 s5 = (s, s1, s2, s3, s4, s5)) :
    CommitInv t audit (l ++ [(k, c)]) back' x' a' := by
  have hi : itemsAs (l ++ [(k, c)]) = itemsAs l ++ [(keyOf k, copyOf c)] := List.map_append
  rw [hi] at hn
  have hm : keyOf k ∉ (itemsAs l).map (·.1) := fun hm => by
    rw [List.map_append, List.nodup_append] at hn
    exact hn.2.2 _ hm _ (List.mem_singleton_self _) rfl
  refine ⟨hb, ?_, ?_, entriesFrame_append (fun y hy e => hm ?_) h.entries hs.entries, ?_⟩
  · rw [hs.table, hr, h.table, hi, result_append_single]
  · rw [hs.audit, h.table, commit_count_result hm, h.audit, hi, List.foldl_append]; rfl
  · rw [itemsAs, List.map_map, ← e]
    exact List.mem_map_of_mem (f := fun x => keyOf x.1) hy
  · rw [hi]
    refine countsFrame_append hn (fun q i => ?_) h.counts hs.counts
    rw [h.table]
    exact fits_result ⟨itemsAs l⟩ (tableOf t) (.slot q i) (.slot default)

/-- A copy that fits the table is the copy that the table holds. -/
theorem copyAs_of_fits {B : WriteSet} {T : ObjectTable} (hw : B.WellFormed T) (hf : B.Fits T)
    {k : Key} {c : Copy} (h : (k, c) ∈ B.entries) : copyAs k c = c := by
  cases k <;> cases c <;> try rfl
  next P i s =>
    simp only [copyAs, slotAs]
    split
    · rfl
    · next hp =>
      have hr := commit_record_zero hw hf h hp
      cases s
      simp only at hr
      rw [hr]

/-- The loop of `write_back` from place `index`: the rest of the items, none
beyond the arrays whatever the length says. -/
theorem write_back_loop_spec (ws : objects.WriteSet) (t : objects.ObjectTable)
    (audit : objects.Audit)
    (hw : (⟨itemsAs (itemsOf ws)⟩ : WriteSet).WellFormed (tableOf t))
    (hf : (⟨itemsAs (itemsOf ws)⟩ : WriteSet).Fits (tableOf t)) (hU : Usize64) (back : SlicesBack)
    (c : objects.Capacities) (i : U64) (s : Slice objects.ProcessSlot)
    (s1 s2 s3 s4 : Slice objects.ObjectSlot) (s5 : Slice objects.CapabilityEntry)
    (os : objects.ObjectSlot) (a : Std.Array objects.Counts 6#usize) (qr : objects.QuotaRecord)
    (au : objects.Audit) (index : Usize)
    (h : CommitInv t audit ((itemsOf ws).take index.val) back
      ⟨c, i, s, s1, s2, s3, s4, s5, os, a, qr⟩ au) :
    objects.write_set.WriteSet.write_back_loop back ws c i s s1 s2 s3 s4 s5 os a qr au index
      ⦃ c' i' s' s1' s2' s3' s4' s5' os' a' qr' au' back' =>
        CommitInv t audit (itemsOf ws) back'
          ⟨c', i', s', s1', s2', s3', s4', s5', os', a', qr'⟩ au' ⦄ := by
  unfold objects.write_set.WriteSet.write_back_loop
  apply loop.spec_decr_nat
    (measure := fun (_, _, _, _, _, _, _, _, _, _, _, _, _, index) => 64 - index.val)
    (inv := fun (back, c, i, s, s1, s2, s3, s4, s5, os, a, qr, au, index) =>
      CommitInv t audit ((itemsOf ws).take index.val) back
        ⟨c, i, s, s1, s2, s3, s4, s5, os, a, qr⟩ au)
  · rintro ⟨back, c, i, s, s1, s2, s3, s4, s5, os, a, qr, au, index⟩ hinv
    dsimp only at hinv ⊢
    unfold objects.write_set.WriteSet.write_back_loop.body
    simp only [write_set_capacity_eq]
    by_cases h1 : index < ws.len ∧ index < 64#usize
    · obtain ⟨h1, h64⟩ := h1
      have hk : index.val < ws.len.val := by scalar_tac
      have hk' : index.val < 64 := by scalar_tac
      have hkl : index.val < ws.keys.val.length := by simp; omega
      have hcl : index.val < ws.copies.val.length := by simp; omega
      have hr := objects_eq_of_spec (Array.index_usize_spec ws.keys index hkl)
      have hc := objects_eq_of_spec (Array.index_usize_spec ws.copies index hcl)
      have he : (itemsOf ws)[index.val]? =
          some (ws.keys.val[index.val], ws.copies.val[index.val]) := by
        simp only [itemsOf_getElem?, hk, ↓reduceIte, List.getElem?_eq_getElem hkl,
          List.getElem?_eq_getElem hcl, Option.bind_some, Option.map_some]
      generalize ws.keys.val[index.val] = wk at hr he
      generalize ws.copies.val[index.val] = wc at hc he
      obtain ⟨⟨x, sb, a1⟩, hx, hb, hs⟩ := spec_iff.1
        (store_spec ⟨c, i, s, s1, s2, s3, s4, s5, os, a, qr⟩ au wk wc hU)
      obtain ⟨n, hn, hnv⟩ := spec_iff.1
        (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
      have hnv' : n.val = index.val + 1 := hnv
      simp only [h1, h64, ↓reduceIte, hr, hc, hx, hn, bind_ok, uncurry_apply_pair, spec_ok]
      refine ⟨?_, by omega⟩
      show CommitInv t audit ((itemsOf ws).take n.val) _ x a1
      have hT : (itemsOf ws).take n.val = (itemsOf ws).take index.val ++ [(wk, wc)] := by
        rw [hnv', List.take_add_one, he]; rfl
      have hd := commit_nodup_take hw.2.1 n.val
      rw [itemsAs, ← List.map_take, hT] at hd
      rw [hT]
      refine commitInv_append hd (copyAs_of_fits hw hf ?_) hinv hs fun _ _ _ _ _ _ => ?_
      · exact List.mem_map_of_mem (f := fun x => (keyOf x.1, copyOf x.2)) (List.mem_of_getElem? he)
      · simp only [hb _, hinv.back]
    · have hT : (itemsOf ws).take index.val = itemsOf ws :=
        List.take_of_length_le (by simp [itemsOf]; scalar_tac)
      rw [hT] at hinv
      split
      · next h2 =>
        simp only [show ¬ index < 64#usize from fun h => h1 ⟨h2, h⟩, ↓reduceIte]
        exact spec_of_eq rfl hinv
      · exact spec_of_eq rfl hinv
  · exact h

/-! ## The write-back and the commit -/

/-- `WriteSet::write_back`: the items of a buffer of any length, whose copies are
well-formed and fit the table, written back in their order. -/
theorem write_back_spec {ws : objects.WriteSet} {B : WriteSet} {t : objects.ObjectTable}
    (audit : objects.Audit) (hr : B.entries = itemsAs (itemsOf ws))
    (hw : B.WellFormed (tableOf t)) (hf : B.Fits (tableOf t)) (hU : Usize64) :
    objects.write_set.WriteSet.write_back ws t audit ⦃ t' back audit' =>
      InPlace t back ∧ tableOf t' = B.result (tableOf t) ∧
        auditOf audit' = B.entries.foldl (fun a e => a.count (tableOf t) e.1 e.2) (auditOf audit) ∧
        EntriesFrame t (itemsOf ws) t' ∧ CountsFrame t B t' ⦄ := by
  obtain rfl : B = ⟨itemsAs (itemsOf ws)⟩ := congrArg WriteSet.mk hr
  have h0 : CommitInv t audit ((itemsOf ws).take (0#usize : Usize).val)
      (fun s s1 s2 s3 s4 s5 => (s, s1, s2, s3, s4, s5))
      ⟨t.capacities, t.first, t.processes, t.threads, t.endpoints, t.notifications,
        t.device_grants, t.capability_tables, t.directory, t.counts, t.kernel⟩ audit := by
    refine ⟨fun _ _ _ _ _ _ => rfl, rfl, rfl, entriesFrame_same rfl rfl fun _ _ => rfl,
      fun q i => ?_⟩
    rw [ite_eq_right fun h => Bool.false_ne_true h.2.2]
  obtain ⟨⟨c, i, s, s1, s2, s3, s4, s5, os, a, qr, au, back⟩, hx, h⟩ := spec_iff.1
    (write_back_loop_spec ws t audit hw hf hU _ _ _ _ _ _ _ _ _ _ _ _ _ _ h0)
  unfold objects.write_set.WriteSet.write_back
  simp only [hx, bind_ok, uncurry_apply_pair, spec_ok, uncurry'_pair]
  exact ⟨fun t1 => by simp only [h.back], h.table, h.audit, h.entries, h.counts⟩

/-- `WriteSet::commit`: at an armed point the refusal, with the table and the
counters as they were; otherwise the write-back. The buffer is empty after both. -/
theorem commit_spec {ws : objects.WriteSet} {B : WriteSet} {t : objects.ObjectTable}
    (audit : objects.Audit) (point : objects.FaultPoint) (hr : WriteSetRepr ws B)
    (hw : B.WellFormed (tableOf t)) (hf : B.Fits (tableOf t)) (hU : Usize64) :
    objects.write_set.WriteSet.commit ws t audit point ⦃ r ws' t' back audit' =>
      ws' = { ws with len := 0#usize } ∧ InPlace t back ∧
        (point.armed = true → r = .Err .InjectedFault ∧ t' = t ∧ audit' = audit) ∧
        (point.armed = false → r = .Ok () ∧ tableOf t' = B.result (tableOf t) ∧
          EntriesFrame t (itemsOf ws) t' ∧ CountsFrame t B t' ∧
          auditOf audit' =
            B.entries.foldl (fun a e => a.count (tableOf t) e.1 e.2) (auditOf audit)) ⦄ := by
  unfold objects.write_set.WriteSet.commit
  by_cases ha : point.armed
  · simp only [ha, ↓reduceIte, spec_ok, uncurry'_pair]
    exact ⟨by trivial, fun _ => rfl, fun _ => ⟨by trivial, by trivial, by trivial⟩, nofun⟩
  · have ha' : point.armed = false := by simpa using ha
    obtain ⟨⟨t', back, au⟩, hx, hb, h1, h2, h3, h4⟩ := spec_iff.1
      (write_back_spec audit (writeSetRepr_entries hr) hw hf hU)
    simp only [ha', Bool.false_eq_true, ↓reduceIte, hx, bind_ok, uncurry_apply_pair, spec_ok,
      uncurry'_pair]
    exact ⟨by trivial, fun t2 => by simp only [hb _], nofun,
      fun _ => ⟨by trivial, h1, h3, h4, h2⟩⟩

/-! ## What a write set reads and leaves -/

/-- After the commit the storage holds every entry that the write set read, when
it read one exactly where the tables have one. -/
theorem commit_entries {t t' : objects.ObjectTable} {ws : objects.WriteSet}
    (hE : EntriesFrame t (itemsOf ws) t')
    (hl : t.capability_tables.val.length =
      t.capacities.processes.val * t.capacities.capability_slots.val)
    (h : ∀ p i, (readEntry t ws p i).isSome = (storedEntry t p i).isSome) (p i : Nat) :
    storedEntry t' p i = readEntry t ws p i := by
  rw [hE.2.2]
  have hi := h p i
  cases hs : storedEntry t p i with
  | none =>
    rw [hs, Option.isSome_none, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hi
    rw [hi]; rfl
  | some x =>
    have hp : p < t.capacities.processes.val := by
      have he := entryIn_eq_storedEntry hl p i
      rw [hs, entryIn] at he
      split at he
      · next hc => exact hc.1
      · cases he
    rw [hs] at hi
    simp only [readEntry, hs, entryAmong, Option.map_some, hp, ↓reduceIte] at hi ⊢
    cases hf : (itemsOf ws).find? (isEntry p i ·.1) with
    | none => rfl
    | some y =>
      obtain ⟨k, c⟩ := y
      rw [hf] at hi
      cases c <;> first | rfl | cases hi

/-- The write-back of the item of the table itself counts nothing. -/
theorem audit_count_item (a : Audit) (T : ObjectTable) (k : Key) : a.count T k (T.item k) = a := by
  cases k with
  | slot p i =>
    cases h : T.slot? p i with
    | none => simp only [ObjectTable.item, h, Audit.count]
    | some s =>
      simp only [ObjectTable.item, h, commit_count_slot h, auditStep]
      cases s.state <;> rfl
  | _ => rfl

/-- The commit of a buffer of staged items alone leaves the audit counters. -/
theorem commit_audit {T : ObjectTable} {B : WriteSet} {audit audit' : objects.Audit}
    (hi : ∀ e ∈ B.entries, e.2 = T.item e.1)
    (ha : auditOf audit' = B.entries.foldl (fun a e => a.count T e.1 e.2) (auditOf audit)) :
    audit' = audit := by
  refine auditOf_inj (ha.trans ?_)
  clear ha
  obtain ⟨l⟩ := B
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [List.foldl_cons, hi e List.mem_cons_self, audit_count_item]
    exact ih fun x hx => hi x (List.mem_cons_of_mem _ hx)

end Krepi.Proofs.Ipc.Refinement.ObjectsLemmas
