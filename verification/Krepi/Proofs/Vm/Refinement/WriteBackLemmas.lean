module

public import Krepi.Proofs.Vm.Refinement.StoreLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Objects.WriteSetLemmas

/-!
# VM: the commit of a write set

`WriteSet::write_back`, `commit` and `discard`. `commit_items_spec` gives the result of a commit for
every buffer, by `storeItems`, the items written back one after the other. `commit_spec` reads it,
for a well-formed buffer whose copies of slots have a record in the process pool alone, as the
commit of the specification. The counts of capabilities are then those that `CapsFrame` gives, and
when no item is an entry, the capability tables are as they were.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Vm Krepi.Spec.Objects Krepi.Statements
open Krepi.Statements.Vm (NoEntry)
open Krepi.Statements.Vm.Objects Krepi.Proofs.Objects Krepi.Proofs.Objects.Refinement
open Krepi.Proofs.Vm.Refinement.TryLemmas

namespace Krepi.Proofs.Vm.Refinement.ObjectsLemmas

/-! ## The items written back -/

/-- The table and the counters after the write-back of the items `l` in their order: each copy is
written over the table that the items before it leave, and counted against it. -/
def storeItems (l : List (objects.WriteKey × objects.WriteCopy)) (x : objects.ObjectTable × Audit) :
    objects.ObjectTable × Audit :=
  l.foldl (fun x e => (storeItem x.1 e.1 e.2, x.2.count (tableOf x.1) (keyOf e.1) (copyOf e.2))) x

theorem storeItems_append (l : List (objects.WriteKey × objects.WriteCopy))
    (e : objects.WriteKey × objects.WriteCopy) (x : objects.ObjectTable × Audit) :
    storeItems (l ++ [e]) x = (storeItem (storeItems l x).1 e.1 e.2,
      (storeItems l x).2.count (tableOf (storeItems l x).1) (keyOf e.1) (copyOf e.2)) := by
  simp only [storeItems, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- Without a write the counts of capabilities are those of the empty buffer. -/
theorem capsFrame_refl (t : objects.ObjectTable) : CapsFrame t .empty t :=
  ⟨rfl, rfl, fun _ _ _ hc => by rw [hc]; rfl⟩

/-- The counts of capabilities after the write-back of the items `l` and then of one more item
whose key differs from theirs. -/
theorem capsFrame_append {t u v : objects.ObjectTable} {l : List (Key × Copy)} {e : Key × Copy}
    (hn : ((l ++ [e]).map (·.1)).Nodup) (h1 : CapsFrame t ⟨l⟩ u) (h2 : CapsFrame u ⟨[e]⟩ v) :
    CapsFrame t ⟨l ++ [e]⟩ v := by
  refine ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, fun p i c hc => ?_⟩
  rw [h2.2.2 p i _ (h1.2.2 p i c hc), commit_slot?_any_append hn]
  generalize ((⟨l⟩ : WriteSet).slot? p i).any (·.owner?.isNone) = x
  generalize ((⟨[e]⟩ : WriteSet).slot? p i).any (·.owner?.isNone) = y
  cases x <;> cases y <;> rfl

/-- A copy that has no record unless it is that of a process slot is as the table holds it. -/
theorem copyAs_eq {k : Key} {c : Copy}
    (h : ∀ p i s, k = .slot p i → c = .slot s → p ≠ .process → s.record = .zero) :
    copyAs k c = c := by
  cases k <;> cases c <;> try rfl
  next p i s =>
    cases p
    case process => rfl
    all_goals
      have hr := h _ _ _ rfl rfl nofun
      obtain ⟨x, g, r⟩ := s
      obtain rfl : r = .zero := hr
      rfl

/-- The write-back of items with distinct keys whose copies fit the table, those of slots with a
record in the process pool alone, against the table before the first one. -/
theorem storeItems_facts {t : objects.ObjectTable}
    {l : List (objects.WriteKey × objects.WriteCopy)} (a : Audit)
    (hn : ((itemsAs l).map (·.1)).Nodup)
    (hf : ∀ e ∈ itemsAs l, Copy.fits (tableOf t) e.1 e.2 = true)
    (hz : ∀ e ∈ itemsAs l, copyAs e.1 e.2 = e.2) :
    tableOf (storeItems l (t, a)).1 = (⟨itemsAs l⟩ : WriteSet).result (tableOf t) ∧
      (storeItems l (t, a)).2 =
        (itemsAs l).foldl (fun b e => b.count (tableOf t) e.1 e.2) a ∧
      CapsFrame t ⟨itemsAs l⟩ (storeItems l (t, a)).1 := by
  obtain ⟨r, rfl⟩ : ∃ r, l = r.reverse := ⟨l.reverse, (List.reverse_reverse l).symm⟩
  induction r with
  | nil => exact ⟨rfl, rfl, capsFrame_refl t⟩
  | cons e r ih =>
    rw [List.reverse_cons] at hn hf hz ⊢
    have hi : itemsAs (r.reverse ++ [e]) = itemsAs r.reverse ++ [(keyOf e.1, copyOf e.2)] :=
      List.map_append
    rw [hi] at hn hf hz ⊢
    have hn' := hn
    rw [List.map_append, List.nodup_append] at hn'
    have hm : keyOf e.1 ∉ (itemsAs r.reverse).map (·.1) := fun hm =>
      hn'.2.2 _ hm _ (List.mem_singleton_self _) rfl
    obtain ⟨h1, h2, h3⟩ := ih hn'.1 (fun x hx => hf x (List.mem_append_left _ hx))
      fun x hx => hz x (List.mem_append_left _ hx)
    have he := List.mem_append_right (itemsAs r.reverse)
      (List.mem_singleton_self (keyOf e.1, copyOf e.2))
    have hz' : copyAs (keyOf e.1) (copyOf e.2) = copyOf e.2 := hz _ he
    have hf' : Copy.fits (tableOf t) (keyOf e.1) (copyOf e.2) = true := hf _ he
    simp only [storeItems_append]
    refine ⟨?_, ?_, capsFrame_append hn h3 (capsFrame_storeItem _ _ _ fun p i s hk hc => ?_)⟩
    · rw [tableOf_storeItem, hz', h1, result_append_single]
    · rw [h1, commit_count_result hm, h2, List.foldl_append]; rfl
    · rw [hk, hc] at hf'
      rw [h1]
      exact (fits_result ⟨itemsAs r.reverse⟩ (tableOf t) (.slot p i) (.slot s)).trans hf'

theorem entries_storeItems {l : List (objects.WriteKey × objects.WriteCopy)}
    (h : ∀ e ∈ l, ∀ p s, e.1 ≠ .Entry p s) (x : objects.ObjectTable × Audit) :
    (storeItems l x).1.capability_tables = x.1.capability_tables := by
  induction l generalizing x with
  | nil => rfl
  | cons e l ih =>
    exact (ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      (storeItem x.1 e.1 e.2, x.2.count (tableOf x.1) (keyOf e.1) (copyOf e.2))).trans
      (entries_storeItem x.1 e.2 (h e List.mem_cons_self))

theorem noEntry_items {ws : objects.WriteSet} (h : NoEntry ws) :
    ∀ e ∈ itemsOf ws, ∀ p s, e.1 ≠ .Entry p s := by
  intro e he p s hk
  have hl : ws.keys.val.length ≤ ws.copies.val.length := by simp
  have h1 := List.mem_map_of_mem (f := Prod.fst) he
  rw [itemsOf, List.map_take, List.map_fst_zip hl, hk] at h1
  exact h _ h1

/-! ## The loop -/

/-- The backward function of the six slices that the loop of `write_back` carries. -/
abbrev SlicesBack : Type :=
  Slice objects.ProcessSlot → Slice objects.ObjectSlot → Slice objects.ObjectSlot →
    Slice objects.ObjectSlot → Slice objects.ObjectSlot → Slice objects.CapabilityEntry →
    (Slice objects.ProcessSlot) × (Slice objects.ObjectSlot) × (Slice objects.ObjectSlot) ×
      (Slice objects.ObjectSlot) × (Slice objects.ObjectSlot) × (Slice objects.CapabilityEntry)

/-- The invariant of the loop of `write_back`: the slices are given back as they are, and `t'` and
`audit'` are the table and the counters after the write-back of the items `l`. -/
structure CommitInv (t : objects.ObjectTable) (audit : objects.Audit)
    (l : List (objects.WriteKey × objects.WriteCopy)) (back : SlicesBack)
    (t' : objects.ObjectTable) (audit' : objects.Audit) : Prop where
  back : ∀ s s1 s2 s3 s4 s5, back s s1 s2 s3 s4 s5 = (s, s1, s2, s3, s4, s5)
  stored : (t', auditOf audit') = storeItems l (t, auditOf audit)

/-- The loop of `write_back` from place `index`: the rest of the items, none beyond the arrays
whatever the length says. -/
theorem write_back_loop_spec (ws : objects.WriteSet) (t : objects.ObjectTable)
    (audit : objects.Audit) (hU : Usize64) (back : SlicesBack)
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
      have hr := index_usize_eq ws.keys index hkl
      have hc := index_usize_eq ws.copies index hcl
      have he : (itemsOf ws)[index.val]? =
          some (ws.keys.val[index.val], ws.copies.val[index.val]) := by
        simp only [itemsOf_getElem?, hk, ↓reduceIte, List.getElem?_eq_getElem hkl,
          List.getElem?_eq_getElem hcl, Option.bind_some, Option.map_some]
      generalize ws.keys.val[index.val] = wk at hr he
      generalize ws.copies.val[index.val] = wc at hc he
      obtain ⟨⟨x, sb, a1⟩, hx, hb, hs, ha⟩ := spec_iff.1
        (store_spec ⟨c, i, s, s1, s2, s3, s4, s5, os, a, qr⟩ au wk wc hU)
      obtain ⟨n, hn, hnv⟩ := spec_iff.1
        (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
      have hnv' : n.val = index.val + 1 := hnv
      simp only [h1, h64, ↓reduceIte, hr, hc, hx, hn, bind_ok, uncurry_apply_pair, spec_ok]
      refine ⟨?_, by omega⟩
      show CommitInv t audit ((itemsOf ws).take n.val) _ x a1
      have hT : (itemsOf ws).take n.val = (itemsOf ws).take index.val ++ [(wk, wc)] := by
        rw [hnv', List.take_add_one, he]; rfl
      rw [hT]
      refine ⟨fun _ _ _ _ _ _ => by simp only [hb _, hinv.back], ?_⟩
      rw [storeItems_append, ← hinv.stored]
      exact Prod.ext hs ha
    · have hT : (itemsOf ws).take index.val = itemsOf ws :=
        List.take_of_length_le (by simp [itemsOf]; scalar_tac)
      rw [hT] at hinv
      split
      · next h2 =>
        simp only [show ¬ index < 64#usize from fun h => h1 ⟨h2, h⟩, ↓reduceIte]
        exact spec_of_eq rfl hinv
      · exact spec_of_eq rfl hinv
  · exact h

/-! ## The write-back, the commit and the discard -/

/-- `WriteSet::write_back`: the items of a buffer of any length written back in their order. -/
theorem write_back_spec (ws : objects.WriteSet) (t : objects.ObjectTable) (audit : objects.Audit)
    (hU : Usize64) :
    objects.write_set.WriteSet.write_back ws t audit ⦃ t' back audit' =>
      InPlace t back ∧
        (t', auditOf audit') = storeItems (itemsOf ws) (t, auditOf audit) ⦄ := by
  have h0 : CommitInv t audit ((itemsOf ws).take (0#usize : Usize).val)
      (fun s s1 s2 s3 s4 s5 => (s, s1, s2, s3, s4, s5))
      ⟨t.capacities, t.first, t.processes, t.threads, t.endpoints, t.notifications,
        t.device_grants, t.capability_tables, t.directory, t.counts, t.kernel⟩ audit :=
    ⟨fun _ _ _ _ _ _ => rfl, rfl⟩
  obtain ⟨⟨c, i, s, s1, s2, s3, s4, s5, os, a, qr, au, back⟩, hx, h⟩ := spec_iff.1
    (write_back_loop_spec ws t audit hU _ _ _ _ _ _ _ _ _ _ _ _ _ _ h0)
  unfold objects.write_set.WriteSet.write_back
  simp only [hx, bind_ok, uncurry_apply_pair, spec_ok, uncurry'_pair]
  exact ⟨fun t1 => by simp only [h.back], h.stored⟩

/-- `WriteSet::commit` of any buffer: at an armed point the refusal, with the table and the
counters as they were; otherwise the write-back of its items. The buffer is empty after both. -/
theorem commit_items_spec (ws : objects.WriteSet) (t : objects.ObjectTable) (audit : objects.Audit)
    (point : objects.FaultPoint) (hU : Usize64) :
    objects.write_set.WriteSet.commit ws t audit point ⦃ r ws' t' back audit' =>
      ws' = { ws with len := 0#usize } ∧ InPlace t back ∧
        (point.armed = true → r = .Err .InjectedFault ∧ t' = t ∧ audit' = audit) ∧
        (point.armed = false → r = .Ok () ∧
          (t', auditOf audit') = storeItems (itemsOf ws) (t, auditOf audit)) ⦄ := by
  unfold objects.write_set.WriteSet.commit
  by_cases ha : point.armed
  · simp only [ha, ↓reduceIte, spec_ok, uncurry'_pair]
    exact ⟨by trivial, fun _ => rfl, fun _ => ⟨by trivial, by trivial, by trivial⟩, nofun⟩
  · have ha' : point.armed = false := by simpa using ha
    obtain ⟨⟨t', back, au⟩, hx, hb, hs⟩ := spec_iff.1 (write_back_spec ws t audit hU)
    simp only [ha', Bool.false_eq_true, ↓reduceIte, hx, bind_ok, uncurry_apply_pair, spec_ok,
      uncurry'_pair]
    exact ⟨by trivial, fun t2 => by simp only [hb _], nofun, fun _ => ⟨by trivial, hs⟩⟩

/-- `WriteSet::commit` of a well-formed buffer whose copies of slots have no record but in the
process pool: the commit of the specification, with the counts of capabilities of `CapsFrame` and,
without an entry among the items, the capability tables as they were. -/
theorem commit_spec {ws : objects.WriteSet} {B : WriteSet} {t : objects.ObjectTable}
    (audit : objects.Audit) (point : objects.FaultPoint) (hr : WriteSetRepr ws B)
    (hw : B.WellFormed (tableOf t))
    (hz : ∀ p i s, (Key.slot p i, Copy.slot s) ∈ B.entries → p ≠ .process → s.record = .zero)
    (hU : Usize64) :
    objects.write_set.WriteSet.commit ws t audit point ⦃ r ws' t' back audit' =>
      ws' = { ws with len := 0#usize } ∧ InPlace t back ∧
        (point.armed = true → r = .Err .InjectedFault ∧ t' = t ∧ audit' = audit) ∧
        (point.armed = false → r = .Ok () ∧
          B.commit (tableOf t) (auditOf audit) false = .ok (tableOf t', auditOf audit') ∧
          CapsFrame t B t' ∧ (NoEntry ws → t'.capability_tables = t.capability_tables)) ⦄ := by
  obtain ⟨⟨r, ws', t', back, au⟩, hx, he, hb, h1, h2⟩ := spec_iff.1
    (commit_items_spec ws t audit point hU)
  refine spec_of_eq hx ⟨he, hb, h1, fun ha => ?_⟩
  obtain ⟨hk, hs⟩ := h2 ha
  obtain rfl : B = ⟨itemsAs (itemsOf ws)⟩ := congrArg WriteSet.mk (writeSetRepr_entries hr)
  have hz' : ∀ e ∈ itemsAs (itemsOf ws), copyAs e.1 e.2 = e.2 := fun e he =>
    copyAs_eq fun p i s hk hc hp => hz p i s (by rw [← hk, ← hc]; exact he) hp
  have hf := storeItems_facts (auditOf audit) hw.2.1 hw.2.2 hz'
  have hE := fun hn => entries_storeItems (noEntry_items (ws := ws) hn) (t, auditOf audit)
  simp only [← hs] at hf hE
  refine ⟨hk, ?_, hf.2.2, hE⟩
  rw [hf.1, hf.2.1]; rfl

theorem write_set_discard_eq (ws : objects.WriteSet) :
    objects.write_set.WriteSet.discard ws = ok { ws with len := 0#usize } := rfl

/-- A buffer of no items, as a commit or a discard leaves it, stands for the empty buffer. -/
theorem repr_emptied (ws : objects.WriteSet) :
    WriteSetRepr { ws with len := 0#usize } .empty :=
  ⟨Nat.zero_le _, by simp [WriteSet.empty]⟩

end Krepi.Proofs.Vm.Refinement.ObjectsLemmas
