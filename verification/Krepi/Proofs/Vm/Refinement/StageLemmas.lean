module

public import Krepi.Proofs.Vm.Refinement.WriteBackLemmas
public import Krepi.Proofs.Vm.Refinement.QuotaLemmas
public import Krepi.Proofs.Vm.Refinement.RecordLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Objects.CountLemmas
import Krepi.Proofs.Objects.TableLemmas
import Krepi.Proofs.Objects.WriteSetLemmas

/-!
# VM: the write sets of the component

What the entries do with the write-set buffer: they stage the items of the VM head and of the rows,
which the object table has no copy of, charge or credit the quota record in the copy of the process
slot, and commit. `Grown` says that a buffer has items staged behind those it had. The general
theorems (`stage_links_spec`, `staged_record_spec`, `write_links_spec`, `write_charge_cases`, and
for `credit` `credit_some_spec` with a frame and `credit_none` without one) fix the result of a
function on every path, a full buffer and a refused change among them; the others (`stage_grown`,
`write_grown`, `write_empty`, `write_charge_spec`, `credit_spec`, `commit_settled`) say what an
entry needs. Before them stand the equations of `refused`, `carried` and `kept`, which pass an
error on.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Vm Krepi.Spec.Objects Krepi.Statements
open Krepi.Spec.Vm (State)
open Krepi.Statements.Vm (errorOf itemKey recordKey NoEntry ObjectsKept Staged)
open Krepi.Statements.Vm.Objects Krepi.Proofs.Objects Krepi.Proofs.Objects.Refinement
open Krepi.Proofs.Vm.Refinement.TryLemmas

namespace Krepi.Proofs.Vm.Refinement.ObjectsLemmas

/-! ## Errors and results -/

/-- The error of the component for an error of the object table. -/
def refusedOf : objects.ObjectError → vm.Error
  | .WrongPool => .WrongPool
  | .StaleReference => .StaleReference
  | .QuotaExceeded => .QuotaExceeded
  | .InjectedFault => .InjectedFault
  | _ => .InvalidState

theorem refused_eq (e : objects.ObjectError) : vm.checks.refused e = ok (refusedOf e) := by
  cases e <;> rfl

theorem errorOf_refusedOf (e : objects.ObjectError) :
    errorOf (refusedOf e) = .ofObject (objectErrorOf e) := by
  cases e <;> rfl

/-- A result of the object table as one of the component. -/
def carriedOf : core.result.Result Unit objects.ObjectError → core.result.Result Unit vm.Error
  | .Ok _ => .Ok ()
  | .Err e => .Err (refusedOf e)

theorem carried_eq (r : core.result.Result Unit objects.ObjectError) :
    vm.checks.carried r = ok (carriedOf r) := by
  cases r with
  | Ok _ => rfl
  | Err e => simp only [vm.checks.carried, refused_eq, bind_ok, carriedOf]

theorem kept_ok {T : Type} (v : T) (ws : objects.WriteSet) :
    vm.operations.kept (.Ok v) ws = ok (.Ok v, ws) := rfl

/-- The error of a part of an entry discards the buffer. -/
theorem kept_err {T : Type} (e : vm.Error) (ws : objects.WriteSet) :
    vm.operations.kept (.Err e : core.result.Result T vm.Error) ws =
      ok (.Err e, { ws with len := 0#usize }) := by
  simp only [vm.operations.kept, write_set_discard_eq, bind_ok]

theorem resolve_eq {s : State} {r : ObjectRef} {i : Nat} (h : s.resolve r = .ok i) :
    i = r.slot.toNat := by
  rw [State.resolve] at h
  split at h
  · exact (Except.ok.inj h).symm
  · cases h

/-- `record_of`: the quota record of the process that the reference names, or the error of its
resolution. -/
theorem record_of_spec {s : State} {t : objects.ObjectTable} (hT : tableOf t = s.kernel.table)
    (p : objects.ObjectRef) :
    vm.checks.record_of t p ⦃ r t' back => (t' = t ∧ InPlace t back) ∧
      match r, s.resolve (refOf p) with
      | .Ok R, .ok i => i = (refOf p).slot.toNat ∧ recordOf R = s.recordAt i
      | .Err e, .error y => errorOf e = y
      | _, _ => False ⦄ := by
  obtain ⟨x, hx, h⟩ := spec_iff.1 (resolve_spec t p .Process)
  have h' : Agrees (slotOf · = ·) objectErrorOf x
      (s.kernel.table.resolve (refOf p) .process) := by rw [← hT]; exact h
  unfold vm.checks.record_of
  cases hr : s.kernel.table.resolve (refOf p) .process with
  | ok y =>
    have hs : s.resolve (refOf p) = .ok (refOf p).slot.toNat := by rw [State.resolve, hr]
    rw [hr] at h'
    cases x with
    | Err e => exact False.elim h'
    | Ok S =>
      have h2 : slotOf S = y := h'
      obtain ⟨q, hq, -, h3, -⟩ := resolve_ok hr
      obtain rfl : Pool.process = q := Option.some.inj hq
      simp only [hx, hs, bind_ok, spec_ok, uncurry'_pair]
      refine ⟨⟨by trivial, fun _ => rfl⟩, by trivial, ?_⟩
      rw [State.recordAt, h3, ← h2]; rfl
  | error y =>
    have hs : s.resolve (refOf p) = .error (.ofObject y) := by rw [State.resolve, hr]
    rw [hr] at h'
    cases x with
    | Ok S => exact False.elim h'
    | Err e =>
      have h2 : objectErrorOf e = y := h'
      simp only [hx, hs, refused_eq, bind_ok, spec_ok, uncurry'_pair]
      exact ⟨⟨by trivial, fun _ => rfl⟩, by rw [errorOf_refusedOf, h2]⟩

/-! ## Keys -/

/-- The key of the code for the item of a link in the table of a process slot. -/
def keyAt (slot link : U32) : objects.WriteKey :=
  .Other ⟨BitVec.ofNat UScalarTy.U64.numBits (0x564d524547530000 + slot.val * 257 + link.val)⟩

theorem keyOf_keyAt (slot link : U32) :
    keyOf (keyAt slot link) = itemKey slot.val link.val := by
  have h1 := u32_lt slot
  have h2 := u32_lt link
  have h : 0x564d524547530000 + slot.val * 257 + link.val < 2 ^ 64 := by omega
  exact congrArg Key.other ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt h))

theorem key_eq (slot link : U32) : vm.regions.key slot link = ok (keyAt slot link) := by
  have h1 := u32_lt slot
  have h2 := u32_lt link
  have c (x : U32) : (UScalar.cast .U64 x).val = x.val := by
    have h := u32_lt x
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (show x.val < 2 ^ 64 by omega)
  have v1 : (257#u64 : U64).val = 257 := rfl
  have v2 : (6218717117971365888#u64 : U64).val = 6218717117971365888 := rfl
  obtain ⟨m, hm, hmv⟩ := spec_iff.1 (U64.mul_spec (x := UScalar.cast .U64 slot) (y := 257#u64)
    (by rw [c, v1, U64.max_eq]; omega))
  rw [c, v1] at hmv
  obtain ⟨n, hn, hnv⟩ := spec_iff.1 (U64.add_spec (x := 6218717117971365888#u64) (y := m)
    (by rw [hmv, v2, U64.max_eq]; omega))
  rw [hmv, v2] at hnv
  obtain ⟨o, ho, hov⟩ := spec_iff.1 (U64.add_spec (x := n) (y := UScalar.cast .U64 link)
    (by rw [hnv, c, U64.max_eq]; omega))
  rw [hnv, c] at hov
  have he : keyAt slot link = .Other o := by
    refine congrArg objects.WriteKey.Other (UScalar.eq_of_val_eq ?_)
    rw [hov]; exact Key.other.inj (keyOf_keyAt slot link)
  unfold vm.regions.key
  simp only [lift, bind_ok, table_keys_eq, keys_eq, hm, hn, ho, he]

theorem itemKey_inj {i a b : Nat} : itemKey i a = itemKey i b ↔ a = b := by
  simp only [itemKey, Key.other.injEq]; omega

/-- The key of an item is not that of an entry of a capability table. -/
theorem itemKey_ne_entry {i link : Nat} (hi : i < 2 ^ 32) (hl : link < 2 ^ 32) (p s : U32) :
    itemKey i link ≠ keyOf (.Entry p s) := by
  simp only [itemKey, keyOf, ne_eq, Key.other.injEq]; omega

theorem record_key_eq (slot : U32) :
    vm.operations.record_key slot = ok (.Slot .Process slot) := rfl

/-! ## Lists without repetition -/

theorem nodup_eraseDups : ∀ l : List Nat, l.eraseDups.Nodup
  | [] => List.nodup_nil
  | a :: l => by
    rw [List.eraseDups_cons, List.nodup_cons, List.mem_eraseDups, List.mem_filter]
    exact ⟨fun h => by simp at h, nodup_eraseDups _⟩
  termination_by l => l.length
  decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le ..)

theorem eraseDups_length_le {l m : List Nat} (h : ∀ a ∈ l, a ∈ m) :
    l.eraseDups.length ≤ m.length :=
  (nodup_eraseDups l).length_le_of_subset fun a ha => h a (List.mem_eraseDups.1 ha)

theorem eraseDups_snoc (l : List Nat) (x : Nat) :
    (l ++ [x]).eraseDups = if x ∈ l then l.eraseDups else l.eraseDups ++ [x] := by
  rw [List.eraseDups_append, List.removeAll]
  by_cases h : x ∈ l <;> simp [h, List.eraseDups_cons]

/-- The links of a write set of the VM head and one row, each once. -/
theorem eraseDups_row {l : Nat} (h : 0 < l) : [0, l, l, l].eraseDups = [0, l] := by
  have hl : ¬ l = 0 := by omega
  simp [List.eraseDups_cons, hl]

/-! ## Items without a copy -/

/-- The items of the links of process slot `i`, each once: the object table has no copy of them. -/
def itemsAt (i : Nat) (links : List Nat) : List (Key × Copy) :=
  links.eraseDups.map fun l => (itemKey i l, .none)

theorem itemsAt_nil (i : Nat) : itemsAt i [] = [] := by simp [itemsAt]

theorem itemsAt_keys (i : Nat) (l : List Nat) :
    (itemsAt i l).map (·.1) = l.eraseDups.map (itemKey i) := by
  unfold itemsAt; exact List.map_map

theorem items_ne_entry {i : Nat} {l : List Nat} (hi : i < 2 ^ 32) (hl : ∀ x ∈ l, x < 2 ^ 32) :
    ∀ e ∈ itemsAt i l, ∀ p s, e.1 ≠ keyOf (.Entry p s) := by
  intro e he p s
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
  exact itemKey_ne_entry hi (hl x (List.mem_eraseDups.1 hx)) p s

/-- Whether an item is one of the object table, not of another component. -/
def isOwn (e : Key × Copy) : Bool := match e.1 with | .other _ => false | _ => true

theorem isOwn_eq_false {e : Key × Copy} : isOwn e = false ↔ ∃ n, e.1 = .other n := by
  obtain ⟨k, c⟩ := e
  cases k <;> simp [isOwn]

/-- The items that the object table takes: those whose key is not of another component. -/
def own (B : WriteSet) : List (Key × Copy) := B.entries.filter isOwn

theorem foldl_own {σ : Type} (f : σ → Key × Copy → σ) (hf : ∀ s e, isOwn e = false → f s e = s)
    (l : List (Key × Copy)) (s : σ) : (l.filter isOwn).foldl f s = l.foldl f s := by
  induction l generalizing s with
  | nil => rfl
  | cons e l ih =>
    cases h : isOwn e with
    | true => rw [List.filter_cons_of_pos h, List.foldl_cons, List.foldl_cons, ih]
    | false => rw [List.filter_cons_of_neg (by simp [h]), List.foldl_cons, hf s e h, ih]

/-- The commit takes the items of the object table alone. -/
theorem commit_own {B B' : WriteSet} (h : own B = own B') (T : ObjectTable) (a : Audit) :
    B.commit T a false = B'.commit T a false := by
  have key (C : WriteSet) : C.commit T a false =
      .ok ((own C).foldl (fun t e => t.writeBack e.1 e.2) T,
        (own C).foldl (fun b e => b.count T e.1 e.2) a) := by
    have h1 := foldl_own (fun (t : ObjectTable) e => t.writeBack e.1 e.2) (fun t e he => by
      obtain ⟨k, c⟩ := e
      obtain ⟨n, rfl⟩ := isOwn_eq_false.1 he
      cases c <;> rfl) C.entries T
    have h2 := foldl_own (fun (b : Audit) e => b.count T e.1 e.2) (fun b e he => by
      obtain ⟨k, c⟩ := e
      obtain ⟨n, rfl⟩ := isOwn_eq_false.1 he
      cases c <;> rfl) C.entries a
    rw [own, h1, h2]; rfl
  rw [key B, key B', h]

theorem slot?_own {B B' : WriteSet} (h : own B = own B') (p : Pool) (i : Nat) :
    B.slot? p i = B'.slot? p i := by
  have hf (l : List (Key × Copy)) : (⟨l.filter isOwn⟩ : WriteSet).find? (.slot p i) =
      (⟨l⟩ : WriteSet).find? (.slot p i) := by
    induction l with
    | nil => rfl
    | cons e l ih =>
      cases h : isOwn e with
      | true => rw [List.filter_cons_of_pos h, find?_cons, find?_cons, ih]
      | false =>
        obtain ⟨n, hn⟩ := isOwn_eq_false.1 h
        rw [List.filter_cons_of_neg (by simp [h]), find?_cons,
          ite_eq_right (by rw [hn]; exact nofun), ih]
  have key (C : WriteSet) : C.slot? p i = (⟨own C⟩ : WriteSet).slot? p i := by
    simp only [WriteSet.slot?, own, hf C.entries]
  rw [key B, key B', h]

theorem capsFrame_own {t t' : objects.ObjectTable} {B B' : WriteSet} (h : own B = own B')
    (hc : CapsFrame t B t') : CapsFrame t B' t' :=
  ⟨hc.1, hc.2.1, fun p i c hi => by rw [← slot?_own h]; exact hc.2.2 p i c hi⟩

theorem own_append_items (B : WriteSet) (i : Nat) (l : List Nat) :
    own ⟨B.entries ++ itemsAt i l⟩ = own B := by
  have h : (itemsAt i l).filter isOwn = [] := by
    rw [List.filter_eq_nil_iff]
    intro e he
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 he
    exact Bool.false_ne_true
  simp only [own, List.filter_append, h, List.append_nil]

/-- A well-formed buffer with items of links behind its own that it does not hold. -/
theorem wellFormed_items {T : ObjectTable} {B : WriteSet} {i : Nat} {l : List Nat}
    (hw : B.WellFormed T) (hn : ∀ x ∈ l, itemKey i x ∉ B.keys)
    (hl : B.entries.length + l.eraseDups.length ≤ W) :
    (⟨B.entries ++ itemsAt i l⟩ : WriteSet).WellFormed T := by
  refine ⟨?_, ?_, fun e he => ?_⟩
  · show (B.entries ++ itemsAt i l).length ≤ W
    rw [List.length_append, itemsAt, List.length_map]; exact hl
  · show ((B.entries ++ itemsAt i l).map (·.1)).Nodup
    rw [List.map_append, itemsAt_keys, List.nodup_append]
    refine ⟨hw.2.1, List.Nodup.map_on (fun x _ y _ h => itemKey_inj.1 h) (nodup_eraseDups l),
      fun a ha b hb h => ?_⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
    exact hn x (List.mem_eraseDups.1 hx) (h ▸ ha)
  · rcases List.mem_append.1 he with he | he
    · exact hw.2.2 e he
    · obtain ⟨x, -, rfl⟩ := List.mem_map.1 he; rfl

/-! ## Items staged behind those of a buffer -/

/-- `ws'` stands for the items of `B` with the items `es` staged behind them, and its array of keys
is that of `ws` at every place but those of `es`. That `ws` stands for `B` is not a part of it. -/
structure Grown (ws ws' : objects.WriteSet) (B : WriteSet) (es : List (Key × Copy)) : Prop where
  repr : WriteSetRepr ws' ⟨B.entries ++ es⟩
  kept : ∀ j, j < B.entries.length ∨ B.entries.length + es.length ≤ j →
    ws'.keys.val[j]? = ws.keys.val[j]?

section Grown

variable {ws ws₁ ws' : objects.WriteSet} {B : WriteSet} {es es' : List (Key × Copy)}

theorem Grown.refl (h : WriteSetRepr ws B) : Grown ws ws B [] :=
  ⟨by rw [List.append_nil]; exact h, fun _ _ => rfl⟩

theorem Grown.trans (h : Grown ws ws₁ B es) (h' : Grown ws₁ ws' ⟨B.entries ++ es⟩ es') :
    Grown ws ws' B (es ++ es') := by
  refine ⟨by rw [← List.append_assoc]; exact h'.repr, fun j hj => ?_⟩
  have h2 := h'.kept j
  simp only [List.length_append] at h2 hj
  exact (h2 (by omega)).trans (h.kept j (by omega))

theorem Grown.keys_eq (h : Grown ws ws' B es) :
    ((ws'.keys.val.drop B.entries.length).take es.length).map keyOf = es.map (·.1) := by
  have hl : ws'.len.val = B.entries.length + es.length := by
    have h1 := writeSetRepr_len h.repr
    simp only [List.length_append] at h1
    exact h1.symm
  have hk : B.entries.map (·.1) ++ es.map (·.1) =
      (ws'.keys.val.take (B.entries.length + es.length)).map keyOf := by
    rw [← List.map_append, ← hl, ← keysOf_eq]; exact writeSetRepr_keysOf h.repr
  have e : List.drop B.entries.length (B.entries.map (·.1) ++ es.map (·.1)) = es.map (·.1) :=
    List.drop_left' (by rw [List.length_map])
  rw [← e, hk, ← List.map_drop, List.drop_take, Nat.add_sub_cancel_left]

/-- The places of the staged items, whatever the length of the buffer after the commit. -/
theorem Grown.staged (h : Grown ws ws' B es) {keys : List Key} (hp : (es.map (·.1)).Perm keys)
    (n : Usize) : Staged ws { ws' with len := n } B.entries.length keys := by
  have hl : keys.length = es.length := by rw [← hp.length_eq, List.length_map]
  refine ⟨?_, fun j hj => h.kept j (by rw [hl] at hj; exact hj)⟩
  show (((ws'.keys.val.drop B.entries.length).take keys.length).map keyOf).Perm keys
  rw [hl, h.keys_eq]; exact hp

/-- Staged items whose keys are not those of entries bring no entry into the buffer. -/
theorem Grown.noEntry (h : Grown ws ws' B es) (hB : WriteSetRepr ws B)
    (hk : ∀ e ∈ es, ∀ p s, e.1 ≠ keyOf (.Entry p s)) (hn : NoEntry ws) : NoEntry ws' := by
  intro key hm
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hm
  have hl := writeSetRepr_len h.repr
  have hl' := writeSetRepr_len hB
  simp only [List.length_append] at hl
  rw [List.getElem?_take] at hj
  split at hj
  · next hlt =>
    by_cases hb : j < B.entries.length
    · refine hn key (List.mem_iff_getElem?.2 ⟨j, ?_⟩)
      rw [List.getElem?_take, ite_eq_left (by omega), ← h.kept j (.inl hb)]; exact hj
    · have hm' : keyOf key ∈ es.map (·.1) := by
        rw [← h.keys_eq]
        refine List.mem_map_of_mem (List.mem_iff_getElem?.2 ⟨j - B.entries.length, ?_⟩)
        rw [List.getElem?_take, ite_eq_left (by omega), List.getElem?_drop,
          Nat.add_sub_cancel' (by omega)]
        exact hj
      obtain ⟨e, he, hke⟩ := List.mem_map.1 hm'
      cases key with
      | Entry p s => exact hk e he p s hke
      | _ => trivial
  · cases hj

theorem noEntry_of_empty (h : WriteSetRepr ws .empty) : NoEntry ws := by
  intro key hk
  rw [← writeSetRepr_len h] at hk
  exact absurd hk List.not_mem_nil

theorem pushItem_keys (t : objects.ObjectTable) (k : objects.WriteKey) {j : Nat}
    (h : j ≠ ws.len.val) : (pushItem t ws k).keys.val[j]? = ws.keys.val[j]? := by
  simp only [pushItem, Array.set_val_eq]
  exact List.getElem?_set_ne (Ne.symm h)

theorem grown_pushItem (t : objects.ObjectTable) (hB : WriteSetRepr ws B)
    (hl : ws.len.val < 64) (k : objects.WriteKey) :
    Grown ws (pushItem t ws k) B [(keyOf k, (tableOf t).item (keyOf k))] := by
  refine ⟨writeSetRepr_pushItem hB t hl k, fun j hj => pushItem_keys t k ?_⟩
  have := writeSetRepr_len hB
  simp only [List.length_singleton] at hj
  omega

/-- A staged item whose copy is then replaced. -/
theorem grown_putCopy (t : objects.ObjectTable) (hB : WriteSetRepr ws B) (hl : ws.len.val < 64)
    {k : objects.WriteKey} (hk : keyOf k ∉ keysOf ws) (c : objects.WriteCopy) :
    Grown ws (putCopy (pushItem t ws k) k c) B [(keyOf k, copyOf c)] := by
  obtain ⟨h1, h2, h3⟩ := putCopy_pushItem t hl hk c
  refine ⟨⟨by rw [h2]; exact hl, ?_⟩, fun j hj => ?_⟩
  · show B.entries ++ [(keyOf k, copyOf c)] = itemsAs (itemsOf (putCopy (pushItem t ws k) k c))
    simp only [h3, itemsAs, List.map_append, List.map_cons, List.map_nil, writeSetRepr_entries hB]
  · have := writeSetRepr_len hB
    simp only [List.length_singleton] at hj
    rw [h1]; exact pushItem_keys t k (by omega)

end Grown

/-! ## Staging -/

/-- The result and the buffer after the staging of the keys one after the other, up to the first
new key that finds the buffer full. -/
def stagedKeys (t : objects.ObjectTable) :
    List objects.WriteKey → objects.WriteSet → core.result.Result Unit vm.Error × objects.WriteSet
  | [], ws => (.Ok (), ws)
  | k :: ks, ws =>
    if keyOf k ∈ keysOf ws then stagedKeys t ks ws
    else if 64 ≤ ws.len.val then (.Err .InvalidState, ws)
    else stagedKeys t ks (pushItem t ws k)

theorem stage_cases (hU : Usize64) (t : objects.ObjectTable) (ws : objects.WriteSet)
    (k : objects.WriteKey) :
    ∃ r ws₁, objects.write_set.WriteSet.stage ws t k = ok (r, ws₁) ∧
      ((r = .Ok () ∧ ∀ ks, stagedKeys t (k :: ks) ws = stagedKeys t ks ws₁) ∨
        (r = .Err .WriteSetFull ∧
          ∀ ks, stagedKeys t (k :: ks) ws = (.Err .InvalidState, ws₁))) := by
  rw [stage_eq ws t k hU]
  by_cases hm : keyOf k ∈ keysOf ws
  · refine ⟨.Ok (), ws, ?_, .inl ⟨rfl, fun ks => ?_⟩⟩
    · rw [ite_eq_left hm]
    · rw [stagedKeys, ite_eq_left hm]
  · by_cases hl : 64 ≤ ws.len.val
    · refine ⟨.Err .WriteSetFull, ws, ?_, .inr ⟨rfl, fun ks => ?_⟩⟩
      · rw [ite_eq_right hm, ite_eq_left hl]
      · rw [stagedKeys, ite_eq_right hm, ite_eq_left hl]
    · refine ⟨.Ok (), pushItem t ws k, ?_, .inl ⟨rfl, fun ks => ?_⟩⟩
      · rw [ite_eq_right hm, ite_eq_right hl]
      · rw [stagedKeys, ite_eq_right hm, ite_eq_right hl]

theorem index_of_val {α : Type} {n : Usize} {v : Std.Array α n} {l : List α} (h : v.val = l)
    (i : Usize) {x : α} (hx : l[i.val]? = some x) : Array.index_usize v i = ok x := by
  subst h
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hx
  exact index_usize_eq v i hi

theorem four_links (v : Std.Array U32 4#usize) : ∃ a b c d, v.val = [a, b, c, d] := by
  have h : v.val.length = 4 := by simp
  generalize v.val = l at h
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, l⟩⟩⟩⟩⟩
  all_goals simp only [List.length_cons, List.length_nil] at h
  all_goals first | omega | exact ⟨_, _, _, _, rfl⟩

/-- `stage`, whatever the buffer holds: the items of the four links one after the other. -/
theorem stage_links_spec (hU : Usize64) (t : objects.ObjectTable) (ws : objects.WriteSet)
    (slot : U32) (links : Std.Array U32 4#usize) :
    vm.operations.stage t ws slot links ⦃ r t' back ws' =>
      t' = t ∧ InPlace t back ∧ (r, ws') = stagedKeys t (links.val.map (keyAt slot)) ws ⦄ := by
  obtain ⟨a, b, c, d, hl⟩ := four_links links
  have i0 : Array.index_usize links 0#usize = ok a := index_of_val hl _ rfl
  have i1 : Array.index_usize links 1#usize = ok b := index_of_val hl _ rfl
  have i2 : Array.index_usize links 2#usize = ok c := index_of_val hl _ rfl
  have i3 : Array.index_usize links 3#usize = ok d := index_of_val hl _ rfl
  unfold vm.operations.stage
  simp only [i0, i1, i2, i3, key_eq, bind_ok, hl, List.map_cons, List.map_nil]
  obtain ⟨_, w1, h1, ⟨rfl, c1⟩ | ⟨rfl, c1⟩⟩ := stage_cases hU t ws (keyAt slot a)
  · obtain ⟨_, w2, h2, ⟨rfl, c2⟩ | ⟨rfl, c2⟩⟩ := stage_cases hU t w1 (keyAt slot b)
    · obtain ⟨_, w3, h3, ⟨rfl, c3⟩ | ⟨rfl, c3⟩⟩ := stage_cases hU t w2 (keyAt slot c)
      · obtain ⟨_, w4, h4, ⟨rfl, c4⟩ | ⟨rfl, c4⟩⟩ := stage_cases hU t w3 (keyAt slot d)
        all_goals
          simp only [h1, h2, h3, h4, bind_ok, uncurry_apply_pair, carried_eq, carriedOf, branch_ok,
            spec_ok, uncurry'_pair]
          exact ⟨by trivial, fun _ => rfl, by rw [c1, c2, c3, c4]; rfl⟩
      · simp only [h1, h2, h3, bind_ok, uncurry_apply_pair, carried_eq, carriedOf, branch_ok,
          branch_err, from_residual_err, spec_ok, uncurry'_pair]
        exact ⟨by trivial, fun _ => rfl, by rw [c1, c2, c3]; rfl⟩
    · simp only [h1, h2, bind_ok, uncurry_apply_pair, carried_eq, carriedOf, branch_ok,
        branch_err, from_residual_err, spec_ok, uncurry'_pair]
      exact ⟨by trivial, fun _ => rfl, by rw [c1, c2]; rfl⟩
  · simp only [h1, bind_ok, uncurry_apply_pair, carried_eq, carriedOf, branch_err,
      from_residual_err, spec_ok, uncurry'_pair]
    exact ⟨by trivial, fun _ => rfl, by rw [c1]; rfl⟩

/-- The staging of links into a buffer with room for them that does not hold them: `done` are the
links staged before. -/
theorem stagedKeys_grown (t : objects.ObjectTable) {ws : objects.WriteSet} {B : WriteSet}
    (slot : U32) (ls : List U32) : ∀ (done : List Nat) {ws₀ : objects.WriteSet},
      Grown ws ws₀ B (itemsAt slot.val done) → (∀ l ∈ ls, itemKey slot.val l.val ∉ B.keys) →
      B.entries.length + (done ++ ls.map (·.val)).eraseDups.length ≤ W →
      ∃ w, stagedKeys t (ls.map (keyAt slot)) ws₀ = (.Ok (), w) ∧
        Grown ws w B (itemsAt slot.val (done ++ ls.map (·.val))) := by
  induction ls with
  | nil =>
    intro done ws₀ h _ _
    exact ⟨ws₀, rfl, by rw [List.map_nil, List.append_nil]; exact h⟩
  | cons x ls ih =>
    intro done ws₀ h hn hr
    have hK : keysOf ws₀ = B.keys ++ done.eraseDups.map (itemKey slot.val) := by
      rw [← writeSetRepr_keysOf h.repr, ← itemsAt_keys]; exact List.map_append
    have hd : done ++ (x :: ls).map (·.val) = (done ++ [x.val]) ++ ls.map (·.val) := by simp
    rw [hd] at hr ⊢
    have hn' : ∀ l ∈ ls, itemKey slot.val l.val ∉ B.keys := fun l hl =>
      hn l (List.mem_cons_of_mem _ hl)
    by_cases hx : x.val ∈ done
    · have hm : keyOf (keyAt slot x) ∈ keysOf ws₀ := by
        rw [keyOf_keyAt, hK]
        exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_eraseDups.2 hx))
      rw [List.map_cons, stagedKeys, ite_eq_left hm]
      refine ih _ ?_ hn' hr
      rw [itemsAt, eraseDups_snoc, ite_eq_left hx]; exact h
    · have hm : ¬ keyOf (keyAt slot x) ∈ keysOf ws₀ := by
        rw [keyOf_keyAt, hK, List.mem_append, List.mem_map]
        rintro (h1 | ⟨y, hy, he⟩)
        · exact hn x List.mem_cons_self h1
        · exact hx (itemKey_inj.1 he ▸ List.mem_eraseDups.1 hy)
      have hi : itemsAt slot.val (done ++ [x.val]) =
          itemsAt slot.val done ++ [(itemKey slot.val x.val, .none)] := by
        rw [itemsAt, eraseDups_snoc, ite_eq_right hx, List.map_append]; rfl
      have hl : ws₀.len.val < 64 := by
        have h1 := writeSetRepr_len h.repr
        have h2 : (done ++ [x.val]).eraseDups.length ≤
            (done ++ [x.val] ++ ls.map (·.val)).eraseDups.length :=
          eraseDups_length_le fun a ha => List.mem_eraseDups.2 (List.mem_append_left _ ha)
        have h3 : (done ++ [x.val]).eraseDups.length = done.eraseDups.length + 1 := by
          rw [eraseDups_snoc, ite_eq_right hx, List.length_append, List.length_singleton]
        simp only [List.length_append, itemsAt, List.length_map] at h1
        simp only [W] at hr
        omega
      rw [List.map_cons, stagedKeys, ite_eq_right hm, ite_eq_right (by omega)]
      refine ih _ ?_ hn' hr
      rw [hi]
      have hp := grown_pushItem t h.repr hl (keyAt slot x)
      rw [keyOf_keyAt] at hp
      exact h.trans hp

theorem stagedKeys_links (t : objects.ObjectTable) {ws : objects.WriteSet} {B : WriteSet}
    {slot : U32} {links : Std.Array U32 4#usize} (hB : WriteSetRepr ws B)
    (hn : ∀ l ∈ links.val, itemKey slot.val l.val ∉ B.keys)
    (hr : B.entries.length + (links.val.map (·.val)).eraseDups.length ≤ W) :
    ∃ w, stagedKeys t (links.val.map (keyAt slot)) ws = (.Ok (), w) ∧
      Grown ws w B (itemsAt slot.val (links.val.map (·.val))) :=
  stagedKeys_grown t slot links.val [] (by rw [itemsAt_nil]; exact Grown.refl hB) hn hr

/-- `stage` of links that the buffer does not hold and has room for. -/
theorem stage_grown (hU : Usize64) (t : objects.ObjectTable) {ws : objects.WriteSet} {B : WriteSet}
    {slot : U32} {links : Std.Array U32 4#usize} (hB : WriteSetRepr ws B)
    (hn : ∀ l ∈ links.val, itemKey slot.val l.val ∉ B.keys)
    (hr : B.entries.length + (links.val.map (·.val)).eraseDups.length ≤ W) :
    vm.operations.stage t ws slot links ⦃ r t' back ws' =>
      r = .Ok () ∧ t' = t ∧ InPlace t back ∧
        Grown ws ws' B (itemsAt slot.val (links.val.map (·.val))) ⦄ := by
  obtain ⟨w, hs, hg⟩ := stagedKeys_links t hB hn hr
  obtain ⟨⟨r, t', back, ws'⟩, hx, ht, hb, hm⟩ := spec_iff.1 (stage_links_spec hU t ws slot links)
  rw [hs] at hm
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hm
  exact spec_of_eq hx ⟨rfl, ht, hb, hg⟩

/-! ## The write-back behind the staging -/

/-- `write`, whatever the buffer holds: the error of the staging, with nothing written, or the
commit of the buffer that the staging leaves. -/
theorem write_links_spec (hU : Usize64) (t : objects.ObjectTable) (ws : objects.WriteSet)
    (audit : objects.Audit) (slot : U32) (links : Std.Array U32 4#usize)
    (point : objects.FaultPoint) :
    vm.operations.write t ws audit slot links point ⦃ r t' back ws' audit' =>
      InPlace t back ∧
        match stagedKeys t (links.val.map (keyAt slot)) ws with
        | (.Err e, ws₁) => r = .Err e ∧ t' = t ∧ ws' = ws₁ ∧ audit' = audit
        | (.Ok _, ws₁) => ∃ r₀ back₀, objects.write_set.WriteSet.commit ws₁ t audit point =
            ok (r₀, ws', t', back₀, audit') ∧ r = carriedOf r₀ ⦄ := by
  obtain ⟨⟨r1, t1, b1, w1⟩, h1, ht, hb1, hs⟩ := spec_iff.1 (stage_links_spec hU t ws slot links)
  obtain rfl : t = t1 := ht.symm
  unfold vm.operations.write
  rw [← hs]
  cases r1 with
  | Err e =>
    simp only [h1, bind_ok, uncurry_apply_pair, branch_err, from_residual_err, spec_ok,
      uncurry'_pair]
    exact ⟨fun x => by simp only [hb1 _], by trivial, by trivial, by trivial, by trivial⟩
  | Ok u =>
    obtain ⟨⟨r0, w2, t2, b2, a2⟩, h2, -, hb2, -⟩ := spec_iff.1
      (commit_items_spec w1 t audit point hU)
    simp only [h1, h2, bind_ok, uncurry_apply_pair, branch_ok, carried_eq, spec_ok,
      uncurry'_pair]
    exact ⟨fun x => by simp only [hb1 _, hb2 _], r0, b2, rfl, rfl⟩

/-- `write` of links behind the items of a buffer that stands for `B`: at an armed point the
refusal; otherwise the commit of `B`, since the object table has no copy of the items added. -/
theorem write_grown (hU : Usize64) {t : objects.ObjectTable} {ws : objects.WriteSet} {B : WriteSet}
    {slot : U32} {links : Std.Array U32 4#usize} (audit : objects.Audit)
    (point : objects.FaultPoint) (hB : WriteSetRepr ws B) (hw : B.WellFormed (tableOf t))
    (hz : ∀ p i s, (Key.slot p i, Copy.slot s) ∈ B.entries → p ≠ .process → s.record = .zero)
    (hn : ∀ l ∈ links.val, itemKey slot.val l.val ∉ B.keys)
    (hr : B.entries.length + (links.val.map (·.val)).eraseDups.length ≤ W) :
    vm.operations.write t ws audit slot links point ⦃ r t' back ws' audit' =>
      (WriteSetRepr ws' .empty ∧ InPlace t back ∧ Staged ws ws' B.entries.length
        ((links.val.map (·.val)).eraseDups.map (itemKey slot.val))) ∧
      (point.armed = true → r = .Err .InjectedFault ∧ t' = t ∧ audit' = audit) ∧
      (point.armed = false → r = .Ok () ∧
        B.commit (tableOf t) (auditOf audit) false = .ok (tableOf t', auditOf audit') ∧
        CapsFrame t B t' ∧ (NoEntry ws → t'.capability_tables = t.capability_tables)) ⦄ := by
  have hl : ∀ x ∈ links.val.map (·.val), ∃ l ∈ links.val, l.val = x := fun x => List.mem_map.1
  have hO := own_append_items B slot.val (links.val.map (·.val))
  obtain ⟨w, hs, hg⟩ := stagedKeys_links t hB hn hr
  obtain ⟨⟨r, t', back, ws', au⟩, hx, hb, hm⟩ := spec_iff.1
    (write_links_spec hU t ws audit slot links point)
  rw [hs] at hm
  obtain ⟨r₀, b₀, hc, rfl⟩ := hm
  have hw' := wellFormed_items hw (fun x hx => by obtain ⟨l, h1, rfl⟩ := hl x hx; exact hn l h1) hr
  have hz' : ∀ p i s, (Key.slot p i, Copy.slot s) ∈
      B.entries ++ itemsAt slot.val (links.val.map (·.val)) → p ≠ .process → s.record = .zero := by
    intro p i s h hp
    rcases List.mem_append.1 h with h | h
    · exact hz p i s h hp
    · obtain ⟨_, -, h⟩ := List.mem_map.1 h
      exact nomatch (Prod.mk.inj h).2
  obtain ⟨he, -, h1, h2⟩ := eq_of_spec hc (commit_spec audit point hg.repr hw' hz' hU)
  subst he
  refine spec_of_eq hx ⟨⟨repr_emptied w, hb,
    hg.staged (List.Perm.of_eq (itemsAt_keys ..)) _⟩, fun ha => ?_, fun ha => ?_⟩
  · obtain ⟨rfl, h3⟩ := h1 ha
    exact ⟨rfl, h3⟩
  · obtain ⟨rfl, h3, h4, h5⟩ := h2 ha
    refine ⟨rfl, (commit_own hO _ _).symm.trans h3, capsFrame_own hO h4, fun h => h5
      (hg.noEntry hB (items_ne_entry (u32_lt slot) fun x hx => ?_) h)⟩
    obtain ⟨l, -, rfl⟩ := hl x hx
    exact u32_lt l

/-! ## A write set with at most the record of a process -/

/-- `T'` is the table `T` with the copies `rec` written: none, or that of an allocated process slot,
which stays allocated. -/
def OneRecord (T : ObjectTable) (rec : List (Key × Copy)) (T' : ObjectTable) : Prop :=
  (rec = [] ∧ T' = T) ∨ ∃ i c q, rec = [(recordKey i, .slot c)] ∧ c.owner?.isSome = true ∧
    T.slot? .process i = some q ∧ q.state = c.state ∧ T' = T.setSlot .process i c

theorem OneRecord.facts {T T' : ObjectTable} {rec : List (Key × Copy)} (h : OneRecord T rec T') :
    (⟨rec⟩ : WriteSet).WellFormed T ∧ rec.length ≤ 1 ∧ own ⟨rec⟩ = rec ∧
      ∀ e ∈ rec, ∃ i c, e = (Key.slot .process i, Copy.slot c) := by
  rcases h with ⟨rfl, -⟩ | ⟨i, c, q, rfl, -, hq, -⟩
  · exact ⟨empty_wellFormed T, Nat.zero_le _, rfl, fun e he => absurd he List.not_mem_nil⟩
  · refine ⟨⟨by simp [W], by simp [WriteSet.keys], fun e he => ?_⟩, Nat.le_refl _, rfl,
      fun e he => ⟨i, c, List.mem_singleton.1 he⟩⟩
    rw [List.mem_singleton.1 he]
    show (T.slot? .process i).isSome = true
    rw [hq]; rfl

theorem OneRecord.item_notMem {T T' : ObjectTable} {rec : List (Key × Copy)}
    (h : OneRecord T rec T') (i l : Nat) : itemKey i l ∉ (⟨rec⟩ : WriteSet).keys := fun hm => by
  obtain ⟨e, he, hk⟩ := List.mem_map.1 hm
  obtain ⟨j, c, rfl⟩ := h.facts.2.2.2 e he
  exact nomatch (show Key.slot .process j = Key.other _ from hk)

theorem perm_short {α : Type} {l m : List α} (h : l.Perm m) (hm : m.length ≤ 1) : l = m := by
  rcases m with _ | ⟨x, _ | ⟨y, m⟩⟩
  · exact List.perm_nil.1 h
  · exact List.perm_singleton.1 h
  · simp only [List.length_cons] at hm; omega

/-- The copy of an allocated process slot clears no count of capabilities. -/
theorem capsFrame_owned {t t' : objects.ObjectTable} {i : Nat} {c : Slot}
    (hc : c.owner?.isSome = true) (h : CapsFrame t ⟨[(.slot .process i, .slot c)]⟩ t') :
    CapsFrame t .empty t' := by
  refine ⟨h.1, h.2.1, fun p j n hn => ?_⟩
  have hs : ((⟨[(.slot .process i, .slot c)]⟩ : WriteSet).slot? p j).any (·.owner?.isNone) =
      false := by
    rw [commit_slot?_single]
    split
    · show c.owner?.isNone = false
      revert hc
      cases c.owner? <;> simp
    · rfl
  rw [h.2.2 p j n hn, hs]; rfl

theorem auditStep_self (a : Audit) (p : Pool) (s : SlotState) : auditStep a p s s = a := by
  cases s <;> rfl

/-- The commit of a buffer that came empty and holds, in any order, the items of at most four links
and at most the copy of a process slot: at an armed point the refusal, otherwise the table `T'`;
the staged keys are `keys`. -/
theorem commit_settled (hU : Usize64) {t : objects.ObjectTable} {T T' : ObjectTable}
    {ws ws₁ : objects.WriteSet} {i : Nat} {links : List Nat} {es rec : List (Key × Copy)}
    {keys : List Key} (audit : objects.Audit) (point : objects.FaultPoint)
    (hT : tableOf t = T) (h0 : WriteSetRepr ws .empty) (hg : Grown ws ws₁ .empty es)
    (hp : es.Perm (rec ++ itemsAt i links)) (hk : OneRecord T rec T') (hl : links.length ≤ 4)
    (hi : i < 2 ^ 32) (hb : ∀ l ∈ links, l < 2 ^ 32) (hq : (es.map (·.1)).Perm keys) :
    objects.write_set.WriteSet.commit ws₁ t audit point ⦃ r ws' t' back audit' =>
      (ObjectsKept t t' back ws' audit audit' ∧ Staged ws ws' 0 keys) ∧
        (point.armed = true → r = .Err .InjectedFault ∧ t' = t) ∧
        (point.armed = false → r = .Ok () ∧ tableOf t' = T') ⦄ := by
  subst hT
  obtain ⟨f1, f2, f3, f4⟩ := hk.facts
  have hL : links.eraseDups.length ≤ links.length := eraseDups_length_le fun _ h => h
  have hw : (⟨es⟩ : WriteSet).WellFormed (tableOf t) := by
    obtain ⟨w1, w2, w3⟩ := wellFormed_items (i := i) (l := links) f1
      (fun x _ => hk.item_notMem i x) (show rec.length + _ ≤ 64 by omega)
    have hm : (es.map (·.1)).Perm ((rec ++ itemsAt i links).map (·.1)) := hp.map _
    exact ⟨Nat.le_trans (Nat.le_of_eq hp.length_eq) w1, hm.nodup_iff.2 w2,
      fun e he => w3 e (hp.mem_iff.1 he)⟩
  have ho : own ⟨es⟩ = rec := perm_short ((hp.filter isOwn).trans
    (List.Perm.of_eq ((own_append_items ⟨rec⟩ i links).trans f3))) f2
  have hz : ∀ p i s, (Key.slot p i, Copy.slot s) ∈ es → p ≠ .process → s.record = .zero := by
    intro p i s hm hne
    have hm' : (Key.slot p i, Copy.slot s) ∈ own ⟨es⟩ := List.mem_filter.2 ⟨hm, rfl⟩
    rw [ho] at hm'
    obtain ⟨j, c, he⟩ := f4 _ hm'
    exact absurd (Key.slot.inj (Prod.mk.inj he).1).1 hne
  have hE : ∀ e ∈ es, ∀ p s, e.1 ≠ keyOf (.Entry p s) := by
    intro e he p s
    rcases List.mem_append.1 (hp.mem_iff.1 he) with h | h
    · obtain ⟨j, c, rfl⟩ := f4 e h
      exact nofun
    · exact items_ne_entry hi hb e h p s
  have hgr : WriteSetRepr ws₁ ⟨es⟩ := hg.repr
  obtain ⟨⟨r, ws', t', back, au⟩, hx, he, hb', h1, h2⟩ := spec_iff.1
    (commit_spec audit point hgr hw hz hU)
  subst he
  have hS : Staged ws { ws₁ with len := 0#usize } 0 keys := hg.staged hq _
  cases ha : point.armed with
  | true =>
    obtain ⟨hr, ht, hau⟩ := h1 ha
    refine spec_of_eq hx ⟨⟨?_, hS⟩, fun _ => ⟨hr, ht⟩, nofun⟩
    rw [ht, hau]
    exact ⟨repr_emptied ws₁, hb', capsFrame_refl t, rfl, rfl⟩
  | false =>
    obtain ⟨hr, hc, hf, hn⟩ := h2 ha
    have hO : own ⟨es⟩ = own ⟨rec⟩ := ho.trans f3.symm
    have hc' := (commit_own hO (tableOf t) (auditOf audit)).symm.trans hc
    have hf' := capsFrame_own hO hf
    have hK : auditOf au = auditOf audit ∧ CapsFrame t .empty t' ∧ tableOf t' = T' := by
      rcases hk with ⟨rfl, rfl⟩ | ⟨j, c, q, rfl, hs, hj, hqc, rfl⟩
      · obtain ⟨e1, e2⟩ := Prod.mk.inj (Except.ok.inj hc')
        exact ⟨e2.symm, hf', e1.symm⟩
      · obtain ⟨e1, e2⟩ := Prod.mk.inj (Except.ok.inj hc')
        refine ⟨e2.symm.trans ((commit_count_slot hj (auditOf audit) c).trans ?_),
          capsFrame_owned hs hf', e1.symm⟩
        rw [hqc]; exact auditStep_self _ _ _
    exact spec_of_eq hx ⟨⟨⟨repr_emptied ws₁, hb', hK.2.1,
      hn (hg.noEntry h0 hE (noEntry_of_empty h0)), hK.1⟩, hS⟩, nofun, fun _ => ⟨hr, hK.2.2⟩⟩

/-- An entry that writes nothing leaves what every entry leaves. -/
theorem objectsKept_same {t : objects.ObjectTable}
    {back : objects.ObjectTable → objects.ObjectTable} {ws' : objects.WriteSet}
    (audit : objects.Audit) (h : InPlace t back) (hw : ws'.len = 0#usize) :
    ObjectsKept t t back ws' audit audit := by
  obtain ⟨k, c, l⟩ := ws'
  obtain rfl : l = 0#usize := hw
  exact ⟨repr_emptied ⟨k, c, 0#usize⟩, h, capsFrame_refl t, rfl, rfl⟩

/-- `write` into a buffer `ws₁` that came empty and holds at most the copy of a process slot. -/
theorem write_kept (hU : Usize64) {t : objects.ObjectTable} {T T' : ObjectTable}
    {ws ws₁ : objects.WriteSet} {rec : List (Key × Copy)} {keys : List Key} {slot : U32}
    {links : Std.Array U32 4#usize} (audit : objects.Audit) (point : objects.FaultPoint)
    (hT : tableOf t = T) (h0 : WriteSetRepr ws .empty) (hg : Grown ws ws₁ .empty rec)
    (hk : OneRecord T rec T') (hq : (rec.map (·.1) ++
      (links.val.map (·.val)).eraseDups.map (itemKey slot.val)).Perm keys) :
    vm.operations.write t ws₁ audit slot links point ⦃ r t' back ws' audit' =>
      (ObjectsKept t t' back ws' audit audit' ∧ Staged ws ws' 0 keys) ∧
        (point.armed = true → r = .Err .InjectedFault ∧ t' = t) ∧
        (point.armed = false → r = .Ok () ∧ tableOf t' = T') ⦄ := by
  have hgr : WriteSetRepr ws₁ ⟨rec⟩ := hg.repr
  have hl : (links.val.map (·.val)).length ≤ 4 := by simp
  have hL : (links.val.map (·.val)).eraseDups.length ≤ (links.val.map (·.val)).length :=
    eraseDups_length_le fun _ h => h
  have f2 := hk.facts.2.1
  obtain ⟨w, hs, hw⟩ := stagedKeys_links (slot := slot) (links := links) t hgr
    (fun l _ => hk.item_notMem slot.val l.val) (show rec.length + _ ≤ 64 by omega)
  obtain ⟨⟨r, t', back, ws', au⟩, hx, hb, hm⟩ := spec_iff.1
    (write_links_spec hU t ws₁ audit slot links point)
  rw [hs] at hm
  obtain ⟨r₀, b₀, hc, rfl⟩ := hm
  have hg' : Grown ws w .empty (rec ++ itemsAt slot.val (links.val.map (·.val))) := hg.trans hw
  obtain ⟨⟨k1, k2⟩, k3, k4⟩ := eq_of_spec hc (commit_settled (keys := keys) hU audit point hT
    h0 hg' (List.Perm.refl _) hk hl (u32_lt slot)
    (fun x hx => by obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx; exact u32_lt l)
    (by rw [List.map_append, itemsAt_keys]; exact hq))
  refine spec_of_eq hx ⟨⟨⟨k1.emptied, hb, k1.counts_eq, k1.entries_eq, k1.audit_eq⟩, k2⟩,
    fun ha => ?_, fun ha => ?_⟩
  · obtain ⟨rfl, h⟩ := k3 ha
    exact ⟨rfl, h⟩
  · obtain ⟨rfl, h⟩ := k4 ha
    exact ⟨rfl, h⟩

/-- `write` into an empty buffer: the refusal at an armed point, and a success at any other; the
object table stands for the same table as before. -/
theorem write_empty (hU : Usize64) (t : objects.ObjectTable) {ws : objects.WriteSet}
    (audit : objects.Audit) (slot : U32) (links : Std.Array U32 4#usize)
    (point : objects.FaultPoint) (h0 : WriteSetRepr ws .empty) :
    vm.operations.write t ws audit slot links point ⦃ r t' back ws' audit' =>
      (ObjectsKept t t' back ws' audit audit' ∧
        Staged ws ws' 0 ((links.val.map (·.val)).eraseDups.map (itemKey slot.val))) ∧
        (point.armed = true → r = .Err .InjectedFault ∧ t' = t) ∧
        (point.armed = false → r = .Ok () ∧ tableOf t' = tableOf t) ⦄ :=
  write_kept hU audit point rfl h0 (Grown.refl h0) (.inl ⟨rfl, rfl⟩) (List.Perm.refl _)

/-! ## The quota record of the process slot -/

/-- The result and the buffer after `staged_record`. -/
def stagedRecord (t : objects.ObjectTable) (ws : objects.WriteSet) (slot : U32) :
    core.result.Result objects.QuotaRecord vm.Error × objects.WriteSet :=
  match stagedKeys t [.Slot .Process slot] ws with
  | (.Ok _, ws₁) => ((heldRecord ws₁ (.Slot .Process slot)).elim (.Err .InvalidState) .Ok, ws₁)
  | (.Err e, ws₁) => (.Err e, ws₁)

/-- `staged_record`, whatever the buffer holds. -/
theorem staged_record_spec (hU : Usize64) (t : objects.ObjectTable) (ws : objects.WriteSet)
    (slot : U32) :
    vm.operations.staged_record t ws slot ⦃ r t' back ws' =>
      t' = t ∧ InPlace t back ∧ (r, ws') = stagedRecord t ws slot ⦄ := by
  unfold vm.operations.staged_record stagedRecord
  obtain ⟨_, w1, h1, ⟨rfl, c1⟩ | ⟨rfl, c1⟩⟩ := stage_cases hU t ws (.Slot .Process slot)
  · rw [c1]
    simp only [record_key_eq, h1, stagedKeys, bind_ok, uncurry_apply_pair, carried_eq,
      carriedOf, branch_ok, record_eq]
    cases heldRecord w1 (.Slot .Process slot) <;> simp only [spec_ok, uncurry'_pair] <;>
      exact ⟨by trivial, fun _ => rfl, by trivial⟩
  · simp only [record_key_eq, h1, c1, bind_ok, uncurry_apply_pair, carried_eq, carriedOf,
      branch_err, from_residual_err, spec_ok, uncurry'_pair]
    exact ⟨by trivial, fun _ => rfl, rfl⟩

/-- The result and the buffer after the change `f` of the record in the copy of the process slot:
the error of `staged_record`, whose staging is refused or whose copy has no record, that of the
change, or the result of `set_record`. -/
inductive Changed (t : objects.ObjectTable) (ws : objects.WriteSet) (slot : U32)
    (f : objects.QuotaRecord →
      Result (core.result.Result Unit objects.ObjectError × objects.QuotaRecord)) :
    core.result.Result Unit vm.Error → objects.WriteSet → Prop
  | full {e w} : stagedRecord t ws slot = (.Err e, w) → Changed t ws slot f (.Err e) w
  | refused {R w e R'} : stagedRecord t ws slot = (.Ok R, w) → f R = ok (.Err e, R') →
      Changed t ws slot f (.Err (refusedOf e)) w
  | put {R w R' q w'} : stagedRecord t ws slot = (.Ok R, w) → f R = ok (.Ok (), R') →
      objects.write_set.WriteSet.set_record w (.Slot .Process slot) R' = ok (q, w') →
      Changed t ws slot f (carriedOf q) w'

/-- A change that the record of the process takes: one item more, the copy of the process slot with
the record after the change. -/
theorem changed_grown {t : objects.ObjectTable} {ws ws' : objects.WriteSet} {B : WriteSet}
    {slot : U32} {f : objects.QuotaRecord →
      Result (core.result.Result Unit objects.ObjectError × objects.QuotaRecord)}
    {r : core.result.Result Unit vm.Error} {x : Slot} {r' : QuotaRecord} (hB : WriteSetRepr ws B)
    (hn : recordKey slot.val ∉ B.keys) (hr : B.entries.length < W)
    (hx : (tableOf t).slot? .process slot.val = some x)
    (hf : ∀ R, recordOf R = x.record → ∃ R', f R = ok (.Ok (), R') ∧ recordOf R' = r')
    (h : Changed t ws slot f r ws') :
    r = .Ok () ∧ Grown ws ws' B [(recordKey slot.val, .slot { x with record := r' })] := by
  have hl : ws.len.val < 64 := by rw [← writeSetRepr_len hB]; exact hr
  have hk : keyOf (.Slot .Process slot) ∉ keysOf ws := by rw [← writeSetRepr_keysOf hB]; exact hn
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 ((slotIn_map t .Process slot.val).trans hx)
  have hh := heldCopy_pushItem t hl hk
  rw [show copyIn t (.Slot .Process slot) = .Slot y by simp only [copyIn, hy, Option.elim_some]]
    at hh
  have hR : stagedRecord t ws slot = (.Ok y.record, pushItem t ws (.Slot .Process slot)) := by
    simp only [stagedRecord, stagedKeys, hk, show ¬ 64 ≤ ws.len.val by omega, ↓reduceIte,
      heldRecord, hh, Option.bind_some, recordOfCopy, Option.elim_some]
  obtain ⟨R₁, h2, rfl⟩ := hf y.record rfl
  cases h with
  | full h1 => rw [hR] at h1; cases h1
  | refused h1 h3 => rw [hR] at h1; cases h1; rw [h2, ok.injEq] at h3; cases h3
  | put h1 h3 h4 =>
    rw [hR] at h1; cases h1
    rw [h2, ok.injEq] at h3; cases h3
    rw [set_record_eq, hh, ok.injEq] at h4
    simp only [Option.bind_some, copyWithRecord] at h4
    cases h4
    exact ⟨rfl, grown_putCopy t hB hl hk _⟩

theorem set_record_ok (ws : objects.WriteSet) (k : objects.WriteKey) (R : objects.QuotaRecord) :
    ∃ q w, objects.write_set.WriteSet.set_record ws k R = ok (q, w) := by
  rw [set_record_eq]; exact ⟨_, _, rfl⟩

/-- `write_charge`, whatever the buffer holds: the error of the change of the record, with nothing
written, or the `write` of the VM head and the row behind it. -/
theorem write_charge_cases (hU : Usize64) (t : objects.ObjectTable) (ws : objects.WriteSet)
    (audit : objects.Audit) (slot link : U32) (pages : U64) (point : objects.FaultPoint) :
    vm.operations.write_charge t ws audit slot link pages point ⦃ r t' back ws' audit' =>
      InPlace t back ∧ ∃ r₁ ws₁,
        Changed t ws slot (fun R => objects.quota.QuotaRecord.charge R .CommittedPages pages
          .Ordinary) r₁ ws₁ ∧
        match r₁ with
        | .Err e => r = .Err e ∧ t' = t ∧ ws' = ws₁ ∧ audit' = audit
        | .Ok _ => ∃ back₀, vm.operations.write t ws₁ audit slot
            (Std.Array.make 4#usize [vm.regions.NO_ROW, link, link, link]) point =
              ok (r, t', back₀, ws', audit') ⦄ := by
  obtain ⟨⟨r1, t1, b1, w1⟩, h1, ht, hb1, hs⟩ := spec_iff.1 (staged_record_spec hU t ws slot)
  obtain rfl : t = t1 := ht.symm
  unfold vm.operations.write_charge
  cases r1 with
  | Err e =>
    simp only [h1, bind_ok, uncurry_apply_pair, branch_err, from_residual_err, spec_ok,
      uncurry'_pair]
    exact ⟨fun x => by simp only [hb1 _], .Err e, w1, .full hs.symm, by trivial, by trivial,
      by trivial, by trivial⟩
  | Ok R =>
    obtain ⟨⟨q, R'⟩, h2, -⟩ := spec_iff.1 (quota_charge_spec R .CommittedPages pages .Ordinary)
    cases q with
    | Err e =>
      simp only [h1, h2, bind_ok, uncurry_apply_pair, carried_eq, carriedOf, branch_ok,
        branch_err, from_residual_err, spec_ok, uncurry'_pair]
      exact ⟨fun x => by simp only [hb1 _], .Err (refusedOf e), w1, .refused hs.symm h2,
        by trivial, by trivial, by trivial, by trivial⟩
    | Ok u =>
      obtain ⟨q₂, w2, h3⟩ := set_record_ok w1 (.Slot .Process slot) R'
      have hC : Changed t ws slot (fun R => objects.quota.QuotaRecord.charge R .CommittedPages
          pages .Ordinary) (carriedOf q₂) w2 := .put hs.symm h2 h3
      cases q₂ with
      | Err e =>
        simp only [h1, h2, h3, bind_ok, uncurry_apply_pair, carried_eq, carriedOf, branch_ok,
          branch_err, from_residual_err, record_key_eq, spec_ok, uncurry'_pair]
        exact ⟨fun x => by simp only [hb1 _], .Err (refusedOf e), w2, hC, by trivial, by trivial,
          by trivial, by trivial⟩
      | Ok u =>
        obtain ⟨⟨r5, t5, b5, w5, a5⟩, h4, hb5, -⟩ := spec_iff.1 (write_links_spec hU t w2 audit slot
          (Std.Array.make 4#usize [vm.regions.NO_ROW, link, link, link]) point)
        simp only [h1, h2, h3, h4, bind_ok, uncurry_apply_pair, carried_eq, carriedOf, branch_ok,
          record_key_eq, spec_ok, uncurry'_pair]
        exact ⟨fun x => by simp only [hb1 _, hb5 _], .Ok (), w2, hC, b5, h4⟩

/-- `credit` of a frame, whatever the buffer holds: the change of the record by one page. -/
theorem credit_some_spec (hU : Usize64) (t : objects.ObjectTable) (ws : objects.WriteSet)
    (slot : U32) (b : vm.acknowledge.Returned) :
    vm.acknowledge.credit t ws slot (some b) ⦃ r t' back ws' =>
      t' = t ∧ InPlace t back ∧ Changed t ws slot
        (fun R => objects.quota.QuotaRecord.credit R b.item 1#u64 .Ordinary) r ws' ⦄ := by
  obtain ⟨⟨r1, t1, b1, w1⟩, h1, ht, hb1, hs⟩ := spec_iff.1 (staged_record_spec hU t ws slot)
  obtain rfl : t = t1 := ht.symm
  unfold vm.acknowledge.credit
  cases r1 with
  | Err e =>
    simp only [h1, bind_ok, uncurry_apply_pair, branch_err, from_residual_err, spec_ok,
      uncurry'_pair]
    exact ⟨by trivial, fun x => by simp only [hb1 _], .full hs.symm⟩
  | Ok R =>
    obtain ⟨⟨q, R'⟩, h2, -⟩ := spec_iff.1 (quota_credit_spec R b.item 1#u64 .Ordinary)
    cases q with
    | Err e =>
      simp only [h1, h2, bind_ok, uncurry_apply_pair, carried_eq, carriedOf, branch_ok,
        branch_err, from_residual_err, spec_ok, uncurry'_pair]
      exact ⟨by trivial, fun x => by simp only [hb1 _], .refused hs.symm h2⟩
    | Ok u =>
      obtain ⟨q₂, w2, h3⟩ := set_record_ok w1 (.Slot .Process slot) R'
      have hC : Changed t ws slot (fun R => objects.quota.QuotaRecord.credit R b.item 1#u64
          .Ordinary) (carriedOf q₂) w2 := .put hs.symm h2 h3
      simp only [h1, h2, h3, bind_ok, uncurry_apply_pair, carried_eq, branch_ok, carriedOf,
        record_key_eq, spec_ok, uncurry'_pair]
      exact ⟨by trivial, fun x => by simp only [hb1 _], hC⟩

theorem credit_none (t : objects.ObjectTable) (ws : objects.WriteSet) (slot : U32) :
    vm.acknowledge.credit t ws slot none ⦃ r t' back ws' =>
      r = .Ok () ∧ t' = t ∧ InPlace t back ∧ ws' = ws ⦄ := by
  unfold vm.acknowledge.credit
  simp only [spec_ok, uncurry'_pair]
  exact ⟨by trivial, by trivial, fun _ => rfl, by trivial⟩

/-! ## The charge and the credit of a live process -/

/-- The table after a step of `Kernel.count`: the record of the live process changed. -/
theorem kernel_count {K K' : Kernel} {d : ObjectRef} {c : CountedItem} {n : UInt64}
    {dir : Direction} (h : K.count d c n dir false = .ok K') :
    ∃ x r', K.table.slot? .process d.slot.toNat = some x ∧ x.owner?.isSome = true ∧
      (match dir with
        | .charge => x.record.charge c.item n .ordinary
        | .credit => x.record.credit c.item n .ordinary) = .ok r' ∧
      K'.table = K.table.setSlot .process d.slot.toNat { x with record := r' } := by
  obtain ⟨x, r', a, h1, h2, -, h4, rfl⟩ := count_ok h
  exact ⟨x, r', h1, ((liveAt_iff x _).1 h2).1, h4, by cases dir <;> rfl⟩

theorem writes_ok {R R' : objects.QuotaRecord} {r : core.result.Result Unit objects.ObjectError}
    {e : Except ObjectError QuotaRecord} {r' : QuotaRecord}
    (h : Writes (recordOf · = ·) (fun _ _ => True) (objectErrorOf · = ·) R r R' (e.map (·, ())))
    (he : e = .ok r') : r = .Ok () ∧ recordOf R' = r' := by
  subst he
  cases r with
  | Ok u =>
    have h' : True ∧ recordOf R' = r' := h
    exact ⟨rfl, h'.2⟩
  | Err e => exact False.elim h

/-- `write_charge` of pages that the record of the live process takes, into an empty buffer: at a
point that is not armed the table is that of `Kernel.count`, and the write set the process slot,
the VM head and the row; an armed point leaves the table. -/
theorem write_charge_spec (hU : Usize64) {s : State} {t : objects.ObjectTable}
    {ws : objects.WriteSet} {p : objects.ObjectRef} {i : Nat} {link : U32} {pages : U64}
    {K : Kernel} (audit : objects.Audit) (point : objects.FaultPoint)
    (hT : tableOf t = s.kernel.table) (e : s.resolve (refOf p) = .ok i)
    (hk : s.kernel.count (refOf p) .committedPages (word64 pages) .charge false = .ok K)
    (h0 : WriteSetRepr ws .empty) (hl : 0 < link.val) :
    vm.operations.write_charge t ws audit p.slot link pages point ⦃ r t' back ws' audit' =>
      (ObjectsKept t t' back ws' audit audit' ∧
        Staged ws ws' 0 [recordKey i, itemKey i 0, itemKey i link.val]) ∧
        (point.armed = true → r = .Err .InjectedFault ∧ t' = t) ∧
        (point.armed = false → r = .Ok () ∧ tableOf t' = K.table) ⦄ := by
  obtain rfl : i = p.slot.val := (resolve_eq e).trans (refOf_slot_toNat p)
  obtain ⟨x, r', h1, h2, h3, h4⟩ := kernel_count hk
  rw [refOf_slot_toNat] at h1 h4
  obtain ⟨⟨r, t', back, ws', au⟩, hx, hb, r₁, ws₁, hC, hm⟩ := spec_iff.1
    (write_charge_cases hU t ws audit p.slot link pages point)
  have hf : ∀ R, recordOf R = x.record → ∃ R', objects.quota.QuotaRecord.charge R .CommittedPages
      pages .Ordinary = ok (.Ok (), R') ∧ recordOf R' = r' := fun R hR => by
    obtain ⟨⟨q, R'⟩, h5, h6⟩ := spec_iff.1 (quota_charge_spec R .CommittedPages pages .Ordinary)
    obtain ⟨rfl, h7⟩ := writes_ok h6 (by rw [hR]; exact h3)
    exact ⟨R', h5, h7⟩
  obtain ⟨rfl, hg⟩ := changed_grown h0 List.not_mem_nil (show 0 < 64 by omega)
    (by rw [hT]; exact h1) hf hC
  obtain ⟨b₀, hm⟩ := hm
  have hv : ((Std.Array.make 4#usize [vm.regions.NO_ROW, link, link, link]).val.map
      (·.val)).eraseDups = [0, link.val] := by
    rw [no_row_eq]; exact eraseDups_row hl
  have hq : ([(recordKey p.slot.val, Copy.slot { x with record := r' })].map (·.1) ++
      ((Std.Array.make 4#usize [vm.regions.NO_ROW, link, link, link]).val.map
        (·.val)).eraseDups.map (itemKey p.slot.val)).Perm
      [recordKey p.slot.val, itemKey p.slot.val 0, itemKey p.slot.val link.val] := by
    rw [hv]; exact List.Perm.refl _
  obtain ⟨⟨k1, k2⟩, k3⟩ := eq_of_spec hm (write_kept hU audit point hT h0 hg
    (.inr ⟨p.slot.val, _, x, rfl, h2, h1, rfl, h4⟩) hq)
  exact spec_of_eq hx ⟨⟨⟨k1.emptied, hb, k1.counts_eq, k1.entries_eq, k1.audit_eq⟩, k2⟩, k3⟩

theorem word64_one : word64 1#u64 = 1 := by rw [word64_eq_iff]; rfl

/-- `credit` of a page that the record of the live process gives back, behind the items of a buffer
with room that does not hold the process slot: its copy, allocated as before, with the record of
the table of `Kernel.count`. -/
theorem credit_spec (hU : Usize64) {s : State} {t : objects.ObjectTable} {ws : objects.WriteSet}
    {B : WriteSet} {p : objects.ObjectRef} {i : Nat} {b : vm.acknowledge.Returned}
    {c : CountedItem} {K : Kernel} (hT : tableOf t = s.kernel.table)
    (e : s.resolve (refOf p) = .ok i) (hB : WriteSetRepr ws B) (hn : recordKey i ∉ B.keys)
    (hr : B.entries.length < W) (hi : quotaItemOf b.item = c.item)
    (hk : s.kernel.count (refOf p) c 1 .credit false = .ok K) :
    vm.acknowledge.credit t ws p.slot (some b) ⦃ r t' back ws' =>
      r = .Ok () ∧ t' = t ∧ InPlace t back ∧ ∃ rec, Grown ws ws' B rec ∧
        rec.map (·.1) = [recordKey i] ∧ OneRecord s.kernel.table rec K.table ⦄ := by
  obtain rfl : i = p.slot.val := (resolve_eq e).trans (refOf_slot_toNat p)
  obtain ⟨x, r', h1, h2, h3, h4⟩ := kernel_count hk
  rw [refOf_slot_toNat] at h1 h4
  obtain ⟨⟨r, t', back, ws'⟩, hx, ht, hb, hC⟩ := spec_iff.1 (credit_some_spec hU t ws p.slot b)
  have hf : ∀ R, recordOf R = x.record → ∃ R', objects.quota.QuotaRecord.credit R b.item 1#u64
      .Ordinary = ok (.Ok (), R') ∧ recordOf R' = r' := fun R hR => by
    obtain ⟨⟨q, R'⟩, h5, h6⟩ := spec_iff.1 (quota_credit_spec R b.item 1#u64 .Ordinary)
    obtain ⟨rfl, h7⟩ := writes_ok h6 (by rw [hR, hi, word64_one]; exact h3)
    exact ⟨R', h5, h7⟩
  obtain ⟨rfl, hg⟩ := changed_grown hB hn hr (by rw [hT]; exact h1) hf hC
  exact spec_of_eq hx ⟨rfl, ht, hb, _, hg, rfl, .inr ⟨p.slot.val, _, x, rfl, h2, h1, rfl, h4⟩⟩

end Krepi.Proofs.Vm.Refinement.ObjectsLemmas
