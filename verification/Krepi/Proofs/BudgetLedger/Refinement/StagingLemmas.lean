module

public import Krepi.Proofs.BudgetLedger.Refinement.ObjectsLemmas
public import Krepi.Proofs.BudgetLedger.Refinement.CopiesLemmas
import Krepi.Proofs.BudgetLedger.StateLemmas
import Krepi.Proofs.BudgetLedger.Refinement.ValuesLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Budget ledger: refinement of the checks and the staging of an entry

Every entry of the ledger resolves its references and stages its keys before
it calls its body, which reads the results of the resolutions. This module
proves the functions of the code between the two components:

- the resolution of a thread: `resolve_thread_spec` (what the entry passes to
  its body, `Resolved`), `slot_of_spec` for every result,
  `slot_of_resolved_spec`, `resolve_slot_spec` and
  `resolve_slot_cases` (`State.resolve`, with its errors, and the slot below
  the capacity of the thread pool);
- the operator `?` on a result: `branch_ok`, `branch_err`,
  `from_residual_err`, by which `simp` takes a body past the check;
- the results of the specification: `exc_ok_bind`, `exc_error_bind`,
  `exc_pure`, `exc_throw`, by which `simp` takes its function past the same
  check;
- the keys: `slot_key_spec`, `class_key_spec`,
  `unallocated_key_spec`, `creator_key_spec`, `target_key_spec`, each the
  key of the item that the statements number (`itemKey`), with
  `creator_reference_spec`, `target_reference_spec` and `target_class_spec`;
- the stagings, whose results an entry ignores: `staged_one`, `staged_two`,
  `staged_three`, each from `stage_next_spec`, which stages one more key on
  the buffer that the stagings before it left, whether or not each succeeds.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.BudgetLedger Krepi.Spec.BudgetLedger
open Krepi.Spec.Objects (ObjectTable WriteSet)
open Krepi.Statements Krepi.Statements.BudgetLedger
open Krepi.Statements.BudgetLedger.Objects (refOf tableOf keyOf WriteSetRepr)
open Krepi.Proofs.Objects.Refinement
open Krepi.Proofs.BudgetLedger.Refinement.ObjectsLemmas
open Krepi.Proofs.BudgetLedger.Refinement.CopiesLemmas

namespace Krepi.Proofs.BudgetLedger.Refinement.StagingLemmas

/-! ## The operator `?` on a result -/

section Try

variable {T E : Type}

@[simp] theorem branch_ok (v : T) :
    core.result.Result.Insts.CoreOpsTry.branch (.Ok v : core.result.Result T E) =
      ok (.Continue v) := rfl

@[simp] theorem branch_err (e : E) :
    core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result T E) =
      ok (.Break (.Err e)) := rfl

/-- The error of a check leaves the function as it is. -/
@[simp] theorem from_residual_err (e : E) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      (core.convert.FromSame E) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

end Try

/-! ## The results of the specification -/

section Except

variable {ε α β : Type}

@[simp] theorem exc_ok_bind (a : α) (f : α → Except ε β) :
    Bind.bind (Except.ok a) f = f a := rfl

@[simp] theorem exc_error_bind (e : ε) (f : α → Except ε β) :
    Bind.bind (Except.error e) f = .error e := rfl

@[simp] theorem exc_pure (a : α) : (pure a : Except ε α) = .ok a := rfl

@[simp] theorem exc_throw (e : ε) : (throw e : Except ε α) = .error e := rfl

end Except

/-! ## The resolution of a thread -/

/-- The result `x` of `ObjectTable::resolve` on a reference `r` and the kind
thread, as an entry passes it to its body: `ObjectTable.resolve` of the table
of the state. -/
def Resolved (s : State) (r : objects.ObjectRef)
    (x : core.result.Result objects.Slot objects.ObjectError) : Prop :=
  Agrees (fun a A => Krepi.Statements.BudgetLedger.Objects.slotOf a = A)
    Krepi.Statements.BudgetLedger.Objects.errorOf x (s.table.resolve (refOf r) .thread)

section Resolve

variable {l : ledger.Ledger} {t : objects.ObjectTable} {s : State}

/-- `ObjectTable::resolve` on the table of a state, for the kind thread. -/
theorem resolve_thread_spec (r : objects.ObjectRef) (hs : StateRepr l t s) :
    objects.table.ObjectTable.resolve t r .Thread ⦃ x => Resolved s r x ⦄ := by
  have h := resolve_spec t r .Thread
  rw [hs.table_eq] at h
  exact h

/-- `slot_of`, for every result of a resolution, those that `resolve` never
gives for the kind thread included: the slot of the reference on a success,
otherwise the error that `Error.ofResolve` gives. -/
theorem slot_of_spec (x : core.result.Result objects.Slot objects.ObjectError)
    (r : objects.ObjectRef) :
    ledger.charging.slot_of x r ⦃ o =>
      match x, o with
      | .Ok _, .Ok i => i = r.slot
      | .Err e, .Err d =>
        errorOf d = Error.ofResolve (Krepi.Statements.BudgetLedger.Objects.errorOf e)
      | _, _ => False ⦄ := by
  unfold ledger.charging.slot_of
  cases x with
  | Ok a => exact (spec_ok _).2 rfl
  | Err e => cases e <;> exact (spec_ok _).2 rfl

/-- `slot_of` on the result of `resolve` for the kind thread: `State.resolve`,
with the slot of the reference. -/
theorem slot_of_resolved_spec (x : core.result.Result objects.Slot objects.ObjectError)
    (r : objects.ObjectRef) (h : Resolved s r x) :
    ledger.charging.slot_of x r ⦃ o =>
      Agrees (fun i n => i = r.slot ∧ i.val = n) errorOf o (s.resolve (refOf r)) ⦄ := by
  refine spec_mono (slot_of_spec x r) fun o ho => ?_
  cases x with
  | Ok a =>
    obtain ⟨A, hA, -⟩ := agrees_ok_iff.1 h
    cases o with
    | Ok i =>
      cases ho
      simp only [State.resolve, hA, agrees_ok_ok, refOf_slot_toNat, and_self]
    | Err d => exact ho.elim
  | Err e =>
    have he := agrees_err_iff.1 h
    cases o with
    | Ok i => exact ho.elim
    | Err d =>
      simp only [State.resolve, he, agrees_err_error]
      exact ho

/-- `resolve` followed by `slot_of`: `State.resolve`; a slot that resolves is
that of the reference, below the capacity and one of the 256 slots. -/
theorem resolve_slot_spec (x : core.result.Result objects.Slot objects.ObjectError)
    (r : objects.ObjectRef) (hs : StateRepr l t s) (h : Resolved s r x) :
    ledger.charging.slot_of x r ⦃ o =>
      Agrees (fun i n => i.val = n) errorOf o (s.resolve (refOf r)) ∧
        ∀ i, o = .Ok i → i = r.slot ∧ i.val < (tableOf t).capacity .thread ∧ i.val < 256 ⦄ := by
  refine spec_mono (slot_of_resolved_spec x r h) fun o ho => ?_
  cases o with
  | Ok i =>
    obtain ⟨n, hn, hi, rfl⟩ := agrees_ok_iff.1 ho
    refine ⟨agrees_ok_iff.2 ⟨_, hn, rfl⟩, fun j hj => ?_⟩
    cases hj
    have hc := (resolve_ok hn).2.1
    rw [← hs.table_eq] at hc
    exact ⟨hi, hc, stateRepr_slot_lt hs hc⟩
  | Err e => exact ⟨agrees_err_iff.2 (agrees_err_iff.1 ho), fun _ hj => nomatch hj⟩

/-- The two cases of a check of a reference in a body: `slot_of` returns the
slot of the reference, below the capacity, and `State.resolve` its number, or
both give one error. -/
theorem resolve_slot_cases {x : core.result.Result objects.Slot objects.ObjectError}
    {r : objects.ObjectRef} (hs : StateRepr l t s) (h : Resolved s r x) :
    (ledger.charging.slot_of x r = ok (.Ok r.slot) ∧
        s.resolve (refOf r) = .ok r.slot.val ∧ r.slot.val < (tableOf t).capacity .thread) ∨
      ∃ e, ledger.charging.slot_of x r = ok (.Err e) ∧
        s.resolve (refOf r) = .error (errorOf e) := by
  obtain ⟨o, ho, ha, hb⟩ := spec_iff.1 (resolve_slot_spec x r hs h)
  cases o with
  | Ok i =>
    obtain ⟨rfl, hc, -⟩ := hb i rfl
    obtain ⟨n, hn, rfl⟩ := agrees_ok_iff.1 ha
    exact .inl ⟨ho, hn, hc⟩
  | Err e => exact .inr ⟨e, ho, agrees_err_iff.1 ha⟩

end Resolve

/-! ## The keys of the items -/

/-- The key of the class ledgers and of the unallocated holdings without the
place of the item. -/
theorem keys_val : ledger.copies.KEYS.val = 0x4c45_4447_4552_0000 := by
  unfold ledger.copies.KEYS; rfl

theorem unallocated_val : ledger.copies.UNALLOCATED.val = 3 := by
  unfold ledger.copies.UNALLOCATED; rfl

/-- `slot_key`: the key of the slot of the reference. -/
@[step] theorem slot_key_spec (thread : objects.ObjectRef) :
    ledger.copies.slot_key thread ⦃ wk => keyOf wk = itemKey (.slot thread.slot.val) ⦄ := by
  unfold ledger.copies.slot_key
  exact (spec_ok _).2 rfl

/-- `class_key`: the key of the class ledger of the class. -/
@[step] theorem class_key_spec (k : ledger.Class) :
    ledger.copies.class_key k ⦃ wk => keyOf wk = itemKey (.classLedger (classOf k)) ⦄ := by
  unfold ledger.copies.class_key
  have hk := keys_val
  step with ValuesLemmas.level_spec k as ⟨i, hi, _⟩
  have hl : (classOf k).level < 3 := by cases k <;> decide
  step*
  simp only [keyOf, itemKey]
  rw [i2_post, hk, i1_post, U8.cast_U64_val_eq, hi]

/-- `unallocated_key`: the key of the unallocated holdings with the root
flag. -/
@[step] theorem unallocated_key_spec :
    ledger.copies.unallocated_key ⦃ wk => keyOf wk = itemKey .unallocated ⦄ := by
  unfold ledger.copies.unallocated_key
  have hk := keys_val
  have hu := unallocated_val
  step*
  simp only [keyOf, itemKey]
  rw [i_post, hk, hu]

/-- The reference that `admit` resolves first: the creator, and for the
kernel domain the root itself. -/
def creatorRef (admitter : ledger.Admitter) (child : objects.ObjectRef) : objects.ObjectRef :=
  match admitter with
  | .Kernel => child
  | .Creator creator => creator

/-- The item that `admit` stages first: the slot of the creator, and for the
kernel domain the unallocated holdings. -/
def creatorItem : ledger.Admitter → Key
  | .Kernel => .unallocated
  | .Creator creator => .slot creator.slot.val

/-- `creator_reference`: the reference that `admit` resolves first. -/
@[step] theorem creator_reference_spec (admitter : ledger.Admitter) (child : objects.ObjectRef) :
    ledger.admission.creator_reference admitter child ⦃ r => r = creatorRef admitter child ⦄ := by
  unfold ledger.admission.creator_reference
  cases admitter <;> exact (spec_ok _).2 rfl

/-- `creator_key`: the key of the item that `admit` stages first. -/
@[step] theorem creator_key_spec (admitter : ledger.Admitter) :
    ledger.admission.creator_key admitter ⦃ wk => keyOf wk = itemKey (creatorItem admitter) ⦄ := by
  unfold ledger.admission.creator_key
  cases admitter
  · exact unallocated_key_spec
  · exact slot_key_spec _

/-- The item that `replenish` stages first: the slot of the thread, or the
class ledger of the class. -/
def targetItem : ledger.ReplenishTarget → Key
  | .Thread thread => .slot thread.slot.val
  | .Class k => .classLedger (classOf k)

/-- The class whose class ledger `replenish` stages second: that of the record
of the thread, or the class itself. -/
def targetClass (s : State) : ledger.ReplenishTarget → Class
  | .Thread thread => (s.recordAt thread.slot.val).cls
  | .Class k => classOf k

/-- The reference that `replenish` resolves: the thread, and for a class the
reference of zeros, whose resolution the entry does not read. -/
def targetRef : ledger.ReplenishTarget → objects.ObjectRef
  | .Thread thread => thread
  | .Class _ => ⟨0#u64, 0#u32, 0#u64⟩

/-- `target_reference`: the reference that `replenish` resolves. -/
@[step] theorem target_reference_spec (target : ledger.ReplenishTarget) :
    ledger.charging.target_reference target ⦃ r => r = targetRef target ⦄ := by
  unfold ledger.charging.target_reference
  cases target <;> exact (spec_ok _).2 rfl

/-- `target_key`: the key of the item that `replenish` stages first. -/
@[step] theorem target_key_spec (target : ledger.ReplenishTarget) :
    ledger.charging.target_key target ⦃ wk => keyOf wk = itemKey (targetItem target) ⦄ := by
  unfold ledger.charging.target_key
  cases target
  · exact slot_key_spec _
  · exact class_key_spec _

/-- `target_class`: the class whose class ledger `replenish` stages second. -/
@[step] theorem target_class_spec {l : ledger.Ledger} {t : objects.ObjectTable} {s : State}
    (target : ledger.ReplenishTarget) (hs : StateRepr l t s) :
    ledger.charging.target_class l target ⦃ k => classOf k = targetClass s target ⦄ := by
  unfold ledger.charging.target_class
  cases target with
  | Thread thread =>
    step with record_at_repr_spec thread.slot hs as ⟨r, hr⟩
    simp only [targetClass, ← hr]; rfl
  | Class k => exact (spec_ok _).2 rfl

/-! ## The stagings -/

/-- A staging that succeeds removes no item. -/
theorem stage_length_le {B B' : WriteSet} {T : ObjectTable} {k : Krepi.Spec.Objects.Key}
    (h : B.stage T k = .ok B') : B.entries.length ≤ B'.entries.length := by
  unfold WriteSet.stage at h
  split at h
  · cases h; exact Nat.le_refl _
  · split at h
    · cases h
    · cases h; simp

/-- The stagings of an entry remove no item. -/
theorem stageEach_length_le (B : WriteSet) (T : ObjectTable) (ks : List Key) :
    B.entries.length ≤ (stageEach B T ks).entries.length := by
  induction ks generalizing B with
  | nil => exact Nat.le_refl _
  | cons k ks ih =>
    refine Nat.le_trans ?_ (ih _)
    dsimp only
    cases h : B.stage T (itemKey k) with
    | ok B' => exact stage_length_le h
    | error e => exact Nat.le_refl _

theorem stageEach_concat (B : WriteSet) (T : ObjectTable) (ks : List Key) (k : Key) :
    stageEach B T (ks ++ [k]) = stageEach (stageEach B T ks) T [k] :=
  List.foldl_append

section Staging

variable {t : objects.ObjectTable} {T : ObjectTable} {buffer ws : objects.WriteSet} {B : WriteSet}
  {key : objects.WriteKey}

/-- No staging. -/
theorem staged_nil (hB : WriteSetRepr buffer B) : Staged buffer buffer B T [] := ⟨hB, rfl⟩

/-- `WriteSet::stage` of one more key, its result ignored: on a success the
buffer holds the item, and on a failure it is unchanged, which is
`stageEach` of the keys in both cases. -/
theorem stage_next_spec {ks : List Key} {k : Key} (hB : WriteSetRepr buffer B)
    (hw : Staged buffer ws B T ks) (ht : tableOf t = T) (hk : keyOf key = itemKey k)
    (hU : Usize64) :
    objects.write_set.WriteSet.stage ws t key ⦃ _r ws' =>
      Staged buffer ws' B T (ks ++ [k]) ⦄ := by
  subst ht
  step with stage_spec ws _ t key hw.1 hU as ⟨r, ws', h, hkept, _⟩
  have hle : buffer.len.val ≤ ws.len.val := by
    rw [← writeSetRepr_length hB, ← writeSetRepr_length hw.1]
    exact stageEach_length_le _ _ _
  refine ⟨?_, ?_⟩
  · rw [stageEach_concat]
    simp only [stageEach, List.foldl_cons, List.foldl_nil]
    rw [hk] at h
    change Writes _ _ _ _ _ _ (((stageEach B (tableOf t) ks).stage _ _).map _) at h
    change WriteSetRepr ws' (match (stageEach B (tableOf t) ks).stage _ _ with
      | .ok B' => B'
      | .error _ => _)
    cases hS : (stageEach B (tableOf t) ks).stage (tableOf t) (itemKey k) <;>
      cases r <;> simp only [hS, Except.map, writes_ok_ok, writes_err_error, writes_ok_error,
        writes_err_ok] at h
    · rw [h.2]; exact hw.1
    · exact h.2
  · have h2 := congrArg (List.take buffer.len.val) hkept.2
    rw [List.take_take, List.take_take, Nat.min_eq_left hle] at h2
    exact h2.trans hw.2

/-- The first staging of an entry. -/
theorem staged_one {k : Key} (hB : WriteSetRepr buffer B) (ht : tableOf t = T)
    (hk : keyOf key = itemKey k) (hU : Usize64) :
    objects.write_set.WriteSet.stage buffer t key ⦃ _r ws' => Staged buffer ws' B T [k] ⦄ :=
  stage_next_spec hB (staged_nil hB) ht hk hU

/-- The second staging of an entry, on the buffer that the first left. -/
theorem staged_two {k₁ k : Key} (hB : WriteSetRepr buffer B) (hw : Staged buffer ws B T [k₁])
    (ht : tableOf t = T) (hk : keyOf key = itemKey k) (hU : Usize64) :
    objects.write_set.WriteSet.stage ws t key ⦃ _r ws' => Staged buffer ws' B T [k₁, k] ⦄ :=
  stage_next_spec hB hw ht hk hU

/-- The third staging of an entry, on the buffer that the second left. -/
theorem staged_three {k₁ k₂ k : Key} (hB : WriteSetRepr buffer B)
    (hw : Staged buffer ws B T [k₁, k₂]) (ht : tableOf t = T) (hk : keyOf key = itemKey k)
    (hU : Usize64) :
    objects.write_set.WriteSet.stage ws t key ⦃ _r ws' => Staged buffer ws' B T [k₁, k₂, k] ⦄ :=
  stage_next_spec hB hw ht hk hU

end Staging

end Krepi.Proofs.BudgetLedger.Refinement.StagingLemmas
