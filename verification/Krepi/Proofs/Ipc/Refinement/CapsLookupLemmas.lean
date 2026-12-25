module

public import Krepi.Statements.Ipc.CapabilitiesRepresentation
public import Krepi.Proofs.Ipc.Refinement.CapsReadsLemmas
public import Krepi.Proofs.Ipc.Refinement.CapsStateLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Capabilities.CloseLemmas

/-!
# IPC: the checks of a handle

The functions of `kernel/src/capabilities/lookup.rs` that check the entry of a
handle, `Tables::lookup` and `Tables::check_source`.

- `checksOf` lists the eight checks of a lookup in their order, each with its
  error; `resolveHandle_eq` states `State.resolveHandle` so, and
  `resolveHandle_agrees` relates it to a result of the code in this form.
- The equations `.._eq` hold for any storage and any entry; the triples
  `.._spec` are the results under the reads of a state.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Ipc Krepi.Spec.Capabilities
open Krepi.Spec.Objects (ObjectRef)
open Krepi.Statements Krepi.Statements.Ipc Krepi.Statements.Ipc.Caps
open Krepi.Statements.Ipc.Objects (refOf kindOf slotOf tableOf)
open Krepi.Proofs.Objects.Refinement
open Krepi.Proofs.Capabilities.CloseLemmas (resolveHandle_ok)
open Krepi.Proofs.Capabilities
open Krepi.Proofs.Ipc.Refinement.ObjectsLemmas

namespace Krepi.Proofs.Ipc.Refinement.CapsLemmas

/-! ## Checks in a row -/

/-- The error of the first check of the list that fails, and `r` when none
does. A check is whether it fails and its error. -/
def checked {α : Type} : List (Bool × capabilities.CapabilityError) →
    core.result.Result α capabilities.CapabilityError →
    core.result.Result α capabilities.CapabilityError
  | [], r => r
  | (b, x) :: L, r => if b then .Err x else checked L r

theorem checked_append {α : Type} (L M : List (Bool × capabilities.CapabilityError))
    (r : core.result.Result α capabilities.CapabilityError) :
    checked (L ++ M) r = checked L (checked M r) := by
  induction L with
  | nil => rfl
  | cons c L ih => rw [List.cons_append, checked, checked, ih]

/-- Either no check of a list fails or one gives its error, whatever follows. -/
theorem checked_cases (L : List (Bool × capabilities.CapabilityError)) :
    (∀ {α : Type} (r : core.result.Result α capabilities.CapabilityError), checked L r = r) ∨
      ∃ x, ∀ {α : Type} (r : core.result.Result α capabilities.CapabilityError),
        checked L r = .Err x := by
  induction L with
  | nil => exact .inl fun _ => rfl
  | cons c L ih =>
    obtain ⟨b, x⟩ := c
    cases b with
    | true => exact .inr ⟨x, fun _ => rfl⟩
    | false => exact ih

/-- A result of the code as one of the specification of the same value. -/
def exceptOf {α : Type} :
    core.result.Result α capabilities.CapabilityError → Except CapabilityError α
  | .Ok a => .ok a
  | .Err x => .error (errorOf x)

/-- Whether a result is an error. -/
def isErr {α ε : Type} : core.result.Result α ε → Bool
  | .Ok _ => false
  | .Err _ => true

theorem isErr_of_agrees {α β ε ε' : Type} {rel : α → β → Prop} {err : ε → ε'}
    {x : core.result.Result α ε} {y : Except ε' β} (h : Agrees rel err x y) :
    isErr x = !y.toBool := by
  cases x <;> cases y <;> first | rfl | exact h.elim

/-! ## The eight checks -/

/-- Checks 1 to 3 of the handle `hd` on the entry `e` that its process sees,
in a table of `n` slots. -/
def namedChecks (n : Nat) (hd : UInt64) (e : Entry) : List (Bool × capabilities.CapabilityError) :=
  [(decide (n ≤ Handle.slot hd), .InvalidHandle), (e.state != .usable, .NoCapability),
    (e.generation.toNat != Handle.generation hd, .StaleHandle)]

/-- Checks 7 and 8, where `pending` is the outcome of check 7. -/
def settledChecks (e : Entry) (pending : Bool) : List (Bool × capabilities.CapabilityError) :=
  [(pending, .RevocationPending), (!e.moving.isNone, .TransferPending)]

/-- The checks `c` of the handle `hd` on the entry `e` that its process sees:
`dead` tells that its object does not resolve, and `marked` that a live
ancestor is marked. -/
def checksOf (n : Nat) (hd : UInt64) (e : Entry) (dead marked : Bool) (c : Checks) :
    List (Bool × capabilities.CapabilityError) :=
  namedChecks n hd e ++ (c.kind.any (· != e.kind), .WrongType) ::
    (c.object && dead, .StaleReference) ::
    (!Rights.holds e.rights.toNat c.rights, .PermissionDenied) ::
    settledChecks e ((!c.continuing && e.revocation == .removing) || marked)

section Resolve

variable {s : State} {caller : ObjectRef} {hd : UInt64} {c : Checks}

private theorem lookup_step {β : Type} {b : Bool} {p : Prop} [Decidable p]
    {x : capabilities.CapabilityError} {L : List (Bool × capabilities.CapabilityError)}
    {v : core.result.Result β capabilities.CapabilityError} {y z : Except CapabilityError β}
    (hb : b = true ↔ p) (hz : z = .error (errorOf x)) (h : y = exceptOf (checked L v)) :
    (if p then z else y) = exceptOf (checked ((b, x) :: L) v) := by
  by_cases hp : p
  · rw [ite_eq_left hp, hz, checked, ite_eq_left (hb.2 hp)]; rfl
  · rw [ite_eq_right hp, checked, ite_eq_right (fun hx => hp (hb.1 hx))]; exact h

private theorem lookup_object {ε β γ : Type} (o : Bool) (q : Except ε γ)
    {y z : Except CapabilityError β} {x : CapabilityError} (h1 : ∀ w, q = .ok w → z = y)
    (h2 : ∀ w, q = .error w → z = .error x) :
    (if o = true then z else y) = if (o && !q.toBool) = true then .error x else y := by
  cases o
  · rfl
  · cases q with
    | ok w => exact h1 w rfl
    | error w => exact h2 w rfl

/-- `State.resolveHandle` is the eight checks of `checksOf` in a row. -/
theorem resolveHandle_eq (s : State) (caller : ObjectRef) (hd : UInt64) (c : Checks) :
    s.resolveHandle caller hd c =
      let e := s.view caller (Handle.slot hd)
      exceptOf (checked (checksOf s.slots hd e
          (!(s.objects.resolve e.object (objectKind e.kind)).toBool) (s.markedAncestor e.path) c)
        (.Ok (Handle.slot hd, e))) := by
  unfold State.resolveHandle
  refine lookup_step decide_eq_true_iff rfl ?_
  refine lookup_step Iff.rfl rfl ?_
  refine lookup_step Iff.rfl rfl ?_
  refine lookup_step Iff.rfl rfl ?_
  refine (lookup_object _ (s.objects.resolve (s.view caller (Handle.slot hd)).object
    (objectKind (s.view caller (Handle.slot hd)).kind)) (fun w hw => by rw [hw])
    (fun w hw => by rw [hw]; rfl)).trans ?_
  refine lookup_step Iff.rfl rfl ?_
  refine lookup_step Iff.rfl rfl ?_
  refine lookup_step (by rw [Bool.and_comm]) rfl ?_
  exact lookup_step Iff.rfl rfl rfl

/-- The resolution of a handle and the checks of the code on an entry `e` that
stands for the one of the slot: with the facts that the code decides, the
errors are equal and in one order, and the value `v` of the code is related to
the slot and the entry. -/
theorem resolveHandle_agrees {α : Type} {R : α → Nat × Entry → Prop} {v : α}
    {e : capabilities.Entry} {n : Nat} {dead marked : Bool} (hn : n = s.slots)
    (he : EntryVal e (s.view caller (Handle.slot hd)))
    (hx : c.object = true → dead = !(s.objects.resolve (s.view caller (Handle.slot hd)).object
      (objectKind (s.view caller (Handle.slot hd)).kind)).toBool)
    (hm : marked = s.markedAncestor (s.view caller (Handle.slot hd)).path)
    (hv : s.resolveHandle caller hd c = .ok (Handle.slot hd, s.view caller (Handle.slot hd)) →
      R v (Handle.slot hd, s.view caller (Handle.slot hd))) :
    Agrees R errorOf (checked (checksOf n hd (entryOf e) dead marked c) (.Ok v))
      (s.resolveHandle caller hd c) := by
  have h := resolveHandle_eq s caller hd c
  have hl : checksOf n hd (entryOf e) dead marked c = checksOf s.slots hd
      (s.view caller (Handle.slot hd)) (!(s.objects.resolve (s.view caller (Handle.slot hd)).object
        (objectKind (s.view caller (Handle.slot hd)).kind)).toBool)
      (s.markedAncestor (s.view caller (Handle.slot hd)).path) c := by
    rw [he.1, hn, hm]
    cases ho : c.object with
    | true => rw [hx ho]; rfl
    | false => simp only [checksOf, ho, Bool.false_and]; rfl
  rw [hl]
  rcases checked_cases (checksOf s.slots hd (s.view caller (Handle.slot hd))
    (!(s.objects.resolve (s.view caller (Handle.slot hd)).object
      (objectKind (s.view caller (Handle.slot hd)).kind)).toBool)
    (s.markedAncestor (s.view caller (Handle.slot hd)).path) c) with hc | ⟨x, hc⟩
  · simp only [hc] at h ⊢; rw [h]; exact hv h
  · simp only [hc] at h ⊢; rw [h]; exact rfl

/-- The reference that the code makes of a handle that resolves is that of its
entry. It is live in a well-formed state (`CloseLemmas.target_ok`). -/
theorem handleRef_of_resolve {o : objects.ObjectRef} {h : capabilities.Handle} {i : Nat} {e : Entry}
    (hr : s.resolveHandle (refOf o) (word64 h) c = .ok (i, e)) :
    entryRefOf (handleRef o h) = refAt (refOf o) i e.generation := by
  obtain ⟨rfl, -, -, -, -, hg, -⟩ := resolveHandle_ok hr
  rw [entryRefOf_handleRef, ← hg, UInt64.ofNat_toNat]

end Resolve

/-! ## The checks of the code, for any words -/

section Code

variable (st : capabilities.reads.Stored) (h : capabilities.Handle) (e : capabilities.Entry)
  (x : core.result.Result objects.Slot objects.ObjectError)

theorem named_eq : capabilities.lookup.named st h e =
    ok (checked (namedChecks st.slots.val (word64 h) (entryOf e)) (.Ok ())) := by
  have h1 : scalarOf .U32 (Handle.slot (word64 h)) ≥ st.slots ↔
      st.slots.val ≤ Handle.slot (word64 h) := by
    rw [ge_iff_le, UScalar.le_equiv, slot_number_val]
  have h2 : (e.generation != scalarOf .U64 (Handle.generation (word64 h))) =
      ((word64 e.generation).toNat != Handle.generation (word64 h)) := by
    rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne, word64_toNat]
    exact not_congr ⟨fun hg => by rw [hg, generation_val],
      fun hg => UScalar.eq_of_val_eq (hg.trans (generation_val h).symm)⟩
  unfold capabilities.lookup.named
  simp only [slot_number_eq, is_usable_eq, generation_eq, bind_ok, h1, h2]
  show _ = ok (checked [(decide (st.slots.val ≤ Handle.slot (word64 h)), .InvalidHandle),
    (!(entryStateOf e.state == .usable), .NoCapability),
    ((word64 e.generation).toNat != Handle.generation (word64 h), .StaleHandle)] (.Ok ()))
  by_cases hs : st.slots.val ≤ Handle.slot (word64 h)
  · simp only [hs, ↓reduceIte, decide_true, checked]
  · cases entryStateOf e.state == .usable <;>
      cases (word64 e.generation).toNat != Handle.generation (word64 h) <;>
      simp only [hs, ↓reduceIte, decide_false, checked, Bool.not_true, Bool.not_false,
        Bool.false_eq_true]

theorem live_eq : capabilities.lookup.live x =
    ok (checked [(isErr x, .StaleReference)] (.Ok ())) := by
  cases x <;> rfl

theorem settled_eq (marked : Bool) : capabilities.lookup.settled e marked =
    ok (checked (settledChecks (entryOf e) (markOf e.revocation == .removing || marked))
      (.Ok ())) := by
  unfold capabilities.lookup.settled
  show _ = ok (checked [(markOf e.revocation == .removing || marked, .RevocationPending),
    (!(entryRefOf e.moving).isNone, .TransferPending)] (.Ok ()))
  rw [removing_eq, is_none_eq]
  cases marked <;> cases markOf e.revocation == .removing <;>
    cases (entryRefOf e.moving).isNone <;>
    simp only [bind_ok, checked, ↓reduceIte, Bool.false_eq_true, Bool.or_false, Bool.or_true,
      Bool.not_true, Bool.not_false]

/-- `lookup::source`: the checks of a source for the rights `n` and GRANT. -/
theorem lookup_source_eq (n : capabilities.Rights) (marked : Bool) :
    capabilities.lookup.source st h e x n marked =
      ok (checked (checksOf st.slots.val (word64 h) (entryOf e) (isErr x) marked (.source n.val))
        (.Ok ())) := by
  have hr : Rights.holds e.rights.val (capabilities.Rights.GRANT ||| n).val =
      Rights.holds (byte e.rights).toNat (GRANT ||| n.val) := by
    rw [UScalar.val_or, byte_toNat]; unfold capabilities.Rights.GRANT; rfl
  have hl : checksOf st.slots.val (word64 h) (entryOf e) (isErr x) marked (.source n.val) =
      namedChecks st.slots.val (word64 h) (entryOf e) ++ (false, .WrongType) ::
        (isErr x, .StaleReference) ::
        (!Rights.holds (byte e.rights).toNat (GRANT ||| n.val), .PermissionDenied) ::
        settledChecks (entryOf e) (markOf e.revocation == .removing || marked) := rfl
  unfold capabilities.lookup.source
  simp only [hl, checked_append, named_eq, live_eq, settled_eq, holds_eq, hr, lift, bind_ok]
  rcases checked_cases (namedChecks st.slots.val (word64 h) (entryOf e)) with hc | ⟨y, hc⟩ <;>
    simp only [hc, branch_ok, branch_err, from_residual_err, bind_ok]
  cases isErr x <;> cases Rights.holds (byte e.rights).toNat (GRANT ||| n.val) <;>
    simp only [checked, branch_ok, branch_err, from_residual_err, bind_ok, ↓reduceIte,
      Bool.false_eq_true, Bool.not_true, Bool.not_false]

variable {st} {s : State} (hU : Usize64) (hs : TableReads st s)

include hU hs in
/-- `lookup::lookup`: all eight checks, for any entry and any resolution of
its object, on the ancestors that the storage holds. -/
theorem lookup_eq (caller : objects.ObjectRef) (k : objects.ObjectKind) (n : capabilities.Rights) :
    capabilities.lookup.lookup st caller h e x k n =
      ok (checked (checksOf st.slots.val (word64 h) (entryOf e) (isErr x)
          (s.markedAncestor (entryOf e).path) (.lookup (kindOf k) n.val))
        (.Ok ⟨handleRef caller h, e.object, e.badge⟩)) := by
  have hl : checksOf st.slots.val (word64 h) (entryOf e) (isErr x)
        (s.markedAncestor (entryOf e).path) (.lookup (kindOf k) n.val) =
      namedChecks st.slots.val (word64 h) (entryOf e) ++
        (kindOf k != kindOf e.kind, .WrongType) :: (isErr x, .StaleReference) ::
        (!Rights.holds (byte e.rights).toNat n.val, .PermissionDenied) ::
        settledChecks (entryOf e) (markOf e.revocation == .removing ||
          s.markedAncestor (e.path.val.map entryRefOf)) := rfl
  have hk : (kindOf k != kindOf e.kind) = !(kindOf e.kind == kindOf k) := by
    rw [bne, Bool.beq_comm]
  unfold capabilities.lookup.lookup
  simp only [hl, hk, checked_append, named_eq, same_kind_eq, live_eq, settled_eq, holds_eq,
    byte_toNat, eq_ok_of_spec (marked_spec hU hs e.path), reference_of_eq, bind_ok]
  rcases checked_cases (namedChecks st.slots.val (word64 h) (entryOf e)) with hc | ⟨y, hc⟩ <;>
    simp only [hc, branch_ok, branch_err, from_residual_err, bind_ok]
  cases kindOf e.kind == kindOf k <;> cases isErr x <;> cases Rights.holds e.rights.val n.val <;>
    simp only [checked, branch_ok, branch_err, from_residual_err, bind_ok, ↓reduceIte,
      Bool.false_eq_true, Bool.not_true, Bool.not_false]
  rcases checked_cases (settledChecks (entryOf e) (markOf e.revocation == .removing ||
      s.markedAncestor (e.path.val.map entryRefOf))) with hc | ⟨y, hc⟩ <;>
    simp only [hc, branch_ok, branch_err, from_residual_err, bind_ok]

end Code

/-! ## The checks in a state -/

section State

variable {st : capabilities.reads.Stored} {ws : objects.WriteSet} {s : State}
  {caller : objects.ObjectRef} {h : capabilities.Handle} {e : capabilities.Entry}
  {x : core.result.Result objects.Slot objects.ObjectError}

/-- The checks of the source of a derivation, a copy or a transfer. -/
theorem source_spec {n : capabilities.Rights} {marked : Bool} (hs : st.slots.val = s.slots)
    (he : EntryVal e (s.view (refOf caller) (Handle.slot (word64 h))))
    (hx : Agrees (slotOf · = ·) Objects.errorOf x (s.objects.resolve (refOf e.object)
      (objectKind (kindOf e.kind))))
    (hm : marked = s.markedAncestor (s.view (refOf caller) (Handle.slot (word64 h))).path) :
    capabilities.lookup.source st h e x n marked ⦃ r => Agrees (fun _ y =>
        y = (Handle.slot (word64 h), s.view (refOf caller) (Handle.slot (word64 h)))) errorOf r
      (s.resolveHandle (refOf caller) (word64 h) (.source n.val)) ⦄ :=
  spec_of_eq (lookup_source_eq st h e x n marked) (resolveHandle_agrees hs he
    (fun _ => by rw [← he.object, ← he.kind]; exact isErr_of_agrees hx) hm fun _ => rfl)

/-- The body of `lookup` on the entry that the storage holds. -/
theorem lookup_spec {k : objects.ObjectKind} {n : capabilities.Rights} (hU : Usize64)
    (hs : TableReads st s) (he : EntryVal e (s.view (refOf caller) (Handle.slot (word64 h))))
    (hx : Agrees (slotOf · = ·) Objects.errorOf x (s.objects.resolve (refOf e.object)
      (objectKind (kindOf e.kind)))) :
    capabilities.lookup.lookup st caller h e x k n ⦃ r => Agrees (foundOf · = ·) errorOf r
      (s.lookup (refOf caller) (word64 h) (kindOf k) (byte n)) ⦄ := by
  refine spec_of_eq (lookup_eq h e x hU hs caller k n) ?_
  have ha := resolveHandle_agrees (c := .lookup (kindOf k) n.val) (dead := isErr x)
    (marked := s.markedAncestor (entryOf e).path) (v := ⟨handleRef caller h, e.object, e.badge⟩)
    (R := fun f y => foundOf f =
      ⟨refAt (refOf caller) y.1 y.2.generation, y.2.object, y.2.badge⟩)
    hs.slots he (fun _ => by rw [← he.object, ← he.kind]; exact isErr_of_agrees hx)
    (by rw [he.1]; exact markedAncestor_pad s _)
    (fun hr => by rw [foundOf, handleRef_of_resolve hr, he.object, he.badge])
  rw [State.lookup, byte_toNat]
  revert ha
  generalize checked _ _ = a
  generalize s.resolveHandle _ _ _ = b
  intro ha
  rcases a with a | a <;> rcases b with b | ⟨i, b⟩ <;> exact ha

variable (hU : Usize64) (hr : Reads st ws s)

include hU hr

/-- The checks of `close`, and the deletion of the entry of the handle: its
reference, and its nearest live ancestor. -/
theorem close_spec : capabilities.lookup.close st ws caller h ⦃ r => Agrees (fun d y =>
      y = (Handle.slot (word64 h), s.view (refOf caller) (Handle.slot (word64 h))) ∧
        entryRefOf d.reference = refAt (refOf caller) y.1 y.2.generation ∧
        entryRefOf d.ancestor = s.nearest y.2.path) errorOf r
      (s.resolveHandle (refOf caller) (word64 h) .close) ⦄ := by
  obtain ⟨e, he, ve⟩ := spec_iff.mp
    (own_copy_spec hU caller (scalarOf .U32 (Handle.slot (word64 h))) hr)
  obtain ⟨a, ha, va⟩ := spec_iff.mp (ancestors_spec hU hr e.path)
  obtain ⟨q, hq, vq⟩ := spec_iff.mp (nearest_spec va)
  rw [slot_number_val] at ve
  have hz : Rights.holds (byte e.rights).toNat 0 = true := by rw [Rights.holds, Nat.zero_and]; rfl
  have hl : checksOf st.slots.val (word64 h) (entryOf e) false a.marked .close =
      namedChecks st.slots.val (word64 h) (entryOf e) ++ (false, .WrongType) ::
        (false, .StaleReference) :: (!Rights.holds (byte e.rights).toNat 0, .PermissionDenied) ::
        settledChecks (entryOf e) (markOf e.revocation == .removing || a.marked) := rfl
  have hf : capabilities.lookup.close st ws caller h =
      ok (checked (checksOf st.slots.val (word64 h) (entryOf e) false a.marked .close)
        (.Ok ⟨handleRef caller h, q⟩)) := by
    unfold capabilities.lookup.close
    simp only [hl, hz, checked_append, slot_number_eq, he, named_eq, ha, settled_eq,
      reference_of_eq, hq, bind_ok, checked, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rcases checked_cases (namedChecks st.slots.val (word64 h) (entryOf e)) with hc | ⟨y, hc⟩ <;>
      simp only [hc, branch_ok, branch_err, from_residual_err, bind_ok]
    rcases checked_cases (settledChecks (entryOf e) (markOf e.revocation == .removing ||
        a.marked)) with hc | ⟨y, hc⟩ <;>
      simp only [hc, branch_ok, branch_err, from_residual_err, bind_ok]
  refine spec_of_eq hf (resolveHandle_agrees hr.slots ve (fun ho => by cases ho) ?_ fun hy =>
    ⟨rfl, handleRef_of_resolve hy, ?_⟩)
  · rw [va.marked, ve.path, markedAncestor_pad]
  · rw [vq, ve.path, nearest_pad]

/-- `check_source`: the checks of a source for the rights `n` and GRANT, and its reference. -/
theorem check_source_spec {n : capabilities.Rights}
    (he : EntryVal e (s.view (refOf caller) (Handle.slot (word64 h))))
    (hx : Agrees (slotOf · = ·) Objects.errorOf x (s.objects.resolve (refOf e.object)
      (objectKind (kindOf e.kind)))) :
    capabilities.lookup.check_source st ws caller h e x n ⦃ r => Agrees (fun q y =>
        entryRefOf q = refAt (refOf caller) y.1 y.2.generation) errorOf r
      (s.resolveHandle (refOf caller) (word64 h) (.source n.val)) ⦄ := by
  obtain ⟨a, ha, va⟩ := spec_iff.mp (ancestors_spec hU hr e.path)
  obtain ⟨y, hy, vy⟩ := spec_iff.mp
    (source_spec (n := n) hr.slots he hx (va.of_pad he.path).marked)
  unfold capabilities.lookup.check_source
  simp only [ha, hy, reference_of_eq, bind_ok]
  rcases y with y | y
  · obtain ⟨⟨i, E⟩, hs, -⟩ := agrees_ok_iff.mp vy
    simp only [branch_ok, bind_ok, spec_ok, hs]
    exact handleRef_of_resolve hs
  · rw [agrees_err_iff.mp vy]
    simp only [branch_err, from_residual_err, bind_ok, spec_ok]
    rfl

end State

/-! ## The entries -/

section Entries

variable {T : capabilities.Tables} {t : objects.ObjectTable} {ws : objects.WriteSet}
  {B : Krepi.Spec.Objects.WriteSet} {s : State}

/-- The source of a check, a derivation or a reservation, and the slot of its object. -/
theorem placing_source (hU : Usize64) (hB : StateRepr T t ws B s) (caller : objects.ObjectRef)
    (h : capabilities.Handle) :
    ∃ e x y, capabilities.reads.own_copy ⟨t.capability_tables, T.slots⟩ ws caller
        (scalarOf .U32 (Handle.slot (word64 h))) = ok e ∧
      objects.table.ObjectTable.resolve t e.object (objectKindIn e.kind) = ok x ∧
      capabilities.reads.object x ws e.object e.kind = ok y ∧
      EntryVal e (s.view (refOf caller) (Handle.slot (word64 h))) ∧
      Agrees (slotOf · = ·) Objects.errorOf y
        (s.objects.resolve (refOf e.object) (objectKind (kindOf e.kind))) := by
  obtain ⟨e, he, ve⟩ := spec_iff.mp (own_copy_spec hU caller
    (scalarOf .U32 (Handle.slot (word64 h))) (reads_of_run (run_start hB)))
  obtain ⟨x, hx, vx⟩ := spec_iff.mp (resolve_spec t e.object (objectKindIn e.kind))
  rw [kindOf_objectKindIn] at vx
  obtain ⟨y, hy, vy⟩ := spec_iff.mp (object_spec ws e.object ⟨B, hB⟩ vx)
  rw [slot_number_val] at ve
  exact ⟨e, x, y, he, hx, hy, ve, vy⟩

/-- `Tables::check_source`: the source as a transfer takes it, or the error of its checks. -/
theorem tables_check_source_spec (hU : Usize64) (hB : StateRepr T t ws B s)
    (sender : objects.ObjectRef) (h : capabilities.Handle) (n : capabilities.Rights) :
    capabilities.Tables.check_source T t ws sender h n ⦃ r => Agrees (fun q y =>
        entryRefOf q = refAt (refOf sender) y.1 y.2.generation) errorOf r
      (s.resolveHandle (refOf sender) (word64 h) (.source n.val)) ⦄ := by
  obtain ⟨e, x, y, h1, h2, h3, ve, vy⟩ := placing_source hU hB sender h
  unfold capabilities.Tables.check_source
  simp only [entries_eq, stored_eq, slot_number_eq, object_kind_eq, h1, h2, h3, bind_ok]
  exact check_source_spec hU (reads_of_run (run_start hB)) ve vy

end Entries

/-- `Tables::lookup` is `State.lookup` on the state that the last write-back
left. -/
theorem tables_lookup_spec :
    Usize64 →
    ∀ (T : capabilities.Tables) (t : objects.ObjectTable) (s : State) (caller : objects.ObjectRef)
      (handle : capabilities.Handle) (k : objects.ObjectKind) (rights : capabilities.Rights),
      Stored T t s →
      capabilities.Tables.lookup T t caller handle k rights ⦃ r =>
        Agrees (foundOf · = ·) errorOf r
          (s.lookup (refOf caller) (word64 handle) (kindOf k) (byte rights)) ⦄ := by
  intro hU T t s caller h k n hs
  have hr := tableReads_of_stored hs
  obtain ⟨e, he, ve⟩ := spec_iff.mp
    (own_spec hU caller (scalarOf .U32 (Handle.slot (word64 h))) (hr.entry _ _))
  obtain ⟨x, hx, vx⟩ := spec_iff.mp (resolve_spec t e.object (objectKindIn e.kind))
  rw [slot_number_val] at ve
  rw [kindOf_objectKindIn, hs.objects_eq] at vx
  unfold capabilities.Tables.lookup
  simp only [entries_eq, stored_eq, slot_number_eq, he, object_kind_eq, hx, bind_ok]
  exact lookup_spec hU hr ve vx

end Krepi.Proofs.Ipc.Refinement.CapsLemmas
