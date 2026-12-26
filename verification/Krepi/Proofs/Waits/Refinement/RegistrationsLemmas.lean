module

public import Krepi.Proofs.Waits.Refinement.CopiesLemmas
public import Krepi.Proofs.Waits.Refinement.ScalarsLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Waits: the wait sets and their registrations

Each function of the code on the registrations of a thread as one equation `f a = ok v`: those on
one position and on the marks of a report without a premise, those that read a wait set through
its copy over the view `viewOf w wc`, and the writes over the store `copies w`. The access to one
position has an equation for all arguments (`held_in_all`, `held_at_all`, `set_held_all`), in which
an index entry beyond the copies and a position beyond the four are accesses out of bounds; the
others need the shape of the copies and, where they take one, a position below 4. The five loops
have equations from any position on (`position_of_loop_eq`, `check_any_loop_eq`,
`is_elsewhere_loop_eq`, `report_of_loop_eq`, `clear_loop_eq`).
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open KrepiGen.Waits
open Krepi.Spec.Capabilities (HANDLE_SLOTS)
open Krepi.Statements.Waits
open Krepi.Statements.Waits.Caps (entryRefOf)
open Krepi.Statements.Waits.Objects (refOf)
open Krepi.Proofs.Objects.Refinement (spec_iff word64_toNat u64_size)
open Krepi.Proofs.Waits.Refinement.ObjectsLemmas
open Krepi.Proofs.Waits.Refinement.CopiesLemmas

namespace Krepi.Proofs.Waits.Refinement.ViewLemmas.View

/-- Whether the thread `r` registers the object `o` at another position than `own`. -/
def elsewhere (V : View) (r : objects.ObjectRef) (own : Nat) (o : objects.ObjectRef) : Bool :=
  (List.range 4).any fun j => decide (j ≠ own) && holdsIn (V.held r j) o

/-- The six entries on which the wait `x` rests: its own two, none without a wait, and those of
the positions of its wait set. -/
def entriesOf (V : View) (x : waits.Wait) : Std.Array (Option capabilities.EntryRef) 6#usize :=
  let e := fun p => match x.kind with
    | .None => none
    | .Notification | .Call | .Receive | .WaitSet | .Sleep => x.entries.val.getD p none
  Std.Array.make 6#usize
    [e 0, e 1, V.entryAt x 0, V.entryAt x 1, V.entryAt x 2, V.entryAt x 3]

end Krepi.Proofs.Waits.Refinement.ViewLemmas.View

open Krepi.Proofs.Waits.Refinement.ViewLemmas

namespace Krepi.Proofs.Waits.Refinement.CodeLemmas

/-! ## Constants and positions -/

theorem waits_sources_eq : waits.WAIT_SET_SOURCES = 4#usize := by
  unfold waits.WAIT_SET_SOURCES; rfl

theorem waits_no_position_eq : waits.NO_POSITION = noMarks := by
  unfold waits.NO_POSITION; exact (Array.eq_iff _ _).2 rfl

/-- A position of the view as one of the code. -/
theorem position_lt {p : Nat} (hp : p < 4) :
    scalarOf .Usize p < 4#usize ∧ (scalarOf .Usize p).val = p := by
  have hv := place_val (k := p) (by omega)
  exact ⟨show (scalarOf .Usize p).val < 4 by rw [hv]; exact hp, hv⟩

/-! ## Values -/

/-- Position `p` alone marked. -/
def oneMark (p : Nat) : Std.Array Bool 4#usize :=
  Std.Array.make 4#usize [decide (p = 0), decide (p = 1), decide (p = 2), decide (p = 3)]

/-- The kind of object and the right with which a source of the kind `k` is looked up. -/
def useOf : waits.SourceKind → objects.ObjectKind × capabilities.Rights
  | .Notification => (.Notification, capabilities.Rights.WAIT)
  | .Endpoint => (.Endpoint, capabilities.Rights.RECEIVE)

/-- A result with its value and its error mapped. -/
def mapResult {α β ε δ : Type} (f : α → β) (g : ε → δ) :
    core.result.Result α ε → core.result.Result β δ
  | .Ok a => .Ok (f a)
  | .Err e => .Err (g e)

/-- The error of the waits for an error of the capabilities. -/
def refusedIn : capabilities.CapabilityError → waits.WaitsError
  | .InvalidHandle => .InvalidHandle
  | .NoCapability => .NoCapability
  | .StaleHandle => .StaleHandle
  | .WrongType => .WrongType
  | .WrongPool => .WrongPool
  | .StaleReference => .StaleReference
  | .PermissionDenied => .PermissionDenied
  | .RevocationPending => .RevocationPending
  | .TransferPending => .TransferPending
  | e => .Capability e

/-- The handle of a reference, which drops the bits of a generation above the 48 that a handle
holds. -/
def handleIn (r : capabilities.EntryRef) : capabilities.Handle :=
  scalarOf .U64 ((entryRefOf r).generation.toNat * HANDLE_SLOTS + (entryRefOf r).slot.toNat)

section Values

variable (x : Option waits.Registered) (o : objects.ObjectRef) (k : waits.SourceKind)

theorem source_in_eq : waits.registrations.source_in x k = ok (sourceIn x k) := by
  cases x with
  | none => rfl
  | some y => obtain ⟨⟨k', _, _⟩, _⟩ := y; cases k' <;> cases k <;> rfl

theorem registers_eq : waits.registrations.registers x k o = ok (registersIn x k o) := by
  rw [waits.registrations.registers, source_in_eq, bind_ok, registersIn]
  cases sourceIn x k with
  | none => rfl
  | some o' => exact same_eq o' o

theorem holds_eq : waits.registrations.holds x o = ok (holdsIn x o) := by
  cases x with
  | none => rfl
  | some y => exact same_eq y.source.object o

theorem reg_links_in_eq : waits.registrations.links_in x = ok (linksIn x) := by
  cases x with
  | none => exact congrArg ok waits_unlinked_eq
  | some _ => rfl

theorem with_links_eq (l : waits.Links) :
    waits.registrations.with_links x l = ok (x.map fun y => { y with links := l }) := by
  cases x <;> rfl

theorem is_taken_eq : waits.registrations.is_taken x = ok x.isSome := by cases x <;> rfl

theorem is_removed_eq (b : Bool) : waits.registrations.is_removed x b = ok (x.isSome && b) := by
  cases x <;> rfl

theorem is_called_eq (b : Bool) :
    waits.registrations.is_called x b = ok ((sourceIn x .Endpoint).isSome && b) := by
  rw [waits.registrations.is_called, source_in_eq, bind_ok]
  cases sourceIn x .Endpoint <;> rfl

theorem check_taken_eq : waits.registrations.check_taken x =
    ok (if x.isSome then .Ok () else .Err .PositionEmpty) := by
  rw [waits.registrations.check_taken, is_taken_eq, bind_ok]
  cases x <;> rfl

theorem use_of_eq : waits.registrations.use_of k = ok (useOf k) := by cases k <;> rfl

theorem refused_eq (e : capabilities.CapabilityError) :
    waits.records.refused e = ok (refusedIn e) := by cases e <;> rfl

theorem found_eq (y : core.result.Result capabilities.Found capabilities.CapabilityError) :
    waits.records.found y = ok (mapResult id refusedIn y) := by
  cases y <;> simp only [waits.records.found, refused_eq, bind_ok, mapResult, id]

/-- `source_of`: the source of a registration from the entry that a lookup has found. -/
theorem source_of_eq (y : core.result.Result capabilities.Found capabilities.CapabilityError) :
    waits.registrations.source_of k y =
      ok (mapResult (fun f => ⟨k, f.object, f.entry⟩) refusedIn y) := by
  rw [waits.registrations.source_of, found_eq, bind_ok]
  cases y <;> simp only [mapResult, branch_ok, branch_err, from_residual_err, bind_ok, id]

theorem index_of_eq (p : U64) : waits.registrations.index_of p =
    ok (if p.val < 4 then .Ok (scalarOf .Usize p.val) else .Err .InvalidPosition) := by
  have hc : p < UScalar.cast .U64 4#usize ↔ p.val < 4 := by
    show p.val < (UScalar.cast .U64 4#usize).val ↔ _
    rw [UScalar.cast_val_eq]; exact Iff.rfl
  simp only [waits.registrations.index_of, waits_sources_eq, lift, bind_ok, hc]
  rw [cast_eq_scalarOf]
  split <;> rfl

/-- `handle_of`: the shift of the generation and the slot below it. -/
theorem handle_of_eq (r : capabilities.EntryRef) :
    waits.registrations.handle_of r = ok (handleIn r) := by
  have hz : UScalar.size .U64 = 2 ^ 64 := by simpa using u64_size
  obtain ⟨i, hi, hv, -⟩ := spec_iff.mp
    (UScalar.ShiftLeft_IScalar_spec r.generation 16#i32 _ (by decide) (by decide) hz.symm)
  unfold waits.registrations.handle_of
  rw [hi, bind_ok, lift, bind_ok, lift, bind_ok]
  refine congrArg ok (UScalar.eq_of_val_eq ?_)
  have hv' : i.val = (r.generation.val % 2 ^ 48) * 2 ^ 16 := by
    rw [hv, show (16#i32 : I32).toNat = 16 from rfl, Nat.shiftLeft_eq]
    omega
  have hs : r.slot.val < 2 ^ 16 := r.slot.hmax
  have hg : (entryRefOf r).generation.toNat = r.generation.val := word64_toNat _
  have hl : (entryRefOf r).slot.toNat = r.slot.val := word16_toNat _
  rw [UScalar.val_or, hv', U16.cast_U64_val_eq, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hs,
    handleIn, scalarOf_mod, hg, hl, HANDLE_SLOTS, show UScalarTy.U64.numBits = 64 from rfl]
  omega

end Values

/-! ## Marks and reports -/

section Marks

variable (a : Std.Array Bool 4#usize)

theorem single_eq {p : Usize} (hp : p < 4#usize) :
    waits.registrations.single p = ok (oneMark p.val) := by
  have hp' : p.val < 4 := hp
  rw [waits.registrations.single, waits_no_position_eq, update_eq _ hp]
  refine congrArg ok ((Array.eq_iff _ _).2 ?_)
  rw [Array.set_val_eq]
  generalize p.val = k at hp'
  match k, hp' with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

theorem bit_eq (c : Bool) (x : U64) :
    waits.registrations.bit c x = ok (if c then x else 0#u64) := by cases c <;> rfl

theorem mask_eq : waits.registrations.mask a = ok (maskWord a) := by
  obtain ⟨h0, h1, h2, h3⟩ := read4 a false
  simp only [waits.registrations.mask, h0, h1, h2, h3, bit_eq, lift, bind_ok]; rfl

theorem holds_any_eq : waits.registrations.holds_any a = ok (anyMark a) := by
  obtain ⟨h0, h1, h2, h3⟩ := read4 a false
  simp only [waits.registrations.holds_any, h0, h1, h2, h3, bind_ok, anyMark, marked]
  cases a.val.getD 0 false <;> cases a.val.getD 1 false <;> cases a.val.getD 2 false <;> rfl

theorem is_empty_eq (r : waits.Report) :
    waits.registrations.is_empty r = ok (!anyMark r.ready && !anyMark r.removed) := by
  simp only [waits.registrations.is_empty, holds_any_eq, bind_ok]
  cases anyMark r.ready <;> cases anyMark r.removed <;> rfl

theorem values_of_eq (r : waits.Report) :
    waits.registrations.values_of r = ok (valuesOf r) := by
  simp only [waits.registrations.values_of, mask_eq, bind_ok, valuesOf]

end Marks

/-! ## One position, for all arguments -/

section Total

variable (w : waits.Waits) (wc : waits.WaitCopies) (r : objects.ObjectRef) (p : Usize)

/-- `held_in` for all arguments: a position beyond the four is read in a set of the thread. -/
theorem held_in_all (s : waits.WaitSet) : waits.registrations.held_in s r p =
    if refOf s.thread = refOf r ∧ 4 ≤ p.val then fail .arrayOutOfBounds
    else ok (heldIn s r p.val) := by
  simp only [waits.registrations.held_in, same_eq, bind_ok, decide_eq_true_eq, heldIn]
  by_cases hr : refOf s.thread = refOf r
  · simp only [hr, ↓reduceIte, true_and, index_total _ p (⟨none⟩ : waits.Registration)]
    by_cases hp : p < 4#usize
    · have hp' : ¬4 ≤ p.val := Nat.not_le.2 hp
      simp only [hp, hp', ↓reduceIte, bind_ok, List.getD_eq_getElem?_getD]
      cases s.positions.val[p.val]? <;> rfl
    · have hp' : 4 ≤ p.val := Nat.not_lt.1 hp
      simp only [hp, hp', ↓reduceIte, bind_fail]
  · simp only [hr, ↓reduceIte, false_and]

/-- `held_at` for all arguments. -/
theorem held_at_all : waits.registrations.held_at w wc r p =
    if placeOf wc.sets.index r.slot.val ≤ 64 ∧
        (p.val < 4 ∨ refOf ((viewOf w wc).set r.slot.val).thread ≠ refOf r) then
      ok ((viewOf w wc).held r p.val)
    else fail .arrayOutOfBounds := by
  unfold waits.registrations.held_at
  rw [waits_records_eq]
  refine (read_all w.sets wc.sets.fields r.slot NO_SET
    (fun s => waits.registrations.held_in s r p) fun hr => ?_).trans ?_
  · have hn : refOf NO_SET.thread ≠ refOf r := fun h => by
      cases refOf_inj.1 h; exact absurd hr (by decide)
    rw [held_in_all, ite_eq_right fun h => hn h.1, heldIn, ite_eq_right hn]
  · change (if _ then waits.registrations.held_in ((viewOf w wc).set r.slot.val) r p else _) = _
    rw [held_in_all, View.held]
    by_cases h : placeOf wc.sets.index r.slot.val ≤ 64
    · rw [ite_eq_left h]
      by_cases hc : refOf ((viewOf w wc).set r.slot.val).thread = refOf r ∧ 4 ≤ p.val
      · rw [ite_eq_left hc, ite_eq_right fun h' => h'.2.elim (Nat.not_lt.2 hc.2) fun hn => hn hc.1]
      · rw [ite_eq_right hc, ite_eq_left ⟨h, (Nat.lt_or_ge p.val 4).imp_right
          fun hp he => hc ⟨he, hp⟩⟩]
    · rw [ite_eq_right h, ite_eq_right fun h' => h h'.1]

/-- The write of a wait set at the place `k`: the thread and the four positions of `a`. -/
theorem write_copy_eq (s : waits.WaitSetCopies) {k : Usize} (hk : k < 64#usize)
    (a : Std.Array (Option waits.Registered) 4#usize) :
    waits.registrations.write_copy s k r a =
      ok { s with fields := s.fields.set k (setOf r fun p => a.val.getD p none) } := by
  obtain ⟨h0, h1, h2, h3⟩ := read4 a none
  have hl : ∀ j : Usize, j.val < 4 → j < 4#usize := fun _ h => h
  simp only [waits.registrations.write_copy, index_mut_eq _ hk NO_SET, h0, h1, h2, h3, bind_ok,
    uncurry_apply_pair, set_getD, hk, and_self, ↓reduceIte, set_set,
    update_eq _ (hl 0#usize (by decide)), update_eq _ (hl 1#usize (by decide)),
    update_eq _ (hl 2#usize (by decide)), update_eq _ (hl 3#usize (by decide)), positions_eq,
    ViewLemmas.setOf]

/-- `set_held` for all arguments; the write is lost beyond the table and where the 64 copies are
full. -/
theorem set_held_all (x : Option waits.Registered) :
    waits.registrations.set_held w wc r p x =
      if 64 < placeOf wc.sets.index r.slot.val ∨ (r.slot.val < 256 ∧ 4 ≤ p.val) then
        fail .arrayOutOfBounds
      else ok (putHeld (copies w) wc r p.val x) := by
  unfold waits.registrations.set_held
  simp only [waits_records_eq, waits_stage_eq, lift, bind_ok, putHeld, copies_putSet, copies_view]
  by_cases hi : r.slot.val < 256
  · have hg : ¬UScalar.cast .Usize r.slot ≥ 256#usize := Nat.not_le.2 (ix_lt hi)
    simp only [hg, ↓reduceIte, hi, true_and, HasPlace]
    by_cases hm : placeOf wc.sets.index r.slot.val ≤ 64
    · have hr : ∀ k : Usize, k.val < 4 →
          waits.registrations.held_at w wc r k = ok ((viewOf w wc).held r k.val) :=
        fun k hk => (held_at_all w wc r k).trans (ite_eq_left ⟨hm, .inl hk⟩)
      simp only [hr 0#usize (by decide), hr 1#usize (by decide), hr 2#usize (by decide),
        hr 3#usize (by decide), bind_ok, Nat.not_lt.2 hm, false_or, index_mut_total _ p none]
      by_cases hp : p < 4#usize
      · have hp' : ¬4 ≤ p.val := Nat.not_le.2 hp
        have hs : ∀ a b c d h, ViewLemmas.setOf r (fun p' =>
              ((Std.Array.make 4#usize [a, b, c, d] h).set p x).val.getD p' none) =
            ViewLemmas.setOf r fun p' => if p' = p.val then x else [a, b, c, d].getD p' none :=
          fun _ _ _ _ _ => by simp only [ViewLemmas.setOf, set_getD, hp, and_true]; rfl
        simp only [hp, hp', ↓reduceIte, bind_ok, uncurry_apply_pair, index_place _ hi, bne_iff_ne,
          ne_eq, place_zero]
        by_cases h0 : placeOf wc.sets.index r.slot.val = 0
        · by_cases hl : wc.sets.len < 64#usize
          · have hl' : wc.sets.len.val < 64 := hl
            have hn : scalarOf .Usize wc.sets.len.val = wc.sets.len := (eq_scalarOf rfl).symm
            simp only [h0, not_true_eq_false, ↓reduceIte, hl, hl', or_true, write_copy_eq r _ hl,
              hs, bind_ok, next_eq (show wc.sets.len.val < 256 by omega), new_entry hl',
              update_eq _ (ix_lt hi), withSet, takeIndex, takeLen, placeTo, hn]
            rfl
          · have hl' : ¬wc.sets.len.val < 64 := hl
            simp only [h0, not_true_eq_false, ↓reduceIte, hl, hl', or_self]
        · obtain ⟨y, hy, hc⟩ := place_sub h0
          have hk : scalarOf .Usize (placeOf wc.sets.index r.slot.val - 1) < 64#usize :=
            show (scalarOf .Usize (placeOf wc.sets.index r.slot.val - 1)).val < 64 by
              rw [place_val (by omega)]; omega
          simp only [h0, not_false_eq_true, ↓reduceIte, hy, bind_ok, hc, true_or,
            write_copy_eq r _ hk, hs, withSet, takeIndex, takeLen, placeTo]
          rfl
      · have hp' : 4 ≤ p.val := Nat.not_lt.1 hp
        simp only [hp, hp', ↓reduceIte, bind_fail]
    · have hr : waits.registrations.held_at w wc r 0#usize = fail .arrayOutOfBounds :=
        (held_at_all w wc r _).trans (ite_eq_right fun h => hm h.1)
      simp only [hr, bind_fail, Nat.not_le.1 hm, true_or, ↓reduceIte]
  · have hg : UScalar.cast .Usize r.slot ≥ 256#usize :=
      show 256 ≤ (ix r.slot).val from ix_val r.slot ▸ Nat.not_lt.1 hi
    have h0 : placeOf wc.sets.index r.slot.val = 0 :=
      Decidable.byContradiction fun hn => hi (placeOf_lt hn)
    simp only [hg, h0, ↓reduceIte, hi, HasPlace, false_and, Nat.not_lt_zero, or_self]

end Total

/-! ## Reads through the copies -/

section Reads

variable {w : waits.Waits} {wc : waits.WaitCopies} (h : WaitsShaped wc) (r o : objects.ObjectRef)
include h

theorem held_at_eq {p : Usize} (hp : p < 4#usize) :
    waits.registrations.held_at w wc r p = ok ((viewOf w wc).held r p.val) :=
  (held_at_all w wc r p).trans (ite_eq_left ⟨place_le h.2.1 _, .inl hp⟩)

theorem is_signalled_eq (x : Option waits.Registered) :
    waits.registrations.is_signalled w wc x = ok ((viewOf w wc).signalled x) := by
  rw [waits.registrations.is_signalled, source_in_eq, bind_ok, View.signalled]
  cases sourceIn x .Notification with
  | none => rfl
  | some n =>
    simp only [notification_of_eq h, bind_ok]
    exact congrArg ok (by rw [Bool.eq_iff_iff, bne_iff_ne, Option.any_some, decide_eq_true_iff])

theorem is_ready_eq (x : Option waits.Registered) (a b : Bool) :
    waits.registrations.is_ready w wc x a b = ok ((viewOf w wc).readyAt x a b) := by
  unfold waits.registrations.is_ready View.readyAt
  cases x <;> cases b <;> cases a <;> first | rfl | exact is_signalled_eq h _

theorem endpoint_at_eq {p : Usize} (hp : p < 4#usize) :
    waits.registrations.endpoint_at w wc r p =
      ok (sourceIn ((viewOf w wc).held r p.val) .Endpoint) := by
  rw [waits.registrations.endpoint_at, held_at_eq h r hp, bind_ok, source_in_eq]

theorem queue_at_eq {p : Usize} (hp : p < 4#usize) :
    waits.registrations.queue_at w wc r p = ok ((viewOf w wc).queueAt r p.val) := by
  rw [waits.registrations.queue_at, held_at_eq h r hp, bind_ok, source_in_eq, bind_ok,
    View.queueAt]
  cases sourceIn ((viewOf w wc).held r p.val) .Notification <;> rfl

theorem entry_at_eq (x : waits.Wait) {p : Usize} (hp : p < 4#usize) :
    waits.registrations.entry_at w wc x p = ok ((viewOf w wc).entryAt x p.val) := by
  rw [waits.registrations.entry_at, held_at_eq h _ hp, bind_ok, View.entryAt]
  cases x.kind <;> cases (viewOf w wc).held x.thread p.val <;> rfl

theorem entries_of_eq (x : waits.Wait) :
    waits.registrations.entries_of w wc x = ok ((viewOf w wc).entriesOf x) := by
  obtain ⟨r, k, s, e, g, d, f, q, l, l'⟩ := x
  have hl : ∀ j : Usize, j.val < 4 → j < 4#usize := fun _ h => h
  cases k <;>
    simp only [waits.registrations.entries_of, bind_ok, uncurry_apply_pair, make_read0,
      make_read1, read_at e (i := 0#usize) rfl (by decide) none,
      read_at e (i := 1#usize) rfl (by decide) none, entry_at_eq h _ (hl 0#usize (by decide)),
      entry_at_eq h _ (hl 1#usize (by decide)), entry_at_eq h _ (hl 2#usize (by decide)),
      entry_at_eq h _ (hl 3#usize (by decide))] <;> rfl

/-! ### Searches -/

/-- The search of `position_of` from the position `p` on. -/
theorem position_of_loop_eq (k : waits.SourceKind) (p : Usize) :
    waits.registrations.position_of_loop w wc r k o p =
      ok (((List.range' p.val (4 - p.val)).find?
        fun j => registersIn ((viewOf w wc).held r j) k o).map (scalarOf .Usize)) := by
  rw [waits.registrations.position_of_loop, ← findSome_find]
  refine loop_first (n := 4) (by decide) _ _ (fun i => ?_) p
  unfold waits.registrations.position_of_loop.body
  rw [waits_sources_eq]
  by_cases hi : i.val < 4
  · have hl : i < 4#usize := hi
    have hn : scalarOf .Usize i.val = i := (eq_scalarOf rfl).symm
    simp only [hl, hi, ↓reduceIte, held_at_eq h r hl, registers_eq, bind_ok,
      next_eq (show i.val < 256 by omega), hn]
    cases registersIn ((viewOf w wc).held r i.val) k o <;> rfl
  · have hl : ¬i < 4#usize := hi
    simp only [hl, hi, ↓reduceIte]

theorem position_of_eq (k : waits.SourceKind) : waits.registrations.position_of w wc r k o =
    ok (((viewOf w wc).positionOf r k o).map (scalarOf .Usize)) :=
  position_of_loop_eq h r o k 0#usize

/-- The search of `check_any` from the position `p` on. -/
theorem check_any_loop_eq (p : Usize) : waits.registrations.check_any_loop w wc r p =
    ok (if (List.range' p.val (4 - p.val)).any fun j => ((viewOf w wc).held r j).isSome then
      .Ok () else .Err .EmptyWaitSet) := by
  rw [waits.registrations.check_any_loop, ← findSome_ite]
  refine loop_first (n := 4) (by decide) _ _ (fun i => ?_) p
  unfold waits.registrations.check_any_loop.body
  rw [waits_sources_eq]
  by_cases hi : i.val < 4
  · have hl : i < 4#usize := hi
    simp only [hl, hi, ↓reduceIte, held_at_eq h r hl, is_taken_eq, bind_ok,
      next_eq (show i.val < 256 by omega)]
    cases ((viewOf w wc).held r i.val).isSome <;> rfl
  · have hl : ¬i < 4#usize := hi
    simp only [hl, hi, ↓reduceIte]

theorem check_any_eq : waits.registrations.check_any w wc r =
    ok (if (List.range 4).any fun j => ((viewOf w wc).held r j).isSome then
      .Ok () else .Err .EmptyWaitSet) :=
  check_any_loop_eq h r 0#usize

/-- The search of `is_elsewhere` from the position `p` on. -/
theorem is_elsewhere_loop_eq (own p : Usize) :
    waits.registrations.is_elsewhere_loop w wc r own o p =
      ok ((List.range' p.val (4 - p.val)).any
        fun j => decide (j ≠ own.val) && holdsIn ((viewOf w wc).held r j) o) := by
  rw [waits.registrations.is_elsewhere_loop, ← findSome_any]
  refine loop_first (n := 4) (by decide) _ _ (fun i => ?_) p
  unfold waits.registrations.is_elsewhere_loop.body
  rw [waits_sources_eq]
  by_cases hi : i.val < 4
  · have hl : i < 4#usize := hi
    have hn : i = own ↔ i.val = own.val := ⟨congrArg _, UScalar.eq_of_val_eq⟩
    simp only [hl, hi, ↓reduceIte, held_at_eq h r hl, holds_eq, bind_ok,
      next_eq (show i.val < 256 by omega), bne_iff_ne, ne_eq, hn]
    by_cases he : i.val = own.val
    · simp only [he, not_true_eq_false, ↓reduceIte, decide_false, Bool.false_and,
        Bool.false_eq_true]
    · simp only [he, not_false_eq_true, ↓reduceIte, decide_true, Bool.true_and]
      cases holdsIn ((viewOf w wc).held r i.val) o <;> rfl
  · have hl : ¬i < 4#usize := hi
    simp only [hl, hi, ↓reduceIte]

theorem is_elsewhere_eq (own : Usize) : waits.registrations.is_elsewhere w wc r own o =
    ok ((viewOf w wc).elsewhere r own.val o) :=
  is_elsewhere_loop_eq h r o own 0#usize

theorem check_add_eq {p : Usize} (hp : p < 4#usize) :
    waits.registrations.check_add w wc r p o =
      ok (if (viewOf w wc).elsewhere r p.val o then .Err .DuplicateSource
        else if ((viewOf w wc).held r p.val).isSome then .Err .PositionOccupied
        else .Ok ()) := by
  simp only [waits.registrations.check_add, is_elsewhere_eq h, held_at_eq h r hp, is_taken_eq,
    bind_ok]
  cases (viewOf w wc).elsewhere r p.val o <;> cases ((viewOf w wc).held r p.val).isSome <;> rfl

theorem links_of_eq :
    waits.registrations.links_of w wc r o = ok ((viewOf w wc).regLinks r o) := by
  rw [waits.registrations.links_of, position_of_eq h, bind_ok, View.regLinks]
  cases hq : (viewOf w wc).positionOf r .Notification o with
  | none => exact congrArg ok waits_unlinked_eq
  | some p =>
    obtain ⟨hl, hv⟩ := position_lt (positionOf_some hq).1
    simp only [Option.map_some, held_at_eq h r hl, bind_ok, reg_links_in_eq, hv]

/-! ### Waiters -/

theorem waits_on_eq (x : waits.Wait) (k : waits.SourceKind) :
    waits.registrations.waits_on w wc x k o =
      ok (((viewOf w wc).waitsOn x k o).map (scalarOf .Usize)) := by
  unfold waits.registrations.waits_on View.waitsOn
  cases x.kind with
  | WaitSet => exact position_of_eq h x.thread o k
  | None | Notification | Call | Receive | Sleep => rfl

theorem bound_waiter_eq : waits.registrations.bound_waiter w wc r o =
    ok (((viewOf w wc).waitsOn ((viewOf w wc).waitOf r) .Endpoint o).map
      fun p => ((viewOf w wc).waitOf r, some (scalarOf .Usize p))) := by
  simp only [waits.registrations.bound_waiter, wait_of_eq h, waits_on_eq h, bind_ok]
  cases (viewOf w wc).waitsOn ((viewOf w wc).waitOf r) .Endpoint o <;> rfl

theorem first_waiter_eq : waits.registrations.first_waiter w wc o =
    ok (((viewOf w wc).noticeOf o).waiters.first.map fun j =>
      (((viewOf w wc).wait j.val).wait, ((viewOf w wc).waitsOn ((viewOf w wc).wait j.val).wait
        .Notification o).map (scalarOf .Usize))) := by
  rw [waits.registrations.first_waiter, notification_of_eq h, bind_ok]
  cases ((viewOf w wc).noticeOf o).waiters.first with
  | none => rfl
  | some j => simp only [wait_at_eq h, waits_on_eq h, bind_ok, Option.map_some]

/-! ### Reports -/

/-- The loop of `report_of` fills the two arrays of marks from the position `p` on. -/
theorem report_of_loop_eq (ready removed a a' : Std.Array Bool 4#usize) (p : Usize) :
    waits.registrations.report_of_loop w wc r ready removed a a' p =
      ok (fill a p.val fun j => (viewOf w wc).readyAt ((viewOf w wc).held r j) (marked ready j)
          (marked removed j),
        fill a' p.val fun j => ((viewOf w wc).held r j).isSome && marked removed j) := by
  rw [waits.registrations.report_of_loop, fill, fill, ← foldl_pair]
  refine (loop_each (n := 4) (s := (a, a')) (by decide)
    (fun (s : Std.Array Bool 4#usize × Std.Array Bool 4#usize) i => (s.1, s.2, i)) (fun _ => True)
    _ (fun s => s) (fun s i _ hi => ⟨?_, trivial⟩) (fun s i _ hi => ?_) trivial p).1
  · have hl : i < 4#usize := hi
    have hn : scalarOf .Usize i.val = i := (eq_scalarOf rfl).symm
    simp only [waits.registrations.report_of_loop.body, waits_sources_eq, hl, ↓reduceIte,
      held_at_eq h r hl, read_getD _ hl false, is_ready_eq h, is_removed_eq, update_eq _ hl,
      bind_ok, next_eq (show i.val < 256 by omega), hn, marked]
  · have hl : ¬i < 4#usize := Nat.not_lt.2 hi
    simp only [waits.registrations.report_of_loop.body, waits_sources_eq, hl, ↓reduceIte]

theorem report_of_eq (ready removed : Std.Array Bool 4#usize) :
    waits.registrations.report_of w wc r ready removed =
      ok ((viewOf w wc).report r ready removed) := by
  rw [waits.registrations.report_of, report_of_loop_eq h, bind_ok, uncurry_apply_pair]
  exact congrArg ok (congrArg₂ waits.Report.mk (fill_zero _ _) (fill_zero _ _))

end Reads

/-! ## Writes through the copies -/

section Writes

variable {w : waits.Waits} {wc : waits.WaitCopies} (h : WaitsShaped wc) (r o : objects.ObjectRef)
include h

theorem set_held_eq {p : Usize} (hp : p < 4#usize) (x : Option waits.Registered) :
    waits.registrations.set_held w wc r p x = ok (putHeld (copies w) wc r p.val x) :=
  (set_held_all w wc r p x).trans (ite_eq_right fun hn =>
    hn.elim (Nat.not_lt.2 (place_le h.2.1 _)) fun hn => Nat.not_le.2 hp hn.2)

theorem reg_set_links_eq (l : waits.Links) : waits.registrations.set_links w wc r o l =
    ok (setRegLinks (copies w) wc r o l) := by
  rw [waits.registrations.set_links, position_of_eq h, bind_ok, setRegLinks, copies_view]
  cases hq : (viewOf w wc).positionOf r .Notification o with
  | none => rfl
  | some p =>
    obtain ⟨hl, hv⟩ := position_lt (positionOf_some hq).1
    simp only [Option.map_some, held_at_eq h r hl, bind_ok, with_links_eq, set_held_eq h r hl, hv]

/-- The loop of `clear` frees the marked positions from `p` on. -/
theorem clear_loop_eq (a : Std.Array Bool 4#usize) (p : Usize) :
    waits.registrations.clear_loop w wc r a p =
      ok (clear (copies w) wc r a (List.range' p.val (4 - p.val))) := by
  rw [waits.registrations.clear_loop, clear]
  refine (loop_each (n := 4) (by decide) (fun (c : waits.WaitCopies) i => (c, i)) WaitsShaped _
    (fun c => c) (fun c i hc hi => ?_) (fun c i _ hi => ?_) h p).1
  · have hl : i < 4#usize := hi
    have hm : Array.index_usize a i = ok (marked a i.val) := read_getD a hl false
    simp only [waits.registrations.clear_loop.body, waits_sources_eq, hl, ↓reduceIte, hm, bind_ok,
      next_eq (show i.val < 256 by omega)]
    cases marked a i.val with
    | false => simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, hc, and_self]
    | true =>
      simp only [↓reduceIte, set_held_eq hc r hl, bind_ok, true_and]
      exact Stable.putHeld (shaped_stable w) hc _ _ _
  · have hl : ¬i < 4#usize := Nat.not_lt.2 hi
    simp only [waits.registrations.clear_loop.body, waits_sources_eq, hl, ↓reduceIte]

theorem clear_eq (a : Std.Array Bool 4#usize) : waits.registrations.clear w wc r a =
    ok (clear (copies w) wc r a (List.range 4)) :=
  clear_loop_eq h r a 0#usize

end Writes

end Krepi.Proofs.Waits.Refinement.CodeLemmas
