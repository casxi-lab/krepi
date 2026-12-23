module

public import Krepi.Proofs.Capabilities.Refinement.PlaceSpecLemmas
public import Krepi.Proofs.Capabilities.ReserveLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Objects.TableLemmas
import Krepi.Proofs.Capabilities.CapTableLemmas
import Krepi.Proofs.Capabilities.CapFrameLemmas
import Krepi.Proofs.Capabilities.PlaceChildLemmas
import Krepi.Proofs.Capabilities.PlaceHoldsLemmas
import Krepi.Proofs.Capabilities.CloseLemmas
import Krepi.Proofs.Capabilities.DeriveLemmas

/-!
# Capabilities: the plan of a filling

`install`, `derive`, `copy` and `reserve` make their checks and then fill an
entry. The checks alone give the plan of the filling, the capability of the
new entry and its parent (`installPlan`, `derivePlan`, `copyPlan`), or an
error that `object` does not carry (`installPlan_error` and the like), and each
entry is the filling of its plan (`state_install_eq`, `state_derive_eq`,
`state_copy_eq`, `state_reserve_eq`). A plan has the premises of a filling and
its write set is that of the filling (`installPlan_placing`,
`derivePlan_placing`, `copyPlan_placing`). The count of an object is at most
$2^{48}$, so that one more fits 64 bits (`count_le`).
-/

@[expose] public section

open Krepi.Spec.Capabilities
open Krepi.Spec.Objects (Kind ObjectRef ObjectTable ObjectError Pool)
open Krepi.Proofs.Capabilities.CapTableLemmas
open Krepi.Proofs.Capabilities.PlaceLinkLemmas (prevOf firstOf)
open Krepi.Proofs.Capabilities.ReserveLemmas (reservedState)

namespace Krepi.Proofs.Capabilities.Refinement

variable {s : State} {process caller holder sender receiver : ObjectRef} {i si req : Nat}
  {c : Capability} {P : EntryRef} {se : Entry} {hd source rights slot badge record : UInt64}
  {st : EntryState} {rb : UInt8} {b : UInt64} {k : Kind} {r : ObjectRef}

/-! ## The plans -/

/-- The plan of a child of the entry `se` in slot `si` of the caller's table, in slot `i` of the
table of `holder`: the last checks and the capability. -/
def childPlan (s : State) (caller : ObjectRef) (si : Nat) (se : Entry) (holder : ObjectRef)
    (i : Nat) (st : EntryState) (rb : UInt8) (b : UInt64) :
    Except CapabilityError (Capability × EntryRef) :=
  match s.checkTarget holder i with
  | .error x => .error x
  | .ok _ =>
    if MAX_DEPTH ≤ (se.path.filter s.live).length then .error .depthExceeded
    else .ok (⟨st, se.kind, rb, se.object, b,
      refAt caller si se.generation :: se.path.filter s.live⟩, refAt caller si se.generation)

/-- The plan of `derive`, with the caller as the holder, and with the badge 0 of `reserve`. -/
def derivePlan (s : State) (caller : ObjectRef) (source rights : UInt64) (holder : ObjectRef)
    (slot badge : UInt64) (st : EntryState) : Except CapabilityError (Capability × EntryRef) :=
  if !Rights.wellFormed rights.toNat then .error .invalidRights
  else if s.slots ≤ slot.toNat then .error .invalidSlot
  else match s.resolveHandle caller source (.source rights.toNat) with
    | .error x => .error x
    | .ok (si, se) =>
      if badge != 0 &&
          !(se.kind == .endpoint && se.badge == 0 && Rights.holds rights.toNat SEND) then
        .error .invalidBadge
      else childPlan s caller si se holder slot.toNat st (UInt8.ofNat rights.toNat)
        (if badge == 0 then se.badge else badge)

/-- The plan of `copy`. -/
def copyPlan (s : State) (caller : ObjectRef) (source slot : UInt64) :
    Except CapabilityError (Capability × EntryRef) :=
  if s.slots ≤ slot.toNat then .error .invalidSlot
  else match s.resolveHandle caller source (.source 0) with
    | .error x => .error x
    | .ok (si, se) => childPlan s caller si se caller slot.toNat .usable se.rights se.badge

/-- The plan of `install`: a root entry. -/
def installPlan (s : State) (process : ObjectRef) (slot : UInt64) (k : Kind) (r : ObjectRef)
    (rights record : UInt64) : Except CapabilityError (Capability × EntryRef) :=
  if !(rights != 0 && Rights.holds (kindRights k) rights.toNat) then .error .invalidRights
  else if s.slots ≤ slot.toNat then .error .invalidSlot
  else match s.objects.resolve r (objectKind k) with
    | .error e => .error (.ofObject e)
    | .ok _ =>
      if k != .reply && record != 0 then .error .invalidBadge
      else match s.checkTarget process slot.toNat with
        | .error x => .error x
        | .ok _ => .ok (⟨.usable, k, UInt8.ofNat rights.toNat, r, record, []⟩, .none)

/-! ## The entries by their plans -/

theorem placing_ok_bind {ε α β : Type} (a : α) (f : α → Except ε β) :
    ((Except.ok a : Except ε α) >>= f) = f a := rfl

theorem childPlan_bind {β : Type} {f : EntryRef × List EntryRef → Except CapabilityError β}
    {F : Capability × EntryRef → Except CapabilityError β}
    (h : ∀ src path, f (src, path) = F (⟨st, se.kind, rb, se.object, b, path⟩, src)) :
    (s.checkTarget holder i >>= fun _ => s.newPath caller si se >>= f) =
      (childPlan s caller si se holder i st rb b).bind F := by
  unfold childPlan
  cases s.checkTarget holder i with
  | error x => rfl
  | ok _ =>
    unfold State.newPath State.childPath
    by_cases hd : MAX_DEPTH ≤ (se.path.filter s.live).length
    · have hd' : MAX_DEPTH < (se.path.filter s.live).length + 1 := by omega
      simp only [List.length_cons, hd, hd', ↓reduceIte]; rfl
    · have hd' : ¬ MAX_DEPTH < (se.path.filter s.live).length + 1 := by omega
      simp only [List.length_cons, hd, hd', ↓reduceIte]
      exact h _ _

theorem place_handle {n : Nat} (h : c.state ≠ .reservedMove) :
    (s.place holder i c P >>= fun y => pure (y.1, Handle.make n y.2.generation.toNat)) =
      (filling s holder i c P).map fun y => (y.1, Handle.make n y.2.generation.toNat) := by
  rw [filling_eq_bind]
  simp only [h, ↓reduceIte]
  cases s.place holder i c P <;> rfl

/-- `State.install` is the filling of its plan. -/
theorem state_install_eq : s.install process slot k r rights record =
    (installPlan s process slot k r rights record).bind fun y =>
      (filling s process slot.toNat y.1 y.2).map fun z =>
        (z.1, Handle.make slot.toNat z.2.generation.toNat) := by
  unfold State.install installPlan
  cases rights != 0 && Rights.holds (kindRights k) rights.toNat
  · rfl
  by_cases h2 : s.slots ≤ slot.toNat
  · simp only [h2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl
  simp only [h2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases s.objects.resolve r (objectKind k) with
  | error e => rfl
  | ok _ =>
    cases k != .reply && record != 0
    · cases s.checkTarget process slot.toNat with
      | error x => rfl
      | ok _ => exact place_handle (P := .none) (by simp)
    · rfl

/-- `State.derive` is the filling of its plan. -/
theorem state_derive_eq : s.derive caller source rights slot badge =
    (derivePlan s caller source rights caller slot badge .usable).bind fun y =>
      (filling s caller slot.toNat y.1 y.2).map fun z =>
        (z.1, Handle.make slot.toNat z.2.generation.toNat) := by
  unfold State.derive derivePlan
  cases Rights.wellFormed rights.toNat
  · rfl
  by_cases h2 : s.slots ≤ slot.toNat
  · simp only [h2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl
  simp only [h2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases s.resolveHandle caller source (.source rights.toNat) with
  | error x => rfl
  | ok y =>
    obtain ⟨si, se⟩ := y
    simp only [placing_ok_bind]
    cases badge != 0 && !(se.kind == .endpoint && se.badge == 0 && Rights.holds rights.toNat SEND)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact childPlan_bind fun _ _ => place_handle (by simp)
    · rfl

/-- `State.copy` is the filling of its plan. -/
theorem state_copy_eq : s.copy caller source slot =
    (copyPlan s caller source slot).bind fun y =>
      (filling s caller slot.toNat y.1 y.2).map fun z =>
        (z.1, Handle.make slot.toNat z.2.generation.toNat) := by
  unfold State.copy copyPlan
  by_cases h2 : s.slots ≤ slot.toNat
  · simp only [h2, ↓reduceIte]; rfl
  simp only [h2, ↓reduceIte]
  cases s.resolveHandle caller source (.source 0) with
  | error x => rfl
  | ok y => exact childPlan_bind fun _ _ => place_handle (by simp)

/-- `State.reserve` is the filling of the plan of `derive` with the badge 0. -/
theorem state_reserve_eq {mode : TransferMode} :
    s.reserve sender source rights mode receiver slot =
      (derivePlan s sender source rights receiver slot 0 (reservedState mode)).bind fun y =>
        filling s receiver slot.toNat y.1 y.2 := by
  unfold State.reserve derivePlan
  cases Rights.wellFormed rights.toNat
  · rfl
  by_cases h2 : s.slots ≤ slot.toNat
  · simp only [h2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl
  simp only [h2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases s.resolveHandle sender source (.source rights.toNat) with
  | error x => rfl
  | ok y =>
    simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
    cases mode <;> exact childPlan_bind fun _ _ => filling_eq_bind.symm

/-! ## The source -/

/-- The previous sibling of a new child of the source, as the code reads it. -/
theorem source_prevOf (hw : s.WellFormed)
    (hs : s.resolveHandle caller hd (.source req) = .ok (si, se)) :
    prevOf s (refAt caller si se.generation) = s.liveOr se.lastChild := by
  obtain ⟨-, hl, he, -⟩ := DeriveLemmas.source_ok hw hs
  rw [PlaceHoldsLemmas.prevOf_live hl, PlaceChildLemmas.lastOf, he]; rfl

/-- Whether the source has a child already, as the code reads it. -/
theorem source_firstOf (hw : s.WellFormed)
    (hs : s.resolveHandle caller hd (.source req) = .ok (si, se)) :
    firstOf s (refAt caller si se.generation) = s.live se.firstChild := by
  obtain ⟨-, hl, he, -⟩ := DeriveLemmas.source_ok hw hs
  rw [PlaceHoldsLemmas.firstOf_live hl, he]

/-- What the code reads of a live link is none exactly when the link is not live. -/
theorem liveOr_isNone (s : State) (y : EntryRef) : (s.liveOr y).isNone = !s.live y := by
  unfold State.liveOr
  cases h : s.live y
  · rfl
  · exact (live_iff.1 h).1

/-- The caller of a handle that resolves is live where the epochs match, but for its pool number. -/
theorem occupied_of_resolve {ch : Checks} (he : s.EpochsMatch)
    (hs : s.resolveHandle caller hd ch = .ok (si, se)) : Occupied s caller := by
  obtain ⟨-, -, hen, hep, hu, -⟩ := CloseLemmas.resolveHandle_ok hs
  have h1 := he _ (mk_mem_cells.2 hen)
  unfold State.epochOk at h1
  split at h1
  · rename_i sl hsl
    have hf : se.filled = true := by unfold Entry.filled; rw [hu]
    simp only [hf, hep, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h1
    exact ⟨sl, hsl, h1.2⟩
  · cases h1

/-- A source for some rights is a source for none, from which the write sets are computed. -/
theorem resolve_source_zero (hs : s.resolveHandle caller hd (.source req) = .ok (si, se)) :
    s.resolveHandle caller hd (.source 0) = .ok (si, se) := by
  obtain ⟨hi, -, hen, hep, -, -, hr, -⟩ := CloseLemmas.resolveHandle_ok hs
  have hv : s.view caller (Handle.slot hd) = se := by
    rw [← hi]; unfold State.view; rw [hen]; simp only [hep, beq_self_eq_true, ↓reduceIte]
  have h0 : Rights.holds se.rights.toNat (GRANT ||| 0) = true := by
    simp only [Checks.source, Nat.or_comm GRANT] at hr
    exact DeriveLemmas.holds_lor hr
  simp only [Checks.source] at hr hs ⊢
  unfold State.resolveHandle at hs ⊢
  simp only [hv, hr, h0] at hs ⊢
  exact hs

/-! ## A plan has the premises of a filling -/

theorem childPlan_placing (hw : s.WellFormed) (he : s.EpochsMatch)
    (hs : s.resolveHandle caller hd (.source req) = .ok (si, se))
    (ho : holder = caller ∨ s.alive holder)
    (hst : st = .usable ∨ st = .reservedCopy ∨ st = .reservedMove)
    (h : childPlan s caller si se holder i st rb b = .ok (c, P)) :
    Placing s holder i c P ∧
      s.placeKeys holder i c P = s.placeKeys holder i ⟨.usable, se.kind, 0, se.object, 0, []⟩
        (refAt caller si se.generation) := by
  obtain ⟨-, hl, -, -, -, hres, -⟩ := DeriveLemmas.source_ok hw hs
  unfold childPlan at h
  split at h
  · cases h
  · rename_i ht
    split at h
    · cases h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨⟨hw, ht, hst, hres, Or.inr ⟨hl, he, ?_⟩⟩, rfl⟩
      rcases ho with rfl | ho
      · exact occupied_of_resolve he hs
      · exact PlaceLemmas.alive_slot ho

theorem reserveKeys_of_source (hs : s.resolveHandle caller source (.source req) = .ok (si, se)) :
    s.reserveKeys caller source holder slot = s.placeKeys holder slot.toNat
      ⟨.usable, se.kind, 0, se.object, 0, []⟩ (refAt caller si se.generation) := by
  unfold State.reserveKeys State.childOf
  rw [resolve_source_zero hs]

/-- A plan of `derive` or `reserve`: the premises of its filling, and the keys of its write set;
those of `derive` are the ones of `reserve` with the caller as the receiver. -/
theorem derivePlan_placing (hw : s.WellFormed) (he : s.EpochsMatch)
    (ho : holder = caller ∨ s.alive holder)
    (hst : st = .usable ∨ st = .reservedCopy ∨ st = .reservedMove)
    (h : derivePlan s caller source rights holder slot badge st = .ok (c, P)) :
    Placing s holder slot.toNat c P ∧
      s.reserveKeys caller source holder slot = s.placeKeys holder slot.toNat c P := by
  unfold derivePlan at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  rename_i hs
  split at h
  · cases h
  obtain ⟨h1, h2⟩ := childPlan_placing hw he hs ho hst h
  exact ⟨h1, (reserveKeys_of_source hs).trans h2.symm⟩

theorem deriveKeys_eq : s.deriveKeys caller source slot = s.reserveKeys caller source caller slot :=
  rfl

theorem copyPlan_placing (hw : s.WellFormed) (he : s.EpochsMatch)
    (h : copyPlan s caller source slot = .ok (c, P)) :
    Placing s caller slot.toNat c P ∧
      s.deriveKeys caller source slot = s.placeKeys caller slot.toNat c P := by
  unfold copyPlan at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i hs
  obtain ⟨h1, h2⟩ := childPlan_placing hw he hs (Or.inl rfl) (Or.inl rfl) h
  exact ⟨h1, (reserveKeys_of_source hs).trans h2.symm⟩

theorem installPlan_placing (hw : s.WellFormed)
    (h : installPlan s process slot k r rights record = .ok (c, P)) :
    Placing s process slot.toNat c P ∧ P = .none ∧
      State.installKeys process slot k r = s.placeKeys process slot.toNat c P := by
  unfold installPlan at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  rename_i sl hres
  split at h
  · cases h
  split at h
  · cases h
  rename_i ht
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨⟨hw, ht, Or.inl rfl, ⟨sl, hres⟩, Or.inl rfl⟩, rfl, rfl⟩

/-! ## The errors of the checks

`object` carries the errors of the write phase alone, so a refused call is told from a call whose
charge fails. -/

theorem ite_throw_ne {α β : Type} {p : Prop} [Decidable p] {e x : CapabilityError}
    {f : α → Except CapabilityError β} {y : Except CapabilityError β} (he : e ≠ x)
    (h : y ≠ .error x) : (if p then (throw e >>= f) else y) ≠ .error x := by
  split
  · intro h0; cases h0; exact he rfl
  · exact h

theorem resolveHandle_error {ch : Checks} (o : ObjectError) :
    s.resolveHandle caller hd ch ≠ .error (.object o) := by
  unfold State.resolveHandle
  extract_lets _ _ _ _ _ j4 j3 _ _ _
  have h4 : j4 () ≠ .error (.object o) :=
    ite_throw_ne nofun (ite_throw_ne nofun (ite_throw_ne nofun fun h => by cases h))
  refine ite_throw_ne nofun (ite_throw_ne nofun (ite_throw_ne nofun (ite_throw_ne nofun ?_)))
  simp only [j3]
  split
  · split
    · exact h4
    · intro h; cases h
  · exact h4

theorem checkTarget_error (o : ObjectError) : s.checkTarget holder i ≠ .error (.object o) := by
  simp only [State.checkTarget]
  split
  · nofun
  · split <;> nofun

theorem childPlan_error (o : ObjectError) :
    childPlan s caller si se holder i st rb b ≠ .error (.object o) := by
  unfold childPlan
  split
  · rename_i h; rintro ⟨⟩; exact checkTarget_error o h
  · split <;> nofun

theorem derivePlan_error (o : ObjectError) :
    derivePlan s caller source rights holder slot badge st ≠ .error (.object o) := by
  unfold derivePlan
  repeat' split
  any_goals (intro h; cases h; done)
  · rename_i h; rintro ⟨⟩; exact resolveHandle_error o h
  all_goals exact childPlan_error o

theorem copyPlan_error (o : ObjectError) :
    copyPlan s caller source slot ≠ .error (.object o) := by
  unfold copyPlan
  repeat' split
  any_goals (intro h; cases h; done)
  · rename_i h; rintro ⟨⟩; exact resolveHandle_error o h
  · exact childPlan_error o

theorem installPlan_error (o : ObjectError) :
    installPlan s process slot k r rights record ≠ .error (.object o) := by
  unfold installPlan
  repeat' split
  any_goals (intro h; cases h; done)
  · rename_i e h
    unfold ObjectTable.resolve at h
    repeat' split at h
    all_goals cases h
    all_goals simp [CapabilityError.ofObject]
  · rename_i h; rintro ⟨⟩; exact checkTarget_error o h

/-! ## The count of an object -/

theorem placing_sum_le {l : List (List Entry)} {f : List Entry → Nat} {n : Nat}
    (h : ∀ t ∈ l, f t ≤ n) : (l.map f).sum ≤ l.length * n := by
  induction l with
  | nil => simp
  | cons t l ih =>
    have h1 := h t List.mem_cons_self
    have h2 := ih fun u hu => h u (List.mem_cons_of_mem _ hu)
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-- A count is at most the entries of all tables, so one more fits 64 bits. -/
theorem count_le (hw : s.WellFormed) (hc : s.Counted) (q : Pool) (j : Nat) :
    s.countAt q j ≤ 2 ^ 48 := by
  by_cases hj : j < s.objects.capacity q
  · rw [hc q (Krepi.Proofs.Objects.mem_pool_all q) j hj, holders_eq]
    refine Nat.le_trans (placing_sum_le (n := 2 ^ 16) fun t ht => ?_) ?_
    · exact Nat.le_trans List.countP_le_length (Nat.le_trans (Nat.le_of_eq (hw.2.2.1 t ht)) hw.1)
    · have := tables_length_lt hw
      omega
  · have hl := hw.2.2.2.1 q (Krepi.Proofs.Objects.mem_pool_all q)
    unfold State.countAt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    exact Nat.zero_le _

end Krepi.Proofs.Capabilities.Refinement
