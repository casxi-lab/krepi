module

public import Krepi.SpecProperties.Capabilities.Invariants
public import Krepi.Proofs.Capabilities.PlaceLinkLemmas
public import Krepi.Proofs.Capabilities.RemoveLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Objects.TableLemmas
import Krepi.Proofs.Capabilities.CapTableLemmas
import Krepi.Proofs.Capabilities.CapFrameLemmas
import Krepi.Proofs.Capabilities.CapFillLemmas
import Krepi.Proofs.Capabilities.PlaceChildLemmas

/-!
# Capabilities: the filling of an entry, write by write

`State.place` in the order of the writes of the code, on the specification
alone:

- `filling`, `State.place` with the reservation of a move, is the charge
  first and then the writes `putNext`, `putLast`, `putFirst` and `putMoving`,
  each an update of one field, and the count last (`filling_writes`); its only
  error is that of the charge (`filling_error`);
- on the premises of a filling (`Placing`) each update is at a reference that
  is none or live in the state to which it is applied (`Placing.steps`);
- its write set is the five items that the code stages, the process slot of
  the table for a parent or a sibling that is none (`Placing.mem_placeKeys`).

The premises of the entries give those of a filling in `PlanSpecLemmas`.
-/

@[expose] public section

open Krepi.Spec.Capabilities
open Krepi.Spec.Objects (Kind ObjectRef ObjectTable Pool QuotaRecord ObjectError)
open Krepi.Proofs.Capabilities.CapTableLemmas Krepi.Proofs.Capabilities.CapFrameLemmas
open Krepi.Proofs.Capabilities.PlaceLemmas (placed)
open Krepi.Proofs.Capabilities.PlaceLinkLemmas (prevOf firstOf linkParent linked)
open Krepi.Proofs.Capabilities.PlaceChildLemmas (not_live_of_isNone)
open Krepi.Proofs.Capabilities.RemoveLemmas (Keep)

namespace Krepi.Proofs.Capabilities.Refinement

variable {s u : State} {proc : ObjectRef} {i : Nat} {c : Capability} {P : EntryRef}
  {x : CapabilityError}

/-! ## The writes -/

/-- The reference of the new entry of slot `i` of the table of `proc`. -/
abbrev placeRef (s : State) (proc : ObjectRef) (i : Nat) : EntryRef :=
  refAt proc i (s.view proc i).generation

/-- The new entry, the last child of `P`. -/
abbrev placeEntry (s : State) (proc : ObjectRef) (i : Nat) (c : Capability) (P : EntryRef) :
    Entry :=
  placed s proc i c (prevOf s P)

/-- The entry `e` in slot `i` of table `p`, and `R` the next sibling of its previous one. -/
def putNext (u : State) (p i : Nat) (e : Entry) (R : EntryRef) : State :=
  (u.setEntry p i e).update e.previous ({ · with next := R })

/-- Then `R` the last child of `P`. -/
def putLast (u : State) (p i : Nat) (e : Entry) (R P : EntryRef) : State :=
  (putNext u p i e R).update P ({ · with lastChild := R })

/-- Then `R` the first child of `P`, unless `P` has one already. -/
def putFirst (u : State) (p i : Nat) (e : Entry) (R P : EntryRef) (sibling : Bool) : State :=
  if sibling then putLast u p i e R P
  else (putLast u p i e R P).update P ({ · with firstChild := R })

/-- Then `R` the reservation of `P`, for a move. -/
def putMoving (u : State) (p i : Nat) (e : Entry) (R P : EntryRef) (sibling move : Bool) : State :=
  if move then (putFirst u p i e R P sibling).update P ({ · with moving := R })
  else putFirst u p i e R P sibling

/-- `State.place`, and for a reservation of a move also the `moving` of the source. -/
def filling (s : State) (proc : ObjectRef) (i : Nat) (c : Capability) (P : EntryRef) :
    Except CapabilityError (State × EntryRef) :=
  (s.place proc i c P).map fun y =>
    if c.state = .reservedMove then (y.1.update P ({ · with moving := y.2 }), y.2) else y

theorem filling_eq_bind : filling s proc i c P =
    (s.place proc i c P >>= fun y => pure
      (if c.state = .reservedMove then (y.1.update P ({ · with moving := y.2 }), y.2) else y)) := by
  unfold filling
  cases s.place proc i c P <;> rfl

theorem placing_setEntry_twice (s : State) (p i : Nat) (a b : Entry) :
    (s.setEntry p i a).setEntry p i b = s.setEntry p i b := by
  have h := getD_setEntry s p i a p
  simp only [State.setEntry, ↓reduceIte] at h ⊢
  rw [h]
  simp only [List.set_set]

/-- Two updates of one reference, the first of which keeps it live, are one. -/
theorem placing_update_twice (s : State) (q : EntryRef) {f : Entry → Entry} (g : Entry → Entry)
    (hf : ∀ y, Keep y (f y)) : (s.update q f).update q g = s.update q fun y => g (f y) := by
  cases hq : s.live q
  · rw [update_of_not_live f hq, update_of_not_live g hq, update_of_not_live _ hq]
  · obtain ⟨e, hd, hu⟩ := update_of_live f hq
    have hl : (s.update q f).live q = true := by rw [RemoveLemmas.live_upd hf]; exact hq
    obtain ⟨e', hd', hu'⟩ := update_of_live g hl
    obtain ⟨e'', hd'', hu''⟩ := update_of_live (fun y => g (f y)) hq
    rw [hd] at hd''; cases hd''
    rw [hu, deref?_eq, entry?_setEntry_self _ (by rw [← deref?_eq, hd]; rfl)] at hd'
    cases hd'
    rw [hu', hu, hu'', placing_setEntry_twice]

theorem putFirst_eq (u : State) (p i : Nat) (e : Entry) (R P : EntryRef) (b : Bool) :
    putFirst u p i e R P b = (putNext u p i e R).update P (linkParent R b) := by
  unfold putFirst putLast
  cases b
  · rw [ite_eq_right Bool.false_ne_true]
    exact placing_update_twice (f := ({ · with lastChild := R })) _ _ ({ · with firstChild := R })
      fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rfl

theorem putFirst_objects (u : State) (p i : Nat) (e : Entry) (R P : EntryRef) (b : Bool) :
    (putFirst u p i e R P b).objects = u.objects := by
  rw [putFirst_eq, update_objects, putNext, update_objects, setEntry_objects]

theorem putFirst_counts (u : State) (p i : Nat) (e : Entry) (R P : EntryRef) (b : Bool) :
    (putFirst u p i e R P b).counts = u.counts := by
  rw [putFirst_eq, update_counts, putNext, update_counts, setEntry_counts]

/-- Up to the count, a filling changes no count: the count that the code reads is that of before. -/
theorem putMoving_counts (u : State) (p i : Nat) (e : Entry) (R P : EntryRef) (b m : Bool) :
    (putMoving u p i e R P b m).counts = u.counts := by
  cases m
  · exact putFirst_counts ..
  · exact (update_counts ..).trans (putFirst_counts ..)

theorem putFirst_tables (h : u.tables = s.tables) (p i : Nat) (e : Entry) (R P : EntryRef)
    (b : Bool) : (putFirst u p i e R P b).tables = (putFirst s p i e R P b).tables := by
  rw [putFirst_eq, putFirst_eq]
  refine PlaceLinkLemmas.update_tables_congr (PlaceLinkLemmas.update_tables_congr ?_ _ _) _ _
  simp only [State.setEntry, h]

theorem putFirst_linked {b : Bool} (hb : P.isNone = true ∨ b = firstOf s P) :
    putFirst s proc.slot.toNat i (placeEntry s proc i c P) (placeRef s proc i) P b =
      linked s proc i c P := by
  rw [putFirst_eq]
  rcases hb with h | rfl
  · unfold linked
    rw [update_of_not_live _ (not_live_of_isNone h), update_of_not_live _ (not_live_of_isNone h)]
    rfl
  · rfl

/-- The count and the link of one entry commute. -/
theorem addCount_update (t : State) (o : ObjectRef) (k : Kind) (q : EntryRef) (f : Entry → Entry) :
    (t.addCount o k).update q f = (t.update q f).addCount o k :=
  PlaceLinkLemmas.state_ext (by simp)
    ((PlaceLinkLemmas.update_tables_congr (addCount_tables ..) q f).trans (addCount_tables ..).symm)
    ((update_counts ..).trans
      (PlaceLinkLemmas.addCount_counts_congr (update_counts t q f) o k).symm)

/-- A record entry on a state with the object table of another. -/
theorem withRecord_objects {t : State} (h : t.objects = s.objects) (p : Nat)
    (f : QuotaRecord → Except ObjectError QuotaRecord) :
    t.withRecord p f = (s.withRecord p f).map fun u => { t with objects := u.objects } := by
  unfold State.withRecord
  rw [h]
  cases s.objects.slot? .process p with
  | none => rfl
  | some sl => cases hf : f sl.record <;> simp only [hf] <;> rfl

/-- `State.place` in the order of the code: the charge, the new entry and its links, the count.
`b` is whether the parent has a child already; for the parent none it may be anything. -/
theorem place_writes {b : Bool} (hb : P.isNone = true ∨ b = firstOf s P) :
    s.place proc i c P = (s.charge proc.slot.toNat).map fun u =>
      ((putFirst u proc.slot.toNat i (placeEntry s proc i c P) (placeRef s proc i) P b).addCount
        c.object c.kind, placeRef s proc i) := by
  have h0 : s.place proc i c P =
      (((linked s proc i c P).addCount c.object c.kind).charge proc.slot.toNat >>= fun u =>
        pure (u, placeRef s proc i)) := rfl
  rw [h0, State.charge, State.charge, withRecord_objects (s := s) (by simp)]
  cases h : s.withRecord proc.slot.toNat (·.charge .capabilitySlots 1 .ordinary) with
  | error x => rfl
  | ok u =>
    obtain ⟨-, ht, hc⟩ := sameSlots_withRecord h
    refine congrArg (fun t => Except.ok (t, placeRef s proc i)) (PlaceLinkLemmas.state_ext ?_ ?_ ?_)
    · rw [addCount_objects, putFirst_objects]
    · rw [addCount_tables, addCount_tables, putFirst_tables ht, putFirst_linked hb]
    · refine PlaceLinkLemmas.addCount_counts_congr ?_ _ _
      rw [putFirst_counts, PlaceLinkLemmas.linked_counts, hc]

/-- A filling in the order of the code: the charge, the new entry and its links, the reservation
of a move and the count. -/
theorem filling_writes {b : Bool} (hb : P.isNone = true ∨ b = firstOf s P) :
    filling s proc i c P = (s.charge proc.slot.toNat).map fun u =>
      ((putMoving u proc.slot.toNat i (placeEntry s proc i c P) (placeRef s proc i) P b
        (decide (c.state = .reservedMove))).addCount c.object c.kind, placeRef s proc i) := by
  rw [filling, place_writes hb]
  cases s.charge proc.slot.toNat with
  | error x => rfl
  | ok u =>
    by_cases hm : c.state = .reservedMove
    · simp only [Except.map, putMoving, hm, decide_true, ↓reduceIte, addCount_update]
    · simp only [Except.map, putMoving, hm, decide_false, ↓reduceIte, Bool.false_eq_true]

/-- The error of a charge: over the limit, or no slot, as for a copy that a buffer does not hold. -/
theorem charge_error {p : Nat} (h : s.charge p = .error x) :
    x = .object .quotaExceeded ∨ s.objects.slot? .process p = none ∧ x = .object .invalidState := by
  unfold State.charge State.withRecord at h
  split at h
  · rename_i sl _
    by_cases hq : (sl.record.get .capabilitySlots).ordinary.toNat + (1 : UInt64).toNat ≤
      (sl.record.get .capabilitySlots).limit.toNat
    · simp only [QuotaRecord.charge, QuotaRecord.check, hq, ↓reduceIte] at h
      cases h
    · simp only [QuotaRecord.charge, QuotaRecord.check, hq, ↓reduceIte] at h
      cases h
      exact Or.inl rfl
  · rename_i hn
    cases h
    exact Or.inr ⟨hn, rfl⟩

/-- The only error of a filling is that of the charge, an error that `object` carries. -/
theorem filling_error (h : filling s proc i c P = .error x) :
    s.charge proc.slot.toNat = .error x ∧ ∃ o, x = .object o := by
  rw [filling_writes (Or.inr rfl)] at h
  cases hc : s.charge proc.slot.toNat with
  | error y =>
    rw [hc] at h
    cases h
    exact ⟨rfl, (charge_error hc).elim (⟨_, ·⟩) (⟨_, ·.2⟩)⟩
  | ok u => rw [hc] at h; cases h

/-! ## The premises of a filling -/

/-- The process slot of `proc` holds a process at its generation. `State.alive` asks for the
pool number of `proc` as well, which no entry reads. -/
def Occupied (s : State) (proc : ObjectRef) : Prop :=
  ∃ sl, s.objects.slot? .process proc.slot.toNat = some sl ∧ sl.liveAt proc.generation = true

/-- What the filling of slot `i` of the table of `proc` with `c` below `P` takes once its checks
have passed: the target empty, a filled state, an object that resolves, and a parent that is none,
or live where the epochs match. -/
structure Placing (s : State) (proc : ObjectRef) (i : Nat) (c : Capability) (P : EntryRef) :
    Prop where
  wf : s.WellFormed
  target : s.checkTarget proc i = .ok ()
  state : c.state = .usable ∨ c.state = .reservedCopy ∨ c.state = .reservedMove
  object : ∃ sl, s.objects.resolve c.object (objectKind c.kind) = .ok sl
  parent : P.isNone = true ∨ s.live P = true ∧ s.EpochsMatch ∧ Occupied s proc

/-- The place of the new entry holds an entry, and each update of a filling of `u` is at a
reference that is none or live in the state to which it is applied. -/
structure PlaceSteps (u : State) (p i : Nat) (e : Entry) (R P : EntryRef) (b : Bool) : Prop where
  entry : ∃ e₀, u.entry? p i = some e₀
  next : e.previous.isNone = true ∨ (u.setEntry p i e).live e.previous = true
  last : P.isNone = true ∨ (putNext u p i e R).live P = true
  first : P.isNone = true ∨ (putLast u p i e R P).live P = true
  moving : P.isNone = true ∨ (putFirst u p i e R P b).live P = true

theorem prevOf_cases (s : State) (P : EntryRef) :
    (prevOf s P).isNone = true ∨ s.live P = true ∧ s.live (prevOf s P) = true := by
  unfold prevOf
  split
  · split
    · rename_i h
      rw [Bool.and_eq_true] at h
      exact Or.inr h
    · exact Or.inl rfl
  · exact Or.inl rfl

namespace Placing

/-- The target slot holds an entry: the view of a slot beyond the tables is retired. -/
theorem entry (h : Placing s proc i c P) : ∃ e₀, s.entry? proc.slot.toNat i = some e₀ := by
  have h1 := (PlaceLemmas.checkTarget_ok h.target).2
  cases he : s.entry? proc.slot.toNat i with
  | some e₀ => exact ⟨e₀, rfl⟩
  | none => unfold State.view at h1; rw [he] at h1; exact absurd rfl h1

theorem lt (h : Placing s proc i c P) : i < s.slots := (entry?_lt h.wf h.entry.choose_spec).2

/-- The new reference names the target slot. -/
theorem key_ref (h : Placing s proc i c P) : (placeRef s proc i).key = .entry proc.slot.toNat i :=
  congrArg _ (toNat_ofNat16 (Nat.lt_of_lt_of_le h.lt h.wf.1))

theorem fill (h : Placing s proc i c P) (hP : s.live P = true) (prev : EntryRef) :
    CapFillLemmas.Fill s proc.slot.toNat i (placed s proc i c prev) (placeRef s proc i) := by
  rcases h.parent with h0 | ⟨-, he, sl, hsl, hlv⟩
  · rw [not_live_of_isNone h0] at hP; cases hP
  · have ha : s.alive { proc with pool := s.objects.first } := by
      refine ⟨sl, ?_⟩
      unfold ObjectTable.resolve
      simp [Kind.pool?, ObjectTable.numberNat, Pool.offset, hsl, hlv]
    exact PlaceLemmas.placeFill h.wf he ha h.lt h.target h.state prev

/-- The place of the new entry is that of no live reference. -/
theorem apart (h : Placing s proc i c P) (hP : s.live P = true) {y : EntryRef}
    (hy : s.live y = true) : ¬ (y.process.toNat = proc.slot.toNat ∧ y.slot.toNat = i) := by
  intro hn
  rw [(h.fill hP .none).not_live_X hn] at hy; cases hy

theorem live_put (h : Placing s proc i c P) (hu : u.tables = s.tables) (hP : s.live P = true)
    (prev : EntryRef) {y : EntryRef} (hy : s.live y = true) :
    (u.setEntry proc.slot.toNat i (placed s proc i c prev)).live y = true := by
  have hf := h.fill hP prev
  rw [live_of_tables (s := s.setEntry proc.slot.toNat i (placed s proc i c prev))
    (by simp only [State.setEntry, hu]), hf.live_ne (hf.ne_R_of_live hy)]
  exact hy

/-- The updates of a filling, from a state `u` with the tables of `s`, as the charge leaves it. -/
theorem steps (h : Placing s proc i c P) (hu : u.tables = s.tables) (b : Bool) :
    PlaceSteps u proc.slot.toNat i (placeEntry s proc i c P) (placeRef s proc i) P b := by
  obtain ⟨e₀, he₀⟩ := h.entry
  have he : ∃ e₀, u.entry? proc.slot.toNat i = some e₀ := ⟨e₀, by rw [entry?_of_tables hu, he₀]⟩
  cases hP : s.live P
  · have h0 : P.isNone = true := h.parent.resolve_right fun h' => by rw [hP] at h'; cases h'.1
    have h1 := (prevOf_cases s P).resolve_right fun h' => by rw [hP] at h'; cases h'.1
    exact ⟨he, Or.inl h1, Or.inl h0, Or.inl h0, Or.inl h0⟩
  · have h1 : (putNext u proc.slot.toNat i (placeEntry s proc i c P) (placeRef s proc i)).live P =
        true := by
      rw [putNext, RemoveLemmas.live_upd_next]; exact h.live_put hu hP _ hP
    have h2 : (putLast u proc.slot.toNat i (placeEntry s proc i c P) (placeRef s proc i) P).live P =
        true := by
      rw [putLast, RemoveLemmas.live_upd_lastChild]; exact h1
    refine ⟨he, (prevOf_cases s P).imp_right fun h' => h.live_put hu hP _ h'.2, Or.inr h1,
      Or.inr h2, Or.inr ?_⟩
    unfold putFirst
    split
    · exact h2
    · rw [RemoveLemmas.live_upd_firstChild]; exact h2

end Placing

/-! ## The write set -/

/-- The key of a reference, or `k` for none. -/
def placeKeyOr (r : EntryRef) (k : Key) : Key := if r.isNone then k else r.key

/-- The five items that the code stages for a filling, in its order. -/
def placeItems (s : State) (proc : ObjectRef) (i : Nat) (c : Capability) (P : EntryRef) (q : Pool) :
    List Key :=
  [(placeRef s proc i).key, placeKeyOr P (.record proc.slot.toNat),
    placeKeyOr (prevOf s P) (.record proc.slot.toNat), .object q c.object.slot.toNat,
    .record proc.slot.toNat]

theorem Placing.mem_placeKeys (h : Placing s proc i c P) {q : Pool}
    (hq : (objectKind c.kind).pool? = some q) (k : Key) :
    k ∈ s.placeKeys proc i c P ↔ k ∈ placeItems s proc i c P q := by
  have hor {r : EntryRef} (hr : s.live r = true) (k : Key) : placeKeyOr r k = r.key := by
    rw [placeKeyOr, (live_iff.1 hr).1]; rfl
  have hnone {r : EntryRef} (hr : r.isNone = true) (k : Key) : placeKeyOr r k = k := by
    rw [placeKeyOr, hr]; rfl
  unfold placeItems State.placeKeys objectKey
  rw [h.key_ref, hq]
  cases hP : s.live P
  · have h0 : P.isNone = true := h.parent.resolve_right fun h' => by rw [hP] at h'; cases h'.1
    have h1 := (prevOf_cases s P).resolve_right fun h' => by rw [hP] at h'; cases h'.1
    rw [hnone h0, hnone h1]
    simp only [Bool.false_eq_true, ↓reduceIte, List.filter, hP, not_live_none, List.map_nil,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
    grind
  · obtain ⟨e, hd, -⟩ := live_cell hP
    have hprev : prevOf s P = if s.live e.lastChild then e.lastChild else .none := by
      unfold prevOf; rw [hd]; simp only [hP, Bool.true_and]
    rw [hor hP, hprev, hd]
    cases hL : s.live e.lastChild
    · rw [ite_eq_right Bool.false_ne_true, hnone rfl]
      simp only [↓reduceIte, Option.map_some, Option.getD_some, List.filter, hP, hL, List.map_cons,
        List.map_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
      grind
    · simp only [↓reduceIte, hor hL, Option.map_some, Option.getD_some, List.filter, hP, hL,
        List.map_cons, List.map_nil, List.cons_append, List.nil_append]

end Krepi.Proofs.Capabilities.Refinement
