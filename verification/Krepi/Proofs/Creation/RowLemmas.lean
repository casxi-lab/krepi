module

public import Krepi.Proofs.Loader.ChecksLemmas
public import Krepi.SpecProperties.Creation.Errors
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Creation.LinkLemmas
import Krepi.Proofs.Objects.TableLemmas

/-!
# Creation: the checks and their rows

Lemmas that match the checks of an entry with the rows of its table
(`Krepi.SpecProperties.Creation.Errors`), one check after the other.

- `Follows r rows P`: the call `r` gives the error of the first row that holds, and a value with
  `P` when none does. `Follows.bind` and `Follows.guard` match a `do` block step by step, and
  `Follows.error_iff` and `Follows.ok_iff` give the two parts of the statement of an entry.
- `Looks r A B C P`: a lookup with its rows at handle resolution, at rights and at object state.
  Two lookups together (`Looks.both`) have the rows of each place one after the other.
- One lemma for each check that the entries share, with what its success gives. A lookup of
  `create` whose process is the caller's shows that the caller is live (`live_of_create`).
- The steps `Segment` and `Commit` of the loading component with their tables (`follows_result`,
  `commitStep_follows`), and the checks of a commit that take their error from the second
  (`raise_follows`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Creation.RowLemmas

open Krepi.Spec
open Krepi.Spec.Creation
open Krepi.Spec.Capabilities (CapabilityError Checks Found Use objectKind refAt)
open Krepi.Spec.BudgetLedger (Class PerClass amountsHeld amountsValid)
open Krepi.Spec.Objects (Item Limits ObjectRef Pool SimpleKind SplitItem)
open Krepi.SpecProperties.Creation

variable {α β : Type} {r : Except Error α} {rows : List (Bool × Error)} {P : α → Prop}
  {Q : β → Prop} {f : α → Except Error β} {b : Bool} {e : Error} {c : Core} {p : ObjectRef}

/-! ## The first row that holds -/

/-- The first row decides when it holds. -/
theorem firstBroken_cons (b : Bool) (e : Error) (l : List (Bool × Error)) :
    firstBroken ((b, e) :: l) = if b then some e else firstBroken l := by
  cases b <;> rfl

/-- The rows of the first table come before those of the second. -/
theorem firstBroken_append (l l' : List (Bool × Error)) :
    firstBroken (l ++ l') = (firstBroken l).or (firstBroken l') := by
  simp [firstBroken, List.find?_append, Option.map_or]

/-- No row holds exactly when the condition of each is false. -/
theorem firstBroken_eq_none_iff {l : List (Bool × Error)} :
    firstBroken l = none ↔ ∀ x ∈ l, x.1 = false := by
  simp [firstBroken]

/-- The error of the first row that holds is that of a row that holds. -/
theorem mem_of_firstBroken {l : List (Bool × Error)} (h : firstBroken l = some e) :
    (true, e) ∈ l := by
  obtain ⟨⟨b, e⟩, hx, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain rfl : b = true := List.find?_some hx
  exact List.mem_of_find?_eq_some hx

/-! ## Checks that follow a table -/

/-- `r` gives the error of the first row that holds, and a value with `P` when none does. -/
def Follows (r : Except Error α) (rows : List (Bool × Error)) (P : α → Prop) : Prop :=
  match r with
  | .error e => firstBroken rows = some e
  | .ok a => firstBroken rows = none ∧ P a

/-- The errors of a call that follows a table are those of the table. -/
theorem Follows.error_iff (h : Follows r rows P) :
    r = .error e ↔ firstBroken rows = some e := by
  cases r with
  | error f => simp [show firstBroken rows = some f from h]
  | ok a => simp [h.1]

/-- A call that follows a table succeeds exactly when no row holds. -/
theorem Follows.ok_iff (h : Follows r rows P) : (∃ a, r = .ok a) ↔ firstBroken rows = none := by
  cases r with
  | error f => simp [show firstBroken rows = some f from h]
  | ok a => simp [h.1]

/-- What a success gives. -/
theorem Follows.of_ok (h : Follows r rows P) {a : α} (hr : r = .ok a) :
    firstBroken rows = none ∧ P a := by
  subst hr; exact h

/-- A success gives what follows from what it gave. -/
theorem Follows.imp {P' : α → Prop} (h : Follows r rows P) (hp : ∀ a, r = .ok a → P a → P' a) :
    Follows r rows P' := by
  cases r with
  | error f => exact h
  | ok a => exact ⟨h.1, hp a rfl h.2⟩

/-- Two tables with the same first row that holds are followed by the same calls. -/
theorem Follows.congr {rows' : List (Bool × Error)} (h : Follows r rows' P)
    (hr : firstBroken rows = firstBroken rows') : Follows r rows P := by
  unfold Follows; rw [hr]; exact h

/-- A value follows the empty table. -/
theorem follows_ok {a : α} (h : P a) : Follows (.ok a) [] P := ⟨rfl, h⟩

/-- A call that cannot fail follows the empty table. -/
theorem follows_total (h : ∃ a, r = .ok a ∧ P a) : Follows r [] P := by
  obtain ⟨a, rfl, h⟩ := h; exact ⟨rfl, h⟩

/-- An error is that of a row that holds, whatever the rows after it are. -/
theorem follows_throw (h : b = true) : Follows (.error e) ((b, e) :: rows) P := by
  subst h; rfl

/-- A row that does not hold. -/
theorem Follows.skip (hb : b = false) (h : Follows r rows P) : Follows r ((b, e) :: rows) P := by
  subst hb; exact h

/-- The rest of a table whose first row does not hold. -/
theorem Follows.tail (h : Follows r ((b, e) :: rows) P) (hb : b = false) : Follows r rows P := by
  subst hb; exact h

/-- The rows of a check, and then those of what follows it. -/
theorem Follows.bind {rows' : List (Bool × Error)} (h : Follows r rows P)
    (hf : ∀ a, r = .ok a → P a → Follows (f a) rows' Q) : Follows (r >>= f) (rows ++ rows') Q := by
  cases r with
  | error e =>
    have h : firstBroken rows = some e := h
    change firstBroken _ = _
    rw [firstBroken_append, h, Option.some_or]
  | ok a => exact (hf a rfl h.2).congr (by rw [firstBroken_append, h.1, Option.none_or])

/-- A check with one row, and then the rows of what follows it. -/
theorem Follows.bind_cons {x : Bool × Error} (h : Follows r [x] P)
    (hf : ∀ a, r = .ok a → P a → Follows (f a) rows Q) : Follows (r >>= f) (x :: rows) Q :=
  h.bind hf

/-- A check and what follows it when that cannot fail. -/
theorem Follows.last (h : Follows r rows P) (hf : ∀ a, r = .ok a → P a → Follows (f a) [] Q) :
    Follows (r >>= f) rows Q :=
  (h.bind hf).congr (by rw [List.append_nil])

/-- A function of the value changes no row. -/
theorem Follows.map {g : α → β} (h : Follows r rows P) (hq : ∀ a, P a → Q (g a)) :
    Follows (r.map g) rows Q := by
  cases r with
  | error f => exact h
  | ok a => exact ⟨h.1, hq a h.2⟩

/-- A condition that ends a `do` block with an error, and its row. -/
theorem Follows.guard {q : Prop} [Decidable q] {k : Unit → Except Error α} (h : q ↔ b = true)
    (hk : ¬ q → Follows (k ()) rows P) :
    Follows (if q then throw e >>= k else k ()) ((b, e) :: rows) P := by
  by_cases hq : q
  · rw [ite_eq_left hq]; exact follows_throw (h.1 hq)
  · rw [ite_eq_right hq]; exact (hk hq).skip (by simpa using mt h.2 hq)

/-- A check that passes when its condition holds. -/
theorem follows_if {q : Prop} [Decidable q] (h : q ↔ b = false) :
    Follows (if q then .ok () else .error e) [(b, e)] fun _ => q := by
  by_cases hq : q
  · rw [ite_eq_left hq]; exact ⟨by rw [h.1 hq]; rfl, hq⟩
  · rw [ite_eq_right hq]; exact follows_throw (by simpa using mt h.2 hq)

/-- A check that fails when its condition holds. -/
theorem follows_unless {q : Prop} [Decidable q] (h : q ↔ b = true) :
    Follows (if q then .error e else .ok ()) [(b, e)] fun _ => ¬ q :=
  Follows.guard (k := fun _ => .ok ()) h fun hq => ⟨rfl, hq⟩

/-- A check of each element of a list. -/
theorem follows_forM {l : List α} {g : α → Except Error Unit} {t : α → List (Bool × Error)}
    (h : ∀ a ∈ l, Follows (g a) (t a) fun _ => P a) :
    Follows (l.forM g) (l.flatMap t) fun _ => ∀ a ∈ l, P a := by
  induction l with
  | nil => exact ⟨rfl, nofun⟩
  | cons a l ih =>
    rw [List.flatMap_cons]
    change Follows (g a >>= fun _ => l.forM g) _ _
    exact (h a List.mem_cons_self).bind fun _ _ ha =>
      (ih fun a h' => h a (List.mem_cons_of_mem _ h')).imp fun _ _ hl =>
        List.forall_mem_cons.2 ⟨ha, hl⟩

/-- A check that gives only the errors `es`, in a component whose errors `g` names, follows the
rows of these errors. -/
theorem follows_fails {x : Except CapabilityError α} {es : List CapabilityError}
    (h : ∀ f, x = .error f → f ∈ es) (g : CapabilityError → Error) :
    Follows (x.mapError g) (es.map fun f => (fails x f, g f)) fun a => x = .ok a := by
  cases x with
  | ok a => exact ⟨firstBroken_eq_none_iff.2 (by simp [fails]), rfl⟩
  | error f =>
    have hm := h f rfl
    change firstBroken _ = some (g f)
    clear h
    induction es with
    | nil => cases hm
    | cons a es ih =>
      rw [List.map_cons, firstBroken_cons]
      by_cases ha : f = a
      · simp [fails, ha]
      · simpa [fails, ha] using ih ((List.mem_cons.1 hm).resolve_left ha)

/-! ## Lookups -/

/-- A lookup that follows the rows `A` at handle resolution, `B` at rights and `C` at object
state, in this order, each with errors of its place. -/
structure Looks (r : Except Error α) (A B C : List (Bool × Error)) (P : α → Prop) : Prop where
  follows : Follows r (A ++ (B ++ C)) P
  resolution : ∀ x ∈ A, x.2.place = 3
  rights : ∀ x ∈ B, x.2.place = 4
  state : ∀ x ∈ C, x.2.place = 6

variable {A B C A' B' C' : List (Bool × Error)} {r' : Except Error β}

/-- Two lookups together: the rows of the first and then those of the second at each place. -/
theorem Looks.both (h : Looks r A B C P) (h' : Looks r' A' B' C' Q) :
    Looks (both r r') (A ++ A') (B ++ B') (C ++ C') fun x => P x.1 ∧ Q x.2 := by
  refine ⟨?_, List.forall_mem_append.2 ⟨h.2, h'.2⟩, List.forall_mem_append.2 ⟨h.3, h'.3⟩,
    List.forall_mem_append.2 ⟨h.4, h'.4⟩⟩
  have place {l : List (Bool × Error)} {n} (hl : ∀ x ∈ l, x.2.place = n) (e)
      (he : firstBroken l = some e) : e.place = n := hl _ (mem_of_firstBroken he)
  have h3 := place h.2; have h4 := place h.3; have h6 := place h.4; have hf := h.1
  have k3 := place h'.2; have k4 := place h'.3; have k6 := place h'.4; have kf := h'.1
  clear h h' place
  simp only [Follows, firstBroken_append] at hf kf ⊢
  generalize firstBroken A = a, firstBroken B = b, firstBroken C = c, firstBroken A' = a',
    firstBroken B' = b', firstBroken C' = c' at *
  cases r <;> cases a <;> cases b <;> cases c <;> simp at hf <;>
    cases r' <;> cases a' <;> cases b' <;> cases c' <;> simp at kf <;>
    simp_all [Creation.both, Error.first]

/-- A lookup, and then the rows of what follows it. -/
theorem Looks.bind (h : Looks r A B C P) (hf : ∀ a, P a → Follows (f a) rows Q) :
    Follows (r >>= f) (A ++ (B ++ (C ++ rows))) Q := by
  simpa only [List.append_assoc] using h.follows.bind fun a _ => hf a

/-- Two lookups together, and then the rows of what follows them. -/
theorem Looks.both_bind {γ : Type} {R : γ → Prop} {f : α × β → Except Error γ}
    (h : Looks r A B C P) (h' : Looks r' A' B' C' Q)
    (hf : ∀ x, P x.1 → Q x.2 → Follows (f x) rows R) :
    Follows (Creation.both r r' >>= f)
      (A ++ (A' ++ (B ++ (B' ++ (C ++ (C' ++ rows)))))) R := by
  simpa only [List.append_assoc] using (h.both h').bind fun x hx => hf x hx.1 hx.2

/-- The errors of a lookup, in the order of its checks. -/
def lookupErrors : List CapabilityError :=
  [.invalidHandle, .noCapability, .staleHandle, .wrongType, .staleReference, .permissionDenied,
    .revocationPending, .transferPending]

/-- What the resolution of a handle gives: one of `lookupErrors`, or an entry of the kind of the
checks, if they name one, whose object is live when they ask for it (`Checks.object`). -/
def Resolves (s : Capabilities.State) (ch : Checks) :
    Except CapabilityError (Nat × Capabilities.Entry) → Prop
  | .error y => y ∈ lookupErrors
  | .ok (_, x) => (∀ k ∈ ch.kind, x.kind = k) ∧
    (ch.object = true → ∃ sl, s.objects.resolve x.object (objectKind x.kind) = .ok sl)

private theorem resolves_guard {s : Capabilities.State} {ch : Checks} {q : Prop} [Decidable q]
    {x : CapabilityError} {k : Unit → Except CapabilityError (Nat × Capabilities.Entry)}
    (hx : x ∈ lookupErrors) (hk : ¬ q → Resolves s ch (k ())) :
    Resolves s ch (if q then throw x >>= k else k ()) := by
  split
  · exact hx
  · exact hk ‹_›

/-- The resolution of a handle gives what `Resolves` states. -/
theorem resolveHandle_resolves (s : Capabilities.State) (p : ObjectRef) (h : UInt64)
    (ch : Checks) : Resolves s ch (s.resolveHandle p h ch) := by
  unfold Capabilities.State.resolveHandle
  refine resolves_guard (by decide) fun _ => resolves_guard (by decide) fun _ =>
    resolves_guard (by decide) fun _ => resolves_guard (by decide) fun hk => ?_
  have hk k (hc : ch.kind = some k) : (s.view p (Capabilities.Handle.slot h)).kind = k :=
    (by simpa [hc] using hk : k = _).symm
  by_cases ho : ch.object = true
  · rw [ite_eq_left ho]
    split
    · exact resolves_guard (by decide) fun _ => resolves_guard (by decide) fun _ =>
        resolves_guard (by decide) fun _ => ⟨hk, fun _ => ⟨_, ‹_›⟩⟩
    · exact show _ ∈ lookupErrors by decide
  · rw [ite_eq_right ho]
    exact resolves_guard (by decide) fun _ => resolves_guard (by decide) fun _ =>
      resolves_guard (by decide) fun _ => ⟨hk, fun h => absurd h ho⟩

/-- What the lookup for an operation gives: one of `lookupErrors`, or a live object of the kind of
the operation. -/
theorem lookupFor_cases (s : Capabilities.State) (p : ObjectRef) (h : UInt64) (u : Use) :
    match s.lookupFor p h u with
    | .error y => y ∈ lookupErrors
    | .ok x => ∃ sl, s.objects.resolve x.object (objectKind u.kind) = .ok sl := by
  unfold Capabilities.State.lookupFor Capabilities.State.lookup
  have hr := resolveHandle_resolves s p h (.lookup u.kind (UInt8.ofNat u.right).toNat)
  revert hr
  cases s.resolveHandle p h (.lookup u.kind (UInt8.ofNat u.right).toNat) with
  | error y => exact id
  | ok x => exact fun hr => hr.1 _ rfl ▸ hr.2 rfl

/-- A lookup of one handle has the rows of the tables. -/
theorem looks_of {x : Except CapabilityError α} (hx : ∀ y, x = .error y → y ∈ lookupErrors) :
    Looks (x.mapError .ofCapability) (resolutionRows x) (rightsRows x) (pendingRows x)
      fun a => x = .ok a :=
  ⟨follows_fails hx _, by simp [resolutionRows, Error.place], by simp [rightsRows, Error.place],
    by simp [pendingRows, Error.place]⟩

/-- The lookups of `create` and of the thread to bind. -/
theorem lookupFor_looks (s : Capabilities.State) (p : ObjectRef) (h : UInt64) (u : Use) :
    let x := s.lookupFor p h u
    Looks (x.mapError .ofCapability) (resolutionRows x) (rightsRows x) (pendingRows x)
      fun a => x = .ok a :=
  looks_of fun y hy => by simpa [hy] using lookupFor_cases s p h u

/-- The lookup of the source of a grant. -/
theorem lookupSource_looks (c : Core) (p : ObjectRef) (h n : UInt64) :
    let x := c.caps.state.resolveHandle p h (.source n.toNat)
    Looks (c.lookupSource p h n) (resolutionRows x) (rightsRows x) (pendingRows x)
      fun a => x = .ok a :=
  looks_of fun y hy => by
    simpa [hy, Resolves] using resolveHandle_resolves c.caps.state p h (.source n.toNat)

/-- The lookups of the sources of the grants: the rows of all of them at each place, and the
slots and entries that they give. -/
theorem lookupSources_looks (c : Core) (p : ObjectRef) (gs : List Grant) :
    let xs := gs.map fun g => c.caps.state.resolveHandle p g.source (.source g.rights.toNat)
    Looks (c.lookupSources p gs) (xs.flatMap resolutionRows) (xs.flatMap rightsRows)
      (xs.flatMap pendingRows) fun l => xs = l.map .ok := by
  induction gs with
  | nil => exact ⟨⟨rfl, rfl⟩, nofun, nofun, nofun⟩
  | cons g gs ih =>
    have h := (lookupSource_looks c p g.source g.rights).both ih
    exact ⟨h.follows.map fun x hx => by simp [hx.1, hx.2], h.2, h.3, h.4⟩

/-! ## The form of the arguments -/

/-- The row of a slot of the table of the caller. -/
theorem checkSlot_follows (c : Core) (i : UInt64) :
    Follows (c.checkSlot i) [(c.caps.state.slots ≤ i.toNat, .invalidSlot)]
      fun _ => i.toNat < c.caps.state.slots := follows_if (by simp)

/-- The row of the class and the ceiling, and what they are when it does not hold. -/
theorem classAndCeiling_cases (decode : ClassDecoding) (n : UInt64) :
    match classAndCeiling decode n with
    | none => 2 ^ 16 ≤ n.toNat ∨ decode (UInt64.ofNat (n.toNat % 2 ^ 8)) = none ∨
      decode (UInt64.ofNat (n.toNat / 2 ^ 8 % 2 ^ 8)) = none
    | some (k, j) => n.toNat < 2 ^ 16 ∧ decode (UInt64.ofNat (n.toNat % 2 ^ 8)) = some k ∧
      decode (UInt64.ofNat (n.toNat / 2 ^ 8 % 2 ^ 8)) = some j := by
  simp only [classAndCeiling, field, Nat.pow_zero, Nat.div_one]
  by_cases h : n.toNat < 2 ^ 16
  · rw [ite_eq_left h]
    cases decode (UInt64.ofNat (n.toNat % 2 ^ 8)) <;>
      cases decode (UInt64.ofNat (n.toNat / 2 ^ 8 % 2 ^ 8)) <;> simp [h]
  · rw [ite_eq_right h]; exact .inl (Nat.le_of_not_lt h)

/-- The row of the amounts for the class `k`. -/
theorem amountsValid_false {k : Class} {a : PerClass UInt64} :
    (!amountsValid k a) = true ↔
      a.get k = 0 ∨ ∃ j ∈ Class.all, k.level < j.level ∧ a.get j ≠ 0 := by
  simp [amountsValid, Class.above, ← UInt64.toNat_inj]

/-! ## Object state -/

/-- The row of the process of `create`. -/
theorem checkOwn_follows {x : Except CapabilityError Found} {a : Found} (h : x = .ok a) :
    Follows (checkOwn p a) [(x.toOption.map (·.object) ≠ some p, .notOwnProcess)]
      fun _ => a.object = p := by
  subst h; exact follows_if (by simp [Except.toOption])

/-- The process of a `create` that `checkOwn` accepts is live, so the caller is. -/
theorem live_of_create {h : UInt64} {a : Found}
    (ha : c.caps.state.lookupFor p h .create = .ok a) (ho : a.object = p) :
    ∃ sl, c.table.resolve p .process = .ok sl := by
  have h := lookupFor_cases c.caps.state p h .create
  rw [ha] at h
  subst ho; exact h

/-- The slot number of a live process is below the capacity of the pool, and its slot is the one
that its reference resolves to. -/
theorem slot_of_live {sl : Objects.Slot} (h : c.table.resolve p .process = .ok sl) :
    p.slot.toNat < c.table.capacity .process ∧ c.table.slot? .process p.slot.toNat = some sl :=
  have h := LinkLemmas.objectAt_of_resolve h rfl
  ⟨(LinkLemmas.slot_of_objectAt h.1).2, h.2⟩

/-- The row of the process of the thread to bind. -/
theorem checkThreadAlive_follows (hw : c.table.WellFormed) {x : Except CapabilityError Found}
    {a : Found} (h : x = .ok a) :
    Follows (c.checkThreadAlive a)
      [(!(x.toOption.bind fun f => c.processOf[f.object.slot.toNat]?).join.any fun p =>
        c.objectAt .process p.slot.toNat == some p && c.alive[p.slot.toNat]? == some true,
        .processNotAlive)] fun _ => c.threadAlive a.object = true := by
  subst h
  refine follows_if ?_
  simp only [Core.threadAlive, Core.isAlive, Except.toOption, Option.bind_some,
    List.getD_eq_getElem?_getD]
  rcases c.processOf[a.object.slot.toNat]? with _ | _ | q
  · simp
  · simp
  · have hq := LinkLemmas.resolve_isOk_iff (r := q) (k := .process) hw rfl
    simp only [Option.getD_some, Option.join_some, Option.any_some, Bool.and_eq_true, hq]
    rcases c.alive[q.slot.toNat]? with _ | _ | _ <;> simp

/-- The rows of a slot that a creation is to fill. -/
theorem checkTarget_follows (c : Core) (p : ObjectRef) (i : UInt64) :
    Follows (c.checkTarget p i) (targetRows c p i.toNat)
      fun _ => c.caps.state.checkTarget p i.toNat = .ok () := by
  refine (follows_fails (es := [.slotOccupied, .generationExhausted]) (fun y hy => ?_) _).imp
    fun _ _ h => h
  unfold Capabilities.State.checkTarget at hy
  dsimp only at hy
  split at hy
  · cases hy; simp
  · split at hy <;> cases hy
    simp

/-- The rows of the two slots for a child, those of the first before those of the second. -/
theorem checkTargets_follows (c : Core) (p : ObjectRef) (i j : UInt64) :
    Follows (c.checkTargets p i j) (targetRows c p i.toNat ++ targetRows c p j.toNat)
      fun _ => c.caps.state.checkTarget p i.toNat = .ok () ∧
        c.caps.state.checkTarget p j.toNat = .ok () :=
  (checkTarget_follows c p i).bind fun _ _ hi =>
    (checkTarget_follows c p j).imp fun _ _ hj => ⟨hi, hj⟩

/-! ## The caller's quota -/

/-- The quota that the rows read is that of the record of a live process. -/
theorem quotaOf_eq {sl : Objects.Slot} (h : c.table.resolve p .process = .ok sl) (i : Item) :
    quotaOf c p i = sl.record.get i := by
  simp [quotaOf, (slot_of_live h).2]

private theorem check_follows {x : Objects.QuotaRecord} {i : Item} {n : UInt64}
    (h : (x.get i).ordinary.toNat + n.toNat ≤ (x.get i).limit.toNat ↔ b = false) :
    Follows ((x.check i n).mapError .ofObject) [(b, .quotaExceeded)]
      fun _ => x.check i n = .ok () := by
  unfold Objects.QuotaRecord.check
  dsimp only
  split
  · exact ⟨by rw [h.1 ‹_›]; rfl, rfl⟩
  · exact follows_throw (by simpa using mt h.2 ‹_›)

/-- The row of one object more of an item, for a live caller. -/
theorem checkItem_follows {sl : Objects.Slot} (h : c.table.resolve p .process = .ok sl)
    (i : Item) : Follows (c.checkItem p i) (quotaRows c p [(i, 1)])
      fun _ => sl.record.check i 1 = .ok () := by
  unfold Core.checkItem Core.recordOf
  rw [h]
  exact check_follows (by simp [quotaOf_eq h])

/-- The five shares for a live creator, that of child processes with the child itself. -/
theorem checkShares_follows {sl : Objects.Slot} (h : c.table.resolve p .process = .ok sl)
    (l : Limits) : Follows (c.checkShares p l)
      (quotaRows c p [(.childProcesses, l.childProcesses.toNat + 1),
        (.endpoints, l.endpoints.toNat), (.notifications, l.notifications.toNat),
        (.committedPages, l.committedPages.toNat), (.loadedPages, l.loadedPages.toNat)])
      fun _ => ∀ i, sl.record.checkShare l i = .ok () := by
  have hs (i : SplitItem) : Follows ((sl.record.checkShare l i).mapError .ofObject)
      [((quotaOf c p i.item).limit.toNat < (quotaOf c p i.item).ordinary.toNat +
        ((l.get i).toNat + if i = .childProcesses then 1 else 0), .quotaExceeded)]
      fun _ => sl.record.checkShare l i = .ok () := by
    rw [quotaOf_eq h]
    unfold Objects.QuotaRecord.checkShare
    dsimp only
    generalize (l.get i).toNat + (if i = .childProcesses then 1 else 0) = n
    split
    · exact check_follows (by rw [UInt64.toNat_ofNat_of_lt' ‹_›]; simp)
    · have := (sl.record.get i.item).limit.toNat_lt
      exact follows_throw (by rw [decide_eq_true_eq]; omega)
  unfold Core.checkShares Core.recordOf
  rw [h]
  exact ((follows_forM fun i _ => hs i).congr (by
    simp [quotaRows, SplitItem.all, SplitItem.item, Limits.get])).imp
    fun _ _ h i => h i (by cases i <;> decide)

/-- The row of the class and the ceiling against the class of the thread `t`. -/
theorem checkClasses_follows {t : ObjectRef} {k j : Class}
    (h : (let held := (c.ledger.state.recordAt t.slot.toNat).cls
      held.level < k.level ∨ held.level < j.level) ↔ b = true) :
    Follows (c.checkClasses t k j) [(b, .classRejected)] fun _ =>
      let held := (c.ledger.state.recordAt t.slot.toNat).cls
      k.above held = false ∧ j.above held = false := by
  unfold Core.checkClasses
  exact (follows_unless (by rw [← h]; simp [Class.above])).imp fun _ _ h => by simpa using h

/-- The row of the amounts against the holdings of the thread `t`. -/
theorem checkAmounts_follows (c : Core) (t : ObjectRef) (a : PerClass UInt64) :
    let held := c.ledger.state.recordAt t.slot.toNat
    Follows (c.checkAmounts t a)
      [(∃ j ∈ Class.all, held.holding j < (a.get j).toNat, .amountRejected)]
      fun _ => amountsHeld held a = true := by
  exact follows_if (by simp [amountsHeld])

/-! ## Shared capacity -/

/-- The row of a pool. -/
theorem choosePool_follows (hw : c.table.WellFormed) (q : Pool) :
    Follows (c.choosePool q) [poolRow c q]
      fun i => c.table.choose (c.table.number q) .ordinary = .ok i := by
  have hr : (poolRow c q).1 =
      (c.table.lowestFree q 0 (c.table.capacity q - c.table.reserve q)).isNone := by
    rw [Bool.eq_iff_iff, Option.isNone_iff_eq_none, Objects.ObjectTable.lowestFree,
      List.find?_eq_none, Nat.sub_zero, ← List.range_eq_range', poolRow, List.all_eq_true]
    refine forall₂_congr fun i _ => ?_
    cases c.table.slot? q i <;> simp
  change Follows _ [((poolRow c q).1, _)] _
  unfold Core.choosePool Objects.ObjectTable.choose
  rw [hr, Objects.wf_poolOf?_number hw]
  dsimp only
  cases c.table.lowestFree q 0 (c.table.capacity q - c.table.reserve q) with
  | none => rfl
  | some i => exact ⟨rfl, rfl⟩

/-- The two rows of the ASIDs. -/
theorem chooseAsid_follows (c : Core) :
    Follows c.chooseAsid [(c.asids.all (·.held), .asidsExhausted),
      (c.asids.all fun a => a.held || a.generation.toNat == 2 ^ 64 - 1,
        .asidGenerationExhausted)] fun i => c.chooseAsid = .ok i := by
  refine Follows.imp (P := fun _ => True) ?_ fun _ h _ => h
  unfold Core.chooseAsid
  split
  · rename_i i h
    obtain ⟨hi, hx, -⟩ := List.findIdx?_eq_some_iff_getElem.1 h
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hx
    have hm := List.getElem_mem hi
    refine .skip (List.all_eq_false.2 ⟨_, hm, by simp [hx.1]⟩) (.skip ?_ ⟨rfl, trivial⟩)
    exact List.all_eq_false.2 ⟨_, hm, by simp [hx.1]; omega⟩
  · rename_i h
    split <;> rename_i hh
    · exact follows_throw hh
    · refine .skip (Bool.eq_false_iff.2 hh) (follows_throw (List.all_eq_true.2 fun a ha => ?_))
      have h := List.findIdx?_eq_none_iff.1 h a ha
      have := a.generation.toNat_lt
      cases hh : a.held <;> simp [hh] at h ⊢
      omega

/-- The row of the free frames. -/
theorem checkFrames_follows (c : Core) (n : Nat) :
    Follows (c.checkFrames n) [(c.freeFrames < n, .outOfPages)] fun _ => n ≤ c.freeFrames :=
  follows_if (by simp)

/-- The row of the depth of the copy of one source. -/
theorem checkDepth_follows (c : Core) (p : ObjectRef) (x : Nat × Capabilities.Entry) :
    Follows (c.checkDepth p x)
      [(16 ≤ (x.2.path.filter c.caps.state.live).length, .depthExceeded)]
      fun _ => ∃ y, c.caps.state.newPath p x.1 x.2 = .ok y := by
  have h : Capabilities.MAX_DEPTH < (c.caps.state.childPath (refAt p x.1 x.2.generation)
      x.2).length ↔ decide (16 ≤ (x.2.path.filter c.caps.state.live).length) = true := by
    simp only [Capabilities.MAX_DEPTH, Capabilities.State.childPath, List.length_cons,
      decide_eq_true_eq]
    omega
  unfold Core.checkDepth Capabilities.State.newPath
  dsimp only
  split
  · exact follows_throw (h.1 ‹_›)
  · exact ⟨by rw [Bool.eq_false_iff.2 (mt h.2 ‹_›)]; rfl, _, rfl⟩

private theorem firstBroken_any (l : List α) (q : α → Bool) (e : Error) :
    firstBroken [(l.any q, e)] = firstBroken (l.flatMap fun x => [(q x, e)]) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.any_cons, firstBroken_append, ← ih]
    cases q a <;> rfl

/-- The depth of the copies of the sources `l`, one row for all of them. -/
theorem checkDepths_follows (c : Core) (p : ObjectRef) (l : List (Nat × Capabilities.Entry)) :
    Follows (l.forM (c.checkDepth p))
      [(l.any fun x => 16 ≤ (x.2.path.filter c.caps.state.live).length, .depthExceeded)]
      fun _ => ∀ x ∈ l, ∃ y, c.caps.state.newPath p x.1 x.2 = .ok y := by
  exact (follows_forM fun x _ => checkDepth_follows c p x).congr (firstBroken_any l _ _)

/-! ## The steps of the loading component -/

/-- A step that gives the result of its table, with the errors under other names. -/
theorem follows_result (t : List (Bool × Loader.Error)) (v : α)
    (g : Loader.Error → Error) :
    Follows ((Proofs.Loader.result t v).mapError g) (t.map fun x => (x.1, g x.2))
      fun x => x = v := by
  have h : firstBroken (t.map fun x => (x.1, g x.2)) =
      (SpecProperties.Loader.firstBroken t).map g := by
    simp [firstBroken, SpecProperties.Loader.firstBroken, List.find?_map, Function.comp_def]
  unfold Follows Proofs.Loader.result
  rw [h]
  cases SpecProperties.Loader.firstBroken t with
  | none => exact ⟨rfl, rfl⟩
  | some e => rfl

/-- The step of a commit follows its rows, with the errors under the names of this component. -/
theorem commitStep_follows (plan : Option Loader.Plan) (n : UInt64) (l : Loader.Limits) :
    let held := SpecProperties.Loader.segmentsOf plan
    let pages := SpecProperties.Loader.privatePagesOf held + l.imageStackPages.toNat
    Follows ((Loader.commitStep plan n l).mapError (.ofCommit n))
      [(n.toNat % 4 ≠ 0, .entryAlignment), (plan = none, .notStaged), (held = [], .noSegment),
        (¬ ∃ t ∈ held, t.flags = 5 ∧ t.address.toNat ≤ n.toNat ∧
          n.toNat < t.address.toNat + t.memoryBytes.toNat, .entrySegment),
        (l.imagePrivatePages.toNat < pages, .privatePages)] fun x => x = pages := by
  rw [Proofs.Loader.commitStep_eq]
  refine (follows_result _ _ _).congr ?_
  by_cases hn : n.toNat % 4 = 0
  · simp [SpecProperties.Loader.commitTable, Error.ofCommit, Error.ofSegment, hn]
    rfl
  · simp [SpecProperties.Loader.commitTable, Error.ofCommit, hn, firstBroken_cons]

/-- The check of the step whose row is the first of those left, when no row after it has its error:
`raise` gives this error exactly when the row holds, and otherwise the step follows the rows after
it. -/
theorem raise_follows (h : Follows r ((b, e) :: rows) P) (he : ∀ x ∈ rows, x.2 ≠ e) :
    Follows (raise r e) [(b, e)] fun _ => b = false ∧ Follows r rows P := by
  cases b with
  | true =>
    obtain rfl : r = .error e := h.error_iff.2 rfl
    simp [raise, Follows, firstBroken_cons]
  | false =>
    have h : Follows r rows P := h
    refine follows_total ⟨(), ?_, rfl, h⟩ |>.skip rfl
    cases r with
    | ok a => rfl
    | error x => simp [raise, he _ (mem_of_firstBroken h)]

end Krepi.Proofs.Creation.RowLemmas
