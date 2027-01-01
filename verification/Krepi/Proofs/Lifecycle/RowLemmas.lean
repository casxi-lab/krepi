module

public import Krepi.Proofs.Lifecycle.FrameLemmas
public import Krepi.SpecProperties.Lifecycle.Errors
import Mathlib.Util.CountHeartbeats

/-!
# Lifecycle: the checks and their rows

Lemmas that match the checks of an entry with the rows of its table
(`Krepi.SpecProperties.Lifecycle.Errors`), one check after the other.

- `Follows r rows P`: the call `r` gives the error of the first row that holds, and a value with
  `P` when none does. `Follows.bind` and `Follows.guard` match a `do` block step by step, and
  `Follows.error_eq` gives the form of the statements.
- `Looks r A B C P`: a lookup with its rows at handle resolution, at rights and at object state.
  Two lookups together (`Looks.both`) have the rows of each place one after the other.
- `lookup_looks`: the lookup of a handle follows its rows, on any state, and gives the object that
  the tables name. `lookup_iff_rows`: it succeeds exactly when none of them holds.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Lifecycle.RowLemmas

open Krepi.Spec
open Krepi.Spec.Lifecycle
open Krepi.Spec.Capabilities (CapabilityError Entry Use objectKind)
open Krepi.Spec.Objects (ObjectRef Pool)
open Krepi.SpecProperties.Lifecycle
open Krepi.Proofs.Lifecycle.FrameLemmas

variable {α β : Type} {r : Except Error α} {rows : List (Bool × Error)} {P : α → Prop}
  {Q : β → Prop} {f : α → Except Error β} {b : Bool} {e : Error} {s : State} {p : ObjectRef}

/-! ## The first row that holds -/

/-- The first row decides when it holds. -/
theorem firstBroken_cons (b : Bool) (e : Error) (l : List (Bool × Error)) :
    firstBroken ((b, e) :: l) = if b then some e else firstBroken l := by
  cases b <;> rfl

/-- The rows of the first table come before those of the second. -/
theorem firstBroken_append (l l' : List (Bool × Error)) :
    firstBroken (l ++ l') = (firstBroken l).or (firstBroken l') := by
  simp [firstBroken, List.find?_append, Option.map_or]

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

/-- The error of a call that follows a table is that of the first row that holds. -/
theorem Follows.error_eq (h : Follows r rows P) : errorOf r = firstBroken rows := by
  cases r with
  | error f => exact Eq.symm h
  | ok a => exact h.1.symm

/-- A call that follows a table succeeds exactly when no row holds. -/
theorem Follows.ok_iff (h : Follows r rows P) : (∃ a, r = .ok a) ↔ firstBroken rows = none := by
  cases r with
  | error f => simp [show firstBroken rows = some f from h]
  | ok a => simp [h.1]

/-- A success gives what follows from what it gave. -/
theorem Follows.imp {P' : α → Prop} (h : Follows r rows P)
    (hp : ∀ a, r = .ok a → P a → P' a) : Follows r rows P' := by
  cases r with
  | error f => exact h
  | ok a => exact ⟨h.1, hp a rfl h.2⟩

/-- Two tables with the same first row that holds are followed by the same calls. -/
theorem Follows.congr {rows' : List (Bool × Error)} (h : Follows r rows' P)
    (hr : firstBroken rows = firstBroken rows') : Follows r rows P := by
  unfold Follows; rw [hr]; exact h

/-- An error is that of a row that holds, whatever the rows after it are. -/
theorem follows_throw (h : b = true) : Follows (.error e) ((b, e) :: rows) P := by
  subst h; rfl

/-- A row that does not hold. -/
theorem Follows.skip (hb : b = false) (h : Follows r rows P) : Follows r ((b, e) :: rows) P := by
  subst hb; exact h

/-- The rows of a check, and then those of what follows it. -/
theorem Follows.bind {rows' : List (Bool × Error)} (h : Follows r rows P)
    (hf : ∀ a, r = .ok a → P a → Follows (f a) rows' Q) :
    Follows (r >>= f) (rows ++ rows') Q := by
  cases r with
  | error e =>
    have h : firstBroken rows = some e := h
    change firstBroken _ = _
    rw [firstBroken_append, h, Option.some_or]
  | ok a => exact (hf a rfl h.2).congr (by rw [firstBroken_append, h.1, Option.none_or])

/-- A condition that ends a `do` block with an error, and its row. -/
theorem Follows.guard {q : Prop} [Decidable q] {k : Unit → Except Error α} (h : q ↔ b = true)
    (hk : ¬ q → Follows (k ()) rows P) :
    Follows (if q then throw e >>= k else k ()) ((b, e) :: rows) P := by
  by_cases hq : q
  · rw [ite_eq_left hq]; exact follows_throw (h.1 hq)
  · rw [ite_eq_right hq]; exact (hk hq).skip (by simpa using mt h.2 hq)

/-- A call that succeeds without its fault-injection point follows the row of that point. -/
theorem follows_injected (h : ∃ a, r = .ok a ∧ P a) (b : Bool) :
    Follows (injected b r) [(b, .injectedFault)] P := by
  obtain ⟨a, rfl, h⟩ := h
  cases b with
  | true => rfl
  | false => exact ⟨rfl, h⟩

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
    Follows (both r r') (A ++ (A' ++ (B ++ (B' ++ (C ++ C'))))) fun x => P x.1 ∧ Q x.2 := by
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
    simp_all [Lifecycle.both, Error.first]

private theorem guard_lookup {q : Prop} [Decidable q] {x : CapabilityError}
    {k : Unit → Except CapabilityError α} (h : q ↔ b = true)
    (hk : ¬ q → Follows ((k ()).mapError .ofLookup) rows P) :
    Follows ((if q then throw x >>= k else k ()).mapError .ofLookup)
      ((b, .ofLookup x) :: rows) P := by
  by_cases hq : q
  · rw [ite_eq_left hq]; exact follows_throw (h.1 hq)
  · rw [ite_eq_right hq]; exact (hk hq).skip (by simpa using mt h.2 hq)

private theorem view_usable {j : Nat} :
    (((s.caps.state.entry? p.slot.toNat j).filter (·.epoch == p.generation)).any
        (·.state == .usable) = true ↔ (s.caps.state.view p j).state = .usable) ∧
      ((s.caps.state.view p j).state = .usable →
        (s.caps.state.entry? p.slot.toNat j).filter (·.epoch == p.generation) =
          some (s.caps.state.view p j)) := by
  unfold Capabilities.State.view
  cases s.caps.state.entry? p.slot.toNat j with
  | none => simp [Entry.cleared]
  | some x =>
    by_cases h : (x.epoch == p.generation) = true
    · simp [Option.filter, h]
    · simp [Option.filter, h, Entry.cleared]

private theorem holds_eq : ∀ m < 256, ∀ n ∈ [1, 2],
    Capabilities.Rights.holds m n = !(m / n % 2 == 0) := by decide +kernel

/-- **A lookup follows its rows**, on any state, for the right 1 or 2; and it gives the object that
the tables name, which is there. -/
theorem lookup_looks (s : State) (p : ObjectRef) (h : UInt64) {u : Use} {q : Pool} {n : Nat}
    (hk : (objectKind u.kind).pool? = some q) (hr : (UInt8.ofNat u.right).toNat = n)
    (hn : n ∈ [1, 2]) :
    Looks (s.lookup p h u) (resolutionRows s p h u.kind q) (rightsRows s p h n)
      (pendingRows s p h) fun o => o = objectOf s p h ∧ named s q o = true := by
  refine ⟨?_, by simp [resolutionRows, Error.place], by simp [rightsRows, Error.place],
    by simp [pendingRows, Error.place]⟩
  have e : s.lookup p h u = ((s.caps.state.resolveHandle p h (.lookup u.kind n)).mapError
      .ofLookup) >>= fun x => .ok x.2.object := by
    unfold State.lookup Capabilities.State.lookupFor Capabilities.State.lookup
    rw [hr]
    cases s.caps.state.resolveHandle p h (.lookup u.kind n) <;> rfl
  have key : Follows ((s.caps.state.resolveHandle p h (.lookup u.kind n)).mapError .ofLookup)
      (resolutionRows s p h u.kind q ++ (rightsRows s p h n ++ pendingRows s p h))
      fun x => x.2.object = objectOf s p h ∧ named s q x.2.object = true := by
    obtain ⟨v1, v2⟩ := view_usable (s := s) (p := p) (j := h.toNat % 65536)
    unfold Capabilities.State.resolveHandle
    refine guard_lookup (by simp [Capabilities.Handle.slot, Capabilities.HANDLE_SLOTS]) fun _ => ?_
    have v1 : (entryOf s p h).any (·.state == .usable) = true ↔
      (s.caps.state.view p (Capabilities.Handle.slot h)).state = .usable := v1
    have v2 : (s.caps.state.view p (Capabilities.Handle.slot h)).state = .usable →
      entryOf s p h = some (s.caps.state.view p (Capabilities.Handle.slot h)) := v2
    refine guard_lookup (by
      rw [bne_iff_ne, Bool.not_eq_true', ← Bool.not_eq_true, v1]) fun h2 => ?_
    have he := v2 (by simpa using h2)
    have ho : objectOf s p h = (s.caps.state.view p (Capabilities.Handle.slot h)).object := by
      rw [objectOf, he]; rfl
    simp only [he, Option.any_some, ho, rightsRows, pendingRows]
    generalize s.caps.state.view p (Capabilities.Handle.slot h) = x
    refine guard_lookup (by rfl) fun _ => guard_lookup (by
      change (u.kind != x.kind) = true ↔ _; rw [bne_comm]) fun h4 => ?_
    have h4 : x.kind = u.kind :=
      (by simpa using (show ¬ (u.kind != x.kind) = true from h4) : u.kind = x.kind).symm
    have hg : named s q x.object =
        Waits.isOk (s.caps.state.objects.resolve x.object (objectKind x.kind)) := by
      rw [h4]; exact named_eq hk _
    rw [hg, h4, ite_eq_left (by rfl)]
    split
    · rename_i hx
      refine .skip (by rw [hx]; rfl) (guard_lookup ?_ fun _ => guard_lookup (by
        simp [Capabilities.Checks.lookup]) fun _ => guard_lookup (by rfl) fun _ => ?_)
      · simp [Capabilities.Checks.lookup, holds_eq _ x.rights.toNat_lt n hn]
      · exact ⟨rfl, rfl, by rw [hg, h4, hx]; rfl⟩
    · rename_i hx
      exact follows_throw (by rw [hx]; rfl)
  rw [e]
  have k := key.bind (f := fun x => .ok x.2.object) (rows' := [])
    (Q := fun o => o = objectOf s p h ∧ named s q o = true) fun x _ hx => ⟨rfl, hx⟩
  rwa [List.append_nil] at k

/-- **The lookup of `reap` succeeds exactly when none of its rows holds**, on any state. -/
theorem lookup_iff_rows (s : State) (c : Ipc.Party) (h : UInt64) :
    firstBroken (processRows s c.process h 2) = none ↔
      ∃ p, s.lookup c.process h .reap = .ok p := by
  rw [processRows, List.append_assoc]
  exact (lookup_looks s c.process h (u := .reap) rfl rfl (by decide)).follows.ok_iff.symm

end Krepi.Proofs.Lifecycle.RowLemmas
