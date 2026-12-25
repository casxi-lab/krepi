module

public import Krepi.SpecProperties.Creation.Properties
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Capabilities.CapTableLemmas
import Krepi.Proofs.Capabilities.CloseLemmas
import Krepi.Proofs.Capabilities.PlaceLemmas
import Krepi.Proofs.Creation.CommitStateLemmas
import Krepi.Proofs.Creation.CreateLemmas
import Krepi.Proofs.Creation.InstallEffectLemmas
import Krepi.Proofs.Creation.RefusalLemmas
import Krepi.Proofs.Creation.RowLemmas
import Krepi.Proofs.Creation.StagingRowLemmas

/-!
# Creation: the creation right and the conditions of a commit

A handle names a usable capability (`Usable`) exactly when it resolves with all eight checks
(`usable_iff`), and it is the creation right of a process (`OwnRight`) exactly when the lookup of
`create` finds the process itself (`ownRight_iff`). So an entry that succeeds, whose table then has
no row that holds, had the creation right of its caller (`creation_needs_ownRight`); and a commit
succeeds exactly when the conditions that its rows deny hold (`commit_rechecks`): those of the
classes and the amounts, of the lookups, of the slots and shares, and of the pools and the ASIDs.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Creation.RightLemmas

open Decidable (not_not)
open Krepi.Spec
open Krepi.Spec.Creation
open Krepi.Spec.BudgetLedger (Class PerClass)
open Krepi.Spec.Capabilities (CapabilityError Checks Entry Found Use objectKind)
open Krepi.Spec.Objects (Item ItemQuota Kind ObjectRef Pool)
open Krepi.SpecProperties
open Krepi.SpecProperties.Creation
open Krepi.Proofs.Capabilities.CapTableLemmas (entry?_lt)
open Krepi.Proofs.Capabilities.CloseLemmas (view_usable)
open Krepi.Proofs.Capabilities.PlaceLemmas (view_eq)
open Krepi.Proofs.Creation.InstallEffectLemmas (resolve_iff)
open Krepi.Proofs.Creation.RowLemmas

variable {c : Core} {p : ObjectRef} {h : UInt64} {decode : ClassDecoding}

/-! ## Lookups -/

private theorem isOk_iff {α ε : Type} {x : Except ε α} : x.isOk = true ↔ ∃ a, x = .ok a := by
  cases x <;> simp [Except.isOk, Except.toBool]

/-- A handle names a usable capability with the rights `r`, of whose entry `q` holds, exactly when
it resolves to such an entry with the checks of an operation that needs these rights, for the kind
`kd` that `q` asks. -/
theorem usable_iff (hw : c.caps.state.WellFormed) {r : Nat} {kd : Option Kind} {q : Entry → Bool}
    (hq : ∀ e, q e = true → ∀ k ∈ kd, k = e.kind) :
    Usable c p h r q ↔
      ∃ x, c.caps.state.resolveHandle p h ⟨kd, true, r, false⟩ = .ok x ∧ q x.2 = true := by
  constructor
  · rintro ⟨e, he, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    refine ⟨(_, e), resolve_iff.2 ⟨rfl, (view_eq he).trans (ite_eq_left h2),
      (entry?_lt hw he).2, h1, h3, fun _ => isOk_iff.1 h5,
      by simp [Capabilities.Rights.holds, h4], fun _ => h6, h8, ?_, h7⟩, h9⟩
    cases kd with
    | none => rfl
    | some k => simp [hq e h9 k rfl]
  · rintro ⟨⟨i, e⟩, hx, h9⟩
    obtain ⟨rfl, rfl, -, h1, h3, h5, h4, h6, h8, -, h7⟩ := resolve_iff.1 hx
    obtain ⟨he, h2⟩ := view_usable h1
    exact ⟨_, he, h1, h2, h3, by simpa [Capabilities.Rights.holds] using h4, isOk_iff.2 (h5 rfl),
      h6 rfl, h7, h8, h9⟩

/-- A handle names a usable capability with the right and the kind of the operation `u`, to an
object of which `Q` holds, exactly when the lookup for `u` finds it. -/
theorem usable_lookup (hw : c.caps.state.WellFormed) (u : Use) {q : Entry → Bool}
    {Q : ObjectRef → Prop} (hq : ∀ e, q e = true ↔ e.kind = u.kind ∧ Q e.object) :
    Usable c p h (UInt8.ofNat u.right).toNat q ↔
      ∃ f, c.caps.state.lookupFor p h u = .ok f ∧ Q f.object := by
  refine (usable_iff hw (kd := some u.kind) fun e he k hk => ?_).trans ?_
  · cases hk; exact ((hq e).1 he).1.symm
  have hr := resolveHandle_resolves c.caps.state p h (.lookup u.kind (UInt8.ofNat u.right).toNat)
  unfold Capabilities.State.lookupFor Capabilities.State.lookup
  change (∃ x, c.caps.state.resolveHandle p h (.lookup u.kind (UInt8.ofNat u.right).toNat) = .ok x ∧
    q x.2 = true) ↔ _
  cases hx : c.caps.state.resolveHandle p h (.lookup u.kind (UInt8.ofNat u.right).toNat) with
  | error y => simp [bind, Except.bind]
  | ok x =>
    rw [hx] at hr
    simp [bind, Except.bind, pure, Except.pure, hq, hr.1 _ rfl]

/-- The creation right is what the lookup of `create` finds, for the process itself. -/
theorem ownRight_iff (hw : c.caps.state.WellFormed) :
    OwnRight c p h ↔ ∃ f, c.caps.state.lookupFor p h .create = .ok f ∧ f.object = p :=
  usable_lookup hw .create (Q := (· = p)) (by simp [Use.kind])

private theorem own_of_row {x : Except CapabilityError Found}
    (h : decide (x.toOption.map (·.object) ≠ some p) = false) : ∃ f, x = .ok f ∧ f.object = p := by
  cases x with
  | error y => simp [Except.toOption] at h
  | ok f => exact ⟨f, rfl, by simpa [Except.toOption] using h⟩

private theorem found_iff {α : Type} {x : Except CapabilityError α}
    (hx : ∀ y, x = .error y → y ∈ lookupErrors) :
    ((∀ y ∈ resolutionRows x, y.1 = false) ∧ (∀ y ∈ rightsRows x, y.1 = false) ∧
      ∀ y ∈ pendingRows x, y.1 = false) ↔ ∃ f, x = .ok f := by
  cases x with
  | ok f => simp [resolutionRows, rightsRows, pendingRows, fails]
  | error y =>
    have := hx y rfl
    simp only [lookupErrors, List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [resolutionRows, rightsRows, pendingRows, fails]

private theorem lookupFor_errors (t : Capabilities.State) (p : ObjectRef) (h : UInt64) (u : Use)
    (y : CapabilityError) (hy : t.lookupFor p h u = .error y) : y ∈ lookupErrors := by
  simpa [hy] using lookupFor_cases t p h u

private theorem source_errors (t : Capabilities.State) (p : ObjectRef) (h : UInt64) (n : Nat)
    (y : CapabilityError) (hy : t.resolveHandle p h (.source n) = .error y) : y ∈ lookupErrors := by
  simpa [hy, Resolves] using resolveHandle_resolves t p h (.source n)

/-! ## The creation right -/

/-- An entry that succeeds had no armed fault-injection point. -/
private theorem unarmed {α : Type} {r : Bool → Except Error α} (hf : FaultsLast r) {b : Bool}
    {x : α} (hr : r b = .ok x) : r false = .ok x := by
  cases b with
  | false => exact hr
  | true => rw [hf.1] at hr; cases h0 : r false <;> rw [h0] at hr <;> cases hr

/-- No row holds of the table of an entry that succeeds. -/
private theorem rows_of_ok {α : Type} {r : Bool → Except Error α} {rows : List (Bool × Error)}
    (hf : FaultsLast r) (h : ∀ e, r false = .error e ↔ firstBroken rows = some e) {b : Bool} {x : α}
    (hr : r b = .ok x) : ∀ y ∈ rows, y.1 = false := by
  refine firstBroken_eq_none_iff.1 ?_
  cases hb : firstBroken rows with
  | none => rfl
  | some e => have := (h e).2 hb; rw [unarmed hf hr] at this; cases this

/-- `CreationNeedsOwnRight` holds. -/
theorem creation_needs_ownRight : CreationNeedsOwnRight := by
  intro s hf hs
  have hw : s.core.caps.state.WellFormed := hf.1.1.1
  obtain ⟨f1, f2, f3, -, f4, f5, -⟩ := RefusalLemmas.refusals_change_nothing s
  refine ⟨fun p c t i b r e => ?_, fun p c i b r e => ?_, fun p c r1 r2 r3 im b s' e => ?_,
    fun p g r i b s' e => ?_, fun d p t a now b r e => ?_⟩
  · have hr := rows_of_ok (f1 p c t i)
      (fun x => CreateLemmas.createEndpoint_errors hf hs p c t i x) e
    simp only [createEndpointTable, List.flatten_cons, List.forall_mem_append,
      List.forall_mem_cons] at hr
    obtain ⟨-, -, r1, -, r2, -, r3, ⟨ho, -⟩, -⟩ := hr
    obtain ⟨f, hx⟩ := (found_iff (lookupFor_errors _ _ _ _)).1 ⟨r1, r2, r3⟩
    exact ⟨(ownRight_iff hw).2 (own_of_row ho),
      (usable_lookup hw .bindReceiver (Q := fun _ => True) (by simp [Use.kind])).2 ⟨f, hx, trivial⟩⟩
  · have hr := rows_of_ok (f2 p c i)
      (fun x => CreateLemmas.createNotification_errors hf hs p c i x) e
    simp only [createNotificationTable, List.flatten_cons, List.forall_mem_append,
      List.forall_mem_cons] at hr
    obtain ⟨-, -, -, -, ⟨ho, -⟩, -⟩ := hr
    exact (ownRight_iff hw).2 (own_of_row ho)
  · have hr := rows_of_ok (f3 p c r1 r2 r3 im)
      (StagingRowLemmas.spawnBegin_errors (hs.1.2.2.1 _ (by simp)) p c r1 r2 r3 im) e
    simp only [spawnBeginTable, List.flatten_cons, List.forall_mem_append,
      List.forall_mem_cons] at hr
    obtain ⟨-, -, -, -, -, ⟨ho, -⟩, -⟩ := hr
    exact (ownRight_iff hw).2 (own_of_row ho)
  · have hr := rows_of_ok (f4 p g r i) (StagingRowLemmas.spawnGrant_errors s p g r i) e
    simp only [spawnGrantTable, List.flatten_cons, List.forall_mem_append] at hr
    obtain ⟨-, r1, r2, r3, -⟩ := hr
    obtain ⟨x, hx⟩ := (found_iff (source_errors _ _ _ _)).1 ⟨r1, r2, r3⟩
    exact (usable_iff hw (kd := none) (by simp)).2 ⟨x, hx, rfl⟩
  · obtain ⟨-, k, _, _, _, hC, -⟩ := CommitStateLemmas.spawnCommit_ok hf hs (unarmed (f5 ..) e)
    refine ⟨(ownRight_iff hw).2 hC.checked.own, _, hC.checked.staged, fun g hg => ?_⟩
    obtain ⟨x, hx, -⟩ := hC.checked.sources g hg
    exact (usable_iff hw (kd := none) (by simp)).2 ⟨x, hx, rfl⟩

/-! ## The conditions of a commit -/

/-- The rows of the classes and of the amounts, for the record `own` of the thread. -/
private theorem classes_iff {own : BudgetLedger.Record} {n : Nat} {m : PerClass UInt64}
    (hn : n < 2 ^ 64) :
    (decide (2 ^ 16 ≤ n ∨ decode (UInt64.ofNat (n % 2 ^ 8)) = none ∨
        decode (UInt64.ofNat (n / 2 ^ 8 % 2 ^ 8)) = none) = false ∧
      (decode (UInt64.ofNat (n % 2 ^ 8))).any (fun k => decide (m.get k = 0 ∨
        ∃ j ∈ Class.all, k.level < j.level ∧ m.get j ≠ 0)) = false ∧
      ((decode (UInt64.ofNat (n % 2 ^ 8))).any (fun k => decide (own.cls.level < k.level)) ||
        (decode (UInt64.ofNat (n / 2 ^ 8 % 2 ^ 8))).any
          fun k => decide (own.cls.level < k.level)) = false ∧
      decide (∃ j ∈ Class.all, own.holding j < (m.get j).toNat) = false) ↔
    n < 65536 ∧ ∃ k ∈ decode (UInt64.ofNat (n % 256)), ∃ j ∈ decode (UInt64.ofNat (n / 256)),
      k.level ≤ own.cls.level ∧ j.level ≤ own.cls.level ∧ m.get k ≠ 0 ∧
        ∀ j ∈ Class.all, (k.level < j.level → m.get j = 0) ∧ (m.get j).toNat ≤ own.holding j := by
  by_cases h : n < 65536
  · rw [show n / 2 ^ 8 % 2 ^ 8 = n / 256 from Nat.mod_eq_of_lt (by omega)]
    change (decide (_ ∨ decode (UInt64.ofNat (n % 256)) = none ∨ _) = false ∧
      (decode (UInt64.ofNat (n % 256))).any _ = false ∧
        ((decode (UInt64.ofNat (n % 256))).any _ || _) = false ∧ _) ↔ _
    cases decode (UInt64.ofNat (n % 256)) with
    | none => simp
    | some k =>
      cases decode (UInt64.ofNat (n / 256)) with
      | none => simp
      | some j => simp [h, forall_and, and_assoc, and_left_comm]
  · simp [h, Nat.le_of_not_lt h]

/-- The rows of the sources of the grants. -/
private theorem sources_iff (hw : c.caps.state.WellFormed) {gs : List Grant} :
    let l := gs.map fun g => c.caps.state.resolveHandle p g.source (.source g.rights.toNat)
    ((∀ x ∈ l.flatMap resolutionRows, x.1 = false) ∧ (∀ x ∈ l.flatMap rightsRows, x.1 = false) ∧
      (∀ x ∈ l.flatMap pendingRows, x.1 = false) ∧
      (l.any (·.toOption.any fun (x : Nat × Entry) =>
        16 ≤ (x.2.path.filter c.caps.state.live).length)) = false) ↔
    ∀ g ∈ gs, Usable c p g.source (4 ||| g.rights.toNat) fun e =>
      decide ((e.path.filter c.caps.state.live).length < 16) := by
  intro l
  have hl {f : Except CapabilityError (Nat × Entry) → List (Bool × Error)}
      (h : ∀ x ∈ l.flatMap f, x.1 = false) g (hg : g ∈ gs) :
      ∀ x ∈ f (c.caps.state.resolveHandle p g.source (.source g.rights.toNat)), x.1 = false :=
    fun x hx => h x (List.mem_flatMap.2 ⟨_, List.mem_map_of_mem hg, hx⟩)
  constructor
  · rintro ⟨h1, h2, h3, h4⟩ g hg
    obtain ⟨x, hx⟩ := (found_iff (source_errors _ _ _ _)).1 ⟨hl h1 g hg, hl h2 g hg, hl h3 g hg⟩
    refine (usable_iff hw (kd := none) (by simp)).2 ⟨x, hx, ?_⟩
    have := List.any_eq_false.1 h4 _ (List.mem_map_of_mem hg)
    simpa [hx, Except.toOption] using this
  · intro h
    have hx g (hg : g ∈ gs) := (usable_iff hw (kd := none) (by simp)).1 (h g hg)
    have hr g (hg : g ∈ gs) := (found_iff (source_errors c.caps.state p g.source g.rights.toNat)).2
      ((hx g hg).imp fun _ h => h.1)
    have hm {f : Except CapabilityError (Nat × Entry) → List (Bool × Error)}
        (hf : ∀ g ∈ gs, ∀ x ∈ f (c.caps.state.resolveHandle p g.source
          (.source g.rights.toNat)), x.1 = false) : ∀ x ∈ l.flatMap f, x.1 = false := by
      intro x hx
      obtain ⟨_, hy, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hy
      exact hf g hg x hx
    refine ⟨hm fun g hg => (hr g hg).1, hm fun g hg => (hr g hg).2.1, hm fun g hg => (hr g hg).2.2,
      List.any_eq_false.2 fun x hy => ?_⟩
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hy
    obtain ⟨x, h1, h2⟩ := hx g hg
    rw [show c.caps.state.resolveHandle p g.source (.source g.rights.toNat) = .ok x from h1]
    simpa [Except.toOption] using h2

/-- The rows of a slot that a creation fills. -/
private theorem vacant_iff {i : Nat} : (∀ x ∈ targetRows c p i, x.1 = false) ↔ Vacant c p i := by
  unfold targetRows Vacant Capabilities.State.checkTarget Capabilities.State.view
  cases c.caps.state.entry? p.slot.toNat i with
  | none => simp [fails, Entry.cleared, Entry.filled]
  | some e =>
    by_cases he : e.epoch = p.generation
    · cases hs : e.state <;> simp [he, hs, fails, Entry.filled]
    · simp [he, fails, Entry.cleared, Entry.filled]

private theorem pool_iff {q : Pool} : (poolRow c q).1 = false ↔
    ∃ i < c.table.capacity q - c.table.reserve q,
      (c.table.slot? q i).any (·.isFree) = true := by
  simp [poolRow]

private theorem asid_iff : ((c.asids.all (·.held)) = false ∧
    (c.asids.all fun a => a.held || a.generation.toNat == 2 ^ 64 - 1) = false) ↔
      ∃ x ∈ c.asids, x.held = false ∧ x.generation.toNat < 2 ^ 64 - 1 := by
  have h (x : UInt64) : x.toNat < 2 ^ 64 - 1 ↔ x.toNat ≠ 2 ^ 64 - 1 := by
    have := x.toNat_lt; omega
  simp only [List.all_eq_false, h]
  constructor
  · rintro ⟨-, x, hx, h⟩; exact ⟨x, hx, by simpa using h⟩
  · rintro ⟨x, hx, h1, h2⟩; exact ⟨⟨x, hx, by simp [h1]⟩, x, hx, by simp [h1, h2]⟩

/-- `CommitRechecks` holds. -/
theorem commit_rechecks : CommitRechecks := by
  intro s decode creator thread a now hf hs hr
  have hw : s.core.caps.state.WellFormed := hf.1.1.1
  refine (isOk_iff.trans (CommitStateLemmas.spawnCommit_succeeds hf hs hr)).trans ?_
  simp only [spawnCommitTable, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.forall_mem_append, List.forall_mem_cons]
  cases ht : stagedBy s creator with
  | none => simp
  | some t =>
    simp only [Option.map_some, Option.getD_some, Option.mem_some_iff, exists_eq_left']
    have hC := classes_iff (decode := decode) (m := a.amounts)
      (own := s.core.ledger.state.recordAt thread.slot.toNat) a.classAndCeiling.toNat_lt
    have hS := sources_iff (p := creator) (gs := t.grants) hw
    have hO := ownRight_iff (p := creator) (h := a.create) hw
    simp only [decide_eq_false_iff_not, Nat.not_lt, quotaRows, List.map_cons, List.map_nil,
      List.forall_mem_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.forall_mem_append, vacant_iff, pool_iff] at hC ⊢
    constructor
    · rintro ⟨⟨c1, c2, h1, -⟩, -, s1, -, s2, -, s3, ⟨o, -, -, h2, -⟩, ⟨v1, v2⟩,
        ⟨q1, q2, q3, q4, q5, -⟩, p1, p2, c3, c4, f1, f2, a1, a2, p3, s4, -⟩
      obtain ⟨d1, d2⟩ := hC.1 ⟨c1, c2, c3, c4⟩
      exact ⟨d1, d2, hO.2 (own_of_row (decide_eq_false o)), ⟨hS.1 ⟨s1, s2, s3, s4⟩, not_not.1 h2,
        not_not.1 h1, p1, p2, p3, v1, v2, q1, q2, q3, q4, q5⟩, f1, f2, asid_iff.1 ⟨a1, a2⟩⟩
    · rintro ⟨d1, d2, o, ⟨hg, h2, h1, p1, p2, p3, v1, v2, q1, q2, q3, q4, q5⟩, f1, f2, ha⟩
      obtain ⟨c1, c2, c3, c4⟩ := hC.2 ⟨d1, d2⟩
      obtain ⟨s1, s2, s3, s4⟩ := hS.2 hg
      obtain ⟨a1, a2⟩ := asid_iff.2 ha
      obtain ⟨f, hx, hp⟩ := hO.1 o
      obtain ⟨r1, r2, r3⟩ := (found_iff (lookupFor_errors _ _ _ _)).2 ⟨f, hx⟩
      refine ⟨⟨c1, c2, not_not.2 h1, nofun⟩, r1, s1, r2, s2, r3, s3,
        ⟨by simp [hx, hp, Except.toOption], nofun, ?_, not_not.2 h2, nofun⟩, ⟨v1, v2⟩,
        ⟨q1, q2, q3, q4, q5, nofun⟩, p1, p2, c3, c4, f1, f2, a1, a2, p3, s4, nofun⟩
      obtain ⟨x, hx, -⟩ := h2
      exact List.ne_nil_of_mem hx

end Krepi.Proofs.Creation.RightLemmas
