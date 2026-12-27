module

public import Krepi.Proofs.Vm.AcknowledgeLemmas
public import Krepi.Proofs.Vm.CommitLemmas
public import Krepi.SpecProperties.Vm.Errors
import Mathlib.Util.CountHeartbeats

/-!
# VM: the checks and their rows

An entry and its table (`Krepi.SpecProperties.Vm.Errors`) are the same chain of checks. `rows`,
`check` and `guard` walk both at once, one check after the other: a check that fails gives the error
of its first row that holds, and the rest of the table is for a call whose check has passed.

- One lemma, `<name>_rows` or `<name>_row`, for each check but two: its error is that of its rows.
  The checks of the execute bit and of the region that starts at an address are in the lemmas of
  `mprotect` and of `release`.
- One lemma for each entry, `<entry>_rows`: its error is that of its table; and `mprotect_same` for
  an `mprotect` that changes no page.
- `config_rows`: what `check_config` refuses and gives.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Vm.ErrorLemmas

open Krepi.Spec.Vm
open Krepi.Spec.Objects (ObjectRef le32)
open Krepi.Spec.PageTables (PAGE_SIZE)
open Krepi.SpecProperties.Vm
open Krepi.Proofs.Vm.AcknowledgeLemmas Krepi.Proofs.Vm.CommitLemmas Krepi.Proofs.Vm.KernelLemmas
open Krepi.Proofs.Vm.OperationLemmas Krepi.Proofs.Vm.RangeLemmas Krepi.Proofs.Vm.ReturnLemmas
open Krepi.Proofs.Vm.SlotLemmas

variable {α β : Type} {b : Bool} {e : Error} {t t₁ t₂ : List (Bool × Error)}

/-! ## Chains of checks -/

/-- The rows of a check come before those of what follows it. -/
theorem rows {x : Except Error α} {f : α → Except Error β} (h₁ : errorOf x = firstBroken t₁)
    (h₂ : ∀ a, x = .ok a → errorOf (f a) = firstBroken t₂) :
    errorOf (x >>= f) = firstBroken (t₁ ++ t₂) := by
  have k : firstBroken (t₁ ++ t₂) = (firstBroken t₁).or (firstBroken t₂) := by
    simp [firstBroken, List.find?_append, Option.map_or]
  rw [k, ← h₁]
  cases x with
  | error => rfl
  | ok a => exact h₂ a rfl

/-- The row of a check with one error comes before those of what follows it. -/
theorem check {x : Except Error α} {f : α → Except Error β}
    (h₁ : errorOf x = firstBroken [(b, e)])
    (h₂ : ∀ a, x = .ok a → errorOf (f a) = firstBroken t) :
    errorOf (x >>= f) = firstBroken ((b, e) :: t) :=
  rows h₁ h₂

/-- A row that does not hold decides nothing. -/
theorem firstBroken_false : firstBroken ((false, e) :: t) = firstBroken t := rfl

/-- A condition that refuses, before what follows it. -/
theorem guard {P : Prop} [Decidable P] {x : Except Error β} (h : P ↔ b = true)
    (hx : b = false → errorOf x = firstBroken t) :
    errorOf (if P then (throw e : Except Error PUnit) >>= fun _ => x else x) =
      firstBroken ((b, e) :: t) := by
  cases b with
  | false => rw [ite_eq_right fun p => Bool.false_ne_true (h.1 p)]; exact hx rfl
  | true => rw [ite_eq_left (h.2 rfl)]; rfl

/-- A condition that a check needs. -/
theorem row_ok {P : Prop} [Decidable P] {a : α} (h : P ↔ b = false) :
    errorOf (if P then .ok a else .error e) = firstBroken [(b, e)] := by
  cases b with
  | false => rw [ite_eq_left (h.2 rfl)]; rfl
  | true => rw [ite_eq_right fun p => Bool.false_ne_true (h.1 p).symm]; rfl

/-- A condition that a check refuses. -/
theorem row_error {P : Prop} [Decidable P] {a : α} (h : P ↔ b = true) :
    errorOf (if P then .error e else .ok a) = firstBroken [(b, e)] := by
  cases b with
  | false => rw [ite_eq_right fun p => Bool.false_ne_true (h.1 p)]; rfl
  | true => rw [ite_eq_left (h.2 rfl)]; rfl

/-- A check with one error, by when it succeeds. -/
theorem row {x : Except Error Unit} {q : Prop} (hq : x = .ok () ↔ q) (h : q ↔ b = false)
    (he : x = .ok () ∨ x = .error e) : errorOf x = firstBroken [(b, e)] := by
  cases b with
  | false => rw [hq.2 (h.2 rfl)]; rfl
  | true =>
    rcases he with he | he
    · exact absurd (h.1 (hq.1 he)) Bool.noConfusion
    · rw [he]; rfl

/-! ## The checks -/

variable {s : State} {p : ObjectRef} {a n v : UInt64} {x : Space} {h : Regions} {r : Region}

/-- The rows of the reference of a process. -/
theorem reference_rows (s : State) (p : ObjectRef) :
    errorOf (s.resolve p) = firstBroken (referenceRows s p) := by
  have k : s.kernel.table.resolve p .process =
      if s.kernel.table.numberNat .process ≠ p.pool.toNat then .error .wrongPool
      else match s.kernel.table.slot? .process p.slot.toNat with
        | some x => if x.liveAt p.generation then .ok x else .error .staleReference
        | none => .error .staleReference := rfl
  unfold State.resolve referenceRows
  rw [k]
  by_cases hp : s.kernel.table.numberNat .process = p.pool.toNat
  · cases hs : s.kernel.table.slot? .process p.slot.toNat with
    | none => simp [hp, hs, firstBroken, errorOf, Error.ofObject]
    | some x =>
      cases hx : x.owner?.isSome && x.generation == p.generation <;>
        simp [Krepi.Spec.Objects.Slot.liveAt, hp, hs, hx, firstBroken, errorOf, Error.ofObject]
  · simp [hp, Ne.symm hp, firstBroken, errorOf, Error.ofObject]

private theorem aligned_iff : a.toNat % PAGE_SIZE = 0 ↔ (a.toNat % 4096 != 0) = false := by
  simp [PAGE_SIZE]

/-- The rows of the form of a range. -/
theorem range_rows (a n : UInt64) :
    errorOf (checkRange WINDOW a n) = firstBroken (rangeRows a n) := by
  unfold checkRange checkAlignment rangeRows
  refine check (row_ok aligned_iff) fun _ _ => guard ?_ fun _ => row_error ?_
  · simp only [decide_eq_true_eq, MAX_CALL_PAGES]
    omega
  · rw [Bool.not_eq_true', ← Bool.not_eq_true, holds_window, decide_eq_true_eq]
    simp only [VM_START, VM_END]
    omega

private theorem eq_zero : a = 0 ↔ a.toNat = 0 := by
  rw [← UInt64.toNat_inj]; rfl

/-- The rows of the form of the range of a `reserve`. -/
theorem placement_rows (a n : UInt64) : errorOf (checkPlacement WINDOW a n) =
    firstBroken [(a.toNat % 4096 != 0, .alignment), (n.toNat == 0, .length),
      (if a.toNat = 0 then 262144 < n.toNat
        else a.toNat < 0x4040000000 ∨ 0x4080000000 < a.toNat + 4096 * n.toNat, .window)] := by
  unfold checkPlacement checkAlignment
  refine check (row_ok aligned_iff) fun _ _ => guard ?_ fun _ => row_error ?_
  · rw [beq_iff_eq]
    omega
  · rw [Bool.not_eq_true', ← Bool.not_eq_true, holds_window]
    simp only [eq_zero, show WINDOW.start = VM_START from rfl, VM_START, VM_END]
    split <;> rw [decide_eq_true_eq] <;> omega

/-- The rows of the form of the address of a release. -/
theorem start_rows (a : UInt64) : errorOf (checkStart WINDOW a) =
    firstBroken [(a.toNat % 4096 != 0, .alignment),
      (a.toNat < 0x4040000000 ∨ 0x4080000000 ≤ a.toNat, .window)] := by
  unfold checkStart checkAlignment
  refine check (row_ok aligned_iff) fun _ _ => row_error ?_
  have k : WINDOW.contains a.toNat = true ↔ VM_START ≤ a.toNat ∧ a.toNat < VM_END := by
    rw [Window.contains, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    rfl
  rw [Bool.not_eq_true', ← Bool.not_eq_true, k, decide_eq_true_eq]
  simp only [VM_START, VM_END]
  omega

/-- A condition on the region that holds an address, as the rows read it. -/
theorem any_covers {l : List Region} (hl : Rows l) (hr : r ∈ l) {u : Nat}
    (hc : r.contains u = true) (q : Region → Bool) : (l.any fun g => covers g u && q g) = q r := by
  rw [Bool.eq_iff_iff, List.any_eq_true]
  constructor
  · rintro ⟨g, hg, k⟩
    obtain ⟨k1, k2⟩ := Bool.and_eq_true_iff.1 k
    exact eq_of_contains hl hg hr k1 hc ▸ k2
  · exact fun k => ⟨r, hr, Bool.and_eq_true_iff.2 ⟨hc, k⟩⟩

/-- The rows of the region of a range. -/
theorem region_rows (hl : Rows x.head.regions) (a n : UInt64) :
    errorOf (x.head.checkRegion a n) = firstBroken (regionRows x a n) := by
  unfold Regions.checkRegion regionRows
  cases k : x.head.regionAt a.toNat with
  | none =>
    have : x.head.regions.any (covers · a.toNat) = false :=
      List.any_eq_false.2 fun r hr => by rw [covers_eq, regionAt_eq_none.1 k r hr]; decide
    rw [this]
    rfl
  | some r =>
    obtain ⟨hr, hc⟩ := (regionAt_eq_some hl).1 k
    have : x.head.regions.any (covers · a.toNat) = true := List.any_eq_true.2 ⟨r, hr, hc⟩
    rw [this, any_covers hl hr hc]
    refine (row_ok ?_).trans (show _ = firstBroken [(false, .noRegion), _] from rfl)
    rw [decide_eq_false_iff_not, Nat.not_lt]
    rfl

/-- The row of a pending region, for the region that holds the address. -/
theorem live_row (hl : Rows x.head.regions) (hr : r ∈ x.head.regions)
    (hc : r.contains a.toNat = true) : errorOf r.checkLive = firstBroken
      [(x.head.regions.any fun r => covers r a.toNat && r.phase != .live, .pending)] := by
  rw [any_covers hl hr hc]
  unfold Region.checkLive Region.isPending
  cases r.phase <;> rfl

/-- The row of a plan in flight. -/
theorem idle_row (h : Regions) :
    errorOf h.checkIdle = firstBroken [(h.cursor != none, .invalidState)] := by
  unfold Regions.checkIdle Regions.inFlight
  cases h.cursor <;> rfl

private theorem leafAt_isSome {q : Nat} :
    (∃ m, x.leafAt q = some m) ↔ ∃ l ∈ x.leaves, l.page = q := by
  rw [← Option.isSome_iff_exists, ← Option.not_isNone, Bool.not_eq_true', ← Bool.not_eq_true,
    Option.isNone_iff_eq_none, leafAt_eq_none]
  simp

/-- The row of a page that is not mapped, for a range whose form is right. -/
theorem committed_row (ha : a.toNat % PAGE_SIZE = 0) (hn : n.toNat ≤ 512) :
    errorOf (x.checkAllCommitted a n) = firstBroken [notCommittedRow x a n] := by
  refine row checkAllCommitted_ok ?_ (by unfold Space.checkAllCommitted; split <;> simp)
  simp only [leafAt_isSome]
  rw [List.any_eq_false]
  simp only [List.mem_range, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_and,
    Bool.not_eq_false, List.any_eq_true, beq_iff_eq]
  simp only [pageOf, PAGE_SIZE] at *
  constructor
  · intro k j _ hj
    obtain ⟨l, hl, e⟩ := k (a.toNat / 4096 + j) (by omega) (by omega)
    exact ⟨l, hl, by omega⟩
  · intro k q h1 h2
    obtain ⟨l, hl, e⟩ := k (q - a.toNat / 4096) (by omega) (by omega)
    exact ⟨l, hl, by omega⟩

/-- The row of a page that is mapped already. -/
theorem unmapped_row (ha : a.toNat % PAGE_SIZE = 0) : errorOf (x.checkNoneCommitted a n) =
    firstBroken [(x.leaves.any (inRange a.toNat n.toNat ·.page), .alreadyCommitted)] := by
  refine row checkNoneCommitted_ok ?_ (by unfold Space.checkNoneCommitted; split <;> simp)
  simp only [List.any_eq_false, inRange_iff ha, leafAt_eq_none]
  exact ⟨fun k l hl o => k _ o.1 o.2 l hl rfl, fun k q h1 h2 l hl e => k l hl (e ▸ ⟨h1, h2⟩)⟩

private theorem overlaps_eq (h : Regions) (u m : Nat) :
    (h.regions.any fun r => decide (u < r.start + 4096 * r.pages) &&
      decide (r.start < u + 4096 * m)) = !h.isFree u m := by
  unfold Regions.isFree
  rw [Bool.not_not]
  rfl

/-- The rows of the place of a new region. -/
theorem place_rows (hl : Rows h.regions) (hn : 1 ≤ n.toNat) :
    errorOf (h.place WINDOW a n) = firstBroken
      [(a.toNat != 0 && h.regions.any fun r => decide (a.toNat < r.start + 4096 * r.pages) &&
          decide (r.start < a.toNat + 4096 * n.toNat), .overlap),
        (a.toNat == 0 && (List.range 262144).all fun k => decide (262144 < k + n.toNat) ||
          h.regions.any fun r => decide (0x4040000000 + 4096 * k < r.start + 4096 * r.pages) &&
            decide (r.start < 0x4040000000 + 4096 * k + 4096 * n.toNat), .windowFull)] := by
  simp only [overlaps_eq]
  unfold Regions.place
  by_cases h0 : a = 0
  · rw [ite_eq_left h0, eq_zero.1 h0, show ((0 : Nat) != 0) = false from rfl, Bool.false_and,
      show ((0 : Nat) == 0) = true from rfl, Bool.true_and, firstBroken_false]
    cases k : h.lowest WINDOW n.toNat with
    | none =>
      have : ((List.range 262144).all fun k => decide (262144 < k + n.toNat) ||
          !h.isFree (0x4040000000 + 4096 * k) n.toNat) = true := by
        rw [List.all_eq_true]
        intro j _
        rw [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true']
        refine Decidable.or_iff_not_imp_left.2 fun hj => isFree_eq_false.2 ?_
        refine lowest_eq_none.1 k _ (Nat.le_add_right _ _) ?_
        simp only [VM_END]
        omega
      rw [this]
      rfl
    | some u =>
      obtain ⟨h1, h2, h3, h4, -⟩ := lowest_eq_some hl k
      have : ((List.range 262144).all fun k => decide (262144 < k + n.toNat) ||
          !h.isFree (0x4040000000 + 4096 * k) n.toNat) = false := by
        simp only [VM_START, VM_END, PAGE_SIZE] at h1 h2 h3
        rw [List.all_eq_false]
        refine ⟨(u - 0x4040000000) / 4096, List.mem_range.2 (by omega), ?_⟩
        rw [show 0x4040000000 + 4096 * ((u - 0x4040000000) / 4096) = u by omega,
          isFree_iff.2 h4, Bool.not_true, Bool.or_false, decide_eq_true_eq]
        omega
      rw [this]
      rfl
  · rw [ite_eq_right h0]
    have h1 : (a.toNat != 0) = true := bne_iff_ne.2 fun k => h0 (eq_zero.2 k)
    have h2 : (a.toNat == 0) = false := beq_eq_false_iff_ne.2 fun k => h0 (eq_zero.2 k)
    rw [h1, h2, Bool.true_and, Bool.false_and]
    cases h.isFree a.toNat n.toNat <;> rfl

/-- The row of a full region table. -/
theorem rows_row (s : State) (h : Regions) : errorOf (s.checkRows h) = firstBroken
    [(s.kernel.table.caps.record.vmRegions.toNat ≤ h.regions.length, .regionTableFull)] := by
  refine row_ok ?_
  rw [decide_eq_false_iff_not, Nat.not_le]
  rfl

/-- The row of the limit of the committed pages. -/
theorem quota_row (s : State) (i : Nat) (n : UInt64) : errorOf (s.checkQuota i n) =
    firstBroken [(((s.recordAt i).get .committedPages).limit.toNat <
      ((s.recordAt i).get .committedPages).ordinary.toNat + n.toNat, .quotaExceeded)] := by
  refine row checkQuota_ok (by rw [decide_eq_false_iff_not, Nat.not_lt]) ?_
  unfold State.checkQuota Krepi.Spec.Objects.QuotaRecord.check
  dsimp only
  split <;> simp [Except.mapError, Error.ofObject]

/-- The row of the cap of the committed pages. -/
theorem cap_row (s : State) (i : Nat) (n : UInt64) : errorOf (s.checkCap i n) =
    firstBroken [(s.config.vmPageCap.toNat <
      ((s.recordAt i).get .committedPages).ordinary.toNat + n.toNat, .commitLimit)] :=
  row_ok (by rw [decide_eq_false_iff_not, Nat.not_lt])

/-- The row of the segment of the tables, for a range whose form is right. -/
theorem tables_row (ha : a.toNat % PAGE_SIZE = 0) (hn : 1 ≤ n.toNat) (hs : VM_START ≤ a.toNat)
    (he : a.toNat + 4096 * n.toNat ≤ VM_END) : errorOf (x.checkTables a n) = firstBroken
      [(32 < x.tables + (((rangeSlots a.toNat n.toNat).filter (!x.head.slots.contains ·)).length +
        if x.head.slots = [] then 1 else 0), .outOfTables)] := by
  refine row_ok ?_
  rw [newTables_eq ha hn hs he, decide_eq_false_iff_not, Nat.not_lt]
  rfl

/-- The row of the free frames, for at least one page. -/
theorem free_row (q : Pool) (hn : 1 ≤ n.toNat) :
    errorOf (q.checkFree n) = firstBroken [(q.stack.length < n.toNat, .outOfPages)] := by
  unfold Pool.checkFree Pool.free
  cases q.stack with
  | nil => rw [decide_eq_true (show [].length < n.toNat from hn)]; rfl
  | cons f rest => exact row_ok (by rw [decide_eq_false_iff_not, Nat.not_lt])

/-- The row of the form of a protection. -/
theorem protection_row (v : UInt64) : errorOf (checkProtection v) =
    firstBroken [(decide (8 ≤ v.toNat ∨ v.toNat % 2 = 0), .protection)] := by
  refine row_ok ?_
  rw [protectionValid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, decide_eq_false_iff_not]
  omega

/-! ## The entries -/

/-- What a reference that resolves names. -/
private theorem resolved (h : s.Holds) {i : Nat} (k : s.resolve p = .ok i) :
    i = p.slot.toNat ∧ Fits s.rows (s.spaceAt i) (s.pool.chainAt i) :=
  have ⟨k1, k2, k3⟩ := resolve_ok h k
  ⟨k1, fits_of_holds h k3 k2⟩

/-- `Pool::take` follows its table. -/
theorem take_rows (s : State) (p : ObjectRef) :
    errorOf (s.take p) = firstBroken (takeTable s p) := by
  unfold State.take takeTable
  refine rows (reference_rows s p) fun i _ => ?_
  unfold Pool.take
  cases s.pool.stack <;> rfl

/-- `reserve` follows its table. -/
theorem reserve_rows (h : s.Holds) (p : ObjectRef) (a n : UInt64) (armed : Bool) :
    errorOf (s.reserve p a n armed) =
      firstBroken (reserveTable s p a n ++ [(armed, .injectedFault)]) := by
  unfold State.reserve reserveTable
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine rows (placement_rows a n) fun _ h1 => rows (reference_rows s p) fun i hi => ?_
  obtain ⟨rfl, f⟩ := resolved h hi
  exact check (idle_row _) fun _ _ =>
    rows (t₁ := [_, _]) (place_rows f.shape.rows (checkPlacement_ok.1 h1).2.1) fun _ _ =>
    check (rows_row s _) fun _ _ => guard Iff.rfl fun _ => rfl

/-- `commit` follows its table. -/
theorem commit_rows (h : s.Holds) (p : ObjectRef) (a n : UInt64) (armed : Bool) :
    errorOf (s.commit p a n armed) =
      firstBroken (commitTable s p a n ++ [(armed, .injectedFault)]) := by
  unfold State.commit commitTable stateRows
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine rows (range_rows a n) fun _ h1 => rows (reference_rows s p) fun i hi => ?_
  obtain ⟨h1, h2, h3, h4, h5⟩ := checkRange_ok.1 h1
  obtain ⟨rfl, f⟩ := resolved h hi
  refine rows (region_rows f.shape.rows a n) fun r hr => ?_
  obtain ⟨hr, hc, -⟩ := (checkRegion_ok f.shape.rows h1).1 hr
  refine check (live_row f.shape.rows hr hc) fun _ _ => check (idle_row _) fun _ _ =>
    check (unmapped_row h1) fun _ _ => check (quota_row s _ n) fun _ hq =>
    check (cap_row s _ n) fun _ _ => check (tables_row h1 h2 h4 h5) fun _ _ =>
    check (free_row _ h2) fun top _ => ?_
  obtain ⟨kernel, hk⟩ := count_charge (n := n) (c := .committedPages) (holds_iff.1 h).1.kernel
    (isOk_of_resolve hi) (checkQuota_ok.1 hq)
  have k : s.count p .committedPages n .charge = .ok { s with kernel } := by
    unfold State.count
    rw [hk]
  exact rows (t₁ := []) (by rw [k]; rfl) fun _ _ => guard Iff.rfl fun _ => rfl

/-- `decommit` follows its table. -/
theorem decommit_rows (h : s.Holds) (p : ObjectRef) (a n : UInt64) (armed : Bool) :
    errorOf (s.decommit p a n armed) =
      firstBroken (decommitTable s p a n ++ [(armed, .injectedFault)]) := by
  unfold State.decommit decommitTable stateRows
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine rows (range_rows a n) fun _ h1 => rows (reference_rows s p) fun i hi => ?_
  obtain ⟨h1, h2, h3, h4, h5⟩ := checkRange_ok.1 h1
  obtain ⟨rfl, f⟩ := resolved h hi
  refine rows (region_rows f.shape.rows a n) fun r hr => ?_
  obtain ⟨hr, hc, -⟩ := (checkRegion_ok f.shape.rows h1).1 hr
  refine check (live_row f.shape.rows hr hc) fun _ _ => check (idle_row _) fun _ _ =>
    check (committed_row h1 h3) fun _ h6 => ?_
  cases k : (s.spaceAt p.slot.toNat).next (fun _ => true) r.start (pageOf a.toNat)
    (pageOf a.toNat + n.toNat) with
  | none =>
    obtain ⟨m, hm⟩ := checkAllCommitted_ok.1 h6 _ (Nat.le_refl _) (Nat.lt_add_of_pos_right h2)
    exact absurd (next_eq_none.1 k _ (Nat.le_refl _) (Nat.lt_add_of_pos_right h2) m hm)
      Bool.noConfusion
  | some w => exact guard Iff.rfl fun _ => rfl

/-- An `mprotect` that passes its checks changes no page exactly when `changesKind` says so. -/
theorem next_changes (f : (s.spaceAt p.slot.toNat).leaves.Pairwise (·.page ≠ ·.page))
    (ha : a.toNat % PAGE_SIZE = 0) (hv : protectionValid v = true)
    (he : protectionExecutes v = false) (u : Nat) :
    (s.spaceAt p.slot.toNat).next (·.kind != protectionKind v) u (pageOf a.toNat)
      (pageOf a.toNat + n.toNat) = none ↔ changesKind s p a n v = false := by
  have k : protectionKind v = kindAsked v := by
    unfold protectionKind kindAsked
    rw [protectionValid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
    rw [protectionExecutes, beq_eq_false_iff_ne] at he
    have : v = 3 ↔ v.toNat = 3 := by rw [← UInt64.toNat_inj]; rfl
    simp only [this]
    split <;> split <;> first | rfl | omega
  rw [next_eq_none, k, changesKind, List.any_eq_false]
  simp only [Bool.and_eq_true, inRange_iff ha, not_and, Bool.not_eq_true, and_imp]
  exact ⟨fun o l hl h1 h2 => o _ h1 h2 l ((leafAt_eq_some (List.pairwise_map.2 f)).2 ⟨hl, rfl⟩),
    fun o q h1 h2 m hm => by
      obtain ⟨hl, rfl⟩ := (leafAt_eq_some (List.pairwise_map.2 f)).1 hm
      exact o m hl h1 h2⟩

/-- `mprotect` follows its table. -/
theorem mprotect_rows (h : s.Holds) (p : ObjectRef) (a n v : UInt64) (armed : Bool) :
    errorOf (s.mprotect p a n v armed) = firstBroken
      (mprotectTable s p a n v ++ [(armed && changesKind s p a n v, .injectedFault)]) := by
  unfold State.mprotect mprotectTable stateRows
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine rows (range_rows a n) fun _ h1 => check (protection_row v) fun _ hv =>
    rows (reference_rows s p) fun i hi => ?_
  obtain ⟨h1, h2, h3, h4, h5⟩ := checkRange_ok.1 h1
  obtain ⟨rfl, f⟩ := resolved h hi
  refine rows (region_rows f.shape.rows a n) fun r hr => ?_
  obtain ⟨hr, hc, -⟩ := (checkRegion_ok f.shape.rows h1).1 hr
  refine check (row_error Iff.rfl) fun _ he => check (live_row f.shape.rows hr hc) fun _ _ =>
    check (idle_row _) fun _ _ => check (committed_row h1 h3) fun _ _ => ?_
  have k := next_changes (n := n) (List.pairwise_map.1 f.shape.pages) h1 (checkProtection_ok.1 hv)
    (checkExecute_ok.1 he) r.start
  cases o : (s.spaceAt p.slot.toNat).next (·.kind != protectionKind v) r.start (pageOf a.toNat)
    (pageOf a.toNat + n.toNat) with
  | none => rw [k.1 o, Bool.and_false]; rfl
  | some w =>
    have : changesKind s p a n v = true := by
      rw [← Bool.not_eq_false, ← k, o]
      exact nofun
    rw [this, Bool.and_true]
    exact guard Iff.rfl fun _ => rfl

/-- An `mprotect` that no row refuses and that changes no page gives its result at once. -/
theorem mprotect_same (h : s.Holds) (p : ObjectRef) (a n v : UInt64) (armed : Bool)
    (h1 : firstBroken (mprotectTable s p a n v) = none) (h2 : changesKind s p a n v = false) :
    s.mprotect p a n v armed = .ok (s, .done) := by
  have k := mprotect_rows h p a n v false
  have k' : firstBroken (mprotectTable s p a n v ++ [(false, .injectedFault)]) = none := by
    unfold firstBroken at h1 ⊢
    rw [List.find?_append, Option.map_or, h1]
    rfl
  rw [Bool.false_and, k'] at k
  cases e : s.mprotect p a n v false with
  | error => rw [e] at k; cases k
  | ok g =>
    obtain ⟨c1, c2, i, hi, r, c3, c4, c5, c6, c7, o⟩ := mprotect_iff.1 e
    obtain ⟨rfl, f⟩ := resolved h hi
    have hn := (next_changes (List.pairwise_map.1 f.shape.pages) (checkRange_ok.1 c1).1
      (checkProtection_ok.1 c2) (checkExecute_ok.1 c4) r.start).2 h2
    exact mprotect_iff.2 ⟨c1, c2, _, hi, r, c3, c4, c5, c6, c7, .inl ⟨hn, rfl⟩⟩

/-- `release` follows its table. -/
theorem release_rows (h : s.Holds) (p : ObjectRef) (a : UInt64) (armed : Bool) :
    errorOf (s.release p a armed) =
      firstBroken (releaseTable s p a ++ [(armed, .injectedFault)]) := by
  unfold State.release releaseTable
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine rows (start_rows a) fun _ _ => rows (reference_rows s p) fun i hi => ?_
  obtain ⟨rfl, -⟩ := resolved h hi
  refine check ?_ fun r _ => check (idle_row _) fun _ _ => guard Iff.rfl fun _ => ?_
  · unfold Regions.checkStarting Regions.startingAt
    cases k : (s.spaceAt p.slot.toNat).head.regions.find? (·.start == a.toNat) with
    | none => rw [List.any_eq_false.2 (List.find?_eq_none.1 k)]; rfl
    | some r =>
      rw [List.any_eq_true.2 ⟨r, List.mem_of_find?_eq_some k, List.find?_some k⟩]
      rfl
  · split <;> rfl

/-- `acknowledge` refuses a reference that does not resolve and a slot without a plan in flight. -/
theorem acknowledge_rows (h : s.Holds) (p : ObjectRef) :
    errorOf (s.acknowledge p) = firstBroken (referenceRows s p ++
      [((s.spaceAt p.slot.toNat).head.cursor == none, .invalidState)]) := by
  unfold State.acknowledge
  refine rows (reference_rows s p) fun i hi => ?_
  obtain ⟨rfl, -⟩ := resolved h hi
  cases c : (s.spaceAt p.slot.toNat).head.cursor with
  | none => rfl
  | some cu =>
    obtain ⟨s', step, k⟩ := acknowledge_total h hi (by unfold Regions.inFlight; rw [c]; rfl)
    have k := congrArg errorOf k
    unfold State.acknowledge at k
    simp only [hi, bind, Except.bind, c] at k
    exact k

/-- `revoke_step` refuses a reference that does not resolve and a slot with a plan in flight. -/
theorem revokeStep_rows (h : s.Holds) (p : ObjectRef) :
    errorOf (s.revokeStep p) = firstBroken (referenceRows s p ++
      [((s.spaceAt p.slot.toNat).head.cursor != none, .invalidState)]) := by
  unfold State.revokeStep
  refine rows (reference_rows s p) fun i hi => ?_
  obtain ⟨rfl, -⟩ := resolved h hi
  refine check (idle_row _) fun _ _ => ?_
  split <;> rfl

/-! ## `check_config` -/

/-- A field of a record as the statement reads it. -/
theorem field_eq (l : List UInt8) (o : Nat) : fieldAt l o = (le32 l o).toNat := by
  have h0 := (l.getD o 0).toNat_lt
  have h1 := (l.getD (o + 1) 0).toNat_lt
  have h2 := (l.getD (o + 2) 0).toNat_lt
  have h3 := (l.getD (o + 3) 0).toNat_lt
  unfold fieldAt le32
  rw [UInt32.toNat_ofNat_of_lt' (by show _ < 2 ^ 32; omega)]
  show (l.getD o 0).toNat + 0x100 * (l.getD (o + 1) 0).toNat +
    0x10000 * (l.getD (o + 2) 0).toNat + 0x1000000 * (l.getD (o + 3) 0).toNat = _
  omega

/-- `check_config` refuses what `configRefused` states, and gives the `Config` of every other
record. -/
theorem config_rows (l : List UInt8) (m : UInt32) :
    if configRefused l then checkConfig l m = .error .invalidConfiguration
    else ∃ c, checkConfig l m = .ok c ∧ configOf l m c = true := by
  unfold configRefused checkConfig configOf
  simp only [field_eq]
  by_cases hl : l.length < 64
  · rw [show Part.decode l = none from ite_eq_left hl, decide_eq_true hl]
    simp
  rw [show Part.decode l = some _ from ite_eq_right hl, decide_eq_false hl]
  simp only [Bool.false_or]
  generalize le32 l 48 = r, le32 l 52 = c, le32 l 56 = f, le32 l 60 = d
  have k : (r.toNat == 0 || c.toNat == 0 || f.toNat == 0 || decide (4194304 < f.toNat) ||
      d.toNat != 0) = !((Part.mk r c f d).check2 && (Part.mk r c f d).check3) := by
    have hd : d = 0 ↔ d.toNat = 0 := by rw [← UInt32.toNat_inj]; rfl
    unfold Part.check2 Part.check3
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne, Bool.not_eq_true',
      ← Bool.not_eq_true, Bool.and_eq_true, hd]
    simp only [MAX_POOL_PAGES]
    omega
  rw [k]
  cases (Part.mk r c f d).check2 <;> cases (Part.mk r c f d).check3
  · simp
  · simp
  · simp
  · refine ⟨_, rfl, ?_⟩
    simp only [beq_self_eq_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
    simp only [metadataPages, FRAME_BYTES, HEAD_BYTES, PAGE_SIZE]
    omega

end Krepi.Proofs.Vm.ErrorLemmas
