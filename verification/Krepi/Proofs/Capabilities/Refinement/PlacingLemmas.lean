module

public import Krepi.Statements.Capabilities.Derivation
public import Krepi.Statements.Capabilities.Transfer
public import Krepi.Proofs.Capabilities.Refinement.PlacingPlanLemmas
public import Krepi.Proofs.Capabilities.Refinement.CountsLemmas
public import Krepi.Proofs.Capabilities.Refinement.WritingLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Objects.TableLemmas
import Krepi.Proofs.Capabilities.CapTableLemmas
import Krepi.Proofs.Capabilities.CapFrameLemmas

/-!
# Capabilities: the filling of an entry in the code

The writes of `placing.rs` as one call makes them, and the four entries that
fill an entry.

- `count_one_eq`, `fill_eq` and `place_eq` give the value on every path, also
  after a staging that failed, without a copy and with a full list of counts:
  that of the single writes one after the other (`placeThen`).
- `run_graft` and `run_count_one` give the state after the writes, and
  `place_spec` relates `Tables::place` on a plan to the filling of the plan of
  the specification.
- `tables_install_spec`, `tables_derive_spec`, `tables_copy_spec` and
  `tables_reserve_spec` prove `TablesInstall`, `TablesDerive`, `TablesCopy`
  and `TablesReserve`.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Capabilities Krepi.Spec.Capabilities
open Krepi.Spec.Objects (Pool WriteSet)
open Krepi.Statements Krepi.Statements.Capabilities
open Krepi.Statements.Capabilities.Objects (refOf kindOf poolOf slotOf tableOf keyOf)
open Krepi.Proofs.Objects (resolve_ok slot?_eq_some_iff mem_pool_all)
open Krepi.Proofs.Objects.Refinement
open Krepi.Proofs.Capabilities.PlaceLinkLemmas (prevOf firstOf)
open Krepi.Proofs.Capabilities.CapFrameLemmas (sameSlots_withRecord)
open Krepi.Proofs.Capabilities.ReserveLemmas (reservedState reservedState_filled)

namespace Krepi.Proofs.Capabilities.Refinement

/-! ## The writes of a call, on every path -/

section Functions

/-- The write `f` after the write `y`, unless that failed. -/
def placeThen (y : Written) (f : objects.WriteSet → Written) : Written :=
  match y with
  | (.Ok _, ws) => f ws
  | (.Err e, ws) => (.Err e, ws)

variable (C : capabilities.Changes) (k : objects.ObjectKind) (i : U32) (stored : Option U64)

/-- The count of the object of an entry of kind `k` as a filling reads it. -/
def countNow : U64 :=
  ((changesIn C).find? (isChange (poolOf (poolIn k)) i.val)).elim (stored.getD 0#u64) (·.count)

/-- `count_one`: the count with one more, nothing for a reply; `WriteSetFull` without a place. -/
def countOne : core.result.Result Unit capabilities.CapabilityError × capabilities.Changes :=
  if kindOf k == .reply then (.Ok (), C)
  else if placeFor C (poolIn k) i < 64 then
    (.Ok (), withCount C (poolIn k) i (scalarOf .U64 ((countNow C k i stored).val + 1)))
  else (.Err (.Object .WriteSetFull), C)

variable {C k i stored}

theorem count_one_eq (h : (countNow C k i stored).val < 2 ^ 64 - 1) :
    capabilities.placing.count_one C k i stored = ok (countOne C k i stored) := by
  have hc : capabilities.counts.current C (poolIn k) i stored = ok (countNow C k i stored) :=
    current_eq C (poolIn k) i stored
  obtain ⟨n, hn, vn⟩ := spec_iff.mp
    (U64.add_spec (x := countNow C k i stored) (y := 1#u64) (by scalar_tac))
  unfold capabilities.placing.count_one countOne
  rw [same_kind_eq, bind_ok, show kindOf objects.ObjectKind.Reply = .reply from rfl]
  cases kindOf k == .reply
  · simp only [Bool.false_eq_true, ↓reduceIte, object_pool_eq, hc, hn, change_eq, bind_ok,
      ← eq_scalarOf (show n.val = (countNow C k i stored).val + 1 from vn)]
  · rfl

/-- The writes of a filling on the entries: the new one, its previous sibling and the parent. -/
def graftIn (ws : objects.WriteSet) (p : capabilities.placing.Placement) : Written :=
  placeThen (writeEntry ws p.reference p.entry) fun ws =>
  placeThen (writeLink ws p.entry.previous .Next p.reference) fun ws =>
  placeThen (writeLink ws p.parent .LastChild p.reference) fun ws =>
  placeThen (if p.sibling then (.Ok (), ws) else writeLink ws p.parent .FirstChild p.reference)
    fun ws =>
  if entryStateOf p.entry.state == .reservedMove then writeLink ws p.parent .Moving p.reference
  else (.Ok (), ws)

/-- `fill`: the first error of the plan, the stages, the charge, the writes on the entries and the
count, each with what was written before it; the reference of the new entry otherwise. -/
def fillIn (ws : objects.WriteSet) (C : capabilities.Changes)
    (plan : core.result.Result capabilities.placing.Placement capabilities.CapabilityError)
    (staged : List (core.result.Result Unit objects.ObjectError)) (stored : Option U64) :
    core.result.Result capabilities.EntryRef capabilities.CapabilityError ×
      objects.WriteSet × capabilities.Changes :=
  match plan with
  | .Err e => (.Err e, ws, C)
  | .Ok p =>
    match placeThen (allStaged staged, ws) fun ws =>
        placeThen (writeCharge ws p.reference.process) (graftIn · p) with
    | (.Err e, ws) => (.Err e, ws, C)
    | (.Ok _, ws) =>
      (mapOk (fun _ => p.reference) (countOne C p.entry.kind p.entry.object.slot stored).1, ws,
        (countOne C p.entry.kind p.entry.object.slot stored).2)

variable {plan : core.result.Result capabilities.placing.Placement capabilities.CapabilityError}

theorem fill_eq (ws : objects.WriteSet)
    (staged : Slice (core.result.Result Unit objects.ObjectError))
    (h : ∀ p, plan = .Ok p →
      (countNow C p.entry.kind p.entry.object.slot stored).val < 2 ^ 64 - 1) :
    capabilities.placing.fill ws C plan staged stored =
      ok (fillIn ws C plan staged.val stored) := by
  unfold capabilities.placing.fill
  rcases plan with p | e
  swap
  · rfl
  simp only [all_staged_eq, charge_eq, write_eq, link_eq, is_move_eq, count_one_eq (h p rfl),
    bind_ok, fillIn, graftIn]
  rcases allStaged staged.val with _ | e <;>
    simp only [branch_ok, branch_err, from_residual_err, bind_ok, placeThen]
  rcases writeCharge ws p.reference.process with ⟨_ | e, ws⟩ <;>
    simp only [uncurry_apply_pair, branch_ok, branch_err, from_residual_err, bind_ok]
  rcases writeEntry ws p.reference p.entry with ⟨_ | e, ws⟩ <;>
    simp only [uncurry_apply_pair, branch_ok, branch_err, from_residual_err, bind_ok]
  rcases writeLink ws p.entry.previous .Next p.reference with ⟨_ | e, ws⟩ <;>
    simp only [uncurry_apply_pair, branch_ok, branch_err, from_residual_err, bind_ok]
  rcases writeLink ws p.parent .LastChild p.reference with ⟨_ | e, ws⟩ <;>
    simp only [uncurry_apply_pair, branch_ok, branch_err, from_residual_err, bind_ok]
  cases p.sibling
  on_goal 1 => rcases writeLink ws p.parent .FirstChild p.reference with ⟨_ | e, ws⟩
  all_goals
    simp only [uncurry_apply_pair, branch_ok, branch_err, from_residual_err, bind_ok,
      Bool.false_eq_true, ↓reduceIte]
  all_goals
    rcases countOne C p.entry.kind p.entry.object.slot stored with ⟨_ | e, C'⟩ <;>
    cases entryStateOf p.entry.state == .reservedMove <;>
    simp only [uncurry_apply_pair, branch_ok, branch_err, from_residual_err, bind_ok, mapOk,
      Bool.false_eq_true, ↓reduceIte]
  all_goals
    rcases writeLink ws p.parent .Moving p.reference with ⟨_ | e, ws⟩ <;>
    simp only [uncurry_apply_pair, branch_ok, branch_err, from_residual_err, bind_ok]

/-- One stage of a call: its result and the buffer after it. -/
def placing_stage (t : objects.ObjectTable) (ws : objects.WriteSet) (k : objects.WriteKey) :
    core.result.Result Unit objects.ObjectError × objects.WriteSet :=
  if keyOf k ∈ keysOf ws then (.Ok (), ws)
  else if 64 ≤ ws.len.val then (.Err .WriteSetFull, ws) else (.Ok (), pushItem t ws k)

/-- The stages of a list of keys, each made whatever the ones before it gave. -/
def placing_stages (t : objects.ObjectTable) : objects.WriteSet → List objects.WriteKey →
    List (core.result.Result Unit objects.ObjectError) × objects.WriteSet
  | ws, [] => ([], ws)
  | ws, k :: ks =>
    ((placing_stage t ws k).1 :: (placing_stages t (placing_stage t ws k).2 ks).1,
      (placing_stages t (placing_stage t ws k).2 ks).2)

/-- `Tables::place`: the stages of the keys of the plan, then the filling. -/
def placeIn (T : capabilities.Tables) (t : objects.ObjectTable) (ws : objects.WriteSet) (p : U32)
    (plan : core.result.Result capabilities.placing.Placement capabilities.CapabilityError) :
    core.result.Result capabilities.EntryRef capabilities.CapabilityError ×
      capabilities.Tables × objects.WriteSet :=
  let y := placing_stages t ws (keysIn p plan)
  let z := fillIn y.2 T.changes plan y.1 (countIn t (countedIn plan).1 (countedIn plan).2.val)
  (z.1, { T with changes := z.2.2 }, z.2.1)

theorem placing_index {α : Type} {n : Usize} (v : Array α n) (i : Usize) {x : α}
    (h : v.val[i.val]? = some x) : Array.index_usize v i = ok x := by
  obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.1 h
  exact index_usize_eq v i hl

/-- What a filling reads of a count is what a write entry reads. -/
theorem countNow_val (T : capabilities.Tables) (t : objects.ObjectTable) (k : objects.ObjectKind)
    (i : U32) : (countNow T.changes k i (countIn t (poolIn k) i.val)).val =
      readCount T t (poolOf (poolIn k)) i.val := by
  have h := current_spec (poolIn k) i T t
  rwa [current_eq, spec_ok] at h

theorem place_eq (hU : Usize64) (T : capabilities.Tables) (t : objects.ObjectTable)
    (ws : objects.WriteSet) (o : objects.ObjectRef) (h : ∀ p, plan = .Ok p →
      readCount T t (poolOf (poolIn p.entry.kind)) p.entry.object.slot.val < 2 ^ 64 - 1) :
    capabilities.Tables.place T t ws o plan = ok (placeIn T t ws o.slot plan) := by
  obtain ⟨a, ha, va⟩ := spec_iff.mp (placing_keys_spec plan o.slot)
  obtain ⟨k0, k1, k2, k3, k4, hk⟩ :
      ∃ k0 k1 k2 k3 k4, keysIn o.slot plan = [k0, k1, k2, k3, k4] := by
    cases plan <;> exact ⟨_, _, _, _, _, rfl⟩
  have hs : ∀ ws k, objects.write_set.WriteSet.stage ws t k = ok (placing_stage t ws k) :=
    fun ws k => stage_eq ws t k hU
  rcases hq : countedIn plan with ⟨q, j⟩
  have hc : ∀ p, plan = .Ok p → (countNow T.changes p.entry.kind p.entry.object.slot
      (countIn t q j.val)).val < 2 ^ 64 - 1 := by
    rintro p rfl
    cases hq
    exact Nat.lt_of_le_of_lt (Nat.le_of_eq (countNow_val T t _ _)) (h p rfl)
  rcases h0 : placing_stage t ws k0 with ⟨r0, w0⟩
  rcases h1 : placing_stage t w0 k1 with ⟨r1, w1⟩
  rcases h2 : placing_stage t w1 k2 with ⟨r2, w2⟩
  rcases h3 : placing_stage t w2 k3 with ⟨r3, w3⟩
  rcases h4 : placing_stage t w3 k4 with ⟨r4, w4⟩
  have hf := fill_eq w4 (Array.to_slice (Array.make 5#usize [r0, r1, r2, r3, r4])) hc
  rw [show (Array.to_slice (Array.make 5#usize [r0, r1, r2, r3, r4])).val =
    [r0, r1, r2, r3, r4] from rfl] at hf
  rcases hz : fillIn w4 T.changes plan [r0, r1, r2, r3, r4] (countIn t q j.val) with ⟨r, w, C⟩
  rw [hk] at va
  rw [hz] at hf
  unfold capabilities.Tables.place
  simp only [ha, placing_index a 0#usize (by rw [va]; rfl),
    placing_index a 1#usize (by rw [va]; rfl), placing_index a 2#usize (by rw [va]; rfl),
    placing_index a 3#usize (by rw [va]; rfl), placing_index a 4#usize (by rw [va]; rfl), hs,
    h0, h1, h2, h3, h4, placing_counted_eq, hq, capability_count_eq, hf, lift, bind_ok,
    uncurry_apply_pair, placeIn, hk, placing_stages, hz]

end Functions

/-! ## The state after the writes -/

variable {t : objects.ObjectTable} {ws₀ ws ws' : objects.WriteSet}
  {staged changed : List Krepi.Spec.Objects.Key} {T T' : capabilities.Tables} {s u : State}
  {o : objects.ObjectRef} {i : Nat} {p : capabilities.placing.Placement} {c : Capability}
  {P : EntryRef}

/-- One more for the object of an entry of kind `k`. -/
theorem run_count_one (h : Run t ws₀ staged changed T ws s) {k : objects.ObjectKind}
    {r : objects.ObjectRef} (hk : keyOf (.Slot (poolIn k) r.slot) ∈ staged)
    (hv : kindOf k ≠ .vmRegion) (hi : r.slot.val < (s.counts.get (poolOf (poolIn k))).length)
    (hn : s.countAt (poolOf (poolIn k)) r.slot.val < 2 ^ 64 - 1) :
    ∃ C, countOne T.changes k r.slot (countIn t (poolIn k) r.slot.val) = (.Ok (), C) ∧
      Run t ws₀ staged changed { T with changes := C } ws (s.addCount (refOf r) (kindOf k)) := by
  by_cases hr : kindOf k = .reply
  · refine ⟨T.changes, by rw [countOne, hr]; rfl, ?_⟩
    rw [hr]; exact h
  · have hs : s.addCount (refOf r) (kindOf k) = s.setCount (poolOf (poolIn k)) r.slot.val
        (s.countAt (poolOf (poolIn k)) r.slot.val + 1) := by
      rw [← refOf_slot_toNat]
      cases k <;> first | rfl | exact absurd rfl hr | exact absurd rfl hv
    obtain ⟨B, hB, hb, hl⟩ := run_changes h
    obtain ⟨hp, hw⟩ := changesShaped_withCount (p := poolIn k) (i := r.slot) hB hl
      (hb ▸ h.held hk)
    have hc : (countNow T.changes k r.slot (countIn t (poolIn k) r.slot.val)).val =
        s.countAt (poolOf (poolIn k)) r.slot.val :=
      (countNow_val T t k r.slot).trans (h.tables.count_eq _ _)
    obtain ⟨n, vn⟩ : ∃ n : U64, n.val = s.countAt (poolOf (poolIn k)) r.slot.val + 1 :=
      ⟨_, scalarOf_val (Nat.add_lt_of_lt_sub hn)⟩
    refine ⟨withCount T.changes (poolIn k) r.slot n, by
      rw [countOne, ite_eq_right (by simpa using hr), ite_eq_left hp, hc, ← eq_scalarOf vn], ?_⟩
    rw [hs, ← vn]
    exact run_setCount (T' := { T with changes := withCount T.changes (poolIn k) r.slot n }) h hi
      rfl (readCount_withCount T t n hp) hb (hw n)

/-- The writes on the entries, from a state `u` in which each finds its reference. -/
theorem run_graft (h : Run t ws₀ staged changed T ws u) (v : PlanVal s (refOf o) i p (c, P))
    (hi : (placeRef s (refOf o) i).key = .entry (refOf o).slot.toNat i)
    (hs : PlaceSteps u (refOf o).slot.toNat i (placeEntry s (refOf o) i c P)
      (placeRef s (refOf o) i) P p.sibling)
    (hk : ∀ k ∈ keysIn o.slot (.Ok p), keyOf k ∈ staged ∧ keyOf k ∈ changed) :
    ∃ ws', graftIn ws p = (.Ok (), ws') ∧ Run t ws₀ staged changed T ws'
      (putMoving u (refOf o).slot.toNat i (placeEntry s (refOf o) i c P) (placeRef s (refOf o) i) P
        p.sibling (decide (c.state = .reservedMove))) := by
  have hv : entryRefOf p.entry.previous = prevOf s P := v.entry.previous
  have hp : entryRefOf p.parent = P := v.parent
  have hm : (entryStateOf p.entry.state == .reservedMove) = decide (c.state = .reservedMove) := by
    rw [v.entry.state]; exact beq_eq_decide ..
  have k1 := hk (entryKey p.reference) (List.mem_cons_self ..)
  have k2 : (entryRefOf p.parent).isNone = true ∨
      keyOf (entryKey p.parent) ∈ staged ∧ keyOf (entryKey p.parent) ∈ changed := by
    cases hn : (entryRefOf p.parent).isNone
    · exact .inr (hk _ (by simp [keysIn, hn]))
    · exact .inl rfl
  have k3 : (entryRefOf p.entry.previous).isNone = true ∨ keyOf (entryKey p.entry.previous) ∈
      staged ∧ keyOf (entryKey p.entry.previous) ∈ changed := by
    cases hn : (entryRefOf p.entry.previous).isNone
    · exact .inr (hk _ (by simp [keysIn, hn]))
    · exact .inl rfl
  obtain ⟨e₀, he⟩ := hs.entry
  obtain ⟨w1, e1, h1⟩ := run_write h (v.reference ▸ hi) k1 he v.entry
  obtain ⟨w2, e2, h2⟩ := run_link (other := p.reference) h1 .Next (hv ▸ hs.next) k3
  rw [hv, v.reference] at h2
  obtain ⟨w3, e3, h3⟩ := run_link (other := p.reference) h2 .LastChild (hp ▸ hs.last) k2
  rw [hp, v.reference] at h3
  obtain ⟨w4, e4, h4⟩ : ∃ w4, (if p.sibling then (.Ok (), w3)
      else writeLink w3 p.parent .FirstChild p.reference) = (.Ok (), w4) ∧
      Run t ws₀ staged changed T w4 (putFirst u (refOf o).slot.toNat i
        (placeEntry s (refOf o) i c P) (placeRef s (refOf o) i) P p.sibling) := by
    have hf := hs.first
    cases p.sibling
    · obtain ⟨w4, e4, h4⟩ := run_link (other := p.reference) h3 .FirstChild (hp ▸ hf) k2
      rw [hp, v.reference] at h4
      exact ⟨w4, e4, h4⟩
    · exact ⟨w3, rfl, h3⟩
  simp only [graftIn, e1, e2, e3, e4, placeThen, hm]
  cases decide (c.state = .reservedMove)
  · exact ⟨w4, rfl, h4⟩
  · obtain ⟨w5, e5, h5⟩ := run_link (other := p.reference) h4 .Moving (hp ▸ hs.moving) k2
    rw [hp, v.reference] at h5
    exact ⟨w5, e5, h5⟩

theorem placing_stages_of (hU : Usize64) (ks : List objects.WriteKey) :
    ∀ {ws : objects.WriteSet}, Stages t ws ks ws' →
      placing_stages t ws ks = (List.replicate ks.length (.Ok ()), ws') := by
  induction ks with
  | nil => exact fun h => congrArg _ (Eq.symm h)
  | cons k ks ih =>
    rintro ws ⟨u, hu, h⟩
    rw [stage_eq ws t k hU, ok.injEq] at hu
    replace hu : placing_stage t ws k = (.Ok (), u) := hu
    rw [placing_stages, hu, ih h]
    rfl

theorem allStaged_replicate (n : Nat) : allStaged (List.replicate n (.Ok ())) = .Ok () := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

/-! ## `Tables::place` -/

/-- `Tables::place` on a plan that agrees with a plan of the specification: its error with the
process slot staged alone; the filling; or the error of the charge, with every key staged. The
plan has no error that `object` carries, and `keys` holds the write set of the filling. -/
theorem place_spec (hU : Usize64) {B : WriteSet} (hB : StateRepr T t ws B s) {keys : List Key}
    (hroom : Room B o.slot.val keys) (hw : s.WellFormed) (hc : s.Counted)
    {plan : core.result.Result capabilities.placing.Placement capabilities.CapabilityError}
    {e : Except CapabilityError (Capability × EntryRef)}
    (hv : Agrees (PlanVal s (refOf o) i) errorOf plan e) (hx : ∀ x, e ≠ .error (.object x))
    (hn : keys = [] ∨ .record (refOf o).slot.toNat ∈ keys)
    (hP : ∀ c P, e = .ok (c, P) →
      Placing s (refOf o) i c P ∧ keys = s.placeKeys (refOf o) i c P) :
    capabilities.Tables.place T t ws o plan ⦃ r T' ws' =>
      Wrote (fun a b => entryRefOf a = b ∧ b.slot.toNat = i) T t ws s o.slot.val keys
        (e.bind fun y => filling s (refOf o) i y.1 y.2) r T' ws' ⦄ := by
  have hr := run_start hB
  have hE := place_eq (plan := plan) hU T t ws o fun p _ => by
    rw [hr.tables.count_eq]; exact Nat.lt_of_le_of_lt (count_le hw hc _ _) (by decide)
  have hst := run_stages hU (roomFor_of_room hB.buffer_eq hroom) (keysIn o.slot plan) hr
    (fun _ h => absurd h List.not_mem_nil)
  rw [refOf_slot_toNat] at hn
  rcases plan with p | x
  swap
  · have he := agrees_err_iff.mp hv
    obtain ⟨w, h1, h2⟩ := hst fun k hk => by
      rw [List.eq_of_mem_replicate hk]; exact process_mem_staged hn
    have hz : placeIn T t ws o.slot (.Err x) = (.Err x, T, w) := by
      rw [placeIn, placing_stages_of hU _ h1]; rfl
    rw [he] at hx ⊢
    refine spec_of_eq (hE.trans (congrArg ok hz)) (wrote_err rfl (fun o h => hx o (h ▸ rfl))
      (run_congr h2 (fun k => ?_) fun _ => id))
    simp only [keysIn, List.map_replicate, List.append_nil, List.mem_replicate, List.mem_singleton]
    exact ⟨(·.2), fun h => ⟨by decide, h⟩⟩
  obtain ⟨⟨c, P⟩, rfl, v⟩ := agrees_ok_iff.mp hv
  obtain ⟨hp, rfl⟩ := hP c P rfl
  obtain ⟨sl, hsl⟩ := hp.object
  obtain ⟨q, hq, -, hslot, -⟩ := resolve_ok hsl
  have hkind : kindOf p.entry.kind = c.kind := v.entry.kind
  have hvm : kindOf p.entry.kind ≠ .vmRegion := fun h' => by
    rw [← hkind, h'] at hq; cases hq
  have hq' := pool?_objectKind hvm
  obtain rfl := Option.some.inj ((hkind ▸ hq').symm.trans hq)
  have hS : stagedKeys o.slot.val (s.placeKeys (refOf o) i c P) =
      (s.placeKeys (refOf o) i c P).map itemKey := rfl
  have hK : ∀ k, k ∈ (keysIn o.slot (.Ok p)).map keyOf ↔
      k ∈ (s.placeKeys (refOf o) i c P).map itemKey := fun k => by
    rw [keysIn_plan v, List.mem_map, List.mem_map]
    exact exists_congr fun a => and_congr_left' (hp.mem_placeKeys hq a).symm
  obtain ⟨w, h1, h2⟩ := hst fun k hk => hS ▸ (hK _).1 (List.mem_map_of_mem hk)
  have h3 : ∀ C, (∀ k ∈ [], k ∈ C) → Run t ws (stagedKeys o.slot.val (s.placeKeys (refOf o) i c P))
      C T w s := fun C hC => run_congr h2 (fun k => by rw [List.append_nil, hK, hS]) hC
  have hkm : ∀ k ∈ keysIn o.slot (.Ok p),
      keyOf k ∈ stagedKeys o.slot.val (s.placeKeys (refOf o) i c P) ∧
        keyOf k ∈ (s.placeKeys (refOf o) i c P).map itemKey := fun k hk =>
    have hm := (hK _).1 (List.mem_map_of_mem hk)
    ⟨hS ▸ hm, hm⟩
  have hb : P.isNone = true ∨ p.sibling = firstOf s P := by
    have h' : p.sibling = (!P.isNone && firstOf s P) := v.sibling
    cases hn : P.isNone
    · exact .inr (by rw [h', hn, Bool.not_false, Bool.true_and])
    · exact .inl rfl
  have hproc : p.reference.process = o.slot := word32_inj.1 (congrArg EntryRef.process v.reference)
  have hch := run_charge (h3 _ fun _ h => absurd h List.not_mem_nil) (p := o.slot)
    (hkm (.Slot .Process o.slot) (by simp [keysIn]))
  have hf := filling_writes (s := s) (proc := refOf o) (i := i) (c := c) hb
  show spec _ (uncurry' _)
  cases hu : s.charge o.slot.val with
  | error y =>
    rw [hu] at hch
    rw [refOf_slot_toNat, hu] at hf
    obtain ⟨x, hx1, hx2⟩ := hch
    obtain ⟨-, y', rfl⟩ := filling_error hf
    have hz : placeIn T t ws o.slot (.Ok p) = (.Err x, T, w) := by
      rw [placeIn, placing_stages_of hU _ h1]
      simp only [fillIn, allStaged_replicate, placeThen, hproc, hx1]
    refine spec_of_eq (hE.trans (congrArg ok hz)) ?_
    show Wrote _ _ _ _ _ _ _ (filling s (refOf o) i c P) _ _ _
    rw [hf]
    exact wrote_err_object hx2 (h3 [] fun _ => id)
  | ok u =>
    rw [hu] at hch
    rw [refOf_slot_toNat, hu, ← refOf_slot_toNat] at hf
    obtain ⟨w1, e1, r1⟩ := hch
    obtain ⟨-, htab, hcnt⟩ := sameSlots_withRecord hu
    obtain ⟨w2, e2, r2⟩ := run_graft r1 v hp.key_ref (hp.steps htab p.sibling) hkm
    have hco : ∀ e' R b' m, (putMoving u (refOf o).slot.toNat i e' R P b' m).counts = s.counts :=
      fun e' R b' m => (putMoving_counts ..).trans hcnt
    have hob : refOf p.entry.object = c.object := v.entry.object
    obtain ⟨C, e3, r3⟩ := run_count_one r2 (k := p.entry.kind) (r := p.entry.object)
      (hkm (.Slot (poolIn p.entry.kind) p.entry.object.slot) (by simp [keysIn])).1 hvm (by
        rw [hco, hw.2.2.2.1 _ (mem_pool_all _), ← refOf_slot_toNat, hob]
        exact (slot?_eq_some_iff.1 hslot).1) (by
        rw [State.countAt, hco]
        exact Nat.lt_of_le_of_lt (count_le hw hc _ _) (by decide))
    rw [hob, hkind] at r3
    have hz : placeIn T t ws o.slot (.Ok p) = (.Ok p.reference, { T with changes := C }, w2) := by
      rw [placeIn, placing_stages_of hU _ h1]
      simp only [fillIn, allStaged_replicate, placeThen, hproc, countedIn, e1, e2, e3, mapOk]
    refine spec_of_eq (hE.trans (congrArg ok hz)) ?_
    show Wrote _ _ _ _ _ _ _ (filling s (refOf o) i c P) _ _ _
    rw [hf]
    exact wrote_ok ⟨v.reference, (Key.entry.inj hp.key_ref).2⟩ r3

/-! ## The entries -/

section Entries

variable {α α' β β' : Type} {rel : α → β → Prop} {rel' : α' → β' → Prop} {f : α → α'} {g : β → β'}
  {n : Nat} {keys : List Key} {e : Except CapabilityError (State × β)}
  {e' : Except CapabilityError (State × β')} {r : core.result.Result α capabilities.CapabilityError}
  {r' : core.result.Result α' capabilities.CapabilityError}

/-- What a call wrote, with other values that are related. -/
theorem wrote_map (h : Wrote rel T t ws s n keys e r T' ws')
    (hr : ∀ a b, rel a b → rel' (f a) (g b)) (he : e' = e.map fun z => (z.1, g z.2))
    (hr' : r' = mapOk f r) : Wrote rel' T t ws s n keys e' r' T' ws' := by
  subst he hr'
  rcases r with a | x <;> rcases e with y | ⟨u, b⟩
  · exact False.elim h.1
  · exact ⟨⟨hr a b h.1.1, h.1.2⟩, h.2⟩
  · exact h
  · exact False.elim h.1

theorem placing_map_id (e : Except CapabilityError (State × β)) :
    (e.map fun z => (z.1, id z.2)) = e := by rcases e with _ | _ <;> rfl

/-- The handle of the entry of a filling. -/
theorem wrote_handle {i : Nat} {E : Except CapabilityError (Capability × EntryRef)}
    {F : Capability × EntryRef → Except CapabilityError (State × EntryRef)}
    {e : Except CapabilityError (State × UInt64)}
    {r : core.result.Result capabilities.EntryRef capabilities.CapabilityError}
    (h : Wrote (fun a b => entryRefOf a = b ∧ b.slot.toNat = i) T t ws s n keys (E.bind F) r T' ws')
    (he : e = E.bind fun y => (F y).map fun z => (z.1, Handle.make i z.2.generation.toNat)) :
    Wrote (word64 · = ·) T t ws s n keys e (mapOk handleIn r) T' ws' := by
  refine wrote_map (g := fun b => Handle.make i b.generation.toNat) h ?_ ?_ rfl
  · rintro a _ ⟨rfl, rfl⟩; exact word64_handleIn a
  · rw [he]; cases E <;> rfl

variable {B : WriteSet}

/-- The source of a derivation, a copy or a reservation, and the slot of its object. -/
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

theorem reserveKeys_record {caller holder : Krepi.Spec.Objects.ObjectRef} {source slot : UInt64} :
    s.reserveKeys caller source holder slot = [] ∨
      .record holder.slot.toNat ∈ s.reserveKeys caller source holder slot := by
  unfold State.reserveKeys
  split
  · exact .inr (List.mem_append_right _ (List.mem_singleton.2 rfl))
  · exact .inl rfl

theorem tables_install_spec : TablesInstall := by
  intro hU T t ws B s process slot k reference rights record keys hB hroom hw hc
  obtain ⟨x, hx, vx⟩ := spec_iff.mp (resolve_spec t reference (objectKindIn k))
  rw [kindOf_objectKindIn] at vx
  obtain ⟨y, hy, vy⟩ := spec_iff.mp (object_spec ws reference ⟨B, hB⟩ vx)
  obtain ⟨p, hp, vp⟩ := spec_iff.mp (install_spec hU (reads_of_run (run_start hB)) process slot k
    reference rights record vy)
  obtain ⟨⟨r, T', ws'⟩, hz, vz⟩ := spec_iff.mp (place_spec hU hB hroom hw hc vp installPlan_error
    (.inr (List.mem_append_right _ (List.mem_singleton.2 rfl)))
    fun c P h => ⟨(installPlan_placing hw h).1, (installPlan_placing hw h).2.2⟩)
  unfold capabilities.Tables.install
  simp only [entries_eq, stored_eq, object_kind_eq, hx, hy, hp, hz, handle_eq, uncurry_apply_pair,
    bind_ok, spec_ok]
  exact wrote_handle vz state_install_eq

theorem tables_derive_spec : TablesDerive := by
  intro hU T t ws B s caller source rights slot badge keys hB hroom hw hc hep
  obtain ⟨e, x, y, h1, h2, h3, ve, vy⟩ := placing_source hU hB caller source
  obtain ⟨p, hp, vp⟩ := spec_iff.mp (derive_spec hU (reads_of_run (run_start hB)) hw ve vy rights
    caller slot badge .Usable)
  obtain ⟨⟨r, T', ws'⟩, hz, vz⟩ := spec_iff.mp (place_spec hU hB hroom hw hc vp derivePlan_error
    reserveKeys_record fun c P h => derivePlan_placing hw hep (.inl rfl) (.inl rfl) h)
  unfold capabilities.Tables.derive
  simp only [entries_eq, stored_eq, slot_number_eq, object_kind_eq, h1, h2, h3, hp, hz, handle_eq,
    uncurry_apply_pair, bind_ok, spec_ok]
  exact wrote_handle vz state_derive_eq

theorem tables_copy_spec : TablesCopy := by
  intro hU T t ws B s caller source slot keys hB hroom hw hc hep
  obtain ⟨e, x, y, h1, h2, h3, ve, vy⟩ := placing_source hU hB caller source
  obtain ⟨p, hp, vp⟩ := spec_iff.mp (copy_spec hU (reads_of_run (run_start hB)) hw ve vy slot)
  obtain ⟨⟨r, T', ws'⟩, hz, vz⟩ := spec_iff.mp (place_spec hU hB hroom hw hc vp copyPlan_error
    reserveKeys_record fun c P h => copyPlan_placing hw hep h)
  unfold capabilities.Tables.copy
  simp only [entries_eq, stored_eq, slot_number_eq, object_kind_eq, h1, h2, h3, hp, hz, handle_eq,
    uncurry_apply_pair, bind_ok, spec_ok]
  exact wrote_handle vz state_copy_eq

theorem tables_reserve_spec : TablesReserve := by
  intro hU T t ws B s sender source rights mode receiver slot keys hB hroom hw hc hep hl
  obtain ⟨e, x, y, h1, h2, h3, ve, vy⟩ := placing_source hU hB sender source
  have hm : entryStateOf (reservedIn mode) = reservedState (modeOf mode) := by cases mode <;> rfl
  obtain ⟨p, hp, vp⟩ := spec_iff.mp (derive_spec hU (reads_of_run (run_start hB)) hw ve vy rights
    receiver slot 0#u64 (reservedIn mode))
  rw [hm] at vp
  obtain ⟨⟨r, T', ws'⟩, hz, vz⟩ := spec_iff.mp (place_spec hU hB hroom hw hc vp derivePlan_error
    reserveKeys_record fun c P h => derivePlan_placing hw hep (.inr hl) (reservedState_filled _) h)
  unfold capabilities.Tables.reserve
  simp only [entries_eq, stored_eq, slot_number_eq, object_kind_eq, reserved_eq, h1, h2, h3, hp, hz,
    bind_ok, spec_ok]
  refine wrote_map (f := id) (g := id) vz (fun _ _ h => h.1) (state_reserve_eq.trans ?_)
    (by cases r <;> rfl)
  exact (placing_map_id _).symm

end Entries

end Krepi.Proofs.Capabilities.Refinement
