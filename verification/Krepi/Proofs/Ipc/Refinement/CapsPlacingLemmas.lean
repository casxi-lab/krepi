module

public import Krepi.Statements.Ipc.CapabilitiesRepresentation
public import Krepi.Proofs.Ipc.Refinement.CapsCountsLemmas
public import Krepi.Proofs.Ipc.Refinement.CapsPlacingPlanLemmas
public import Krepi.Proofs.Ipc.Refinement.CapsWritingLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Capabilities.CapFrameLemmas
import Krepi.Proofs.Capabilities.CapTableLemmas
import Krepi.Proofs.Objects.TableLemmas

/-!
# IPC: the filling of an entry in the code

The writes of `placing.rs` as one call makes them, and the two entries that
fill an entry.

- `count_one_eq`, `fill_eq` and `place_eq` give the value on every path, also
  after a staging that failed, without a copy and with a full list of counts:
  that of the single writes one after the other (`placeThen`).
- `place_spec` relates `Tables::place` on a plan to the filling of the plan of
  the specification.
- `tables_install_eq` and `tables_reserve_eq` give the two entries on every
  path; `tables_install_spec` and `tables_reserve_spec` relate them to
  `State.install` and `State.reserve` where the buffer has room. The receiver
  of a reservation is `Occupied`: its pool number is not read.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Ipc Krepi.Spec.Capabilities
open Krepi.Spec.Objects (WriteSet)
open Krepi.Statements Krepi.Statements.Ipc Krepi.Statements.Ipc.Caps
open Krepi.Statements.Ipc.Objects (refOf kindOf poolOf slotOf keyOf)
open Krepi.Proofs.Objects (resolve_ok slot?_eq_some_iff mem_pool_all)
open Krepi.Proofs.Objects.Refinement
open Krepi.Proofs.Capabilities.PlaceLinkLemmas (firstOf)
open Krepi.Proofs.Capabilities.CapFrameLemmas (sameSlots_withRecord)
open Krepi.Proofs.Capabilities.ReserveLemmas (reservedState reservedState_filled)
open Krepi.Proofs.Capabilities.Refinement
open Krepi.Proofs.Capabilities
open Krepi.Proofs.Ipc.Refinement.ObjectsLemmas

namespace Krepi.Proofs.Ipc.Refinement.CapsLemmas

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
    (plan : Planned) (staged : List (core.result.Result Unit objects.ObjectError))
    (stored : Option U64) :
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

variable {plan : Planned}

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
    (plan : Planned) :
    core.result.Result capabilities.EntryRef capabilities.CapabilityError ×
      capabilities.Tables × objects.WriteSet :=
  let y := placing_stages t ws (keysIn p plan)
  let z := fillIn y.2 T.changes plan y.1 (countIn t (countedIn plan).1 (countedIn plan).2.val)
  (z.1, { T with changes := z.2.2 }, z.2.1)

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
  rw [hz] at hf
  have hi (i : Usize) {x} (hx : [k0, k1, k2, k3, k4][i.val]? = some x) :
      Array.index_usize a i = ok x := by
    rw [← hk, ← va] at hx
    obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.1 hx
    exact index_usize_eq a i hl
  unfold capabilities.Tables.place
  simp only [ha, hi 0#usize rfl, hi 1#usize rfl, hi 2#usize rfl, hi 3#usize rfl, hi 4#usize rfl,
    hs, h0, h1, h2, h3, h4, placing_counted_eq, hq, capability_count_eq, hf, lift, bind_ok,
    uncurry_apply_pair, placeIn, hk, placing_stages, hz]

end Functions

/-! ## The state after the writes -/

variable {t : objects.ObjectTable} {ws₀ ws ws' : objects.WriteSet}
  {staged changed : List Krepi.Spec.Objects.Key} {T T' : capabilities.Tables} {s : State}
  {o : objects.ObjectRef} {i : Nat} {p : capabilities.placing.Placement}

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

/-- The writes on the entries, from a state in which each finds its reference. -/
theorem run_graft (h : Run t ws₀ staged changed T ws s) {q : Nat} {E : Entry} {o : U32}
    (he : EntryVal p.entry E) (hq : (entryRefOf p.reference).key = .entry q i)
    (hs : PlaceSteps s q i E (entryRefOf p.reference) (entryRefOf p.parent) p.sibling)
    (hk : ∀ k ∈ keysIn o (.Ok p), keyOf k ∈ staged ∧ keyOf k ∈ changed) :
    ∃ ws', graftIn ws p = (.Ok (), ws') ∧ Run t ws₀ staged changed T ws' (putMoving s q i E
      (entryRefOf p.reference) (entryRefOf p.parent) p.sibling
      (decide (E.state = .reservedMove))) := by
  have hor {r : capabilities.EntryRef}
      (hr : (entryRefOf r).isNone = false → entryKey r ∈ keysIn o (.Ok p)) :
      (entryRefOf r).isNone = true ∨ keyOf (entryKey r) ∈ staged ∧ keyOf (entryKey r) ∈ changed :=
    (Bool.eq_false_or_eq_true _).imp_right fun hn => hk _ (hr hn)
  have hp := hor (r := p.parent) fun hn => by simp [keysIn, hn]
  obtain ⟨e₀, he₀⟩ := hs.entry
  obtain ⟨w1, e1, h1⟩ := run_write h hq (hk _ (List.mem_cons_self ..)) he₀ he
  obtain ⟨w2, e2, h2⟩ := run_link (other := p.reference) h1 .Next (he.previous ▸ hs.next)
    (hor fun hn => by simp [keysIn, hn])
  rw [he.previous] at h2
  obtain ⟨w3, e3, h3⟩ := run_link (other := p.reference) h2 .LastChild hs.last hp
  obtain ⟨w4, e4, h4⟩ : ∃ w4, (if p.sibling then (.Ok (), w3)
      else writeLink w3 p.parent .FirstChild p.reference) = (.Ok (), w4) ∧
      Run t ws₀ staged changed T w4
        (putFirst s q i E (entryRefOf p.reference) (entryRefOf p.parent) p.sibling) := by
    have hf := hs.first
    cases p.sibling
    · exact run_link h3 .FirstChild hf hp
    · exact ⟨w3, rfl, h3⟩
  simp only [graftIn, e1, e2, e3, e4, placeThen, he.state, beq_eq_decide]
  cases decide (E.state = .reservedMove)
  · exact ⟨w4, rfl, h4⟩
  · exact run_link h4 .Moving hs.moving hp

/-- Stages that none refuses. -/
theorem placing_stages_of (hU : Usize64) (ks : List objects.WriteKey) :
    ∀ {ws : objects.WriteSet}, Stages t ws ks ws' →
      allStaged (placing_stages t ws ks).1 = .Ok () ∧ (placing_stages t ws ks).2 = ws' := by
  induction ks with
  | nil => exact fun h => ⟨rfl, Eq.symm h⟩
  | cons k ks ih =>
    rintro ws ⟨u, hu, h⟩
    rw [stage_eq ws t k hU, ok.injEq] at hu
    replace hu : placing_stage t ws k = (.Ok (), u) := hu
    rw [placing_stages, hu]
    exact ih h

/-! ## `Tables::place` -/

/-- `Tables::place` in a state on every path, also without room: no count is at its bound. -/
theorem place_eq_of_repr (hU : Usize64) {B : WriteSet} (hB : StateRepr T t ws B s)
    (hw : s.WellFormed) (hc : s.Counted) (o : objects.ObjectRef) (plan : Planned) :
    capabilities.Tables.place T t ws o plan = ok (placeIn T t ws o.slot plan) :=
  place_eq hU T t ws o fun p _ => by
    rw [(run_start hB).tables.count_eq]; exact Nat.lt_of_le_of_lt (count_le hw hc _ _) (by decide)

/-- `Tables::place` on a plan that agrees with a plan of the specification: its error with the
process slot staged alone; the filling; or the error of the charge, with every key staged. The
plan has no error that `object` carries, and `keys` holds the write set of the filling. -/
theorem place_spec (hU : Usize64) {B : WriteSet} (hB : StateRepr T t ws B s) {keys : List Key}
    (hroom : RoomFor ws (stagedKeys o.slot.val keys)) (hw : s.WellFormed) (hc : s.Counted)
    {plan : Planned} {e : Except CapabilityError (Capability × EntryRef)}
    (hv : Agrees (PlanVal s (refOf o) i) errorOf plan e) (hx : ∀ x, e ≠ .error (.object x))
    (hn : keys = [] ∨ .record (refOf o).slot.toNat ∈ keys)
    (hP : ∀ c P, e = .ok (c, P) →
      Placing s (refOf o) i c P ∧ keys = s.placeKeys (refOf o) i c P) :
    capabilities.Tables.place T t ws o plan ⦃ r T' ws' =>
      Wrote (fun a b => entryRefOf a = b ∧ b.slot.toNat = i) T t ws s o.slot.val keys
        (e.bind fun y => filling s (refOf o) i y.1 y.2) r T' ws' ⦄ := by
  have hr := run_start hB
  have hE := place_eq_of_repr hU hB hw hc o plan
  have hst := run_stages hU hroom (keysIn o.slot plan) hr nofun
  rw [refOf_slot_toNat] at hn
  rcases plan with p | x
  swap
  · obtain ⟨w, h1, h2⟩ := hst fun k hk => by
      rw [List.eq_of_mem_replicate hk]; exact process_mem_staged hn
    have hz : placeIn T t ws o.slot (.Err x) = (.Err x, T, w) := by
      rw [placeIn, (placing_stages_of hU _ h1).2]; rfl
    rw [agrees_err_iff.mp hv] at hx ⊢
    refine spec_of_eq (hE.trans (congrArg ok hz)) (wrote_err rfl (fun o h => hx o (h ▸ rfl))
      (run_congr h2 (fun k => ?_) nofun))
    simp only [keysIn, List.map_replicate, List.append_nil, List.mem_replicate, List.mem_singleton]
    exact ⟨(·.2), fun h => ⟨by decide, h⟩⟩
  obtain ⟨⟨c, P⟩, rfl, v⟩ := agrees_ok_iff.mp hv
  obtain ⟨hp, hkeys⟩ := hP c P rfl
  obtain ⟨sl, hsl⟩ := hp.object
  obtain ⟨q, hq, -, hslot, -⟩ := resolve_ok hsl
  have hkind : kindOf p.entry.kind = c.kind := v.entry.kind
  have hob : refOf p.entry.object = c.object := v.entry.object
  have hvm : kindOf p.entry.kind ≠ .vmRegion := fun h' => by
    rw [← hkind, h'] at hq; cases hq
  obtain rfl := Option.some.inj ((hkind ▸ pool?_objectKind hvm).symm.trans hq)
  have hS : stagedKeys o.slot.val keys = keys.map itemKey := by rw [hkeys]; rfl
  have hK : ∀ k, k ∈ (keysIn o.slot (.Ok p)).map keyOf ↔ k ∈ keys.map itemKey := fun k => by
    rw [keysIn_plan v, List.mem_map, List.mem_map, hkeys]
    exact exists_congr fun a => and_congr_left' (hp.mem_placeKeys hq a).symm
  have hkm : ∀ k ∈ keysIn o.slot (.Ok p),
      keyOf k ∈ stagedKeys o.slot.val keys ∧ keyOf k ∈ keys.map itemKey := fun k hk => by
    rw [hS, and_self]; exact (hK _).1 (List.mem_map_of_mem hk)
  obtain ⟨w, h1, h2⟩ := hst fun k hk => (hkm k hk).1
  obtain ⟨hl, hw'⟩ := placing_stages_of hU _ h1
  have h3 : ∀ C, Run t ws (stagedKeys o.slot.val keys) C T w s := fun C =>
    run_congr h2 (fun k => by rw [List.append_nil, hK, hS]) nofun
  have hb : P.isNone = true ∨ p.sibling = firstOf s P :=
    (Bool.eq_false_or_eq_true _).imp_right fun hn => v.sibling.trans (by
      show (!P.isNone && firstOf s P) = _
      rw [hn]; rfl)
  have hproc : p.reference.process = o.slot := word32_inj.1 (congrArg EntryRef.process v.reference)
  have hch := run_charge (h3 (keys.map itemKey)) (p := o.slot)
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
      simp only [placeIn, hl, hw', fillIn, placeThen, hproc, hx1]
    refine spec_of_eq (hE.trans (congrArg ok hz)) ?_
    show Wrote _ _ _ _ _ _ _ (filling s (refOf o) i c P) _ _ _
    rw [hf]
    exact wrote_err_object hx2 (h3 [])
  | ok u =>
    rw [hu] at hch
    rw [refOf_slot_toNat, hu, ← refOf_slot_toNat] at hf
    obtain ⟨w1, e1, r1⟩ := hch
    obtain ⟨-, htab, hcnt⟩ := sameSlots_withRecord hu
    obtain ⟨w2, e2, r2⟩ := run_graft r1 v.entry (v.reference ▸ hp.key_ref)
      (by rw [v.reference, v.parent]; exact hp.steps htab p.sibling) hkm
    rw [v.reference, v.parent] at r2
    have hco {e' R b' m} : (putMoving u (refOf o).slot.toNat i e' R P b' m).counts = s.counts :=
      (putMoving_counts ..).trans hcnt
    obtain ⟨C, e3, r3⟩ := run_count_one r2 (k := p.entry.kind) (r := p.entry.object)
      (hkm (.Slot (poolIn p.entry.kind) p.entry.object.slot) (by simp [keysIn])).1 hvm (by
        rw [hco, hw.2.2.2.1 _ (mem_pool_all _), ← refOf_slot_toNat, hob]
        exact (slot?_eq_some_iff.1 hslot).1) (by
        rw [State.countAt, hco]
        exact Nat.lt_of_le_of_lt (count_le hw hc _ _) (by decide))
    rw [hob, hkind] at r3
    have hz : placeIn T t ws o.slot (.Ok p) = (.Ok p.reference, { T with changes := C }, w2) := by
      simp only [placeIn, hl, hw', fillIn, placeThen, hproc, countedIn, e1, e2, e3, mapOk]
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
theorem placing_wrote_map (h : Wrote rel T t ws s n keys e r T' ws')
    (hr : ∀ a b, rel a b → rel' (f a) (g b)) (he : e' = e.map fun z => (z.1, g z.2))
    (hr' : r' = mapOk f r) : Wrote rel' T t ws s n keys e' r' T' ws' := by
  subst he hr'
  rcases r with a | x <;> rcases e with y | ⟨u, b⟩
  · exact False.elim h.1
  · exact ⟨⟨hr a b h.1.1, h.1.2⟩, h.2⟩
  · exact h
  · exact False.elim h.1

/-- The handle of the entry of a filling. -/
theorem placing_wrote_handle {i : Nat} {E : Except CapabilityError (Capability × EntryRef)}
    {F : Capability × EntryRef → Except CapabilityError (State × EntryRef)}
    {e : Except CapabilityError (State × UInt64)}
    {r : core.result.Result capabilities.EntryRef capabilities.CapabilityError}
    (h : Wrote (fun a b => entryRefOf a = b ∧ b.slot.toNat = i) T t ws s n keys (E.bind F) r T' ws')
    (he : e = E.bind fun y => (F y).map fun z => (z.1, Handle.make i z.2.generation.toNat)) :
    Wrote (word64 · = ·) T t ws s n keys e (mapOk handleIn r) T' ws' := by
  refine placing_wrote_map (g := fun b => Handle.make i b.generation.toNat) h ?_ ?_ rfl
  · rintro a _ ⟨rfl, rfl⟩; exact word64_handleIn a
  · rw [he]; cases E <;> rfl

variable {B : WriteSet}

/-- A reservation changes nothing or the record of the receiver among others. -/
theorem placing_keys_record {caller holder : Krepi.Spec.Objects.ObjectRef} {source slot : UInt64} :
    s.reserveKeys caller source holder slot = [] ∨
      .record holder.slot.toNat ∈ s.reserveKeys caller source holder slot := by
  unfold State.reserveKeys
  split
  · exact .inr (List.mem_append_right _ (List.mem_singleton.2 rfl))
  · exact .inl rfl

/-- `Tables::install` on every path, also without room: the filling of the plan of its checks. -/
theorem tables_install_eq (hU : Usize64) (hB : StateRepr T t ws B s) (hw : s.WellFormed)
    (hc : s.Counted) (process : objects.ObjectRef) (slot : U64) (k : objects.ObjectKind)
    (reference : objects.ObjectRef) (rights record : U64) :
    ∃ plan, Agrees (PlanVal s (refOf process) (word64 slot).toNat) errorOf plan
        (installPlan s (refOf process) (word64 slot) (kindOf k) (refOf reference) (word64 rights)
          (word64 record)) ∧
      capabilities.Tables.install T t ws process slot k reference rights record =
        ok (mapOk handleIn (placeIn T t ws process.slot plan).1,
          (placeIn T t ws process.slot plan).2) := by
  obtain ⟨x, hx, vx⟩ := spec_iff.mp (resolve_spec t reference (objectKindIn k))
  rw [kindOf_objectKindIn] at vx
  obtain ⟨y, hy, vy⟩ := spec_iff.mp (object_spec ws reference ⟨B, hB⟩ vx)
  obtain ⟨p, hp, vp⟩ := spec_iff.mp (install_spec hU (reads_of_run (run_start hB)) process slot k
    reference rights record vy)
  refine ⟨p, vp, ?_⟩
  unfold capabilities.Tables.install
  simp only [entries_eq, stored_eq, object_kind_eq, hx, hy, hp, place_eq_of_repr hU hB hw hc,
    handle_eq, bind_ok]
  rfl

/-- `Tables::install` is `State.install`. -/
theorem tables_install_spec :
    Usize64 →
    ∀ (T : capabilities.Tables) (t : objects.ObjectTable) (ws : objects.WriteSet) (B : WriteSet)
      (s : State) (process : objects.ObjectRef) (slot : U64) (k : objects.ObjectKind)
      (reference : objects.ObjectRef) (rights record : U64),
      let keys := State.installKeys (refOf process) (word64 slot) (kindOf k) (refOf reference)
      StateRepr T t ws B s → RoomFor ws (stagedKeys process.slot.val keys) → s.WellFormed →
      s.Counted →
      capabilities.Tables.install T t ws process slot k reference rights record ⦃ r T' ws' =>
        Wrote (word64 · = ·) T t ws s process.slot.val keys
          (s.install (refOf process) (word64 slot) (kindOf k) (refOf reference) (word64 rights)
            (word64 record)) r T' ws' ⦄ := by
  intro hU T t ws B s process slot k reference rights record keys hB hroom hw hc
  obtain ⟨p, vp, hp⟩ := tables_install_eq hU hB hw hc process slot k reference rights record
  obtain ⟨⟨r, T', ws'⟩, hz, vz⟩ := spec_iff.mp (place_spec hU hB hroom hw hc vp installPlan_error
    (.inr (List.mem_append_right _ (List.mem_singleton.2 rfl)))
    fun c P h => ⟨(installPlan_placing hw h).1, (installPlan_placing hw h).2.2⟩)
  rw [place_eq_of_repr hU hB hw hc, ok.injEq] at hz
  simp only [hp, hz, spec_ok]
  exact placing_wrote_handle vz state_install_eq

/-- `Tables::reserve` on every path, also without room and for a receiver that is gone. -/
theorem tables_reserve_eq (hU : Usize64) (hB : StateRepr T t ws B s) (hw : s.WellFormed)
    (hc : s.Counted) (sender : objects.ObjectRef) (source : capabilities.Handle) (rights : U64)
    (mode : capabilities.TransferMode) (receiver : objects.ObjectRef) (slot : U64) :
    ∃ plan, Agrees (PlanVal s (refOf receiver) (word64 slot).toNat) errorOf plan
        (derivePlan s (refOf sender) (word64 source) (word64 rights) (refOf receiver) (word64 slot)
          0 (reservedState (modeOf mode))) ∧
      capabilities.Tables.reserve T t ws sender source rights mode receiver slot =
        ok (placeIn T t ws receiver.slot plan) := by
  obtain ⟨e, x, y, h1, h2, h3, ve, vy⟩ := placing_source hU hB sender source
  have hm : entryStateOf (reservedIn mode) = reservedState (modeOf mode) := by cases mode <;> rfl
  obtain ⟨p, hp, vp⟩ := spec_iff.mp (derive_spec hU (reads_of_run (run_start hB)) hw ve vy rights
    receiver slot 0#u64 (reservedIn mode))
  rw [hm] at vp
  refine ⟨p, vp, ?_⟩
  unfold capabilities.Tables.reserve
  simp only [entries_eq, stored_eq, slot_number_eq, object_kind_eq, reserved_eq, h1, h2, h3, hp,
    place_eq_of_repr hU hB hw hc, bind_ok]

/-- `Tables::reserve` is `State.reserve`. -/
theorem tables_reserve_spec :
    Usize64 →
    ∀ (T : capabilities.Tables) (t : objects.ObjectTable) (ws : objects.WriteSet) (B : WriteSet)
      (s : State) (sender : objects.ObjectRef) (source : capabilities.Handle) (rights : U64)
      (mode : capabilities.TransferMode) (receiver : objects.ObjectRef) (slot : U64),
      let keys := s.reserveKeys (refOf sender) (word64 source) (refOf receiver) (word64 slot)
      StateRepr T t ws B s → RoomFor ws (stagedKeys receiver.slot.val keys) → s.WellFormed →
      s.Counted → s.EpochsMatch → Occupied s (refOf receiver) →
      capabilities.Tables.reserve T t ws sender source rights mode receiver slot ⦃ r T' ws' =>
        Wrote (entryRefOf · = ·) T t ws s receiver.slot.val keys
          (s.reserve (refOf sender) (word64 source) (word64 rights) (modeOf mode) (refOf receiver)
            (word64 slot)) r T' ws' ⦄ := by
  intro hU T t ws B s sender source rights mode receiver slot keys hB hroom hw hc hep hl
  obtain ⟨p, vp, hp⟩ := tables_reserve_eq hU hB hw hc sender source rights mode receiver slot
  obtain ⟨⟨r, T', ws'⟩, hz, vz⟩ := spec_iff.mp (place_spec hU hB hroom hw hc vp derivePlan_error
    placing_keys_record fun c P h => derivePlan_occupied hw hep hl (reservedState_filled _) h)
  rw [place_eq_of_repr hU hB hw hc, ok.injEq] at hz
  simp only [hp, hz, spec_ok]
  exact placing_wrote_map (f := id) (g := id) vz (fun _ _ h => h.1)
    (state_reserve_eq.trans (congrFun Except.map_id _).symm) (by cases r <;> rfl)

end Entries

end Krepi.Proofs.Ipc.Refinement.CapsLemmas
