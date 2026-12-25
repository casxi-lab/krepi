module

public import Krepi.Proofs.Creation.RowLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Creation.LinkLemmas
import Krepi.Proofs.Creation.PlanLemmas

/-!
# Creation: the entries and their tables

The tables of `Krepi.SpecProperties.Creation.Errors`, matched row by row with the checks of
the entries by the lemmas of `Krepi.Proofs.Creation.RowLemmas`.

- For the entries without a write set, `spawn_begin`, `spawn_segment`, `spawn_grant`,
  `spawn_abort` and `acknowledge`, the part of `ErrorsAsListed` of each
  (`spawnBegin_errors` to `acknowledge_errors`).
- For the others the same of their checks alone, with what a success fixes for the write
  phase: `createEndpointChecks_follows` and `createNotificationChecks_follows`
  (`ObjectChecked`), `spawnCommitChecks_follows` (`CommitChecked`) and
  `bootRootChecks_follows`.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Creation.StagingRowLemmas

open Krepi.Spec
open Krepi.Spec.Creation
open Krepi.Spec.BudgetLedger (amountsHeld amountsValid)
open Krepi.Spec.Objects (ObjectRef SimpleKind)
open Krepi.SpecProperties.Creation
open Krepi.Proofs.Creation.RowLemmas

variable {s : State} {c : Core} {caller : ObjectRef}

/-- What the entries find staged is what the statements call staged. -/
theorem stagedBy_eq (s : State) (p : ObjectRef) : (s.recordAt p).staging = stagedBy s p := by
  unfold State.recordAt stagedBy Record.staging
  rw [List.getD_eq_getElem?_getD]
  rcases s.records[p.slot.toNat]? with _ | ⟨t, _ | k⟩ <;> rfl

/-! ## The objects of a creation -/

/-- What the checks of a creation of an object of the kind `kind` give: the slot `sl` of the
live caller, a vacant slot of its table, room for one object more, and the slot number `i`
that the choice of the pool gives. -/
structure ObjectChecked (c : Core) (caller : ObjectRef) (kind : SimpleKind) (slot : UInt64)
    (sl : Objects.Slot) (i : UInt32) : Prop where
  live : c.table.resolve caller .process = .ok sl
  range : slot.toNat < c.caps.state.slots
  target : c.caps.state.checkTarget caller slot.toNat = .ok ()
  quota : sl.record.check kind.item 1 = .ok ()
  choice : c.table.choose (c.table.number kind.pool) .ordinary = .ok i

/-- The rows of a creation after the object state of its handles, for a live caller. -/
theorem checkObject_follows (hw : c.table.WellFormed) {sl : Objects.Slot}
    (hl : c.table.resolve caller .process = .ok sl) (kind : SimpleKind) {slot : UInt64}
    (hs : slot.toNat < c.caps.state.slots) :
    Follows (c.checkObject caller kind slot) (targetRows c caller slot.toNat ++
      (quotaRows c caller [(kind.item, 1)] ++ [poolRow c kind.pool]))
      fun _ => ∃ i, ObjectChecked c caller kind slot sl i :=
  (checkTarget_follows c caller slot).bind fun _ _ ht =>
    (checkItem_follows hl kind.item).bind fun _ _ hq =>
      (choosePool_follows hw kind.pool).last fun i _ hi => follows_ok ⟨i, hl, hs, ht, hq, hi⟩

/-- The checks of `create_endpoint` follow its table. They give the thread that the lookup
found, whose process is alive. -/
theorem createEndpointChecks_follows (hw : s.core.table.WellFormed) (caller : ObjectRef)
    (create thread slot : UInt64) :
    Follows (s.core.createEndpointChecks caller create thread slot)
      (createEndpointTable s caller create thread slot) fun a =>
        s.core.caps.state.lookupFor caller thread .bindReceiver = .ok a ∧
          s.core.threadAlive a.object = true ∧
          ∃ sl i, ObjectChecked s.core caller .endpoint slot sl i := by
  simp only [createEndpointTable, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.cons_append, List.nil_append]
  refine (checkSlot_follows _ _).bind_cons fun _ _ hs =>
    (lookupFor_looks _ _ _ _).both_bind (lookupFor_looks _ _ _ _) fun ⟨own, bound⟩ ho hb =>
      (checkOwn_follows ho).bind_cons fun _ _ hp =>
        (checkThreadAlive_follows hw hb).bind_cons fun _ _ ha => ?_
  obtain ⟨sl, hl⟩ := live_of_create ho hp
  exact (checkObject_follows hw hl .endpoint hs).last fun _ _ h => follows_ok ⟨hb, ha, sl, h⟩

/-- The checks of `create_notification` follow its table. -/
theorem createNotificationChecks_follows (hw : s.core.table.WellFormed) (caller : ObjectRef)
    (create slot : UInt64) :
    Follows (s.core.createNotificationChecks caller create slot)
      (createNotificationTable s caller create slot)
      fun _ => ∃ sl i, ObjectChecked s.core caller .notification slot sl i := by
  simp only [createNotificationTable, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.cons_append, List.nil_append]
  refine (checkSlot_follows _ _).bind_cons fun _ _ hs =>
    (lookupFor_looks _ _ _ _).bind fun own ho =>
      (checkOwn_follows ho).bind_cons fun _ _ hp => ?_
  obtain ⟨sl, hl⟩ := live_of_create ho hp
  exact (checkObject_follows hw hl .notification hs).imp fun _ _ h => ⟨sl, h⟩

/-- The checks of `boot_root` follow their two rows. -/
theorem bootRootChecks_follows (s : State) :
    Follows s.bootRootChecks [(s.core.caps.state.slots < 2, .rootSlots),
      (s.core.ledger.state.ledger.rootAdmitted, .amountRejected)] fun _ =>
        2 ≤ s.core.caps.state.slots ∧ s.core.ledger.state.ledger.rootAdmitted = false :=
  .guard (by simp) fun hs => (follows_unless .rfl).imp fun _ _ h => by simp_all

/-! ## `spawn_begin` -/

/-- The row of the image, at handle resolution. -/
theorem imagePlan_looks (d : List DirectoryEntry) (i : UInt64) :
    Looks (imagePlan d i) [((d[i.toNat]?).map (·.kind) ≠ some .image, .noImage)] [] []
      fun _ => True := by
  refine ⟨?_, by simp [Error.place], nofun, nofun⟩
  unfold imagePlan
  cases h : d[i.toNat]? with
  | none => rfl
  | some e =>
    by_cases hk : e.kind = .image <;> simp [hk, Follows, firstBroken_cons]
    rfl

/-- The rows of the form of the arguments of `spawn_begin` after its reserved bits. -/
theorem checkRequest_follows (c : Core) (r : Request) :
    Follows (c.checkRequest r)
      [(c.caps.state.slots ≤ r.processSlot.toNat, .invalidSlot),
        (c.caps.state.slots ≤ r.threadSlot.toNat, .invalidSlot),
        (r.processSlot.toNat = r.threadSlot.toNat, .sameSlot),
        (16 ≤ r.threadMask.toNat, .invalidRights),
        (r.processMask.toNat ≠ 0 ∧ c.caps.state.slots ≤ 0, .invalidSlot),
        (r.threadMask.toNat ≠ 0 ∧ c.caps.state.slots ≤ 1, .invalidSlot)]
      fun _ => True := by
  refine (checkSlot_follows _ _).bind_cons fun _ _ h1 => (checkSlot_follows _ _).bind_cons
    fun _ _ h2 => .guard (by simp [UInt64.toNat_inj]) fun h3 => .guard (by simp) fun _ => ?_
  have h : 1 < c.caps.state.slots := by
    have := mt UInt64.toNat_inj.1 h3
    omega
  refine .skip (decide_eq_false (by omega)) (.skip (decide_eq_false (by omega))
    (follows_total ⟨(), ?_, trivial⟩))
  have h0 : 0 < c.caps.state.slots := by omega
  by_cases hp : r.processMask = 0 <;> by_cases ht : r.threadMask = 0 <;>
    simp [hp, ht, Core.checkSlot, PROCESS_SLOT, THREAD_SLOT, h, h0] <;> rfl

private theorem field_toNat (r : UInt64) (lo : Nat) {w : Nat} (h : 2 ^ w ≤ 2 ^ 64) :
    r.toNat / 2 ^ lo % 2 ^ w = (field r lo w).toNat :=
  (UInt64.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos w)) h)).symm

/-- The part of `ErrorsAsListed` for `spawn_begin`. -/
theorem spawnBegin_errors (hr : s.records.length = s.core.table.capacity .process)
    (caller : ObjectRef) (create slotsAndMasks pageShares objectShares image : UInt64) (e : Error) :
    s.spawnBegin caller create slotsAndMasks pageShares objectShares image false = .error e ↔
      firstBroken (spawnBeginTable s caller create slotsAndMasks pageShares objectShares image) =
        some e := by
  have low (r : UInt64) {w : Nat} (h : 2 ^ w ≤ 2 ^ 64) :
      r.toNat % 2 ^ w = (field r 0 w).toNat := by
    rw [← field_toNat r 0 h, Nat.pow_zero, Nat.div_one]
  have high : pageShares.toNat / 2 ^ 32 = (field pageShares 32 32).toNat := by
    rw [← field_toNat _ _ (by decide)]
    have := pageShares.toNat_lt
    omega
  simp only [spawnBeginTable, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.cons_append, List.nil_append]
  rw [low slotsAndMasks (by decide), low objectShares (by decide), low pageShares (by decide), high,
    field_toNat _ _ (by decide), field_toNat _ _ (by decide), field_toNat _ _ (by decide),
    field_toNat _ _ (by decide), field_toNat _ _ (by decide)]
  refine (Follows.last (P := fun _ => True) ?_ fun _ _ _ => follows_ok trivial).error_iff
    (P := fun _ => True)
  refine Follows.guard (by simp [fieldsOnly]) fun _ => (checkRequest_follows _ _).bind fun _ _ _ =>
      (lookupFor_looks _ _ _ _).both_bind (imagePlan_looks _ _) fun _ ho _ =>
        (checkOwn_follows ho).bind_cons fun _ _ hp => ?_
  obtain ⟨sl, hl⟩ := live_of_create ho hp
  have hlt := hr ▸ (slot_of_live hl).1
  refine .guard ?_ fun _ => ?_
  · simp [State.recordAt, Record.empty, List.getElem?_eq_getElem hlt]
  · rw [← List.append_assoc]
    exact (checkTargets_follows _ _ _ _).bind fun _ _ _ => (checkShares_follows hl _).last
      fun _ _ _ => follows_ok trivial

/-! ## `spawn_segment`, `spawn_grant` and `spawn_abort` -/

/-- The part of `ErrorsAsListed` for `spawn_segment`. -/
theorem spawnSegment_errors (s : State) (caller : ObjectRef) (g : Loader.Segment) (e : Error) :
    s.spawnSegment caller g false = .error e ↔
      firstBroken (spawnSegmentTable s caller g) = some e := by
  unfold State.spawnSegment spawnSegmentTable
  rw [stagedBy_eq]
  dsimp only
  rw [Proofs.Loader.segmentStep_eq]
  exact ((follows_result _ _ _).last (Q := fun _ => True) fun _ _ _ =>
    follows_ok trivial).error_iff

/-- The part of `ErrorsAsListed` for `spawn_grant`. -/
theorem spawnGrant_errors (s : State) (caller : ObjectRef) (source rights slot : UInt64)
    (e : Error) : s.spawnGrant caller source rights slot false = .error e ↔
      firstBroken (spawnGrantTable s caller source rights slot) = some e := by
  refine (Follows.last (P := fun _ => True) ?_ fun _ _ _ => follows_ok trivial).error_iff
    (P := fun _ => True)
  simp only [spawnGrantTable, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.cons_append, List.nil_append]
  unfold State.spawnGrantChecks
  rw [stagedBy_eq]
  refine Follows.guard ?_ fun _ => (checkSlot_follows _ _).bind_cons fun _ _ _ =>
    (lookupSource_looks _ _ _ _).bind fun x hx => ?_
  · simp [Capabilities.Rights.wellFormed, ← UInt64.toNat_inj, Decidable.or_iff_not_imp_left]
  rw [hx]
  cases stagedBy s caller with
  | none => exact follows_throw (by simp)
  | some t =>
    exact .skip (by simp) (.guard (by simp [PROCESS_SLOT, THREAD_SLOT]) fun _ =>
      .guard (by simp [SPAWN_GRANTS]) fun _ => (checkDepth_follows _ _ x).last
        fun _ _ _ => follows_ok trivial)

/-- The part of `ErrorsAsListed` for `spawn_abort`. -/
theorem spawnAbort_errors (s : State) (caller : ObjectRef) (e : Error) :
    s.spawnAbort caller false = .error e ↔ stagedBy s caller = none ∧ e = .notStaged := by
  unfold State.spawnAbort
  rw [stagedBy_eq]
  cases stagedBy s caller with
  | none => exact ⟨fun h => ⟨rfl, by cases h; rfl⟩, fun h => by rw [h.2]; rfl⟩
  | some t => exact ⟨nofun, nofun⟩

/-! ## `acknowledge` -/

/-- The part of `ErrorsAsListed` for `acknowledge`: a settled cursor has a plan or a result. -/
theorem acknowledge_errors (hw : s.core.caps.kernel.WellFormed)
    (hc : ∀ i < s.records.length, s.cursorSettled i = true) (p : ObjectRef) (e : Error) :
    s.acknowledge p = .error e ↔
      (s.core.objectAt .process p.slot.toNat ≠ some p ∨
        (s.records[p.slot.toNat]?.bind (·.cursor)) = none) ∧ e = .invalidState := by
  have ho := LinkLemmas.resolve_isOk_iff (c := s.core) (r := p) (k := .process) hw.1 rfl
  by_cases hp : s.core.objectAt .process p.slot.toNat = some p
  · have hn (h : (s.recordAt p).cursor = none) : s.acknowledge p = .error .invalidState := by
      simp only [State.acknowledge, ho.2 hp, h]; rfl
    cases hr : s.records[p.slot.toNat]? with
    | none => rw [hn (by simp [State.recordAt, hr, Record.empty])]; simp [eq_comm]
    | some r =>
      cases hk : r.cursor with
      | none => rw [hn (by simp [State.recordAt, hr, hk])]; simp [hk, eq_comm]
      | some k =>
        obtain ⟨-, j, hj, hcase⟩ :=
          PlanLemmas.settled (hc _ (List.getElem?_eq_some_iff.1 hr).1) hp hr hk
        have h : ∃ x, s.acknowledge p = .ok x := by
          cases hx : r.next s.limits with
          | some x => exact ⟨_, PlanLemmas.acknowledge_plan hw hp hr hk hx⟩
          | none =>
            rcases hcase with ⟨root, h1, -⟩ | ⟨t, h1, h2, -⟩
            · exact ⟨_, PlanLemmas.acknowledge_root hw hp hr hk hx h1 hj⟩
            · exact ⟨_, PlanLemmas.acknowledge_child hw hp hr hk hx h1 h2 hj⟩
        obtain ⟨x, h⟩ := h
        simp [h, hp, hk]
  · have h : s.acknowledge p = .error .invalidState := by
      simp only [State.acknowledge, Bool.eq_false_iff.2 (mt ho.1 hp)]; rfl
    simp [h, hp, eq_comm]

/-! ## `spawn_commit` -/

/-- What the checks of a commit give with the value `k`: the staged record, the class and the
ceiling, the amounts, the lookups, the vacant slots, the live creator with room for the shares,
the private pages, the choices of the two pools, the index of the ASID and the frames. -/
structure CommitChecked (s : State) (decode : ClassDecoding) (creator thread : ObjectRef)
    (a : CommitArguments) (k : Checked) : Prop where
  staged : stagedBy s creator = some k.staged
  classes : classAndCeiling decode a.classAndCeiling = some (k.cls, k.ceiling)
  amounts : amountsValid k.cls a.amounts = true
  aligned : a.entry.toNat % 4 = 0
  own : ∃ x, s.core.caps.state.lookupFor creator a.create .create = .ok x ∧ x.object = creator
  sources : ∀ g ∈ k.staged.grants, ∃ x, s.core.caps.state.resolveHandle creator g.source
    (.source g.rights.toNat) = .ok x ∧ ∃ y, s.core.caps.state.newPath creator x.1 x.2 = .ok y
  entry : ∃ t ∈ k.staged.plan.segments, t.flags = 5 ∧ t.address.toNat ≤ a.entry.toNat ∧
    a.entry.toNat < t.address.toNat + t.memoryBytes.toNat
  processSlot : s.core.caps.state.checkTarget creator k.staged.request.processSlot.toNat = .ok ()
  threadSlot : s.core.caps.state.checkTarget creator k.staged.request.threadSlot.toNat = .ok ()
  creator : ∃ sl, s.core.table.resolve creator .process = .ok sl ∧
    ∀ i, sl.record.checkShare k.staged.request.shares i = .ok ()
  pages : k.pages = SpecProperties.Loader.privatePagesOf k.staged.plan.segments +
    s.limits.imageStackPages.toNat
  within : k.pages ≤ s.limits.imagePrivatePages.toNat
  share : k.pages ≤ k.staged.request.shares.loadedPages.toNat
  below : let held := (s.core.ledger.state.recordAt thread.slot.toNat).cls
    k.cls.above held = false ∧ k.ceiling.above held = false
  held : amountsHeld (s.core.ledger.state.recordAt thread.slot.toNat) a.amounts = true
  process : ∃ i, s.core.table.choose (s.core.table.number .process) .ordinary = .ok i
  thread : ∃ i, s.core.table.choose (s.core.table.number .thread) .ordinary = .ok i
  asid : s.core.chooseAsid = .ok k.asid
  frames : k.pages ≤ s.core.freeFrames

/-- The checks of `spawn_commit` follow its table. -/
theorem spawnCommitChecks_follows (hw : s.core.table.WellFormed) (decode : ClassDecoding)
    (creator thread : ObjectRef) (a : CommitArguments) :
    Follows (s.spawnCommitChecks decode creator thread a)
      (spawnCommitTable s decode creator thread a)
      (CommitChecked s decode creator thread a) := by
  simp only [spawnCommitTable, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.cons_append, List.nil_append]
  unfold State.spawnCommitChecks
  rw [stagedBy_eq]
  generalize hst : stagedBy s creator = record
  have hL := commitStep_follows (record.map (·.plan)) a.entry s.limits
  have hd := classAndCeiling_cases decode a.classAndCeiling
  cases hc : classAndCeiling decode a.classAndCeiling with
  | none => rw [hc] at hd; exact follows_throw (decide_eq_true hd)
  | some kj =>
  obtain ⟨k, j⟩ := kj
  obtain ⟨hr, h1, h2⟩ := by rw [hc] at hd; exact hd
  rw [h1, h2]
  refine .skip (by simpa using hr) (.guard (amountsValid_false.trans decide_eq_true_iff.symm)
    fun hv => (raise_follows hL (by simp)).bind_cons fun _ _ ⟨ha, hL⟩ =>
      (lookupFor_looks _ _ _ _).both_bind (lookupSources_looks _ _ _) fun ⟨own, srcs⟩ ho hs =>
        (checkOwn_follows ho).bind_cons fun _ _ hp => ?_)
  obtain ⟨sl, hl⟩ := live_of_create ho hp
  cases record with
  | none => exact follows_throw (by simp)
  | some t =>
  have ht : Follows (s.core.checkTargets creator t.request.processSlot t.request.threadSlot)
      ([t.request.processSlot, t.request.threadSlot].flatMap
        fun i => targetRows s.core creator i.toNat) _ :=
    (checkTargets_follows _ _ _ _).congr (by simp)
  replace hL := hL.tail (by simp)
  refine .skip (by simp) ((raise_follows hL (by simp)).bind_cons fun _ _ ⟨_, hL⟩ =>
    (raise_follows hL (by simp)).bind_cons fun _ _ ⟨hi, hL⟩ => ht.bind fun _ _ ht =>
      (checkShares_follows hl t.request.shares).bind fun _ _ hq => hL.bind_cons
        fun pages hok hpg => ?_)
  have hw' := (hL.of_ok hok).1
  subst hpg
  refine .guard (by simp; rfl) fun hsh => (checkClasses_follows (by simp)).bind_cons fun _ _ hcl =>
    (checkAmounts_follows _ _ _).bind_cons fun _ _ hh => (choosePool_follows hw _).bind_cons
      fun i _ hi1 => (choosePool_follows hw _).bind_cons fun i' _ hi2 =>
        (chooseAsid_follows _).bind fun n _ hn => (checkFrames_follows _ _).bind_cons
          fun _ _ hfr => ?_
  rw [show List.map _ _ = _ from hs, List.any_map]
  refine (checkDepths_follows _ _ srcs).last fun _ _ hd => follows_ok
    ⟨hst, hc, by simpa using hv, by simpa using ha, ⟨own, ho, hp⟩, fun g hg => ?_,
      Decidable.not_not.1 (of_decide_eq_false hi), ht.1, ht.2, ⟨sl, hl, hq⟩, rfl, ?_,
      by simpa using hsh, hcl, hh, ⟨i, hi1⟩, ⟨i', hi2⟩, hn, hfr⟩
  · obtain ⟨x, hx, he⟩ := List.mem_map.1
      ((congrArg (_ ∈ ·) hs).mp (List.mem_map.2 ⟨g, hg, rfl⟩))
    exact ⟨x, he.symm, hd x hx⟩
  · exact Nat.le_of_not_lt (of_decide_eq_false
      (firstBroken_eq_none_iff.1 hw' _ List.mem_cons_self))

end Krepi.Proofs.Creation.StagingRowLemmas
