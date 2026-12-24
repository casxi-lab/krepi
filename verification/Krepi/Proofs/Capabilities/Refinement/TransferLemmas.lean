module

public import Krepi.Statements.Capabilities.Transfer
public import Krepi.Proofs.Capabilities.CommitLemmas
public import Krepi.Proofs.Capabilities.Refinement.RemovalLemmas
public import Krepi.Proofs.Capabilities.Refinement.RevokeSpecLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Capabilities.CapLinkLemmas
import Krepi.Proofs.Capabilities.CapTableLemmas
import Krepi.Proofs.Capabilities.CapTreeLemmas
import Krepi.Proofs.Capabilities.CapWritesLemmas
import Krepi.Proofs.Capabilities.RemoveLinkLemmas
import Krepi.Proofs.Objects.TableLemmas

/-!
# Capabilities: the commit and the abort of a transfer

The checks, the write and the results of `transfer.rs`, on every path, and the
entries `Tables::commit` and `Tables::abort`.

- `commit_source`: once the reservation of a move is usable, the deletion of
  its source succeeds without a premise on the owner of the object, which the
  received capability still counts for.
- `tables_commit_spec` proves `TablesCommit`, `tables_abort_spec` `TablesAbort`.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Capabilities
open capabilities.removal (Deletion)
open Krepi.Spec.Capabilities
open Krepi.Statements Krepi.Statements.Capabilities
open Krepi.Statements.Capabilities.Objects (keyOf)
open Krepi.Proofs.Objects.Refinement
open Krepi.Proofs.Capabilities.CapTableLemmas Krepi.Proofs.Capabilities.CapLinkLemmas
open Krepi.Proofs.Capabilities.CommitLemmas
open Krepi.Proofs.Capabilities.RemoveLemmas (At)
open Krepi.Proofs.Capabilities.RemoveLinkLemmas (ne_none_of_live)

namespace Krepi.Proofs.Capabilities.Refinement

/-! ## The deletion of the source of a move -/

section Source

variable {s : State} {r : EntryRef} {e : Entry}

/-- The links and the usage do not see whether a reserved entry is usable. -/
theorem transfer_usable :
    ((usable s).LinksMatch ∧ (usable s).UsageCovers) ↔ (s.LinksMatch ∧ s.UsageCovers) := by
  have hf : (usable s).filledCount = s.filledCount := by
    simp only [filledCount_eq, usable, List.map_map, Function.comp_def, List.countP_map,
      usableE_fields]
  have hl : (usable s).tables.length = s.tables.length := List.length_map _
  have ho : (usable s).objects = s.objects := rfl
  have hn : (usable s).liveOrNone = s.liveOrNone := by
    funext r; simp only [State.liveOrNone, usable_live]
  simp only [State.LinksMatch, State.UsageCovers, usable_cells, List.forall_mem_map, State.linkOk,
    State.usageOk, State.nearest, usable_live, usable_entryOf, usable_chainFrom, hf, ho, hn,
    usable_filledIn, usableE_fields, usableC_fields, hl]

/-- Of two filled entries for one object, neither is its last capability. -/
theorem transfer_shared (hn : s.Counted) {c d : Cell} (hc : c ∈ s.cells) (hd : d ∈ s.cells)
    (hne : c ≠ d) (hcf : c.entry.filled = true) (hdf : d.entry.filled = true)
    (hk : d.entry.kind = c.entry.kind) (ho : d.entry.object = c.entry.object) :
    RevokeShared s c.entry := by
  intro q hq hit ⟨sl, hsl⟩
  obtain ⟨q', hq', -, hs, -⟩ := Krepi.Proofs.Objects.resolve_ok hsl
  rw [hq] at hq'; cases hq'
  have hr : (c.entry.kind != .reply) = true := by
    cases hka : c.entry.kind <;> rw [hka] at hit <;> first | rfl | cases hit
  have h1 : s.countsFor q c.entry.object.slot.toNat c.entry = true := by
    simp only [State.countsFor, hcf, hr, hq, hsl, BEq.rfl, Bool.and_self]
  have h2 : s.countsFor q c.entry.object.slot.toNat d.entry = true := by
    simp only [State.countsFor, hdf, hk, ho, hr, hq, hsl, BEq.rfl, Bool.and_self]
  rw [hn q (Krepi.Proofs.Objects.mem_pool_all q) _
    (Krepi.Proofs.Objects.slot?_eq_some_iff.1 hs).1]
  have hnd : [c, d].Nodup := List.pairwise_pair.2 hne
  exact hnd.length_le_of_subset fun x hx => List.forall_mem_cons.2 ⟨List.mem_filter.2 ⟨hc, h1⟩,
    List.forall_mem_singleton.2 (List.mem_filter.2 ⟨hd, h2⟩)⟩ x hx

/-- The deletion of the source of a move on the state with its reservation
usable: it succeeds without a premise on the owner of the object, which the
received capability still counts for, and the nearest live ancestor is the
second live reference of the path of the reservation. -/
theorem commit_source (hw : s.WellFormed) (hn : s.Counted) (hl : s.LinksMatch)
    (hp : s.PathsMatch) (hu : s.UsageCovers) (ha : s.Attenuated) (ho : s.objects.WellFormed)
    (hc : s.checkCommit r = .ok e) (hs : e.state = .reservedMove) {q : EntryRef}
    (hq : e.path.headD .none = q) :
    ∃ x u, Removable (commitSet s r e) q.process.toNat q.slot.toNat x ∧
      x.ref q.process.toNat q.slot.toNat = q ∧
      (commitSet s r e).nearest x.path = (e.path.filter s.live).getD 1 .none ∧
      (commitSet s r e).remove q.process.toNat q.slot.toNat = .ok u := by
  obtain ⟨hd, hr, hsrc, -⟩ := checkCommit_ok hc
  have hql := (hsrc hs).1
  rw [hq] at hql
  have hrl := live_of_reservedAt hr
  have hfl := (reserved_state hd hr).2
  have hcr : (⟨r.process.toNat, r.slot.toNat, e⟩ : Cell) ∈ s.cells := mk_mem_cells.2 hd
  have hnq : s.nearest e.path = q :=
    (CapWritesLemmas.nearest_head (by rw [hq]; exact hql)).trans hq
  obtain ⟨x, hdx, hxf, hxc, hxr, hxe⟩ := live_cell hql
  have hpath := CapTreeLemmas.path_nearest (hp _ hcr hfl) (hnq ▸ ne_none_of_live hql)
  simp only [hnq, hxe] at hpath
  have hne : q ≠ r := by
    rintro rfl
    cases hdx.symm.trans hd
    exact absurd (congrArg List.length hpath) (by rw [List.length_cons]; omega)
  have hpi : ¬(q.process.toNat = r.process.toNat ∧ q.slot.toNat = r.slot.toNat) :=
    fun h => hne (live_inj hql hrl h.1 h.2)
  have hat := ha _ hcr hfl
  simp only [State.attenuated, hnq, hxe, (live_iff.1 hql).1, Bool.false_or, Bool.and_eq_true,
    beq_iff_eq] at hat
  have hsh : RevokeShared (commitSet s r e) x := transfer_shared hn hxc hcr
    (fun h => hpi ⟨congrArg Cell.process h, congrArg Cell.slot h⟩) hxf hfl hat.1.1.1.symm
    hat.1.1.2.symm
  have hU : usable (commitSet s r e) = usable s := usable_commit hd hfl
  obtain ⟨hl', hu'⟩ := transfer_usable.1 (hU ▸ transfer_usable.2 ⟨hl, hu⟩)
  have hv : (commitSet s r e).live = s.live := by rw [← usable_live, hU, usable_live]
  have hA : At (commitSet s r e) q.process.toNat q.slot.toNat x := by
    refine ⟨commitSet_wellFormed hw hd hfl, ?_, hxf⟩
    rw [commitSet, entry?_setEntry_ne _ _ (by omega), ← deref?_eq, hdx]
  obtain ⟨u, hrm, -⟩ := revoke_remove hA hu' ho hsh
  refine ⟨x, u, ⟨hA, hl', hu', ho, .inr (revoke_releaseKeys hsh)⟩, hxr, ?_, hrm⟩
  rw [CapTreeLemmas.nearest_eq_head, hv, hpath]
  cases x.path.filter s.live <;> rfl

theorem checkCommit_error {y : CapabilityError} (h : s.checkCommit r = .error y)
    (o : Krepi.Spec.Objects.ObjectError) : y ≠ .object o := by
  rintro rfl
  unfold State.checkCommit at h
  split at h
  · simp only at h
    repeat' split at h
    all_goals cases h
  · cases h

end Source

theorem transfer_none :
    (entryRefOf capabilities.removal.Deletion.NONE.reference).isNone = true := by
  unfold capabilities.removal.Deletion.NONE
  exact congrArg EntryRef.isNone entryRefOf_none

/-! ## The checks -/

section Checks

variable {st : capabilities.reads.Stored} {ws : objects.WriteSet} {s : State} {P : List EntryRef}
  {above : capabilities.reads.Ancestors} (r source : capabilities.EntryRef)

/-- `transfer::moved`, with the first reference of the path of a live
reservation as the source: the deletion of the source, while it is live with
the reservation in its `moving`, with the next live ancestor. -/
@[step] theorem moved_spec (hU : Usize64) (h : Reads st ws s) (ha : AncestorsOf s P above)
    (hr : s.live (entryRefOf r) = true) (hs : P.headD .none = entryRefOf source) :
    capabilities.transfer.moved st ws r source above ⦃ d =>
      if s.live (entryRefOf source) &&
          (s.deref? (entryRefOf source)).any (·.moving == entryRefOf r)
      then ∃ a, d = .Ok ⟨source, a⟩ ∧ entryRefOf a = (P.filter s.live).getD 1 .none
      else d = .Err .TransferGone ⦄ := by
  obtain ⟨m, hm, vm⟩ := spec_iff.mp (linked_spec hU source h .Moving)
  obtain ⟨q, hq, vq⟩ := spec_iff.mp (nearest_spec ha)
  have hl : 1 < above.live.val.length := by rw [above.live.property]; decide
  have hne {y : EntryRef} (hy : s.live y = false) : (y == entryRefOf r) = false :=
    beq_eq_false_iff_ne.2 fun h => by rw [h, hr] at hy; cases hy
  unfold capabilities.transfer.moved
  simp only [hq, hm, same_reference_eq, bind_ok, index_usize_eq above.live 1#usize hl]
  cases hv : s.live (entryRefOf source) with
  | false =>
    by_cases h1 : entryRefOf q = entryRefOf source
    · have hi := nearest_isNone_or_live s P
      rw [← vq, h1, hv] at hi
      rw [ite_eq_left (hi.resolve_right Bool.false_ne_true)] at vm
      simp only [vm, hne (not_live_none s), ite_self, Bool.false_eq_true, ↓reduceIte]
      exact spec_of_eq rfl rfl
    · simp only [beq_eq_false_iff_ne.2 h1, Bool.false_eq_true, ↓reduceIte]
      exact spec_of_eq rfl rfl
  | true =>
    obtain ⟨hi, x, hx, -⟩ := live_iff.1 hv
    have h1 : entryRefOf q = entryRefOf source :=
      vq.trans ((CapWritesLemmas.nearest_head (hs ▸ hv)).trans hs)
    have h2 : (entryRefOf m == entryRefOf r) = (x.moving == entryRefOf r) := by
      rw [vm, hi, ite_eq_right Bool.false_ne_true, State.entryOf, hx]
      show (s.liveOr x.moving == _) = _
      unfold State.liveOr
      cases hd : s.live x.moving
      · exact (hne (not_live_none s)).trans (hne hd).symm
      · rfl
    simp only [h1, h2, hx, Option.any_some, BEq.rfl, Bool.true_and, ↓reduceIte]
    cases x.moving == entryRefOf r
    · exact spec_of_eq rfl rfl
    · refine spec_of_eq rfl ⟨_, rfl, ?_⟩
      rw [← pad16_getD, ← ha.live, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hl]
      rfl

/-- The state that the checks read is reserved exactly when the reference names
a reservation. -/
theorem transfer_reserved (s : State) (q : EntryRef) :
    stateReserved (if s.live q then (s.entryOf q).state else .empty) = s.reservedAt q := by
  cases h : s.live q
  · cases hr : s.reservedAt q
    · rfl
    · rw [live_of_reservedAt hr] at h; cases h
  · obtain ⟨hn, e, hd, -, he, hg⟩ := live_iff.1 h
    simp only [State.reservedAt, State.entryOf, hd, hn, he, hg, reserved_eq_state, ↓reduceIte,
      Option.getD_some, Option.any_some, BEq.rfl, Bool.and_true, Bool.not_false, Bool.true_and]

/-- The deletion that the commit of the reservation `e` makes: that of the
source of a move, with the next live ancestor, and none for a copy. -/
def SourceOf (s : State) (e : Entry) (d : Deletion) : Prop :=
  if e.state = .reservedMove then entryRefOf d.reference = e.path.headD .none ∧
    entryRefOf d.ancestor = (e.path.filter s.live).getD 1 .none
  else d = capabilities.removal.Deletion.NONE

/-- `transfer::commit`: the checks of `State.checkCommit`, and the deletion. -/
@[step] theorem commit_spec (hU : Usize64) (h : Reads st ws s) :
    capabilities.transfer.commit st ws r ⦃ d =>
      Agrees (fun d e => SourceOf s e d) errorOf d (s.checkCommit (entryRefOf r)) ⦄ := by
  obtain ⟨x, hx, vx⟩ := spec_iff.mp (state_of_spec hU r h)
  obtain ⟨l, hl, vl⟩ := spec_iff.mp (path_spec hU r h)
  obtain ⟨a, ha, va⟩ := spec_iff.mp (ancestors_spec hU h l)
  replace va := va.of_pad vl
  have hhead : entryRefOf (l.val.headD .NONE) = (s.entryOf (entryRefOf r)).path.headD .none := by
    rw [entryRefOf_headD, vl, headD_pad]
  unfold capabilities.transfer.commit
  simp only [hx, hl, ha, is_reserved_eq, is_move_eq, bind_ok,
    index_zero_eq l (by decide) capabilities.EntryRef.NONE, vx, transfer_reserved]
  cases hr : s.reservedAt (entryRefOf r) with
  | false =>
    refine spec_of_eq rfl ?_
    unfold State.checkCommit
    cases s.deref? (entryRefOf r) <;> simp only [hr] <;> rfl
  | true =>
    have hlive := live_of_reservedAt hr
    obtain ⟨e, hd, -, -, -, he⟩ := live_cell hlive
    rw [he] at hhead va
    simp only [he, hlive, ↓reduceIte, State.checkCommit, hd, hr, va.marked, Bool.not_true,
      Bool.false_eq_true]
    by_cases hm : e.state = .reservedMove
    · obtain ⟨d, hd', vd⟩ := spec_iff.mp (moved_spec r (l.val.headD .NONE) hU h va
        hlive hhead.symm)
      rw [hhead] at vd
      simp only [hm, hd', bind_ok, BEq.rfl, ↓reduceIte, Bool.true_and]
      cases hc : s.live (e.path.headD .none) &&
          (s.deref? (e.path.headD .none)).any (·.moving == entryRefOf r) with
      | false =>
        rw [hc, ite_eq_right Bool.false_ne_true] at vd
        subst vd
        simp only [branch_err, from_residual_err, bind_ok, Bool.not_false, ↓reduceIte]
        exact spec_of_eq rfl rfl
      | true =>
        rw [hc, ite_eq_left rfl] at vd
        obtain ⟨b, rfl, vb⟩ := vd
        cases s.markedAncestor e.path <;>
          simp only [branch_ok, bind_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        · refine spec_of_eq rfl ?_
          show SourceOf s e _
          rw [SourceOf, ite_eq_left hm]; exact ⟨hhead, vb⟩
        · exact spec_of_eq rfl rfl
    · have hb : (e.state == .reservedMove) = false := beq_eq_false_iff_ne.2 hm
      simp only [hb, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
      cases s.markedAncestor e.path <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · refine spec_of_eq rfl ?_
        show SourceOf s e _
        rw [SourceOf, ite_eq_right hm]
      · exact spec_of_eq rfl rfl

/-- `transfer::abort`: the deletion of the reservation, or none when it is
gone. -/
@[step] theorem abort_spec (hU : Usize64) (h : Reads st ws s) :
    capabilities.transfer.abort st ws r ⦃ d =>
      if s.reservedAt (entryRefOf r) then d.reference = r ∧
        entryRefOf d.ancestor = s.nearest (s.entryOf (entryRefOf r)).path
      else d = capabilities.removal.Deletion.NONE ⦄ := by
  obtain ⟨x, hx, vx⟩ := spec_iff.mp (state_of_spec hU r h)
  obtain ⟨l, hl, vl⟩ := spec_iff.mp (path_spec hU r h)
  obtain ⟨a, ha, va⟩ := spec_iff.mp (ancestors_spec hU h l)
  obtain ⟨q, hq, vq⟩ := spec_iff.mp (nearest_spec (va.of_pad vl))
  unfold capabilities.transfer.abort
  simp only [hx, hl, ha, hq, is_reserved_eq, bind_ok, vx, transfer_reserved]
  cases s.reservedAt (entryRefOf r)
  · exact spec_of_eq rfl rfl
  · exact spec_of_eq rfl ⟨rfl, vq⟩

end Checks

/-! ## The write of the reservation, the results and the two entries -/

section Entries

variable {t : objects.ObjectTable} {T : capabilities.Tables} (ws : objects.WriteSet)
  (r : capabilities.EntryRef)

/-- `transfer::receive`: the error of the checks, else that of the stage, and
else the write that makes the reservation usable on its copy, with its error
or, after it, the deletion of the checks. -/
def receiveIn (source : Checked Deletion) (staged : core.result.Result Unit objects.ObjectError) :
    Checked Deletion × objects.WriteSet :=
  match source, staged with
  | .Err a, _ => (.Err a, ws)
  | .Ok _, .Err a => (.Err (ofObject a), ws)
  | .Ok d, .Ok _ => (mapOk (fun _ => d) (writeState ws r .Usable).1, (writeState ws r .Usable).2)

theorem receive_eq (source : Checked Deletion)
    (staged : core.result.Result Unit objects.ObjectError) :
    capabilities.transfer.receive ws source staged r = ok (receiveIn ws r source staged) := by
  unfold capabilities.transfer.receive receiveIn
  cases source <;> cases staged <;> simp only [branch_ok, branch_err, from_residual_err, bind_ok,
    carried_eq, carriedIn, restate_eq, removal_uncurry]
  cases (writeState ws r .Usable).1 <;>
    simp only [branch_ok, branch_err, from_residual_err, bind_ok, mapOk]

theorem received_eq (y : Checked Unit) :
    capabilities.transfer.received y r = ok (mapOk (fun _ => handleIn r) y) := by
  unfold capabilities.transfer.received
  cases y <;> simp only [branch_ok, branch_err, from_residual_err, bind_ok, handle_of_eq, mapOk]

/-- `transfer::aborted`: whether the call had a reservation to delete. -/
def abortedIn (d : Deletion) (deleted : Checked Unit) : Checked capabilities.AbortResult :=
  mapOk (fun _ => if (entryRefOf d.reference).isNone then .Gone else .Aborted) deleted

theorem aborted_eq (d : Deletion) (deleted : Checked Unit) :
    capabilities.transfer.aborted d deleted = ok (abortedIn d deleted) := by
  unfold capabilities.transfer.aborted abortedIn
  cases deleted <;> simp only [branch_ok, branch_err, from_residual_err, bind_ok, is_none_eq, mapOk]
  cases (entryRefOf d.reference).isNone <;> rfl

variable {ws r}

/-- `Tables::commit` after its checks gave `d` and its stage `y`, for any buffer. -/
theorem commit_eq {d : Checked Deletion}
    {y : core.result.Result Unit objects.ObjectError × objects.WriteSet}
    (hd : capabilities.transfer.commit ⟨t.capability_tables, T.slots⟩ ws r = ok d)
    (hs : objects.write_set.WriteSet.stage ws t (reservationKey r d) = ok y) :
    capabilities.Tables.commit T t ws r =
      Aeneas.Std.bind (capabilities.Tables.delete T t (receiveIn y.2 r d y.1).2
        (receiveIn y.2 r d y.1).1 (reservationKey r d)) fun x =>
          ok (mapOk (fun _ => handleIn r) x.1, x.2.1, x.2.2) := by
  unfold capabilities.Tables.commit
  simp only [entries_eq, stored_eq, hd, key_eq, hs, receive_eq, received_eq, bind_ok,
    removal_uncurry]
  rfl

/-- `Tables::abort` after its check gave `d`, for any buffer. -/
theorem abort_eq {d : Deletion}
    (hd : capabilities.transfer.abort ⟨t.capability_tables, T.slots⟩ ws r = ok d) :
    capabilities.Tables.abort T t ws r =
      Aeneas.Std.bind (capabilities.Tables.delete T t ws (.Ok d) (tableKey r)) fun x =>
        ok (abortedIn d x.1, x.2.1, x.2.2) := by
  unfold capabilities.Tables.abort
  simp only [entries_eq, stored_eq, hd, table_key_eq, aborted_eq, bind_ok]
  rfl

/-- The key of the call, staged by it and again by a deletion that is none. -/
theorem transfer_twice (k₀ k : Krepi.Spec.Objects.Key) : k ∈ [k₀, k₀] ↔ k ∈ [k₀] := by
  rw [List.mem_cons, or_iff_right_of_imp List.mem_singleton.2]

/-- `Tables::commit` proves `TablesCommit`. -/
theorem tables_commit_spec : TablesCommit := by
  intro hU T t ws B s r keys hB hroom hw hn hl hp hu ha ho
  have h := run_start hB
  have hr := roomFor_of_room hB.buffer_eq hroom
  obtain ⟨d, hd, vd⟩ := spec_iff.mp (commit_spec r hU (reads_of_run h))
  have hks : keys = s.commitKeys (entryRefOf r) := rfl
  clear_value keys
  unfold State.commitKeys at hks
  cases hc : s.checkCommit (entryRefOf r) with
  | error y =>
    rw [hc] at vd hks
    subst hks
    cases d with
    | Ok _ => exact vd.elim
    | Err a =>
      have hm : keyOf (tableKey r) ∈ stagedKeys r.process.val [] := List.mem_singleton.2 rfl
      obtain ⟨ws1, hst, h1⟩ := run_stage hU h hr (List.forall_mem_nil _) hm
      obtain ⟨ws2, he, h2⟩ := delete_err (other := tableKey r) hU h1 hr
        (List.forall_mem_singleton.2 hm) hm ho a
      have hE := commit_eq hd hst
      simp only [reservationKey, receiveIn, he, bind_ok, mapOk] at hE
      rw [show s.commit (entryRefOf r) = .error y by rw [State.commit, hc]; rfl]
      exact spec_of_eq hE (wrote_err vd (checkCommit_error hc) (run_congr h2
        (transfer_twice _) fun _ => id))
  | ok e =>
    rw [hc] at vd hks
    simp only at hks
    cases d with
    | Err _ => exact vd.elim
    | Ok d =>
    replace vd : SourceOf s e d := vd
    have hm : keyOf (entryKey r) ∈ stagedKeys r.process.val keys :=
      keyOf_entryKey r ▸ mem_stagedKeys (by rw [hks]; split <;> exact List.mem_cons_self)
    obtain ⟨ws1, hst, h1⟩ := run_stage hU h hr (List.forall_mem_nil _) hm
    obtain ⟨ws2, e2, h2⟩ := run_restate (run_congr (changed' := [keyOf (entryKey r)]) h1
      (fun _ => Iff.rfl) (List.forall_mem_nil _)) .Usable rfl
      ⟨List.mem_cons_self, List.mem_cons_self⟩ (checkCommit_ok hc).1
    have hE := commit_eq hd hst
    simp only [reservationKey, receiveIn, e2, mapOk] at hE
    -- the deletion, with its state and items those of the specification
    suffices hS : ∃ T' ws3 u, capabilities.Tables.delete T t ws2 (.Ok d) (entryKey r) =
        ok (.Ok (), T', ws3) ∧ s.commit (entryRefOf r) = .ok (u, Handle.make
          (entryRefOf r).slot.toNat (entryRefOf r).generation.toNat) ∧
        Run t ws (stagedKeys r.process.val keys) (keys.map itemKey) T' ws3 u by
      obtain ⟨T', ws3, u, he, hz, h3⟩ := hS
      simp only [he, bind_ok] at hE
      rw [hz]
      exact spec_of_eq hE (wrote_ok (s := s) (word64_handleIn r) h3)
    rw [State.commit, hc, exc_ok_bind]
    by_cases hmv : e.state = .reservedMove
    · obtain ⟨x, u, hR, href, hnx, hrm⟩ := commit_source hw hn hl hp hu ha ho hc hmv rfl
      rw [SourceOf, ite_eq_left hmv] at vd
      simp only [hmv, BEq.rfl, ↓reduceIte] at hks ⊢
      obtain ⟨T', ws3, he, h3⟩ := (delete_spec (other := entryKey r) hU h2 hr
        (List.forall_mem_singleton.2 hm) hm
        (fun k hk => mem_stagedKeys (by rw [hks]; exact List.mem_cons_of_mem _ hk)) hR
        (vd.1.trans href.symm) (vd.2.trans hnx.symm)).1 u hrm
      refine ⟨T', ws3, u, he, cap_bind_ok.2 ⟨u, hrm, rfl⟩, ?_⟩
      rw [keyOf_entryKey] at h3
      rw [hks]
      exact run_congr h3 (fun _ => (List.perm_append_singleton _ _).mem_iff)
        fun _ => (List.perm_append_singleton _ _).mem_iff.1
    · rw [SourceOf, ite_eq_right hmv] at vd
      subst vd
      simp only [beq_iff_eq, hmv, ↓reduceIte] at hks ⊢
      obtain ⟨ws3, he, h3⟩ := delete_none (other := entryKey r) hU h2 hr
        (List.forall_mem_singleton.2 hm) hm ho transfer_none
      rw [keyOf_entryKey] at h3
      rw [hks]
      exact ⟨T, ws3, _, he, rfl, run_congr h3 (transfer_twice _) fun _ => id⟩

/-- `Tables::abort` proves `TablesAbort`. -/
theorem tables_abort_spec : TablesAbort := by
  intro hU T t ws B s r keys hB hroom hw hl hu ho hcov
  have h := run_start hB
  have hr := roomFor_of_room hB.buffer_eq hroom
  obtain ⟨d, hd, vd⟩ := spec_iff.mp (abort_spec r hU (reads_of_run h))
  have hE := abort_eq hd
  have hks : keys = s.abortKeys (entryRefOf r) := rfl
  clear_value keys
  cases hz : s.reservedAt (entryRefOf r) with
  | false =>
    rw [hz, ite_eq_right Bool.false_ne_true] at vd
    subst vd
    obtain rfl : keys = [] := by rw [hks, State.abortKeys, hz]; rfl
    rw [show s.abort (entryRefOf r) = .ok (s, .gone) by rw [State.abort, hz]; rfl]
    obtain ⟨ws1, he, h1⟩ := delete_none (other := tableKey r) hU h hr (List.forall_mem_nil _)
      (List.mem_singleton.2 rfl) ho transfer_none
    simp only [he, bind_ok, abortedIn, transfer_none, mapOk, ↓reduceIte] at hE
    exact spec_of_eq hE (wrote_ok (p := r.process.val) (keys := []) (s := s) rfl h1)
  | true =>
    rw [hz, ite_eq_left rfl] at vd
    obtain ⟨e, hde, hf, -, href, hent⟩ := live_cell (live_of_reservedAt hz)
    have hR : Removable s (entryRefOf r).process.toNat (entryRefOf r).slot.toNat e :=
      ⟨⟨hw, hde, hf⟩, hl, hu, ho, Or.inl hcov⟩
    rw [State.abortKeys, hz, ite_eq_left rfl] at hks
    have hp : keyOf (tableKey r) ∈ stagedKeys r.process.val keys := by
      refine process_mem_staged ?_
      rw [hks, ← word32_toNat, ← entryRefOf_process]
      exact record_mem_removeKeys _ _ _
    have hnone : (entryRefOf d.reference).isNone = false := by
      rw [vd.1]; exact (live_iff.1 (live_of_reservedAt hz)).1
    have hdel := delete_spec (other := tableKey r) hU h hr (List.forall_mem_nil _) hp
      (fun k hk => mem_stagedKeys (hks ▸ hk)) hR ((congrArg entryRefOf vd.1).trans href.symm)
      (hent ▸ vd.2)
    rw [State.abort, hz, ite_eq_left rfl]
    cases hs : s.remove (entryRefOf r).process.toNat (entryRefOf r).slot.toNat with
    | ok u =>
      obtain ⟨T', ws', he, h'⟩ := hdel.1 u hs
      simp only [he, bind_ok, abortedIn, hnone, mapOk, Bool.false_eq_true, ↓reduceIte] at hE
      refine spec_of_eq hE (wrote_ok (s := s) (b := AbortResult.aborted) rfl ?_)
      rw [hks, stagedKeys_removeKeys hR.toAt]
      simpa only [List.append_nil] using h'
    | error y =>
      obtain ⟨a, ws', he, ha, hn, h'⟩ := hdel.2 y hs
      simp only [he, bind_ok, abortedIn, mapOk] at hE
      exact spec_of_eq hE (wrote_err ha hn h')

end Entries

end Krepi.Proofs.Capabilities.Refinement
