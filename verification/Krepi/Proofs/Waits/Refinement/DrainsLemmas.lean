module

public import Krepi.Statements.Waits.Release
public import Krepi.Statements.Waits.WaitSets
public import Krepi.Proofs.Waits.Refinement.BlocksLemmas
public import Krepi.Proofs.Waits.Refinement.LookupsLemmas
import all Krepi.Proofs.Waits.Refinement.LookupsLemmas
import Krepi.Proofs.Waits.Refinement.WordSpecLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Waits: the drain of an object, the scan of a wait and the endpoints of a wait set

`drain` ends one wait on an object, `revoked` asks whether a wait goes through the subtree of a
revocation, and `sources` gives the live endpoints of a wait set, each in the form of its
statement. Each function has first an equation of its code on every path (`drained_eq`,
`drain_code_eq` and the like). `drained_spec` relates the wait that `drain` ends to
`State.drained`; `entries_waited` and `positions_within` relate the six entries that `revoked`
asks about, and the positions among them, to those of the specification. `LookupsLemmas` is read
with `import all`: the type of `scan_eq` names a proof of that module that is not exported.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Waits
open Krepi.Spec.Objects (ObjectTable WriteSet)
open Krepi.Spec.Waits
open Krepi.Statements Krepi.Statements.Waits
open Krepi.Statements.Waits.Objects (refOf tableOf)
open Krepi.Statements.Waits.Caps (entryRefOf)
open Krepi.Proofs.Objects.Refinement (spec_iff spec_of_eq)
open Krepi.Proofs.Waits.WaitStateLemmas Krepi.Proofs.Waits.WaitQueueLemmas
open Krepi.Proofs.Waits.Refinement.CodeLemmas Krepi.Proofs.Waits.Refinement.ObjectsLemmas
open Krepi.Proofs.Waits.Refinement.ShowsLemmas Krepi.Proofs.Waits.Refinement.SpecLemmas
open Krepi.Proofs.Waits.Refinement.ViewLemmas

namespace Krepi.Proofs.Waits.Refinement.EntryLemmas

variable {w : waits.Waits} {wc : waits.WaitCopies} {t : objects.ObjectTable}
  {ws : objects.WriteSet} {B : WriteSet} {s : State}

/-! ## The wait that a drain ends -/

/-- What a drain resolves: the notification, or the bound thread of an endpoint. -/
def askedOf : waits.DrainTarget → objects.ObjectRef × objects.ObjectKind
  | .Notification o => (o, .Notification)
  | .Endpoint _ r => (r, .Thread)

/-- The wait that a drain ends, with the position of its wait set, given how the reference
resolves: that of the first waiter, or that of the bound thread; a stale one has none. -/
def drainedIn (V : View) (x : waits.DrainTarget)
    (y : core.result.Result objects.Slot objects.ObjectError) :
    core.result.Result (Option (waits.Wait × Option Nat)) waits.WaitsError :=
  match x, y with
  | .Notification o, .Ok _ => .Ok ((V.noticeOf o).waiters.first.map fun j =>
      ((V.wait j.val).wait, V.waitsOn (V.wait j.val).wait .Notification o))
  | .Endpoint ep r, .Ok _ =>
    .Ok ((V.waitsOn (V.waitOf r) .Endpoint ep).map fun p => (V.waitOf r, some p))
  | .Notification _, .Err e => .Err (refusal e)
  | .Endpoint _ _, .Err .WrongPool => .Err .WrongPool
  | .Endpoint _ _, .Err _ => .Ok none

/-- The end that a drain gives the wait `x`: `PeerClosed`, or a report with the position. -/
def releasedEnd (V : View) (x : waits.Wait) : Option Nat → waits.Ending
  | none => endingOf V x .PeerClosed
  | some p => reportedEnd V x.thread noMarks (oneMark p)

/-- `drained` on every path. -/
theorem drained_eq (h : WaitsShaped wc) (x : waits.DrainTarget) :
    waits.drained w wc t x = (do
      let y ← objects.table.ObjectTable.resolve t (askedOf x).1 (askedOf x).2
      ok (mapResult (·.map fun z => (z.1, z.2.map (scalarOf .Usize))) id
        (drainedIn (viewOf w wc) x y), t, putBack t)) := by
  cases x with
  | Notification o =>
    refine congrArg (Aeneas.Std.bind _) (funext fun y => ?_)
    cases y <;> simp only [resolution_eq, mapResult, branch_ok, branch_err, from_residual_err,
      bind_ok, first_waiter_eq h, drainedIn, Option.map_map] <;> rfl
  | Endpoint ep r =>
    refine congrArg (Aeneas.Std.bind _) (funext fun y => ?_)
    cases y with
    | Ok _ => simp only [resolution_eq, mapResult, bind_ok, bound_waiter_eq h, drainedIn,
        Option.map_map]; rfl
    | Err e => cases e <;> simp only [resolution_eq, mapResult, bind_ok, refusal] <;> rfl

/-- The position at which a wait is on a source is one of the four. -/
theorem waitsOn_lt {V : View} {x : waits.Wait} {k : waits.SourceKind} {o : objects.ObjectRef}
    {p : Nat} (h : V.waitsOn x k o = some p) : p < 4 := by
  unfold View.waitsOn at h
  split at h
  · exact (positionOf_some h).1
  · cases h

theorem drainedIn_lt {V : View} {x : waits.DrainTarget}
    {y : core.result.Result objects.Slot objects.ObjectError} {z : waits.Wait} {p : Nat}
    (h : drainedIn V x y = .Ok (some (z, some p))) : p < 4 := by
  cases x <;> cases y
  case Notification.Err => cases h
  case Endpoint.Err e => cases e <;> cases h
  all_goals
    simp only [drainedIn, core.result.Result.Ok.injEq, Option.map_eq_some_iff,
      Prod.mk.injEq] at h
  · obtain ⟨j, -, -, h⟩ := h; exact waitsOn_lt h
  · obtain ⟨q, h, -, hq⟩ := h; cases hq; exact waitsOn_lt h

/-- `drain` on every path: the wait that `drained` names ends, or nothing is written. -/
theorem drain_code_eq (h : WaitsShaped wc) (x : waits.DrainTarget) :
    waits.drain w wc t ws x = (do
      let y ← objects.table.ObjectTable.resolve t (askedOf x).1 (askedOf x).2
      match drainedIn (viewOf w wc) x y with
      | .Err e => ok (.Err e, wc, t, putBack t, ws)
      | .Ok none => ok (.Ok none, wc, t, putBack t, ws)
      | .Ok (some (z, p)) => do
        let (o, wc', ws') ← waits.end_wait w wc t ws z (releasedEnd (viewOf w wc) z p)
        ok (.Ok o, wc', t, putBack t, ws')) := by
  unfold waits.drain
  rw [drained_eq h]
  obtain ⟨y, hy, -⟩ := spec_iff.1 (resolve_spec t (askedOf x).1 (askedOf x).2)
  simp only [hy, bind_ok, uncurry_apply_pair]
  rcases hd : drainedIn (viewOf w wc) x y with (_ | ⟨z, _ | p⟩) | e
  · simp only [mapResult, Option.map_none, branch_ok, bind_ok]; rfl
  · simp only [mapResult, Option.map_some, Option.map_none, branch_ok, bind_ok,
      uncurry_apply_pair]
    rw [released_eq h z none nofun, bind_ok]
    rfl
  · obtain ⟨hp, hv⟩ := position_lt (drainedIn_lt hd)
    simp only [mapResult, Option.map_some, branch_ok, bind_ok, uncurry_apply_pair]
    rw [released_eq h z (some _) fun _ e => Option.some.inj e ▸ hp, bind_ok]
    dsimp only
    rw [hv]
    rfl
  · simp only [mapResult, branch_err, from_residual_err, bind_ok]; rfl

/-- The position at which a present thread waits on an endpoint. -/
theorem waitsOn_endpoint {a : ObjectTable} {V₀ V : View} {i : Nat} {r : objects.ObjectRef}
    (h : Shows a V₀ V s) (hr : Present a .thread i r) (ep : objects.ObjectRef) :
    V.waitsOn (V.waitOf r) .Endpoint ep = s.waitsOnEndpoint i (refOf ep) := by
  have hk : waitKindOf (V.waitOf r).kind = (s.waitAt i).kind :=
    congrArg WaitRecord.kind (h.waitOf hr)
  rw [View.waitsOn, State.waitsOnEndpoint, ← hk, onSet_waitKindOf]
  split
  · next hs => rw [(waitOf_own (fun e => by rw [e] at hs; cases hs)).2, h.positionOf hr]; rfl
  · rfl

/-- The code and the specification agree on the wait that a drain ends: both refuse the target,
or no wait is on the object, or it is that of thread slot `i`, at the position `p`. -/
theorem drained_spec (h : StateRepr w wc t ws B s) (x : waits.DrainTarget)
    (hx : match x with
      | .Notification _ => SameLive t s .notification
      | .Endpoint _ _ => SameLive t s .thread)
    (hw : s.WellFormed) (hs : Settled s) (hn : NoticesCurrent s) :
    ∃ y, objects.table.ObjectTable.resolve t (askedOf x).1 (askedOf x).2 = ok y ∧
      ((∃ e, drainedIn (viewOf w wc) x y = .Err e ∧
          s.drained (drainTargetOf x) = .error (errorOf e)) ∨
        (drainedIn (viewOf w wc) x y = .Ok none ∧ s.drained (drainTargetOf x) = .ok none) ∨
        ∃ i p, drainedIn (viewOf w wc) x y = .Ok (some (((viewOf w wc).wait i).wait, p)) ∧
          s.drained (drainTargetOf x) = .ok (some (i, p)) ∧ (s.waitAt i).kind ≠ .none ∧
            ∀ q, p = some q → (s.waitAt i).kind = .waitSet) := by
  have hS := shows_of_repr h
  cases x with
  | Notification o =>
    rcases resolved h (k := .Notification) rfl hx o with ⟨e, z, hr, hz, he⟩ | ⟨y, z, hr, hz, hp⟩
    · refine ⟨_, hr, .inl ⟨refusal e, rfl, ?_⟩⟩
      simp only [drainTargetOf, State.drained, State.resolveNotification,
        show s.table.resolve (refOf o) .notification = _ from hz, he]
      rfl
    have hr' : s.resolveNotification (refOf o) = .ok o.slot.val := by
      simp only [State.resolveNotification,
        show s.table.resolve (refOf o) .notification = _ from hz, refOf_slot_toNat]
    refine ⟨_, hr, .inr ?_⟩
    have hf : ((viewOf w wc).noticeOf o).waiters.first.map (·.val) =
        (s.notificationAt o.slot.val).waiters.first :=
      congrArg (fun n => n.waiters.first) (hS.noticeOf hp)
    simp only [drainTargetOf, drained_notification_eq hr', drainedIn, ← hf]
    cases hj : ((viewOf w wc).noticeOf o).waiters.first with
    | none => exact .inl ⟨rfl, rfl⟩
    | some j =>
      rw [hj] at hf
      have hq := (first_of_settled hw hs (.waiters o.slot.val)).2 j.val hf.symm
      have hk := kind_of_mem_queuesOf hq
      have hP := (hS.waiting hk).1
      have he : (viewOf w wc).waitsOn ((viewOf w wc).wait j.val).wait .Notification o =
          if (s.waitAt j.val).kind = .waitSet then s.positionOf j.val o.slot.val else none := by
        rw [View.waitsOn, hS.onSet_kind hk]
        by_cases hk' : (s.waitAt j.val).kind = .waitSet
        · rw [ite_eq_left (beq_iff_eq.2 hk'), ite_eq_left hk']
          exact hS.position_eq hP hp
            (follows_of_queue (chained_of_settled hw hs) (fun _ => hn) hq) hk'
        · rw [ite_eq_right (fun e => hk' (beq_iff_eq.1 e)), ite_eq_right hk']
      refine .inr ⟨j.val, _, rfl, congrArg (fun p => Except.ok (some (j.val, p))) he.symm, hk,
        fun q hq => ?_⟩
      rw [he] at hq
      split at hq
      · assumption
      · cases hq
  | Endpoint ep r =>
    rcases resolved_thread h hx r with ⟨e, hr, hz⟩ | ⟨y, hr, hz, hp⟩
    · refine ⟨_, hr, ?_⟩
      simp only [drainTargetOf, State.drained, hz]
      cases e <;> first | exact .inl ⟨_, rfl, rfl⟩ | exact .inr (.inl ⟨rfl, rfl⟩)
    · refine ⟨_, hr, .inr ?_⟩
      simp only [drainTargetOf, State.drained, hz, drainedIn, waitsOn_endpoint hS hp]
      cases hq : s.waitsOnEndpoint r.slot.val (refOf ep) with
      | none => exact .inl ⟨rfl, rfl⟩
      | some p =>
        have hk := (waitsOnEndpoint_some hq).1
        have hk' : (s.waitAt r.slot.val).kind ≠ .none := by rw [hk]; nofun
        rw [hS.waitOf_waiting hp hk']
        exact .inr ⟨_, _, rfl, rfl, hk', fun _ _ => hk⟩

theorem drain_refines : Drain := by
  intro hU w wc t ws B s target x keys h hL hw hs hn hR
  have hs := (holds_iff.1 hs).1
  have hS := shows_of_repr h
  obtain ⟨y, hy, hd⟩ := drained_spec h target hL hw hs hn
  rw [drain_code_eq h.shaped, hy, bind_ok]
  rcases hd with ⟨e, hx, hr⟩ | ⟨hx, hr⟩ | ⟨i, p, hx, hr, hk, hp⟩
  · rw [hx, drain_refused hr]
    exact spec_of_eq (a := (.Err e, wc, t, _, ws)) rfl ⟨tableKept_refl t, rfl, rfl, rfl⟩
  · rw [hx, drain_eq hr, show s.drained x = _ from hr]
    exact spec_of_eq (a := (.Ok none, wc, t, _, ws)) rfl
      ⟨tableKept_refl t, rfl, rfl, rfl, rfl⟩
  have hK : keys = (s.endKeys i).map itemKey := congrArg (List.map itemKey) (drainKeys_eq hr)
  clear_value keys; subst hK
  rw [hx, drain_eq hr, show s.drained x = _ from hr]
  dsimp only
  have he : EndsAs (releasedEnd (viewOf w wc) ((viewOf w wc).wait i).wait p)
      (some (match (generalizing := false) p with
        | some p => ⟨.success, .report (s.reportOf i [] [p])⟩
        | none => .only .peerClosed)) none p.toList ∧
      wokenIn ((viewOf w wc).wait i).wait.thread
        (releasedEnd (viewOf w wc) ((viewOf w wc).wait i).wait p) =
          some ((viewOf w wc).wait i).wait.thread := by
    cases p with
    | none => exact ⟨(hS.ending hn hk (o := .PeerClosed) (o' := .peerClosed) trivial).1, rfl⟩
    | some p => exact ⟨hS.reported hn (hp p rfl) (ready := []) (b := noMarks) (fun _ => Iff.rfl)
        (mem_oneMark (drainedIn_lt hx)), rfl⟩
  obtain ⟨⟨_, wc', ws'⟩, hs', rfl, hW, hc⟩ :=
    spec_iff.1 (end_wait_spec hU h hw hs hn hk rfl he.1 hR)
  rw [hs', bind_ok, uncurry_apply_pair, uncurry_apply_pair, he.2]
  exact spec_of_eq (a := (.Ok _, _, t, _, ws')) rfl
    ⟨tableKept_refl t, congrArg some (hS.waiting hk).1.1, hW,
      match wc'.completion, hc with | none, hc => hc.elim | some d, hc => ⟨d, rfl, hc⟩⟩

/-! ## The scan of a wait -/

/-- `revoked` on every path, whatever the scan of the capability tables answers. -/
theorem revoked_code_eq (h : WaitsShaped wc) (T : capabilities.Tables) (r : objects.ObjectRef)
    (g : capabilities.EntryRef) : waits.revoked w wc T t r g = (do
      let y ← objects.table.ObjectTable.resolve t r .Thread
      match y with
      | .Err e => ok (.Err (refusal e), t, putBack t)
      | .Ok _ => do
        let x := (viewOf w wc).waitOf r
        let es := (viewOf w wc).entriesOf x
        let (a, t', b) ← waits.scan T t g es
        ok (.Ok ((firstWithin es a).map fun e => ⟨x.generation, e,
          Std.Array.make 4#usize [marked a 2, marked a 3, marked a 4, marked a 5]⟩), t',
            fun u => putBack t (b u))) := by
  unfold waits.revoked
  refine congrArg (Aeneas.Std.bind _) (funext fun y => ?_)
  cases y with
  | Err e => simp only [resolution_eq, mapResult, branch_err, from_residual_err, bind_ok]; rfl
  | Ok _ =>
    simp only [resolution_eq, mapResult, branch_ok, bind_ok, wait_of_eq h, entries_of_eq h,
      revocation_eq]
    rfl

/-- The first item of a list with free places whose image satisfies `q`, by its place. -/
theorem find_place {α β : Type} (f : α → β) (q : β → Bool) (l : List (Option α)) :
    (((List.range l.length).find? fun p => ((l.getD p none).map f).any q).bind
      (l.getD · none)).map f = ((l.filterMap id).map f).find? q := by
  rw [List.find?_map]
  refine congrArg (Option.map f) ?_
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.find?_cons, List.find?_map]
    cases x with
    | none => simp only [List.getD_cons_zero, Option.map_none, Option.any_none, Option.bind_map]
              exact ih
    | some a =>
      simp only [List.getD_cons_zero, Option.map_some, Option.any_some, List.filterMap_cons,
        id_eq, List.find?_cons, Function.comp_apply]
      cases q (f a) with
      | true => rfl
      | false => simp only [Option.bind_map]; exact ih

/-- The entry of a position, while the thread waits on its wait set. -/
theorem entryAt_waited {a : ObjectTable} {V₀ V : View} {i : Nat} {r : objects.ObjectRef}
    (h : Shows a V₀ V s) (hr : Present a .thread i r) (p : Nat) :
    (V.entryAt (V.waitOf r) p).map entryRefOf = if (s.waitAt i).kind = .waitSet then
      (s.registrationAt i p).map (·.source.entry) else none := by
  have hk : waitKindOf (V.waitOf r).kind = (s.waitAt i).kind :=
    congrArg WaitRecord.kind (h.waitOf hr)
  rw [View.entryAt, ← hk, ← h.held hr]
  cases hc : (V.waitOf r).kind
  case WaitSet =>
    rw [(waitOf_own (by rw [hc]; nofun)).2]
    dsimp only [onSet, waitKindOf]
    cases V.held r p <;> rfl
  all_goals rfl

/-- The six entries of the code are those of the pending wait, in their order. -/
theorem entries_waited {a : ObjectTable} {V₀ V : View} {i : Nat} {r : objects.ObjectRef}
    (h : Shows a V₀ V s) (hr : Present a .thread i r) :
    ((V.entriesOf (V.waitOf r)).val.filterMap id).map entryRefOf = s.waitEntries i := by
  have hv := h.waitOf hr
  have hk : waitKindOf (V.waitOf r).kind = (s.waitAt i).kind := congrArg WaitRecord.kind hv
  have he : (V.waitOf r).entries.val.filterMap (·.map entryRefOf) = (s.waitAt i).entries :=
    congrArg WaitRecord.entries hv
  have hl : ∀ l : List (Option capabilities.EntryRef), l.length = 2 →
      [l.getD 0 none, l.getD 1 none] = l := fun l h => match l, h with | [_, _], _ => rfl
  rw [List.map_filterMap, View.entriesOf]
  change ([_, _] ++ positions.map (V.entryAt (V.waitOf r))).filterMap
    (fun x : Option capabilities.EntryRef => x.map entryRefOf) = _
  rw [List.filterMap_append, List.filterMap_map, State.waitEntries]
  simp only [Function.comp_def, entryAt_waited h hr, ← he, ← hk]
  rw [← hl _ (V.waitOf r).entries.property]
  cases (V.waitOf r).kind <;> first | rfl | exact List.append_nil _

section Within

variable {a : ObjectTable} {V₀ V : View} {i : Nat} {r : objects.ObjectRef}
  (g : capabilities.EntryRef) (hg : (entryRefOf g).isNone = false)
include hg

theorem withinIn_map (x : Option capabilities.EntryRef) :
    withinIn s g x = (x.map entryRefOf).any (s.inSubtree (entryRefOf g)) := by
  rw [withinIn, hg, Bool.not_false, Bool.true_and, Option.any_map]

variable (h : Shows a V₀ V s) (hr : Present a .thread i r)
include h hr

/-- The first of the six entries in the subtree is that of the pending wait. -/
theorem first_waited : let f := fun k => withinIn s g ((V.entriesOf (V.waitOf r)).val.getD k none)
    (firstWithin (V.entriesOf (V.waitOf r)) (Std.Array.make 6#usize
      [f 0, f 1, f 2, f 3, f 4, f 5])).map entryRefOf =
        (s.waitEntries i).find? (s.inSubtree (entryRefOf g)) := by
  intro f
  have hf := find_place entryRefOf (s.inSubtree (entryRefOf g)) (V.entriesOf (V.waitOf r)).val
  simp only [← withinIn_map g hg, entries_waited h hr] at hf
  exact hf

/-- The positions whose entries lie in the subtree, from the last four of the six answers. -/
theorem positions_waited :
    let f := fun k => withinIn s g ((V.entriesOf (V.waitOf r)).val.getD k none)
    positionsOf (Std.Array.make 4#usize [f 2, f 3, f 4, f 5]) =
      if (s.waitAt i).kind = .waitSet then
        s.positionsWith i (s.inSubtree (entryRefOf g) ·.entry) else [] := by
  intro f
  change positions.filter (fun p => withinIn s g (V.entryAt (V.waitOf r) p)) = _
  simp only [withinIn_map g hg, entryAt_waited h hr]
  split
  · exact List.filter_congr fun p _ => Option.any_map
  · rfl

end Within

theorem optionRel_map {α β γ δ : Type} {R : β → γ → Prop} {f : α → β} {k : α → δ} {g : δ → γ}
    (o : Option α) (h : ∀ a, R (f a) (g (k a))) : OptionRel R (o.map f) ((o.map k).map g) := by
  cases o with
  | none => trivial
  | some a => exact h a

theorem revoked_refines : Revoked := by
  intro hU w wc T t ws B s thread g h hC hg
  rw [revoked_code_eq h.shaped]
  have hL : SameLive t s .thread := fun r => by rw [hC.objects_eq]; rfl
  rcases resolved_thread h hL thread with ⟨e, hx, hr⟩ | ⟨y, hx, hr, hp⟩
  · rw [hx, bind_ok, revoked_refused hr]
    exact spec_of_eq (a := (.Err (refusal e), t, _)) rfl ⟨tableKept_refl t, rfl⟩
  have hS := shows_of_repr h
  rw [hx, bind_ok, revoked_eq hr, ← first_waited g hg hS hp, ← positions_waited g hg hS hp]
  dsimp only
  rw [scan_eq hU hC, bind_ok, uncurry_apply_pair, uncurry_apply_pair]
  exact spec_of_eq (a := (.Ok _, t, _)) rfl ⟨tableKept_refl t, optionRel_map _ fun _ =>
    congrArg (Revocation.mk · _ _) (congrArg WaitRecord.generation (hS.waitOf hp))⟩

/-! ## The endpoints of a wait set -/

/-- A reference to an endpoint that the object table of the code resolves, none for another. -/
def liveIn (t : objects.ObjectTable) (x : Option objects.ObjectRef) : Option objects.ObjectRef :=
  x.filter fun o => isOk ((tableOf t).resolve (refOf o) .endpoint)

/-- `live_endpoint` for all arguments. -/
theorem live_endpoint_eq (t : objects.ObjectTable) (x : Option objects.ObjectRef) :
    waits.live_endpoint t x = ok (liveIn t x, t, putBack t) := by
  cases x with
  | none => rfl
  | some o =>
    obtain ⟨y, hy, ha⟩ := spec_iff.1 (resolve_spec t o .Endpoint)
    change Agrees _ _ y ((tableOf t).resolve (refOf o) .endpoint) at ha
    rw [waits.live_endpoint, liveIn, Option.filter_some]
    dsimp only
    rw [hy, bind_ok]
    revert ha
    cases (tableOf t).resolve (refOf o) .endpoint <;> cases y <;> intro ha <;>
      first | rfl | exact ha.elim

/-- `sources`: by position, the endpoint that the caller registers there if it is live. -/
theorem sources_code_eq (h : WaitsShaped wc) (c : waits.Party) : waits.sources w wc t c =
    (let e := fun p => liveIn t (sourceIn ((viewOf w wc).held c.thread p) .Endpoint)
    ok (Std.Array.make 4#usize [e 0, e 1, e 2, e 3], t, putBack t)) := by
  have hp : 0#usize < 4#usize ∧ 1#usize < 4#usize ∧ 2#usize < 4#usize ∧ 3#usize < 4#usize :=
    ⟨by decide, by decide, by decide, by decide⟩
  simp only [waits.sources, endpoint_at_eq h, hp, live_endpoint_eq, bind_ok, uncurry_apply_pair]
  rfl

theorem sources_refines : Sources := by
  intro _ w wc t ws B s caller p h hL hP
  have hp : Present s.table .thread caller.thread.slot.val caller.thread := by
    refine present_of_isOk (k := .thread) rfl ?_
    unfold PartyLive State.resolveThread at hP
    cases hr : s.table.resolve (refOf caller.thread) .thread with
    | ok _ => rfl
    | error _ => rw [show s.table.resolve p.thread .thread = _ from hr] at hP; cases hP
  refine spec_of_eq (sources_code_eq h.shaped caller) ⟨tableKept_refl t, ?_⟩
  change positions.map (fun i => (liveIn t (sourceIn ((viewOf w wc).held caller.thread i)
    .Endpoint)).map refOf) = _
  refine List.map_congr_left fun i _ => ?_
  rw [show p.thread.slot.toNat = _ from refOf_slot_toNat caller.thread,
    ← (shows_of_repr h).held hp]
  cases (viewOf w wc).held caller.thread i with
  | none => rfl
  | some y =>
    obtain ⟨⟨k, o, _⟩, _⟩ := y
    cases k with
    | Notification => rfl
    | Endpoint =>
      dsimp only [sourceIn, liveIn, Option.map_some, registrationOf, sourceOf, sourceKindOf]
      rw [Option.filter_some, hL]
      cases isOk (s.table.resolve (refOf o) .endpoint) <;> rfl

end Krepi.Proofs.Waits.Refinement.EntryLemmas
