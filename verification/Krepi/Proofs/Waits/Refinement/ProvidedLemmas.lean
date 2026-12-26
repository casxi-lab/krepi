module

public import Krepi.Statements.Waits.Provided
public import Krepi.Proofs.Waits.Refinement.BeginsLemmas
public import Krepi.Proofs.Waits.Refinement.EndsLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Waits: what the target `ipc` assumes of the waits

The proofs of the propositions of `Krepi.Statements.Waits.Provided` on `begin`, `deliver`,
`complete` and `source_ready`. They take no state of the specification and no invariant: the
equations of the code of each entry, the forms of `end_wait` and `start_wait` for copies beside a
buffer with room, and the facts of the view on the records after the end and the beginning of a
wait. `end_own` is the end of a call, of a receive and of a wait on a wait set at once.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Waits
open Krepi.Spec.Objects (WriteSet Key)
open Krepi.Statements Krepi.Statements.Waits
open Krepi.Statements.Waits.Objects (refOf tableOf WriteSetRepr)
open Krepi.Proofs.Objects.Refinement (spec_iff spec_of_eq)
open Krepi.Proofs.Waits.Refinement.CodeLemmas Krepi.Proofs.Waits.Refinement.CopiesLemmas
open Krepi.Proofs.Waits.Refinement.EntryLemmas Krepi.Proofs.Waits.Refinement.ObjectsLemmas
open Krepi.Proofs.Waits.Refinement.ShowsLemmas Krepi.Proofs.Waits.Refinement.ViewLemmas

namespace Krepi.Proofs.Waits.Refinement.ProvidedLemmas

variable {w : waits.Waits} {wc : waits.WaitCopies} {t : objects.ObjectTable}
  {ws : objects.WriteSet} {B : WriteSet} {r : objects.ObjectRef} {x : waits.Wait}

/-- The code resolves the thread of an entry when it is live and refuses it otherwise. -/
theorem resolve_live (t : objects.ObjectTable) (r : objects.ObjectRef) :
    (Live t r ∧ ∃ x, objects.table.ObjectTable.resolve t r .Thread = ok (.Ok x)) ∨
      ¬Live t r ∧ ∃ e, objects.table.ObjectTable.resolve t r .Thread = ok (.Err e) := by
  obtain ⟨x, hx, ha⟩ := spec_iff.1 (resolve_spec t r .Thread)
  unfold Live
  rw [show kindOf .Thread = .thread from rfl] at ha
  cases h : (tableOf t).resolve (refOf r) .thread <;> rw [h] at ha <;> cases x
  · exact ha.elim
  · exact .inr ⟨Bool.false_ne_true, _, hx⟩
  · exact .inl ⟨rfl, _, hx⟩
  · exact ha.elim

/-! ## Deliver -/

theorem waits_deliver : WaitsDeliver := by
  intro hU w wc t ws B thread i x h hs hB hi hL hR hk
  obtain ⟨-, y, hy⟩ := (resolve_live t thread).resolve_right fun h => h.1 hL
  have hk : ((viewOf w wc).waitOf thread).kind = .Call := hk
  obtain ⟨ho, ht⟩ := waitOf_own (V := viewOf w wc) (r := thread) (by rw [hk]; nofun)
  obtain ⟨⟨_, ws'⟩, hs', hw⟩ :=
    spec_iff.1 (stage_staged_spec (t := t) (key := .Slot .Thread thread.slot) hB rfl rfl hU)
  rw [deliver_code_eq h, hy, bind_ok]
  have hc : waitKindOf ((viewOf w wc).waitOf thread).kind = .call := by rw [hk]; rfl
  simp only [hc, ↓reduceIte, hs', bind_ok, uncurry_apply_pair]
  generalize hE : Std.Array.make 2#usize [((viewOf w wc).waitOf thread).entries.val.getD 0 none,
    none] = es
  let q := fun r : objects.ObjectRef => { (viewOf w wc).wait r.slot.val with
    wait := { (viewOf w wc).waitOf thread with entries := es } }
  have hb := Beside.put (w := w) (i := thread.slot) ⟨.of_staged h hs hB hw, rfl⟩ (q thread)
    (staged_held hR _ List.mem_cons_self)
  have hv := congrArg View.wait hb.view
  have hp := (parts_stable w wc).put wc thread.slot (q thread) ⟨rfl, rfl⟩
  refine spec_of_eq (a := (.Ok (), _, t, _, ws')) (congrArg (fun r : objects.ObjectRef =>
    ok (core.result.Result.Ok (), (copies w).put wc r.slot (q r), t, putBack t, ws')) ht)
    ⟨rfl, tableKept_refl t, fun j hj => (congrFun hv j).trans (put_ne hj),
      congrArg View.completion hb.view, hp.1, hp.2,
      ((congrFun hv i).trans (put_self hi)).trans ?_, hw, hb.copied.shaped, hb.copied.staged⟩
  exact (congrArg (fun y : waits.Wait => (⟨{ y with entries := es },
    ((viewOf w wc).wait i).queue⟩ : waits.WaitRecord)) ho.symm).trans (by subst hE; rfl)

/-! ## Begin -/

/-- The keys staged at the beginning of a wait are those of its new record. -/
theorem startKeys_own {V : View} {i : U32} {d : U64} (hd : x.deadline = d)
    (hl : x.deadlines = (V.placeFor d).getD UNLINKED) :
    V.startKeys i d = T i.val :: deadlineKeys x := by
  unfold View.startKeys deadlineKeys
  rw [hd, hl]
  unfold View.placeFor
  by_cases h : d = 0#u64
  · rw [ite_eq_left h, h]; rfl
  · have hv : d.val ≠ 0 := fun e => h (UScalar.eq_of_val_eq e)
    rw [ite_eq_right h, ite_eq_right hv]; rfl

/-- Room for a thread and, with a deadline, for two more keys is room for its beginning wait. -/
theorem room_start {d : U64} (hR : Room B [T r.slot.val] (if d.val = 0 then 0 else 2)) (V : View) :
    Room B (V.startKeys r.slot d) 0 := by
  refine Room.beside (L := (V.startKeys r.slot d).tail) hR (fun k hk =>
    (List.mem_cons.1 hk).imp (fun e => List.mem_singleton.2 e) id) ?_
  unfold View.startKeys View.placeFor
  by_cases hd : d = 0#u64
  · rw [ite_eq_left hd]; exact Nat.zero_le _
  · have hv : d.val ≠ 0 := fun h => hd (UScalar.eq_of_val_eq h)
    rw [ite_eq_right hd, ite_eq_right hv]; exact Nat.le_refl 2

theorem waits_begin : WaitsBegin := by
  intro hU w wc t ws B r k ep e x d now i old h hs hB hi hL hR hk hp hd hg
  obtain ⟨-, y, hy⟩ := (resolve_live t r).resolve_right fun h => h.1 hL
  have he : startError ((viewOf w wc).waitOf r) d now = none := by
    have h1 : isWait ((viewOf w wc).waitOf r).kind = false := congrArg isWait hk
    have h2 : ((viewOf w wc).waitOf r).pause.isSome = false := congrArg Option.isSome hp
    have h3 : passedIn d now = false := by
      rcases hd with hd | hd
      · obtain rfl : d = 0#u64 := UScalar.eq_of_val_eq hd
        rfl
      · rw [passedIn, decide_eq_false (show ¬d ≤ now from Nat.not_le_of_lt hd), Bool.and_false]
    rw [startError, h1, h2, h3, ite_eq_right (by decide), ite_eq_right
      (show ((viewOf w wc).waitOf r).generation.val ≠ 2 ^ 64 - 1 from Nat.ne_of_lt hg)]
  rw [begin_code_eq h, hy, bind_ok]
  dsimp only
  rw [he]
  dsimp only
  obtain ⟨⟨wc', ws'⟩, hs', g, hv, hw, hb, hq⟩ := spec_iff.1 (start_wait_code (t := t) hU h hs hB hg
    (room_start hR (viewOf w wc)) (ipcKindOf k) (some ep) (Std.Array.make 2#usize [some e, x]))
  rw [hs', bind_ok, uncurry_apply_pair]
  have hw' := congrArg View.wait hb.view
  have ho := (congrFun hw' i).trans (start_wait_own hi)
  refine spec_of_eq (a := (.Ok (), wc', t, _, ws')) rfl ⟨rfl, tableKept_refl t, fun j hj => ?_,
    (congrArg View.completion hb.view).trans start_rest.2.2, hq.1, hq.2,
    ⟨g, ((viewOf w wc).placeFor d).getD UNLINKED, hv, fun hd => ?_, ho⟩, ?_⟩
  · obtain ⟨l, hl⟩ := start_wait_ne (V := viewOf w wc) (place := (viewOf w wc).placeFor d)
      (x := begunOf r (ipcKindOf k) (some ep) (Std.Array.make 2#usize [some e, x]) g d) hj
    rw [show rawWait w wc' j = _ from (congrFun hw' j).trans hl]
    exact ⟨rfl, l, rfl⟩
  · rw [View.placeFor, ite_eq_left (UScalar.eq_of_val_eq hd)]; rfl
  · rw [show rawWait w wc' i = _ from ho, ← startKeys_own (V := viewOf w wc) rfl rfl]
    exact ⟨hw, hb.copied.shaped, hb.copied.staged⟩

/-! ## The end of a wait -/

/-- What the end of a wait that is not on a notification leaves of the other records: only links in
the deadline table change and, for a wait set, those of threads that wait on a notification. -/
theorem left_others (hl : Leaves (viewOf w wc) x) (hn : x.kind ≠ .Notification)
    (hs : x.kind = .WaitSet → WaitSetLinked w wc x.thread) : ∀ j ≠ x.thread.slot.val,
      (∃ l, ((leaveQueues views (viewOf w wc) x).wait j).wait =
        { (rawWait w wc j).wait with deadlines := l }) ∧
      (((leaveQueues views (viewOf w wc) x).wait j).queue = (rawWait w wc j).queue ∨
        x.kind = .WaitSet ∧ (rawWait w wc j).wait.kind = .Notification) := by
  refine (leaveQueues_rel (S := views) (c := viewOf w wc) (R := fun c U => c = U ∧
    ∀ j ≠ x.thread.slot.val,
      (∃ l, (U.wait j).wait = { (rawWait w wc j).wait with deadlines := l }) ∧
      ((U.wait j).queue = (rawWait w wc j).queue ∨
        x.kind = .WaitSet ∧ (rawWait w wc j).wait.kind = .Notification))
    hl (fun _ _ h => h.1) (fun q hq c U hU hK hL => ⟨by rw [hU.1], fun j hj => ?_⟩)
    ⟨rfl, fun j _ => ⟨⟨(rawWait w wc j).wait.deadlines, rfl⟩, .inl rfl⟩⟩).2
  obtain ⟨⟨l, h₂⟩, h₁⟩ := hU.2 j hj
  rcases (moved_leave U q x.thread.slot).wait j with h | ⟨⟨k, rfl, ht⟩, l', h⟩ <;> rw [h]
  · exact ⟨⟨l, h₂⟩, h₁⟩
  · rcases mem_queuesOf hq with rfl | ⟨hn', -⟩ | ⟨hk, p, z, hz, hz', rfl⟩
    · exact ⟨⟨l', by simp only [relink, h₂]⟩, h₁⟩
    · exact absurd hn' hn
    · have hs' := onSet_iff.2 hk
      rw [hL, links_held hl.own hs' (hl.apart hs') hz hz'] at ht
      simp only [relink]
      split
      · exact ⟨⟨l, h₂⟩, h₁⟩
      · next hU' =>
        refine ⟨⟨l, h₂⟩, .inr ⟨hk, (((hs hk).2 p z k hz hz' (ht.resolve_left fun e =>
          hj (by rw [e]))).2).resolve_right fun e => hU' ?_⟩⟩
        rw [hK.kind]; exact onSet_iff.2 e

/-- The end of the wait `x` of a thread, not on a notification and without a removed position. -/
theorem end_own (hU : Usize64) (h : WaitsShaped wc) (hs : WaitsStaged wc B)
    (hB : WriteSetRepr ws B) (hi : r.slot.val < 256) (hx : waitFor w wc r = x)
    (h1 : x.kind ≠ .None) (h2 : x.kind ≠ .Notification)
    (h3 : x.kind = .WaitSet → WaitSetLinked w wc r) {keys : List Key}
    (hK : Leaves (viewOf w wc) x → (viewOf w wc).leaveKeys x = keys) (hR : Room B keys 0)
    {e : waits.Ending} (he : e.removed = noMarks) :
    waits.end_wait w wc t ws x e ⦃ y wc' ws' => y = wokenIn r e ∧
      (∃ links, rawWait w wc' r.slot.val =
        { wait := { x with kind := .None, pause := e.pause, deadlines := links }
          queue := (rawWait w wc r.slot.val).queue }) ∧
      wc'.completion = doneOf x e ∧ SetsKept w wc wc' ∧
      (∀ j ≠ r.slot.val,
        (∃ links, (rawWait w wc' j).wait =
          { (rawWait w wc j).wait with deadlines := links }) ∧
        ((rawWait w wc' j).queue = (rawWait w wc j).queue ∨
          x.kind = .WaitSet ∧ (rawWait w wc j).wait.kind = .Notification)) ∧
      (x.kind ≠ .WaitSet → wc'.sets = wc.sets ∧ wc'.notifications = wc.notifications) ∧
      WaitsAfter ws ws' B t keys wc' ⦄ := by
  have hl : Leaves (viewOf w wc) x := by subst hx; exact leaves_of_linked h1 h2 h3
  obtain rfl : x.thread = r := by subst hx; exact (waitOf_own (V := viewOf w wc) h1).2
  obtain rfl := hK hl
  refine spec_mono (end_wait_code hU h hs hB hl hR e) fun ⟨y, wc', ws'⟩ ⟨hy, hw, hb, hq⟩ =>
    ⟨hy, ⟨if x.deadline = 0#u64 then x.deadlines else UNLINKED, ?_⟩,
      congrArg View.completion hb.view, fun j => ?_, fun j hj => ?_, fun hk => hq hk h2 he, hw,
      hb.copied.shaped, hb.copied.staged⟩
  · have hd : direct x = false := by
      unfold direct
      split
      · next hk _ => exact absurd hk h2
      · rfl
    have ho := finish_wait_own (e := e) hi hl.own
    rw [hd, ← hb.view] at ho
    simp only [Bool.false_eq_true, ↓reduceIte] at ho
    exact ho
  · have hm : ∀ p < 4, marked e.removed p = false := fun p hp => by
      rw [he]
      match p, hp with
      | 0, _ | 1, _ | 2, _ | 3, _ => rfl
    have hk := (leaveQueues_keeps (viewOf w wc) x).set j
    rw [← finish_set hm, ← hb.view] at hk
    exact hk
  · have ho := left_others hl h2 h3 j hj
    rw [← finish_wait_ne (e := e) hj, ← hb.view] at ho
    exact ho

/-! ## Complete -/

/-- What the outcomes give for a wait that is not on a wait set. -/
theorem ending_other (V : View) (hk : onSet x.kind = false) (o : waits.Outcome) :
    (endingOf V x o).removed = noMarks ∧ (endingOf V x o).pause = pauseOf o ∧
      wokenIn x.thread (endingOf V x o) = (if wakes o then some x.thread else none) ∧
      doneOf x (endingOf V x o) = completionOf x.thread x o := by
  cases o with
  | Revoked e p =>
    rw [show endingOf V x (.Revoked e p) = ⟨some (.Revoked e p), some e, noMarks⟩ by
      simp only [endingOf, hk, Bool.false_eq_true, ↓reduceIte]]
    exact ⟨rfl, rfl, rfl, rfl⟩
  | _ => exact ⟨rfl, rfl, rfl, rfl⟩

theorem waits_complete : WaitsComplete := by
  intro hU w wc t ws B r g o i x keys h hs hB hi hL hR hk hg
  have hx : waitFor w wc r = x := rfl
  clear_value x
  obtain ⟨-, y, hy⟩ := (resolve_live t r).resolve_right fun h => h.1 hL
  have h1 : x.kind ≠ .None := by rcases hk with e | e <;> rw [e] <;> nofun
  have h2 : x.kind ≠ .Notification := by rcases hk with e | e <;> rw [e] <;> nofun
  have h3 : x.kind ≠ .WaitSet := by rcases hk with e | e <;> rw [e] <;> nofun
  have hr : x.thread = r := by subst hx; exact (waitOf_own (V := viewOf w wc) h1).2
  have hc : (waitKindOf x.kind != .none && word64 x.generation == word64 g) = true := by
    rw [hg, beq_self_eq_true, Bool.and_true]
    rcases hk with e | e <;> rw [e] <;> rfl
  obtain ⟨e1, e2, e3, e4⟩ :=
    ending_other (viewOf w wc) (Bool.eq_false_iff.2 fun e => h3 (onSet_iff.1 e)) o
  obtain ⟨⟨_, wc', ws'⟩, hs', rfl, ho, hd, -, hj, hq, hA⟩ := spec_iff.1 (end_own (t := t) hU h hs hB
    hi hx h1 h2 (fun e => absurd e h3) (fun hl => (leaveKeys_other hl.own h3 h2).trans
      (congrArg (fun r : objects.ObjectRef => T r.slot.val :: deadlineKeys x) hr)) hR e1)
  rw [complete_code_eq h, hy, bind_ok]
  dsimp only
  rw [show (viewOf w wc).waitOf r = x from hx, ite_eq_left hc, hs', bind_ok, uncurry_apply_pair,
    uncurry_apply_pair]
  rw [e2] at ho
  rw [hr] at e3 e4
  exact spec_of_eq (a := (.Ok _, wc', t, _, ws')) rfl ⟨congrArg _ e3, tableKept_refl t,
    fun j hj' => ⟨(hj j hj').2.resolve_right fun e => h3 e.1, (hj j hj').1⟩, (hq h3).1, (hq h3).2,
    ho, hd.trans e4, hA⟩

/-! ## A call on a registered endpoint -/

/-- The position at which `source_ready` finds the endpoint. -/
theorem waitsOn_registered {ep : objects.ObjectRef} {p : Nat} :
    (viewOf w wc).waitsOn ((viewOf w wc).waitOf r) .Endpoint ep = some p ↔
      (waitFor w wc r).kind = .WaitSet ∧ registeredAt w wc r ep = some p := by
  rw [waitFor_view, registeredAt_view]
  unfold View.waitsOn
  by_cases hk : ((viewOf w wc).waitOf r).kind = .WaitSet
  · rw [ite_eq_left (onSet_iff.2 hk), (waitOf_own (by rw [hk]; nofun)).2, and_iff_right hk]
  · rw [ite_eq_right fun h => hk (onSet_iff.1 h)]
    exact ⟨nofun, fun h => absurd h.1 hk⟩

/-- The report of the position `p` alone: its first value has the bit `p`, the others are 0. -/
theorem report_one {V : View} {o : objects.ObjectRef} {k : waits.SourceKind} {p : Nat}
    (h : V.positionOf r k o = some p) :
    (maskWord (V.report r (oneMark p) noMarks).ready).val.testBit p = true ∧
      valuesOf (V.report r (oneMark p) noMarks) = Std.Array.make 5#usize
        [maskWord (V.report r (oneMark p) noMarks).ready, 0#u64, 0#u64, 0#u64, 0#u64] := by
  obtain ⟨hp, z, hz, -⟩ := positionOf_some h
  have hf : marked (V.report r (oneMark p) noMarks).ready p =
      V.readyAt (V.held r p) true false := by
    match p, hp with
    | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  have hn : (V.report r (oneMark p) noMarks).removed = noMarks := by
    show Std.Array.make 4#usize [_ && false, _ && false, _ && false, _ && false] = _
    simp only [Bool.and_false]; rfl
  have h0 : maskWord noMarks = 0#u64 := by rfl
  constructor
  · rw [testBit_maskWord _ hp, hf, hz]; rfl
  · unfold valuesOf
    rw [hn, h0]

theorem waits_source_ready : WaitsSourceReady := by
  intro hU w wc t ws B ep r i x keys h hs hB
  rw [source_ready_code_eq h]
  have hx : waitFor w wc r = x := rfl
  clear_value x
  refine ⟨fun p hi hL hk hp hs' hR => ?_, fun ho => ?_⟩
  · obtain ⟨-, y, hy⟩ := (resolve_live t r).resolve_right fun h => h.1 hL
    have h1 : x.kind ≠ .None := by rw [hk]; nofun
    have hr : x.thread = r := by subst hx; exact (waitOf_own (V := viewOf w wc) h1).2
    obtain ⟨hb, hv⟩ := report_one ((registeredAt_view w wc r ep).symm.trans hp)
    obtain ⟨⟨_, wc', ws'⟩, he, rfl, ho, hd, hS, hj, -, hA⟩ := spec_iff.1 (end_own (t := t)
      (e := reportedEnd (viewOf w wc) r (oneMark p) noMarks) hU h hs hB hi hx h1
      (by rw [hk]; nofun) (fun _ => hs') (fun hl => (leaveKeys_waitSet hl hk).trans (congrArg
        (fun r : objects.ObjectRef => T r.slot.val :: noticeKeys w wc r ++ deadlineKeys x) hr))
      hR rfl)
    rw [hy, bind_ok]
    dsimp only
    rw [waitsOn_registered.2 ⟨hx ▸ hk, hp⟩, show (viewOf w wc).waitOf r = x from hx]
    dsimp only
    rw [he, bind_ok, uncurry_apply_pair, uncurry_apply_pair]
    refine spec_of_eq (a := (.Ok _, wc', t, _, ws')) rfl ⟨rfl, tableKept_refl t, ho,
      ⟨_, hb, hd.trans ?_⟩, hS, fun j hj' => ⟨(hj j hj').1, (hj j hj').2.imp id And.right⟩, hA⟩
    rw [← hv, doneOf, hr]; rfl
  · rcases resolve_live t r with ⟨hL, y, hy⟩ | ⟨-, e, hy⟩ <;> rw [hy, bind_ok]
    · dsimp only
      have hn : (viewOf w wc).waitsOn ((viewOf w wc).waitOf r) .Endpoint ep = none :=
        Option.eq_none_iff_forall_ne_some.2 fun p hp => by
          obtain ⟨hk, hp⟩ := waitsOn_registered.1 hp
          rcases ho with ho | ho | ho
          exacts [ho hL, ho (hx ▸ hk), nomatch hp.symm.trans ho]
      rw [hn]
      exact spec_of_eq (a := (.Ok none, wc, t, _, ws)) rfl
        ⟨rfl, rfl, tableKept_refl t, .inl rfl⟩
    · exact spec_of_eq (a := (.Err (refusal e), wc, t, _, ws)) rfl
        ⟨rfl, rfl, tableKept_refl t, .inr ⟨_, rfl⟩⟩

end Krepi.Proofs.Waits.Refinement.ProvidedLemmas
