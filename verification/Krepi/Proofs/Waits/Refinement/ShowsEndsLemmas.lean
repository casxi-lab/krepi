module

public import Krepi.Proofs.Waits.Refinement.ShowsLemmas
public import Krepi.Proofs.Waits.Refinement.MovedLemmas
public import Krepi.Proofs.Waits.Refinement.EndingLemmas
public import Krepi.Proofs.Waits.Refinement.RegistrationsLemmas
import Krepi.Proofs.Waits.WaitKeysLemmas
import Krepi.Proofs.Waits.WaitOrderLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Waits: the queues, the keys and the results of a wait

Reads of a view that stands for a settled state, for the end and the beginning of a wait. The
queues that the code leaves are those of the thread (`Shows.queuesOf`), it can leave them one after
the other (`Shows.leaves_of`), and the keys of the end are those of the specification as equal
lists (`Shows.leaveKeys`). The place of a new wait in the deadline table, found by a walk of at most
256 steps from its end, is that of the specification (`Shows.placeFor`), with the keys of the
beginning (`Shows.startKeys`). `EndsAs` says that the end of a wait in the code stands for the
results, the pause and the removed positions of the specification: with the report of its wait set
(`Shows.reported`) and for each outcome (`Shows.ending`).
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open KrepiGen.Waits
open Krepi.Spec.Objects (ObjectTable Pool)
open Krepi.Spec.Capabilities (EntryRef)
open Krepi.Spec.Waits
open Krepi.Statements Krepi.Statements.Waits
open Krepi.Statements.Waits.Caps (entryRefOf)
open Krepi.Statements.Waits.Objects (refOf keyOf)
open Krepi.Proofs.Objects.Refinement (word32_toNat word64_toNat word64_inj)
open Krepi.Proofs.Waits.WaitStateLemmas Krepi.Proofs.Waits.WaitCoreLemmas
open Krepi.Proofs.Waits.WaitQueueLemmas
open Krepi.Proofs.Waits.Refinement.SpecLemmas Krepi.Proofs.Waits.Refinement.ViewLemmas

namespace Krepi.Proofs.Waits.Refinement.ShowsLemmas

/-- The end `e` of a wait in the code stands for the results `r`, the pause `p` and the removed
positions `gone` of the specification. -/
structure EndsAs (e : waits.Ending) (r : Option Results) (p : Option EntryRef) (gone : List Nat) :
    Prop where
  outcome : OptionRel Carries e.outcome r
  pause : e.pause.map entryRefOf = p
  removed : ∀ i, i ∈ gone ↔ i ∈ positionsOf e.removed

/-- The marks that `single` of the code gives for position `p`. -/
theorem mem_oneMark {p : Nat} (hp : p < 4) (i : Nat) :
    i ∈ [p] ↔ i ∈ positionsOf (CodeLemmas.oneMark p) := by
  match p, hp with
  | 0, _ | 1, _ | 2, _ | 3, _ => exact Iff.rfl

/-- The registers of a report depend on which positions it names alone. -/
theorem maskOf_congr {l l' : List Nat} (h : ∀ p < 4, p ∈ l ↔ p ∈ l') : maskOf l = maskOf l' := by
  simp only [maskOf, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)]

namespace Shows

variable {a : ObjectTable} {V₀ V : View} {s : State} {t : Nat} {r : objects.ObjectRef}

/-! ## The queues of a wait -/

theorem lt_capacity (h : Shows a V₀ V s) (hk : (s.waitAt t).kind ≠ .none) :
    t < s.threadCapacity := by
  rw [State.threadCapacity, h.table]; exact present_lt (h.waiting hk).1

/-- The queues that the code leaves at the end of a wait are those of the thread, and their
notifications are present. -/
theorem queuesOf (h : Shows a V₀ V s) (hs : Settled s) (hn : NoticesCurrent s)
    (hk : (s.waitAt t).kind ≠ .none) :
    (V.queuesOf (V.wait t).wait).map queueOf = s.queuesOf t ∧
      ∀ q ∈ V.queuesOf (V.wait t).wait, Known a q := by
  have hm := hs.2.2.2.2.1 t (h.lt_capacity hk)
  have hl := hn t (h.lt_capacity hk)
  obtain rfl := h.table
  obtain ⟨hp, hv, -⟩ := h.waiting hk
  have e1 : waitKindOf (V.wait t).wait.kind = (s.waitAt t).kind := congrArg WaitRecord.kind hv
  have e2 : (V.wait t).wait.source.map refOf = (s.waitAt t).source := congrArg (·.source) hv
  have e3 : word64 (V.wait t).wait.deadline = (s.waitAt t).deadline := congrArg (·.deadline) hv
  clear hv
  generalize (V.wait t).wait = x at *
  have h0 : (s.waitAt t).deadline = 0 ↔ x.deadline = 0#u64 := by
    rw [← e3]; exact word64_inj (y := 0#u64)
  have tail : ∀ (l : List waits.Queue) (l' : List Queue), l.map queueOf = l' →
      (∀ q ∈ l, Known s.table q) →
      (l ++ if x.deadline = 0#u64 then [] else [waits.Queue.Deadlines]).map queueOf =
        (if (s.waitAt t).kind == .none || (s.waitAt t).deadline == 0 then l'
          else l' ++ [.deadlines]) ∧
      ∀ q ∈ l ++ (if x.deadline = 0#u64 then [] else [waits.Queue.Deadlines]),
        Known s.table q := by
    intro l l' h1 h2
    rw [beq_eq_false_iff_ne.2 hk, Bool.false_or]
    by_cases hd : x.deadline = 0#u64
    · rw [ite_eq_left hd, List.append_nil, ite_eq_left (beq_iff_eq.2 (h0.2 hd))]
      exact ⟨h1, h2⟩
    · rw [ite_eq_right hd, ite_eq_right (mt (fun e => h0.1 (beq_iff_eq.1 e)) hd), ← h1]
      exact ⟨List.map_append, List.forall_mem_append.2 ⟨h2, List.forall_mem_singleton.2 trivial⟩⟩
  unfold View.queuesOf View.sourceCells
  cases hx : x.kind with
  | None => rw [hx] at e1; exact absurd e1.symm hk
  | Call | Receive | Sleep =>
    rw [hx] at e1
    exact tail [] _ (by simp only [← e1, waitKindOf]; rfl) nofun
  | Notification =>
    rw [hx] at e1
    cases ho : x.source with
    | none =>
      rw [ho] at e2
      simp only [State.kindMatches, ← e1, ← e2, waitKindOf, Option.map_none, Option.isSome_none,
        Bool.false_and, Bool.and_false, Bool.or_false, beq_iff_eq, reduceCtorEq] at hm
    | some o =>
      rw [ho] at e2
      have hi : ((s.waitAt t).source.map (·.slot.toNat)).getD 0 = o.slot.val := by
        rw [← e2]; exact word32_toNat _
      have hr := present_of_isOk (p := .notification) rfl (hl.1 e1.symm (refOf o) e2.symm)
      exact tail [.Waiters o, .Direct o] _ (by simp only [← e1, waitKindOf, hi]; rfl)
        (List.forall_mem_cons.2 ⟨hr, List.forall_mem_singleton.2 hr⟩)
  | WaitSet =>
    rw [hx] at e1
    refine tail (((List.range 4).map (V.queueAt x.thread)).filterMap id) _ ?_ fun q hq => ?_
    · simp only [← e1, waitKindOf, State.sourceSlots, State.positionsWith]
      rw [List.filterMap_map, List.map_filterMap, List.filterMap_filter, List.map_filterMap]
      refine congrArg (List.filterMap · (List.range 4)) (funext fun p => ?_)
      rw [← h.held hp]
      simp only [Function.comp_apply, id, View.queueAt]
      cases V.held x.thread p with
      | none => rfl
      | some z =>
        obtain ⟨⟨k, o, e⟩, l⟩ := z
        cases k with
        | Endpoint => rfl
        | Notification =>
          exact congrArg (fun n => some (Queue.waiters n)) (word32_toNat o.slot).symm
    · obtain ⟨c, hc, rfl⟩ := List.mem_filterMap.1 hq
      obtain ⟨p, -, hc⟩ := List.mem_map.1 hc
      obtain ⟨z, hz, hz', rfl⟩ := queueAt_some hc
      exact present_of_isOk (p := .notification) rfl (hl.2 e1.symm p (heldIn_some hz).1
        (registrationOf z) (by rw [← h.held hp, hz]; rfl) (congrArg sourceKindOf hz'))

/-- The keys of the end of a wait are those of the specification. -/
theorem leaveKeys (h : Shows a V₀ V s) (hw : s.WellFormed) (hs : Settled s) (hn : NoticesCurrent s)
    (hk : (s.waitAt t).kind ≠ .none) :
    V.leaveKeys (V.wait t).wait = (s.endKeys t).map itemKey := by
  obtain ⟨hq, hK⟩ := h.queuesOf hs hn hk
  have e := h.own_slot hk
  simp only [State.endKeys, List.map_cons, ← hq, List.flatMap_map, List.map_flatMap]
  refine congrArg₂ List.cons (congrArg T e)
    (congrArg List.flatten (List.map_congr_left fun q hm => ?_))
  have hf := follows_of_queue (chained_of_settled hw hs) (fun _ => hn)
    (hq ▸ List.mem_map_of_mem hm : queueOf q ∈ s.queuesOf t)
  rw [h.table] at hf
  rw [h.linkKeys (hK q hm) (e.symm ▸ hf), e]

/-- A thread that waits can leave its queues one after the other. -/
theorem leaves_of (h : Shows a V₀ V s) (hw : s.WellFormed) (hs : Settled s) (hn : NoticesCurrent s)
    (hk : (s.waitAt t).kind ≠ .none) : Leaves V (V.wait t).wait := by
  have hp := (h.waiting hk).1
  have e := h.own_slot hk
  have hc := chained_of_settled hw hs
  refine ⟨by rw [e], fun ho p p' y z hy hz h1 h2 he => ?_, fun o ho => ?_⟩
  · rw [h.onSet_kind hk, beq_iff_eq] at ho
    have hd := (hs.2.2.2.2.2.1 t (h.lt_capacity hk)).2 ho
    have hi : ∀ (p : Nat) (y : waits.Registered), V.held (V.wait t).wait.thread p = some y →
        y.source.kind = .Notification → y.source.object = z.source.object →
        s.positionOf t (refOf z.source.object).slot.toNat = some p := fun p y hy h1 he =>
      positionOf_eq hd (r := registrationOf y) (by rw [← h.held hp, hy]; rfl) (heldIn_some hy).1
        (names_iff.2 ⟨congrArg sourceKindOf h1, congrArg (fun o => (refOf o).slot.toNat) he⟩)
    exact Option.some.inj ((hi p y hy h1 he).symm.trans (hi p' z hz h2 rfl))
  · obtain ⟨hq, hK⟩ := h.queuesOf hs hn hk
    have hm : queueOf (.Waiters o) ∈ s.queuesOf t := hq ▸ List.mem_map_of_mem ho
    have hf := follows_of_queue hc (fun _ => hn) hm
    rw [h.table] at hf
    have hl := h.links (hK _ ho) (e.symm ▸ hf)
    rw [e] at hl
    have hj : ∀ j : U32, (s.links (queueOf (.Waiters o)) t).prev = some j.val ∨
        (s.links (queueOf (.Waiters o)) t).next = some j.val → V.home (.Waiters o) j = j.val := by
      intro j hj
      have := hc.member _ _ (mem_of_link hc (mem_queue_of_settled hw hs hm) hj)
      simp only [View.home]
      split
      · exact h.own_slot (kind_of_mem_queuesOf this)
      · rfl
    exact ⟨fun j e => hj j (.inl (by rw [← hl]; exact congrArg (Option.map (·.val)) e)),
      fun j e => hj j (.inr (by rw [← hl]; exact congrArg (Option.map (·.val)) e))⟩

/-! ## The place of a new wait -/

/-- The walk from the last thread of a part of the deadline table to its front. -/
theorem back (h : Shows a V₀ V s) (hc : Chained s) : ∀ (n : Nat) (l b : List Nat)
    (c : Option U32), s.queue .deadlines = l ++ b → c.map (·.val) = l.getLast? → l.length ≤ n →
      (V.back n c).map (·.val) = l.reverse
  | 0, l, _, _, _, _, hn => by rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hn)]; rfl
  | n + 1, l, b, none, _, hl, _ => by rw [List.getLast?_eq_none_iff.1 hl.symm]; rfl
  | n + 1, l, b, some j, hq, hl, hn => by
    obtain ⟨l', rfl⟩ := List.getLast?_eq_some_iff.1 hl.symm
    have hq' : s.queue .deadlines = l' ++ j.val :: b := by rw [hq, List.append_assoc]; rfl
    have hk := kind_of_mem_queuesOf (hc.member .deadlines j.val (by rw [hq']; simp))
    have hp := (congrArg (·.deadlines.prev) (h.waiting hk).2.1).trans
      (congrArg Links.prev ((hc.chain .deadlines).links l' j.val b hq'))
    rw [List.reverse_concat, ← h.back hc n l' (j.val :: b) _ hq' hp
      (by rw [List.length_append] at hn; exact Nat.le_of_succ_le_succ hn)]
    rfl

/-- The thread behind which a new wait joins the deadline table. -/
theorem notLater (h : Shows a V₀ V s) (hc : Chained s) (d : U64) :
    (V.notLater d 256 V.ends.last).map (·.val) = s.placeOf (word64 d) := by
  have hb := h.back hc 256 (s.queue .deadlines) [] V.ends.last (List.append_nil _).symm
    ((congrArg Ends.last h.deadlines).trans (congrArg Ends.last (hc.chain .deadlines).ends))
    ((WaitOrderLemmas.queue_length_le s _).trans
      (by rw [State.threadCapacity, h.table]; exact h.threads_le))
  rw [View.notLater, State.placeOf, ← List.head?_reverse, ← List.filter_reverse, ← hb,
    List.filter_map, List.head?_map, ← List.head?_filter]
  refine congrArg (fun l => (List.head? l).map _) (List.filter_congr fun j hj => ?_)
  have hm : j.val ∈ s.queue .deadlines :=
    List.mem_reverse.1 (hb ▸ List.mem_map_of_mem (f := (·.val)) hj)
  have hd : word64 (V.wait j.val).wait.deadline = (s.waitAt j.val).deadline :=
    congrArg WaitRecord.deadline (h.waiting (kind_of_mem_queuesOf (hc.member _ _ hm))).2.1
  simp only [Function.comp_apply, ← hd, word64_toNat]; rfl

/-- The place of a new wait in the deadline table is that of the specification. -/
theorem placeFor (h : Shows a V₀ V s) (hc : Chained s) (d : U64) :
    (V.placeFor d).map linksOf = if word64 d = 0 then none else
      some ⟨s.placeOf (word64 d), follower s .deadlines (s.placeOf (word64 d))⟩ := by
  by_cases hd : d = 0#u64
  · subst hd; rfl
  · rw [View.placeFor, ite_eq_right hd,
      ite_eq_right fun e => hd (word64_inj.1 (e : word64 d = word64 0#u64)), ← h.notLater hc d]
    refine congrArg some (h.after (q := .Deadlines) trivial fun j hj => ?_)
    have hm : s.placeOf (word64 d) = some j.val := by rw [← h.notLater hc d, hj]; rfl
    have hf := follows_of_queue hc (fun e => absurd rfl e)
      (hc.member _ _ (List.mem_filter.1 (List.mem_of_getLast? hm)).1)
    rwa [h.table] at hf

/-- The keys of the beginning of a wait are those of the specification. -/
theorem startKeys (h : Shows a V₀ V s) (hc : Chained s) (i : U32) (d : U64) :
    V.startKeys i d = (s.startKeys i.val (word64 d)).map itemKey := by
  have hp := h.placeFor hc d
  rw [View.startKeys, State.startKeys, State.joinKeys, List.map_cons]
  refine congrArg (T i.val :: ·) ?_
  by_cases hd : word64 d = 0
  · rw [ite_eq_left hd, Option.map_eq_none_iff] at hp
    rw [hp, ite_eq_left (beq_iff_eq.2 hd)]; rfl
  · rw [ite_eq_right hd] at hp
    obtain ⟨l, hl, e⟩ := Option.map_eq_some_iff.1 hp
    have e1 : l.prev.map (·.val) = s.placeOf (word64 d) := congrArg Links.prev e
    have e2 : l.next.map (·.val) = follower s .deadlines (s.placeOf (word64 d)) :=
      congrArg Links.next e
    rw [hl, ite_eq_right (mt beq_iff_eq.1 hd), WaitKeysLemmas.insertKeys_eq, ← e2, ← e1]
    show [nbr l.prev, nbr l.next] = [itemKey ((queueOf .Deadlines).neighbour (l.prev.map (·.val))),
      itemKey ((queueOf .Deadlines).neighbour (l.next.map (·.val)))]
    rw [itemKey_neighbour, itemKey_neighbour, keyOf_neighbour, keyOf_neighbour]

/-! ## The results of a wait -/

/-- Whether the code reports a position as ready, for a position whose notification is live unless
the position is removed. -/
theorem readyAt (h : Shows a V₀ V s) (hr : Present a .thread t r) (p : Nat) (b c : Bool)
    (hl : c = false → ∀ x, s.registrationAt t p = some x → x.source.kind = .notification →
      isOk (s.table.resolve x.source.object .notification) = true) :
    V.readyAt (V.held r p) b c = ((s.registrationAt t p).isSome &&
      (!c && (b || (s.registrationAt t p).any fun x => s.signalled x.source))) := by
  rw [← h.held hr] at hl ⊢
  cases c with
  | true => simp only [View.readyAt, Bool.not_true, Bool.and_false, Bool.false_and]
  | false =>
    cases hz : V.held r p with
    | none => rfl
    | some z =>
      rw [hz] at hl
      obtain ⟨⟨k, o, e⟩, l⟩ := z
      cases k with
      | Endpoint => cases b <;> rfl
      | Notification =>
        have ho := present_of_isOk (p := .notification) rfl (hl rfl _ rfl rfl)
        have hv : word64 (V.noticeOf o).word = (s.notificationAt (refOf o).slot.toNat).word := by
          rw [show (refOf o).slot.toNat = o.slot.val from word32_toNat _]
          exact congrArg Notification.word (h.noticeOf (h.table ▸ ho))
        have hs : decide ((V.noticeOf o).word ≠ 0#u64) =
            ((s.notificationAt (refOf o).slot.toNat).word != 0) := by
          rw [← hv, Bool.eq_iff_iff, decide_eq_true_iff, bne_iff_ne]
          exact not_congr (word64_inj (y := 0#u64)).symm
        have hx : V.readyAt (some ⟨⟨.Notification, o, e⟩, l⟩) b false =
          (b || decide ((V.noticeOf o).word ≠ 0#u64)) := rfl
        rw [hx, hs]; rfl

/-- The report of the code has the registers of that of the specification, when the notifications
at the positions that are not removed are live. -/
theorem report (h : Shows a V₀ V s) (hr : Present a .thread t r) {ready gone : List Nat}
    {b c : Std.Array Bool 4#usize}
    (hl : ∀ p < 4, p ∉ gone → ∀ x, s.registrationAt t p = some x → x.source.kind = .notification →
      isOk (s.table.resolve x.source.object .notification) = true)
    (hb : ∀ p, p ∈ ready ↔ p ∈ positionsOf b) (hc : ∀ p, p ∈ gone ↔ p ∈ positionsOf c) :
    (valuesOf (V.report r b c)).val.map word64 =
      valueWords (.report (s.reportOf t ready gone)) := by
  have hm : ∀ {l : List Nat} {d : Std.Array Bool 4#usize}, (∀ p, p ∈ l ↔ p ∈ positionsOf d) →
      ∀ p < 4, marked d p = l.contains p := fun hd p hp => by
    rw [Bool.eq_iff_iff, List.contains_iff_mem, hd, mem_positionsOf, and_iff_right hp]
  show [word64 (maskWord _), word64 (maskWord _), 0, 0, 0] = [maskOf _, maskOf _, 0, 0, 0]
  rw [word64_maskWord, word64_maskWord]
  refine congrArg₂ (fun x y => [x, y, 0, 0, 0]) (maskOf_congr fun p hp => ?_)
    (maskOf_congr fun p hp => ?_)
  · have hf : marked (V.report r b c).ready p =
        V.readyAt (V.held r p) (marked b p) (marked c p) := by
      match p, hp with
      | 0, _ | 1, _ | 2, _ | 3, _ => rfl
    rw [mem_positionsOf, and_iff_right hp, hf, hm hb p hp, hm hc p hp, h.readyAt hr p _ _ fun e =>
      hl p hp fun hg => Bool.false_ne_true (e.symm.trans (List.contains_iff_mem.2 hg))]
    simp only [State.reportOf, List.mem_filter, mem_positions, Bool.and_eq_true,
      show p < WAIT_SET_SOURCES from hp, true_and]
  · have hf : marked (V.report r b c).removed p = ((V.held r p).isSome && marked c p) := by
      match p, hp with
      | 0, _ | 1, _ | 2, _ | 3, _ => rfl
    rw [mem_positionsOf, and_iff_right hp, hf, hm hc p hp]
    simp only [State.reportOf, List.mem_filter, mem_positions, Bool.and_eq_true, ← h.held hr,
      Option.isSome_map, show p < WAIT_SET_SOURCES from hp, true_and]

/-- The end of a wait on a wait set with a report, as `reported` of the code gives it. -/
theorem reported (h : Shows a V₀ V s) (hn : NoticesCurrent s) (hk : (s.waitAt t).kind = .waitSet)
    {ready gone : List Nat} {b c : Std.Array Bool 4#usize}
    (hb : ∀ p, p ∈ ready ↔ p ∈ positionsOf b) (hc : ∀ p, p ∈ gone ↔ p ∈ positionsOf c) :
    EndsAs (reportedEnd V (V.wait t).wait.thread b c)
      (some ⟨.success, .report (s.reportOf t ready gone)⟩) none gone := by
  have hk' : (s.waitAt t).kind ≠ .none := by rw [hk]; decide
  exact ⟨⟨rfl, h.report (h.waiting hk').1
    (fun p hp _ => (hn t (h.lt_capacity hk')).2 hk p hp) hb hc⟩, rfl, hc⟩

/-- The end of a wait with each outcome, and whether it makes the thread ready. -/
theorem ending (h : Shows a V₀ V s) (hn : NoticesCurrent s) (hk : (s.waitAt t).kind ≠ .none)
    {o : waits.Outcome} {o' : Outcome} (ho : OutcomeRel o o') :
    EndsAs (endingOf V (V.wait t).wait o) (s.resultsOf t o') o'.pause (s.removedOf t o') ∧
      ∀ r, wokenIn r (endingOf V (V.wait t).wait o) = if o'.wakes then some r else none := by
  have hs := h.onSet_kind hk
  have h0 : ∀ i, i ∈ ([] : List Nat) ↔ i ∈ positionsOf noMarks := fun _ => Iff.rfl
  cases o <;> cases o' <;> try exact ho.elim
  case Success.success => exact ⟨⟨⟨rfl, ho⟩, rfl, h0⟩, fun _ => rfl⟩
  case Timeout.timeout => exact ⟨⟨rfl, rfl, h0⟩, fun _ => rfl⟩
  case PeerClosed.peerClosed => exact ⟨⟨rfl, rfl, h0⟩, fun _ => rfl⟩
  case Refused.refused => cases ho; exact ⟨⟨rfl, rfl, h0⟩, fun _ => rfl⟩
  case Cancelled.cancelled => exact ⟨⟨trivial, rfl, h0⟩, fun _ => rfl⟩
  case Revoked.revoked e p e' l =>
    obtain ⟨rfl, hl⟩ := ho
    cases hb : (s.waitAt t).kind == .waitSet with
    | true =>
      rw [hb] at hs
      have hR := h.reported hn (beq_iff_eq.1 hb) h0 hl
      simp only [endingOf, hs, State.resultsOf, State.removedOf, hb, ↓reduceIte]
      exact ⟨⟨hR.outcome, rfl, hR.removed⟩, fun _ => rfl⟩
    | false =>
      rw [hb] at hs
      simp only [endingOf, hs, State.resultsOf, State.removedOf, hb, Bool.false_eq_true,
        ↓reduceIte]
      exact ⟨⟨rfl, rfl, h0⟩, fun _ => rfl⟩

end Shows

end Krepi.Proofs.Waits.Refinement.ShowsLemmas
