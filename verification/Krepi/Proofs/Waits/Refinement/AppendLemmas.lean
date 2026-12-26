module

public import Krepi.Proofs.Waits.Refinement.BlocksLemmas
public import Krepi.Proofs.Waits.Refinement.JoinedSpecLemmas
public import Krepi.Proofs.Waits.Refinement.ResolvedLemmas
import Krepi.Proofs.Waits.Refinement.ShowsWaitsLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Waits: the steps of an entry one after the other, and the queues that a thread joins

An entry that blocks or signals is a sequence of steps, each of which is `Wrote` between two
states. `Wrote.trans` makes one step of two, and `Wrote.room` gives what the next step asks of the
buffer, from the room for all the keys of the entry. The small steps are a staging alone
(`stage_wrote`) and the write of a word under a key that is staged (`set_word_spec`).

`append` puts a thread behind the last one of a queue and `join_source` behind that of the queue
of one position of its wait set, if the position has a notification. Each has an equation on
every path (`append_eq`, `join_source_eq`) and its refinement (`append_spec`,
`join_source_spec`); `join_sources_spec` is the four positions of a wait on a wait set.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Waits
open Krepi.Spec.Objects (WriteSet)
open Krepi.Spec.Waits
open Krepi.Statements Krepi.Statements.Waits
open Krepi.Statements.Waits.Objects (refOf keyOf tableOf)
open Krepi.Proofs.Objects.Refinement (spec_iff spec_of_eq eq_of_spec word64_toNat)
open Krepi.Proofs.Waits.WaitCoreLemmas Krepi.Proofs.Waits.WaitQueueLemmas
open Krepi.Proofs.Waits.WaitBeginLemmas Krepi.Proofs.Waits.WaitKeysLemmas
open Krepi.Proofs.Waits.Refinement.CodeLemmas Krepi.Proofs.Waits.Refinement.CopiesLemmas
open Krepi.Proofs.Waits.Refinement.ObjectsLemmas Krepi.Proofs.Waits.Refinement.ShowsLemmas
open Krepi.Proofs.Waits.Refinement.SpecLemmas Krepi.Proofs.Waits.Refinement.ViewLemmas

namespace Krepi.Proofs.Waits.Refinement.EntryLemmas

variable {w : waits.Waits} {wc wc₁ wc₂ : waits.WaitCopies} {t : objects.ObjectTable}
  {ws ws₁ ws₂ : objects.WriteSet} {B : WriteSet} {s s₀ s₁ s₂ : State}
  {K ks ks' : List Krepi.Spec.Objects.Key}

/-! ## Steps one after the other -/

/-- Two steps of an entry are one, with the keys of both. -/
theorem Wrote.trans (g : Wrote w wc wc₁ t ws ws₁ s s₁ ks)
    (g' : Wrote w wc₁ wc₂ t ws₁ ws₂ s₁ s₂ ks') (e : s₁.table = s.table) :
    Wrote w wc wc₂ t ws ws₂ s s₂ (ks ++ ks') := by
  obtain ⟨-, a, k, g₁⟩ := g
  obtain ⟨hs, b, k', g₂⟩ := g'
  have b : ∀ i, (rawWait w wc₂ i = rawWait w wc₁ i ∨
        Present s₁.table .thread i (rawWait w wc₂ i).wait.thread) ∧
      (rawSet w wc₂ i = rawSet w wc₁ i ∨ Present s₁.table .thread i (rawSet w wc₂ i).thread) ∧
      (rawNotification w wc₂ i = rawNotification w wc₁ i ∨
        Present s₁.table .notification i (rawNotification w wc₂ i).object) := b
  rw [e] at b
  refine ⟨hs, fun i => ⟨(b i).1.elim (fun h => ?_) .inr, (b i).2.1.elim (fun h => ?_) .inr,
    (b i).2.2.elim (fun h => ?_) .inr⟩, fun i x h => k' i x (k i x h), fun x => ?_⟩
  · rw [h]; exact (a i).1
  · rw [h]; exact (a i).2.1
  · rw [h]; exact (a i).2.2
  · rw [g₂, g₁, List.mem_append, or_assoc]

/-- The keys of an entry are compared as a set. -/
theorem Wrote.congr (g : Wrote w wc wc₁ t ws ws₁ s s₁ ks) (h : ∀ k, k ∈ ks ↔ k ∈ ks') :
    Wrote w wc wc₁ t ws ws₁ s s₁ ks' :=
  ⟨g.1, g.2.1, g.2.2.1, fun k => (g.2.2.2 k).trans (or_congr_right (h k))⟩

/-- After a step with the keys `ks` of an entry that has room for all its keys `K` there is room
for those of the next step, and the buffer holds the keys `ks` beside those that it held. -/
theorem Wrote.room (g : Wrote w wc wc₁ t ws ws₁ s s₁ ks) (h : StateRepr w wc t ws B s)
    (hR : Room B K 0) (hs : ∀ k ∈ ks ++ ks', k ∈ K) : ∃ B₁, StateRepr w wc₁ t ws₁ B₁ s₁ ∧
      Room B₁ ks' 0 ∧ ∀ k, k ∈ B₁.keys ↔ k ∈ B.keys ∨ k ∈ ks := by
  obtain ⟨⟨B₁, h₁⟩, -, -, g₁⟩ := g
  have hk : ∀ k, k ∈ B₁.keys ↔ k ∈ B.keys ∨ k ∈ ks := fun k => by
    rw [writeSetRepr_keysOf h₁.buffer_eq, writeSetRepr_keysOf h.buffer_eq]; exact g₁ k
  refine ⟨B₁, h₁, ?_, hk⟩
  have hn : (B₁.keys ++ (ks'.filter (· ∉ B₁.keys)).eraseDups).Nodup :=
    List.nodup_append.2 ⟨h₁.buffer_shaped.2.1, nodup_eraseDups _, fun a ha b hb e => by
      subst e; simpa [ha] using (List.mem_filter.1 (List.mem_eraseDups.1 hb)).2⟩
  have hl := hn.length_le_of_subset (l₂ := B.keys ++ (K.filter (· ∉ B.keys)).eraseDups)
    fun k hx => by
      simp only [List.mem_append, List.mem_eraseDups, List.mem_filter, decide_eq_true_eq] at hx ⊢
      by_cases hb : k ∈ B.keys
      · exact .inl hb
      · exact .inr ⟨hs k (List.mem_append.2 (hx.imp (fun hx => ((hk k).1 hx).resolve_left hb)
          And.left)), hb⟩
  simp only [List.length_append, WriteSet.keys, List.length_map] at hl
  unfold Room newKeys at *
  simp only [WriteSet.keys] at *
  omega

/-- A step that writes copies under keys that the buffer holds, and stages nothing. -/
theorem wrote_writes (h : StateRepr w wc t ws B s) {V' : View}
    (hs : Shows s.table (viewOf w wc) V' s₁) (hb : Beside w B (wc.changed = true) wc₁ V') :
    Wrote w wc wc₁ t ws ws s s₁ [] :=
  wrote_of_shows h hs (staged_refl h.buffer_eq) hb
    (by simpa only [Room, newKeys, List.filter_nil, List.eraseDups_nil, List.length_nil,
      Nat.add_zero] using writeSetRepr_le h.buffer_eq) fun _ => Iff.rfl

/-- The staging of one key alone. -/
theorem stage_wrote (hU : Usize64) (h : StateRepr w wc t ws B s) {k : objects.WriteKey}
    {x : Krepi.Spec.Objects.Key} (hk : keyOf k = x) (hR : Room B [x] 0) :
    objects.write_set.WriteSet.stage ws t k ⦃ _ ws' => Wrote w wc wc t ws ws' s s [x] ⦄ :=
  spec_mono (stage_staged_spec h.buffer_eq rfl hk hU) fun ⟨_, _⟩ hs =>
    wrote_of_shows h (shows_of_repr h) hs (beside_staged h hs) hR fun _ => Iff.rfl

/-- The word of a present notification is written under its key. -/
theorem set_word_spec (h : StateRepr w wc t ws B s) {o : objects.ObjectRef} {i : Nat}
    (ho : Present s.table .notification i o) (hk : .slot .notification i ∈ B.keys) (a : U64) :
    waits.notifications.set_word w wc o a ⦃ wc' =>
      Wrote w wc wc' t ws ws s (setWord s i (word64 a)) [] ∧ wc'.completion = wc.completion ⦄ := by
  have hS := shows_of_repr h
  have hn : ({ (viewOf w wc).noticeOf o with word := a }).object = o := noticeOf_object
  have hb : Beside w B (wc.changed = true) wc (viewOf w wc) :=
    beside_staged h (staged_refl (T := tableOf t) h.buffer_eq)
  have hb := hb.putNotice { (viewOf w wc).noticeOf o with word := a }
    (by rw [hn, present_slot ho]; exact hk)
  have hs := hS.putNotice (f := fun n => { n with word := word64 a }) (hn.symm ▸ ho)
    (congrArg (fun n : Notification => { n with word := word64 a }) (hS.noticeOf ho))
  exact spec_of_eq (set_word_eq h.shaped o a)
    ⟨wrote_writes h hs hb, congrArg View.completion hb.view⟩

/-! ## A thread joins a queue -/

/-- What `append` leaves: the thread behind the last one of the queue, whose key and that of the
ends are staged, also where the buffer is full. -/
def appended (w : waits.Waits) (wc : waits.WaitCopies) (t : objects.ObjectTable)
    (ws : objects.WriteSet) (q : waits.Queue) (i : U32) : waits.WaitCopies × objects.WriteSet :=
  let l := (viewOf w wc).tail q
  (join (copies w) wc q l i, [neighbour q l.prev, neighbour q l.next].foldl (stageOne t) ws)

/-- `append` on every path. -/
theorem append_eq (hU : Usize64) (h : WaitsShaped wc) (q : waits.Queue) (i : U32) :
    waits.append w wc t ws q i = ok (appended w wc t ws q i) := by
  simp only [waits.append, tail_eq h, neighbour_keys_eq, make_read0, make_read1, bind_ok,
    stage_bind hU, join_eq h, appended, List.foldl_cons, List.foldl_nil]

/-- `append` refines `State.append`, for a queue of the thread and with the key of the thread in
the buffer. -/
theorem append_spec (hU : Usize64) (h : StateRepr w wc t ws B s) (hc : Chained s)
    (hN : NoticesCurrent s) {q : waits.Queue} (hq : Known s.table q) {i : U32}
    (hm : queueOf q ∈ s.queuesOf i.val) (hT : T i.val ∈ B.keys)
    (hR : Room B ((s.appendKeys (queueOf q)).map itemKey) 0) :
    waits.append w wc t ws q i ⦃ wc' ws' =>
      Wrote w wc wc' t ws ws' s (s.append (queueOf q) i.val)
        ((s.appendKeys (queueOf q)).map itemKey) ∧ wc'.completion = wc.completion ⦄ := by
  have hS := shows_of_repr h
  have hi : Follows s.table s (queueOf q) i.val := follows_of_queue hc (fun _ => hN) hm
  have hF {j : Nat} (hj : j ∈ s.queue (queueOf q)) : Follows s.table s (queueOf q) j :=
    hS.follows hc (fun _ => hN) hj
  have he : endsOf ((viewOf w wc).endsIn q) = s.ends (queueOf q) := hS.ends hq
  have hl : linksOf ((viewOf w wc).tail q) = ⟨(s.ends (queueOf q)).last,
      follower s (queueOf q) (s.ends (queueOf q)).last⟩ := by
    rw [← he]
    exact hS.after hq fun j hj => hF (mem_of_end hc (.inr (by rw [← he, endsOf, hj]; rfl)))
  have h₁ : ((viewOf w wc).tail q).prev.map (·.val) = (s.ends (queueOf q)).last :=
    congrArg Links.prev hl
  have h₂ : ((viewOf w wc).tail q).next.map (·.val) =
      follower s (queueOf q) (s.ends (queueOf q)).last := congrArg Links.next hl
  have hn : ∀ j : U32, ((viewOf w wc).tail q).prev = some j ∨ ((viewOf w wc).tail q).next = some j →
      j.val ∈ s.queue (queueOf q) := fun j hj => hj.elim
    (fun e => mem_of_end hc (.inr (by rw [← h₁, e]; rfl)))
    fun e => mem_of_follower hc (fun y hy => mem_of_end hc (.inr hy)) (by rw [← h₂, e]; rfl)
  have hK : [neighbour q ((viewOf w wc).tail q).prev, neighbour q ((viewOf w wc).tail q).next].map
      keyOf = (s.appendKeys (queueOf q)).map itemKey := by
    rw [State.appendKeys, insertKeys_eq, ← h₂, ← h₁]
    exact (congrArg₂ (fun a b => [a, b]) (itemKey_neighbour q _) (itemKey_neighbour q _)).symm
  have hw := staged_all (t := t) hU
    [neighbour q ((viewOf w wc).tail q).prev, neighbour q ((viewOf w wc).tail q).next] h.buffer_eq
  rw [hK] at hw
  have hh := staged_held (A := tableOf t) hR
  rw [← hK] at hh
  have hj (j : U32) (hk : (s.waitAt j.val).kind ≠ .none) : (viewOf w wc).home q j = j.val := by
    cases q with
    | Waiters o => simp only [View.home]; split; exacts [hS.own_slot hk, rfl]
    | Direct | Deadlines => rfl
  have hb := (beside_staged h hw).join (q := q) (i := i) (l := (viewOf w wc).tail q)
    (stageEach_sub (by rw [hj i hi.1]; exact hT))
    (by rw [homeKey_of_named fun j e => hj j (hF (hn j (.inl e))).1, ← hK]
        exact hh _ List.mem_cons_self)
    (by rw [homeKey_of_named fun j e => hj j (hF (hn j (.inr e))).1, ← hK]
        exact hh _ (List.mem_cons_of_mem _ List.mem_cons_self))
  refine spec_of_eq (a := (_, _)) (append_eq hU h.shaped q i) ⟨wrote_of_shows h
    (hS.join hq hl hi fun j e => hF (hn j e)) hw hb hR fun _ => Iff.rfl, ?_⟩
  exact (congrArg View.completion hb.view).trans (moved_join ..).completion

/-! ## The queues of a wait set -/

/-- `join_source` on every path. A position beyond the four is read in the wait set of the thread
alone, and the read fails. -/
theorem join_source_eq (hU : Usize64) (h : WaitsShaped wc) (r : objects.ObjectRef) (p : Usize) :
    waits.join_source w wc t ws r p =
      if p.val < 4 ∨ refOf ((viewOf w wc).set r.slot.val).thread ≠ refOf r then
        ok (match (viewOf w wc).queueAt r p.val with
          | none => (wc, t, putBack t, ws)
          | some q => ((appended w wc t ws q r.slot).1, t, putBack t,
              (appended w wc t ws q r.slot).2))
      else fail .arrayOutOfBounds := by
  unfold waits.join_source waits.registrations.queue_at
  rw [held_at_all]
  simp only [place_le h.2.1 _, true_and]
  split
  · simp only [bind_ok, source_in_eq, View.queueAt]
    cases sourceIn ((viewOf w wc).held r p.val) .Notification with
    | none => simp only [bind_ok]; rfl
    | some o => simp only [bind_ok, append_eq hU h, Option.map_some]; rfl
  · simp only [bind_fail]

section Sources

variable {d : UInt64} {r : objects.ObjectRef}

/-- The step of one position of a wait on a wait set, whose thread has joined the queues of the
positions before it. -/
theorem join_source_spec (hU : Usize64) (h : StateRepr w wc t ws B s) {p : Usize}
    (hp : p < 4#usize) (hr : Present s₀.table .thread r.slot.val r)
    (g : Joined s₀ (s₀.startWait r.slot.val .waitSet none [] d) s r.slot.val
      (queuesBelow s₀ r.slot.val p.val)) (hn : (s₀.sourceSlots r.slot.val).Nodup)
    (hq : ∀ i ∈ s₀.sourceSlots r.slot.val,
      .waiters i ∈ (s₀.startWait r.slot.val .waitSet none [] d).queuesOf r.slot.val)
    (hT : T r.slot.val ∈ B.keys)
    (hR : Room B ((joinKeysAt s₀ r.slot.val p.val).map itemKey) 0) :
    waits.join_source w wc t ws r p ⦃ wc' t' back ws' => t' = t ∧ back = putBack t ∧
      Wrote w wc wc' t ws ws' s (joinAt s₀ s r.slot.val p.val)
        ((joinKeysAt s₀ r.slot.val p.val).map itemKey) ∧ wc'.completion = wc.completion ∧
      Joined s₀ (s₀.startWait r.slot.val .waitSet none [] d) (joinAt s₀ s r.slot.val p.val)
        r.slot.val (queuesBelow s₀ r.slot.val (p.val + 1)) ⦄ := by
  have hc := startWait_core s₀ r.slot.val .waitSet none [] d
  have hr' : Present s.table .thread r.slot.val r :=
    (g.core.table.trans hc.table).symm ▸ (show Present s₀.table .thread r.slot.val r from hr)
  have hk : (s.waitAt r.slot.val).kind = .waitSet := (g.core.kind _).trans ((hc.kind _).trans (by
    rw [waitAt_opened_self (g.base.threads ▸ present_lt hr)]; rfl))
  obtain ⟨g₁, g₂⟩ := g.source hp hn hq
  have hv := (shows_of_repr h).held hr' p.val
  have hs : slotAt s₀ r.slot.val p.val =
      (sourceIn ((viewOf w wc).held r p.val) .Notification).map (·.slot.val) := by
    rw [← g.slots, slotAt, ← hv]
    cases (viewOf w wc).held r p.val with
    | none => rfl
    | some y =>
      obtain ⟨⟨k, o, _⟩, _⟩ := y
      cases k <;> first | rfl | exact congrArg some (refOf_slot_toNat o)
  have hl := (g.notices r.slot.val (present_lt hr')).2 hk p.val hp
  rw [← hv] at hl
  rw [join_source_eq hU h.shaped, ite_eq_left (.inl hp), View.queueAt]
  unfold joinAt joinKeysAt at *
  cases ho : (viewOf w wc).held r p.val with
  | none =>
    rw [ho] at hs
    rw [show slotAt s₀ r.slot.val p.val = none from hs] at g₂ ⊢
    exact (spec_ok _).2 ⟨rfl, rfl, Wrote.refl h, rfl, g₂⟩
  | some y =>
    obtain ⟨⟨k, o, e⟩, l⟩ := y
    rw [ho] at hs hl
    cases k with
    | Endpoint =>
      rw [show slotAt s₀ r.slot.val p.val = none from hs] at g₂ ⊢
      exact (spec_ok _).2 ⟨rfl, rfl, Wrote.refl h, rfl, g₂⟩
    | Notification =>
      have hs : slotAt s₀ r.slot.val p.val = some o.slot.val := hs
      obtain ⟨hm, hK⟩ := g₁ _ hs
      rw [hs] at g₂ hR ⊢
      dsimp only at g₂ hR ⊢
      rw [← hK] at hR ⊢
      obtain ⟨gw, gc⟩ := eq_of_spec (append_eq hU h.shaped _ _) (append_spec hU h g.chained
        g.notices (q := .Waiters o) (present_of_isOk rfl (hl _ rfl rfl)) hm hT hR)
      exact (spec_ok _).2 ⟨rfl, rfl, gw, gc, g₂⟩

/-- The four steps of a wait on a wait set, from the state in which the wait has begun: the keys
of the queues are those before the wait. -/
theorem join_sources_spec (hU : Usize64)
    (h : StateRepr w wc t ws B (s₀.startWait r.slot.val .waitSet none [] d))
    (hr : Present s₀.table .thread r.slot.val r)
    (g : Joined s₀ (s₀.startWait r.slot.val .waitSet none [] d)
      (s₀.startWait r.slot.val .waitSet none [] d) r.slot.val [])
    (hn : (s₀.sourceSlots r.slot.val).Nodup)
    (hq : ∀ i ∈ s₀.sourceSlots r.slot.val,
      .waiters i ∈ (s₀.startWait r.slot.val .waitSet none [] d).queuesOf r.slot.val)
    (hT : T r.slot.val ∈ B.keys)
    (hR : Room B (((List.range 4).flatMap (joinKeysAt s₀ r.slot.val)).map itemKey) 0) :
    ∃ c₁ b₁ c₂ b₂ c₃ b₃ c₄ b₄, waits.join_source w wc t ws r 0#usize = ok (c₁, t, putBack t, b₁) ∧
      waits.join_source w c₁ t b₁ r 1#usize = ok (c₂, t, putBack t, b₂) ∧
      waits.join_source w c₂ t b₂ r 2#usize = ok (c₃, t, putBack t, b₃) ∧
      waits.join_source w c₃ t b₃ r 3#usize = ok (c₄, t, putBack t, b₄) ∧
      Wrote w wc c₄ t ws b₄ (s₀.startWait r.slot.val .waitSet none [] d)
        (s₀.blockSources r.slot.val d)
        (((List.range 4).flatMap (joinKeysAt s₀ r.slot.val)).map itemKey) ∧
      c₄.completion = wc.completion := by
  have step {p : Usize} (hp : p < 4#usize) {s c b}
      (g : Wrote w wc c t ws b (s₀.startWait r.slot.val .waitSet none [] d) s
          (((List.range p.val).flatMap (joinKeysAt s₀ r.slot.val)).map itemKey) ∧
        c.completion = wc.completion ∧ Joined s₀ (s₀.startWait r.slot.val .waitSet none [] d) s
          r.slot.val (queuesBelow s₀ r.slot.val p.val)) :
      ∃ c' b', waits.join_source w c t b r p = ok (c', t, putBack t, b') ∧
        Wrote w wc c' t ws b' (s₀.startWait r.slot.val .waitSet none [] d)
          (joinAt s₀ s r.slot.val p.val)
          (((List.range (p.val + 1)).flatMap (joinKeysAt s₀ r.slot.val)).map itemKey) ∧
        c'.completion = wc.completion ∧
        Joined s₀ (s₀.startWait r.slot.val .waitSet none [] d) (joinAt s₀ s r.slot.val p.val)
          r.slot.val (queuesBelow s₀ r.slot.val (p.val + 1)) := by
    obtain ⟨g, gc, gj⟩ := g
    have e : ((List.range (p.val + 1)).flatMap (joinKeysAt s₀ r.slot.val)).map itemKey =
        ((List.range p.val).flatMap (joinKeysAt s₀ r.slot.val)).map itemKey ++
          (joinKeysAt s₀ r.slot.val p.val).map itemKey := by
      rw [List.range_succ, List.flatMap_append, List.map_append, List.flatMap_singleton]
    obtain ⟨B', h', hR', hk⟩ := Wrote.room g h hR fun k hk => by
      rw [← e] at hk
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hk
      obtain ⟨j, hj, hx⟩ := List.mem_flatMap.1 hx
      exact List.mem_map_of_mem (List.mem_flatMap.2 ⟨j, List.mem_range.2
        (Nat.lt_of_lt_of_le (List.mem_range.1 hj) hp), hx⟩)
    obtain ⟨⟨c', t', back, b'⟩, e', rfl, rfl, gw, gc', gj'⟩ :=
      spec_iff.1 (join_source_spec hU h' hp hr gj hn hq ((hk _).2 (.inl hT)) hR')
    exact ⟨c', b', e', e ▸ Wrote.trans g gw gj.core.table, gc'.trans gc, gj'⟩
  obtain ⟨c₁, b₁, e₁, g₁⟩ := step (p := 0#usize) (by decide) ⟨Wrote.refl h, rfl, g⟩
  obtain ⟨c₂, b₂, e₂, g₂⟩ := step (p := 1#usize) (by decide) g₁
  obtain ⟨c₃, b₃, e₃, g₃⟩ := step (p := 2#usize) (by decide) g₂
  obtain ⟨c₄, b₄, e₄, g₄, gc, -⟩ := step (p := 3#usize) (by decide) g₃
  exact ⟨c₁, b₁, c₂, b₂, c₃, b₃, c₄, b₄, e₁, e₂, e₃, e₄, blockSources_eq ▸ g₄, gc⟩

end Sources

end Krepi.Proofs.Waits.Refinement.EntryLemmas
