module

public import Krepi.SpecProperties.Waits.Properties
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Objects.TableLemmas
public import Krepi.Proofs.Waits.WaitQueueLemmas
import Krepi.Proofs.Waits.WaitEntryLemmas

/-!
# Waits: the writes within the keys

`writesWithinKeys` proves that each write entry leaves every item outside the
keys of its write set as it was. The keys are read on the state before the
entry, and the entry writes one queue after the other:

- the keys of a write of a queue are those of its list (`appendKeys_eq`,
  `unlinkKeys_congr`), which the writes of the other queues keep, so a list of
  distinct queues is written within the keys that it has on the first state
  (`foldl_within`);
- the end of a wait writes within `State.endKeys` (`sameOutside_endWait`);
- the beginning of a wait writes within `State.startKeys`: its thread is in no
  queue and so no neighbour in the deadline table (`startWait_effect`); the
  blocks of a wait on a notification and on a wait set write within their keys
  (`sameOutside_blockWait`, `sameOutside_blockSources`), the latter for sources
  that are live and so on distinct slots of the pool (`sources_live`);
- `<entry>_within` for the entries that begin or end a wait, on a well-formed
  settled state.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Waits.WaitKeysLemmas

open Krepi.Spec.Waits
open Krepi.Spec.Objects (ObjectRef)
open Krepi.Spec.Capabilities (EntryRef Found)
open Krepi.Proofs.Waits.WaitStateLemmas Krepi.Proofs.Waits.WaitCoreLemmas
open Krepi.Proofs.Waits.WaitQueueLemmas Krepi.Proofs.Waits.WaitEntryLemmas

variable {s s' : State} {q : Queue} {t : Nat} {l : List Nat} {keys : List Key}

/-! ## Writes of a slot -/

/-- A write within some keys is a write within more keys. -/
theorem sameOutside_mono {keys' : List Key} (hk : ∀ k ∈ keys, k ∈ keys')
    (h : State.SameOutside keys s s') : State.SameOutside keys' s s' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨h1, h2, h3, h4, h5, fun i hi => h6 i fun hx => hi (hk _ hx),
    fun x hx => h7 x fun hy => hx (hk _ hy), fun hd => h8 fun hx => hd (hk _ hx)⟩

/-- A write of a thread slot that keeps its saved context is within its key. -/
theorem sameOutside_modifyThread (s : State) {f : ThreadSlot → ThreadSlot}
    (ht : .thread t ∈ keys) (hf : ∀ x, (f x).context = x.context) :
    State.SameOutside keys s (s.modifyThread t f) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := modifyThread_frame s t f
  refine ⟨h1, h2, fun x => ?_, congrArg List.length h3, h5,
    fun i _ => by simp only [State.notificationAt, h3],
    fun x hx => threadAt_modifyThread_ne s f fun e : x = t => hx (e ▸ ht), fun _ => h4⟩
  rw [threadAt_modifyThread]
  split
  · rename_i h; rw [h.1]; exact hf _
  · rfl

/-- A write of the wait record of a thread is within its key. -/
theorem sameOutside_modifyWait (s : State) (f : WaitRecord → WaitRecord) (ht : .thread t ∈ keys) :
    State.SameOutside keys s (s.modifyWait t f) := sameOutside_modifyThread s ht fun _ => rfl

/-- A write of a notification slot is within its key. -/
theorem sameOutside_modifyNotification (s : State) {i : Nat} (f : Notification → Notification)
    (hi : .notification i ∈ keys) : State.SameOutside keys s (s.modifyNotification i f) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := modifyNotification_frame s i f
  have ht : (s.modifyNotification i f).threadAt = s.threadAt := by
    funext x; simp only [State.threadAt, h3]
  refine ⟨h1, h2, fun x => by rw [ht], h5, congrArg List.length h3, fun j hj => ?_,
    fun x _ => by rw [ht], fun _ => h4⟩
  rw [notificationAt_modifyNotification,
    ite_eq_right fun h : j = i ∧ i < s.notifications.length => hj (h.1 ▸ hi)]

/-- The registrations of a thread are cleared within its key. -/
theorem sameOutside_clearPositions (s : State) (ht : .thread t ∈ keys) (l : List Nat) :
    State.SameOutside keys s (s.clearPositions t l) :=
  foldl_rel (R := State.SameOutside keys) (sameOutside_refl keys) sameOutside_trans
    (f := fun s p => s.setRegistration t p none)
    (fun s _ => sameOutside_modifyThread s ht fun _ => rfl) l s

/-! ## The keys of a queue -/

/-- The keys of `insertAfter` are the neighbours that it links. -/
theorem insertKeys_eq (s : State) (q : Queue) (prev : Option Nat) :
    s.insertKeys q prev = [q.neighbour prev, q.neighbour (follower s q prev)] := by
  cases prev <;> rfl

/-- The keys of `append` to a queue are those of its last thread and of its
ends. -/
theorem appendKeys_eq (h : Chain s q l) :
    s.appendKeys q = [q.neighbour l.getLast?, q.key] := by
  have hf := follower_eq (a := l) (b := []) (by rw [List.append_nil]; exact h)
  change s.insertKeys q (s.ends q).last = _
  rw [h.ends]
  change s.insertKeys q l.getLast? = _
  rw [insertKeys_eq, hf]
  rfl

/-- The keys of `unlink` from a queue read its list alone. -/
theorem unlinkKeys_congr (h : Chain s q l) (h' : Chain s' q l) (ht : t ∈ l) :
    s'.unlinkKeys q t = s.unlinkKeys q t := by
  obtain ⟨a, b, e⟩ := List.append_of_mem ht
  simp only [State.unlinkKeys, h.links a t b e, h'.links a t b e]

/-- Writes of distinct queues for one thread are within the keys that the
queues have before the first of them, when each write is one of its queue
alone and the keys of a queue read its list. -/
theorem foldl_within {f : State → Queue → State} {K : State → Queue → List Key}
    {P : List Nat → Prop}
    (hf : ∀ s q, Chained s → q ∈ s.queuesOf t → P (s.queue q) →
      (∃ l, QueueStep s (f s q) q l) ∧ State.SameOutside (.thread t :: K s q) s (f s q))
    (hK : ∀ s s' q, Chained s → Chained s' → P (s.queue q) → s'.queue q = s.queue q →
      K s' q = K s q)
    (ht : .thread t ∈ keys) : ∀ (l : List Queue) (s : State), Chained s → l.Nodup →
      (∀ q ∈ l, q ∈ s.queuesOf t ∧ P (s.queue q) ∧ ∀ k ∈ K s q, k ∈ keys) →
        State.SameOutside keys s (l.foldl f s)
  | [], s, _, _, _ => sameOutside_refl keys s
  | q :: l, s, h, hn, hm => by
    obtain ⟨hq, hn⟩ := List.nodup_cons.1 hn
    obtain ⟨m1, m2, m3⟩ := hm q (List.mem_cons_self ..)
    obtain ⟨⟨l', hs⟩, ho⟩ := hf s q h m1 m2
    refine sameOutside_trans (sameOutside_mono (fun k hk => ?_) ho)
      (foldl_within hf hK ht l _ hs.chained hn fun q' hq' => ?_)
    · rcases List.mem_cons.1 hk with rfl | hk
      · exact ht
      · exact m3 k hk
    · obtain ⟨g1, g2, g3⟩ := hm q' (List.mem_cons_of_mem _ hq')
      have e := hs.others q' fun e => hq (e ▸ hq')
      rw [hs.core.queuesOf, e, hK s _ q' h hs.chained g2 e]
      exact ⟨g1, g2, g3⟩

/-! ## The end of a wait -/

/-- A thread leaves its queues within the keys of the end of its wait. -/
theorem sameOutside_leaveQueues (hw : s.WellFormed) (hs : Settled s) (t : Nat) :
    State.SameOutside (s.endKeys t) s (s.leaveQueues t) :=
  foldl_within (K := fun s q => s.unlinkKeys q t) (P := (t ∈ ·))
    (fun s q h _ ht => ⟨⟨_, (h.unlink ht).1⟩, sameOutside_unlink s q t⟩)
    (fun _ _ q h h' ht e => unlinkKeys_congr (h.chain q) (e ▸ h'.chain q) ht)
    (List.mem_cons_self ..) (s.queuesOf t) s (chained_of_settled hw hs)
    (queuesOf_nodup fun hk =>
      (hs.2.2.2.2.2.1 t (hw.2.2.1 ▸ lt_of_kind (by rw [hk]; simp))).2 hk)
    fun q hq => ⟨hq, mem_queue_of_settled hw hs hq, fun _ hk =>
      List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨q, hq, hk⟩)⟩

/-- The end of a wait writes within its keys. -/
theorem sameOutside_endWait (hw : s.WellFormed) (hs : Settled s) (t : Nat) (r : Option Results)
    (p : Option EntryRef) (gone : List Nat) :
    State.SameOutside (s.endKeys t) s (s.endWait t r p gone) :=
  have ht : Key.thread t ∈ s.endKeys t := List.mem_cons_self ..
  sameOutside_trans (sameOutside_trans (sameOutside_leaveQueues hw hs t)
    (sameOutside_clearPositions _ ht gone)) (sameOutside_modifyThread _ ht fun _ => rfl)

/-- The keys of the end of a wait do not read the words. -/
theorem endKeys_of_words (h : SameButWords s s') (t : Nat) : s'.endKeys t = s.endKeys t := by
  simp only [State.endKeys, State.unlinkKeys, h.links, h.queuesOf]

/-! ## The beginning of a wait -/

/-- The queues of the sources of a wait that thread slot `t` begins with the
kind `k` and the source `src`. -/
def Joins (s : State) (t : Nat) (k : WaitKind) (src : Option ObjectRef) : Queue → Prop
  | .waiters i => k = .notification ∧ (src.map (·.slot.toNat)).getD 0 = i ∨
      k = .waitSet ∧ i ∈ s.sourceSlots t
  | .direct i => k = .notification ∧ (src.map (·.slot.toNat)).getD 0 = i
  | .deadlines => False

section Begin

variable {k : WaitKind} {src : Option ObjectRef} (es : List EntryRef) (d : UInt64)
  (hw : s.WellFormed) (hs : Settled s) (ht : t < s.threads.length)
  (hk : (s.waitAt t).kind = .none) (hk' : k ≠ .none)
  (hi : ∀ q, Joins s t k src q → q.within s.notifications.length = true)
include hw hs ht hk hk' hi

/-- The beginning of a wait of a thread without one: every queue but the
deadline table is as it was, the queues of the sources are among those of the
thread, and the writes are within the keys of the beginning. -/
theorem startWait_effect : Chained (s.startWait t k src es d) ∧
    (∀ q, q ≠ .deadlines → (s.startWait t k src es d).queue q = s.queue q) ∧
    (∀ q, Joins s t k src q → q ∈ (s.startWait t k src es d).queuesOf t) ∧
    State.SameOutside (s.startKeys t d) s (s.startWait t k src es d) := by
  have hc := chained_of_settled hw hs
  have habs : ∀ q, t ∉ s.queue q := fun q hq => kind_of_mem_queuesOf (hc.member q t hq) hk
  have hord := before_append_after hs.2.2.1.2.1 d
  obtain ⟨f, hf, e⟩ : ∃ f : WaitRecord → WaitRecord,
      (∀ w, (f w).kind = k ∧ (f w).source = src ∧ (f w).deadline = d) ∧
        s.startWait t k src es d = (s.modifyWait t f).joinDeadlines t d :=
    ⟨_, fun _ => ⟨rfl, rfl, rfl⟩, rfl⟩
  obtain ⟨f1, -, f3, f4, f5⟩ := modifyWait_frame s t f
  have hw1 := waitAt_modifyWait s t f t
  have hss : (s.modifyWait t f).sourceSlots t = s.sourceSlots t := sourceSlots_congr fun p => by
    rw [(modifyWait_reads ..).2.2.2 p]
  have ho : ∀ x, x ≠ t → (s.modifyWait t f).threadAt x = s.threadAt x := fun x hx =>
    threadAt_modifyThread_ne s _ hx
  have h1 := sameOutside_modifyWait (keys := s.startKeys t d) s f (List.mem_cons_self ..)
  rw [e]
  generalize s.modifyWait t f = s1 at f1 f3 f4 f5 hw1 hss ho h1 ⊢
  rw [ite_eq_left ⟨rfl, ht⟩] at hw1
  obtain ⟨hk1, hs1, hd1⟩ := hf (s.waitAt t)
  rw [← hw1] at hk1 hs1 hd1
  have hj : ∀ q, q ≠ .deadlines → (q ∈ s1.queuesOf t ↔ Joins s t k src q) := fun q hq => by
    cases q with
    | waiters i => rw [waiters_mem_queuesOf, hk1, hs1, hss]; rfl
    | direct i => rw [direct_mem_queuesOf, hk1, hs1]; rfl
    | deadlines => exact absurd rfl hq
  have hjd : ∀ q, Joins s t k src q → q ≠ .deadlines := fun q hq e => by rw [e] at hq; exact hq
  obtain ⟨hc1, hq1⟩ := hc.of_absent habs f1 f5 f3 f4 ho fun q hq => by
    by_cases hqd : q = .deadlines
    · rw [hqd]; rfl
    · exact hi q ((hj q hqd).1 hq)
  by_cases hd : d = 0
  · rw [State.joinDeadlines, ite_eq_left (by simp [hd])]
    exact ⟨hc1, fun q _ => hq1 q, fun q hq => (hj q (hjd q hq)).2 hq, h1⟩
  have hb : before s1 d = before s d := by
    unfold before
    rw [hq1]
    refine List.filter_congr fun x hx => ?_
    have hx : s1.waitAt x = s.waitAt x :=
      congrArg ThreadSlot.wait (ho x fun e : x = t => habs _ (e ▸ hx))
    exact decide_eq_decide.2 (by rw [hx])
  have hjoin : s1.joinDeadlines t d = s1.insertAfter .deadlines (before s d).getLast? t := by
    rw [State.joinDeadlines, ite_eq_right (by simpa using hd), ← hb]
    rfl
  have hst := hc1.insertAfter (q := .deadlines) (a := before s d) (b := after s d)
    (deadlines_mem_queuesOf.2 ⟨by rw [hk1]; exact hk', by rw [hd1]; exact hd⟩)
    (by rw [hq1]; exact habs _) (by rw [hq1]; exact hord.symm) rfl
  have hkeys : s1.insertKeys .deadlines (before s d).getLast? = s.joinKeys d := by
    have c := hc.chain .deadlines
    have c1 := hc1.chain .deadlines
    rw [hq1] at c1
    rw [← hord] at c c1
    rw [insertKeys_eq, follower_eq c1, State.joinKeys, ite_eq_right (by simpa using hd)]
    change _ = s.insertKeys .deadlines (before s d).getLast?
    rw [insertKeys_eq, follower_eq c]
  have h2 := sameOutside_insertAfter s1 .deadlines (before s d).getLast? t
  rw [hkeys] at h2
  rw [hjoin]
  exact ⟨hst.chained, fun q hq => (hst.others q hq).trans (hq1 q),
    fun q hq => hst.core.queuesOf t ▸ (hj q (hjd q hq)).2 hq, sameOutside_trans h1 h2⟩

/-- A thread that begins a wait and joins the tails of distinct queues of its
sources writes within the keys of the beginning and of the tails. -/
theorem sameOutside_block {l : List Queue} (hl : l.Nodup) (hq : ∀ q ∈ l, Joins s t k src q) :
    State.SameOutside (s.startKeys t d ++ l.flatMap s.appendKeys) s
      (l.foldl (fun s q => s.append q t) (s.startWait t k src es d)) := by
  have hc := chained_of_settled hw hs
  obtain ⟨g1, g2, g3, g4⟩ := startWait_effect es d hw hs ht hk hk' hi
  refine sameOutside_trans (sameOutside_mono (fun _ => List.mem_append_left _) g4)
    (foldl_within (K := State.appendKeys) (P := (t ∉ ·))
      (fun s q h hq ht => ⟨⟨_, h.append hq ht⟩, sameOutside_insertAfter s q _ t⟩)
      (fun _ _ q h h' _ e => by rw [appendKeys_eq (h.chain q), appendKeys_eq (h'.chain q), e])
      (List.mem_append_left _ (List.mem_cons_self ..)) l _ g1 hl fun q hql => ?_)
  have hqq := g2 q fun e => by have := hq q hql; rw [e] at this; exact this
  refine ⟨g3 q (hq q hql), ?_, fun k hk =>
    List.mem_append_right _ (List.mem_flatMap.2 ⟨q, hql, ?_⟩)⟩
  · rw [hqq]; exact fun h => kind_of_mem_queuesOf (hc.member q t h) hk
  · rw [appendKeys_eq (g1.chain q), hqq] at hk
    rw [appendKeys_eq (hc.chain q)]
    exact hk

end Begin

/-- The block of a wait on a notification writes within its keys. -/
theorem sameOutside_blockWait (hw : s.WellFormed) (hs : Settled s) (f : Found) (d : UInt64)
    (ht : t < s.threads.length) (hk : (s.waitAt t).kind = .none)
    (hi : f.object.slot.toNat < s.notifications.length) :
    State.SameOutside (s.blockWaitKeys t f.object.slot.toNat d) s (s.blockWait t f d) := by
  have h := sameOutside_block (k := .notification) (src := some f.object) [f.entry] d hw hs ht hk
    (by simp) (fun q hq => by
      cases q <;> simp [Joins] at hq <;> simpa [Queue.within, ← hq] using hi)
    (l := [.waiters f.object.slot.toNat, .direct f.object.slot.toNat]) (by simp)
    (by simp [Joins])
  rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, List.flatMap_cons, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, ← List.append_assoc] at h
  exact h

/-- The block of a wait on a wait set whose notification sources are on
distinct slots of the pool writes within its keys. -/
theorem sameOutside_blockSources (hw : s.WellFormed) (hs : Settled s) (d : UInt64)
    (ht : t < s.threads.length) (hk : (s.waitAt t).kind = .none) (hn : (s.sourceSlots t).Nodup)
    (hi : ∀ i ∈ s.sourceSlots t, i < s.notifications.length) :
    State.SameOutside (s.blockSourcesKeys t d) s (s.blockSources t d) := by
  have h := sameOutside_block (k := .waitSet) (src := none) [] d hw hs ht hk (by simp)
    (fun q hq => by cases q <;> simp [Joins] at hq; simpa [Queue.within] using hi _ hq)
    (l := (s.sourceSlots t).map .waiters)
    (List.pairwise_map.2 (hn.imp fun hab he => hab (Queue.waiters.inj he))) (by simp [Joins])
  rw [List.foldl_map, List.flatMap_map] at h
  exact h

/-! ## The sources of a wait set that its caller finds live -/

section Sources

open Krepi.Spec.Capabilities (Handle.slot Handle.generation TABLE_GENERATION_MAX)

/-- The handle of an entry holds its slot and its generation. -/
theorem handleOf_parts {e : EntryRef} (h : e.generation.toNat ≤ TABLE_GENERATION_MAX) :
    Handle.slot (handleOf e) = e.slot.toNat ∧
      Handle.generation (handleOf e) = e.generation.toNat := by
  have hs : e.slot.toNat < 65536 := e.slot.toNat_lt
  have hg : e.generation.toNat ≤ 281474976710655 := h
  have he : (handleOf e).toNat = e.generation.toNat * 65536 + e.slot.toNat :=
    UInt64.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le (m := 18446744073709551616) (by
      change e.generation.toNat * 65536 + e.slot.toNat < _
      omega) (by decide))
  constructor
  · change (handleOf e).toNat % 65536 = _
    omega
  · change (handleOf e).toNat / 65536 = _
    omega

/-- Two references of notifications that resolve to one slot are equal. -/
theorem resolveNotification_inj {r r' : ObjectRef} {i : Nat}
    (h : s.resolveNotification r = .ok i) (h' : s.resolveNotification r' = .ok i) : r = r' := by
  have key : ∀ {x : ObjectRef}, s.resolveNotification x = .ok i → x.slot.toNat = i ∧
      s.table.numberNat .notification = x.pool.toNat ∧ ∃ y,
        s.table.slot? .notification i = some y ∧ y.generation = x.generation := fun {x} hx => by
    have hi := (resolveNotification_ok hx).1
    subst hi
    unfold State.resolveNotification at hx
    split at hx
    · rename_i y hy
      obtain ⟨p, hp, hn, hy, hl⟩ := Krepi.Proofs.Objects.resolve_ok hy
      simp only [Krepi.Spec.Objects.Kind.pool?, Option.some.injEq] at hp
      subst hp
      simp only [Krepi.Spec.Objects.Slot.liveAt, Bool.and_eq_true, beq_iff_eq] at hl
      exact ⟨rfl, hn, y, hy, hl.2⟩
    · exact absurd hx (by simp)
  obtain ⟨h1, h2, y, h3, h4⟩ := key h
  obtain ⟨g1, g2, y', g3, g4⟩ := key h'
  rw [h3, Option.some.injEq] at g3
  subst g3
  cases r
  cases r'
  simp only [Krepi.Spec.Objects.ObjectRef.mk.injEq]
  exact ⟨UInt64.toNat_inj.1 (h2.symm.trans g2), UInt32.toNat_inj.1 (h1.trans g1.symm),
    h4.symm.trans g4⟩

/-- A registration of a notification whose capability passes its lookup names a
live notification. -/
theorem source_live (hw : s.WellFormed) (hs : Settled s) {p : Party} (hp : s.PartyRuns p)
    {i : Nat} (hi : i < WAIT_SET_SOURCES) {r : Registration}
    (hr : s.registrationAt p.thread.slot.toNat i = some r) (hk : r.source.kind = .notification)
    (hl : s.sourceRemoved p r.source = false) :
    s.resolveNotification r.source.object = .ok r.source.object.slot.toNat := by
  have ht : p.thread.slot.toNat < s.threadCapacity := hw.2.2.1 ▸ (lt_of_registration hr).1
  have hpr := hp.2.2.2 i hi
  have hreg := hs.2.2.2.1 _ ht i hi
  have hsh := (thread_shape hw p.thread.slot.toNat).2.2.2.2.2 i r hr
  rw [hr] at hpr hreg
  simp only [Option.all_some, Bool.and_eq_true, beq_iff_eq] at hpr hreg
  simp only [Registration.shaped, Bool.and_eq_true, decide_eq_true_eq] at hsh
  obtain ⟨g1, g2⟩ := handleOf_parts hsh.2
  obtain ⟨f, hf⟩ := sourceRemoved_eq_false.1 hl
  obtain ⟨e, h1, h2, h3, h4, -, -, h7⟩ := lookupFor_ok hf
  have hn := (lookupFor_notification hf (by rw [hk]; rfl)).1
  have hsn := hreg.2
  unfold State.sourceNamed Krepi.Spec.Capabilities.State.deref? at hsn
  rw [hpr.1, ← g1, h1] at hsn
  have hfe : e.filled = true := by simp [Krepi.Spec.Capabilities.Entry.filled, h3]
  have hge : e.generation = r.source.entry.generation := UInt64.toNat_inj.1 (h4.trans g2)
  have ho : e.object = r.source.object := by
    simp only [Option.all_some, hfe, h2, hpr.2, hge, beq_self_eq_true, Bool.and_self,
      Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hsn
    exact hsn.2
  rw [h7] at hn
  rwa [ho] at hn

/-- When the caller of `wait_set_wait` finds no source removed, its notification
sources are on distinct slots of the pool. -/
theorem sources_live (hw : s.WellFormed) (hs : Settled s) {p : Party} (hp : s.PartyRuns p)
    (hl : ∀ i < WAIT_SET_SOURCES, ∀ r, s.registrationAt p.thread.slot.toNat i = some r →
      s.sourceRemoved p r.source = false) :
    (s.sourceSlots p.thread.slot.toNat).Nodup ∧
      ∀ i ∈ s.sourceSlots p.thread.slot.toNat, i < s.notifications.length := by
  have key : ∀ i < WAIT_SET_SOURCES, ∀ r, s.registrationAt p.thread.slot.toNat i = some r →
      r.source.kind = .notification →
        s.resolveNotification r.source.object = .ok r.source.object.slot.toNat :=
    fun i hi r h hk => source_live hw hs hp hi h hk (hl i hi r h)
  have hlt := (resolveThread_ok (isOk_resolveThread.1 hp.1)).2.1
  constructor
  · have hd : ((s.positionsWith p.thread.slot.toNat (·.kind == .notification)).filterMap fun i =>
        (s.registrationAt p.thread.slot.toNat i).map (·.source.object)).Nodup :=
      (hs.2.2.2.2.2.1 _ hlt).1.sublist (List.filter_sublist.filterMap _)
    have hm : s.sourceSlots p.thread.slot.toNat =
        ((s.positionsWith p.thread.slot.toNat (·.kind == .notification)).filterMap fun i =>
          (s.registrationAt p.thread.slot.toNat i).map (·.source.object)).map (·.slot.toNat) := by
      rw [List.map_filterMap]
      refine congrArg (List.filterMap · _) (funext fun i => ?_)
      cases s.registrationAt p.thread.slot.toNat i <;> rfl
    have hres : ∀ x ∈ (s.positionsWith p.thread.slot.toNat (·.kind == .notification)).filterMap
        (fun i => (s.registrationAt p.thread.slot.toNat i).map (·.source.object)),
        s.resolveNotification x = .ok x.slot.toNat := fun x hx => by
      obtain ⟨i, hi, hx⟩ := List.mem_filterMap.1 hx
      obtain ⟨hi, r, hr, hk⟩ := mem_positionsWith.1 hi
      rw [hr, Option.map_some, Option.some.injEq] at hx
      subst hx
      exact key i hi r hr (by simpa using hk)
    rw [hm]
    exact List.pairwise_map.2 (hd.imp_of_mem fun ha hb hab he =>
      hab (resolveNotification_inj (hres _ ha) (he ▸ hres _ hb)))
  · intro i hi
    obtain ⟨x, r, hx, hr, hn⟩ := mem_sourceSlots.1 hi
    obtain ⟨hk, rfl⟩ := names_iff.1 hn
    rw [hw.2.1]
    exact (resolveNotification_ok (key x hx r hr hk)).2

end Sources

/-! ## The entries -/

section Entries

variable {x : ObjectRef} {p : Party} {d now : UInt64} (hw : s.WellFormed) (hs : Settled s)
include hw hs

/-- The end of a wait after the bits of a signal writes within the notification
slot and the keys that the end has before them. -/
theorem sameOutside_signalEnd (i : Nat) (bits : UInt64) (t : Nat) (r : Option Results) :
    State.SameOutside (.notification i :: s.endKeys t) s
      ((s.addBits i bits).endWait t r none []) := by
  have hb : SameButWords s (s.addBits i bits) := sameButWords_modify s i fun _ => ⟨rfl, rfl⟩
  have h := sameOutside_endWait (hb.wellFormed hw) (settled_of_words hb hs) t r none []
  rw [endKeys_of_words hb] at h
  exact sameOutside_trans (sameOutside_modifyNotification s _ (List.mem_cons_self ..))
    (sameOutside_mono (fun _ => List.mem_cons_of_mem _) h)

/-- `signal` writes within its keys. -/
theorem signal_within {target : SignalTarget} {bits : UInt64} {r : Option ObjectRef}
    (h : s.signal target bits = .ok (s', r)) :
    State.SameOutside (s.signalKeys target bits) s s' := by
  obtain ⟨i, hi, -, -, hp⟩ := signal_ok h
  simp only [State.signalKeys, h, hi]
  rcases hp with ⟨u, hu, rfl, -⟩ | ⟨u, hd, hu, rfl, -⟩ | ⟨-, -, rfl, -⟩
  · rw [show s.winner i = some u by simp [State.winner, hu]]
    exact sameOutside_trans (sameOutside_signalEnd hw hs i bits u _)
      (sameOutside_modifyNotification _ _ (List.mem_cons_self ..))
  · rw [show s.winner i = some u by simp [State.winner, hd, hu]]
    exact sameOutside_signalEnd hw hs i bits u _
  · exact sameOutside_modifyNotification s _ (List.mem_cons_self ..)

omit hs in
/-- The slot of a thread that runs is one of the thread slots. -/
theorem partyRuns_lt (hr : s.PartyRuns p) : p.thread.slot.toNat < s.threads.length :=
  hw.2.2.1 ▸ (resolveThread_ok (isOk_resolveThread.1 hr.1)).2.1

/-- `wait` writes within its keys. -/
theorem wait_within {hd : UInt64} {r : WaitReturn} (hr : s.PartyRuns p)
    (h : s.wait p hd d now = .ok (s', r)) :
    State.SameOutside (s.waitKeys p hd d now) s s' := by
  obtain ⟨f, hf, -, hi, hp⟩ := wait_ok h
  have hlt := partyRuns_lt hw hr
  rw [← hw.2.1] at hi
  rcases hp with ⟨-, rfl, -⟩ | ⟨hp, -, rfl, rfl⟩ | ⟨-, -, -, rfl, rfl⟩
  · exact sameOutside_refl _ _
  · have hk : s.waitKeys p hd d now = [.notification f.object.slot.toNat] := by
      simp [State.waitKeys, h, hf, hp]
    rw [hk]
    exact sameOutside_modifyNotification s _ (List.mem_singleton_self _)
  · have hk : s.waitKeys p hd d now =
        s.blockWaitKeys p.thread.slot.toNat f.object.slot.toNat d := by
      simp [State.waitKeys, h, hf]
    rw [hk]
    exact sameOutside_blockWait hw hs f d hlt hr.2.1 hi

/-- `sleep` writes within its keys. -/
theorem sleep_within {r : WaitReturn} (hr : s.PartyRuns p) (h : s.sleep p d now = .ok (s', r)) :
    State.SameOutside (s.sleepKeys p d now) s s' := by
  have hlt := partyRuns_lt hw hr
  rcases sleep_ok h with ⟨-, rfl, -⟩ | ⟨-, -, rfl, rfl⟩
  · exact sameOutside_refl _ _
  · simp only [State.sleepKeys, h]
    exact (startWait_effect [] d hw hs hlt hr.2.1 (by simp)
      fun q hq => by cases q <;> simp [Joins] at hq).2.2.2

/-- `wait_set_wait` writes within its keys. -/
theorem waitSetWait_within {queued : List Bool} {r : WaitReturn} (hr : s.PartyRuns p)
    (h : s.waitSetWait p d queued now = .ok (s', r)) :
    State.SameOutside (s.waitSetWaitKeys p d queued now) s s' := by
  have hlt := partyRuns_lt hw hr
  rcases (waitSetWait_ok h).2 with ⟨-, rfl, -⟩ | ⟨-, -, rfl, rfl⟩ | ⟨-, -, hl, -, rfl, rfl⟩
  · exact sameOutside_refl _ _
  · simp only [State.waitSetWaitKeys, h]
    split
    · rename_i he
      rw [List.isEmpty_iff.1 he]
      exact sameOutside_refl _ _
    · exact sameOutside_clearPositions _ (List.mem_singleton_self _) _
  · obtain ⟨h1, h2⟩ := sources_live hw hs hr fun i hi r h => (hl i hi r h).1
    simp only [State.waitSetWaitKeys, h]
    exact sameOutside_blockSources hw hs d hlt hr.2.1 h1 h2

/-- `begin` writes within its keys. -/
theorem begin_within {k : IpcWait} {ep : ObjectRef} {e : EntryRef} {y : Option EntryRef}
    (h : s.begin x k ep e y d now = .ok s') :
    State.SameOutside (s.beginKeys x k ep e y d now) s s' := by
  obtain ⟨hx, hk, -, -, -, rfl⟩ := begin_ok h
  simp only [State.beginKeys, h]
  exact (startWait_effect _ d hw hs (hw.2.2.1 ▸ (resolveThread_ok hx).2.1) hk
    (by cases k <;> simp [IpcWait.kind])
    fun q hq => by cases k <;> cases q <;> simp [Joins, IpcWait.kind] at hq).2.2.2

/-- `complete` writes within its keys. -/
theorem complete_within {g : UInt64} {o : Outcome} {r : Option ObjectRef}
    (h : s.complete x g o = .ok (s', r)) : State.SameOutside (s.completeKeys x g) s s' := by
  obtain ⟨hx, ⟨hp, rfl, -⟩ | ⟨-, rfl, -⟩⟩ := complete_ok h
  · simp only [State.completeKeys, hx, hp, ↓reduceIte]
    exact sameOutside_endWait hw hs _ _ _ _
  · exact sameOutside_refl _ _

/-- `source_ready` writes within its keys. -/
theorem sourceReady_within {ep : ObjectRef} {r : Option ObjectRef}
    (h : s.sourceReady ep x = .ok (s', r)) : State.SameOutside (s.sourceReadyKeys ep x) s s' := by
  obtain ⟨hx, ⟨j, hj, rfl, -⟩ | ⟨-, rfl, -⟩⟩ := sourceReady_ok h
  · simp only [State.sourceReadyKeys, hx, hj, Option.isSome_some, ↓reduceIte]
    exact sameOutside_endWait hw hs _ _ _ _
  · exact sameOutside_refl _ _

/-- `drain` writes within its keys. -/
theorem drain_within {target : DrainTarget} {r : Option ObjectRef}
    (h : s.drain target = .ok (s', r)) : State.SameOutside (s.drainKeys target) s s' := by
  rcases drain_ok h with ⟨u, j, hd, rfl, -⟩ | ⟨u, hd, rfl, -⟩ | ⟨-, rfl, -⟩
  · simp only [State.drainKeys, hd]
    exact sameOutside_endWait hw hs _ _ _ _
  · simp only [State.drainKeys, hd]
    exact sameOutside_endWait hw hs _ _ _ _
  · exact sameOutside_refl _ _

/-- `cancel` writes within its keys. -/
theorem cancel_within (h : s.cancel x = .ok s') : State.SameOutside (s.cancelKeys x) s s' := by
  obtain ⟨hx, ⟨hk, rfl⟩ | ⟨hk, hp, rfl⟩ | ⟨-, rfl⟩⟩ := cancel_ok h
  · rcases hk with hk | hk | hk <;> simp only [State.cancelKeys, hx, hk] <;>
      exact sameOutside_endWait hw hs _ _ _ _
  · simp only [State.cancelKeys, hx, hk, Option.isSome_iff_ne_none.2 hp, ↓reduceIte]
    exact sameOutside_modifyWait s _ (List.mem_singleton_self _)
  · exact sameOutside_refl _ _

end Entries

/-- Each write entry leaves every item outside the keys of its write set as it
was. -/
theorem writesWithinKeys : Krepi.SpecProperties.Waits.WritesWithinKeys := by
  refine ⟨fun s s' target bits r hw hh h => signal_within hw (holds_iff.1 hh).1 h,
    fun s s' p hd d now r hw hh hr h => wait_within hw (holds_iff.1 hh).1 hr h,
    fun s s' p d now r hw hh hr h => sleep_within hw (holds_iff.1 hh).1 hr h,
    fun s s' p i x _ _ h => ?_, fun s s' p i _ _ h => ?_,
    fun s s' p d queued now r hw hh hr h => waitSetWait_within hw (holds_iff.1 hh).1 hr h,
    fun s s' t k ep e x d now hw hh h => begin_within hw (holds_iff.1 hh).1 h,
    fun s s' t _ _ h => ?_,
    fun s s' t g o r hw hh h => complete_within hw (holds_iff.1 hh).1 h,
    fun s s' ep b r hw hh h => sourceReady_within hw (holds_iff.1 hh).1 h,
    fun s s' target r hw hh h => drain_within hw (holds_iff.1 hh).1 h,
    fun s s' t e r _ _ h => ?_,
    fun s s' t hw hh h => cancel_within hw (holds_iff.1 hh).1 h⟩
  · obtain ⟨-, -, -, rfl⟩ := waitSetAdd_ok h
    simp only [State.waitSetAddKeys, h, isOk, ↓reduceIte]
    exact sameOutside_modifyThread s (List.mem_singleton_self _) fun _ => rfl
  · obtain ⟨-, -, rfl⟩ := waitSetRemove_ok h
    simp only [State.waitSetRemoveKeys, h, isOk, ↓reduceIte]
    exact sameOutside_modifyThread s (List.mem_singleton_self _) fun _ => rfl
  · obtain ⟨-, -, rfl⟩ := deliver_ok h
    simp only [State.deliverKeys, h]
    exact sameOutside_modifyWait s _ (List.mem_singleton_self _)
  · obtain ⟨-, ⟨-, rfl, rfl⟩ | ⟨-, rfl, -⟩⟩ := unpause_ok h
    · simp only [State.unpauseKeys, h]
      exact sameOutside_modifyWait s _ (List.mem_singleton_self _)
    · exact sameOutside_refl _ _

end Krepi.Proofs.Waits.WaitKeysLemmas
