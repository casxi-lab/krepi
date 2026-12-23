module

public import Krepi.SpecProperties.Waits.Properties
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Objects.TableLemmas
public import Krepi.Proofs.Waits.WaitQueueLemmas

/-!
# Waits: the beginning of a wait as one step

`BeginStep s s' t k src es d ws ds` is the whole effect of the beginning of a
wait of thread slot `t` that blocks: the kind `k`, the source `src`, the
entries `es` and the deadline `d` of its record, and the notification slots
`ws` and `ds` whose waiter queues and direct queues it joins. The state is
that in which the thread has begun the wait and joined no queue (`opened`) but
for the links and the ends of the queues; the thread is behind the waiters and
the direct waiters of its sources, and in the deadline table behind the waits
whose deadline is not later.

- The three beginnings of the specification are such steps: `startWait_step`,
  with `startWait_sleep` and `startWait_ipc` for `sleep` and `begin`,
  `blockWait_step`, and `blockSources_step`, whose sources are live and
  distinct when no lookup of them fails (`source_found`,
  `sourceSlots_nodup`).
- A step keeps the state well-formed and the functional invariants
  (`beginStep_wellFormed`, `beginStep_settled`, `beginStep_zero`,
  `beginStep_holds`).
- What the properties read of it: the wait of `t` alone begins and none ends
  (`beginStep_begun_iff`, `beginStep_not_ended`), its record
  (`beginStep_record`), what every other thread keeps (`beginStep_keeps`), what
  the step says of any thread (`beginStep_thread`), the order of the queues
  (`beginStep_queues`) and of the deadline table (`beginStep_expiryOrdered`).

`startWait_core` and `startWait_links` say of `startWait` on any state, without
an invariant, that it writes the record and the deadline table alone.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Waits.WaitBeginLemmas

open Krepi.Spec.Waits
open Krepi.Spec.Objects (ObjectRef)
open Krepi.Spec.Capabilities (EntryRef Found)
open Krepi.SpecProperties.Waits
open Krepi.Proofs.Waits.WaitStateLemmas Krepi.Proofs.Waits.WaitCoreLemmas
open Krepi.Proofs.Waits.WaitQueueLemmas

variable {s s' : State} {t x : Nat} {k : WaitKind} {src : Option ObjectRef} {es : List EntryRef}
  {d : UInt64} {ws ds : List Nat} {q : Queue}

/-- Two records that are equal but for their links have equal fields. -/
theorem bare_fields {v w : WaitRecord} (h : bare v = bare w) :
    v.kind = w.kind ∧ v.source = w.source ∧ v.entries = w.entries ∧
      v.generation = w.generation ∧ v.deadline = w.deadline ∧ v.form = w.form ∧
      v.pause = w.pause := by
  cases v; cases w
  simp only [bare, WaitRecord.mk.injEq, and_true] at h ⊢
  exact h

/-! ## The state in which a wait has begun and joined no queue -/

/-- The record that the beginning of a wait writes over the record `w`, before
the thread joins a queue. -/
def started (w : WaitRecord) (k : WaitKind) (src : Option ObjectRef) (es : List EntryRef)
    (d : UInt64) : WaitRecord :=
  { kind := k, source := src, entries := es, generation := w.generation + 1, deadline := d,
    form := k.form, pause := none, queue := .none, direct := .none, deadlines := .none }

/-- The state in which thread slot `t` has begun a wait and joined no
queue. -/
def opened (s : State) (t : Nat) (k : WaitKind) (src : Option ObjectRef) (es : List EntryRef)
    (d : UInt64) : State := s.modifyWait t (started · k src es d)

/-- The record of every thread when a wait has begun. -/
theorem waitAt_opened (s : State) (t : Nat) (k : WaitKind) (src : Option ObjectRef)
    (es : List EntryRef) (d : UInt64) (x : Nat) : (opened s t k src es d).waitAt x =
      if x = t ∧ t < s.threads.length then started (s.waitAt t) k src es d else s.waitAt x :=
  waitAt_modifyWait ..

/-- The record of the thread that has begun a wait. -/
theorem waitAt_opened_self (ht : t < s.threads.length) :
    (opened s t k src es d).waitAt t = started (s.waitAt t) k src es d := by
  rw [waitAt_opened, ite_eq_left ⟨rfl, ht⟩]

/-- The record of every other thread. -/
theorem waitAt_opened_ne (hx : x ≠ t) : (opened s t k src es d).waitAt x = s.waitAt x := by
  rw [waitAt_opened, ite_eq_right fun h => hx h.1]

/-- A wait that has begun keeps every registration. -/
theorem registrationAt_opened (x p : Nat) :
    (opened s t k src es d).registrationAt x p = s.registrationAt x p :=
  (modifyWait_reads ..).2.2.2 p

/-- A wait that has begun keeps the sources of every wait set. -/
theorem sourceSlots_opened (x : Nat) :
    (opened s t k src es d).sourceSlots x = s.sourceSlots x :=
  sourceSlots_congr fun p => by rw [registrationAt_opened]

/-- The queues of the thread that has begun a wait. -/
theorem queuesOf_opened (ht : t < s.threads.length) : (opened s t k src es d).queuesOf t =
    (match k with
      | .notification => [.waiters ((src.map (·.slot.toNat)).getD 0),
          .direct ((src.map (·.slot.toNat)).getD 0)]
      | .waitSet => (s.sourceSlots t).map .waiters
      | _ => []) ++ if k = .none ∨ d = 0 then [] else [.deadlines] := by
  simp only [State.queuesOf, waitAt_opened_self ht, started, sourceSlots_opened]
  by_cases hd : d = 0 <;> cases k <;> simp [hd]

/-- The queues of every other thread. -/
theorem queuesOf_opened_ne (hx : x ≠ t) :
    (opened s t k src es d).queuesOf x = s.queuesOf x :=
  queuesOf_congr (by rw [waitAt_opened_ne hx]) (by rw [waitAt_opened_ne hx])
    (by rw [waitAt_opened_ne hx]) fun p => by rw [registrationAt_opened]

/-- A wait that begins with at most two entries keeps the state
well-formed. -/
theorem wellFormed_opened (hw : s.WellFormed) (he : es.length ≤ 2) :
    (opened s t k src es d).WellFormed := by
  refine wellFormed_of hw.1 hw.2.1 ((modifyWait_frame s t _).2.2.2.2.trans hw.2.2.1)
    (fun i => notification_shape hw i) (fun x => ?_) hw.2.2.2.2.2
  change ((s.modifyWait t (started · k src es d)).threadAt x).shaped s.threadCapacity = true
  rw [threadAt_modifyWait]
  split
  · obtain ⟨-, -, -, -, h5, h6⟩ := thread_shape hw t
    exact shaped_iff.2 ⟨he, rfl, rfl, rfl, h5, h6⟩
  · exact shaped_threadAt hw x

/-- When a thread without a wait begins one, every queue is as it was, a chain
that does not hold it. -/
theorem chained_opened (hc : Chained s) (hk : (s.waitAt t).kind = .none)
    (hw : ∀ q ∈ (opened s t k src es d).queuesOf t, q.within s.notifications.length = true) :
    Chained (opened s t k src es d) ∧
      ∀ q, (opened s t k src es d).queue q = s.queue q ∧ t ∉ s.queue q := by
  have hn : ∀ q, t ∉ s.queue q := fun q hq => by
    have := hc.member q t hq
    rw [queuesOf_of_none hk] at this; cases this
  obtain ⟨h1, -, h3, h4, h5⟩ := modifyWait_frame s t (started · k src es d)
  obtain ⟨g1, g2⟩ := hc.of_absent hn h1 h5 h3 h4
    (fun x hx => threadAt_modifyThread_ne s _ hx) hw
  exact ⟨g1, fun q => ⟨g2 q, hn q⟩⟩

/-! ## The writes of the queues -/

/-- The order of the deadline table and its parts before and after a deadline
read the deadlines of its threads alone. -/
theorem table_congr (hq : s'.queue .deadlines = s.queue .deadlines)
    (hd : ∀ x ∈ s.queue .deadlines, (s'.waitAt x).deadline = (s.waitAt x).deadline) :
    (InOrder s → InOrder s') ∧ before s' d = before s d ∧ after s' d = after s d := by
  refine ⟨fun h => ?_, ?_, ?_⟩
  · unfold InOrder
    rw [hq]
    exact List.Pairwise.imp_of_mem (fun hx hy hxy => by rw [hd _ hx, hd _ hy]; exact hxy) h
  · unfold before
    rw [hq]
    exact List.filter_congr fun x hx => by rw [hd x hx]
  · unfold after
    rw [hq]
    exact List.filter_congr fun x hx => by rw [hd x hx]

/-- The deadline table after `joinDeadlines` of a thread that is not in it, for
a deadline or none, with every other queue as it was. -/
theorem joined (h : Chained s) (ho : InOrder s) (hq : d ≠ 0 → .deadlines ∈ s.queuesOf t)
    (ht : t ∉ s.queue .deadlines) :
    SameCore s (s.joinDeadlines t d) ∧ FreeLinks s (s.joinDeadlines t d) ∧
      Chained (s.joinDeadlines t d) ∧
      (s.joinDeadlines t d).queue .deadlines =
        (if d = 0 then s.queue .deadlines else before s d ++ t :: after s d) ∧
      ∀ q, q ≠ .deadlines → (s.joinDeadlines t d).queue q = s.queue q := by
  by_cases hd : d = 0
  · have e : s.joinDeadlines t d = s := by simp [State.joinDeadlines, hd]
    rw [e, ite_eq_left hd]
    exact ⟨.refl s, .refl s, h, rfl, fun _ _ => rfl⟩
  · have hj := h.joinDeadlines ho (hq hd) ht hd
    rw [ite_eq_right hd]
    exact ⟨hj.core, hj.free, hj.chained, hj.queue, hj.others⟩

/-- `append` of a thread to distinct queues of its own that it has not joined:
each of them with the thread behind it, and every other queue as it was. -/
theorem appends : ∀ (qs : List Queue) (s : State), s.WellFormed → Chained s → qs.Nodup →
    (∀ q ∈ qs, q ∈ s.queuesOf t ∧ t ∉ s.queue q) →
    (qs.foldl (fun s q => s.append q t) s).WellFormed ∧
      SameCore s (qs.foldl (fun s q => s.append q t) s) ∧
      FreeLinks s (qs.foldl (fun s q => s.append q t) s) ∧
      Chained (qs.foldl (fun s q => s.append q t) s) ∧
      ∀ q, (qs.foldl (fun s q => s.append q t) s).queue q =
        s.queue q ++ if q ∈ qs then [t] else []
  | [], s, hw, h, _, _ => ⟨hw, .refl s, .refl s, h, fun q => by simp⟩
  | q :: qs, s, hw, h, hn, hm => by
    obtain ⟨hq, hn⟩ := List.nodup_cons.1 hn
    have h0 := hm q (List.mem_cons_self ..)
    have h1 := h.append h0.1 h0.2
    have hne : ∀ r ∈ qs, r ≠ q := fun r hr e => hq (e ▸ hr)
    have ht : t < s.threadCapacity := h.threads ▸ lt_of_kind (kind_of_mem_queuesOf h0.1)
    obtain ⟨g0, g1, g2, g3, g4⟩ := appends qs _ (wellFormed_append hw q ht) h1.chained hn
      fun r hr => by
        rw [h1.others _ (hne r hr), h1.core.queuesOf]; exact hm r (List.mem_cons_of_mem _ hr)
    simp only [List.foldl_cons]
    refine ⟨g0, h1.core.trans g1, h1.free.trans h1.core g2, g3, fun r => ?_⟩
    rw [g4 r]
    by_cases e : r = q
    · subst e; rw [h1.queue]; simp [hq]
    · rw [h1.others r e]; simp [e]

/-! ## The step -/

/-- Whether the source, the entries and the deadline of a wait are those of its
kind: a notification and one entry, an endpoint and one or two entries, or
none of both, and for a sleep a deadline. -/
def Fits (k : WaitKind) (src : Option ObjectRef) (es : List EntryRef) (d : UInt64) : Prop :=
  match k with
  | .none => False
  | .notification => src.isSome = true ∧ es.length = 1
  | .call | .receive => src.isSome = true ∧ es ≠ [] ∧ es.length ≤ 2
  | .waitSet => src = none ∧ es = []
  | .sleep => src = none ∧ es = [] ∧ d ≠ 0

/-- A wait has a kind and at most two entries. -/
theorem fits_bounds (h : Fits k src es d) : k ≠ .none ∧ es.length ≤ 2 := by
  refine ⟨?_, ?_⟩ <;> cases k <;> simp_all [Fits]

/-- The beginning of a wait of thread slot `t` of the kind `k` with the source
`src`, the entries `es` and the deadline `d`, from `s` to `s'`: the thread had no
wait, no pause and no queue; the state is `opened` but for the links and the ends
of the queues; the record of `t` has the next generation and matches its kind;
and `t` has joined the waiter queues of the notification slots `ws`, the direct
queues of `ds`, whose words are 0, and for a deadline the deadline table. -/
structure BeginStep (s s' : State) (t : Nat) (k : WaitKind) (src : Option ObjectRef)
    (es : List EntryRef) (d : UInt64) (ws ds : List Nat) : Prop where
  wellFormed : s'.WellFormed
  lt : t < s.threads.length
  idle : (s.waitAt t).kind = .none
  unpaused : (s.waitAt t).pause = none
  absent : ∀ q, t ∉ s.queue q
  waits : k ≠ .none
  core : SameCore (opened s t k src es d) s'
  free : FreeLinks (opened s t k src es d) s'
  chained : Chained s'
  generation : (s'.waitAt t).generation.toNat = (s.waitAt t).generation.toNat + 1
  fits : s'.kindMatches t = true
  queues : s'.queuesOf t =
    ws.map .waiters ++ ds.map .direct ++ if d = 0 then [] else [.deadlines]
  distinct : k = .waitSet → (s.sourceSlots t).Nodup
  waiters : ∀ i, s'.queue (.waiters i) = s.queue (.waiters i) ++ if i ∈ ws then [t] else []
  direct : ∀ i, s'.queue (.direct i) = s.queue (.direct i) ++ if i ∈ ds then [t] else []
  deadlines : s'.queue .deadlines =
    if d = 0 then s.queue .deadlines else before s d ++ t :: after s d
  zero : ∀ i ∈ ds, (s.notificationAt i).word = 0

/-- The next generation, exactly, below the limit. -/
theorem succ_toNat {g : UInt64} (h : g.toNat ≠ GENERATION_LIMIT) :
    (g + 1).toNat = g.toNat + 1 := by
  have := g.toNat_lt
  unfold GENERATION_LIMIT at h
  rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl]
  omega

/-- The record of a live thread whose wait has begun matches its kind. -/
theorem kindMatches_of {w : WaitRecord} (hf : Fits k src es d)
    (hl : isOk (s'.resolveThread (s'.threadRef t)) = true)
    (h : bare (s'.waitAt t) = bare (started w k src es d))
    (hq : k ≠ .notification → (s'.waitAt t).queue = .none) : s'.kindMatches t = true := by
  obtain ⟨h1, h2, h3, -, h4, h5, -⟩ := bare_fields h
  unfold State.kindMatches
  simp only [h1, h2, h3, h4, h5, hl, started]
  cases k with
  | none => exact False.elim hf
  | notification =>
    obtain ⟨a, b⟩ : src.isSome = true ∧ es.length = 1 := hf
    simp [a, b]
  | call =>
    obtain ⟨a, b, -⟩ : src.isSome = true ∧ es ≠ [] ∧ es.length ≤ 2 := hf
    simp [a, b]
  | receive =>
    obtain ⟨a, b, -⟩ : src.isSome = true ∧ es ≠ [] ∧ es.length ≤ 2 := hf
    simp [a, b, hq (by simp)]
  | waitSet =>
    obtain ⟨a, b⟩ : src = none ∧ es = [] := hf
    simp [a, b, hq (by simp)]
  | sleep =>
    obtain ⟨a, b, c⟩ : src = none ∧ es = [] ∧ d ≠ 0 := hf
    simp [a, b, c, hq (by simp)]

/-- A live thread without a wait and a pause, below the generation limit, begins
a wait whose queues are given, on live notifications, with `startWait` and one
`append` to each queue. -/
theorem beginStep_of_appends (hw : s.WellFormed) (hs : Settled s) {r : ObjectRef}
    (hl : s.resolveThread r = .ok t) (hk : (s.waitAt t).kind = .none)
    (hp : (s.waitAt t).pause = none) (hg : (s.waitAt t).generation.toNat ≠ GENERATION_LIMIT)
    (hf : Fits k src es d) (hd : k = .waitSet → (s.sourceSlots t).Nodup)
    (hq : (opened s t k src es d).queuesOf t =
      ws.map .waiters ++ ds.map .direct ++ if d = 0 then [] else [.deadlines])
    (hi : ∀ i, i ∈ ws ∨ i ∈ ds → i < s.table.capacity .notification)
    (hz : ∀ i ∈ ds, (s.notificationAt i).word = 0)
    (e : s' = (ws.map Queue.waiters ++ ds.map Queue.direct).foldl (fun s q => s.append q t)
      (s.startWait t k src es d)) : BeginStep s s' t k src es d ws ds := by
  obtain ⟨-, ht, hr⟩ := resolveThread_ok hl
  have ht' : t < s.threads.length := hw.2.2.1 ▸ ht
  obtain ⟨hkn, he⟩ := fits_bounds hf
  have hwf : (opened s t k src es d).WellFormed := wellFormed_opened hw he
  obtain ⟨g1, g2⟩ := chained_opened (chained_of_settled hw hs) hk (k := k) (src := src) (es := es)
    (d := d) fun q hq' => by
      rw [hq] at hq'
      simp only [List.mem_append, List.mem_map] at hq'
      rcases hq' with (⟨i, h, rfl⟩ | ⟨i, h, rfl⟩) | hq'
      · simpa [Queue.within, hw.2.1] using hi i (.inl h)
      · simpa [Queue.within, hw.2.1] using hi i (.inr h)
      · split at hq'
        · cases hq'
        · rw [List.mem_singleton.1 hq']; rfl
  have hne : ∀ q, ∀ x ∈ s.queue q, x ≠ t := fun q x hx h => (g2 q).2 (h ▸ hx)
  obtain ⟨t1, t2, t3⟩ := table_congr (d := d) (g2 .deadlines).1 fun x hx => by
    rw [waitAt_opened_ne (hne _ x hx)]
  obtain ⟨j1, j2, j3, j4, j5⟩ := joined (d := d) (t := t) g1 (t1 hs.2.2.1.2.1)
    (fun h => by rw [hq, ite_eq_right h]; simp) (by rw [(g2 _).1]; exact (g2 _).2)
  have hnod : (ws.map Queue.waiters ++ ds.map Queue.direct).Nodup := by
    have := queuesOf_nodup (s := opened s t k src es d) (t := t) fun h => by
      rw [sourceSlots_opened]
      exact hd (by rw [waitAt_opened_self ht'] at h; exact h)
    rw [hq] at this
    exact (List.nodup_append.1 this).1
  have hnd : Queue.deadlines ∉ ws.map Queue.waiters ++ ds.map Queue.direct := by simp
  have hns : ∀ q ∈ ws.map Queue.waiters ++ ds.map Queue.direct, q ≠ .deadlines :=
    fun q h1 h2 => hnd (h2 ▸ h1)
  obtain ⟨a0, a1, a2, a3, a4⟩ := appends (t := t) _ _ (wellFormed_joinDeadlines hwf ht d) j3 hnod
    fun q h => by
      rw [j1.queuesOf, hq, j5 q (hns q h), (g2 q).1]
      exact ⟨List.mem_append_left _ h, (g2 q).2⟩
  have e' : s' = (ws.map Queue.waiters ++ ds.map Queue.direct).foldl
    (fun s q => s.append q t) ((opened s t k src es d).joinDeadlines t d) := e
  rw [← e'] at a0 a1 a2 a3 a4
  have hc := j1.trans a1
  have hfr := FreeLinks.trans j1 j2 a2
  have hrec := hc.record t
  rw [waitAt_opened_self ht'] at hrec
  refine ⟨a0, ht', hk, hp, fun q => (g2 q).2, hkn, hc, hfr, a3, ?_, ?_, ?_, hd, fun i => ?_,
    fun i => ?_, ?_, hz⟩
  · rw [hc.generation, waitAt_opened_self ht']
    exact succ_toNat hg
  · refine kindMatches_of hf ?_ hrec fun h => ?_
    · rw [hc.resolveThread, hc.threadRef]
      change isOk (s.resolveThread (s.threadRef t)) = true
      simp only [hr, hl, isOk]
    · rw [hfr.queue t (by rw [waitAt_opened_self ht']; exact h), waitAt_opened_self ht']; rfl
  · rw [hc.queuesOf, hq]
  · rw [a4, j5 _ (by simp), (g2 _).1]; simp
  · rw [a4, j5 _ (by simp), (g2 _).1]; simp
  · rw [a4, ite_eq_right hnd, List.append_nil, j4, (g2 _).1, t2, t3]

/-! ## The beginnings of the specification -/

/-- `startWait` of a wait on no notification and on no wait set is a step that
joins the deadline table alone. -/
theorem startWait_step (hw : s.WellFormed) (hs : Settled s) {r : ObjectRef}
    (hl : s.resolveThread r = .ok t) (hk : (s.waitAt t).kind = .none)
    (hp : (s.waitAt t).pause = none) (hg : (s.waitAt t).generation.toNat ≠ GENERATION_LIMIT)
    (hf : Fits k src es d) (h1 : k ≠ .notification) (h2 : k ≠ .waitSet) :
    BeginStep s (s.startWait t k src es d) t k src es d [] [] := by
  refine beginStep_of_appends hw hs hl hk hp hg hf (fun h => absurd h h2) ?_ (by simp) (by simp) rfl
  rw [queuesOf_opened (hw.2.2.1 ▸ (resolveThread_ok hl).2.1)]
  have hkn := (fits_bounds hf).1
  cases k <;> first | contradiction | simp

/-- The beginning of a sleep. -/
theorem startWait_sleep (hw : s.WellFormed) (hs : Settled s) {r : ObjectRef}
    (hl : s.resolveThread r = .ok t) (hk : (s.waitAt t).kind = .none)
    (hp : (s.waitAt t).pause = none) (hg : (s.waitAt t).generation.toNat ≠ GENERATION_LIMIT)
    (hd : d ≠ 0) : BeginStep s (s.startWait t .sleep none [] d) t .sleep none [] d [] [] :=
  startWait_step hw hs hl hk hp hg ⟨rfl, rfl, hd⟩ (by simp) (by simp)

/-- The beginning of a wait of the IPC component, by `begin`: with its endpoint,
the entry of its capability and, for a transfer, the source of it. -/
theorem startWait_ipc (hw : s.WellFormed) (hs : Settled s) {r : ObjectRef}
    (hl : s.resolveThread r = .ok t) (hk : (s.waitAt t).kind = .none)
    (hp : (s.waitAt t).pause = none) (hg : (s.waitAt t).generation.toNat ≠ GENERATION_LIMIT)
    (c : IpcWait) (ep : ObjectRef) (e : EntryRef) (y : Option EntryRef) (d : UInt64) :
    BeginStep s (s.startWait t c.kind (some ep) (e :: y.toList) d) t c.kind (some ep)
      (e :: y.toList) d [] [] :=
  startWait_step hw hs hl hk hp hg
    (by cases c <;> exact ⟨rfl, List.cons_ne_nil _ _, by cases y <;> simp⟩)
    (by cases c <;> simp [IpcWait.kind]) (by cases c <;> simp [IpcWait.kind])

/-- `blockWait` on the notification that a lookup gives, at the word 0, is a step
that joins both queues of the notification. -/
theorem blockWait_step (hw : s.WellFormed) (hs : Settled s) {r : ObjectRef}
    (hl : s.resolveThread r = .ok t) (hk : (s.waitAt t).kind = .none)
    (hp : (s.waitAt t).pause = none) (hg : (s.waitAt t).generation.toNat ≠ GENERATION_LIMIT)
    {c : ObjectRef} {h : UInt64} {f : Found} (hf : s.caps.lookupFor c h .wait = .ok f)
    (hz : (s.notificationAt f.object.slot.toNat).word = 0) (d : UInt64) :
    BeginStep s (s.blockWait t f d) t .notification (some f.object) [f.entry] d
      [f.object.slot.toNat] [f.object.slot.toNat] := by
  have hi := (lookupFor_notification hf rfl).2
  refine beginStep_of_appends hw hs hl hk hp hg ⟨rfl, rfl⟩ (by simp) ?_ (by simpa using hi)
    (by simpa using hz) rfl
  rw [queuesOf_opened (hw.2.2.1 ▸ (resolveThread_ok hl).2.1)]
  simp

/-- The handle of an entry names its slot and its generation. -/
private theorem handleOf_parts {e : EntryRef}
    (h : e.generation.toNat ≤ Krepi.Spec.Capabilities.TABLE_GENERATION_MAX) :
    Krepi.Spec.Capabilities.Handle.slot (handleOf e) = e.slot.toNat ∧
      Krepi.Spec.Capabilities.Handle.generation (handleOf e) = e.generation.toNat := by
  have hs := e.slot.toNat_lt
  unfold Krepi.Spec.Capabilities.TABLE_GENERATION_MAX at h
  have hn : (handleOf e).toNat = e.generation.toNat * 2 ^ 16 + e.slot.toNat := by
    unfold handleOf Krepi.Spec.Capabilities.Handle.make Krepi.Spec.Capabilities.HANDLE_SLOTS
    rw [UInt64.toNat_ofNat_of_lt']
    show _ < 2 ^ 64
    omega
  unfold Krepi.Spec.Capabilities.Handle.slot Krepi.Spec.Capabilities.Handle.generation
    Krepi.Spec.Capabilities.HANDLE_SLOTS
  rw [hn]
  omega

/-- A registration of a running thread whose lookup does not fail is found by
the lookup of its entry, with its object. -/
theorem source_found (hw : s.WellFormed) (hs : Settled s) {p : Party} (hr : s.PartyRuns p)
    {j : Nat} {r : Registration} (hj : j < WAIT_SET_SOURCES)
    (hx : s.registrationAt p.thread.slot.toNat j = some r)
    (hn : s.sourceRemoved p r.source = false) :
    ∃ f, s.caps.lookupFor p.process (handleOf r.source.entry) r.source.kind.use = .ok f ∧
      f.object = r.source.object := by
  have hf : ∃ f, s.caps.lookupFor p.process (handleOf r.source.entry) r.source.kind.use =
      .ok f := by
    unfold State.sourceRemoved at hn
    cases h : s.caps.lookupFor p.process (handleOf r.source.entry) r.source.kind.use with
    | ok f => exact ⟨f, rfl⟩
    | error e => simp [h, isOk] at hn
  obtain ⟨f, hf⟩ := hf
  refine ⟨f, hf, ?_⟩
  obtain ⟨e, h1, h2, h3, h4, -, -, h7⟩ := lookupFor_ok hf
  have hsh := (thread_shape hw _).2.2.2.2.2 j r hx
  simp only [Registration.shaped, Bool.and_eq_true, decide_eq_true_eq] at hsh
  obtain ⟨g1, g2⟩ := handleOf_parts hsh.2
  have hpr := hr.2.2.2 j hj
  rw [hx] at hpr
  simp only [Option.all_some, Bool.and_eq_true, beq_iff_eq] at hpr
  have hreg := hs.2.2.2.1 _ (resolveThread_ok (isOk_resolveThread.1 hr.1)).2.1 j hj
  rw [hx] at hreg
  simp only [Option.all_some, Bool.and_eq_true] at hreg
  have hnm := hreg.2
  unfold State.sourceNamed Krepi.Spec.Capabilities.State.deref? at hnm
  rw [hpr.1, ← g1, h1] at hnm
  have hge : e.generation = r.source.entry.generation := UInt64.toNat_inj.1 (h4.trans g2)
  simp only [Option.all_some, Krepi.Spec.Capabilities.Entry.filled, h3, h2, hpr.2, hge,
    beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    beq_iff_eq] at hnm
  rw [h7]
  exact hnm.2

/-- Two references of live notifications in the same slot are the same. -/
private theorem resolveNotification_inj {a b : ObjectRef} {i j : Nat}
    (ha : s.resolveNotification a = .ok i) (hb : s.resolveNotification b = .ok j)
    (h : a.slot.toNat = b.slot.toNat) : a = b := by
  have key : ∀ {r : ObjectRef} {i : Nat}, s.resolveNotification r = .ok i →
      ∃ sl, s.table.slot? .notification r.slot.toNat = some sl ∧
        s.table.numberNat .notification = r.pool.toNat ∧ sl.generation = r.generation := by
    intro r i hr
    unfold State.resolveNotification at hr
    split at hr
    · rename_i sl hsl
      obtain ⟨p, hp, hn, hs, hl⟩ := Krepi.Proofs.Objects.resolve_ok hsl
      simp only [Krepi.Spec.Objects.Kind.pool?, Option.some.injEq] at hp
      subst hp
      simp only [Krepi.Spec.Objects.Slot.liveAt, Bool.and_eq_true, beq_iff_eq] at hl
      exact ⟨sl, hs, hn, hl.2⟩
    · cases hr
  obtain ⟨x, a1, a2, a3⟩ := key ha
  obtain ⟨y, b1, b2, b3⟩ := key hb
  rw [h, b1, Option.some.injEq] at a1
  subst a1
  have e1 := UInt64.toNat_inj.1 (a2.symm.trans b2)
  have e2 := UInt32.toNat_inj.1 h
  have e3 := a3.symm.trans b3
  cases a; cases b
  simp only at e1 e2 e3
  subst e1 e2 e3
  rfl

/-- The notification slots of a wait set whose sources are of distinct objects
and whose notifications are live are distinct. -/
theorem sourceSlots_nodup
    (h : ∀ j < WAIT_SET_SOURCES, ∀ r, s.registrationAt t j = some r →
      r.source.kind = .notification →
        s.resolveNotification r.source.object = .ok r.source.object.slot.toNat)
    (hd : (positions.filterMap fun p => (s.registrationAt t p).map (·.source.object)).Nodup) :
    (s.sourceSlots t).Nodup := by
  unfold State.sourceSlots List.Nodup
  rw [List.pairwise_filterMap]
  refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab i hi j hj hij => ?_)
    (positionsWith_pairwise s t _)
  obtain ⟨ha1, r, hra, hka⟩ := mem_positionsWith.1 ha
  obtain ⟨hb1, u, hub, hkb⟩ := mem_positionsWith.1 hb
  rw [hra, Option.map_some, Option.some.injEq] at hi
  rw [hub, Option.map_some, Option.some.injEq] at hj
  have ho := resolveNotification_inj (h a ha1 r hra (by simpa using hka))
    (h b hb1 u hub (by simpa using hkb)) (hi.trans (hij.trans hj.symm))
  have : a = b := eq_of_nodup_filterMap (c := r.source.object) hd (mem_positions.2 ha1)
    (mem_positions.2 hb1) (by rw [hra, Option.map_some]) (by rw [hub, Option.map_some, ho])
  omega

/-- `blockSources` of a running thread, no source of whose wait set is removed,
is a step that joins the waiter queue of each notification source. -/
theorem blockSources_step (hw : s.WellFormed) (hs : Settled s) {p : Party} (hr : s.PartyRuns p)
    (hg : (s.waitAt p.thread.slot.toNat).generation.toNat ≠ GENERATION_LIMIT)
    (hn : ∀ j < WAIT_SET_SOURCES, ∀ r, s.registrationAt p.thread.slot.toNat j = some r →
      s.sourceRemoved p r.source = false) (d : UInt64) :
    BeginStep s (s.blockSources p.thread.slot.toNat d) p.thread.slot.toNat .waitSet none [] d
      (s.sourceSlots p.thread.slot.toNat) [] := by
  have hl := isOk_resolveThread.1 hr.1
  have ht := (resolveThread_ok hl).2.1
  have hlive : ∀ j < WAIT_SET_SOURCES, ∀ r, s.registrationAt p.thread.slot.toNat j = some r →
      r.source.kind = .notification →
        s.resolveNotification r.source.object = .ok r.source.object.slot.toNat ∧
          r.source.object.slot.toNat < s.table.capacity .notification := fun j hj r hx hk => by
    obtain ⟨f, hf, ho⟩ := source_found hw hs hr hj hx (hn j hj r hx)
    rw [← ho]
    exact lookupFor_notification hf (by rw [hk]; rfl)
  refine beginStep_of_appends hw hs hl hr.2.1 hr.2.2.1 hg ⟨rfl, rfl⟩ (fun _ =>
    sourceSlots_nodup (fun j hj r hx hk => (hlive j hj r hx hk).1) (hs.2.2.2.2.2.1 _ ht).1) ?_
    (fun i hi => ?_) (by simp) (by simp [State.blockSources, List.foldl_map])
  · rw [queuesOf_opened (hw.2.2.1 ▸ ht)]
    simp
  · obtain ⟨j, r, hj, hx, hk⟩ := mem_sourceSlots.1 (hi.resolve_right List.not_mem_nil)
    rw [names_iff] at hk
    exact hk.2 ▸ (hlive j hj r hx hk.1).2

/-! ## The reads after a step -/

/-- The capabilities state is as it was. -/
theorem BeginStep.caps (h : BeginStep s s' t k src es d ws ds) : s'.caps = s.caps := h.core.caps

/-- The bounds of the EL0 window are as they were. -/
theorem BeginStep.bounds (h : BeginStep s s' t k src es d ws ds) : s'.bounds = s.bounds :=
  h.core.bounds

/-- The number of the notification slots is as it was. -/
theorem BeginStep.notifications (h : BeginStep s s' t k src es d ws ds) :
    s'.notifications.length = s.notifications.length := h.core.notifications

/-- The number of the thread slots is as it was. -/
theorem BeginStep.threads (h : BeginStep s s' t k src es d ws ds) :
    s'.threads.length = s.threads.length :=
  h.core.threads.trans (modifyWait_frame s t (started · k src es d)).2.2.2.2

/-- The thread capacity is as it was. -/
theorem BeginStep.capacity (h : BeginStep s s' t k src es d ws ds) :
    s'.threadCapacity = s.threadCapacity := h.core.threadCapacity

/-- Every word is as it was. -/
theorem BeginStep.word (h : BeginStep s s' t k src es d ws ds) (i : Nat) :
    (s'.notificationAt i).word = (s.notificationAt i).word := h.core.word i

/-- The sources of every registration are as they were. -/
theorem BeginStep.sources (h : BeginStep s s' t k src es d ws ds) (x p : Nat) :
    (s'.registrationAt x p).map (·.source) = (s.registrationAt x p).map (·.source) :=
  (h.core.sources x p).trans (by rw [registrationAt_opened])

/-- The saved context of every thread is as it was. -/
theorem BeginStep.context (h : BeginStep s s' t k src es d ws ds) (x : Nat) :
    (s'.threadAt x).context = (s.threadAt x).context :=
  (h.core.context x).trans (modifyWait_reads ..).2.1

/-- The results of every thread are as they were. -/
theorem BeginStep.results (h : BeginStep s s' t k src es d ws ds) (x : Nat) :
    (s'.threadAt x).results = (s.threadAt x).results :=
  (h.core.results x).trans (modifyWait_reads ..).2.2.1

/-- The record of the thread that begins the wait, but for its links. -/
theorem BeginStep.self (h : BeginStep s s' t k src es d ws ds) :
    bare (s'.waitAt t) = bare (started (s.waitAt t) k src es d) :=
  (h.core.record t).trans (by rw [waitAt_opened_self h.lt])

/-- The record of every other thread is as it was, but for its links. -/
theorem BeginStep.other (h : BeginStep s s' t k src es d ws ds) (hx : x ≠ t) :
    bare (s'.waitAt x) = bare (s.waitAt x) :=
  (h.core.record x).trans (by rw [waitAt_opened_ne hx])

/-- The kind of the wait that begins. -/
theorem BeginStep.kind (h : BeginStep s s' t k src es d ws ds) : (s'.waitAt t).kind = k :=
  (bare_fields h.self).1

/-- The kind of every other wait is as it was. -/
theorem BeginStep.kind_ne (h : BeginStep s s' t k src es d ws ds) (hx : x ≠ t) :
    (s'.waitAt x).kind = (s.waitAt x).kind :=
  (bare_fields (h.other hx)).1

/-- The deadline of every other thread is as it was. -/
theorem BeginStep.deadline_ne (h : BeginStep s s' t k src es d ws ds) (hx : x ≠ t) :
    (s'.waitAt x).deadline = (s.waitAt x).deadline :=
  (bare_fields (h.other hx)).2.2.2.2.1

/-- The queues of every other thread are as they were. -/
theorem BeginStep.queuesOf_ne (h : BeginStep s s' t k src es d ws ds) (hx : x ≠ t) :
    s'.queuesOf x = s.queuesOf x := by
  rw [h.core.queuesOf, queuesOf_opened_ne hx]

/-- The `queue` and the `direct` links of a thread that waits on no
notification: those of every other thread are as they were, and those of the
thread that begins the wait are none. -/
theorem BeginStep.record_links (h : BeginStep s s' t k src es d ws ds) (x : Nat)
    (hk : (s'.waitAt x).kind ≠ .notification) :
    (s'.waitAt x).queue = (if x = t then .none else (s.waitAt x).queue) ∧
      (s'.waitAt x).direct = if x = t then .none else (s.waitAt x).direct := by
  have hk' : ((opened s t k src es d).waitAt x).kind ≠ .notification := by
    rwa [← h.core.kind x]
  rw [h.free.queue x hk', h.free.direct x hk', waitAt_opened]
  by_cases e : x = t
  · simp [e, h.lt, started]
  · simp [e]

/-- The `deadlines` links of a thread outside the deadline table: as they were,
and none for the thread that begins the wait. -/
theorem BeginStep.deadline_links (h : BeginStep s s' t k src es d ws ds) (x : Nat)
    (hk : .deadlines ∉ s'.queuesOf x) :
    (s'.waitAt x).deadlines = if x = t then .none else (s.waitAt x).deadlines := by
  rw [h.free.deadlines x (by rwa [← h.core.queuesOf x])]
  split
  · rename_i e; rw [e, waitAt_opened_self h.lt]; rfl
  · rename_i e; rw [waitAt_opened_ne e]

/-- A registration is as it was, with its links, but for a notification source of
a thread that waits on its wait set. -/
theorem BeginStep.registration (h : BeginStep s s' t k src es d ws ds) (x p : Nat)
    (hk : (s'.waitAt x).kind = .waitSet → ∀ r, s.registrationAt x p = some r →
      r.source.kind ≠ .notification) : s'.registrationAt x p = s.registrationAt x p := by
  rw [h.free.registrations x p (by rwa [← h.core.kind x, registrationAt_opened]),
    registrationAt_opened]

/-- The threads of a queue after the step: those that it held and, for a queue
of its own, the thread that begins the wait. -/
theorem BeginStep.mem_queue (h : BeginStep s s' t k src es d ws ds) :
    x ∈ s'.queue q ↔ x ∈ s.queue q ∨ x = t ∧ q ∈ s'.queuesOf t := by
  rw [h.queues]
  cases q with
  | waiters i => rw [h.waiters]; by_cases hi : i ∈ ws <;> by_cases hd : d = 0 <;> simp [hi, hd]
  | direct i => rw [h.direct]; by_cases hi : i ∈ ds <;> by_cases hd : d = 0 <;> simp [hi, hd]
  | deadlines =>
    by_cases hd : d = 0
    · simp [h.deadlines, hd]
    · have : x ∈ s.queue .deadlines ↔ x ∈ before s d ∨ x ∈ after s d := by
        simp only [before, after, List.mem_filter, decide_eq_true_eq]
        exact ⟨fun hx => (Nat.lt_or_ge d.toNat _).elim (fun h => .inr ⟨hx, h⟩)
          fun h => .inl ⟨hx, h⟩, (·.elim (·.1) (·.1))⟩
      rw [h.deadlines, ite_eq_right hd]
      have hm : Queue.deadlines ∈ ws.map Queue.waiters ++ ds.map Queue.direct ++
          (if d = 0 then [] else [.deadlines]) := by simp [hd]
      rw [this, List.mem_append, List.mem_cons]
      constructor
      · rintro (h | h | h)
        · exact .inl (.inl h)
        · exact .inr ⟨h, hm⟩
        · exact .inl (.inr h)
      · rintro ((h | h) | ⟨h, -⟩)
        · exact .inl h
        · exact .inr (.inr h)
        · exact .inr (.inl h)

/-- The direct queues that a wait joins are those of the notification of a
direct wait, whose waiter queues it joins too. -/
theorem BeginStep.mem_direct (h : BeginStep s s' t k src es d ws ds) {i : Nat} :
    i ∈ ds ↔ i ∈ ws ∧ k = .notification := by
  have h1 : i ∈ ws ↔ .waiters i ∈ s'.queuesOf t := by
    rw [h.queues]; by_cases hd : d = 0 <;> simp [hd]
  have h2 : i ∈ ds ↔ .direct i ∈ s'.queuesOf t := by
    rw [h.queues]; by_cases hd : d = 0 <;> simp [hd]
  rw [h1, h2, waiters_mem_queuesOf, direct_mem_queuesOf, h.kind]
  constructor
  · exact fun h => ⟨.inl h, h.1⟩
  · rintro ⟨h | h, e⟩
    · exact h
    · rw [e] at h; cases h.1

/-! ## The invariants -/

/-- The beginning of a wait keeps the state well-formed. -/
theorem beginStep_wellFormed (h : BeginStep s s' t k src es d ws ds) : s'.WellFormed :=
  h.wellFormed

/-- Every queue is linked after the step. -/
theorem BeginStep.linked (hw : s.WellFormed) (hs : Settled s)
    (h : BeginStep s s' t k src es d ws ds) : ∀ q, s'.linked q = true :=
  linked_of_chained h.chained fun x q hxq => by
    by_cases hx : x = t
    · subst hx; exact h.mem_queue.2 (.inr ⟨rfl, hxq⟩)
    · exact h.mem_queue.2 (.inl (mem_queue_of_settled hw hs (by rwa [← h.queuesOf_ne hx])))

/-- The beginning of a wait keeps the queues of every notification linked, its
direct queue with the direct waiters of its waiter queue. -/
theorem beginStep_waiters (hw : s.WellFormed) (hs : Settled s)
    (h : BeginStep s s' t k src es d ws ds) : s'.WaiterQueuesLinked ∧ s'.DirectQueuesLinked := by
  have hl := h.linked hw hs
  refine ⟨⟨fun i _ => hl _, fun x _ q hxq => h.wellFormed.2.1 ▸ h.chained.within x q hxq⟩,
    fun i hi => ⟨hl _, ?_⟩, fun x hx hk => ?_⟩
  · have hi' : i < s.table.capacity .notification := by
      rw [← hw.2.1, ← h.notifications, h.wellFormed.2.1]; exact hi
    rw [h.waiters, h.direct, (hs.2.1.1 i hi').2, List.filter_append]
    congr 1
    · exact List.filter_congr fun x hx => by
        rw [h.kind_ne fun e => h.absent _ (e ▸ hx)]
    · by_cases h1 : i ∈ ws <;> by_cases h2 : k = .notification <;>
        simp [h.mem_direct, h.kind, h1, h2]
  · rw [(h.record_links x hk).2]
    split
    · rfl
    · rename_i e
      exact hs.2.1.2 x (h.capacity ▸ hx) (by rwa [← h.kind_ne e])

/-- The beginning of a wait keeps the deadline table linked and in its
order. -/
theorem beginStep_deadlines (hw : s.WellFormed) (hs : Settled s)
    (h : BeginStep s s' t k src es d ws ds) : s'.DeadlinesLinked := by
  refine ⟨h.linked hw hs _, ?_, fun x hx hk => ?_⟩
  · have hD : ∀ x ∈ s.queue .deadlines, (s'.waitAt x).deadline = (s.waitAt x).deadline :=
      fun x hx => h.deadline_ne fun e => h.absent _ (e ▸ hx)
    have ho : (s.queue .deadlines).Pairwise fun x y =>
        (s'.waitAt x).deadline.toNat ≤ (s'.waitAt y).deadline.toNat :=
      List.Pairwise.imp_of_mem (fun hx hy hxy => by rw [hD _ hx, hD _ hy]; exact hxy)
        hs.2.2.1.2.1
    rw [h.deadlines]
    split
    · exact ho
    · have ht : (s'.waitAt t).deadline.toNat = d.toNat :=
        congrArg UInt64.toNat (bare_fields h.self).2.2.2.2.1
      have e1 : before s d = (s.queue .deadlines).filter
          fun x => (s'.waitAt x).deadline.toNat ≤ d.toNat :=
        List.filter_congr fun x hx => by rw [hD x hx]
      have e2 : after s d = (s.queue .deadlines).filter
          fun x => d.toNat < (s'.waitAt x).deadline.toNat :=
        List.filter_congr fun x hx => by rw [hD x hx]
      rw [e1, e2]
      exact pairwise_insert (D := fun x => (s'.waitAt x).deadline.toNat) ho ht
  · rw [h.deadline_links x hk]
    split
    · rfl
    · rename_i e
      exact hs.2.2.1.2.2 x (h.capacity ▸ hx) (by rwa [← h.queuesOf_ne e])

/-- The beginning of a wait keeps the registrations linked. -/
theorem beginStep_registrations (hs : Settled s) (h : BeginStep s s' t k src es d ws ds) :
    s'.RegistrationsLinked := by
  intro x hx p hp
  cases hr : s'.registrationAt x p with
  | none => rfl
  | some r' =>
    have hso := h.sources x p
    rw [hr, Option.map_some, eq_comm, Option.map_eq_some_iff] at hso
    obtain ⟨r, hr0, hrs⟩ := hso
    have old := hs.2.2.2.1 x (h.capacity ▸ hx) p hp
    rw [hr0] at old
    simp only [Option.all_some, Bool.and_eq_true] at old ⊢
    refine ⟨?_, by rw [← hrs]; simpa only [State.sourceNamed, h.caps] using old.2⟩
    by_cases hc : (s'.waitAt x).kind = .waitSet ∧ r'.source.kind = .notification
    · simp [hc.1, hc.2]
    · have e := h.registration x p fun hk r1 hr1 hn => hc ⟨hk, by
        rw [hr0, Option.some.injEq] at hr1
        rw [← hrs, hr1, hn]⟩
      rw [hr, hr0, Option.some.injEq] at e
      subst e
      have h1 := old.1
      by_cases ex : x = t
      · subst ex
        have h2 : r'.links = .none := by simpa [h.idle] using h1
        simp [h2]
      · rwa [h.kind_ne ex]

/-- The beginning of a wait keeps the record of every thread matching its
kind. -/
theorem beginStep_kinds (hs : Settled s) (h : BeginStep s s' t k src es d ws ds) :
    s'.KindsMatch := by
  intro x hx
  by_cases ex : x = t
  · exact ex ▸ h.fits
  have old := hs.2.2.2.2.1 x (h.capacity ▸ hx)
  obtain ⟨h0, h1, h2, -, hd, h3, -⟩ := bare_fields (h.other ex)
  have h4 : s'.resolveThread (s'.threadRef x) = s.resolveThread (s.threadRef x) := by
    rw [h.core.resolveThread, h.core.threadRef]; rfl
  have h5 := fun hk => (h.record_links x hk).1
  rw [h0, ite_eq_right ex] at h5
  unfold State.kindMatches at old ⊢
  simp only [h0, h1, h2, h3, h4, hd]
  by_cases hk : (s.waitAt x).kind = .notification
  · simp only [hk] at old ⊢; exact old
  · simp only [h5 hk]; exact old

/-- The beginning of a wait keeps the sources of every wait set distinct. -/
theorem beginStep_sources (hs : Settled s) (h : BeginStep s s' t k src es d ws ds) :
    s'.SourcesDistinct := by
  intro x hx
  have old := hs.2.2.2.2.2.1 x (h.capacity ▸ hx)
  refine ⟨?_, fun hk => ?_⟩
  · have e : (fun p => (s'.registrationAt x p).map (·.source.object)) =
        fun p => (s.registrationAt x p).map (·.source.object) := funext fun p => by
      have := congrArg (Option.map Source.object) (h.sources x p)
      simpa [Option.map_map, Function.comp_def] using this
    rw [e]; exact old.1
  · rw [h.core.sourceSlots, sourceSlots_opened]
    by_cases ex : x = t
    · subst ex; exact h.distinct (h.kind.symm.trans hk)
    · exact old.2 ((h.kind_ne ex).symm.trans hk)

/-- The beginning of a wait keeps the pause of every thread. -/
theorem beginStep_pause (h : BeginStep s s' t k src es d ws ds) (x : Nat) :
    (s'.waitAt x).pause = (s.waitAt x).pause := by
  by_cases ex : x = t
  · subst ex
    rw [h.unpaused]; exact (bare_fields h.self).2.2.2.2.2.2
  · exact (bare_fields (h.other ex)).2.2.2.2.2.2

/-- The beginning of a wait keeps the invariants that read no word. -/
theorem beginStep_settled (hw : s.WellFormed) (hs : Settled s)
    (h : BeginStep s s' t k src es d ws ds) : Settled s' := by
  refine ⟨(beginStep_waiters hw hs h).1, (beginStep_waiters hw hs h).2,
    beginStep_deadlines hw hs h, beginStep_registrations hs h, beginStep_kinds hs h,
    beginStep_sources hs h, fun x hx hp => ?_⟩
  rw [beginStep_pause h] at hp
  by_cases ex : x = t
  · exact (hp (ex ▸ h.unpaused)).elim
  · rw [h.kind_ne ex]; exact hs.2.2.2.2.2.2 x (h.capacity ▸ hx) hp

/-- The beginning of a wait keeps the word of a notification with a direct waiter
0. -/
theorem beginStep_zero (hw : s.WellFormed) (hs : Settled s) (hz : s.DirectWaitsOnZero)
    (h : BeginStep s s' t k src es d ws ds) : s'.DirectWaitsOnZero := by
  intro i hi hn
  rw [h.word]
  by_cases hd : i ∈ ds
  · exact h.zero i hd
  have e1 : (s'.notificationAt i).direct = _ := (h.chained.chain (.direct i)).ends
  have e2 : (s.notificationAt i).direct = _ := ((chained_of_settled hw hs).chain (.direct i)).ends
  rw [h.direct, ite_eq_right hd, List.append_nil, ← e2] at e1
  exact hz i (by rw [← hw.2.1, ← h.notifications, h.wellFormed.2.1]; exact hi) (e1 ▸ hn)

/-- The beginning of a wait keeps the structural invariant and every functional
invariant. -/
theorem beginStep_holds (hw : s.WellFormed) (hs : s.Holds)
    (h : BeginStep s s' t k src es d ws ds) : s'.WellFormed ∧ s'.Holds := by
  obtain ⟨h1, h2⟩ := holds_iff.1 hs
  exact ⟨h.wellFormed, holds_iff.2 ⟨beginStep_settled hw h1 h, beginStep_zero hw h1 h2 h⟩⟩

/-! ## What the properties read -/

/-- In the step the wait of its thread begins, and no other. -/
theorem beginStep_begun_iff (h : BeginStep s s' t k src es d ws ds) :
    Begun s s' x ↔ x = t := by
  constructor
  · intro hb
    by_cases ex : x = t
    · exact ex
    · exact absurd hb.1 (h.kind_ne ex ▸ hb.2)
  · rintro rfl
    exact ⟨h.idle, h.kind ▸ h.waits⟩

/-- In the step no wait ends. -/
theorem beginStep_not_ended (h : BeginStep s s' t k src es d ws ds) : ¬ Ended s s' x := by
  intro he
  by_cases ex : x = t
  · exact he.1 (ex ▸ h.idle)
  · exact he.1 (h.kind_ne ex ▸ he.2)

/-- The record of the wait that begins: its kind, its source, its entries, its
deadline, the form of six registers, the next generation and no pause. -/
theorem beginStep_record (h : BeginStep s s' t k src es d ws ds) :
    (s'.waitAt t).kind = k ∧ (s'.waitAt t).source = src ∧ (s'.waitAt t).entries = es ∧
      (s'.waitAt t).deadline = d ∧ (s'.waitAt t).form = .six ∧
      (s'.waitAt t).generation = (s.waitAt t).generation + 1 ∧
      (s'.waitAt t).generation.toNat = (s.waitAt t).generation.toNat + 1 ∧
      (s'.waitAt t).pause = none := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := bare_fields h.self
  refine ⟨e1, e2, e3, e5, e6.trans ?_, e4, h.generation, e7⟩
  have := h.waits
  cases k <;> first | rfl | contradiction

/-- Every other thread keeps its wait, or none, and its entries. -/
theorem beginStep_keeps (h : BeginStep s s' t k src es d ws ds) (hx : x ≠ t) :
    Keeps s s' x ∧ (s'.waitAt x).entries = (s.waitAt x).entries := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := bare_fields (h.other hx)
  exact ⟨⟨e1, e2, e4, e5, e6, e7, h.sources x, h.results x⟩, e3⟩

/-- What the step says of any thread: the same results and sources, the same wait
while one is pending, and the generation as it was, or for the wait that begins
the next one with the form of six registers. -/
theorem beginStep_thread (h : BeginStep s s' t k src es d ws ds) (x : Nat) :
    (s'.threadAt x).results = (s.threadAt x).results ∧
      ((s.waitAt x).kind ≠ .none →
        Keeps s s' x ∧ (s'.waitAt x).entries = (s.waitAt x).entries) ∧
      (Begun s s' x → (s'.waitAt x).form = .six ∧
        (s'.waitAt x).generation.toNat = (s.waitAt x).generation.toNat + 1) ∧
      (¬ Begun s s' x → (s'.waitAt x).generation = (s.waitAt x).generation) ∧
      ∀ p, (s'.registrationAt x p).map (·.source) = (s.registrationAt x p).map (·.source) := by
  refine ⟨h.results x, fun hk => beginStep_keeps h fun e => hk (e ▸ h.idle), fun hb => ?_,
    fun hb => ?_, h.sources x⟩
  · obtain rfl := (beginStep_begun_iff h).1 hb
    exact ⟨(beginStep_record h).2.2.2.2.1, h.generation⟩
  · exact (beginStep_keeps h fun e => hb ((beginStep_begun_iff h).2 e)).1.2.2.1

/-- Every queue of a notification keeps its threads in their order, all of which
keep waiting, with at most the thread whose wait begins behind them. -/
theorem beginStep_queues (h : BeginStep s s' t k src es d ws ds) (i : Nat) :
    ∀ q ∈ [Queue.waiters i, .direct i], ∃ new,
      s'.queue q = (s.queue q).filter (fun x => (s'.waitAt x).kind != .none) ++ new ∧
        new.length ≤ 1 ∧ ∀ x ∈ new, Begun s s' x := by
  have key : ∀ (q : Queue) (l : List Nat), s'.queue q = s.queue q ++ (if i ∈ l then [t] else []) →
      ∃ new, s'.queue q = (s.queue q).filter (fun x => (s'.waitAt x).kind != .none) ++ new ∧
        new.length ≤ 1 ∧ ∀ x ∈ new, Begun s s' x := fun q l e => by
    refine ⟨if i ∈ l then [t] else [], ?_, by split <;> simp, fun x hx => ?_⟩
    · rw [e, List.filter_eq_self.2 fun x hx => by
        simpa using kind_of_mem_queuesOf (h.chained.member q x (h.mem_queue.2 (.inl hx)))]
    · split at hx
      · exact (beginStep_begun_iff h).2 (List.mem_singleton.1 hx)
      · cases hx
  intro q hq
  rcases List.mem_cons.1 hq with rfl | hq
  · exact key _ ws (h.waiters i)
  · obtain rfl := List.mem_singleton.1 hq
    exact key _ ds (h.direct i)

/-- A wait with a deadline that begins is behind every wait of the deadline table
whose deadline is not later and before every other. -/
theorem beginStep_expiryOrdered (h : BeginStep s s' t k src es d ws ds) (hb : Begun s s' x)
    (hd : (s'.waitAt x).deadline ≠ 0) : s'.queue .deadlines =
      (s.queue .deadlines).filter
          (fun u => (s.waitAt u).deadline.toNat ≤ (s'.waitAt x).deadline.toNat) ++
        x :: (s.queue .deadlines).filter
          fun u => (s'.waitAt x).deadline.toNat < (s.waitAt u).deadline.toNat := by
  obtain rfl := (beginStep_begun_iff h).1 hb
  have e := (beginStep_record h).2.2.2.1
  rw [e] at hd ⊢
  rw [h.deadlines, ite_eq_right hd]
  rfl

/-! ## `startWait` on any state -/

/-- `startWait` differs from the state in which the wait has begun in the links
and in the ends of the deadline table alone. -/
theorem startWait_core (s : State) (t : Nat) (k : WaitKind) (src : Option ObjectRef)
    (es : List EntryRef) (d : UInt64) :
    SameCore (opened s t k src es d) (s.startWait t k src es d) := sameCore_joinDeadlines ..

/-- `startWait` keeps the `queue` and the `direct` links of every thread, but for
its own, and every registration. -/
theorem startWait_links (s : State) (t : Nat) (k : WaitKind) (src : Option ObjectRef)
    (es : List EntryRef) (d : UInt64) (x : Nat) :
    ((s.startWait t k src es d).waitAt x).queue = ((opened s t k src es d).waitAt x).queue ∧
      ((s.startWait t k src es d).waitAt x).direct =
        ((opened s t k src es d).waitAt x).direct ∧
      ∀ p, (s.startWait t k src es d).registrationAt x p = s.registrationAt x p := by
  have key : ∀ a : State, ((a.joinDeadlines t d).waitAt x).queue = (a.waitAt x).queue ∧
      ((a.joinDeadlines t d).waitAt x).direct = (a.waitAt x).direct ∧
      ∀ p, (a.joinDeadlines t d).registrationAt x p = a.registrationAt x p := fun a => by
    unfold State.joinDeadlines
    split
    · exact ⟨rfl, rfl, fun _ => rfl⟩
    · rw [insertAfter_eq]
      refine splice_rel (R := fun a b => (b.waitAt x).queue = (a.waitAt x).queue ∧
        (b.waitAt x).direct = (a.waitAt x).direct ∧
          ∀ p, b.registrationAt x p = a.registrationAt x p)
        (fun h g => ⟨g.1.trans h.1, g.2.1.trans h.2.1, fun p => (g.2.2 p).trans (h.2.2 p)⟩)
        (fun _ a f => ⟨rfl, rfl, fun _ => rfl⟩) fun y _ a f => ?_
      refine ⟨?_, ?_, fun p => (modifyWait_reads ..).2.2.2 p⟩ <;>
        simp only [State.modifyLinks, waitAt_modifyWait] <;> split <;> simp_all
  obtain ⟨h1, h2, h3⟩ := key (opened s t k src es d)
  exact ⟨h1, h2, fun p => (h3 p).trans (registrationAt_opened x p)⟩

end Krepi.Proofs.Waits.WaitBeginLemmas
