module

public import Krepi.Proofs.Ipc.Refinement.GrowthLemmas
public import Krepi.Proofs.Ipc.Refinement.IpcCopiesLemmas
public import Krepi.Proofs.Ipc.Refinement.PartyLemmas
public import Krepi.Proofs.Ipc.Refinement.WaitCopiesLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Ipc.CallQueueLemmas
import Krepi.Proofs.Ipc.EndQueuedLemmas
import Krepi.Proofs.Ipc.Refinement.QueueSpecLemmas

/-!
# IPC: the steps on the queue of an endpoint

`unlink` takes a queued call out of the queue of its endpoint and `push` puts one
at the tail. `unlink_spec` and `push_spec` give what the code reads afterwards and
the keys that it stages (`QueueStep`, with `unlinked`, `pushed`, `withoutLinks` and
`withLast` for the records and `linkKeys`). `unlink_stands` and `push_stands` move
the relation by the same records against `State.unlinkQueue` and
`State.pushQueue`. Nothing is asked of the neighbours of the slot, which may be
any slots, live or not.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Ipc
open Krepi.Spec.Ipc (State WaitRecord isOk)
open Krepi.Spec.Objects (Key WriteSet)
open Krepi.Statements Krepi.Statements.Ipc
open Krepi.Statements.Ipc.Objects (keyOf refOf)
open Krepi.Proofs.Ipc
open Krepi.Proofs.Ipc.IpcStateLemmas (setEndpoint_threadAt)
open Krepi.Proofs.Objects.Refinement (spec_iff spec_of_eq)
open Krepi.Proofs.Ipc.Refinement.RelationLemmas
open Krepi.Proofs.Ipc.Refinement.CopiesLemmas (SameElse queue_eq set_queue_eq set_queue_staged
  HasPlace withWait)

namespace Krepi.Proofs.Ipc.Refinement.EntryLemmas

variable {I : ipc.Ipc} {c c' : ipc.IpcCopies} {w : waits.Waits} {wc wc' : waits.WaitCopies}
  {q : scheduler.RunQueues} {t : objects.ObjectTable} {ws ws' : objects.WriteSet}
  {B B' : WriteSet} {K : List Key} {i j : Nat} {p a n b : Option U32} {ns : List (Option U32)}
  {l : waits.Links} {s : State} {F : Nat → ipc.Endpoint} {V : View} {e : ipc.Endpoint}

/-! ## The records after a step -/

/-- The wait records after `a` is written as the next thread of slot `p`, `b` as the
previous one of slot `n`, and `l` as the links of slot `i`. -/
def relinked (f : Nat → waits.WaitRecord) (p a n b : Option U32) (i : Nat) (l : waits.Links) :
    Nat → waits.WaitRecord :=
  let g := linkPrev (linkNext f p a) n b
  put g i { g i with queue := l }

/-- The wait records after `unlink` of slot `i`, whose links are `l`. -/
abbrev unlinked (f : Nat → waits.WaitRecord) (l : waits.Links) (i : Nat) :
    Nat → waits.WaitRecord := relinked f l.prev l.next l.next l.prev i UNLINKED

/-- The wait records after `push` of slot `i` behind the last thread `o`. -/
abbrev pushed (f : Nat → waits.WaitRecord) (o : Option U32) (i : U32) :
    Nat → waits.WaitRecord := relinked f o (some i) none none i.val ⟨o, none⟩

/-- The endpoint after `unlink` of a thread with the links `l`. -/
def withoutLinks (e : ipc.Endpoint) (l : waits.Links) : ipc.Endpoint :=
  { e with
    first := if l.prev = none then l.next else e.first
    last := if l.next = none then l.prev else e.last }

/-- The endpoint after `push` of slot `i`. -/
def withLast (e : ipc.Endpoint) (i : U32) : ipc.Endpoint :=
  { e with first := if e.first = none then some i else e.first, last := some i }

/-- Links change no wait, not even its links in the deadline table. -/
theorem relinked_wait (f : Nat → waits.WaitRecord) (p a n b : Option U32) (i : Nat)
    (l : waits.Links) (j : Nat) : (relinked f p a n b i l j).wait = (f j).wait := by
  rw [← (linkPrev_wait (linkNext f p a) n b j).trans (linkNext_wait f p a j)]
  by_cases h : j = i ∧ i < 256 <;> simp only [relinked, put, h, and_self, ↓reduceIte]

/-- What a step on the queue of endpoint slot `j` leaves: the keys `K` staged, the
endpoint `e`, and the wait records `f`. -/
structure QueueStep (t : objects.ObjectTable) (w : waits.Waits) (ws ws' : objects.WriteSet)
    (B B' : WriteSet) (c c' : ipc.IpcCopies) (wc wc' : waits.WaitCopies) (K : List Key) (j : Nat)
    (e : ipc.Endpoint) (f : Nat → waits.WaitRecord) : Prop where
  staging : Staging t ws ws' B B' K
  ipc : IpcHeld c' B'.keys
  waits : WaitsHeld wc' B'
  same : SameElse wc wc'
  endpoint : ∀ I, rawEndpoint I c' = put (rawEndpoint I c) j e
  reply : ∀ I, rawReply I c' = rawReply I c
  wait : rawWait w wc' = f

/-- What the relation reads of the threads after a step: `bare` goes over the writes
of links. -/
theorem QueueStep.view
    (h : QueueStep t w ws ws' B B' c c' wc wc' K j e (relinked (rawWait w wc) p a n b i l)) :
    viewOf I c' w wc' q =
      { viewOf I c w wc q with wait := relinked (waitView w wc) p a n b i l } := by
  have hr : ∀ (f : Nat → waits.WaitRecord) i x,
      (fun j => bare (put f i x j)) = put (fun j => bare (f j)) i (bare x) :=
    fun f i x => funext fun j => apply_ite bare _ _ _
  have hn : ∀ f, (fun j => bare (linkNext f p a j)) = linkNext (fun j => bare (f j)) p a :=
    fun f => by cases p <;> first | rfl | exact hr f _ _
  have hp : ∀ f, (fun j => bare (linkPrev f n b j)) = linkPrev (fun j => bare (f j)) n b :=
    fun f => by cases n <;> first | rfl | exact hr f _ _
  have h1 : waitView w wc' = relinked (waitView w wc) p a n b i l := by
    unfold waitView relinked
    dsimp only
    rw [h.wait, relinked, hr, ← hn, ← hp]; rfl
  have h2 : endpointsOf w wc' = endpointsOf w wc := by
    unfold endpointsOf heldAt rawSet; rw [h.same.1]
  simp only [viewOf, h.reply, h1, h2]

/-! ## The writes of links -/

/-- `set_queue` of any slot: at and beyond 256 there is nothing to write. -/
theorem set_queue_put {i : U32} (hw : WaitsHeld wc B) (hB : B.entries.length ≤ 64)
    (hk : T i.val ∈ B.keys) (l : waits.Links) :
    waits.copies.WaitCopies.set_queue wc w i l ⦃ wc' =>
      rawWait w wc' = put (rawWait w wc) i.val { rawWait w wc i.val with queue := l } ∧
        WaitsHeld wc' B ∧ SameElse wc wc' ⦄ := by
  by_cases hi : i.val < 256
  · refine spec_mono (set_queue_staged hw.shaped hw.staged hB hi hk l)
      fun wc' ⟨h1, h2, h3, h4⟩ => ⟨funext fun j => ?_, ⟨h1, h2⟩, h3⟩
    simp only [h4, put, hi, and_true]
  · refine spec_of_eq ((set_queue_eq hw.shaped.1 i l).trans
      (congrArg ok (ite_eq_right fun hp => hi hp.1)))
      ⟨funext fun j => ?_, hw, rfl, rfl, rfl, rfl, rfl⟩
    simp only [put, hi, and_false, ↓reduceIte]

/-- `set_next` on every path: nothing without a slot, and a write that finds no place is lost. -/
theorem set_next_eq (h : WaitsShaped wc) (o n : Option U32) :
    ipc.waiting.set_next w wc o n = ok (match o with
      | none => wc
      | some i =>
        if HasPlace wc.index wc.len.val i.val then
          withWait wc i { rawWait w wc i.val with
            queue := { (rawWait w wc i.val).queue with next := n } }
        else wc) := by
  cases o with
  | none => rfl
  | some i => simp only [ipc.waiting.set_next, queue_eq h.1, set_queue_eq h.1, bind_ok]

theorem set_next_spec (hw : WaitsHeld wc B) (hB : B.entries.length ≤ 64) (o n : Option U32)
    (hk : ∀ i, o = some i → T i.val ∈ B.keys) :
    ipc.waiting.set_next w wc o n ⦃ wc' =>
      rawWait w wc' = linkNext (rawWait w wc) o n ∧ WaitsHeld wc' B ∧ SameElse wc wc' ⦄ := by
  cases o with
  | none => exact spec_of_eq rfl ⟨rfl, hw, rfl, rfl, rfl, rfl, rfl⟩
  | some i =>
    simp only [ipc.waiting.set_next, queue_eq hw.shaped.1, bind_ok]
    exact set_queue_put hw hB (hk i rfl) _

/-- `set_prev` on every path. -/
theorem set_prev_eq (h : WaitsShaped wc) (o p : Option U32) :
    ipc.waiting.set_prev w wc o p = ok (match o with
      | none => wc
      | some i =>
        if HasPlace wc.index wc.len.val i.val then
          withWait wc i { rawWait w wc i.val with
            queue := { (rawWait w wc i.val).queue with prev := p } }
        else wc) := by
  cases o with
  | none => rfl
  | some i => simp only [ipc.waiting.set_prev, queue_eq h.1, set_queue_eq h.1, bind_ok]

theorem set_prev_spec (hw : WaitsHeld wc B) (hB : B.entries.length ≤ 64) (o n : Option U32)
    (hk : ∀ i, o = some i → T i.val ∈ B.keys) :
    ipc.waiting.set_prev w wc o n ⦃ wc' =>
      rawWait w wc' = linkPrev (rawWait w wc) o n ∧ WaitsHeld wc' B ∧ SameElse wc wc' ⦄ := by
  cases o with
  | none => exact spec_of_eq rfl ⟨rfl, hw, rfl, rfl, rfl, rfl, rfl⟩
  | some i =>
    simp only [ipc.waiting.set_prev, queue_eq hw.shaped.1, bind_ok]
    exact set_queue_put hw hB (hk i rfl) _

/-! ## The keys -/

/-- The keys of a step on the queue of endpoint slot `j`: thread slot `i`, the
endpoint, and the neighbours `ns`; where there is none the code stages `T i` again. -/
def linkKeys (i j : Nat) (ns : List (Option U32)) : List Key :=
  T i :: E j :: ns.map fun o => o.elim (T i) fun k => T k.val

theorem mem_unlinkKeys {x : Key} : x ∈ linkKeys i j [p, n] ↔
    x ∈ T i :: E j :: ((p.map (·.val)).toList ++ (n.map (·.val)).toList).map T := by
  cases p <;> cases n <;> simp [linkKeys] <;> tauto

theorem mem_pushKeys {x : Key} : x ∈ linkKeys i j [p] ↔
    x ∈ T i :: E j :: (p.map (·.val)).toList.map T := by
  cases p <;> simp [linkKeys]; tauto

/-- One of the keys `K` staged, for all of which there was room, and still is. -/
private theorem stage_among (hU : Usize64) (hb : Buffered t ws B) (hR : Room B K 0)
    (k : objects.WriteKey) {x : Key} (hx : keyOf k = x) (hK : x ∈ K) :
    ∃ ws' B', objects.write_set.WriteSet.stage ws t k = ok (.Ok (), ws') ∧
      Staging t ws ws' B B' [x] ∧ Room B' K 0 := by
  have hs : ∀ y ∈ [x], y ∈ B.keys ∨ y ∈ K := fun y hy => .inr (List.mem_singleton.1 hy ▸ hK)
  obtain ⟨ws', B', e, h⟩ := stage_step hU hb k x hx (Room.mono hR hs (Nat.le_refl 0))
  exact ⟨ws', B', e, h, h.room (M := []) hR (fun y hy => (hs y hy).imp_right .inl)
    (fun y hy => .inr (.inl hy)) (Nat.le_refl 0)⟩

/-- The first three keys of a step staged: all those of `push`. -/
private theorem stage_links (hU : Usize64) (hb : Buffered t ws B) {i k : U32}
    (hR : Room B (linkKeys i.val k.val (p :: ns)) 0) :
    ∃ ws₁ ws₂ ws₃ B₃,
      objects.write_set.WriteSet.stage ws t (.Slot .Thread i) = ok (.Ok (), ws₁) ∧
      objects.write_set.WriteSet.stage ws₁ t (.Slot .Endpoint k) = ok (.Ok (), ws₂) ∧
      objects.write_set.WriteSet.stage ws₂ t (p.elim (.Slot .Thread i) (.Slot .Thread)) =
        ok (.Ok (), ws₃) ∧
      Staging t ws ws₃ B B₃ (linkKeys i.val k.val [p]) ∧
      Room B₃ (linkKeys i.val k.val (p :: ns)) 0 := by
  obtain ⟨ws₁, B₁, e1, h1, R1⟩ := stage_among hU hb hR (.Slot .Thread i) (x := T i.val) rfl
    (.head _)
  obtain ⟨ws₂, B₂, e2, h2, R2⟩ := stage_among hU h1.buffered R1 (.Slot .Endpoint k)
    (x := E k.val) rfl (.tail _ (.head _))
  obtain ⟨ws₃, B₃, e3, h3, R3⟩ := stage_among hU h2.buffered R2 _
    (keyOf_neighbour p (.Slot .Thread i)) (.tail _ (.tail _ (.head _)))
  exact ⟨ws₁, ws₂, ws₃, B₃, e1, e2, e3, (h1.trans h2).trans h3, R3⟩

/-! ## The two steps of the code -/

/-- The writes of a step, once its keys are staged. -/
private theorem write_links {i : U32} (hi : IpcHeld c B.keys) (hw : WaitsHeld wc B)
    (e : ipc.Endpoint) (he : e.endpoint.slot.val < 256) (p a n b : Option U32) (l : waits.Links)
    (h : Staging t ws ws' B B' (linkKeys i.val e.endpoint.slot.val ns))
    (hn : ∀ k, p = some k ∨ n = some k → some k ∈ ns) :
    ∃ wc₁ wc₂ wc₃ c₁, ipc.waiting.set_next w wc p a = ok wc₁ ∧
      ipc.waiting.set_prev w wc₁ n b = ok wc₂ ∧
      waits.copies.WaitCopies.set_queue wc₂ w i l = ok wc₃ ∧ ipc.copies.set_endpoint c e = ok c₁ ∧
      QueueStep t w ws ws' B B' c c₁ wc wc₃ (linkKeys i.val e.endpoint.slot.val ns)
        e.endpoint.slot.val e (relinked (rawWait w wc) p a n b i.val l) := by
  have hm : ∀ x ∈ linkKeys i.val e.endpoint.slot.val ns, x ∈ B'.keys :=
    fun _ hx => (h.keys _).2 (.inr hx)
  have hn : ∀ k, p = some k ∨ n = some k → T k.val ∈ B'.keys := fun k hk =>
    hm _ (.tail _ (.tail _ (List.mem_map.2 ⟨_, hn k hk, rfl⟩)))
  have hB : B'.entries.length ≤ 64 := h.buffered.formed.1
  obtain ⟨wc₁, f1, r1, g1, s1⟩ := spec_iff.1
    (set_next_spec (w := w) (hw.mono h.sub) hB p a fun k hk => hn k (.inl hk))
  obtain ⟨wc₂, f2, r2, g2, s2⟩ := spec_iff.1
    (set_prev_spec (w := w) g1 hB n b fun k hk => hn k (.inr hk))
  obtain ⟨wc₃, f3, r3, g3, s3⟩ := spec_iff.1 (set_queue_put (w := w) g2 hB (hm _ (.head _)) l)
  obtain ⟨c₁, f4, v, r, i4⟩ := spec_iff.1 (set_endpoint_put h.buffered (hi.mono h.sub) e he
    (hm _ (.tail _ (.head _))))
  exact ⟨wc₁, wc₂, wc₃, c₁, f1, f2, f3, f4, h, i4, g3,
    by unfold SameElse at *; simp only [s1, s2, s3, and_self], v, r, by rw [r3, r2, r1]; rfl⟩

/-- `unlink` on every path: the four keys staged, whether the buffer takes them or not, then the
links and the endpoint. -/
theorem unlink_eq (h : WaitsShaped wc) (e : ipc.Endpoint) (i : U32)
    (hl : (rawWait w wc i.val).queue = l) :
    ipc.waiting.unlink c w wc t ws e i = (do
      let (_, ws₁) ← objects.write_set.WriteSet.stage ws t (.Slot .Thread i)
      let (_, ws₂) ← objects.write_set.WriteSet.stage ws₁ t (.Slot .Endpoint e.endpoint.slot)
      let (_, ws₃) ← objects.write_set.WriteSet.stage ws₂ t
        (l.prev.elim (.Slot .Thread i) (.Slot .Thread))
      let (_, ws₄) ← objects.write_set.WriteSet.stage ws₃ t
        (l.next.elim (.Slot .Thread i) (.Slot .Thread))
      let wc₁ ← ipc.waiting.set_next w wc l.prev l.next
      let wc₂ ← ipc.waiting.set_prev w wc₁ l.next l.prev
      let wc₃ ← waits.copies.WaitCopies.set_queue wc₂ w i UNLINKED
      let c₁ ← ipc.copies.set_endpoint c (withoutLinks e l)
      ok (c₁, wc₃, ws₄)) := by
  simp only [ipc.waiting.unlink, thread_key_eq, endpoint_key_eq, neighbour_key_eq, without_eq,
    queue_eq h.1, hl, bind_ok]
  rfl

/-- `unlink` of slot `i`, whose links are `l`, from the queue of `e`. -/
theorem unlink_spec (hU : Usize64) (hb : Buffered t ws B) (hi : IpcHeld c B.keys)
    (hw : WaitsHeld wc B) (e : ipc.Endpoint) (i : U32) (he : e.endpoint.slot.val < 256)
    (hl : (rawWait w wc i.val).queue = l)
    (hR : Room B (linkKeys i.val e.endpoint.slot.val [l.prev, l.next]) 0) :
    ipc.waiting.unlink c w wc t ws e i ⦃ c' wc' ws' => ∃ B', QueueStep t w ws ws' B B' c c' wc wc'
      (linkKeys i.val e.endpoint.slot.val [l.prev, l.next]) e.endpoint.slot.val (withoutLinks e l)
      (unlinked (rawWait w wc) l i.val) ⦄ := by
  obtain ⟨ws₁, ws₂, ws₃, B₃, e1, e2, e3, h, hR⟩ := stage_links hU hb hR
  obtain ⟨ws₄, B₄, e4, h4, -⟩ := stage_among hU h.buffered hR _
    (keyOf_neighbour l.next (.Slot .Thread i)) (.tail _ (.tail _ (.tail _ (.head _))))
  obtain ⟨wc₁, wc₂, wc₃, c₁, f1, f2, f3, f4, hs⟩ := write_links (i := i) (ns := [l.prev, l.next])
    hi hw (withoutLinks e l) he l.prev l.next l.next l.prev UNLINKED (h.trans h4)
    fun k hk => by rcases hk with hk | hk <;> simp [hk]
  unfold UNLINKED at f3
  unfold withoutLinks at f4
  refine spec_of_eq (a := (c₁, wc₃, ws₄)) ?_ ⟨B₄, hs⟩
  simp only [ipc.waiting.unlink, thread_key_eq, endpoint_key_eq, neighbour_key_eq, without_eq,
    queue_eq hw.shaped.1, hl, bind_ok, uncurry_apply_pair, e1, e2, e3, e4, f1, f2, f3, f4]

/-- `push` on every path. -/
theorem push_eq (e : ipc.Endpoint) (i : U32) :
    ipc.waiting.push c w wc t ws e i = (do
      let (_, ws₁) ← objects.write_set.WriteSet.stage ws t (.Slot .Thread i)
      let (_, ws₂) ← objects.write_set.WriteSet.stage ws₁ t (.Slot .Endpoint e.endpoint.slot)
      let (_, ws₃) ← objects.write_set.WriteSet.stage ws₂ t
        (e.last.elim (.Slot .Thread i) (.Slot .Thread))
      let wc₁ ← ipc.waiting.set_next w wc e.last (some i)
      let wc₂ ← waits.copies.WaitCopies.set_queue wc₁ w i ⟨e.last, none⟩
      let c₁ ← ipc.copies.set_endpoint c (withLast e i)
      ok (c₁, wc₂, ws₃)) := by
  simp only [ipc.waiting.push, thread_key_eq, endpoint_key_eq, neighbour_key_eq, joined_eq, bind_ok]
  rfl

/-- `push` of slot `i` at the tail of the queue of `e`. -/
theorem push_spec (hU : Usize64) (hb : Buffered t ws B) (hi : IpcHeld c B.keys)
    (hw : WaitsHeld wc B) (e : ipc.Endpoint) (i : U32) (he : e.endpoint.slot.val < 256)
    (hR : Room B (linkKeys i.val e.endpoint.slot.val [e.last]) 0) :
    ipc.waiting.push c w wc t ws e i ⦃ c' wc' ws' => ∃ B', QueueStep t w ws ws' B B' c c' wc wc'
      (linkKeys i.val e.endpoint.slot.val [e.last]) e.endpoint.slot.val (withLast e i)
      (pushed (rawWait w wc) e.last i) ⦄ := by
  obtain ⟨ws₁, ws₂, ws₃, B₃, e1, e2, e3, h, -⟩ := stage_links hU hb hR
  obtain ⟨wc₁, wc₂, wc₃, c₁, f1, f2, f3, f4, hs⟩ := write_links (i := i) (ns := [e.last])
    hi hw (withLast e i) he e.last (some i) none none ⟨e.last, none⟩ h
    fun k hk => by simp [hk.resolve_right nofun]
  have f1 := f1.trans f2
  unfold withLast at f4
  refine spec_of_eq (a := (c₁, wc₃, ws₃)) ?_ ⟨B₃, hs⟩
  simp only [ipc.waiting.push, thread_key_eq, endpoint_key_eq, neighbour_key_eq, joined_eq,
    bind_ok, uncurry_apply_pair, e1, e2, e3, f1, f3, f4]

/-! ## The relation after them -/

/-- The links of a queued call in the code are those of the state. -/
theorem queued_links (hT : ThreadsStand V s) (hq : QueuedWait s)
    (hc : (s.replyAt i).call = .queued) :
    (V.wait i).queue.prev.map (·.val) = (s.waitAt i).prev ∧
      (V.wait i).queue.next.map (·.val) = (s.waitAt i).next := by
  have h := ((hT.slot i).queued hc (hq i hc)).2
  exact ⟨congrArg WaitRecord.prev h, congrArg WaitRecord.next h⟩

/-- `unlink` of the queued call of slot `i` against `State.unlinkQueue`. The other
fields of the state are those of `unlink_frame`. -/
theorem unlink_stands (hE : EndpointsStand F s) (hT : ThreadsStand V s) (hq : QueuedWait s)
    (hc : (s.replyAt i).call = .queued)
    (hr : isOk (s.table.resolve (refOf e.endpoint) .endpoint) = true)
    (he : endpointVal e = s.endpointAt e.endpoint.slot.val) (hl : (V.wait i).queue = l) :
    let s' := s.unlinkQueue e.endpoint.slot.val i
    EndpointsStand (put F e.endpoint.slot.val (withoutLinks e l)) s' ∧
      ThreadsStand { V with wait := unlinked V.wait l i } s' ∧ QueuedWait s' ∧
      ∀ R, PartiesStand R s → PartiesStand R s' := by
  subst hl
  obtain ⟨h1, h2, h3, -⟩ := endpoint_reads hr
  obtain ⟨p1, p2⟩ := queued_links hT hq hc
  obtain ⟨u1, -, -, -, u5, -⟩ := EndQueuedLemmas.unlink_frame s e.endpoint.slot.val i
  have hp : PoolsKept s.table (s.unlinkQueue e.endpoint.slot.val i).table := by
    rw [State.table, State.table, u1]; exact poolsKept_refl _
  obtain ⟨t1, t2⟩ := hT.unlink hq e.endpoint.slot.val hc
  refine ⟨hE.write hp u5 h1 h2 fun j => ?_, t1, t2,
    fun R hR => hR.links hp fun x => ⟨_, _, SpecLemmas.unlinkQueue_threadAt s _ i x⟩⟩
  rw [EndQueuedLemmas.unlink_endpointAt (hE.len ▸ h3), withoutLinks, endpointVal_without, he]
  simp only [← p1, ← p2, Option.map_eq_none_iff]

/-- Every thread slot after `State.pushQueue`, whatever the last thread is. -/
theorem pushQueue_threadAt (s : State) (j c x : Nat) : (s.pushQueue j c).threadAt x =
    { s.threadAt x with wait := { s.waitAt x with
        prev := if x = c ∧ x < s.threads.length then (s.endpointAt j).last else (s.waitAt x).prev
        next := if x = c ∧ x < s.threads.length then none
          else if (s.endpointAt j).last = some x ∧ x < s.threads.length then some c
          else (s.waitAt x).next } } := by
  rw [CallQueueLemmas.pushQueue_eq, setEndpoint_threadAt, SpecLemmas.modifyWait_at]
  cases (s.endpointAt j).last <;>
    simp only [SpecLemmas.modifyWait_at, EndQueuedLemmas.modifyWait_frame, State.waitAt,
      Option.some.injEq, reduceCtorEq, false_and, ↓reduceIte] <;>
    (repeat' split) <;> first | rfl | (exfalso; omega)

/-- `push` of slot `i` against `State.pushQueue`. The other fields of the state are
those of `pushQueue_frame`. -/
theorem push_stands {i : U32} (hE : EndpointsStand F s) (hT : ThreadsStand V s)
    (hq : QueuedWait s) (hr : isOk (s.table.resolve (refOf e.endpoint) .endpoint) = true)
    (he : endpointVal e = s.endpointAt e.endpoint.slot.val)
    (hn : (s.endpointAt e.endpoint.slot.val).first = none ↔
      (s.endpointAt e.endpoint.slot.val).last = none) :
    let s' := s.pushQueue e.endpoint.slot.val i.val
    EndpointsStand (put F e.endpoint.slot.val (withLast e i)) s' ∧
      ThreadsStand { V with wait := pushed V.wait e.last i } s' ∧ QueuedWait s' ∧
      ∀ R, PartiesStand R s → PartiesStand R s' := by
  obtain ⟨h1, h2, h3, -⟩ := endpoint_reads hr
  obtain ⟨u1, -, -, -, u5, -⟩ := CallQueueLemmas.pushQueue_frame s e.endpoint.slot.val i.val
  have hp : PoolsKept s.table (s.pushQueue e.endpoint.slot.val i.val).table := by
    rw [State.table, State.table, u1]; exact poolsKept_refl _
  have ht : ThreadsStand { V with wait := pushed V.wait e.last i }
      (s.pushQueue e.endpoint.slot.val i.val) ∧
      QueuedWait (s.pushQueue e.endpoint.slot.val i.val) := by
    rw [CallQueueLemmas.pushQueue_eq, ← he]
    have h := ThreadsStand.links (ThreadsStand.linkNext ⟨hT, hq⟩ ⟨hT, hq⟩ e.last (some i)) i.val
      ⟨e.last, none⟩ (fun _ => e.last.map (·.val)) (fun _ => none) fun _ _ _ => ⟨rfl, rfl⟩
    exact ⟨⟨h.1.le, h.1.len, h.1.slot⟩, h.2⟩
  refine ⟨hE.write hp u5 h1 h2 fun j => ?_, ht.1, ht.2,
    fun R hR => hR.links hp fun x => ⟨_, _, pushQueue_threadAt s _ _ x⟩⟩
  rw [CallQueueLemmas.pushQueue_endpointAt (hE.len ▸ h3), withLast, endpointVal_joined, he]
  by_cases hf : (s.endpointAt e.endpoint.slot.val).first = none
  · simp only [hf, hn.1 hf, Option.isNone_none, ↓reduceIte]
  · simp only [hf, Option.isNone_iff_eq_none, mt hn.2 hf, ↓reduceIte]

end Krepi.Proofs.Ipc.Refinement.EntryLemmas
