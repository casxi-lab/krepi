module

public import Krepi.Statements.Waits.Notices
public import Krepi.Proofs.Waits.WaitBeginLemmas
import Krepi.Proofs.Objects.TableLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Waits: what the walk of a queue follows

Facts of the specification alone, for the relation between the records of the code and a state.
`ownRef a p i` is the reference of the object that slot `i` of the pool `p` holds in the object
table `a`, and `liveSlot a p i` says that the slot is allocated. `Follows a s q t` is what the
code needs to find the links of thread `t` in the queue `q` where the specification has them: `t`
waits, and a registration that names the notification slot of `q` holds the present reference.

- The neighbours of a thread of a queue, and its first and last thread, are in it (`mem_of_link`,
  `mem_of_end`, `mem_of_follower`), and a thread follows each of its queues (`follows_of_queue`).
- The place of a new wait in the deadline table is that before its record is written
  (`table_opened`).
- `neighbour_of_linked` gives the neighbours in a linked queue without a well-formed state.
-/

@[expose] public section

open Krepi.Spec.Objects (Kind ObjectRef ObjectTable Pool)
open Krepi.Spec.Capabilities (EntryRef)
open Krepi.Spec.Waits
open Krepi.Statements.Waits (NoticesCurrent)
open Krepi.Proofs.Waits.WaitStateLemmas Krepi.Proofs.Waits.WaitCoreLemmas
open Krepi.Proofs.Waits.WaitQueueLemmas Krepi.Proofs.Waits.WaitBeginLemmas

namespace Krepi.Proofs.Waits.Refinement.SpecLemmas

/-! ## The present object of a slot -/

/-- The reference of slot `i` of the pool `p` at the generation of the slot. -/
def ownRef (a : ObjectTable) (p : Pool) (i : Nat) : ObjectRef :=
  ⟨a.number p, .ofNat i, ((a.slot? p i).map (·.generation)).getD 0⟩

/-- Whether slot `i` of the pool `p` is allocated at that generation. -/
def liveSlot (a : ObjectTable) (p : Pool) (i : Nat) : Bool :=
  (a.slot? p i).any (·.liveAt (ownRef a p i).generation)

/-- A reference that resolves is the present one of its slot, which is allocated. -/
theorem present_of_resolve {a : ObjectTable} {r : ObjectRef} {k : Kind} {p : Pool}
    (hk : k.pool? = some p) (h : isOk (a.resolve r k) = true) :
    r = ownRef a p r.slot.toNat ∧ liveSlot a p r.slot.toNat = true := by
  cases hr : a.resolve r k with
  | error e => rw [hr] at h; cases h
  | ok x =>
    obtain ⟨p', hp, hn, hs, hl⟩ := Krepi.Proofs.Objects.resolve_ok hr
    obtain rfl := Option.some.inj (hk.symm.trans hp)
    have hg := ((Krepi.Proofs.Objects.liveAt_iff ..).1 hl).2
    have h1 : r = ownRef a p r.slot.toNat := by
      simp only [ownRef, hs, Option.map_some, Option.getD_some, hg, ObjectTable.number, hn,
        UInt64.ofNat_toNat, UInt32.ofNat_toNat]
    exact ⟨h1, by rw [liveSlot, ← h1, hs]; exact hl⟩

variable {a : ObjectTable} {s s' : State} {q : Queue} {t x : Nat}

/-! ## The members of a queue -/

/-- The neighbours of a thread of a queue are in the queue. -/
theorem mem_of_link (h : Chained s) (ht : t ∈ s.queue q)
    (hx : (s.links q t).prev = some x ∨ (s.links q t).next = some x) : x ∈ s.queue q := by
  obtain ⟨l, r, e⟩ := List.append_of_mem ht
  rw [(h.chain q).links l t r e] at hx
  rw [e]
  exact hx.elim (fun hx => List.mem_append_left _ (List.mem_of_getLast? hx))
    fun hx => List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_of_head? hx))

/-- The first and the last thread of a queue are in it. -/
theorem mem_of_end (h : Chained s)
    (hx : (s.ends q).first = some x ∨ (s.ends q).last = some x) : x ∈ s.queue q := by
  rw [(h.chain q).ends] at hx
  exact hx.elim List.mem_of_head? List.mem_of_getLast?

/-- What follows a thread of a queue, or its front, is in the queue. -/
theorem mem_of_follower {p : Option Nat} (h : Chained s) (hp : ∀ y, p = some y → y ∈ s.queue q)
    (hx : follower s q p = some x) : x ∈ s.queue q := by
  cases p with
  | none => exact mem_of_end h (.inl hx)
  | some y => exact mem_of_link h (hp y rfl) (.inr hx)

/-! ## Following a queue -/

/-- The code finds the links of thread slot `t` in the queue where the specification has them. -/
def Follows (a : ObjectTable) (s : State) (q : Queue) (t : Nat) : Prop :=
  (s.waitAt t).kind ≠ .none ∧ ∀ i, q = .waiters i → (s.waitAt t).kind = .waitSet →
    ∀ p < 4, ∀ x, s.registrationAt t p = some x → x.source.names i = true →
      x.source.object = ownRef a .notification i

/-- A write of queues keeps what a walk follows. -/
theorem Follows.core (h : SameCore s s') (hf : Follows a s q t) : Follows a s' q t := by
  refine ⟨by rw [h.kind]; exact hf.1, fun i hq hk p hp x hx hn => ?_⟩
  have hs := h.sources t p
  rw [hx] at hs
  obtain ⟨y, hy, (e : y.source = x.source)⟩ := Option.map_eq_some_iff.1 hs.symm
  rw [← e] at hn ⊢
  exact hf.2 i hq ((h.kind t).symm.trans hk) p hp y hy hn

/-- A thread follows each of its queues, whether it has joined it or not: in a waiter queue
because the notifications that waiting threads wait on are live. -/
theorem follows_of_queue (h : Chained s) (hn : q ≠ .deadlines → NoticesCurrent s)
    (ht : q ∈ s.queuesOf t) : Follows s.table s q t := by
  have hk := kind_of_mem_queuesOf ht
  refine ⟨hk, fun i hq hw p hp x hx hi => ?_⟩
  obtain ⟨h1, h2⟩ := names_iff.1 hi
  have hl := (hn (by rw [hq]; nofun) t (h.threads ▸ lt_of_kind hk)).2 hw p hp x hx h1
  have he := (present_of_resolve (p := .notification) rfl hl).1
  rwa [h2] at he

/-! ## The place of a new wait -/

/-- The place of a new wait in the deadline table, and the wait after it, are the same before and
after its record is written. -/
theorem table_opened {k : WaitKind} {src : Option ObjectRef} {es : List EntryRef} {d : UInt64}
    (h : Chained s) (hk : (s.waitAt t).kind = .none) (e : UInt64) :
    (opened s t k src es d).placeOf e = s.placeOf e ∧
      follower (opened s t k src es d) .deadlines (s.placeOf e) =
        follower s .deadlines (s.placeOf e) := by
  have hn : t ∉ s.queue .deadlines := fun hq => by
    have := h.member _ t hq
    rw [queuesOf_of_none hk] at this; cases this
  have hw : ∀ x ∈ s.queue .deadlines, (opened s t k src es d).waitAt x = s.waitAt x :=
    fun x hx => waitAt_opened_ne (ne_of_mem_of_not_mem hx hn)
  obtain ⟨h1, -, -, h4, -⟩ := modifyWait_frame s t (started · k src es d)
  have hq : (opened s t k src es d).queue .deadlines = s.queue .deadlines := by
    refine queue_eq_of_chain ((h.chain .deadlines).congr h4 fun x hx => ?_) fun x hx => ?_
    · simp only [State.links, hw x hx]
    · rw [show (opened s t k src es d).threadCapacity = s.threadCapacity from
        congrArg (·.objects.capacity .thread) h1]
      exact h.lt hx
  constructor
  · unfold State.placeOf
    rw [hq, List.filter_congr fun x hx => by rw [hw x hx]]
  · cases hp : s.placeOf e with
    | none => exact congrArg Ends.first h4
    | some y =>
      have hy := (List.mem_filter.1 (List.mem_of_getLast? hp)).1
      exact congrArg (·.deadlines.next) (hw y hy)

/-! ## A linked queue of any state -/

/-- A fresh thread slot has no links. -/
theorem links_fresh (h : s.threadAt t = .fresh) (q : Queue) : s.links q t = .none := by
  cases q <;> simp [State.links, State.waitAt, h, ThreadSlot.fresh, WaitRecord.fresh]

/-- A neighbour of a thread in a linked queue is a thread slot that has the queue among its
queues. It takes no well-formed state. -/
theorem neighbour_of_linked (h : s.linked q = true) (hl : s.threads.length = s.threadCapacity)
    (ht : t < s.threadCapacity) (hq : q ∈ s.queuesOf t)
    (hx : (s.links q t).prev = some x ∨ (s.links q t).next = some x) :
    x < s.threadCapacity ∧ q ∈ s.queuesOf x := by
  obtain ⟨l, r, e⟩ := List.append_of_mem ((mem_queue_of_linked h ht).2 hq)
  have hc := chain_of_linked h
  have hm : x ∈ s.queue q ∧ s.links q x ≠ .none := by
    rw [hc.links l t r e] at hx
    rcases hx with hx | hx
    · obtain ⟨l', rfl⟩ := List.getLast?_eq_some_iff.1 hx
      have := hc.links l' x (t :: r) (by rw [e, List.append_assoc]; rfl)
      exact ⟨by rw [e]; simp, by rw [this]; exact fun h => nomatch congrArg Links.next h⟩
    · obtain ⟨r', rfl⟩ := List.head?_eq_some_iff.1 hx
      have := hc.links (l ++ [t]) x r' (by rw [e, List.append_assoc]; rfl)
      refine ⟨by rw [e]; simp, ?_⟩
      rw [this, List.getLast?_concat]
      exact fun h => nomatch congrArg Links.prev h
  have hlt : x < s.threadCapacity := hl ▸ Decidable.byContradiction fun hn =>
    hm.2 (links_fresh (threadAt_of_le (Nat.not_lt.1 hn)) q)
  exact ⟨hlt, (mem_queue_of_linked h hlt).1 hm.1⟩

end Krepi.Proofs.Waits.Refinement.SpecLemmas
