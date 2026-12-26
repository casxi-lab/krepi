module

public import Krepi.Statements.Waits.WriteSets
public import Krepi.Proofs.Waits.Refinement.ViewLemmas
public import Krepi.Proofs.Waits.Refinement.FollowsSpecLemmas
import Krepi.Proofs.Objects.TableLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Waits: a view that stands for a state

`Shows a V₀ V s` says that the view `V` of the records of the code stands for the state `s` over
the object table `a`, which no write changes, and that each record of `V` is the one of the view
`V₀` before the entry or that of a present object. It is `StateRepr` without the copies and the
buffer (`shows_of_repr`), split into one condition for each slot (`WaitShows`, `SetShows`,
`NoticeShows`), so that a write is a fact about one slot.

The reads follow: the record of a thread that waits (`Shows.waiting`), the wait, the registrations
and the notification of a present reference (`waitOf`, `held`, `noticeOf`, `positionOf`), and the
links, the ends and the keys of a queue (`links`, `ends`, `after`, `linkKeys`). A queue of the code
is that of the specification at the slot of its object, which has to be present (`Known`), and a
thread whose links are read `Follows` it. No read takes a well-formed state.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open KrepiGen.Waits
open Krepi.Spec.Objects (ObjectTable Pool)
open Krepi.Spec.Waits
open Krepi.Statements Krepi.Statements.Waits
open Krepi.Statements.Waits.Objects (refOf keyOf)
open Krepi.Proofs.Objects.Refinement (word32_toNat word32_ofNat_iff)
open Krepi.Proofs.Waits.WaitStateLemmas Krepi.Proofs.Waits.WaitCoreLemmas
open Krepi.Proofs.Waits.Refinement.SpecLemmas Krepi.Proofs.Waits.Refinement.ViewLemmas

namespace Krepi.Proofs.Waits.Refinement.ShowsLemmas

/-! ## Present references -/

/-- `r` is the reference of the object that slot `i` of the pool `p` holds now. -/
abbrev Present (a : ObjectTable) (p : Pool) (i : Nat) (r : objects.ObjectRef) : Prop :=
  refOf r = ownRef a p i ∧ liveSlot a p i = true

section Present

variable {a : ObjectTable} {p : Pool} {i : Nat} {r r' : objects.ObjectRef}

theorem present_lt (h : Present a p i r) : i < a.capacity p := by
  obtain ⟨x, hx, -⟩ := (Option.any_eq_true ..).1 h.2
  exact (Krepi.Proofs.Objects.slot?_eq_some_iff.1 hx).1

theorem present_slot (h : Present a p i r) : r.slot.val = i := by
  have hs := word32_ofNat_iff.1 (congrArg Krepi.Spec.Objects.ObjectRef.slot h.1)
  rwa [Nat.mod_eq_of_lt ((present_lt h).trans (Krepi.Proofs.Objects.capacity_lt a p))] at hs

theorem present_inj (h : Present a p i r) (h' : Present a p i r') : r = r' :=
  refOf_inj.1 (h.1.trans h'.1.symm)

/-- A reference that resolves is present in its slot. -/
theorem present_of_isOk {k : Krepi.Spec.Objects.Kind} (hk : k.pool? = some p)
    (h : isOk (a.resolve (refOf r) k) = true) : Present a p r.slot.val r :=
  word32_toNat r.slot ▸ present_of_resolve hk h

end Present

/-! ## The relation -/

/-- The second cell of the entries is empty when the first one is. -/
def Packed (x : waits.Wait) : Prop :=
  x.entries.val.getD 0 none = none → x.entries.val.getD 1 none = none

/-- A wait set registers no notification twice and has no links. -/
def Settles (y : waits.WaitSet) : Prop :=
  let held := fun (p : Nat) => y.positions.val[p]?.bind (·.held)
  (∀ p q x z, held p = some x → held q = some z → x.source.kind = .Notification →
    z.source.kind = .Notification → x.source.object = z.source.object → p = q) ∧
  ∀ p x, held p = some x → x.links = UNLINKED

/-- The wait record `x` of slot `i`, `x₀` before the entry, stands for `u`. -/
structure WaitShows (a : ObjectTable) (i : Nat) (x₀ x : waits.WaitRecord) (u : WaitRecord) :
    Prop where
  eq : (if Present a .thread i x.wait.thread then waitVal x else .fresh) = u
  packed : Present a .thread i x.wait.thread → Packed x.wait
  kept : x = x₀ ∨ Present a .thread i x.wait.thread

/-- The wait set `y` of slot `i`, `y₀` before the entry, stands for the positions `l`. -/
structure SetShows (a : ObjectTable) (i : Nat) (y₀ y : waits.WaitSet)
    (l : List (Option Registration)) : Prop where
  eq : (if Present a .thread i y.thread then setVal y else [none, none, none, none]) = l
  stale : ¬Present a .thread i y.thread → Settles y
  kept : y = y₀ ∨ Present a .thread i y.thread

/-- The notification `n` of slot `i`, `n₀` before the entry, stands for `v`. -/
structure NoticeShows (a : ObjectTable) (i : Nat) (n₀ n : waits.Notification) (v : Notification) :
    Prop where
  eq : (if Present a .notification i n.object then noticeVal n else .cleared) = v
  kept : n = n₀ ∨ Present a .notification i n.object

/-- The view `V`, `V₀` before the entry, stands for the state `s` over the object table `a`. -/
structure Shows (a : ObjectTable) (V₀ V : View) (s : State) : Prop where
  table : s.table = a
  threads_le : a.capacity .thread ≤ 256
  threads_len : s.threads.length = a.capacity .thread
  notices_le : a.capacity .notification ≤ 256
  notices_len : s.notifications.length = a.capacity .notification
  wait : ∀ i, WaitShows a i (V₀.wait i) (V.wait i) (s.waitAt i)
  set : ∀ i, SetShows a i (V₀.set i) (V.set i) (s.threadAt i).registrations
  notice : ∀ i, NoticeShows a i (V₀.notice i) (V.notice i) (s.notificationAt i)
  deadlines : endsOf V.ends = s.deadlines

/-- The representation of a state is this relation, but for the copies and the buffer. -/
theorem shows_of_repr {w : waits.Waits} {wc : waits.WaitCopies} {t : objects.ObjectTable}
    {ws : objects.WriteSet} {B : Krepi.Spec.Objects.WriteSet} {s : State}
    (h : StateRepr w wc t ws B s) : Shows s.table (viewOf w wc) (viewOf w wc) s where
  table := rfl
  threads_le := h.threads_le
  threads_len := h.threads_len
  notices_le := h.notifications_le
  notices_len := h.notifications_len
  wait i := ⟨h.wait_eq i, h.entries_packed i, .inl rfl⟩
  set i := ⟨h.registrations_eq i, h.stale_sets i, .inl rfl⟩
  notice i := ⟨h.notification_eq i, .inl rfl⟩
  deadlines := h.deadlines_eq

section Slot

variable {a : ObjectTable} {i : Nat}

/-- The record of a present thread stands for its value. -/
theorem WaitShows.of_present {x₀ x : waits.WaitRecord} {u : WaitRecord}
    (hx : Present a .thread i x.wait.thread) (hv : waitVal x = u) (hp : Packed x.wait) :
    WaitShows a i x₀ x u :=
  ⟨(ite_eq_left hx).trans hv, fun _ => hp, .inr hx⟩

/-- The wait set of a present thread stands for its value. -/
theorem SetShows.of_present {y₀ y : waits.WaitSet} {l : List (Option Registration)}
    (hy : Present a .thread i y.thread) (hv : setVal y = l) : SetShows a i y₀ y l :=
  ⟨(ite_eq_left hy).trans hv, fun hn => absurd hy hn, .inr hy⟩

/-- The record of a present notification stands for its value. -/
theorem NoticeShows.of_present {n₀ n : waits.Notification} {v : Notification}
    (hn : Present a .notification i n.object) (hv : noticeVal n = v) : NoticeShows a i n₀ n v :=
  ⟨(ite_eq_left hn).trans hv, .inr hn⟩

end Slot

/-! ## Queues -/

/-- A queue of the code as that of the specification, by the slot of its object. -/
def queueOf : waits.Queue → Queue
  | .Waiters o => .waiters o.slot.val
  | .Direct o => .direct o.slot.val
  | .Deadlines => .deadlines

/-- The notification of a queue is present in its slot. -/
def Known (a : ObjectTable) : waits.Queue → Prop
  | .Waiters o | .Direct o => Present a .notification o.slot.val o
  | .Deadlines => True

/-- The key of a neighbour in a queue is that of the specification. -/
theorem itemKey_neighbour (q : waits.Queue) (n : Option U32) :
    itemKey ((queueOf q).neighbour (n.map (·.val))) = keyOf (neighbour q n) := by
  cases q <;> cases n <;> rfl

/-! ## Reads -/

namespace Shows

variable {a : ObjectTable} {V₀ V : View} {s : State} {t i : Nat} {r o : objects.ObjectRef}
  {q : waits.Queue}

/-- A record that differs from that of a new thread is that of the present thread. -/
theorem recorded (h : Shows a V₀ V s) (hn : s.waitAt t ≠ .fresh) :
    Present a .thread t (V.wait t).wait.thread ∧ waitVal (V.wait t) = s.waitAt t ∧
      Packed (V.wait t).wait := by
  have he := (h.wait t).eq
  split at he
  · next hp => exact ⟨hp, he, (h.wait t).packed hp⟩
  · exact absurd he.symm hn

/-- The record of a thread that waits is that of the present thread. -/
theorem waiting (h : Shows a V₀ V s) (hk : (s.waitAt t).kind ≠ .none) :
    Present a .thread t (V.wait t).wait.thread ∧ waitVal (V.wait t) = s.waitAt t ∧
      Packed (V.wait t).wait :=
  h.recorded fun e => hk (by rw [e]; rfl)

/-- The record of a thread that waits names its own slot. -/
theorem own_slot (h : Shows a V₀ V s) (hk : (s.waitAt t).kind ≠ .none) :
    (V.wait t).wait.thread.slot.val = t := present_slot (h.waiting hk).1

/-- The code and the state agree on the threads that wait on their wait sets. -/
theorem onSet_kind (h : Shows a V₀ V s) (hk : (s.waitAt t).kind ≠ .none) :
    onSet (V.wait t).wait.kind = ((s.waitAt t).kind == .waitSet) := by
  rw [← onSet_waitKindOf, ← (h.waiting hk).2.1]; rfl

/-- The wait of a present thread, but for the links of its record beside it. -/
theorem waitOf (h : Shows a V₀ V s) (hr : Present a .thread t r) :
    waitVal ⟨V.waitOf r, UNLINKED⟩ = { s.waitAt t with queue := .none } := by
  have he := (h.wait t).eq
  unfold View.waitOf
  rw [present_slot hr]
  by_cases hp : refOf (V.wait t).wait.thread = refOf r
  · rw [ite_eq_left (show Present a .thread t _ from ⟨hp.trans hr.1, hr.2⟩)] at he
    simp only [hp, ↓reduceIte]
    rw [← he]; rfl
  · rw [ite_eq_right fun hn => hp (hn.1.trans hr.1.symm)] at he
    simp only [hp, ↓reduceIte]
    rw [← he]; rfl

/-- The wait of a thread that waits is that of its slot. -/
theorem waitOf_waiting (h : Shows a V₀ V s) (hr : Present a .thread t r)
    (hk : (s.waitAt t).kind ≠ .none) : V.waitOf r = (V.wait t).wait := by
  have hp := present_inj (h.waiting hk).1 hr
  simp only [View.waitOf, present_slot hr, hp, ↓reduceIte]

/-- The registrations of a present thread, whether or not it has a wait record. -/
theorem held_list (h : Shows a V₀ V s) (hr : Present a .thread t r) :
    (s.threadAt t).registrations =
      [V.held r 0, V.held r 1, V.held r 2, V.held r 3].map (·.map registrationOf) := by
  have he := (h.set t).eq
  unfold View.held heldIn
  rw [present_slot hr, ← he]
  by_cases hp : refOf (V.set t).thread = refOf r
  · rw [ite_eq_left (show Present a .thread t _ from ⟨hp.trans hr.1, hr.2⟩)]
    simp only [hp, ↓reduceIte, setVal]
    have hl : (V.set t).positions.val.length = 4 := (V.set t).positions.property
    generalize (V.set t).positions.val = l at hl ⊢
    match l, hl with
    | [_, _, _, _], _ => rfl
  · rw [ite_eq_right fun hn => hp (hn.1.trans hr.1.symm)]
    simp only [hp, ↓reduceIte]; rfl

/-- What a present thread has registered at a position. -/
theorem held (h : Shows a V₀ V s) (hr : Present a .thread t r) (p : Nat) :
    (V.held r p).map registrationOf = s.registrationAt t p := by
  rw [State.registrationAt, h.held_list hr]
  match p with
  | 0 | 1 | 2 | 3 => rfl
  | p + 4 =>
    have hn : V.held r (p + 4) = none :=
      Option.eq_none_iff_forall_ne_some.2 fun z hz => by have := (heldIn_some hz).1; omega
    rw [hn]; rfl

/-- The fields of a present notification. -/
theorem noticeOf (h : Shows a V₀ V s) (ho : Present a .notification i o) :
    noticeVal (V.noticeOf o) = s.notificationAt i := by
  have he := (h.notice i).eq
  unfold View.noticeOf
  rw [present_slot ho]
  by_cases hp : refOf (V.notice i).object = refOf o
  · rw [ite_eq_left (show Present a .notification i _ from ⟨hp.trans ho.1, ho.2⟩)] at he
    simp only [hp, ↓reduceIte]
    exact he
  · rw [ite_eq_right fun hn => hp (hn.1.trans ho.1.symm)] at he
    simp only [hp, ↓reduceIte]
    rw [← he]; rfl

/-- The position that registers an object, compared by its whole reference. -/
theorem positionOf (h : Shows a V₀ V s) (hr : Present a .thread t r) (k : waits.SourceKind)
    (o : objects.ObjectRef) : V.positionOf r k o =
      (s.positionsWith t fun x => x.kind == sourceKindOf k && x.object == refOf o).head? := by
  refine Eq.trans ?_ (List.head?_filter ..).symm
  refine congrArg (List.find? · (List.range 4)) (funext fun p => ?_)
  rw [← h.held hr]
  cases V.held r p with
  | none => rfl
  | some y => obtain ⟨⟨k', _, _⟩, _⟩ := y; cases k' <;> cases k <;> rfl

/-- For a thread that follows the waiter queue of a notification the slot number is enough. -/
theorem position_eq (h : Shows a V₀ V s) (hr : Present a .thread t r)
    (ho : Present a .notification i o) (ht : Follows a s (.waiters i) t)
    (hk : (s.waitAt t).kind = .waitSet) :
    V.positionOf r .Notification o = s.positionOf t i := by
  rw [h.positionOf hr]
  refine congrArg List.head? (List.filter_congr fun p hp => ?_)
  cases hx : s.registrationAt t p with
  | none => rfl
  | some x =>
    rw [Option.any_some, Option.any_some, Bool.eq_iff_iff, Bool.and_eq_true, beq_iff_eq,
      beq_iff_eq, names_iff]
    refine and_congr_right fun h1 => ⟨fun h2 => ?_, fun h2 => ?_⟩
    · rw [h2]; exact (word32_toNat _).trans (present_slot ho)
    · exact (ht.2 i rfl hk p (mem_positions.1 hp) x hx (names_iff.2 ⟨h1, h2⟩)).trans ho.1.symm

/-- The links of a thread that follows a queue. -/
theorem links (h : Shows a V₀ V s) {t : U32} (hq : Known a q) (ht : Follows a s (queueOf q) t.val) :
    linksOf (V.links q t) = s.links (queueOf q) t.val := by
  obtain ⟨hp, hv, -⟩ := h.waiting ht.1
  cases q with
  | Direct o => exact congrArg WaitRecord.direct hv
  | Deadlines => exact congrArg WaitRecord.deadlines hv
  | Waiters o =>
    have hs := h.onSet_kind ht.1
    by_cases hk : (s.waitAt t.val).kind = .waitSet
    · have hb : ((s.waitAt t.val).kind == .waitSet) = true := beq_iff_eq.2 hk
      simp only [View.links, queueOf, State.links, View.regLinks, hs, hb, ↓reduceIte,
        h.position_eq hp hq ht hk]
      cases s.positionOf t.val o.slot.val with
      | none => rfl
      | some p =>
        simp only [Option.bind_some, ← h.held hp]
        cases V.held (V.wait t.val).wait.thread p <;> rfl
    · have hb : ((s.waitAt t.val).kind == .waitSet) = false := beq_eq_false_iff_ne.2 hk
      simp only [View.links, queueOf, State.links, hs, hb, Bool.false_eq_true, ↓reduceIte]
      exact congrArg WaitRecord.queue hv

theorem ends (h : Shows a V₀ V s) (hq : Known a q) : endsOf (V.endsIn q) = s.ends (queueOf q) := by
  cases q with
  | Waiters o => exact congrArg Notification.waiters (h.noticeOf hq)
  | Direct o => exact congrArg Notification.direct (h.noticeOf hq)
  | Deadlines => exact h.deadlines

/-- The place behind a thread that follows the queue, or before all. -/
theorem after (h : Shows a V₀ V s) (hq : Known a q) {p : Option U32}
    (hp : ∀ j, p = some j → Follows a s (queueOf q) j.val) :
    linksOf (V.after q p) = ⟨p.map (·.val), follower s (queueOf q) (p.map (·.val))⟩ := by
  cases p with
  | none => exact congrArg (fun e => Links.mk none e.first) (h.ends hq)
  | some j => exact congrArg (fun l => Links.mk (some j.val) l.next) (h.links hq (hp j rfl))

/-- The keys of the neighbours of a thread that follows a queue. -/
theorem linkKeys (h : Shows a V₀ V s) {t : U32} (hq : Known a q) (ht : Follows a s (queueOf q) t) :
    V.linkKeys q t = (s.unlinkKeys (queueOf q) t.val).map itemKey := by
  simp only [State.unlinkKeys, ← h.links hq ht, List.map_cons, List.map_nil, View.linkKeys]
  rw [← itemKey_neighbour, ← itemKey_neighbour]; rfl

end Shows

end Krepi.Proofs.Waits.Refinement.ShowsLemmas
