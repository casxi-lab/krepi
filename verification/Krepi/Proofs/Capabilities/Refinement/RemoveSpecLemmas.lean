module

public import Krepi.Proofs.Capabilities.Refinement.DeletionSpecLemmas
public import Krepi.Proofs.Capabilities.RemoveHoldsLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Capabilities.CapTableLemmas
import Krepi.Proofs.Capabilities.CapLinkLemmas
import Krepi.Proofs.Capabilities.CapTreeLemmas
import Krepi.Proofs.Objects.TableLemmas
import Krepi.Proofs.Objects.QuotaLemmas
import Krepi.Proofs.Objects.WriteSetLemmas
import Krepi.Proofs.Objects.ReleaseObjectLemmas

/-!
# Capabilities: the deletion of an entry in the order of the code

`State.remove` unlinks an entry, empties it, credits the process of the table
and drops the count of the object. The code makes the same changes in another
order and decides all of them on the state before the first. For the premises
`Removable` this module states:

- `remove_order`: the deletion is the credit; the four links in the order of
  `Around.unlink` and the end of the move of a reservation, each the update of
  one field at a reference that is none or live (`aroundOf_in`); the entry
  emptied (`emptied`); and then the drop of the count;
- the drop of the count by its cases, decided by `countAfter` and
  `releasedAfter` on the state before the deletion: `drop_none`,
  `drop_some`, `drop_release` and, for an owner that is not live,
  `drop_dead`, the one error of a deletion (`remove_result`);
- `mem_removeKeys`: the keys of the write set are the ten of `deletionKeys`;
- what a deletion that succeeds leaves: the live references (`live_remove`),
  the entries (`tables_remove`) and, of the object table, that it is
  well-formed, and that credits cover and owners are known when they did and
  were before (`remove_keeps`).
-/

@[expose] public section

open Krepi.Spec.Capabilities
open Krepi.Spec.Objects (Kind ObjectRef ObjectTable ObjectError Item Pool PerPool Slot Owner
  QuotaRecord Counts)
open Krepi.Proofs.Capabilities.CapTableLemmas Krepi.Proofs.Capabilities.CapFrameLemmas
open Krepi.Proofs.Capabilities.RemoveLemmas Krepi.Proofs.Capabilities.RemoveHoldsLemmas
open Krepi.Proofs.Objects

namespace Krepi.Proofs.Capabilities.Refinement

/-! ## The entries around the deleted one -/

/-- The source of the move that ends with its reservation `e`, named by `r`:
the entry that the first reference of its path names, while it is live with
`r` in its `moving`; none otherwise. -/
def sourceOf (s : State) (r : EntryRef) (e : Entry) : EntryRef :=
  if e.state = .reservedMove ∧ e.path.headD .none = s.nearest e.path ∧
      (if (s.nearest e.path).isNone then .none
        else s.liveOr (s.entryOf (s.nearest e.path)).moving) = r
  then s.nearest e.path else .none

/-- The entries around a deleted one that its deletion may write, each a
reference or none; `Around.In` says that each is none or live. -/
structure Around where
  previous : EntryRef
  next : EntryRef
  first : EntryRef
  last : EntryRef
  ancestor : EntryRef
  source : EntryRef

/-- The entries around the entry `e`, which `r` names, on the state before its
deletion. -/
def aroundOf (s : State) (r : EntryRef) (e : Entry) : Around :=
  ⟨s.liveOr e.previous, s.liveOr e.next, s.liveOr e.firstChild, s.liveOr e.lastChild,
    s.nearest e.path, sourceOf s r e⟩

namespace Around

/-- What the side before the entry points to after its deletion. -/
def head (n : Around) : EntryRef := if n.first.isNone then n.next else n.first

/-- What the side after the entry points to after its deletion. -/
def tail (n : Around) : EntryRef := if n.first.isNone then n.previous else n.last

/-- The first link: that of the previous sibling, or of the ancestor. -/
def linkHead (n : Around) (t : State) : State :=
  if n.previous.isNone then t.update n.ancestor ({ · with firstChild := n.head })
  else t.update n.previous ({ · with next := n.head })

/-- The second link: that of the first child. -/
def linkFirst (n : Around) (t : State) : State :=
  t.update n.first ({ · with previous := n.previous })

/-- The third link: that of the last child. -/
def linkLast (n : Around) (t : State) : State := t.update n.last ({ · with next := n.next })

/-- The fourth link: that of the next sibling, or of the ancestor. -/
def linkTail (n : Around) (t : State) : State :=
  if n.next.isNone then t.update n.ancestor ({ · with lastChild := n.tail })
  else t.update n.next ({ · with previous := n.tail })

/-- The four links in the order of the code. -/
def unlink (n : Around) (t : State) : State := n.linkTail (n.linkLast (n.linkFirst (n.linkHead t)))

/-- The source of the move made usable again. -/
def endMove (n : Around) (t : State) : State := t.update n.source ({ · with moving := .none })

/-- Each entry around is none or live in `t`. -/
structure In (n : Around) (t : State) : Prop where
  previous : n.previous.isNone = true ∨ t.live n.previous = true
  next : n.next.isNone = true ∨ t.live n.next = true
  first : n.first.isNone = true ∨ t.live n.first = true
  last : n.last.isNone = true ∨ t.live n.last = true
  ancestor : n.ancestor.isNone = true ∨ t.live n.ancestor = true
  source : n.source.isNone = true ∨ t.live n.source = true

theorem In.congr {n : Around} {s t : State} (h : n.In s) (hl : t.live = s.live) : n.In t := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  constructor <;> rw [hl] <;> assumption

variable (n : Around) (t : State)

theorem linkHead_live : (n.linkHead t).live = t.live := by
  unfold linkHead; split <;> exact live_upd fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem linkFirst_live : (n.linkFirst t).live = t.live :=
  live_upd fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem linkLast_live : (n.linkLast t).live = t.live :=
  live_upd fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem linkTail_live : (n.linkTail t).live = t.live := by
  unfold linkTail; split <;> exact live_upd fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem unlink_live : (n.unlink t).live = t.live := by
  unfold unlink; rw [linkTail_live, linkLast_live, linkFirst_live, linkHead_live]

theorem endMove_live : (n.endMove t).live = t.live :=
  live_upd fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Around

variable {s t : State} {p i : Nat} {e : Entry} {item : Item} {q : Pool} {sl : Slot} {w : Owner}

theorem remove_liveOr_isNone (s : State) (r : EntryRef) : (s.liveOr r).isNone = !s.live r := by
  cases h : s.live r
  · simp only [State.liveOr, h, Bool.false_eq_true, ite_false]; rfl
  · simp only [State.liveOr, h, ite_true, (live_iff.1 h).1, Bool.not_true]

/-- The source is the nearest live ancestor or none. -/
theorem sourceOf_cases (s : State) (r : EntryRef) (e : Entry) :
    sourceOf s r e = s.nearest e.path ∨ sourceOf s r e = .none := by
  unfold sourceOf
  exact Or.imp (fun h => ite_eq_left h) (fun h => ite_eq_right h) (Decidable.em _)

/-- The entries around the deleted one are none or live. -/
theorem aroundOf_in (s : State) (r : EntryRef) (e : Entry) : (aroundOf s r e).In s := by
  have h : ∀ q, (s.liveOr q).isNone = true ∨ s.live (s.liveOr q) = true := fun q => by
    rw [live_liveOr, remove_liveOr_isNone]
    cases s.live q
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hn := CapLinkLemmas.nearest_isNone_or_live s e.path
  refine ⟨h _, h _, h _, h _, hn, ?_⟩
  show (sourceOf s r e).isNone = true ∨ s.live (sourceOf s r e) = true
  rcases sourceOf_cases s r e with h' | h' <;> rw [h']
  · exact hn
  · exact Or.inl rfl

/-- The tables after the links, the end of the move and the emptying of the
entry `e` of slot `i` of table `p`, written on `t`. -/
def emptied (s : State) (p i : Nat) (e : Entry) (t : State) : State :=
  ((aroundOf s (e.ref p i) e).endMove ((aroundOf s (e.ref p i) e).unlink t)).setEntry p i e.deleted

theorem remove_unlink (r : EntryRef) (hl : s.live e.lastChild = s.live e.firstChild) :
    s.unlink e = (aroundOf s r e).unlink s := by
  unfold State.unlink Around.unlink Around.linkHead Around.linkFirst Around.linkLast
    Around.linkTail Around.head Around.tail aroundOf
  have hu : ∀ (t : State) (f : Entry → Entry), t.update .none f = t := fun t f =>
    update_of_not_live f (not_live_none t)
  simp only [remove_liveOr_isNone, live_liveOr]
  cases hp : s.live e.previous <;> cases hf : s.live e.firstChild <;>
    cases hn : s.live e.next <;>
    simp [State.liveOr, hp, hf, hn, hl, hu]

theorem remove_rmState (h : At s p i e) (hl : s.live e.lastChild = s.live e.firstChild) :
    rmState s p i e = (aroundOf s (e.ref p i) e).endMove ((aroundOf s (e.ref p i) e).unlink s) := by
  rw [← remove_unlink _ hl]
  have hk := kept_unlink s e
  unfold rmState
  show _ = (s.unlink e).update (sourceOf s (e.ref p i) e) _
  by_cases hm : e.state = .reservedMove
  · cases hs : s.live (e.path.headD .none)
    · have h1 : ∀ f, (s.unlink e).update (e.path.headD .none) f = s.unlink e := fun f =>
        update_of_not_live f (by rw [hk.live]; exact hs)
      rw [h1, ite_self]
      by_cases ha : e.path.headD .none = s.nearest e.path
      · rcases sourceOf_cases s (e.ref p i) e with h2 | h2 <;> rw [h2]
        · rw [← ha, h1]
        · exact (update_of_not_live _ (not_live_none _)).symm
      · unfold sourceOf
        rw [ite_eq_right fun hc => ha hc.2.1]
        exact (update_of_not_live _ (not_live_none _)).symm
    · have hn : s.nearest e.path = e.path.headD .none := by
        cases hp : e.path with
        | nil => rw [hp] at hs; simp [not_live_none] at hs
        | cons x xs => rw [hp] at hs; simp only [List.headD_cons] at hs ⊢; simp [State.nearest, hs]
      have hs' : (s.unlink e).live (e.path.headD .none) = true := by rw [hk.live]; exact hs
      have hd : ((s.unlink e).deref? (e.path.headD .none)).any (·.moving == e.ref p i) =
          ((s.entryOf (e.path.headD .none)).moving == e.ref p i) := by
        obtain ⟨x, hx, -, -, -, hx'⟩ := live_cell hs'
        rw [hx, ← hx', unlink_entryOf hs]
        simp only [Option.any_some, (keep_unlinkEntry s e _ _).2]
      unfold sourceOf
      rw [hd, hn]
      by_cases hc : (s.entryOf (e.path.headD .none)).moving = e.ref p i
      · simp only [hm, hc, (live_iff.1 hs).1, liveOr_of_live h.live, beq_self_eq_true, Bool.and_self,
          Bool.false_eq_true, ite_true, ite_false, and_self]
      · have hc' : s.liveOr (s.entryOf (e.path.headD .none)).moving ≠ e.ref p i := by
          intro h'
          have hq := live_liveOr s (s.entryOf (e.path.headD .none)).moving
          rw [h', h.live] at hq
          rw [liveOr_of_live hq.symm] at h'; exact hc h'
        simp only [hc', (live_iff.1 hs).1, beq_eq_false_iff_ne.2 hc, Bool.and_false,
          Bool.false_eq_true, ite_false, and_false, update_of_not_live _ (not_live_none _)]
  · unfold sourceOf
    simp only [beq_eq_false_iff_ne.2 hm, Bool.false_and, Bool.false_eq_true, ite_false, hm,
      false_and, update_of_not_live _ (not_live_none _)]

/-! ## The credit and the order of the writes -/

/-- `t` has the object table of `s` after the credit of one capability slot to
the process of table `p`, and the counts of `s`. -/
structure Credited (s t : State) (p : Nat) : Prop where
  objects : ∃ sl r, s.objects.slot? .process p = some sl ∧
    sl.record.credit .capabilitySlots 1 .ordinary = .ok r ∧
    t.objects = s.objects.setSlot .process p { sl with record := r }
  counts : t.counts = s.counts

theorem remove_update_with (s : State) (o : ObjectTable) (c : PerPool (List Nat)) (r : EntryRef)
    (f : Entry → Entry) : State.update { s with objects := o, counts := c } r f =
      { s.update r f with objects := o, counts := c } := by
  cases hl : s.live r
  · rw [update_of_not_live f hl]
    exact update_of_not_live (s := { s with objects := o, counts := c }) f hl
  · obtain ⟨e, hd, hu⟩ := update_of_live f hl
    obtain ⟨e', hd', hu'⟩ := update_of_live (s := { s with objects := o, counts := c }) f hl
    rw [hu, hu', Option.some.inj (hd'.symm.trans hd)]; rfl

theorem emptied_with (s : State) (p i : Nat) (e : Entry) (t : State) (o : ObjectTable)
    (c : PerPool (List Nat)) : emptied s p i e { t with objects := o, counts := c } =
      { emptied s p i e t with objects := o, counts := c } := by
  unfold emptied Around.endMove Around.unlink Around.linkHead Around.linkFirst Around.linkLast
    Around.linkTail
  cases (aroundOf s (e.ref p i) e).previous.isNone <;>
    cases (aroundOf s (e.ref p i) e).next.isNone <;>
    simp only [Bool.false_eq_true, ite_true, ite_false, remove_update_with] <;> rfl

/-- The links, the end of the move and the emptying change only the tables. -/
theorem emptied_frame (s : State) (p i : Nat) (e : Entry) (t : State) :
    (emptied s p i e t).objects = t.objects ∧ (emptied s p i e t).counts = t.counts :=
  have h := emptied_with s p i e t t.objects t.counts
  ⟨(congrArg State.objects h).trans rfl, (congrArg State.counts h).trans rfl⟩

theorem credited_emptied (h : Credited s t p) (i : Nat) (e : Entry) :
    Credited s (emptied s p i e t) p := by
  obtain ⟨⟨sl, r, h1, h2, h3⟩, h4⟩ := h
  exact ⟨⟨sl, r, h1, h2, (emptied_frame s p i e t).1.trans h3⟩, (emptied_frame s p i e t).2.trans h4⟩

/-- The credit of a deletion succeeds, since the usage covers the entry. -/
theorem credit_succeeds (h : At s p i e) (hu : s.UsageCovers) : ∃ s₁, s.credit p = .ok s₁ := by
  have hk := hu p (entry?_lt h.wf h.entry).1
  have h1 := h.filledIn_del p
  simp only [ite_true] at h1
  unfold State.usageOk at hk
  unfold State.credit State.withRecord
  cases hs : s.objects.slot? .process p with
  | none => rw [hs] at hk; simp only [beq_iff_eq] at hk; omega
  | some sl =>
    rw [hs] at hk; simp only [decide_eq_true_eq] at hk
    have hr := credit_ordinary_ok.2 ⟨show (1 : UInt64).toNat ≤
      (sl.record.get .capabilitySlots).ordinary.toNat by rw [UInt64.toNat_one]; omega, rfl⟩
    simp only [hr]; exact ⟨_, rfl⟩

/-- The deletion of `e` in the order of the code: the credit, which succeeds,
the links, the end of the move and the entry emptied, and the count. -/
theorem remove_order (h : Removable s p i e) :
    ∃ s₁, s.credit p = .ok s₁ ∧ s₁.tables = s.tables ∧ Credited s s₁ p ∧
      s.remove p i = (emptied s p i e s₁).dropCount e := by
  obtain ⟨s₁, h1⟩ := credit_succeeds h.toAt h.usage
  obtain ⟨sl, r, hsl, hr, hs₁⟩ := credit_ok h1
  have hl : s.live e.lastChild = s.live e.firstChild := by
    have hf := CapTreeLemmas.linkOk_iff.1 (h.links _ h.mem h.filled)
    have hn : ∀ q : EntryRef, q.isNone = true ∨ s.live q = true → s.live q = !q.isNone := by
      rintro q (hq | hq)
      · simp only [State.live, hq, Bool.not_true, Bool.false_and]
      · rw [hq, (live_iff.1 hq).1, Bool.not_false]
    rw [hn _ hf.lastLive, hn _ hf.firstLive, hf.ends]
  refine ⟨s₁, h1, by rw [hs₁], ⟨⟨sl, r, hsl, hr, by rw [hs₁]⟩, by rw [hs₁]⟩, ?_⟩
  have h2 : s.remove p i = (delState s p i e).credit p >>= fun s3 => s3.dropCount e := by
    unfold State.remove
    rw [h.entry]
    simp only [h.filled, Bool.not_true, Bool.false_eq_true, ite_false]
    rfl
  have ho : (delState s p i e).objects = s.objects := (kept_rmState s p i e).objects
  have h3 : (delState s p i e).credit p =
      .ok { delState s p i e with objects := s.objects.setSlot .process p { sl with record := r } } := by
    unfold State.credit State.withRecord
    rw [ho, hsl]; simp only [hr]
  have h4 : delState s p i e = emptied s p i e s := by
    unfold delState emptied; rw [remove_rmState h.toAt hl]
  have h5 := emptied_with s p i e s (s.objects.setSlot .process p { sl with record := r }) s.counts
  rw [h2, h3, hs₁, h5, h4, ← (emptied_frame s p i e s).2]
  rfl

/-- A live reference to the place of a removable entry is the reference of
that entry. -/
theorem removable_ref {r : EntryRef} (h : Removable s r.process.toNat r.slot.toNat e)
    (hr : s.live r = true) :
    r = e.ref r.process.toNat r.slot.toNat := h.eq_of_live hr rfl rfl

/-! ## The count of the object -/

/-- The count of the object of `e` after the deletion of `e`: none for a reply,
which counts for no object, and for an object that is not live. -/
def countAfter (s : State) (e : Entry) : Option Nat :=
  match e.kind.pool?, s.objects.resolve e.object e.kind with
  | some q, .ok _ => some (s.countAt q e.object.slot.toNat - 1)
  | _, _ => none

/-- The item of the object of `e` when the deletion of `e` releases it: an
endpoint or a notification at the count 0. -/
def releasedAfter (s : State) (e : Entry) : Option Item :=
  if countAfter s e = some 0 then releasedItem? e.kind else none

/-- `e` is the last capability of the endpoint or notification in the slot
`sl` of pool `q`, which `w` owns: its deletion releases that object. -/
structure Releases (s : State) (e : Entry) (item : Item) (q : Pool) (sl : Slot) (w : Owner) : Prop where
  kind : e.kind = q.kind
  pool : e.kind.pool? = some q
  item : releasedItem? q.kind = some item
  count : s.countAt q e.object.slot.toNat ≤ 1
  object : s.objects.resolve e.object e.kind = .ok sl
  slot : s.objects.slot? q e.object.slot.toNat = some sl
  live : sl.liveAt e.object.generation = true
  owner : sl.owner? = some w

/-- The key of the record of an owner. -/
def ownerKey : Owner → Key
  | .kernel => .kernel
  | .process r => .record r.slot.toNat

/-- The state after a release and the count 0: slot `j` of pool `q` and the
counts of the pool are those that the release gave. -/
def releasedState (t : State) (q : Pool) (j : Nat) (sl : Slot) (c : Counts) : State :=
  State.setCount { t with objects := (t.objects.setSlot q j sl).setCounts q c } q j 0

/-- The credit of one item, ordinary, to the owner `w`. -/
def creditOwner (t : State) (item : Item) : Owner → Except CapabilityError State
  | .kernel =>
    match t.objects.kernel.credit item 1 .ordinary with
    | .ok k => .ok { t with objects := { t.objects with kernel := k } }
    | .error e => .error (.ofObject e)
  | .process r => t.withRecord r.slot.toNat (·.credit item 1 .ordinary)

theorem countAfter_some {n : Nat} : countAfter s e = some n ↔
    ∃ q sl, e.kind.pool? = some q ∧ s.objects.resolve e.object e.kind = .ok sl ∧
      n = s.countAt q e.object.slot.toNat - 1 := by
  unfold countAfter
  cases hq : e.kind.pool? <;> cases hr : s.objects.resolve e.object e.kind <;>
    simp [eq_comm]

/-- The pool of a released item. -/
theorem releasedItem_cases (h : releasedItem? q.kind = some item) :
    (q = .endpoint ∧ item = .endpoints) ∨ (q = .notification ∧ item = .notifications) := by
  cases q <;> cases h
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

theorem releases_of (h : releasedAfter s e = some item) : ∃ q sl w, Releases s e item q sl w := by
  unfold releasedAfter at h
  split at h
  · rename_i hn
    obtain ⟨q, sl, hq, hr, hc⟩ := countAfter_some.1 hn
    have hk : e.kind = q.kind := by cases hk : e.kind <;> rw [hk] at hq <;> cases hq <;> rfl
    obtain ⟨q', hq', -, hs, hl⟩ := resolve_ok hr
    rw [hq] at hq'; cases hq'
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 ((liveAt_iff _ _).1 hl).1
    exact ⟨q, sl, w, hk, hq, hk ▸ h, by omega, hr, hs, hl, hw⟩
  · cases h

theorem Releases.after (h : Releases s e item q sl w) :
    countAfter s e = some 0 ∧ releasedAfter s e = some item := by
  have hc : countAfter s e = some 0 :=
    countAfter_some.2 ⟨q, sl, h.pool, h.object, by have := h.count; omega⟩
  exact ⟨hc, by unfold releasedAfter; rw [hc, ite_eq_left rfl, h.kind, h.item]⟩

/-- The keys of a release: the counts of the pool and the record of the owner. -/
theorem Releases.keys (h : Releases s e item q sl w) :
    s.releaseKeys e = [.counts q, ownerKey w] := by
  unfold State.releaseKeys
  rw [h.pool, h.object, h.kind, h.item]
  simp only [h.count, h.owner, ite_true]
  cases w <;> rfl

/-- A deletion that releases nothing writes no key of a release. -/
theorem releaseKeys_nil (h : releasedAfter s e = none) : s.releaseKeys e = [] := by
  unfold State.releaseKeys
  split
  · rename_i q item sl hq hi hr
    split
    · rename_i hc
      have hn : countAfter s e = some 0 := countAfter_some.2 ⟨q, sl, hq, hr, by omega⟩
      unfold releasedAfter at h
      rw [hn, ite_eq_left rfl, hi] at h; cases h
    · rfl
  · rfl

/-! ## The object table after the credit -/

theorem remove_resolve_congr {o o' : ObjectTable} {r : ObjectRef} {k : Kind} (hk : k.pool? = some q)
    (hf : o'.first = o.first) (hs : o'.slot? q r.slot.toNat = o.slot? q r.slot.toNat) :
    o'.resolve r k = o.resolve r k := by
  have hn : o'.numberNat q = o.numberNat q := by simp only [ObjectTable.numberNat, hf]
  unfold ObjectTable.resolve
  simp only [hk, hn, hs]

theorem remove_resolve_intro {o : ObjectTable} {r : ObjectRef} {x : Slot}
    (hn : o.numberNat .process = r.pool.toNat) (hs : o.slot? .process r.slot.toNat = some x)
    (hl : x.liveAt r.generation = true) : o.resolve r .process = .ok x := by
  unfold ObjectTable.resolve
  simp only [Kind.pool?, hn, ne_eq, not_true_eq_false, ite_false, hs, hl, ite_true]

/-- An error of a resolution is not one of the write phase. -/
theorem resolve_error {o : ObjectTable} {r : ObjectRef} {k : Kind} {x : ObjectError}
    (h : o.resolve r k = .error x) (y : ObjectError) : CapabilityError.ofObject x ≠ .object y := by
  unfold ObjectTable.resolve at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; intro h'; cases h')

namespace Credited

theorem countAt (h : Credited s t p) (q : Pool) (j : Nat) : t.countAt q j = s.countAt q j := by
  unfold State.countAt; rw [h.counts]

/-- A slot keeps its state, its generation and its record but for the
capability slots. -/
theorem slot (h : Credited s t p) (q : Pool) (m : Nat) :
    (s.objects.slot? q m = none → t.objects.slot? q m = none) ∧
      ∀ x, s.objects.slot? q m = some x → ∃ r, t.objects.slot? q m = some { x with record := r } ∧
        ∀ item, item ≠ .capabilitySlots → r.get item = x.record.get item := by
  obtain ⟨sl, r, hs, hr, ho⟩ := h.objects
  rw [ho, slot?_setSlot, hs]
  by_cases hm : q = .process ∧ m = p
  · obtain ⟨rfl, rfl⟩ := hm
    simp only [hs, Option.isSome_some, and_self, ite_true]
    refine ⟨nofun, fun x hx => ⟨r, by cases hx; rfl, fun item hi => ?_⟩⟩
    cases hx; rw [(credit_ordinary_ok.1 hr).2, quota_get_set_ne _ _ hi]
  · rw [ite_eq_right fun h' => hm ⟨h'.1, h'.2.1⟩]
    exact ⟨id, fun x hx => ⟨x.record, hx, fun _ _ => rfl⟩⟩

theorem frame (h : Credited s t p) : t.objects.first = s.objects.first ∧
    t.objects.kernel = s.objects.kernel ∧
      ∀ q, q ≠ .process → ∀ j, t.objects.slot? q j = s.objects.slot? q j := by
  obtain ⟨sl, r, -, -, ho⟩ := h.objects
  rw [ho]
  exact ⟨setSlot_first _ _ _ _, setSlot_kernel _ _ _ _, fun q hq j => slot?_setSlot_ne _ (Or.inl hq)⟩

/-- A reference that resolves before the credit resolves after it, and one
that does not gives the same error. -/
theorem resolve (h : Credited s t p) (r : ObjectRef) (k : Kind) :
    (∀ x, s.objects.resolve r k = .ok x → ∃ y, t.objects.resolve r k = .ok y) ∧
      ∀ x, s.objects.resolve r k = .error x → t.objects.resolve r k = .error x := by
  unfold ObjectTable.resolve
  cases k.pool? with
  | none => exact ⟨nofun, fun _ h => h⟩
  | some q =>
    have hn : t.objects.numberNat q = s.objects.numberNat q := by
      simp only [ObjectTable.numberNat, h.frame.1]
    simp only [hn]
    by_cases hp : s.objects.numberNat q = r.pool.toNat
    rotate_left
    · simp only [hp, ne_eq, not_false_eq_true, ite_true]; exact ⟨nofun, fun _ h => h⟩
    · simp only [hp, ne_eq, not_true_eq_false, ite_false]
      cases hx : s.objects.slot? q r.slot.toNat with
      | none => rw [(h.slot _ _).1 hx]; exact ⟨nofun, fun _ h => h⟩
      | some y =>
        obtain ⟨r', hy, -⟩ := (h.slot _ _).2 y hx
        rw [hy]
        have hl : Slot.liveAt { y with record := r' } r.generation = y.liveAt r.generation := rfl
        simp only [hl]
        cases y.liveAt r.generation <;> simp only [Bool.false_eq_true, ite_true, ite_false]
        · exact ⟨nofun, fun _ h => h⟩
        · exact ⟨fun _ _ => ⟨_, rfl⟩, nofun⟩

end Credited

/-! ## The drop of the count by its cases -/

theorem dropCount_eq (hq : e.kind.pool? = some q)
    (hr : t.objects.resolve e.object e.kind = .ok sl) :
    t.dropCount e =
      match releasedItem? e.kind with
      | some item =>
        if t.countAt q e.object.slot.toNat ≤ 1 then
          (t.setCount q e.object.slot.toNat (t.countAt q e.object.slot.toNat - 1)).release q
            e.object item
        else .ok (t.setCount q e.object.slot.toNat (t.countAt q e.object.slot.toNat - 1))
      | none => .ok (t.setCount q e.object.slot.toNat (t.countAt q e.object.slot.toNat - 1)) := by
  unfold State.dropCount
  split
  · rename_i hk; rw [hk] at hq; cases hq
  · rename_i _ _ q' hq' _
    rw [hq] at hq'; cases hq'
    rw [hr]; rfl
  · rename_i h _; rw [hq] at h; cases h

/-- No count: the deletion ends with the entry emptied. -/
theorem drop_none (hc : Credited s t p) (hn : countAfter s e = none) : t.dropCount e = .ok t := by
  unfold State.dropCount
  split
  · rfl
  · rename_i _ _ q hq _
    cases hx : s.objects.resolve e.object e.kind with
    | ok x => rw [countAfter_some.2 ⟨q, x, hq, hx, rfl⟩] at hn; cases hn
    | error x => rw [(hc.resolve _ _).2 x hx]
  · rfl

/-- A count without a release: the deletion ends with the changed count. -/
theorem drop_some {p n : Nat} (hc : Credited s t p) (hn : countAfter s e = some n)
    (hr : releasedAfter s e = none) :
    ∃ q, e.kind.pool? = some q ∧ t.dropCount e = .ok (t.setCount q e.object.slot.toNat n) := by
  obtain ⟨q, sl, hq, hsl, rfl⟩ := countAfter_some.1 hn
  obtain ⟨sl', hsl'⟩ := (hc.resolve _ _).1 sl hsl
  refine ⟨q, hq, ?_⟩
  rw [dropCount_eq hq hsl', hc.countAt]
  split
  · rename_i item hi
    refine ite_eq_right fun hle => ?_
    unfold releasedAfter at hr
    rw [hn, show s.countAt q e.object.slot.toNat - 1 = 0 by omega, ite_eq_left rfl, hi] at hr
    cases hr
  · rfl

theorem releaseCopy_succeeds {r : ObjectRef} (c : Counts) (hl : sl.liveAt r.generation = true)
    (hp : q ≠ .process) (hd : q ≠ .deviceDirectory) :
    ∃ sl' c', ObjectTable.releaseCopy q r sl c = .ok (sl', c') := by
  unfold ObjectTable.releaseCopy
  simp only [hl, hp, hd, decide_false, Bool.false_and, Bool.not_true, Bool.false_eq_true, ite_false]
  split <;> exact ⟨_, _, rfl⟩

theorem Releases.ne (h : Releases s e item q sl w) :
    q ≠ .process ∧ q ≠ .deviceDirectory ∧ item ≠ .capabilitySlots := by
  rcases releasedItem_cases h.item with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- The effect of the release on the copies of the slot and of the counts: it
succeeds on the state after the credit, whose slot is that before it. -/
theorem release_succeeds (hc : Credited s t p) (h : Releases s e item q sl w) :
    t.objects.slot? q e.object.slot.toNat = some sl ∧ ∃ sl' c',
      ObjectTable.releaseCopy q e.object sl (t.objects.counts q) = .ok (sl', c') :=
  ⟨by rw [hc.frame.2.2 _ h.ne.1]; exact h.slot, releaseCopy_succeeds _ h.live h.ne.1 h.ne.2.1⟩

theorem remove_drop_eq (hc : Credited s t p) (h : Releases s e item q sl w) {sl' : Slot}
    {c' : Counts}
    (hr : ObjectTable.releaseCopy q e.object sl (t.objects.counts q) = .ok (sl', c')) :
    t.dropCount e =
      match w with
      | .kernel => creditOwner (releasedState t q e.object.slot.toNat sl' c') item .kernel
      | .process o =>
        match t.objects.resolve o .process with
        | .ok _ => creditOwner (releasedState t q e.object.slot.toNat sl' c') item (.process o)
        | .error x => .error (.ofObject x) := by
  obtain ⟨sl₁, h1⟩ := (hc.resolve _ _).1 sl h.object
  have hle : t.countAt q e.object.slot.toNat ≤ 1 := by rw [hc.countAt]; exact h.count
  have hi : releasedItem? e.kind = some item := by rw [h.kind]; exact h.item
  have hs : (t.setCount q e.object.slot.toNat 0).objects.slot? q e.object.slot.toNat = some sl :=
    (release_succeeds hc h).1
  have hr' : ObjectTable.releaseCopy q e.object sl
    ((t.setCount q e.object.slot.toNat 0).objects.counts q) = .ok (sl', c') := hr
  rw [dropCount_eq h.pool h1, hi, Nat.sub_eq_zero_of_le hle]
  simp only
  rw [ite_eq_left hle]
  unfold State.release
  rw [hs]
  simp only [hr', h.owner]
  cases w with
  | kernel => rfl
  | process o =>
    have hres : ((t.objects.setSlot q e.object.slot.toNat sl').setCounts q c').resolve o .process =
        t.objects.resolve o .process :=
      remove_resolve_congr (q := .process) rfl (setSlot_first _ _ _ _)
        (by rw [slot?_setCounts]; exact slot?_setSlot_ne _ (Or.inl h.ne.1.symm))
    simp only
    rw [← hres]
    rfl

/-- A release: the slot and the counts of the pool, the count 0 and the credit
of the owner, which succeeds, when the owner is the kernel domain or live. -/
theorem drop_release (hR : Removable s p i e) (hc : Credited s t p) (h : Releases s e item q sl w)
    (hw : ∀ r, w = .process r → ∃ x, s.objects.resolve r .process = .ok x) {sl' : Slot}
    {c' : Counts}
    (hr : ObjectTable.releaseCopy q e.object sl (t.objects.counts q) = .ok (sl', c')) :
    ∃ u, creditOwner (releasedState t q e.object.slot.toNat sl' c') item w = .ok u ∧
      t.dropCount e = .ok u := by
  have hcov : CreditCovers s.objects := hR.covers.resolve_right (by rw [h.keys]; simp)
  have hown := ownedIn_le_of_slot? h.slot h.owner
  have hone : ∀ r : QuotaRecord, 1 ≤ (r.get item).ordinary.toNat →
      ∃ r', r.credit item 1 .ordinary = .ok r' := fun r h1 =>
    ⟨_, credit_ordinary_ok.2 ⟨by rw [UInt64.toNat_one]; exact h1, rfl⟩⟩
  rw [remove_drop_eq hc h hr]
  cases w with
  | kernel =>
    have hk : (releasedState t q e.object.slot.toNat sl' c').objects.kernel = s.objects.kernel :=
      (setSlot_kernel _ _ _ _).trans hc.frame.2.1
    obtain ⟨k, hk'⟩ := hone s.objects.kernel (by have := (hcov q item h.item).1; omega)
    simp only [creditOwner, hk, hk']
    exact ⟨_, rfl, rfl⟩
  | process o =>
    obtain ⟨x, hx⟩ := hw o rfl
    obtain ⟨y, hy⟩ := (hc.resolve _ _).1 x hx
    obtain ⟨_, hq', -, hxs, -⟩ := resolve_ok hx
    cases hq'
    obtain ⟨r, hrs, hrg⟩ := (hc.slot _ _).2 x hxs
    obtain ⟨r', hr'⟩ := hone r (by
      rw [hrg _ h.ne.2.2]; have := (hcov q item h.item).2 o x hx; omega)
    have hk : (releasedState t q e.object.slot.toNat sl' c').objects.slot? .process o.slot.toNat =
        some { x with record := r } := by
      rw [← hrs]
      exact (slot?_setCounts _ _ _ _ _).trans (slot?_setSlot_ne _ (Or.inl h.ne.1.symm))
    simp only [hy, creditOwner, State.withRecord, hk, hr']
    exact ⟨_, rfl, rfl⟩

/-- A release for a process that is not live gives the error of its reference. -/
theorem drop_dead (hc : Credited s t p) {r : ObjectRef} (h : Releases s e item q sl (.process r))
    {x : ObjectError} (hx : s.objects.resolve r .process = .error x) :
    t.dropCount e = .error (.ofObject x) := by
  obtain ⟨-, sl', c', hr⟩ := release_succeeds hc h
  rw [remove_drop_eq hc h hr]
  simp only [(hc.resolve _ _).2 x hx]

/-! ## The keys of the write set -/

/-- The key of the entry of `r` or, for none, the record of table `p`, which
stands for each item that a deletion lacks. -/
def keyOr (p : Nat) (r : EntryRef) : Key := if r.isNone then .record p else r.key

/-- The ten keys of the deletion of `e` in the order of the code. -/
def deletionKeys (s : State) (p i : Nat) (e : Entry) : List Key :=
  let n := aroundOf s (e.ref p i) e
  [.entry p i, keyOr p n.previous, keyOr p n.next, keyOr p n.first, keyOr p n.last,
    keyOr p n.ancestor, .object ((objectKind e.kind).pool?.getD .process) e.object.slot.toNat,
    .record p] ++ if s.releaseKeys e = [] then [.record p, .record p] else s.releaseKeys e

/-- The object of a filled entry has a pool: its rights are not those of a VM
region, which has none. -/
theorem kind_pool (h : At s p i e) :
    ∃ q, (objectKind e.kind).pool? = some q ∧
      objectKey e.object e.kind = [.object q e.object.slot.toNat] := by
  have hs := h.wf.2.2.2.2 _ h.mem
  unfold Entry.shaped at hs
  simp only [h.filled, ite_true, Bool.and_eq_true, bne_iff_ne, ne_eq] at hs
  cases hk : e.kind <;> first
    | exact ⟨_, rfl, rfl⟩
    | (have h1 := hs.2.1.1.2
       simp only [hk, Rights.holds, kindRights, Nat.and_zero, beq_iff_eq] at h1
       exact absurd h1.symm hs.2.1.1.1)

/-- The keys of the write set of a deletion are the ten of `deletionKeys`. -/
theorem mem_removeKeys (h : At s p i e) (k : Key) :
    k ∈ s.removeKeys p i ↔ k ∈ deletionKeys s p i e := by
  have hK : ∀ q, keyOr p (s.liveOr q) = if s.live q then q.key else .record p := fun q => by
    unfold keyOr
    rw [remove_liveOr_isNone]
    cases hq : s.live q
    · rfl
    · rw [liveOr_of_live hq]; rfl
  have hA : keyOr p (s.nearest e.path) =
      if s.live (s.nearest e.path) then (s.nearest e.path).key else .record p := by
    have hl : s.liveOr (s.nearest e.path) = s.nearest e.path := by
      rcases CapLinkLemmas.nearest_cases s e.path with h' | ⟨h', -⟩
      · rw [h']; exact ite_self _
      · exact liveOr_of_live h'
    have := hK (s.nearest e.path)
    rwa [hl] at this
  obtain ⟨q, hq, hO⟩ := kind_pool h
  unfold State.removeKeys deletionKeys aroundOf
  rw [h.entry]
  simp only [h.filled, Bool.not_true, Bool.false_eq_true, ite_false, hO, hq, Option.getD_some, hK,
    hA, List.mem_append, List.mem_cons, List.mem_map, List.mem_filter, List.not_mem_nil, or_false,
    or_assoc]
  constructor
  · rintro (h1 | ⟨a, ⟨ha, hl⟩, rfl⟩ | h1 | h1 | h1)
    · exact Or.inl h1
    · rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp only [hl, ite_true, true_or, or_true]
    · simp only [h1, true_or, or_true]
    · simp only [h1, true_or, or_true]
    · have h2 : ¬ s.releaseKeys e = [] := fun h2 => by rw [h2] at h1; cases h1
      simp only [h2, ite_false, h1, or_true]
  · intro h1
    by_cases hr : k = .record p
    · exact Or.inr (Or.inr (Or.inr (Or.inl hr)))
    rcases h1 with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
    · exact Or.inl h1
    iterate 5
      · split at h1
        · rename_i hl
          exact Or.inr (Or.inl ⟨_, ⟨by simp only [true_or, or_true], hl⟩, h1.symm⟩)
        · exact absurd h1 hr
    · exact Or.inr (Or.inr (Or.inl h1))
    · exact absurd h1 hr
    · split at h1
      · simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at h1; exact absurd h1 hr
      · exact Or.inr (Or.inr (Or.inr (Or.inr h1)))

/-! ## What a deletion leaves -/

theorem tables_remove {s u : State} (h : At s p i e) (hu : s.remove p i = .ok u) :
    u.tables = (delState s p i e).tables ∧ u.objects.caps = s.objects.caps := by
  rcases remove_cases hu with ⟨-, hn⟩ | ⟨e', he, hf, s3, h3, hd⟩
  · rw [h.entry] at hn; simp [h.filled] at hn
  · rw [h.entry] at he; cases he
    obtain ⟨h1, h2, -⟩ := remove_tables hf h3 hd
    exact ⟨h1, h2⟩

/-- After a deletion the deleted reference alone is no longer live. -/
theorem live_remove {s u : State} (h : At s p i e) (hu : s.remove p i = .ok u) (y : EntryRef) :
    u.live y = (s.live y && y != e.ref p i) := by
  rw [live_of_tables (tables_remove h hu).1]; exact h.live_del y

theorem credit_one {r r' : QuotaRecord} (h : r.credit item 1 .ordinary = .ok r') :
    (r'.get item).ordinary.toNat + 1 = (r.get item).ordinary.toNat ∧
      ∀ it, it ≠ item → r'.get it = r.get it := by
  obtain ⟨h1, rfl⟩ := credit_ordinary_ok.1 h
  refine ⟨?_, fun it hi => quota_get_set_ne _ _ hi⟩
  rw [quota_get_set_self]
  show ((r.get item).ordinary - 1).toNat + 1 = _
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 h1)]
  rw [UInt64.toNat_one] at h1 ⊢
  omega

/-- The object table `o'` is well-formed, and its credits cover and its owners
are known when those of `o` do. -/
structure TableKept (o o' : ObjectTable) : Prop where
  wf : o'.WellFormed
  covers : CreditCovers o → CreditCovers o'
  known : OwnersKnown o → OwnersKnown o'

/-- The credit of one item to the process of slot `m` of `o`, a table that `o₀`
became: the credits cover when they do so before with one to spare. -/
theorem credit_table {o₀ o : ObjectTable} {m : Nat} {x : Slot} {r : QuotaRecord}
    (ho : TableKept o₀ o) (hx : o.slot? .process m = some x)
    (hr : x.record.credit item 1 .ordinary = .ok r)
    (hs : CreditCovers o₀ → ∀ q, releasedItem? q.kind = some item → ∀ v, o.resolve v .process =
      .ok x → v.slot.toNat = m → o.ownedIn q (.process v) + 1 ≤ (x.record.get item).ordinary.toNat) :
    TableKept o₀ (o.setSlot .process m { x with record := r }) := by
  obtain ⟨h1, h2⟩ := credit_one hr
  have hne : ∀ {q : Pool} {it : Item}, releasedItem? q.kind = some it → q ≠ .process := by
    rintro q it hq rfl; cases hq
  refine ⟨?_, fun hP q it hq => ?_, fun hk q it hq v hv => ?_⟩
  · obtain ⟨g1, g2, g3⟩ := wf_shaped ho.wf hx
    have hown : x.owner?.isSome = true := by
      rcases g3 with ⟨-, h⟩ | h
      · exact h
      · rw [h, show (QuotaRecord.zero.get item).ordinary.toNat = 0 by cases item <;> rfl] at h1
        omega
    exact wellFormed_setSlot ho.wf (by decide) hx ⟨g1, g2, Or.inl ⟨rfl, hown⟩⟩ rfl rfl rfl
  · have hcov := ho.covers hP
    have hw : ∀ v, (o.setSlot .process m { x with record := r }).ownedIn q v = o.ownedIn q v :=
      fun v => by unfold ObjectTable.ownedIn; rw [ownersIn_setSlot_ne _ _ _ (hne hq)]
    refine ⟨by rw [hw, setSlot_kernel]; exact (hcov q it hq).1, fun v y hy => ?_⟩
    rw [hw]
    obtain ⟨_, hp, hn, hsl, hl⟩ := resolve_ok hy
    cases hp
    rw [numberNat_setSlot] at hn
    rw [slot?_setSlot] at hsl
    split at hsl
    · rename_i hm
      cases hsl
      have hv := remove_resolve_intro hn (by rw [hm.2.1]; exact hx) (show x.liveAt v.generation = true from hl)
      show _ ≤ (r.get it).ordinary.toNat
      by_cases hi : it = item
      · subst hi; have := hs hP q hq v hv hm.2.1; omega
      · rw [h2 it hi]; exact (hcov q it hq).2 v x hv
    · exact (hcov q it hq).2 v y (remove_resolve_intro hn hsl hl)
  · rw [ownersIn_setSlot_ne _ _ _ (hne hq)] at hv
    rw [← resolves_iff, resolves_sameSlots (sameSlots_setRecord hx r), resolves_iff]
    exact ho.known hk q it hq v hv

/-- The credit of a deletion keeps the object table. -/
theorem Credited.table (hc : Credited s t p) (ho : s.objects.WellFormed) :
    TableKept s.objects t.objects := by
  obtain ⟨sl, r, hs, hr, h⟩ := hc.objects
  rw [h]
  exact credit_table ⟨ho, id, id⟩ hs hr fun _ q hq => by
    rcases releasedItem_cases hq with ⟨-, h⟩ | ⟨-, h⟩ <;> cases h

theorem ownedIn_release {o : ObjectTable} {j : Nat} {x x' : Slot} {c : Counts}
    (hx : o.slot? q j = some x) (hn : x'.owner? = none) (q' : Pool) (w : Owner) :
    ((o.setSlot q j x').setCounts q c).ownedIn q' w +
      (if q' = q ∧ x.owner? = some w then 1 else 0) = o.ownedIn q' w := by
  have h1 : ((o.setSlot q j x').setCounts q c).ownedIn q' w = (o.setSlot q j x').ownedIn q' w := by
    unfold ObjectTable.ownedIn; rw [ownersIn_setCounts]
  rw [h1]
  by_cases hq : q' = q
  · subst hq
    have h2 := ownedIn_setSlot hx x' w
    by_cases ho : x.owner? = some w
    · have h3 := ownedIn_le_of_slot? hx ho
      simp only [hn, ho, ite_true, reduceCtorEq, ite_false, and_self] at h2 ⊢; omega
    · simp only [hn, ho, reduceCtorEq, ite_false, and_false] at h2 ⊢; omega
  · unfold ObjectTable.ownedIn
    simp only [hq, false_and, ite_false, ownersIn_setSlot_ne _ _ _ hq, Nat.add_zero]

/-- A release keeps the object table, and every process resolves as before. -/
theorem release_table_kept {o : ObjectTable} {r : ObjectRef} {sl sl' : Slot} {c' : Counts}
    (ho : o.WellFormed) (hq : Pool.process ≠ q) (hs : o.slot? q r.slot.toNat = some sl)
    (hr : ObjectTable.releaseCopy q r sl (o.counts q) = .ok (sl', c')) :
    TableKept o ((o.setSlot q r.slot.toNat sl').setCounts q c') ∧
      ∀ v, ((o.setSlot q r.slot.toNat sl').setCounts q c').resolve v .process =
        o.resolve v .process := by
  obtain ⟨w, -, hn, -⟩ := release_table ho hs hr
  have hown := ownedIn_release (c := c') hs hn
  have hres : ∀ v, ((o.setSlot q r.slot.toNat sl').setCounts q c').resolve v .process =
      o.resolve v .process := fun v =>
    remove_resolve_congr (q := .process) rfl (setSlot_first _ _ _ _)
      (by rw [slot?_setCounts, slot?_setSlot_ne _ (Or.inl hq)])
  have hk : ((o.setSlot q r.slot.toNat sl').setCounts q c').kernel = o.kernel :=
    setSlot_kernel _ _ _ _
  refine ⟨⟨w, fun h q' it hq' => ⟨?_, fun v x hx => ?_⟩, fun h q' it hq' v hv => ?_⟩, hres⟩
  · rw [hk]; have h1 := hown q' .kernel; have h2 := (h q' it hq').1; omega
  · rw [hres] at hx
    have h1 := hown q' (.process v); have h2 := (h q' it hq').2 v x hx; omega
  · rw [hres]
    have h1 := hown q' (.process v)
    have h2 := List.count_pos_iff.2 hv
    exact h q' it hq' v (List.count_pos_iff.1 (show 0 < o.ownedIn q' (.process v) by
      unfold ObjectTable.ownedIn at h1 ⊢; omega))

/-- A release with the credit of the owner keeps the object table. -/
theorem released_table {t u : State} {r : ObjectRef} {sl sl' : Slot} {c' : Counts}
    (ht : t.objects.WellFormed) (hi : releasedItem? q.kind = some item)
    (hs : t.objects.slot? q r.slot.toNat = some sl) (hw : sl.owner? = some w)
    (hr : ObjectTable.releaseCopy q r sl (t.objects.counts q) = .ok (sl', c'))
    (hl : ∀ v, w = .process v → ∃ x, t.objects.resolve v .process = .ok x)
    (hu : creditOwner (releasedState t q r.slot.toNat sl' c') item w = .ok u) :
    TableKept t.objects u.objects := by
  have hqp : Pool.process ≠ q := by rintro rfl; cases hi
  obtain ⟨hK, hres⟩ := release_table_kept ht hqp hs hr
  have hsp := ownedIn_release (c := c') hs (release_table ht hs hr).2.2.1 q w
  simp only [hw, and_self, ite_true] at hsp
  have hinj : ∀ {q' : Pool} {it : Item}, releasedItem? q'.kind = some it → it = item → q' = q := by
    intro q' it h1 h2
    rcases releasedItem_cases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases releasedItem_cases hi with ⟨rfl, h3⟩ | ⟨rfl, h3⟩ <;> simp_all
  have hko : (releasedState t q r.slot.toNat sl' c').objects =
    (t.objects.setSlot q r.slot.toNat sl').setCounts q c' := rfl
  cases w with
  | kernel =>
    unfold creditOwner at hu
    simp only [hko] at hu
    split at hu
    · rename_i k hk
      cases hu
      obtain ⟨h1, h2⟩ := credit_one hk
      refine ⟨wellFormed_setKernel hK.wf k, fun h q' it hq' =>
        ⟨?_, (hK.covers h q' it hq').2⟩, hK.known⟩
      show ((t.objects.setSlot q r.slot.toNat sl').setCounts q c').ownedIn q' .kernel ≤
        (k.get it).ordinary.toNat
      by_cases hit : it = item
      · have := hinj hq' hit
        subst hit this
        have h3 := (h q' it hq').1
        rw [← setSlot_kernel t.objects q' r.slot.toNat sl', ← setCounts_kernel _ q' c'] at h3
        omega
      · rw [h2 it hit]; exact (hK.covers h q' it hq').1
    · cases hu
  | process v =>
    have hu' : (releasedState t q r.slot.toNat sl' c').withRecord v.slot.toNat
      (·.credit item 1 .ordinary) = .ok u := hu
    obtain ⟨y, r', hy, hr', rfl⟩ := CapFrameLemmas.withRecord_ok hu'
    rw [hko] at hy
    obtain ⟨x, hx⟩ := hl v rfl
    obtain ⟨_, hp, -, hsx, -⟩ := resolve_ok hx
    cases hp
    have hy' := hy
    rw [slot?_setCounts, slot?_setSlot_ne _ (Or.inl hqp), hsx] at hy'
    cases hy'
    refine credit_table hK hy hr' fun h q' hq' v' hv' hm => ?_
    rw [hko, hres] at hv'
    rw [hko]
    have h1 := processRef_of_resolve hv'
    rw [hm, processRef_of_resolve hx] at h1
    have := hinj hq' rfl
    subst this h1
    have := (h q' item hq').2 _ _ hx
    omega

/-- The result of a deletion: it succeeds and keeps the object table, or the
owner of the object that it releases is a process that is not live, and the
error is that of its reference. -/
theorem remove_result (hR : Removable s p i e) :
    (∃ u, s.remove p i = .ok u ∧ TableKept s.objects u.objects) ∨
      ∃ item q sl r x, Releases s e item q sl (.process r) ∧
        s.objects.resolve r .process = .error x ∧ s.remove p i = .error (.ofObject x) := by
  obtain ⟨s₁, -, -, hc₁, hs⟩ := remove_order hR
  have hc := credited_emptied hc₁ i e
  rw [hs]
  generalize emptied s p i e s₁ = t at hc
  have hK := hc.table hR.table
  cases hn : countAfter s e with
  | none => exact Or.inl ⟨t, drop_none hc hn, hK⟩
  | some n =>
    cases hr : releasedAfter s e with
    | none => obtain ⟨q, -, h⟩ := drop_some hc hn hr; exact Or.inl ⟨_, h, hK⟩
    | some item =>
      obtain ⟨q, sl, w, h⟩ := releases_of hr
      obtain ⟨hs₁, sl', c', hr'⟩ := release_succeeds hc h
      have hlive : (∀ r, w = .process r → ∃ x, s.objects.resolve r .process = .ok x) →
          ∃ u, t.dropCount e = .ok u ∧ TableKept s.objects u.objects := fun hw => by
        obtain ⟨u, hu, h'⟩ := drop_release hR hc h hw hr'
        have hK' := released_table hK.wf h.item hs₁ h.owner hr'
          (fun v hv => by obtain ⟨x, hx⟩ := hw v hv; exact (hc.resolve _ _).1 x hx) hu
        exact ⟨u, h', hK'.wf, fun a => hK'.covers (hK.covers a), fun a => hK'.known (hK.known a)⟩
      cases w with
      | kernel => exact Or.inl (hlive nofun)
      | process r =>
        cases hx : s.objects.resolve r .process with
        | ok x => exact Or.inl (hlive fun r' hr' => by cases hr'; exact ⟨x, hx⟩)
        | error x => exact Or.inr ⟨item, q, sl, r, x, h, hx, drop_dead hc h hx⟩

/-- A deletion succeeds when the owners of the objects are known. -/
theorem remove_succeeds (hR : Removable s p i e) (hk : OwnersKnown s.objects) :
    ∃ u, s.remove p i = .ok u ∧ TableKept s.objects u.objects := by
  rcases remove_result hR with h | ⟨item, q, sl, r, x, h, hx, -⟩
  · exact h
  · obtain ⟨y, hy⟩ := hk q item h.item r (List.count_pos_iff.1
      (show 0 < s.objects.ownedIn q (.process r) from ownedIn_le_of_slot? h.slot h.owner))
    rw [hy] at hx; cases hx

/-- A deletion that succeeds keeps the object table. -/
theorem remove_keeps {s u : State} (hR : Removable s p i e) (hu : s.remove p i = .ok u) :
    TableKept s.objects u.objects := by
  rcases remove_result hR with ⟨u', h, hK⟩ | ⟨_, _, _, _, _, -, -, h⟩ <;> rw [h] at hu <;> cases hu
  exact hK

end Krepi.Proofs.Capabilities.Refinement
