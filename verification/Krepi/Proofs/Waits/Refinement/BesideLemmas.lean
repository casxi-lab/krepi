module

public import Krepi.Proofs.Waits.Refinement.CopiesLemmas
public import Krepi.Proofs.Waits.Refinement.MovedLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Waits: no write is lost beside a buffer with the keys

The code writes a record through one of 64 copies, and the write is lost where they are all taken.
`Copied wc B c` says that the copies `wc` have their shape and that the buffer `B`, of at most 64
items, holds the key of each. Then a write whose key is in `B` finds a place. `Beside w B c wc U`
adds that the copies read the view `U`, and each theorem `Beside.f` that the operation `f` gives on
the copies what it gives on the view, when `B` holds the keys of the records that it writes. The
keys of the end of a wait and of its beginning are those found before the first write: for
`Beside.finish` the queues must be such that the wait can leave them (`Leaves`).
-/

@[expose] public section

open Aeneas Aeneas.Std
open KrepiGen.Waits
open Krepi.Spec.Objects (Key WriteSet ObjectTable)
open Krepi.Statements.Waits
open Krepi.Statements.Waits.Objects (keyOf WriteSetRepr)
open Krepi.Proofs.Waits.Refinement.ObjectsLemmas (scalarOf writeSetRepr_le stageEach_sub)
open Krepi.Proofs.Waits.Refinement.CopiesLemmas
open Krepi.Proofs.Waits.Refinement.ViewLemmas

namespace Krepi.Proofs.Waits.Refinement.CodeLemmas

variable {w : waits.Waits} {wc : waits.WaitCopies} {B : WriteSet} {c : Prop} {U : View}

/-! ## The copies and the buffer -/

/-- The copies `wc` beside the buffer `B`: they have their shape, and `B`, of at most 64 items,
holds the key of each, and that of the ends of the deadline table once they have a copy, unless
`c`: the ends had one before the entry. -/
structure Copied (wc : waits.WaitCopies) (B : WriteSet) (c : Prop) : Prop where
  shaped : WaitsShaped wc
  staged : WaitsStaged wc B
  room : B.entries.length ≤ 64
  ends : wc.changed = true → c ∨ TAB ∈ B.keys

/-- Beside `B` the copies `wc` read `U`. -/
structure Beside (w : waits.Waits) (B : WriteSet) (c : Prop) (wc : waits.WaitCopies) (U : View) :
    Prop where
  copied : Copied wc B c
  view : viewOf w wc = U

variable {ws ws' : objects.WriteSet} {A : ObjectTable} {ks : List Key}

/-- The keys that are staged further leave the buffer one beside the same copies. -/
theorem Copied.stages (h : Copied wc B c) (hw : Staged ws ws' B A ks) :
    Copied wc (stageEach B A ks) c where
  shaped := h.shaped
  staged := ⟨fun i hi => stageEach_sub (h.staged.1 i hi),
    fun i hi => stageEach_sub (h.staged.2 i hi)⟩
  room := writeSetRepr_le hw.1
  ends hc := (h.ends hc).imp id stageEach_sub

/-- The copies that an entry finds, after it has staged its keys. -/
theorem Copied.of_staged (h : WaitsShaped wc) (hs : WaitsStaged wc B) (hr : WriteSetRepr ws B)
    (hw : Staged ws ws' B A ks) : Copied wc (stageEach B A ks) (wc.changed = true) :=
  Copied.stages ⟨h, hs, writeSetRepr_le hr, .inl⟩ hw

/-! ## The writes of one item -/

section Taking

variable {a a' : Std.Array U8 256#usize} {s s' : List U32} {n n' i : Nat} {K : Nat → Key}

private theorem keys_taken (ht : Taken a s n a' s' n' i) (hs : ∀ j, placeOf a j ≠ 0 → K j ∈ B.keys)
    (hk : K i ∈ B.keys) (j : Nat) (hj : placeOf a' j ≠ 0) : K j ∈ B.keys :=
  ((ht.ne_zero j).1 hj).elim (fun e => e ▸ hk) (hs j)

/-- What the copies read after the write of slot `i`. -/
private theorem rawAt_put {α : Type} (h : PlacesShaped a s n) (hp : HasPlace a n i)
    (ht : Taken a s n a' s' n' i) (t : List α) (v : Std.Array α 64#usize) (x d : α) :
    (fun j => rawAt (placeOf a' j) t (v.set (scalarOf .Usize (placeTo a n i)) x).val j d) =
      put (fun j => rawAt (placeOf a j) t v.val j d) i x := by
  funext j
  simp only [rawAt_taken h hp ht, put, hp.1, and_true]

/-- A write whose key the buffer holds finds no place only beyond the slots, where the view has
nothing to write either. -/
private theorem put_lost {α : Type} (hK : ∀ i j, K i = K j → i = j) (h : PlacesShaped a s n)
    (hs : ∀ j, placeOf a j ≠ 0 → K j ∈ B.keys) (hB : B.entries.length ≤ 64) (hk : K i ∈ B.keys)
    (hp : ¬HasPlace a n i) (f : Nat → α) (x : α) : f = put f i x := by
  funext j
  simp only [put, show ¬i < 256 from fun hi => hp (places_room hK h hs hB hi hk), and_false,
    ↓reduceIte]

end Taking

/-- The key of the write of a neighbour whose links stand under its own slot. -/
theorem homeKey_of_named {q : waits.Queue} {n : Option U32} (h : U.Named q n) :
    U.homeKey q n = keyOf (neighbour q n) := by
  cases n with
  | none => rfl
  | some j => exact congrArg T (h j rfl)

namespace Beside

variable {q : waits.Queue} {x : waits.Wait} {l : waits.Links} {p n u v : Option U32} {i : U32}
  {r : objects.ObjectRef} (bs : Beside w B c wc U)
include bs

theorem put (x : waits.WaitRecord) (hk : T i.val ∈ B.keys) :
    Beside w B c ((copies w).put wc i x) (views.put U i x) := by
  obtain ⟨h, rfl⟩ := bs
  have hs := fun j hj => h.staged.1 j (.inl hj)
  have hv {a b} := congrArg (a₁ := a) (a₂ := b) fun f => { viewOf w wc with wait := f }
  rw [copies_put]
  split
  · next hp =>
    have ht := taken_slots h.shaped.1 hp
    exact ⟨⟨⟨ht.shaped, h.shaped.2⟩, ⟨fun j hj => hj.elim (keys_taken ht hs hk j) fun e =>
      h.staged.1 j (.inr e), h.staged.2⟩, h.room, h.ends⟩, hv (rawAt_put h.shaped.1 hp ht _ _ x _)⟩
  · next hp =>
    exact ⟨h, hv (put_lost (fun _ _ e => (Key.slot.inj e).2) h.shaped.1 hs h.room hk hp _ x)⟩

theorem putNotice (n : waits.Notification) (hk : .slot .notification n.object.slot.val ∈ B.keys) :
    Beside w B c ((copies w).putNotice wc n) (views.putNotice U n) := by
  obtain ⟨h, rfl⟩ := bs
  have hv {a b} := congrArg (a₁ := a) (a₂ := b) fun f => { viewOf w wc with notice := f }
  rw [copies_putNotice]
  split
  · next hp =>
    have ht := taken_fields (x := n) h.shaped.2.2 hp rfl
    exact ⟨⟨⟨h.shaped.1, h.shaped.2.1, ht.shaped⟩, ⟨h.staged.1, keys_taken ht h.staged.2 hk⟩,
      h.room, h.ends⟩, hv (rawAt_put h.shaped.2.2 hp ht _ _ n _)⟩
  · next hp =>
    exact ⟨h, hv (put_lost (K := .slot .notification) (fun _ _ e => (Key.slot.inj e).2)
      h.shaped.2.2 h.staged.2 h.room hk hp _ n)⟩

theorem putSet (f : Nat → Option waits.Registered) (hk : T r.slot.val ∈ B.keys) :
    Beside w B c ((copies w).putSet wc r f) (views.putSet U r f) := by
  obtain ⟨h, rfl⟩ := bs
  have hs := fun j hj => h.staged.1 j (.inr hj)
  have hv {a b} := congrArg (a₁ := a) (a₂ := b) fun f => { viewOf w wc with set := f }
  rw [copies_putSet]
  split
  · next hp =>
    have ht := taken_fields (x := setOf r f) h.shaped.2.1 hp rfl
    exact ⟨⟨⟨h.shaped.1, ht.shaped, h.shaped.2.2⟩, ⟨fun j hj => hj.elim (fun e =>
      h.staged.1 j (.inl e)) (keys_taken ht hs hk j), h.staged.2⟩, h.room, h.ends⟩,
      hv (rawAt_put h.shaped.2.1 hp ht _ _ _ _)⟩
  · next hp =>
    exact ⟨h, hv (put_lost (fun _ _ e => (Key.slot.inj e).2) h.shaped.2.1 hs h.room hk hp _ _)⟩

theorem putEnds (e : waits.Ends) (hk : TAB ∈ B.keys) :
    Beside w B c ((copies w).putEnds wc e) (views.putEnds U e) := by
  obtain ⟨h, rfl⟩ := bs
  exact ⟨⟨h.shaped, h.staged, h.room, fun _ => .inr hk⟩, rfl⟩

theorem putDone (o : Option waits.Completion) :
    Beside w B c ((copies w).putDone wc o) (views.putDone U o) := by
  obtain ⟨h, rfl⟩ := bs
  exact ⟨⟨h.shaped, h.staged, h.room, h.ends⟩, rfl⟩

/-- The write of a record that is computed from the one that is read. -/
theorem modify (f : waits.WaitRecord → waits.WaitRecord) (hk : T i.val ∈ B.keys) :
    Beside w B c ((copies w).put wc i (f (((copies w).view wc).wait i.val)))
      (views.put U i (f (U.wait i.val))) := by
  cases bs.view; exact bs.put _ hk

/-! ### The operations, with the keys of the view before each -/

theorem putHeld (p : Nat) (z : Option waits.Registered) (hk : T r.slot.val ∈ B.keys) :
    Beside w B c (ViewLemmas.putHeld (copies w) wc r p z) (ViewLemmas.putHeld views U r p z) := by
  cases bs.view; exact bs.putSet _ hk

theorem setEnds (e : waits.Ends) (hk : keyOf (endsKey q) ∈ B.keys) :
    Beside w B c (ViewLemmas.setEnds (copies w) wc q e) (ViewLemmas.setEnds views U q e) := by
  cases bs.view
  cases q with
  | Deadlines => exact bs.putEnds _ hk
  | Waiters o | Direct o =>
    refine bs.putNotice _ ?_
    show .slot .notification ((viewOf w wc).noticeOf o).object.slot.val ∈ B.keys
    rw [noticeOf_object]; exact hk

theorem setLinks (l : waits.Links) (hk : T (U.home q i) ∈ B.keys) :
    Beside w B c (ViewLemmas.setLinks (copies w) wc q i l) (ViewLemmas.setLinks views U q i l) := by
  cases bs.view
  cases q with
  | Direct | Deadlines => exact bs.put _ hk
  | Waiters o =>
    by_cases hs : onSet ((viewOf w wc).wait i.val).wait.kind = true
    · simp only [View.home, hs, ↓reduceIte] at hk
      rw [setLinks_onSet (S := copies w) hs, setLinks_onSet (S := views) (c := viewOf w wc) hs]
      unfold setRegLinks
      rw [copies_view, views_view]
      split
      · exact bs
      · exact bs.putHeld _ _ hk
    · simp only [View.home, hs, ↓reduceIte, Bool.false_eq_true] at hk
      have hs := fun o' (_ : waits.Queue.Waiters o = .Waiters o') => Bool.eq_false_iff.2 hs
      rw [setLinks_put (S := copies w) hs, setLinks_put (S := views) (c := viewOf w wc) hs]
      exact bs.put _ hk

theorem setNext (n : Option U32) (hk : U.homeKey q p ∈ B.keys) :
    Beside w B c (ViewLemmas.setNext (copies w) wc q p n) (ViewLemmas.setNext views U q p n) := by
  cases bs.view; cases p
  exacts [bs.setEnds _ hk, bs.setLinks _ hk]

theorem setPrev (p : Option U32) (hk : U.homeKey q n ∈ B.keys) :
    Beside w B c (ViewLemmas.setPrev (copies w) wc q n p) (ViewLemmas.setPrev views U q n p) := by
  cases bs.view; cases n
  exacts [bs.setEnds _ hk, bs.setLinks _ hk]

theorem splice (ht : T (U.home q i) ∈ B.keys) (hp : U.homeKey q p ∈ B.keys)
    (hn : U.homeKey q n ∈ B.keys) : Beside w B c (ViewLemmas.splice (copies w) wc q p n u v i l)
      (ViewLemmas.splice views U q p n u v i l) := by
  have k₁ := (moved_setNext U q p u).keeps
  have k₂ := k₁.trans (moved_setPrev _ q n v).keeps
  exact ((bs.setNext u hp).setPrev v (by rwa [k₁.homeKey])).setLinks l (by rwa [k₂.home])

theorem join (hi : T (U.home q i) ∈ B.keys) (hp : U.homeKey q l.prev ∈ B.keys)
    (hn : U.homeKey q l.next ∈ B.keys) :
    Beside w B c (ViewLemmas.join (copies w) wc q l i) (ViewLemmas.join views U q l i) :=
  bs.splice hi hp hn

theorem leave (hi : T (U.home q i) ∈ B.keys) (hp : U.homeKey q (U.links q i).prev ∈ B.keys)
    (hn : U.homeKey q (U.links q i).next ∈ B.keys) :
    Beside w B c (ViewLemmas.leave (copies w) wc q i) (ViewLemmas.leave views U q i) := by
  cases bs.view; exact bs.splice hi hp hn

theorem clear (a : Std.Array Bool 4#usize) (hk : T r.slot.val ∈ B.keys) (ps : List Nat) :
    Beside w B c (ViewLemmas.clear (copies w) wc r a ps) (ViewLemmas.clear views U r a ps) := by
  induction ps generalizing wc U with
  | nil => exact bs
  | cons p ps ih =>
    refine ih (wc := if marked a p then _ else _) (U := if marked a p then _ else _) ?_
    split
    · exact bs.putHeld p none hk
    · exact bs

/-! ### The end and the beginning of a wait -/

/-- The keys found before the first queue is left are those of all the writes. -/
theorem leaveQueues (hl : Leaves U x) (hk : ∀ k ∈ U.leaveKeys x, k ∈ B.keys) :
    Beside w B c (ViewLemmas.leaveQueues (copies w) wc x) (ViewLemmas.leaveQueues views U x) := by
  refine leaveQueues_rel hl (fun _ _ h => h.view) (fun q hq wc' U' hr hK hL => ?_) bs
  have hh : ∀ n, U.Named q n → keyOf (neighbour q n) ∈ U.linkKeys q x.thread.slot →
      U'.homeKey q n ∈ B.keys := fun n h hm => by
    rw [hK.homeKey, homeKey_of_named h]
    exact hk _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨q, hq, hm⟩))
  have hn : U.Named q (U.links q x.thread.slot).prev ∧
      U.Named q (U.links q x.thread.slot).next := by
    cases q with
    | Waiters o => exact hl.named o hq
    | Direct | Deadlines => exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  refine hr.leave ?_ (hL ▸ hh _ hn.1 List.mem_cons_self)
    (hL ▸ hh _ hn.2 (List.mem_cons_of_mem _ List.mem_cons_self))
  rw [hK.home]
  refine hk _ (List.mem_cons.2 (.inl (congrArg T ?_)))
  cases q with
  | Waiters o => simp only [View.home, hl.own, ite_self]
  | Direct | Deadlines => rfl

theorem finish (e : waits.Ending) (hl : Leaves U x) (hk : ∀ k ∈ U.leaveKeys x, k ∈ B.keys) :
    Beside w B c (ViewLemmas.finish (copies w) wc x e) (ViewLemmas.finish views U x e) := by
  have ht := hk _ List.mem_cons_self
  exact (((bs.leaveQueues hl hk).clear e.removed ht (List.range 4)).modify
    (fun y => { y with wait := { y.wait with kind := .None, pause := e.pause } }) ht).putDone _

theorem start (d : U64) (hk : ∀ k ∈ U.startKeys x.thread.slot d, k ∈ B.keys) :
    Beside w B c (ViewLemmas.start (copies w) wc x (U.placeFor d))
      (ViewLemmas.start views U x (U.placeFor d)) := by
  have ht := hk _ List.mem_cons_self
  have h := (bs.modify (fun y => { y with wait := x }) ht).modify
    (fun y => { y with queue := UNLINKED }) ht
  unfold View.startKeys at hk
  cases hp : U.placeFor d with
  | none => exact h
  | some l =>
    rw [hp] at hk
    have hn : ∀ {V : View} n, V.homeKey .Deadlines n = nbr n := fun n =>
      (homeKey_of_named fun _ _ => rfl).trans (keyOf_neighbour n)
    refine h.join ht ?_ ?_ <;> rw [hn]
    · exact hk _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact hk _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))

end Beside

end Krepi.Proofs.Waits.Refinement.CodeLemmas
