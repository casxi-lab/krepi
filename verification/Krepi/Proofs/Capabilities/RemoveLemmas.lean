module

public import Krepi.Proofs.Capabilities.CapTableLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Capabilities.CapFrameLemmas
import Krepi.Proofs.Capabilities.CapUpdateLemmas
import Krepi.Proofs.Capabilities.CapFillLemmas
import Krepi.Proofs.Capabilities.CapLinkLemmas

/-!
# Capabilities: the tables after the deletion of an entry

`State.remove` unlinks the entry, clears the `moving` of the source of a
reservation for a move, and then empties or retires it. The unlinking and the
clearing change only links and `moving` of live entries (`Kept`,
`kept_rmState`); the emptying changes one filled entry into an unfilled one.
This module states the tables after them (`rmState`, `delState`): liveness,
entries, cells, counts and freshness, against the state before.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Capabilities.RemoveLemmas

open Krepi.Spec.Capabilities
open Krepi.Proofs.Capabilities.CapTableLemmas Krepi.Proofs.Capabilities.CapUpdateLemmas

/-! ## Entries and tables kept but for links and `moving` -/

/-- Two entries equal but for the four links and `moving`. -/
def Keep (x y : Entry) : Prop :=
  y.state = x.state ∧ y.generation = x.generation ∧ y.epoch = x.epoch ∧ y.kind = x.kind ∧
    y.rights = x.rights ∧ y.revocation = x.revocation ∧ y.object = x.object ∧
    y.badge = x.badge ∧ y.path = x.path

theorem keep_refl (x : Entry) : Keep x x := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Keep.trans {x y z : Entry} (h : Keep x y) (h' : Keep y z) : Keep x z := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := h'
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6,
    b7.trans a7, b8.trans a8, b9.trans a9⟩

theorem Keep.kind {x y : Entry} (h : Keep x y) : y.kind = x.kind := h.2.2.2.1
theorem Keep.rights {x y : Entry} (h : Keep x y) : y.rights = x.rights := h.2.2.2.2.1
theorem Keep.revocation {x y : Entry} (h : Keep x y) : y.revocation = x.revocation :=
  h.2.2.2.2.2.1
theorem Keep.object {x y : Entry} (h : Keep x y) : y.object = x.object := h.2.2.2.2.2.2.1
theorem Keep.badge {x y : Entry} (h : Keep x y) : y.badge = x.badge := h.2.2.2.2.2.2.2.1
theorem Keep.path {x y : Entry} (h : Keep x y) : y.path = x.path := h.2.2.2.2.2.2.2.2

theorem Keep.filled {x y : Entry} (h : Keep x y) : y.filled = x.filled := by
  unfold Entry.filled; rw [h.1]

theorem Keep.reserved {x y : Entry} (h : Keep x y) : y.reserved = x.reserved := by
  unfold Entry.reserved; rw [h.1]

theorem Keep.shaped {x y : Entry} (h : Keep x y) (hx : x.filled = true) : y.shaped = x.shaped := by
  obtain ⟨h1, h2, -, h4, h5, -, -, h8, h9⟩ := h
  have hy : y.filled = true := by unfold Entry.filled at hx ⊢; rw [h1]; exact hx
  simp only [Entry.shaped, hx, hy, ite_true, h1, h2, h4, h5, h8, h9]

/-- `t` has the tables of `s` with every entry kept but for links and `moving`,
and the unfilled entries unchanged, and the same object table and counts. -/
structure Kept (s t : State) : Prop where
  objects : t.objects = s.objects
  counts : t.counts = s.counts
  length : t.tables.length = s.tables.length
  lens : ∀ a, (t.tables.getD a []).length = (s.tables.getD a []).length
  entry : ∀ a b x, s.entry? a b = some x →
    ∃ y, t.entry? a b = some y ∧ Keep x y ∧ (x.filled = false → y = x)

namespace Kept

variable {s t u : State}

theorem refl (s : State) : Kept s s :=
  ⟨rfl, rfl, rfl, fun _ => rfl, fun _ _ x h => ⟨x, h, keep_refl x, fun _ => rfl⟩⟩

theorem trans (h : Kept s t) (h' : Kept t u) : Kept s u := by
  refine ⟨h'.objects.trans h.objects, h'.counts.trans h.counts, h'.length.trans h.length,
    fun a => (h'.lens a).trans (h.lens a), fun a b x hx => ?_⟩
  obtain ⟨y, hy, k, kf⟩ := h.entry a b x hx
  obtain ⟨z, hz, k', kf'⟩ := h'.entry a b y hy
  exact ⟨z, hz, k.trans k', fun hf => by rw [kf' (by rw [k.filled]; exact hf), kf hf]⟩

theorem entry' (h : Kept s t) {a b : Nat} {y : Entry} (hy : t.entry? a b = some y) :
    ∃ x, s.entry? a b = some x ∧ Keep x y ∧ (x.filled = false → y = x) := by
  cases hx : s.entry? a b with
  | none =>
    rw [entry?_eq, List.getElem?_eq_none_iff] at hx
    rw [entry?_eq, List.getElem?_eq_none_iff.2 (by rw [h.lens]; exact hx)] at hy
    cases hy
  | some x =>
    obtain ⟨y', hy', k⟩ := h.entry a b x hx
    rw [hy] at hy'; cases hy'
    exact ⟨x, rfl, k⟩

theorem cases (h : Kept s t) (a b : Nat) :
    (s.entry? a b = none ∧ t.entry? a b = none) ∨
      ∃ x y, s.entry? a b = some x ∧ t.entry? a b = some y ∧ Keep x y := by
  cases hx : s.entry? a b with
  | none =>
    refine Or.inl ⟨rfl, ?_⟩
    cases hy : t.entry? a b with
    | none => rfl
    | some y => obtain ⟨x, hx', -⟩ := h.entry' hy; rw [hx] at hx'; cases hx'
  | some x =>
    obtain ⟨y, hy, k, -⟩ := h.entry a b x hx
    exact Or.inr ⟨x, y, rfl, hy, k⟩

theorem live (h : Kept s t) : t.live = s.live := by
  funext q
  unfold State.live
  rw [deref?_eq, deref?_eq]
  rcases h.cases q.process.toNat q.slot.toNat with ⟨h1, h2⟩ | ⟨x, y, h1, h2, k⟩
  · rw [h1, h2]
  · rw [h1, h2]; simp only [Option.any_some, k.filled, k.2.1, k.2.2.1]

theorem fresh (h : Kept s t) : t.fresh = s.fresh := by
  funext q
  unfold State.fresh
  rw [deref?_eq, deref?_eq]
  rcases h.cases q.process.toNat q.slot.toNat with ⟨h1, h2⟩ | ⟨x, y, h1, h2, k⟩
  · rw [h1, h2]
  · rw [h1, h2]; simp only [Option.any_some, k.1, k.2.1, k.2.2.1]

theorem reservedAt (h : Kept s t) : t.reservedAt = s.reservedAt := by
  funext q
  unfold State.reservedAt
  rw [deref?_eq, deref?_eq]
  rcases h.cases q.process.toNat q.slot.toNat with ⟨h1, h2⟩ | ⟨x, y, h1, h2, k⟩
  · rw [h1, h2]
  · rw [h1, h2]; simp only [Option.any_some, k.reserved, k.2.1, k.2.2.1]

theorem nearest (h : Kept s t) : t.nearest = s.nearest := by
  funext l; unfold State.nearest; rw [h.live]

theorem slots (h : Kept s t) : t.slots = s.slots := by
  unfold State.slots; rw [h.objects]

theorem countP_list {Q : Entry → Bool} :
    ∀ {l l' : List Entry}, l'.length = l.length →
      (∀ (b : Nat) (x : Entry), l[b]? = some x → ∃ y, l'[b]? = some y ∧ Q y = Q x) →
        l'.countP Q = l.countP Q
  | [], [], _, _ => rfl
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | x :: l, y :: l', hl, h => by
    obtain ⟨y', hy', hq⟩ := h 0 x rfl
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hy'
    subst hy'
    simp only [List.countP_cons, hq]
    rw [countP_list (by simpa using hl) (fun b z hz => h (b + 1) z hz)]

theorem countP (h : Kept s t) {Q : Entry → Bool} (hQ : ∀ x y, Keep x y → Q y = Q x) (a : Nat) :
    (t.tables.getD a []).countP Q = (s.tables.getD a []).countP Q :=
  countP_list (h.lens a) fun b x hx => by
    obtain ⟨y, hy, k, -⟩ := h.entry a b x hx
    exact ⟨y, hy, hQ _ _ k⟩

theorem sum (h : Kept s t) {Q : Entry → Bool} (hQ : ∀ x y, Keep x y → Q y = Q x) :
    (t.tables.map (·.countP Q)).sum = (s.tables.map (·.countP Q)).sum := by
  congr 1
  apply List.ext_getElem (by simp [h.length])
  intro a h1 h2
  simp only [List.getElem_map]
  have := h.countP hQ a
  simp only [List.length_map] at h1 h2
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h2, Option.getD_some, Option.getD_some] at this

theorem cells (h : Kept s t) {c : Cell} (hc : c ∈ t.cells) :
    ∃ x, (⟨c.process, c.slot, x⟩ : Cell) ∈ s.cells ∧ Keep x c.entry ∧
      (x.filled = false → c.entry = x) := by
  obtain ⟨x, hx, k⟩ := h.entry' (mem_cells.1 hc)
  exact ⟨x, mk_mem_cells.2 hx, k⟩

theorem wellFormed (h : Kept s t) (hw : s.WellFormed) : t.WellFormed := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hw
  refine ⟨by rw [h.slots]; exact h1, by rw [h.length, h.objects]; exact h2, ?_,
    by rw [h.counts, h.objects]; exact h4, ?_⟩
  · intro tb htb
    obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem htb
    have hl := h.lens a
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [← h.length]; exact ha), Option.getD_some,
      Option.getD_some] at hl
    rw [hl, h.slots]; exact h3 _ (List.getElem_mem _)
  · intro c hc
    obtain ⟨x, hx, k, kf⟩ := h.cells hc
    cases hf : x.filled
    · rw [kf hf]; exact h5 _ hx
    · rw [k.shaped hf]; exact h5 _ hx

theorem update (h : Kept s t) {q : EntryRef} {f : Entry → Entry} (hf : ∀ x, Keep x (f x)) :
    Kept s (t.update q f) := by
  refine h.trans ?_
  cases hl : t.live q
  · rw [update_of_not_live f hl]; exact refl t
  · obtain ⟨e, hd, hu⟩ := update_of_live f hl
    obtain ⟨e', hd', hfl', -⟩ := live_cell hl
    rw [hd] at hd'; cases hd'
    rw [hu]
    refine ⟨rfl, rfl, length_setEntry _ _ _ _, setEntry_lengths _ _ _ _, fun a b x hx => ?_⟩
    rw [entry?_setEntry]
    by_cases hab : a = q.process.toNat ∧ b = q.slot.toNat
    · obtain ⟨rfl, rfl⟩ := hab
      rw [← deref?_eq, hd] at hx ⊢
      cases hx
      refine ⟨f e, by simp, hf e, fun hn => ?_⟩
      rw [hfl'] at hn; cases hn
    · split
      · rename_i hc; exact absurd ⟨hc.1, hc.2.1⟩ hab
      · exact ⟨x, hx, keep_refl x, fun _ => rfl⟩

end Kept

/-! ## The unlinking and the clearing of `moving` -/

/-- The state after the unlinking of the entry `e` of slot `i` of table `p`
and the clearing of the `moving` of its source, before it is emptied. -/
def rmState (s : State) (p i : Nat) (e : Entry) : State :=
  if e.state == .reservedMove &&
      ((s.unlink e).deref? (e.path.headD .none)).any (·.moving == e.ref p i) then
    (s.unlink e).update (e.path.headD .none) ({ · with moving := .none })
  else s.unlink e

theorem kept_unlink (s : State) (e : Entry) : Kept s (s.unlink e) := by
  unfold State.unlink
  simp only
  split <;> split <;> split <;>
    repeat' first
      | exact Kept.refl _
      | refine Kept.update ?_ (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

theorem kept_rmState (s : State) (p i : Nat) (e : Entry) : Kept s (rmState s p i e) := by
  unfold rmState
  split
  · exact (kept_unlink s e).update (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  · exact kept_unlink s e

/-- A successful deletion: of a filled entry, through `rmState`, the emptying,
the credit and the count; or no change at a slot without a filled entry. -/
theorem remove_ok {s s' : State} {p i : Nat} (h : s.remove p i = .ok s') :
    (∃ e, s.entry? p i = some e ∧ e.filled = true ∧ ∃ s3,
      ((rmState s p i e).setEntry p i e.deleted).credit p = .ok s3 ∧ s3.dropCount e = .ok s') ∨
      (s' = s ∧ ∀ e, s.entry? p i = some e → e.filled = false) := by
  unfold State.remove at h
  split at h
  · rename_i e he
    split at h
    · rename_i hf
      cases h
      refine Or.inr ⟨rfl, fun e' he' => ?_⟩
      rw [he] at he'; cases he'; simpa using hf
    · rename_i hf
      rw [cap_bind_ok] at h
      obtain ⟨s3, h1, h2⟩ := h
      exact Or.inl ⟨e, he, by simpa using hf, s3, h1, h2⟩
  · rename_i he
    cases h
    exact Or.inr ⟨rfl, fun e' he' => by rw [he] at he'; cases he'⟩

/-! ## The entries after `rmState` -/

theorem live_liveOr (s : State) (r : EntryRef) : s.live (s.liveOr r) = s.live r := by
  unfold State.liveOr; cases h : s.live r <;> simp [h, not_live_none]

theorem liveOr_of_live {s : State} {r : EntryRef} (h : s.live r = true) : s.liveOr r = r := by
  simp [State.liveOr, h]

/-- The entry of a live reference `y` after the unlinking of `e`, from its
entry `x` before: the updates of `State.unlink` in their order. -/
def unlinkEntry (s : State) (e : Entry) (y : EntryRef) (x : Entry) : Entry :=
  let a := s.nearest e.path
  let prev := s.liveOr e.previous
  let next := s.liveOr e.next
  let c := s.live e.firstChild
  let head := if c then e.firstChild else next
  let tail := if c then e.lastChild else prev
  let x1 := if s.live prev then (if y = prev then { x with next := head } else x)
    else if y = a then { x with firstChild := head } else x
  let x2 := if c then
      (if y = e.lastChild then
        { (if y = e.firstChild then { x1 with previous := prev } else x1) with next := next }
      else if y = e.firstChild then { x1 with previous := prev } else x1)
    else x1
  if s.live next then (if y = next then { x2 with previous := tail } else x2)
    else if y = a then { x2 with lastChild := tail } else x2

/-- The entry of a live reference `y` after `rmState`: the unlinking, then the
clearing of `moving` at the source of a reservation for a move. -/
def rmEntry (s : State) (p i : Nat) (e : Entry) (y : EntryRef) (x : Entry) : Entry :=
  if e.state = .reservedMove ∧ x.moving = e.ref p i ∧ y = e.path.headD .none then
    { unlinkEntry s e y x with moving := .none } else unlinkEntry s e y x

theorem live_upd {t : State} {q : EntryRef} {f : Entry → Entry} (hf : ∀ x, Keep x (f x)) :
    (t.update q f).live = t.live := ((Kept.refl t).update hf).live

@[simp] theorem live_upd_next (t : State) (q r : EntryRef) :
    (t.update q ({ · with next := r })).live = t.live :=
  live_upd fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
@[simp] theorem live_upd_previous (t : State) (q r : EntryRef) :
    (t.update q ({ · with previous := r })).live = t.live :=
  live_upd fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
@[simp] theorem live_upd_firstChild (t : State) (q r : EntryRef) :
    (t.update q ({ · with firstChild := r })).live = t.live :=
  live_upd fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
@[simp] theorem live_upd_lastChild (t : State) (q r : EntryRef) :
    (t.update q ({ · with lastChild := r })).live = t.live :=
  live_upd fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem unlink_entryOf {s : State} {e : Entry} {y : EntryRef} (hy : s.live y = true) :
    (s.unlink e).entryOf y = unlinkEntry s e y (s.entryOf y) := by
  unfold State.unlink unlinkEntry
  simp only
  cases hp : s.live (s.liveOr e.previous) <;> cases hc : s.live e.firstChild <;>
    cases hn : s.live (s.liveOr e.next) <;>
    simp only [Bool.false_eq_true, ite_true, ite_false] <;>
    simp (disch := simp only [live_upd_next, live_upd_previous, live_upd_firstChild,
      live_upd_lastChild, hy]) only [update_entryOf']

theorem keep_unlinkEntry (s : State) (e : Entry) (y : EntryRef) (x : Entry) :
    Keep x (unlinkEntry s e y x) ∧ (unlinkEntry s e y x).moving = x.moving := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
    simp only [unlinkEntry, apply_ite Entry.state, apply_ite Entry.generation, apply_ite Entry.epoch,
      apply_ite Entry.kind, apply_ite Entry.rights, apply_ite Entry.revocation,
      apply_ite Entry.object, apply_ite Entry.badge, apply_ite Entry.path, apply_ite Entry.moving,
      ite_self]

theorem rmState_entryOf {s : State} {p i : Nat} {e : Entry} {y : EntryRef} (hy : s.live y = true) :
    (rmState s p i e).entryOf y = rmEntry s p i e y (s.entryOf y) := by
  have hk := kept_unlink s e
  have hy' : (s.unlink e).live y = true := by rw [hk.live]; exact hy
  have hm : ((s.unlink e).deref? y).any (·.moving == e.ref p i) =
      ((s.entryOf y).moving == e.ref p i) := by
    obtain ⟨x, hd, -, -, -, hx⟩ := live_cell hy'
    rw [hd, ← hx, unlink_entryOf hy]
    simp only [Option.any_some, (keep_unlinkEntry s e y _).2]
  unfold rmState rmEntry
  split
  · rename_i hc
    rw [update_entryOf' hy', unlink_entryOf hy]
    by_cases hys : y = e.path.headD .none
    · subst hys
      simp only [Bool.and_eq_true, beq_iff_eq, hm] at hc
      simp only [hc.1, hc.2, and_self, ite_true]
    · simp only [hys, and_false, ite_false]
  · rename_i hc
    rw [unlink_entryOf hy]
    split
    · rename_i h
      obtain ⟨h1, h2, rfl⟩ := h
      exact absurd (by rw [hm, h1, h2]; simp) hc
    · rfl

theorem rmEntry_keep (s : State) (p i : Nat) (e : Entry) (y : EntryRef) (x : Entry) :
    Keep x (rmEntry s p i e y x) := by
  unfold rmEntry
  split
  · exact (keep_unlinkEntry s e y x).1.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact (keep_unlinkEntry s e y x).1

theorem rmEntry_next (s : State) (p i : Nat) (e : Entry) (y : EntryRef) (x : Entry) :
    (rmEntry s p i e y x).next =
      if s.live e.firstChild = true ∧ y = e.lastChild then s.liveOr e.next
      else if s.live e.previous = true ∧ y = e.previous then
        (if s.live e.firstChild = true then e.firstChild else s.liveOr e.next)
      else x.next := by
  unfold rmEntry unlinkEntry
  cases hc : s.live e.firstChild <;> cases hp : s.live e.previous <;>
    by_cases hL : y = e.lastChild <;> by_cases hP : y = e.previous <;>
    simp [hp, hL, hP, State.liveOr, not_live_none, apply_ite Entry.next]

theorem rmEntry_previous (s : State) (p i : Nat) (e : Entry) (y : EntryRef) (x : Entry) :
    (rmEntry s p i e y x).previous =
      if s.live e.next = true ∧ y = e.next then
        (if s.live e.firstChild = true then e.lastChild else s.liveOr e.previous)
      else if s.live e.firstChild = true ∧ y = e.firstChild then s.liveOr e.previous
      else x.previous := by
  unfold rmEntry unlinkEntry
  cases hc : s.live e.firstChild <;> cases hn : s.live e.next <;>
    by_cases hF : y = e.firstChild <;> by_cases hN : y = e.next <;>
    simp [hn, hF, hN, State.liveOr, not_live_none, apply_ite Entry.previous]

theorem rmEntry_firstChild (s : State) (p i : Nat) (e : Entry) (y : EntryRef) (x : Entry) :
    (rmEntry s p i e y x).firstChild =
      if s.live e.previous = false ∧ y = s.nearest e.path then
        (if s.live e.firstChild = true then e.firstChild else s.liveOr e.next)
      else x.firstChild := by
  unfold rmEntry unlinkEntry
  cases hp : s.live e.previous <;> by_cases hA : y = s.nearest e.path <;>
    simp [hp, hA, State.liveOr, not_live_none, apply_ite Entry.firstChild]

theorem rmEntry_lastChild (s : State) (p i : Nat) (e : Entry) (y : EntryRef) (x : Entry) :
    (rmEntry s p i e y x).lastChild =
      if s.live e.next = false ∧ y = s.nearest e.path then
        (if s.live e.firstChild = true then e.lastChild else s.liveOr e.previous)
      else x.lastChild := by
  unfold rmEntry unlinkEntry
  cases hn : s.live e.next <;> by_cases hA : y = s.nearest e.path <;>
    simp [hn, hA, State.liveOr, not_live_none, apply_ite Entry.lastChild]

theorem rmEntry_moving (s : State) (p i : Nat) (e : Entry) (y : EntryRef) (x : Entry) :
    (rmEntry s p i e y x).moving =
      if e.state = .reservedMove ∧ x.moving = e.ref p i ∧ y = e.path.headD .none then .none
      else x.moving := by
  unfold rmEntry
  split <;> simp [(keep_unlinkEntry s e y x).2]

/-! ## The emptied entry -/

theorem deleted_filled (e : Entry) : e.deleted.filled = false := by
  unfold Entry.deleted; split <;> rfl

theorem deleted_epoch (e : Entry) : e.deleted.epoch = e.epoch := by
  unfold Entry.deleted; split <;> rfl

theorem deleted_revocation (e : Entry) : e.deleted.revocation = .clear := by
  unfold Entry.deleted; split <;> rfl

theorem deleted_gen_succ {e : Entry} (h : e.generation.toNat < TABLE_GENERATION_MAX) :
    (e.generation + 1).toNat = e.generation.toNat + 1 := by
  simp only [TABLE_GENERATION_MAX, Nat.reducePow, Nat.reduceSub] at h
  rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by simp only [Nat.reducePow]; omega)]

theorem deleted_generation (e : Entry) :
    e.generation.toNat < e.deleted.generation.toNat ∨
      (e.deleted.generation = e.generation ∧ e.deleted.state = .retired) := by
  unfold Entry.deleted
  split
  · rename_i h
    left
    show e.generation.toNat < (e.generation + 1).toNat
    rw [deleted_gen_succ h]; omega
  · exact Or.inr ⟨rfl, rfl⟩

theorem deleted_shaped {e : Entry} (h : e.shaped = true) : e.deleted.shaped = true := by
  have h1 : 1 ≤ e.generation.toNat ∧ e.generation.toNat ≤ TABLE_GENERATION_MAX := by
    unfold Entry.shaped at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.1, h.1.1.2⟩
  unfold Entry.deleted
  split
  · rename_i hlt
    have hg := deleted_gen_succ hlt
    simp only [TABLE_GENERATION_MAX, Nat.reducePow, Nat.reduceSub] at hlt h1
    simp [Entry.shaped, Entry.cleared, Entry.filled, hg, TABLE_GENERATION_MAX]
    omega
  · rename_i hlt
    simp only [TABLE_GENERATION_MAX, Nat.reducePow, Nat.reduceSub] at hlt h1
    simp only [Entry.shaped, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · show 1 ≤ e.generation.toNat; omega
    · show e.generation.toNat ≤ TABLE_GENERATION_MAX
      simp only [TABLE_GENERATION_MAX, Nat.reducePow, Nat.reduceSub]; omega
    · show (EntryState.retired != .retired || e.generation.toNat == TABLE_GENERATION_MAX) = true
      simp only [TABLE_GENERATION_MAX, Nat.reducePow, Nat.reduceSub]; simp; omega
    · simp [Entry.filled, Entry.cleared]

/-! ## The state after the emptying -/

/-- The tables after the deletion of the entry `e` of slot `i` of table `p`,
before the credit and the count. -/
def delState (s : State) (p i : Nat) (e : Entry) : State := (rmState s p i e).setEntry p i e.deleted

/-- The filled entry `e` of slot `i` of table `p` of a well-formed state. -/
structure At (s : State) (p i : Nat) (e : Entry) : Prop where
  wf : s.WellFormed
  entry : s.entry? p i = some e
  filled : e.filled = true

namespace At

variable {s : State} {p i : Nat} {e : Entry}

theorem mem (h : At s p i e) : (⟨p, i, e⟩ : Cell) ∈ s.cells := mk_mem_cells.2 h.entry

theorem names (h : At s p i e) : (e.ref p i).process.toNat = p ∧ (e.ref p i).slot.toNat = i :=
  cell_ref_names h.wf h.mem

theorem live (h : At s p i e) : s.live (e.ref p i) = true := live_cell_ref h.wf h.mem h.filled

theorem entryOf (h : At s p i e) : s.entryOf (e.ref p i) = e := entryOf_cell_ref h.wf h.mem

theorem eq_of_live (h : At s p i e) {y : EntryRef} (hy : s.live y = true)
    (hp : y.process.toNat = p) (hs : y.slot.toNat = i) : y = e.ref p i :=
  live_inj hy h.live (hp.trans h.names.1.symm) (hs.trans h.names.2.symm)

theorem rm_isSome (h : At s p i e) : ((rmState s p i e).entry? p i).isSome = true := by
  obtain ⟨y, hy, -⟩ := (kept_rmState s p i e).entry p i e h.entry
  rw [hy]; rfl

theorem live_del (h : At s p i e) (y : EntryRef) :
    (delState s p i e).live y = (s.live y && y != e.ref p i) := by
  have hk := kept_rmState s p i e
  have hl : (delState s p i e).live y =
      if y.process.toNat = p ∧ y.slot.toNat = i then false else (rmState s p i e).live y := by
    unfold delState State.live
    rw [deref?_eq, deref?_eq, entry?_setEntry]
    split
    · rename_i hc
      simp only [hc.1, hc.2.1, and_self, ite_true, Option.any_some, deleted_filled,
        Bool.false_and, Bool.and_false]
    · rename_i hc
      have : ¬(y.process.toNat = p ∧ y.slot.toNat = i) := fun h' => hc ⟨h'.1, h'.2, h.rm_isSome⟩
      simp only [this, ite_false]
  rw [hl, hk.live]
  split
  · rename_i hc
    cases hy : s.live y
    · rfl
    · rw [h.eq_of_live hy hc.1 hc.2]; simp
  · rename_i hc
    have : y ≠ e.ref p i := fun h' => hc (by rw [h']; exact h.names)
    simp [this]

theorem reservedAt_del (h : At s p i e) (y : EntryRef) :
    (delState s p i e).reservedAt y = (s.reservedAt y && y != e.ref p i) := by
  have hk := kept_rmState s p i e
  have hl : (delState s p i e).reservedAt y =
      if y.process.toNat = p ∧ y.slot.toNat = i then false else (rmState s p i e).reservedAt y := by
    unfold delState State.reservedAt
    rw [deref?_eq, deref?_eq, entry?_setEntry]
    split
    · rename_i hc
      have : e.deleted.reserved = false := by unfold Entry.deleted; split <;> rfl
      simp only [hc.1, hc.2.1, and_self, ite_true, Option.any_some, this, Bool.false_and,
        Bool.and_false]
    · rename_i hc
      have : ¬(y.process.toNat = p ∧ y.slot.toNat = i) := fun h' => hc ⟨h'.1, h'.2, h.rm_isSome⟩
      simp only [this, ite_false]
  rw [hl, hk.reservedAt]
  split
  · rename_i hc
    cases hy : s.reservedAt y
    · rfl
    · rw [h.eq_of_live (CapLinkLemmas.live_of_reservedAt hy) hc.1 hc.2]; simp
  · rename_i hc
    have : y ≠ e.ref p i := fun h' => hc (by rw [h']; exact h.names)
    simp [this]

theorem entryOf_del (h : At s p i e) {y : EntryRef} (hy : s.live y = true) (hne : y ≠ e.ref p i) :
    (delState s p i e).entryOf y = rmEntry s p i e y (s.entryOf y) := by
  rw [← rmState_entryOf hy]
  unfold delState
  rw [entryOf_eq, entryOf_eq, deref?_eq, deref?_eq, entry?_setEntry_ne]
  by_cases hp : y.process.toNat = p
  · exact Or.inr fun hs => hne (h.eq_of_live hy hp hs)
  · exact Or.inl hp

theorem wellFormed_del (h : At s p i e) : (delState s p i e).WellFormed :=
  wellFormed_setEntry ((kept_rmState s p i e).wellFormed h.wf) p i
    (deleted_shaped (h.wf.2.2.2.2 _ h.mem))

theorem cells_del (h : At s p i e) {c : Cell} (hc : c ∈ (delState s p i e).cells) :
    (c.process = p ∧ c.slot = i ∧ c.entry = e.deleted) ∨
      (¬(c.process = p ∧ c.slot = i) ∧ ∃ x, (⟨c.process, c.slot, x⟩ : Cell) ∈ s.cells ∧
        Keep x c.entry ∧ (x.filled = false → c.entry = x)) := by
  have hc' := mem_cells.1 hc
  unfold delState at hc'
  rw [entry?_setEntry] at hc'
  split at hc'
  · rename_i hn
    exact Or.inl ⟨hn.1, hn.2.1, (Option.some.inj hc').symm⟩
  · rename_i hn
    refine Or.inr ⟨fun h' => hn ⟨h'.1, h'.2, h.rm_isSome⟩, ?_⟩
    obtain ⟨x, hx, k⟩ := (kept_rmState s p i e).entry' hc'
    exact ⟨x, mk_mem_cells.2 hx, k⟩

theorem filled_del (h : At s p i e) {c : Cell} (hc : c ∈ (delState s p i e).cells)
    (hf : c.entry.filled = true) :
    s.live c.ref = true ∧ c.ref ≠ e.ref p i ∧ c.entry = rmEntry s p i e c.ref (s.entryOf c.ref) := by
  have hl := live_cell_ref h.wellFormed_del hc hf
  rw [h.live_del] at hl
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hl
  refine ⟨hl.1, hl.2, ?_⟩
  rw [← h.entryOf_del hl.1 hl.2, entryOf_cell_ref h.wellFormed_del hc]

theorem sum_del (h : At s p i e) {Q : Entry → Bool} (hQ : ∀ x y, Keep x y → Q y = Q x) :
    ((delState s p i e).tables.map (·.countP Q)).sum + (if Q e then 1 else 0) =
      (s.tables.map (·.countP Q)).sum + (if Q e.deleted then 1 else 0) := by
  have hk := kept_rmState s p i e
  obtain ⟨y, hy, k, -⟩ := hk.entry p i e h.entry
  unfold delState
  have := sum_countP_setEntry (rmState s p i e) Q hy e.deleted
  rw [hk.sum hQ, hQ _ _ k] at this
  exact this

theorem filledIn_del (h : At s p i e) (q : Nat) :
    (delState s p i e).filledIn q + (if q = p then 1 else 0) = s.filledIn q := by
  have hk := kept_rmState s p i e
  obtain ⟨y, hy, k, -⟩ := hk.entry p i e h.entry
  unfold delState
  have := filledIn_setEntry (rmState s p i e) hy e.deleted q
  have hrm : (rmState s p i e).filledIn q = s.filledIn q := by
    rw [filledIn_eq, filledIn_eq]; exact hk.countP (fun x y k => k.filled) q
  rw [k.filled, h.filled, deleted_filled, hrm] at this
  simpa using this

theorem filledCount_del (h : At s p i e) : (delState s p i e).filledCount + 1 = s.filledCount := by
  have := h.sum_del (Q := Entry.filled) (fun x y k => k.filled)
  rw [h.filled, deleted_filled] at this
  rw [filledCount_eq, filledCount_eq]; simpa using this

theorem fresh_del (h : At s p i e) {q : EntryRef} (hq : s.fresh q = true) :
    (delState s p i e).fresh q = true := by
  have hk := kept_rmState s p i e
  unfold delState
  rw [CapFillLemmas.fresh_iff, deref?_eq, entry?_setEntry]
  split
  · rename_i hn
    rw [CapFillLemmas.fresh_iff, deref?_eq, hn.1, hn.2.1, h.entry] at hq
    rcases hq with hq | ⟨x, hx, hf⟩
    · exact Or.inl hq
    cases hx
    refine Or.inr ⟨_, rfl, ?_⟩
    unfold CapFillLemmas.FreshAt at hf ⊢
    rw [deleted_epoch]
    rcases deleted_generation e with hg | ⟨hg, hs⟩
    · omega
    · rw [hg, hs]; rcases hf with hf | ⟨hf1, hf2⟩
      · exact Or.inl hf
      · refine Or.inr ⟨hf1, ?_⟩
        rcases hf2 with hf2 | ⟨hf2, -⟩
        · exact Or.inl hf2
        · exact Or.inr ⟨hf2, by simp⟩
  · rw [← deref?_eq, ← CapFillLemmas.fresh_iff, congrFun hk.fresh q]; exact hq

end At

end Krepi.Proofs.Capabilities.RemoveLemmas
