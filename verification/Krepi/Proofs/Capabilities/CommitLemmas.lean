module

public import Krepi.SpecProperties.Capabilities.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Capabilities.CapTableLemmas
import Krepi.Proofs.Capabilities.CapLinkLemmas
import Krepi.Proofs.Capabilities.PlaceMovingLemmas
import Krepi.Proofs.Capabilities.ReserveLemmas
import Krepi.Proofs.Capabilities.RemoveHoldsLemmas

/-!
# Capabilities: `Tables::commit` and `Tables::abort`

Nine invariants do not see a reservation made usable (`usable_iff`,
`usable_commit`); a commit of a move breaks the moves only at the source,
which it then deletes. Both entries keep every invariant (`commit_holds`,
`abort_holds`) and change the objects only by a deletion (`Deletes`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Capabilities.CommitLemmas

open Krepi.Spec.Capabilities
open Krepi.Proofs.Capabilities.CapTableLemmas Krepi.Proofs.Capabilities.RemoveHoldsLemmas

/-- An entry with a reserved state made usable. -/
def usableE (e : Entry) : Entry :=
  { e with state := match e.state with | .reservedCopy | .reservedMove => .usable | st => st }

/-- A cell with a reserved state made usable. -/
def usableC (c : Cell) : Cell := ⟨c.process, c.slot, usableE c.entry⟩

/-- The state with every reserved entry made usable. -/
def usable (s : State) : State := { s with tables := s.tables.map (·.map usableE) }

section Usable

variable {s : State}

@[simp] theorem usableE_fields (e : Entry) : (usableE e).generation = e.generation ∧
    (usableE e).epoch = e.epoch ∧ (usableE e).kind = e.kind ∧ (usableE e).rights = e.rights ∧
    (usableE e).object = e.object ∧ (usableE e).badge = e.badge ∧ (usableE e).path = e.path ∧
    (usableE e).moving = e.moving ∧ (usableE e).previous = e.previous ∧
    (usableE e).next = e.next ∧ (usableE e).firstChild = e.firstChild ∧
    (usableE e).lastChild = e.lastChild ∧ (usableE e).refs = e.refs ∧
    (usableE e).filled = e.filled ∧ ((usableE e).state != .empty) = (e.state != .empty) := by
  rcases e with ⟨_ | _ | _ | _ | _⟩ <;> simp [usableE, Entry.filled, Entry.refs] <;> rfl

@[simp] theorem usableC_fields (c : Cell) : (usableC c).process = c.process ∧
    (usableC c).slot = c.slot ∧ (usableC c).entry = usableE c.entry ∧ (usableC c).ref = c.ref :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem usable_getD (p : Nat) : (usable s).tables.getD p [] = (s.tables.getD p []).map usableE := by
  simp only [usable, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases s.tables[p]? <;> rfl

theorem usable_entry? (p i : Nat) : (usable s).entry? p i = (s.entry? p i).map usableE := by
  simp only [State.entry?, usable_getD, List.getElem?_map]

theorem usable_live : (usable s).live = s.live := by
  funext r; unfold State.live; rw [deref?_eq, usable_entry?, ← deref?_eq]; cases s.deref? r <;> simp

theorem usable_fresh : (usable s).fresh = s.fresh := by
  funext r; unfold State.fresh; rw [deref?_eq, usable_entry?, ← deref?_eq]; cases s.deref? r <;> simp

theorem usable_entryOf (r : EntryRef) : (usable s).entryOf r = usableE (s.entryOf r) := by
  unfold State.entryOf; rw [deref?_eq, usable_entry?, ← deref?_eq]; cases s.deref? r <;> rfl

theorem usable_chainFrom (n : Nat) (q : EntryRef) : (usable s).chainFrom q n = s.chainFrom q n := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih => simp only [State.chainFrom, usable_live, usable_entryOf, ih, usableE_fields]

theorem usable_cells : (usable s).cells = s.cells.map usableC := by
  simp only [State.cells, usable, List.zipIdx_map, List.flatMap_map, List.map_flatMap, List.map_map,
    Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq]
  rfl

theorem usable_filledIn (p : Nat) : (usable s).filledIn p = s.filledIn p := by
  simp only [filledIn_eq, usable_getD, List.countP_map, Function.comp_def, usableE_fields]

/-- The invariants but the marks and the moves hold exactly when they hold after `usable`. -/
theorem usable_iff : ((usable s).EpochsMatch ∧ (usable s).ObjectsFresh ∧ (usable s).RefsFresh ∧
    (usable s).LinksMatch ∧ (usable s).ChildrenListed ∧ (usable s).PathsMatch ∧
    (usable s).Attenuated ∧ (usable s).Counted ∧ (usable s).UsageCovers) ↔
    (s.EpochsMatch ∧ s.ObjectsFresh ∧ s.RefsFresh ∧ s.LinksMatch ∧ s.ChildrenListed ∧
      s.PathsMatch ∧ s.Attenuated ∧ s.Counted ∧ s.UsageCovers) := by
  have hl : (usable s).tables.length = s.tables.length := List.length_map _
  have hf : (usable s).filledCount = s.filledCount := by
    simp only [filledCount_eq, usable, List.map_map, Function.comp_def, List.countP_map,
      usableE_fields]
  have hc (r : EntryRef) : (usable s).childrenOf r = s.childrenOf r := by
    simp only [State.childrenOf, State.filledCells, usable_cells, State.nearest, usable_live,
      List.filter_map, List.map_map, Function.comp_def, usableC_fields, usableE_fields]
  have hn (q : Krepi.Spec.Objects.Pool) (i : Nat) : (usable s).holders q i = s.holders q i := by
    simp only [holders_eq, usable, List.map_map, Function.comp_def, List.countP_map,
      State.countsFor, usableE_fields]; rfl
  have ho : (usable s).objects = s.objects := rfl
  have hk : (usable s).counts = s.counts := rfl
  have hlo : (usable s).liveOrNone = s.liveOrNone := by funext r; simp only [State.liveOrNone, usable_live]
  simp only [State.EpochsMatch, State.ObjectsFresh, State.RefsFresh, State.LinksMatch,
    State.ChildrenListed, State.PathsMatch, State.Attenuated, State.Counted, State.UsageCovers,
    usable_cells, List.forall_mem_map, State.epochOk, State.objectFresh, State.linkOk,
    State.childrenOk, State.children, State.pathOk, State.attenuated, State.usageOk, State.countAt,
    State.nearest, usable_live, usable_fresh, usable_entryOf, usable_chainFrom, hf, hc, hn, ho, hk,
    hlo, usable_filledIn, usableE_fields, usableC_fields, hl]

/-- Making a filled entry usable leaves `usable` unchanged. -/
theorem usable_commit {p i : Nat} {e : Entry} (hd : s.entry? p i = some e) (hf : e.filled = true) :
    usable (s.setEntry p i { e with state := .usable }) = usable s := by
  have h1 : usableE { e with state := .usable } = usableE e := by
    revert hf; rcases e with ⟨_ | _ | _ | _ | _⟩ <;> simp [Entry.filled, usableE]
  have h2 : (usable s).entry? p i = some (usableE e) := by rw [usable_entry?, hd]; rfl
  rw [← PlaceMovingLemmas.setEntry_self h2]
  simp only [usable, State.setEntry, List.map_set, State.mk.injEq, true_and, and_true]
  rw [← h1, ← usable_getD (s := s)]; rfl

end Usable

/-- The state after `commit` makes the reservation `r` with entry `e` usable. -/
def commitSet (s : State) (r : EntryRef) (e : Entry) : State :=
  s.setEntry r.process.toNat r.slot.toNat { e with state := .usable }

section Commit

variable {s s' : State} {r : EntryRef} {e : Entry} {hd : UInt64}

theorem checkCommit_ok (h : s.checkCommit r = .ok e) : s.deref? r = some e ∧ s.reservedAt r ∧
    (e.state = .reservedMove → s.live (e.path.headD .none) = true ∧
      (s.deref? (e.path.headD .none)).any (·.moving == r) = true) ∧
    s.markedAncestor e.path = false := by
  unfold State.checkCommit at h
  split at h
  · rename_i e' hd
    simp only at h
    split at h; · cases h
    split at h; · cases h
    split at h; · cases h
    cases h
    rename_i h1 h2 h3
    refine ⟨hd, by simpa using h1, fun hs => ?_, by simpa using h3⟩
    simpa [hs] using h2
  · cases h

theorem commit_ok (h : s.commit r = .ok (s', hd)) : ∃ e, s.checkCommit r = .ok e ∧
    (e.state = .reservedMove ∧ (commitSet s r e).remove (e.path.headD .none).process.toNat
      (e.path.headD .none).slot.toNat = .ok s' ∨ e.state ≠ .reservedMove ∧ s' = commitSet s r e) := by
  unfold State.commit at h
  rw [cap_bind_ok] at h
  obtain ⟨e, he, h⟩ := h
  refine ⟨e, he, ?_⟩
  simp only at h
  split at h <;> rename_i hs
  · rw [cap_bind_ok] at h
    obtain ⟨s2, h2, h⟩ := h
    rw [cap_pure_ok, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact Or.inl ⟨by simpa using hs, h2⟩
  · rw [cap_pure_ok, Prod.mk.injEq] at h
    exact Or.inr ⟨by simpa using hs, h.1.symm⟩

/-- The entry of a reservation is reserved, so filled. -/
theorem reserved_state (hd : s.deref? r = some e) (hr : s.reservedAt r = true) :
    (e.state = .reservedCopy ∨ e.state = .reservedMove) ∧ e.filled = true := by
  unfold State.reservedAt at hr; rw [hd] at hr
  cases h : e.state <;> simp_all [Entry.reserved, Entry.filled]

theorem commitSet_wellFormed (hw : s.WellFormed) (hd : s.deref? r = some e) (hf : e.filled = true) :
    (commitSet s r e).WellFormed := by
  refine wellFormed_setEntry hw _ _ ?_
  have h := hw.2.2.2.2 _ (mk_mem_cells.2 hd)
  revert h hf; rcases e with ⟨_ | _ | _ | _ | _⟩ <;> simp [Entry.shaped, Entry.filled]

/-- A call of `commit` keeps the state well-formed. -/
theorem commitCall_wellFormed (hw : s.WellFormed) (h : s.commit r = .ok (s', hd)) : s'.WellFormed := by
  obtain ⟨e, hc, h⟩ := commit_ok h
  obtain ⟨hd, hr, -⟩ := checkCommit_ok hc
  have hw1 := commitSet_wellFormed hw hd (reserved_state hd hr).2
  exact h.elim (fun ⟨_, h⟩ => remove_wellFormed hw1 h) fun ⟨_, h⟩ => h ▸ hw1

/-- A call of `commit` keeps every functional invariant. -/
theorem commitCall_holds (hw : s.WellFormed) (hh : s.Holds) (h : s.commit r = .ok (s', hd)) :
    s'.Holds := by
  obtain ⟨e, hc, h⟩ := commit_ok h
  obtain ⟨hd, hr, -, -⟩ := checkCommit_ok hc
  obtain ⟨hst, hfl⟩ := reserved_state hd hr
  obtain ⟨hE, hO, hR, hL, hC, hP, hA, hN, hU, hM, hMv⟩ := hh
  have hl := CapLinkLemmas.live_of_reservedAt hr
  have hcell : (⟨r.process.toNat, r.slot.toNat, e⟩ : Cell) ∈ s.cells := mk_mem_cells.2 hd
  have hU1 : usable (commitSet s r e) = usable s := usable_commit hd hfl
  obtain ⟨hE', hO', hR', hL', hC', hP', hA', hN', hU'⟩ :=
    (usable_iff (s := commitSet s r e)).1 (by rw [hU1]; exact usable_iff.2 ⟨hE, hO, hR, hL, hC, hP, hA, hN, hU⟩)
  have hmv0 : e.moving.isNone = true := by
    have := hMv _ hcell hfl
    rcases hst with h' | h' <;> simp [State.moveOk, h'] at this <;> first | exact this | exact this.1
  have hM' : (commitSet s r e).MarksShaped := by
    intro c hc hm
    rw [mem_cells, commitSet, entry?_setEntry] at hc
    split at hc
    · rw [← Option.some.inj hc] at hm
      have h5 : e.state = .usable := (hM _ hcell hm).1
      rcases hst with h' | h' <;> simp [h5] at h'
    · exact hM c (mem_cells.2 hc) hm
  have hmv : ∀ c ∈ (commitSet s r e).cells, c.entry.filled = true → (commitSet s r e).moveOk c ∨
      e.state = .reservedMove ∧ c.process = (e.path.headD .none).process.toNat ∧
        c.slot = (e.path.headD .none).slot.toNat := by
    rintro ⟨cp, ci, ce⟩ hc hfc
    rw [mem_cells, commitSet, entry?_setEntry] at hc
    split at hc
    · cases hc; left; simp [State.moveOk, hmv0]
    have hc' := mk_mem_cells.2 hc
    have h0 := hMv _ hc' hfc
    by_cases hm : ce.moving = r
    · right
      simp only [State.moveOk, hm, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, entryOf_eq, hd,
        Option.getD_some] at h0
      rcases h0.1 with h1 | ⟨⟨⟨-, -⟩, h2⟩, h3⟩
      · rw [(live_iff.1 hl).1] at h1; cases h1
      refine ⟨h2, ?_⟩
      have h4 : e.path.headD .none = (⟨cp, ci, ce⟩ : Cell).ref := by
        rw [List.headD_eq_head?_getD, h3]; rfl
      rw [h4]; exact ⟨(cell_ref_names hw hc').1.symm, (cell_ref_names hw hc').2.symm⟩
    left
    have hlive : (commitSet s r e).live = s.live := by rw [← usable_live, hU1, usable_live]
    have hrs : (commitSet s r e).reservedAt ce.moving = s.reservedAt ce.moving ∧
        (s.reservedAt ce.moving = true → (commitSet s r e).entryOf ce.moving = s.entryOf ce.moving) := by
      by_cases hpi : ce.moving.process.toNat = r.process.toNat ∧ ce.moving.slot.toNat = r.slot.toNat
      · have h2 : s.reservedAt ce.moving = false := by
          cases h3 : s.reservedAt ce.moving
          · rfl
          · exact absurd (live_inj (CapLinkLemmas.live_of_reservedAt h3) hl hpi.1 hpi.2) hm
        have h4 : (commitSet s r e).deref? ce.moving = some { e with state := .usable } := by
          rw [deref?_eq, hpi.1, hpi.2]; exact entry?_setEntry_self _ (by rw [← deref?_eq, hd]; rfl)
        refine ⟨?_, fun h => by rw [h2] at h; cases h⟩
        rw [h2]; simp [State.reservedAt, h4, Entry.reserved]
      · have h1 : (commitSet s r e).deref? ce.moving = s.deref? ce.moving :=
          entry?_setEntry_ne _ _ (by omega)
        simp only [State.reservedAt, State.entryOf, h1, implies_true, and_self]
    refine ReserveLemmas.moveOk_of_old h0 hrs.1 (fun h => by simp only [hrs.2 h, and_self])
      (by rw [hlive]) (fun _ h => ?_)
    have := congrArg Entry.moving
      (show usableE ((commitSet s r e).entryOf (ce.path.headD .none)) =
        usableE (s.entryOf (ce.path.headD .none)) by
        rw [← usable_entryOf, hU1, usable_entryOf])
    simp only [usableE_fields] at this; rw [this]; exact h
  rcases h with ⟨hs, h2⟩ | ⟨hs, rfl⟩
  · exact remove_holds_of (commitSet_wellFormed hw hd hfl) ⟨hE', hO', hR', hL', hC', hP', hA', hN',
      hU', hM'⟩ (fun c hc hf hn => (hmv c hc hf).resolve_right fun h => hn ⟨h.2.1, h.2.2⟩) h2
  · exact ⟨hE', hO', hR', hL', hC', hP', hA', hN', hU', hM',
      fun c hc hf => (hmv c hc hf).resolve_right fun h => hs h.1⟩

/-- `s'` keeps the objects, counts and filled entries of `s`, or deletes from a state with them. -/
def Deletes (s s' : State) : Prop :=
  s'.objects = s.objects ∧ s'.counts = s.counts ∧ s'.filledIn = s.filledIn ∨
    ∃ (t : State) (p i : Nat), t.WellFormed ∧ t.objects = s.objects ∧ t.counts = s.counts ∧
      t.filledIn = s.filledIn ∧ (t.entry? p i).any Entry.filled = true ∧ t.remove p i = .ok s'

/-- The filled entries after `Deletes`: the same, or one fewer in one table. -/
theorem Deletes.filledIn (h : Deletes s s') : s'.filledIn = s.filledIn ∨
    ∃ p, ∀ q, s'.filledIn q + (if q = p then 1 else 0) = s.filledIn q := by
  rcases h with ⟨-, -, h⟩ | ⟨t, p, i, hw, -, -, hf, hp, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨p, fun q => by simpa [hp, hf] using remove_filledIn hw h q⟩

/-- A call of `commit` keeps the objects, or deletes the source of a move. -/
theorem commitCall_objects (hw : s.WellFormed) (h : s.commit r = .ok (s', hd)) : Deletes s s' := by
  obtain ⟨e, hc, h⟩ := commit_ok h
  obtain ⟨hd, hr, hsrc, -⟩ := checkCommit_ok hc
  have hfl := (reserved_state hd hr).2
  have hU : usable (commitSet s r e) = usable s := usable_commit hd hfl
  have hf : (commitSet s r e).filledIn = s.filledIn :=
    funext fun q => by rw [← usable_filledIn, hU, usable_filledIn]
  rcases h with ⟨hs, h2⟩ | ⟨-, rfl⟩
  · have hl : (commitSet s r e).live (e.path.headD .none) = true := by
      rw [← usable_live, hU, usable_live]; exact (hsrc hs).1
    obtain ⟨-, x, hx, hxf, -⟩ := live_iff.1 hl
    exact Or.inr ⟨_, _, _, commitSet_wellFormed hw hd hfl, rfl, rfl, hf,
      by rw [← deref?_eq, hx]; exact hxf, h2⟩
  · exact Or.inl ⟨rfl, rfl, hf⟩

theorem commitCall_filledIn (hw : s.WellFormed) (h : s.commit r = .ok (s', hd)) :
    s'.filledIn = s.filledIn ∨ ∃ p, ∀ q, s'.filledIn q + (if q = p then 1 else 0) = s.filledIn q :=
  (commitCall_objects hw h).filledIn

/-- `commit` keeps the state well-formed (the shape of `CommitWellFormed`). -/
theorem commit_wellFormed (hw : s.WellFormed) (h : State.Step .commit s s') : s'.WellFormed :=
  let ⟨_, _, h⟩ := h; commitCall_wellFormed hw h

/-- `commit` keeps every functional invariant (the eleven `Commit…` statements). -/
theorem commit_holds (hw : s.WellFormed) (hh : s.Holds) (h : State.Step .commit s s') : s'.Holds :=
  let ⟨_, _, h⟩ := h; commitCall_holds hw hh h

end Commit

section Abort

variable {s s' : State} {r : EntryRef} {v : AbortResult}

theorem abort_ok (h : s.abort r = .ok (s', v)) : s.reservedAt r = false ∧ s' = s ∨
    s.reservedAt r = true ∧ s.remove r.process.toNat r.slot.toNat = .ok s' := by
  unfold State.abort at h
  split at h <;> rename_i hr
  · cases h2 : s.remove r.process.toNat r.slot.toNat <;> simp [h2, Except.map] at h
    exact Or.inr ⟨hr, by rw [h.1]⟩
  · cases h; exact Or.inl ⟨by simpa using hr, rfl⟩

/-- A call of `abort` keeps the state well-formed. -/
theorem abortCall_wellFormed (hw : s.WellFormed) (h : s.abort r = .ok (s', v)) : s'.WellFormed :=
  (abort_ok h).elim (fun ⟨_, h⟩ => h ▸ hw) fun ⟨_, h⟩ => remove_wellFormed hw h

/-- A call of `abort` keeps every functional invariant. -/
theorem abortCall_holds (hw : s.WellFormed) (hh : s.Holds) (h : s.abort r = .ok (s', v)) :
    s'.Holds := (abort_ok h).elim (fun ⟨_, h⟩ => h ▸ hh) fun ⟨_, h⟩ => remove_holds hw hh h

/-- A call of `abort` changes nothing or deletes the reservation. -/
theorem abortCall_objects (hw : s.WellFormed) (h : s.abort r = .ok (s', v)) : Deletes s s' := by
  rcases abort_ok h with ⟨-, rfl⟩ | ⟨hr, h⟩
  · exact Or.inl ⟨rfl, rfl, rfl⟩
  · obtain ⟨-, x, hx, hxf, -⟩ := live_iff.1 (CapLinkLemmas.live_of_reservedAt hr)
    exact Or.inr ⟨s, _, _, hw, rfl, rfl, rfl, by rw [← deref?_eq, hx]; exact hxf, h⟩

theorem abortCall_filledIn (hw : s.WellFormed) (h : s.abort r = .ok (s', v)) :
    s'.filledIn = s.filledIn ∨ ∃ p, ∀ q, s'.filledIn q + (if q = p then 1 else 0) = s.filledIn q :=
  (abortCall_objects hw h).filledIn

/-- `abort` keeps the state well-formed (the shape of `AbortWellFormed`). -/
theorem abort_wellFormed (hw : s.WellFormed) (h : State.Step .abort s s') : s'.WellFormed :=
  let ⟨_, _, h⟩ := h; abortCall_wellFormed hw h

/-- `abort` keeps every functional invariant (the eleven `Abort…` statements). -/
theorem abort_holds (hw : s.WellFormed) (hh : s.Holds) (h : State.Step .abort s s') : s'.Holds :=
  let ⟨_, _, h⟩ := h; abortCall_holds hw hh h

end Abort

end Krepi.Proofs.Capabilities.CommitLemmas
