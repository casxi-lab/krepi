module

public import Krepi.SpecProperties.Capabilities.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Objects.TableLemmas

/-!
# Capabilities: lemmas about the tables and their cells

Lemmas about the state of the specification of the `capabilities`
component, for general states, that the proofs of the write entries and of
the transitions of the composed layer share:

- results: `cap_bind_ok` and `cap_pure_ok` take apart a `do` block of
  `Except` that succeeds, and `cap_throw_bind_ne` closes the branch of a
  `throw`;
- the cells of the tables: membership (`mem_cells`, `forall_cells`), the
  bounds of a well-formed state (`entry?_lt`, `entry?_isSome_of_lt`), the
  entry after `setEntry` (`entry?_setEntry`) and after `update`
  (`update_of_live`, `update_of_not_live`);
- references: the reference of a cell names it (`deref?_cell_ref`), a live
  reference is the reference of a filled cell (`live_cell`), and the
  references of the slot of a table (`ref_names`);
- counts over the cells as sums over the tables (`countP_cells`), after one
  entry is replaced (`sum_countP_setEntry`), and the filled entries
  (`filledCount_eq`, `filledIn_setEntry`), the holders of a slot
  (`holders_eq`) and the children of an entry (`length_childrenOf`,
  `mem_childrenOf`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Capabilities.CapTableLemmas

open Krepi.Spec.Capabilities
open Krepi.Spec.Objects (Kind ObjectRef ObjectTable Pool Slot QuotaRecord)

/-! ## Results -/

/-- A bind succeeds exactly when its first step succeeds and its continuation
succeeds on that value. -/
theorem cap_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β} :
    x >>= f = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

/-- `pure a` succeeds with `a` alone. -/
theorem cap_pure_ok {ε α : Type} {a b : α} : (pure a : Except ε α) = .ok b ↔ a = b := by
  simp [pure, Except.pure]

/-- A `throw` followed by anything does not succeed. -/
theorem cap_throw_bind_ne {ε α β : Type} (e : ε) (f : α → Except ε β) (b : β) :
    ((throw e : Except ε α) >>= f) ≠ .ok b := by
  simp [throw, throwThe, MonadExceptOf.throw, Except.bind, bind]

/-! ## Lists -/

/-- The sum of a map after one element is replaced. -/
theorem cap_sum_map_set {α : Type} (f : α → Nat) (l : List α) (i : Nat) (a : α)
    (h : i < l.length) : ((l.set i a).map f).sum + f l[i] = (l.map f).sum + f a := by
  induction l generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero => simp; omega
    | succ i =>
      simp only [List.length_cons] at h
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons, List.getElem_cons_succ]
      have := ih i (by omega)
      omega

/-- A `!a || b` whose `b` only matters when `a` holds. -/
theorem or_not_congr {a b b' : Bool} (h : a = true → b = b') : (!a || b) = (!a || b') := by
  cases a <;> simp_all

/-! ## Cells -/

theorem entry?_eq (s : State) (p i : Nat) : s.entry? p i = (s.tables.getD p [])[i]? := rfl

/-- A cell is in the cells of the tables exactly when its entry is the entry
of its slot. -/
theorem mem_cells {s : State} {c : Cell} :
    c ∈ s.cells ↔ s.entry? c.process c.slot = some c.entry := by
  obtain ⟨p, i, e⟩ := c
  simp only [State.cells, List.mem_flatMap, List.mem_map, State.entry?, Prod.exists]
  constructor
  · rintro ⟨t, q, hq, e', j, hj, h⟩
    simp only [Cell.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rw [List.mem_zipIdx_iff_getElem?] at hq hj
    simp only at hq hj
    simp [List.getD_eq_getElem?_getD, hq, hj]
  · intro h
    rw [List.getD_eq_getElem?_getD] at h
    cases ht : s.tables[p]? with
    | none => simp [ht] at h
    | some t =>
      rw [ht] at h
      refine ⟨t, p, ?_, e, i, ?_, rfl⟩
      · rw [List.mem_zipIdx_iff_getElem?]; exact ht
      · rw [List.mem_zipIdx_iff_getElem?]; simpa using h

theorem mk_mem_cells {s : State} {p i : Nat} {e : Entry} :
    (⟨p, i, e⟩ : Cell) ∈ s.cells ↔ s.entry? p i = some e := mem_cells

/-- A property of every cell is a property of the entry of every slot. -/
theorem forall_cells {s : State} {P : Cell → Prop} :
    (∀ c ∈ s.cells, P c) ↔ ∀ p i e, s.entry? p i = some e → P ⟨p, i, e⟩ := by
  constructor
  · intro h p i e he
    exact h _ (mk_mem_cells.2 he)
  · intro h c hc
    exact h c.process c.slot c.entry (mem_cells.1 hc)

/-- The slots of a well-formed state: an entry lies in a table of a process
slot, below `capability_slots`. -/
theorem entry?_lt {s : State} (hw : s.WellFormed) {p i : Nat} {e : Entry}
    (h : s.entry? p i = some e) : p < s.tables.length ∧ i < s.slots := by
  rw [entry?_eq, List.getD_eq_getElem?_getD] at h
  cases ht : s.tables[p]? with
  | none => simp [ht] at h
  | some t =>
    rw [ht] at h
    obtain ⟨hp, -⟩ := List.getElem?_eq_some_iff.1 ht
    have hl := hw.2.2.1 t (List.mem_of_getElem? ht)
    obtain ⟨hi, -⟩ := List.getElem?_eq_some_iff.1 (by simpa using h)
    exact ⟨hp, hl ▸ hi⟩

theorem entry?_isSome_of_lt {s : State} (hw : s.WellFormed) {p i : Nat}
    (hp : p < s.tables.length) (hi : i < s.slots) : (s.entry? p i).isSome = true := by
  rw [entry?_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]
  have hl := hw.2.2.1 _ (List.getElem_mem hp)
  simp [hl, hi]

theorem entry?_none_of_le {s : State} {p i : Nat} (h : s.tables.length ≤ p) :
    s.entry? p i = none := by
  rw [entry?_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
  simp

/-- The slots of a well-formed state hold at most $2^{16}$ entries, and the
process slots fewer than $2^{32}$. -/
theorem slots_le {s : State} (hw : s.WellFormed) : s.slots ≤ 2 ^ 16 := hw.1

theorem tables_length_lt {s : State} (hw : s.WellFormed) : s.tables.length < 2 ^ 32 := by
  rw [hw.2.1]; exact Krepi.Proofs.Objects.capacity_lt _ _

/-! ## `setEntry` -/

@[simp] theorem setEntry_objects (s : State) (p i : Nat) (e : Entry) :
    (s.setEntry p i e).objects = s.objects := rfl

@[simp] theorem setEntry_counts (s : State) (p i : Nat) (e : Entry) :
    (s.setEntry p i e).counts = s.counts := rfl

@[simp] theorem setEntry_slots (s : State) (p i : Nat) (e : Entry) :
    (s.setEntry p i e).slots = s.slots := rfl

@[simp] theorem length_setEntry (s : State) (p i : Nat) (e : Entry) :
    (s.setEntry p i e).tables.length = s.tables.length := by
  simp [State.setEntry]

theorem getD_setEntry (s : State) (p i : Nat) (e : Entry) (q : Nat) :
    (s.setEntry p i e).tables.getD q [] =
      if q = p then (s.tables.getD p []).set i e else s.tables.getD q [] := by
  simp only [State.setEntry, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases hq : q = p
  · subst hq
    by_cases hl : q < s.tables.length
    · simp [hl]
    · simp [hl]
  · simp [hq, Ne.symm hq]

/-- The entry of a slot after `setEntry`: the new one at its slot when that
slot holds an entry, the old one elsewhere. -/
theorem entry?_setEntry (s : State) (p i : Nat) (e : Entry) (q j : Nat) :
    (s.setEntry p i e).entry? q j =
      if q = p ∧ j = i ∧ (s.entry? p i).isSome then some e else s.entry? q j := by
  simp only [entry?_eq, getD_setEntry]
  by_cases hq : q = p
  · subst hq
    simp only [ite_true, true_and]
    generalize s.tables.getD q [] = t
    rw [List.getElem?_set]
    by_cases hj : j = i
    · subst hj
      by_cases hl : j < t.length
      · simp [hl]
      · simp [hl]
    · simp [hj, Ne.symm hj]
  · simp [hq]

theorem entry?_setEntry_self {s : State} {p i : Nat} (e : Entry) (h : (s.entry? p i).isSome) :
    (s.setEntry p i e).entry? p i = some e := by
  simp [entry?_setEntry, h]

theorem entry?_setEntry_ne (s : State) {p i q j : Nat} (e : Entry) (h : q ≠ p ∨ j ≠ i) :
    (s.setEntry p i e).entry? q j = s.entry? q j := by
  rw [entry?_setEntry, ite_eq_right]
  rintro ⟨h₁, h₂, -⟩
  rcases h with h | h <;> contradiction

theorem setEntry_lengths (s : State) (p i : Nat) (e : Entry) (q : Nat) :
    ((s.setEntry p i e).tables.getD q []).length = (s.tables.getD q []).length := by
  rw [getD_setEntry]; split <;> simp_all

/-- `setEntry` keeps a well-formed state well-formed when its entry is shaped. -/
theorem wellFormed_setEntry {s : State} (hw : s.WellFormed) (p i : Nat) {e : Entry}
    (he : e.shaped = true) : (s.setEntry p i e).WellFormed := by
  refine ⟨hw.1, by simpa using hw.2.1, ?_, hw.2.2.2.1, ?_⟩
  · intro t ht
    obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem ht
    have e1 : (s.setEntry p i e).tables[q] = (s.setEntry p i e).tables.getD q [] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq]
    rw [e1, setEntry_lengths]
    have hq' : q < s.tables.length := by simpa using hq
    have e2 : s.tables.getD q [] = s.tables[q] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq']
    rw [e2]; exact hw.2.2.1 _ (List.getElem_mem hq')
  · rw [forall_cells]
    intro q j x hx
    rw [entry?_setEntry] at hx
    split at hx
    · simp only [Option.some.injEq] at hx; exact hx ▸ he
    · exact hw.2.2.2.2 _ (mk_mem_cells.2 hx)

/-! ## References -/

theorem deref?_eq (s : State) (r : EntryRef) :
    s.deref? r = s.entry? r.process.toNat r.slot.toNat := rfl

theorem entryOf_eq (s : State) (r : EntryRef) : s.entryOf r = (s.deref? r).getD default := rfl

theorem toNat_ofNat16 {i : Nat} (h : i < 2 ^ 16) : (UInt16.ofNat i).toNat = i := by
  rw [UInt16.toNat_ofNat']; exact Nat.mod_eq_of_lt h

theorem toNat_ofNat32 {i : Nat} (h : i < 2 ^ 32) : (UInt32.ofNat i).toNat = i := by
  rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt h

/-- The process slot and slot number of the reference of a cell are those of
the cell. -/
theorem cell_ref_names {s : State} (hw : s.WellFormed) {c : Cell} (hc : c ∈ s.cells) :
    c.ref.process.toNat = c.process ∧ c.ref.slot.toNat = c.slot := by
  obtain ⟨hp, hi⟩ := entry?_lt hw (mem_cells.1 hc)
  exact ⟨toNat_ofNat32 (Nat.lt_trans hp (tables_length_lt hw)),
    toNat_ofNat16 (Nat.lt_of_lt_of_le hi hw.1)⟩

theorem deref?_cell_ref {s : State} (hw : s.WellFormed) {c : Cell} (hc : c ∈ s.cells) :
    s.deref? c.ref = some c.entry := by
  obtain ⟨h1, h2⟩ := cell_ref_names hw hc
  rw [deref?_eq, h1, h2]; exact mem_cells.1 hc

theorem entryOf_cell_ref {s : State} (hw : s.WellFormed) {c : Cell} (hc : c ∈ s.cells) :
    s.entryOf c.ref = c.entry := by
  rw [entryOf_eq, deref?_cell_ref hw hc]; rfl

theorem cell_ref_epoch (c : Cell) : c.ref.epoch = c.entry.epoch := rfl
theorem cell_ref_generation (c : Cell) : c.ref.generation = c.entry.generation := rfl

/-- A reference is live exactly when it is not none and names a filled entry
at both of its generations. -/
theorem live_iff {s : State} {q : EntryRef} :
    s.live q = true ↔ q.isNone = false ∧ ∃ e, s.deref? q = some e ∧ e.filled = true ∧
      e.epoch = q.epoch ∧ e.generation = q.generation := by
  unfold State.live
  cases hd : s.deref? q with
  | none => simp
  | some e => simp [Option.any, Bool.and_eq_true, beq_iff_eq, and_assoc]

theorem isNone_iff (q : EntryRef) : q.isNone = true ↔ q.generation = 0 := by
  simp [EntryRef.isNone]

theorem not_live_none (s : State) : s.live .none = false := rfl

/-- The entry of a shaped cell has a generation of at least 1, so its
reference is not none. -/
theorem cell_ref_isNone {s : State} (hw : s.WellFormed) {c : Cell} (hc : c ∈ s.cells) :
    c.ref.isNone = false := by
  have h := hw.2.2.2.2 c hc
  simp only [Entry.shaped, Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 := h.1.1.1
  simp only [EntryRef.isNone, cell_ref_generation, beq_eq_false_iff_ne, ne_eq]
  intro h0; rw [h0] at h1; simp at h1

/-- The reference of a filled cell is live. -/
theorem live_cell_ref {s : State} (hw : s.WellFormed) {c : Cell} (hc : c ∈ s.cells)
    (hf : c.entry.filled = true) : s.live c.ref = true :=
  live_iff.2 ⟨cell_ref_isNone hw hc, c.entry, deref?_cell_ref hw hc, hf, rfl, rfl⟩

/-- A live reference is the reference of a filled cell, the cell of the slot
that it names. -/
theorem live_cell {s : State} {q : EntryRef} (h : s.live q = true) :
    ∃ e, s.deref? q = some e ∧ e.filled = true ∧
      (⟨q.process.toNat, q.slot.toNat, e⟩ : Cell) ∈ s.cells ∧
      (⟨q.process.toNat, q.slot.toNat, e⟩ : Cell).ref = q ∧ s.entryOf q = e := by
  obtain ⟨-, e, hd, hf, he, hg⟩ := live_iff.1 h
  refine ⟨e, hd, hf, mk_mem_cells.2 hd, ?_, by rw [entryOf_eq, hd]; rfl⟩
  simp only [Cell.ref, Entry.ref, UInt32.ofNat_toNat, UInt16.ofNat_toNat, he, hg]

/-- The entry that a live reference names is filled. -/
theorem entryOf_filled {s : State} {q : EntryRef} (h : s.live q = true) :
    (s.entryOf q).filled = true := by
  obtain ⟨e, -, hf, -, -, he⟩ := live_cell h
  rw [he]; exact hf

/-- Two references that name the same slot have the same slot numbers. -/
theorem ref_ext {q q' : EntryRef} (hp : q.process.toNat = q'.process.toNat)
    (hs : q.slot.toNat = q'.slot.toNat) (he : q.epoch = q'.epoch)
    (hg : q.generation = q'.generation) : q = q' := by
  obtain ⟨a, b, c, d⟩ := q
  obtain ⟨a', b', c', d'⟩ := q'
  simp only at hp hs he hg
  have : a = a' := UInt32.toNat_inj.1 hp
  have : c = c' := UInt16.toNat_inj.1 hs
  subst_vars; rfl

/-- Two live references that name the same slot are equal. -/
theorem live_inj {s : State} {q q' : EntryRef} (h : s.live q = true) (h' : s.live q' = true)
    (hp : q.process.toNat = q'.process.toNat) (hs : q.slot.toNat = q'.slot.toNat) : q = q' := by
  obtain ⟨-, e, hd, -, he, hg⟩ := live_iff.1 h
  obtain ⟨-, e', hd', -, he', hg'⟩ := live_iff.1 h'
  rw [deref?_eq, hp, hs, ← deref?_eq, hd'] at hd
  cases hd
  exact ref_ext hp hs (he.symm.trans he') (hg.symm.trans hg')

/-! ## `update` -/

theorem update_of_live {s : State} {q : EntryRef} (f : Entry → Entry) (h : s.live q = true) :
    ∃ e, s.deref? q = some e ∧ s.update q f = s.setEntry q.process.toNat q.slot.toNat (f e) := by
  obtain ⟨-, e, hd, -⟩ := live_iff.1 h
  refine ⟨e, hd, ?_⟩
  unfold State.update; rw [hd]; simp [h]

theorem update_of_not_live {s : State} {q : EntryRef} (f : Entry → Entry)
    (h : s.live q = false) : s.update q f = s := by
  unfold State.update
  split <;> simp_all

@[simp] theorem update_objects (s : State) (q : EntryRef) (f : Entry → Entry) :
    (s.update q f).objects = s.objects := by
  unfold State.update; split <;> (try split) <;> rfl

@[simp] theorem update_counts (s : State) (q : EntryRef) (f : Entry → Entry) :
    (s.update q f).counts = s.counts := by
  unfold State.update; split <;> (try split) <;> rfl

@[simp] theorem update_slots (s : State) (q : EntryRef) (f : Entry → Entry) :
    (s.update q f).slots = s.slots := by
  simp [State.slots]

/-! ## Counts over the cells -/

theorem countP_cells (s : State) (P : Entry → Bool) :
    s.cells.countP (fun c => P c.entry) = (s.tables.map (·.countP P)).sum := by
  unfold State.cells
  rw [List.countP_flatMap]
  congr 1
  have key : ∀ (l : List (List Entry)) (n : Nat),
      (l.zipIdx n).map (List.countP (fun c : Cell => P c.entry) ∘
        fun x : List Entry × Nat => x.1.zipIdx.map fun y : Entry × Nat => (⟨x.2, y.2, y.1⟩ : Cell)) =
        l.map (·.countP P) := by
    intro l
    induction l with
    | nil => intro n; rfl
    | cons t ts ih =>
      intro n
      simp only [List.zipIdx_cons, List.map_cons, Function.comp_apply, ih (n + 1)]
      congr 1
      rw [List.countP_map]
      have h2 : ∀ (u : List Entry) (m : Nat),
          (u.zipIdx m).countP ((fun c : Cell => P c.entry) ∘ fun y : Entry × Nat =>
            (⟨n, y.2, y.1⟩ : Cell)) = u.countP P := by
        intro u
        induction u with
        | nil => intro m; rfl
        | cons x xs ihx =>
          intro m
          simp only [List.zipIdx_cons, List.countP_cons, ihx (m + 1), Function.comp_apply]
      exact h2 t 0
  exact key s.tables 0

/-- A count over the tables after `setEntry` of a slot that holds an entry: the
old entry out, the new one in. -/
theorem sum_countP_setEntry (s : State) (P : Entry → Bool) {p i : Nat} {e₀ : Entry}
    (h : s.entry? p i = some e₀) (e : Entry) :
    ((s.setEntry p i e).tables.map (·.countP P)).sum + (if P e₀ then 1 else 0) =
      (s.tables.map (·.countP P)).sum + (if P e then 1 else 0) := by
  rw [entry?_eq, List.getD_eq_getElem?_getD] at h
  cases ht : s.tables[p]? with
  | none => simp [ht] at h
  | some t =>
    rw [ht, Option.getD_some] at h
    obtain ⟨hp, htp⟩ := List.getElem?_eq_some_iff.1 ht
    obtain ⟨hi, hti⟩ := List.getElem?_eq_some_iff.1 h
    have hset : (s.setEntry p i e).tables = s.tables.set p (t.set i e) := by
      simp [State.setEntry, List.getD_eq_getElem?_getD, ht]
    rw [hset]
    have h1 := cap_sum_map_set (·.countP P) s.tables p (t.set i e) hp
    rw [htp] at h1
    have h2 := List.countP_set (p := P) (l := t) (a := e) hi
    rw [hti] at h2
    have h3 : (if P e₀ = true then 1 else 0) ≤ t.countP P := by
      split
      · exact List.countP_pos_iff.2 ⟨e₀, hti ▸ List.getElem_mem hi, by assumption⟩
      · exact Nat.zero_le _
    rw [h2] at h1
    omega

theorem filledCount_eq (s : State) : s.filledCount = (s.tables.map (·.countP Entry.filled)).sum := by
  simp [State.filledCount, List.countP_eq_length_filter]

theorem filledCount_cells (s : State) :
    s.filledCount = s.cells.countP (fun c => c.entry.filled) := by
  rw [filledCount_eq, countP_cells]

theorem filledIn_eq (s : State) (p : Nat) :
    s.filledIn p = (s.tables.getD p []).countP Entry.filled := by
  simp [State.filledIn, List.countP_eq_length_filter]

theorem filledIn_setEntry (s : State) {p i : Nat} {e₀ : Entry} (h : s.entry? p i = some e₀)
    (e : Entry) (q : Nat) :
    (s.setEntry p i e).filledIn q + (if q = p ∧ e₀.filled = true then 1 else 0) =
      s.filledIn q + (if q = p ∧ e.filled = true then 1 else 0) := by
  rw [filledIn_eq, filledIn_eq, getD_setEntry]
  by_cases hq : q = p
  · subst hq
    simp only [ite_true, true_and]
    rw [entry?_eq] at h
    generalize s.tables.getD q [] = t at h ⊢
    obtain ⟨hi, hti⟩ := List.getElem?_eq_some_iff.1 h
    have h2 := List.countP_set (p := Entry.filled) (l := t) (a := e) hi
    rw [hti] at h2
    have h3 : (if e₀.filled = true then 1 else 0) ≤ t.countP Entry.filled := by
      split
      · exact List.countP_pos_iff.2 ⟨e₀, hti ▸ List.getElem_mem hi, by assumption⟩
      · exact Nat.zero_le _
    rw [h2]
    omega
  · simp [hq]

/-- The holders of a slot as a sum over the tables. -/
theorem holders_eq (s : State) (q : Pool) (i : Nat) :
    s.holders q i = (s.tables.map (·.countP (s.countsFor q i))).sum := by
  rw [State.holders, ← List.countP_eq_length_filter, countP_cells]

/-- The children of an entry by its descendants: their number. -/
theorem length_childrenOf (s : State) (r : EntryRef) :
    (s.childrenOf r).length =
      (s.tables.map (·.countP fun e => e.filled && s.nearest e.path == r)).sum := by
  rw [State.childrenOf, List.length_map, State.filledCells, List.filter_filter,
    ← List.countP_eq_length_filter,
    ← countP_cells s (fun e => e.filled && s.nearest e.path == r)]
  congr 1
  funext c
  rw [Bool.and_comm]

theorem mem_childrenOf {s : State} {r x : EntryRef} :
    x ∈ s.childrenOf r ↔ ∃ c ∈ s.cells, c.entry.filled = true ∧ s.nearest c.entry.path = r ∧
      c.ref = x := by
  simp only [State.childrenOf, State.filledCells, List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨c, ⟨⟨hc, hf⟩, hn⟩, rfl⟩; exact ⟨c, hc, hf, hn, rfl⟩
  · rintro ⟨c, hc, hf, hn, rfl⟩; exact ⟨c, ⟨⟨hc, hf⟩, hn⟩, rfl⟩

end Krepi.Proofs.Capabilities.CapTableLemmas
