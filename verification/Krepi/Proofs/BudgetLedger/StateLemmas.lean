module

public import Krepi.SpecProperties.BudgetLedger.Invariants
import Mathlib.Util.CountHeartbeats

/-!
# Budget ledger: lemmas about the state of the component

Lemmas about the state of the specification of the `budget-ledger`
component, for general states, that the proofs of the entries and of the
transitions of the composed layer share:

- results: `exc_bind_ok`, `exc_pure_ok` and `exc_mapError_ok` take apart a
  `do` block of `Except` that succeeds, and `exc_throw_bind_ne` closes the
  branch of a `throw`;
- classes and values per class: membership in `Class.all`, the order of the
  classes (`above_iff`, `level_max`, `level_min`) and `PerClass.get` after
  `set`, `const` and `ofFn`;
- the fields of the records that the entries write: the cleared record, a
  record brought up to date, an admitted record and a charged record;
- the records of a state: `recordAt` after `setRecord`
  (`recordAt_setRecord`), membership after `setRecord` (`forall_setRecord`),
  the record of any slot as a record of the list or the cleared record
  (`forall_recordAt`), and the fields of a state after `setClass`;
- the holdings of a class over the records after one record is replaced
  (`holdingsOf_setRecord`, `holdingsOf_setRecord_same`), and the holdings of
  one or two records as part of them (`holding_le_holdingsOf`,
  `holding_add_le_holdingsOf`);
- the resolution of a thread reference (`resolve_ok`, `resolve_lt`), which
  reads the object table alone (`resolve_of_table`), and the reference of
  the slot that it gives (`threadRef_of_resolve`, `threadRef_slot`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.BudgetLedger

open Krepi.Spec.BudgetLedger
open Krepi.Spec.Objects (ObjectRef ObjectTable)

/-! ## Results -/

/-- A bind succeeds exactly when its first step succeeds and its continuation
succeeds on that value. -/
theorem exc_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β} :
    x >>= f = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

/-- `pure a` succeeds with `a` alone. -/
theorem exc_pure_ok {ε α : Type} {a b : α} : (pure a : Except ε α) = .ok b ↔ a = b := by
  simp [pure, Except.pure]

/-- A `throw` followed by anything does not succeed. -/
theorem exc_throw_bind_ne {ε α β : Type} (e : ε) (f : α → Except ε β) (b : β) :
    ((throw e : Except ε α) >>= f) ≠ .ok b := by
  simp [throw, throwThe, MonadExceptOf.throw, Except.bind, bind]

/-- An error mapped to another type: the result succeeds exactly when the
original does, with the same value. -/
theorem exc_mapError_ok {ε ε' α : Type} {f : ε → ε'} {x : Except ε α} {a : α} :
    x.mapError f = .ok a ↔ x = .ok a := by
  cases x <;> simp [Except.mapError]

/-! ## Classes and values per class -/

theorem mem_class_all (k : Class) : k ∈ Class.all := by
  cases k <;> simp [Class.all]

theorem forall_class_all {P : Class → Prop} : (∀ k ∈ Class.all, P k) ↔ ∀ k, P k :=
  ⟨fun h k => h k (mem_class_all k), fun h k _ => h k⟩

theorem above_iff (a b : Class) : a.above b = true ↔ b.level < a.level := by
  simp [Class.above]

theorem above_control (k : Class) : k.above .control = false := by
  cases k <;> rfl

theorem level_max (a b : Class) : (a.max b).level = max a.level b.level := by
  cases a <;> cases b <;> rfl

theorem level_min (a b : Class) : (a.min b).level = min a.level b.level := by
  cases a <;> cases b <;> rfl

theorem level_le_two (k : Class) : k.level ≤ 2 := by
  cases k <;> decide

theorem perClass_get_set {α : Type} (v : PerClass α) (k j : Class) (a : α) :
    (v.set k a).get j = if j = k then a else v.get j := by
  cases k <;> cases j <;> rfl

@[simp] theorem perClass_get_set_self {α : Type} (v : PerClass α) (k : Class) (a : α) :
    (v.set k a).get k = a := by
  cases k <;> rfl

theorem perClass_get_set_ne {α : Type} (v : PerClass α) {k j : Class} (a : α) (h : j ≠ k) :
    (v.set k a).get j = v.get j := by
  rw [perClass_get_set, ite_eq_right_iff.2 (fun e => absurd e h)]

@[simp] theorem perClass_get_const {α : Type} (a : α) (k : Class) : (PerClass.const a).get k = a := by
  cases k <;> rfl

@[simp] theorem perClass_get_ofFn {α : Type} (f : Class → α) (k : Class) :
    (PerClass.ofFn f).get k = f k := by
  cases k <;> rfl

theorem perClass_ext {α : Type} {v w : PerClass α} (h : ∀ k, v.get k = w.get k) : v = w := by
  cases v; cases w
  have h1 := h .control; have h2 := h .interactive; have h3 := h .background
  simp only [PerClass.get] at h1 h2 h3
  rw [h1, h2, h3]

theorem perClass_const_zero : (PerClass.const 0 : PerClass UInt64) = ⟨0, 0, 0⟩ := rfl

/-! ## Fields of records -/

@[simp] theorem cleared_holding (k : Class) : Record.cleared.holding k = 0 := by
  cases k <;> rfl

@[simp] theorem cleared_cls : Record.cleared.cls = .background := rfl
@[simp] theorem cleared_ceiling : Record.cleared.ceiling = .background := rfl
@[simp] theorem cleared_holdings : Record.cleared.holdings = PerClass.const 0 := rfl
@[simp] theorem cleared_spent : Record.cleared.spent = 0 := rfl
@[simp] theorem cleared_stamp : Record.cleared.stamp = 0 := rfl
@[simp] theorem cleared_cpu : Record.cleared.cpu = 0 := rfl
@[simp] theorem cleared_source : Record.cleared.source = none := rfl
@[simp] theorem cleared_effective : Record.cleared.effective = .background := rfl
@[simp] theorem cleared_pending : Record.cleared.pending = 0 := rfl

theorem cleared_loanShaped : Record.cleared.loanShaped = true := rfl

/-- The shape of the lending fields reads the source, the effective class,
the class and the ceiling alone. -/
theorem loanShaped_congr {r r' : Record} (hs : r'.source = r.source)
    (he : r'.effective = r.effective) (hc : r'.cls = r.cls) (hce : r'.ceiling = r.ceiling) :
    r'.loanShaped = r.loanShaped := by
  simp only [Record.loanShaped, hs, he, hc, hce]

/-- The holding of a class reads the holdings alone. -/
theorem holding_congr {r r' : Record} (h : r'.holdings = r.holdings) (k : Class) :
    r'.holding k = r.holding k := by
  simp only [Record.holding, h]

@[simp] theorem upToDate_cls (l : Ledger) (r : Record) (t : Nat) : (l.upToDate r t).cls = r.cls := rfl
@[simp] theorem upToDate_ceiling (l : Ledger) (r : Record) (t : Nat) :
    (l.upToDate r t).ceiling = r.ceiling := rfl
@[simp] theorem upToDate_holdings (l : Ledger) (r : Record) (t : Nat) :
    (l.upToDate r t).holdings = r.holdings := rfl
@[simp] theorem upToDate_cpu (l : Ledger) (r : Record) (t : Nat) : (l.upToDate r t).cpu = r.cpu := rfl
@[simp] theorem upToDate_source (l : Ledger) (r : Record) (t : Nat) :
    (l.upToDate r t).source = r.source := rfl
@[simp] theorem upToDate_effective (l : Ledger) (r : Record) (t : Nat) :
    (l.upToDate r t).effective = r.effective := rfl
@[simp] theorem upToDate_pending (l : Ledger) (r : Record) (t : Nat) :
    (l.upToDate r t).pending = r.pending := rfl
theorem upToDate_spent (l : Ledger) (r : Record) (t : Nat) :
    (l.upToDate r t).spent =
      UInt64.ofNat (replenished r.spent.toNat r.budget (l.index t - r.stamp.toNat)) := rfl
theorem upToDate_stamp (l : Ledger) (r : Record) (t : Nat) :
    (l.upToDate r t).stamp = UInt64.ofNat (l.index t) := rfl
@[simp] theorem upToDate_holding (l : Ledger) (r : Record) (t : Nat) (k : Class) :
    (l.upToDate r t).holding k = r.holding k := rfl
@[simp] theorem upToDate_loanShaped (l : Ledger) (r : Record) (t : Nat) :
    (l.upToDate r t).loanShaped = r.loanShaped := rfl

@[simp] theorem admitted_cls (l : Ledger) (k e : Class) (h : PerClass UInt64) (t : Nat) :
    (l.admitted k e h t).cls = k := rfl
@[simp] theorem admitted_ceiling (l : Ledger) (k e : Class) (h : PerClass UInt64) (t : Nat) :
    (l.admitted k e h t).ceiling = e := rfl
@[simp] theorem admitted_holdings (l : Ledger) (k e : Class) (h : PerClass UInt64) (t : Nat) :
    (l.admitted k e h t).holdings = h := rfl
@[simp] theorem admitted_spent (l : Ledger) (k e : Class) (h : PerClass UInt64) (t : Nat) :
    (l.admitted k e h t).spent = 0 := rfl
@[simp] theorem admitted_stamp (l : Ledger) (k e : Class) (h : PerClass UInt64) (t : Nat) :
    (l.admitted k e h t).stamp = UInt64.ofNat (l.index t) := rfl
@[simp] theorem admitted_cpu (l : Ledger) (k e : Class) (h : PerClass UInt64) (t : Nat) :
    (l.admitted k e h t).cpu = 0 := rfl
@[simp] theorem admitted_source (l : Ledger) (k e : Class) (h : PerClass UInt64) (t : Nat) :
    (l.admitted k e h t).source = none := rfl
@[simp] theorem admitted_effective (l : Ledger) (k e : Class) (h : PerClass UInt64) (t : Nat) :
    (l.admitted k e h t).effective = k := rfl
@[simp] theorem admitted_pending (l : Ledger) (k e : Class) (h : PerClass UInt64) (t : Nat) :
    (l.admitted k e h t).pending = 0 := rfl

theorem admitted_loanShaped (l : Ledger) (k e : Class) (h : PerClass UInt64) (t : Nat) :
    (l.admitted k e h t).loanShaped = true := by
  simp [Record.loanShaped]

@[simp] theorem chargeRecord_cls (l : Ledger) (r : Record) (a b : Nat) :
    (l.chargeRecord r a b).cls = r.cls := rfl
@[simp] theorem chargeRecord_ceiling (l : Ledger) (r : Record) (a b : Nat) :
    (l.chargeRecord r a b).ceiling = r.ceiling := rfl
@[simp] theorem chargeRecord_holdings (l : Ledger) (r : Record) (a b : Nat) :
    (l.chargeRecord r a b).holdings = r.holdings := rfl
@[simp] theorem chargeRecord_cpu (l : Ledger) (r : Record) (a b : Nat) :
    (l.chargeRecord r a b).cpu = r.cpu := rfl
@[simp] theorem chargeRecord_source (l : Ledger) (r : Record) (a b : Nat) :
    (l.chargeRecord r a b).source = r.source := rfl
@[simp] theorem chargeRecord_effective (l : Ledger) (r : Record) (a b : Nat) :
    (l.chargeRecord r a b).effective = r.effective := rfl
@[simp] theorem chargeRecord_pending (l : Ledger) (r : Record) (a b : Nat) :
    (l.chargeRecord r a b).pending = r.pending := rfl
@[simp] theorem chargeRecord_holding (l : Ledger) (r : Record) (a b : Nat) (k : Class) :
    (l.chargeRecord r a b).holding k = r.holding k := rfl
@[simp] theorem chargeRecord_loanShaped (l : Ledger) (r : Record) (a b : Nat) :
    (l.chargeRecord r a b).loanShaped = r.loanShaped := rfl

/-! ## Records of a state -/

theorem recordAt_def (s : State) (i : Nat) : s.recordAt i = s.records.getD i Record.cleared := rfl

theorem recordAt_of_lt {s : State} {i : Nat} (h : i < s.records.length) :
    s.recordAt i = s.records[i] := by
  simp [State.recordAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem recordAt_of_le {s : State} {i : Nat} (h : s.records.length ≤ i) :
    s.recordAt i = Record.cleared := by
  simp [State.recordAt, List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem recordAt_mem {s : State} {i : Nat} (h : i < s.records.length) : s.recordAt i ∈ s.records := by
  rw [recordAt_of_lt h]; exact List.getElem_mem h

/-- The record of any slot is a record of the list or the cleared record. -/
theorem recordAt_mem_or (s : State) (i : Nat) : s.recordAt i ∈ s.records ∨ s.recordAt i = Record.cleared := by
  by_cases h : i < s.records.length
  · exact Or.inl (recordAt_mem h)
  · exact Or.inr (recordAt_of_le (by omega))

/-- A property of every record of the list and of the cleared record holds of
the record of any slot. -/
theorem forall_recordAt {P : Record → Prop} {s : State} (h : ∀ x ∈ s.records, P x)
    (hc : P Record.cleared) (i : Nat) : P (s.recordAt i) := by
  rcases recordAt_mem_or s i with hm | he
  · exact h _ hm
  · rw [he]; exact hc

/-- Every record of the list is the record of a slot below its length. -/
theorem mem_records_iff {s : State} {x : Record} :
    x ∈ s.records ↔ ∃ i, i < s.records.length ∧ s.recordAt i = x := by
  constructor
  · intro hx
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem hx
    exact ⟨i, hi, by rw [recordAt_of_lt hi, he]⟩
  · rintro ⟨i, hi, rfl⟩
    exact recordAt_mem hi

@[simp] theorem setRecord_records (s : State) (i : Nat) (r : Record) :
    (s.setRecord i r).records = s.records.set i r := rfl
@[simp] theorem setRecord_ledger (s : State) (i : Nat) (r : Record) :
    (s.setRecord i r).ledger = s.ledger := rfl
@[simp] theorem setRecord_table (s : State) (i : Nat) (r : Record) :
    (s.setRecord i r).table = s.table := rfl

theorem length_setRecord (s : State) (i : Nat) (r : Record) :
    (s.setRecord i r).records.length = s.records.length := by
  simp

theorem recordAt_setRecord (s : State) (i j : Nat) (r : Record) :
    (s.setRecord i r).recordAt j = if j = i ∧ i < s.records.length then r else s.recordAt j := by
  simp only [State.recordAt, State.setRecord, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases hji : j = i
  · subst hji
    by_cases hl : j < s.records.length <;> simp [hl]
  · simp [hji, Ne.symm hji]

theorem recordAt_setRecord_self {s : State} {i : Nat} (h : i < s.records.length) (r : Record) :
    (s.setRecord i r).recordAt i = r := by
  simp [recordAt_setRecord, h]

theorem recordAt_setRecord_ne (s : State) {i j : Nat} (r : Record) (h : j ≠ i) :
    (s.setRecord i r).recordAt j = s.recordAt j := by
  simp [recordAt_setRecord, h]

theorem setRecord_of_le {s : State} {i : Nat} (h : s.records.length ≤ i) (r : Record) :
    s.setRecord i r = s := by
  simp only [State.setRecord, List.set_eq_of_length_le h]

theorem mem_setRecord {s : State} {i : Nat} {r x : Record} (h : x ∈ (s.setRecord i r).records) :
    x ∈ s.records ∨ x = r :=
  List.mem_or_eq_of_mem_set h

/-- A property of every record and of the new record holds of every record
after `setRecord`. -/
theorem forall_setRecord {P : Record → Prop} {s : State} (h : ∀ x ∈ s.records, P x) {r : Record}
    (hr : P r) (i : Nat) : ∀ x ∈ (s.setRecord i r).records, P x := by
  intro x hx
  rcases mem_setRecord hx with hm | he
  · exact h x hm
  · rw [he]; exact hr

/-- A property of every record that the new record keeps whenever it holds of
the old record of the slot. -/
theorem forall_setRecord_of {P : Record → Prop} {s : State} (h : ∀ x ∈ s.records, P x) {i : Nat}
    {r : Record} (hr : i < s.records.length → P (s.recordAt i) → P r) :
    ∀ x ∈ (s.setRecord i r).records, P x := by
  by_cases hi : i < s.records.length
  · exact forall_setRecord h (hr hi (h _ (recordAt_mem hi))) i
  · rw [setRecord_of_le (by omega)]; exact h

@[simp] theorem setClass_records (s : State) (k : Class) (c : ClassLedger) :
    (s.setClass k c).records = s.records := rfl
@[simp] theorem setClass_table (s : State) (k : Class) (c : ClassLedger) :
    (s.setClass k c).table = s.table := rfl
@[simp] theorem setClass_ledger (s : State) (k : Class) (c : ClassLedger) :
    (s.setClass k c).ledger = s.ledger.setClass k c := rfl
@[simp] theorem setClass_recordAt (s : State) (k : Class) (c : ClassLedger) (i : Nat) :
    (s.setClass k c).recordAt i = s.recordAt i := rfl

@[simp] theorem ledger_setClass_epoch (l : Ledger) (k : Class) (c : ClassLedger) :
    (l.setClass k c).epoch = l.epoch := rfl
@[simp] theorem ledger_setClass_period (l : Ledger) (k : Class) (c : ClassLedger) :
    (l.setClass k c).period = l.period := rfl
@[simp] theorem ledger_setClass_caps (l : Ledger) (k : Class) (c : ClassLedger) :
    (l.setClass k c).caps = l.caps := rfl
@[simp] theorem ledger_setClass_margin (l : Ledger) (k : Class) (c : ClassLedger) :
    (l.setClass k c).margin = l.margin := rfl
@[simp] theorem ledger_setClass_unallocated (l : Ledger) (k : Class) (c : ClassLedger) :
    (l.setClass k c).unallocated = l.unallocated := rfl
@[simp] theorem ledger_setClass_rootAdmitted (l : Ledger) (k : Class) (c : ClassLedger) :
    (l.setClass k c).rootAdmitted = l.rootAdmitted := rfl
@[simp] theorem ledger_setClass_E (l : Ledger) (k : Class) (c : ClassLedger) :
    (l.setClass k c).E = l.E := rfl
@[simp] theorem ledger_setClass_P (l : Ledger) (k : Class) (c : ClassLedger) :
    (l.setClass k c).P = l.P := rfl
@[simp] theorem ledger_setClass_cap (l : Ledger) (k : Class) (c : ClassLedger) (j : Class) :
    (l.setClass k c).cap j = l.cap j := rfl
@[simp] theorem ledger_setClass_index (l : Ledger) (k : Class) (c : ClassLedger) (t : Nat) :
    (l.setClass k c).index t = l.index t := rfl

theorem ledger_setClass_classes (l : Ledger) (k : Class) (c : ClassLedger) (j : Class) :
    (l.setClass k c).classes.get j = if j = k then c else l.classes.get j :=
  perClass_get_set _ _ _ _

/-! ## Holdings of a class over the records -/

/-- The sum of a function over a list after one element is replaced. -/
theorem sum_map_set {α : Type} (f : α → Nat) (l : List α) (i : Nat) (a : α) (h : i < l.length) :
    ((l.set i a).map f).sum + f l[i] = (l.map f).sum + f a := by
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

theorem holdingsOf_def (s : State) (k : Class) :
    s.holdingsOf k = (s.records.map (·.holding k)).sum := rfl

/-- The holdings of a class after the record of a slot of the list is
replaced: the old holding leaves and the new one enters. -/
theorem holdingsOf_setRecord {s : State} {i : Nat} (h : i < s.records.length) (r : Record)
    (k : Class) :
    (s.setRecord i r).holdingsOf k + (s.recordAt i).holding k = s.holdingsOf k + r.holding k := by
  rw [recordAt_of_lt h]
  exact sum_map_set (·.holding k) s.records i r h

/-- A new record with the holdings of the old one keeps the holdings of every
class. -/
theorem holdingsOf_setRecord_same {s : State} {i : Nat} {r : Record}
    (hr : ∀ k, r.holding k = (s.recordAt i).holding k) (k : Class) :
    (s.setRecord i r).holdingsOf k = s.holdingsOf k := by
  by_cases hi : i < s.records.length
  · have := holdingsOf_setRecord hi r k
    rw [hr k] at this
    omega
  · rw [setRecord_of_le (by omega)]

@[simp] theorem holdingsOf_setClass (s : State) (k : Class) (c : ClassLedger) (j : Class) :
    (s.setClass k c).holdingsOf j = s.holdingsOf j := rfl

/-- The holding of one record is part of the holdings of its class. -/
theorem holding_le_holdingsOf (s : State) (i : Nat) (k : Class) :
    (s.recordAt i).holding k ≤ s.holdingsOf k := by
  by_cases hi : i < s.records.length
  · have := holdingsOf_setRecord hi Record.cleared k
    simp only [cleared_holding] at this
    omega
  · rw [recordAt_of_le (by omega)]; simp

/-- The holdings of two records of different slots are together part of the
holdings of their class. -/
theorem holding_add_le_holdingsOf (s : State) {i j : Nat} (hij : i ≠ j) (k : Class) :
    (s.recordAt i).holding k + (s.recordAt j).holding k ≤ s.holdingsOf k := by
  have hj := holding_le_holdingsOf (s.setRecord i Record.cleared) j k
  rw [recordAt_setRecord_ne _ _ (Ne.symm hij)] at hj
  by_cases hi : i < s.records.length
  · have := holdingsOf_setRecord hi Record.cleared k
    simp only [cleared_holding] at this
    omega
  · rw [setRecord_of_le (by omega)] at hj
    rw [recordAt_of_le (by omega), cleared_holding]
    omega

theorem holdingsOf_replicate_cleared (n : Nat) (k : Class) :
    ((List.replicate n Record.cleared).map (·.holding k)).sum = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, List.map_cons, List.sum_cons, cleared_holding, ih]

/-! ## Resolution of thread references -/

/-- A thread reference that resolves gives its slot number, which is below the
capacity of the thread pool, and its slot is allocated at its generation. -/
theorem resolve_ok {s : State} {r : ObjectRef} {i : Nat} (h : s.resolve r = .ok i) :
    i = r.slot.toNat ∧ i < s.table.capacity .thread ∧
      s.table.numberNat .thread = r.pool.toNat ∧
      ∃ sl, s.table.slot? .thread i = some sl ∧ sl.liveAt r.generation = true := by
  unfold State.resolve at h
  split at h
  · rename_i sl hsl
    simp only [Except.ok.injEq] at h
    subst h
    simp only [ObjectTable.resolve, Krepi.Spec.Objects.Kind.pool?] at hsl
    split at hsl
    · exact absurd hsl (by simp)
    · rename_i hn
      refine ⟨rfl, ?_, Decidable.not_not.1 hn, ?_⟩
      · cases hs : s.table.slot? .thread r.slot.toNat with
        | none => rw [hs] at hsl; exact absurd hsl (by simp)
        | some x =>
          unfold ObjectTable.slot? at hs
          split at hs
          · assumption
          · exact absurd hs (by simp)
      · cases hs : s.table.slot? .thread r.slot.toNat with
        | none => rw [hs] at hsl; exact absurd hsl (by simp)
        | some x =>
          rw [hs] at hsl
          refine ⟨x, rfl, ?_⟩
          by_cases hl : x.liveAt r.generation = true
          · exact hl
          · simp [hl] at hsl
  · exact absurd h (by simp)

/-- Two references with different slot numbers resolve to different slots. -/
theorem slot_toNat_ne {a b : ObjectRef} (h : a.slot ≠ b.slot) : a.slot.toNat ≠ b.slot.toNat :=
  fun e => h (UInt32.toNat_inj.1 e)

/-- On a well-formed state a slot that resolves holds a record of the list. -/
theorem resolve_lt {s : State} (hw : s.WellFormed) {r : ObjectRef} {i : Nat}
    (h : s.resolve r = .ok i) : i < s.records.length := by
  rw [hw.2]; exact (resolve_ok h).2.1

/-- The resolution reads the object table alone. -/
theorem resolve_of_table {s s' : State} (h : s'.table = s.table) (r : ObjectRef) :
    s'.resolve r = s.resolve r := by
  simp only [State.resolve, h]

/-- The capacity of the thread pool is a 32-bit field of the capacities. -/
theorem threadCapacity_lt (t : ObjectTable) : t.capacity .thread < 2 ^ 32 := UInt32.toNat_lt _

/-- The slot number of the reference of a thread slot below the capacity. -/
theorem threadRef_slot {t : ObjectTable} {i : Nat} (h : i < t.capacity .thread) :
    (threadRef t i).slot.toNat = i :=
  UInt32.toNat_ofNat_of_lt' (Nat.lt_trans h (threadCapacity_lt t))

/-- A reference that resolves to slot `i` is the reference of thread slot `i`
at the generation of its slot. -/
theorem threadRef_of_resolve {s : State} {r : ObjectRef} {i : Nat} (h : s.resolve r = .ok i) :
    threadRef s.table i = r := by
  obtain ⟨rfl, -, hn, sl, hsl, hlive⟩ := resolve_ok h
  simp only [Krepi.Spec.Objects.Slot.liveAt, Bool.and_eq_true, beq_iff_eq] at hlive
  simp only [threadRef, hsl, Option.map_some, Option.getD_some, hlive.2, ObjectTable.number, hn,
    UInt64.ofNat_toNat, UInt32.ofNat_toNat]

@[simp] theorem resolve_setRecord (s : State) (i : Nat) (x : Record) (r : ObjectRef) :
    (s.setRecord i x).resolve r = s.resolve r := rfl

@[simp] theorem resolve_setClass (s : State) (k : Class) (c : ClassLedger) (r : ObjectRef) :
    (s.setClass k c).resolve r = s.resolve r := rfl

end Krepi.Proofs.BudgetLedger
