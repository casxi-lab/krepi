module

public import Krepi.SpecProperties.Lifecycle.Invariants
import Krepi.Proofs.Objects.TableLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Lifecycle: the chains of the children

The links of the process records as lists.

- `Links f p l q` and `Chained f o l` say that the records `f` link the slots of the list `l` in
  both directions, and that `l` is the whole chain of the slot `o`. They speak of records alone, so
  they can be used inside an entry, where the invariants of the state do not hold.
- `State.linked` says that the children of a slot are its chain and the processes that it owns
  (`chained_of_linked`, `mem_childrenAt`, `alone_of_linked`), and follows from any such chain
  (`linked_of_chained`).
- `unlink_recordAt` and `init_recordAt` give the record of every slot after `State.unlink` takes a
  slot out of a chain and after `State.init` puts one at its end.
- `childrenLinked_unlink` and `childrenLinked_init` give `State.ChildrenLinked` and the children of
  every slot after the unlinking of a process whose slot is released, and after the entry of a
  process in a free slot. The object table of such a step is compared by `OthersKept`.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Lifecycle.ChainLemmas

open Krepi.Spec
open Krepi.Spec.Lifecycle
open Krepi.Spec.Objects (Kind ObjectRef ObjectTable Owner Pool Slot)
open Krepi.Proofs.Objects (resolve_ok slot?_eq_some_iff toNat_ofNat_of_lt_capacity)

variable {s s' : State} {i o x : Nat}

/-! ## Slots and references -/

/-- A slot with an owner is below the capacity of its pool. -/
theorem lt_of_ownerAt {k : Pool} {w : Owner} (h : s.ownerAt k i = some w) :
    i < s.table.capacity k := by
  unfold State.ownerAt at h
  rcases hs : s.table.slot? k i with _ | y
  · simp [hs] at h
  · exact (slot?_eq_some_iff.1 hs).1

/-- A slot holds an object exactly when it has an owner. -/
theorem occupied_iff {k : Pool} : s.occupied k i = true ↔ ∃ w, s.ownerAt k i = some w :=
  Option.isSome_iff_exists

/-- A slot holds no object exactly when it has no owner. -/
theorem free_iff {k : Pool} : s.occupied k i = false ↔ s.ownerAt k i = none := by
  unfold State.occupied
  cases s.ownerAt k i <;> simp

/-- A slot that holds an object is below the capacity of its pool. -/
theorem lt_of_occupied {k : Pool} (h : s.occupied k i = true) : i < s.table.capacity k :=
  have ⟨_, hw⟩ := occupied_iff.1 h
  lt_of_ownerAt hw

/-- The reference of a process slot names the slot. -/
theorem processRef_slot (h : i < s.table.capacity .process) : (s.processRef i).slot.toNat = i :=
  toNat_ofNat_of_lt_capacity h

/-- Two process slots with one reference are the same slot. -/
theorem processRef_inj (hi : i < s.table.capacity .process) (hx : x < s.table.capacity .process)
    (h : s.processRef i = s.processRef x) : i = x := by
  have he : (s.processRef i).slot.toNat = (s.processRef x).slot.toNat := by rw [h]
  rw [processRef_slot hi, processRef_slot hx] at he
  exact he

/-- A step keeps the process capacity, and the owner and the reference of every process slot but
`i`; and a live reference of another slot stays live. -/
structure OthersKept (s s' : State) (i : Nat) : Prop where
  capacity : s'.table.capacity .process = s.table.capacity .process
  owner : ∀ x, x ≠ i → s'.ownerAt .process x = s.ownerAt .process x
  ref : ∀ x, x ≠ i → s'.processRef x = s.processRef x
  live : ∀ r : ObjectRef, r.slot.toNat ≠ i → s.live r = true → s'.live r = true

private theorem slot_cases {y z : Option Slot}
    (h : y.map (fun v => (v.state, v.generation)) = z.map fun v => (v.state, v.generation)) :
    (y = none ∧ z = none) ∨ ∃ v w, y = some v ∧ z = some w ∧ v.state = w.state ∧
      v.generation = w.generation := by
  rcases y with _ | v <;> rcases z with _ | w
  · exact .inl ⟨rfl, rfl⟩
  · simp at h
  · simp at h
  · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    exact .inr ⟨v, w, rfl, rfl, h.1, h.2⟩

/-- `OthersKept` from the slots of the table: each but `i` keeps its state and its generation. -/
theorem othersKept_of_slots (hc : s'.table.caps = s.table.caps)
    (hf : s'.table.first = s.table.first)
    (h : ∀ x, x ≠ i → (s'.table.slot? .process x).map (fun v => (v.state, v.generation)) =
      (s.table.slot? .process x).map fun v => (v.state, v.generation)) : OthersKept s s' i := by
  have hn : ∀ k, s'.table.numberNat k = s.table.numberNat k := fun k => by
    simp only [ObjectTable.numberNat, hf]
  refine ⟨by simp only [ObjectTable.capacity, hc], fun x hx => ?_, fun x hx => ?_,
    fun r hr hl => ?_⟩
  · rcases slot_cases (h x hx) with ⟨h1, h2⟩ | ⟨v, w, h1, h2, h3, -⟩
    · simp only [State.ownerAt, h1, h2]
    · simp only [State.ownerAt, h1, h2, Option.bind_some, Slot.owner?, h3]
  · rcases slot_cases (h x hx) with ⟨h1, h2⟩ | ⟨v, w, h1, h2, -, h4⟩
    · simp only [State.processRef, State.refAt, ObjectTable.number, hn, h1, h2]
    · simp only [State.processRef, State.refAt, ObjectTable.number, hn, h1, h2, Option.map_some, h4]
  · unfold State.live at hl ⊢
    rcases he : s.table.resolve r .process with e | z
    · simp [he, Krepi.Spec.Waits.isOk] at hl
    · obtain ⟨k, hk, h0, hs, hv⟩ := resolve_ok he
      simp only [Kind.pool?, Option.some.injEq] at hk
      subst hk
      rcases slot_cases (h _ hr) with ⟨-, h2⟩ | ⟨v, w, h1, h2, h3, h4⟩
      · rw [hs] at h2
        cases h2
      · rw [← Option.some.inj (hs.symm.trans h2)] at h3 h4
        have hv' : v.liveAt r.generation = z.liveAt r.generation := by
          simp only [Slot.liveAt, Slot.owner?, h3, h4]
        have he' : s'.table.resolve r .process = .ok v := by
          unfold ObjectTable.resolve
          simp [Kind.pool?, hn, h0, h1, hv'.trans hv]
        simp only [he', Krepi.Spec.Waits.isOk]

/-! ## Links -/

/-- The records `f` link the slots of a list in both directions: the slot before the first is `p`
and the slot after the last is `q`. -/
def Links (f : Nat → Record) : Option Nat → List Nat → Option Nat → Prop
  | _, [], _ => True
  | p, x :: l, q =>
    (f x).previousSibling = p ∧ (f x).nextSibling = l.head?.or q ∧ Links f (some x) l q

/-- The list `l` is the whole chain of the slot `o` in the records `f`: its slots are different, its
ends are those of `o`, and each is linked with its neighbours. -/
structure Chained (f : Nat → Record) (o : Nat) (l : List Nat) : Prop where
  nodup : l.Nodup
  first : (f o).firstChild = l.head?
  last : (f o).lastChild = l.getLast?
  links : Links f none l none

variable {f g : Nat → Record} {p p' q q' : Option Nat} {a b l m : List Nat}

/-- The empty list is linked. -/
theorem links_nil : Links f p [] q := by
  simp only [Links]

/-- The links of a list, from its first slot on. -/
theorem links_cons : Links f p (x :: l) q ↔
    (f x).previousSibling = p ∧ (f x).nextSibling = l.head?.or q ∧ Links f (some x) l q := by
  simp only [Links]

/-- The links of two lists, one after the other. -/
theorem links_append : Links f p (a ++ b) q ↔
    Links f p a (b.head?.or q) ∧ Links f (a.getLast?.or p) b q := by
  induction a generalizing p with
  | nil => simp [Links]
  | cons x a ih =>
    have hh : (a ++ b).head?.or q = a.head?.or (b.head?.or q) := by
      rw [List.head?_append, Option.or_assoc]
    have hl : (x :: a).getLast?.or p = a.getLast?.or (some x) := by
      rw [List.getLast?_cons]
      cases a.getLast? <;> rfl
    rw [List.cons_append, links_cons, links_cons, ih, hh, hl]
    exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩, h4⟩, fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩⟩

/-- Links read the two siblings of the slots of the list alone. -/
theorem links_congr (h : Links f p l q)
    (hl : ∀ x ∈ l, (g x).previousSibling = (f x).previousSibling ∧
      (g x).nextSibling = (f x).nextSibling) : Links g p l q := by
  induction l generalizing p with
  | nil => exact links_nil
  | cons x l ih =>
    rw [links_cons] at h ⊢
    have hx := hl x List.mem_cons_self
    exact ⟨hx.1.trans h.1, hx.2.trans h.2.1, ih h.2.2 fun y hy => hl y (List.mem_cons_of_mem x hy)⟩

/-- Links with another slot after the last. -/
theorem links_setNext (h : Links f p a q) (hn : a.Nodup)
    (hp : ∀ x ∈ a, (g x).previousSibling = (f x).previousSibling)
    (hx : ∀ x ∈ a, a.getLast? ≠ some x → (g x).nextSibling = (f x).nextSibling)
    (hl : ∀ x, a.getLast? = some x → (g x).nextSibling = q') : Links g p a q' := by
  induction a generalizing p with
  | nil => exact links_nil
  | cons x a ih =>
    rw [links_cons] at h ⊢
    obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨hxa, hna⟩ := List.nodup_cons.1 hn
    have hlast : ∀ y ∈ a, (x :: a).getLast? = a.getLast? := fun _ hy =>
      List.getLast?_cons_of_ne_nil (List.ne_nil_of_mem hy)
    refine ⟨(hp x List.mem_cons_self).trans h1, ?_, ih h3 hna
      (fun y hy => hp y (List.mem_cons_of_mem x hy))
      (fun y hy hy' => hx y (List.mem_cons_of_mem x hy) (by rw [hlast y hy]; exact hy'))
      (fun y hy => hl y (by rw [hlast y (List.mem_of_getLast? hy)]; exact hy))⟩
    cases a with
    | nil =>
      rw [List.head?_nil, Option.none_or]
      exact hl x List.getLast?_singleton
    | cons y a =>
      have hne : (x :: y :: a).getLast? ≠ some x := fun e => by
        rw [List.getLast?_cons_cons] at e
        exact hxa (List.mem_of_getLast? e)
      rw [hx x List.mem_cons_self hne, h2, List.head?_cons, Option.some_or, Option.some_or]

/-- Links with another slot before the first. -/
theorem links_setPrevious (h : Links f p b q) (hn : b.Nodup)
    (hq : ∀ x ∈ b, (g x).nextSibling = (f x).nextSibling)
    (hx : ∀ x ∈ b, b.head? ≠ some x → (g x).previousSibling = (f x).previousSibling)
    (hl : ∀ x, b.head? = some x → (g x).previousSibling = p') : Links g p' b q := by
  cases b with
  | nil => exact links_nil
  | cons x b =>
    rw [links_cons] at h ⊢
    have hxb := (List.nodup_cons.1 hn).1
    refine ⟨hl x List.head?_cons, (hq x List.mem_cons_self).trans h.2.1,
      links_congr h.2.2 fun y hy => ⟨hx y (List.mem_cons_of_mem x hy) fun e => ?_,
        hq y (List.mem_cons_of_mem x hy)⟩⟩
    rw [List.head?_cons] at e
    rw [Option.some.inj e] at hxb
    exact hxb hy

/-- A chain reads the ends of its slot and the siblings of its members alone. -/
theorem chained_congr (h : Chained f o l)
    (ho : (g o).firstChild = (f o).firstChild ∧ (g o).lastChild = (f o).lastChild)
    (hl : ∀ x ∈ l, (g x).previousSibling = (f x).previousSibling ∧
      (g x).nextSibling = (f x).nextSibling) : Chained g o l :=
  ⟨h.nodup, ho.1.trans h.first, ho.2.trans h.last, links_congr h.links hl⟩

/-- A slot without a first and a last child has the empty chain. -/
theorem chained_nil (h1 : (f o).firstChild = none) (h2 : (f o).lastChild = none) :
    Chained f o [] :=
  ⟨List.nodup_nil, h1, h2, links_nil⟩

private theorem links_last {z : Nat} (h : Links f p l q) (hz : l.getLast? = some z) :
    (f z).nextSibling = q := by
  obtain ⟨a, e⟩ := List.getLast?_eq_some_iff.1 hz
  rw [e] at h
  have h2 := (links_cons.1 (links_append.1 h).2).2.1
  rw [List.head?_nil, Option.none_or] at h2
  exact h2

private theorem map_previous (h : Links f p l q) :
    l.map (fun x => (f x).previousSibling) = (p :: l.map some).dropLast := by
  induction l generalizing p with
  | nil => rfl
  | cons x l ih =>
    rw [links_cons] at h
    simp only [List.map_cons, List.dropLast_cons_cons, h.1, ih h.2.2]

/-! ## The children of a slot -/

/-- The list of the records has the length of the pool. -/
theorem processes_length (hw : s.WellFormed) :
    s.processes.length = s.table.capacity .process := hw.1.1

/-- A slot without a process holds the cleared record, beyond the capacity too. -/
theorem recordAt_free (hw : s.WellFormed) (h : s.occupied .process x = false) :
    s.recordAt x = .cleared := by
  by_cases hx : x < s.table.capacity .process
  · exact (hw.2.2.1 x hx h).1
  · have hl : s.processes.length ≤ x := by
      rw [processes_length hw]
      exact Nat.le_of_not_lt hx
    simp only [State.recordAt, List.getD_eq_getElem?_getD, List.getElem?_eq_none hl,
      Option.getD_none]

private theorem link_lt (hw : s.WellFormed) (x : Nat) {y : Nat}
    (h : (s.recordAt x).firstChild = some y ∨ (s.recordAt x).nextSibling = some y) :
    y < s.table.capacity .process := by
  rcases hx : s.processes[x]? with _ | r
  · have he : s.recordAt x = .cleared := by
      simp only [State.recordAt, List.getD_eq_getElem?_getD, hx, Option.getD_none]
    rw [he] at h
    simp [Record.cleared, Record.new] at h
  · have he : s.recordAt x = r := by
      simp only [State.recordAt, List.getD_eq_getElem?_getD, hx, Option.getD_some]
    rw [he] at h
    have hr := hw.2.1 r (List.mem_of_getElem? hx)
    simp only [State.recordShaped, Bool.and_eq_true] at hr
    have hy := List.all_eq_true.1 hr.2 (some y) (by rcases h with h | h <;> simp [h])
    simpa using hy

private theorem siblingsFrom_none (s : State) (n : Nat) : s.siblingsFrom none n = [] := by
  cases n <;> rfl

private theorem siblingsFrom_zero (s : State) (y : Option Nat) : s.siblingsFrom y 0 = [] := by
  cases y <;> rfl

private theorem siblingsFrom_succ (s : State) (i n : Nat) :
    s.siblingsFrom (some i) (n + 1) = i :: s.siblingsFrom (s.recordAt i).nextSibling n := by
  rw [State.siblingsFrom]

private theorem siblingsFrom_of_links {n : Nat} (h : Links s.recordAt p l none)
    (hn : l.length ≤ n) : s.siblingsFrom l.head? n = l := by
  induction l generalizing p n with
  | nil => rw [List.head?_nil, siblingsFrom_none]
  | cons x l ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      rw [links_cons, Option.or_none] at h
      rw [List.head?_cons, siblingsFrom_succ, h.2.1, ih h.2.2 (by simpa using hn)]

private theorem siblingsFrom_lt (hw : s.WellFormed) {n : Nat} {y : Option Nat}
    (hy : ∀ z, y = some z → z < s.table.capacity .process) :
    ∀ z ∈ s.siblingsFrom y n, z < s.table.capacity .process := by
  induction n generalizing y with
  | zero => rw [siblingsFrom_zero]; exact fun _ hz => nomatch hz
  | succ n ih =>
    cases y with
    | none => rw [siblingsFrom_none]; exact fun _ hz => nomatch hz
    | some i =>
      rw [siblingsFrom_succ]
      intro z hz
      rcases List.mem_cons.1 hz with e | hz
      · rw [e]; exact hy i rfl
      · exact ih (y := (s.recordAt i).nextSibling) (fun _ hv => link_lt hw i (.inr hv)) z hz

private theorem links_of_walk {n : Nat} {y : Option Nat} (h0 : n = 0 → y = none)
    (hl : ∀ z, (s.siblingsFrom y n).getLast? = some z → (s.recordAt z).nextSibling = none)
    (hp : (s.siblingsFrom y n).map (fun z => (s.recordAt z).previousSibling) =
      (p :: (s.siblingsFrom y n).map some).dropLast) :
    y = (s.siblingsFrom y n).head? ∧ Links s.recordAt p (s.siblingsFrom y n) none := by
  induction n generalizing y p with
  | zero =>
    rw [siblingsFrom_zero, List.head?_nil]
    exact ⟨h0 rfl, links_nil⟩
  | succ n ih =>
    cases y with
    | none =>
      rw [siblingsFrom_none, List.head?_nil]
      exact ⟨rfl, links_nil⟩
    | some i =>
      rw [siblingsFrom_succ] at hl hp ⊢
      simp only [List.map_cons, List.dropLast_cons_cons, List.cons.injEq] at hp
      obtain ⟨h1, h2⟩ := ih (y := (s.recordAt i).nextSibling) (p := some i)
        (fun hn => hl i (by rw [hn, siblingsFrom_zero, List.getLast?_singleton]))
        (fun z hz => hl z (by
          rw [List.getLast?_cons_of_ne_nil (List.ne_nil_of_mem (List.mem_of_getLast? hz))]
          exact hz)) hp.2
      rw [links_cons, List.head?_cons, Option.or_none]
      exact ⟨rfl, hp.1, h1, h2⟩

/-- A chain of process slots is what the walk over the children gives. -/
theorem childrenAt_eq (h : Chained s.recordAt o l)
    (hl : ∀ x ∈ l, x < s.table.capacity .process) : s.childrenAt o = l := by
  have hn : l.length ≤ s.table.capacity .process := by
    simpa using h.nodup.length_le_of_subset (l₂ := List.range (s.table.capacity .process))
      fun x hx => List.mem_range.2 (hl x hx)
  unfold State.childrenAt
  rw [h.first]
  exact siblingsFrom_of_links h.links hn

/-- A slot whose record has no first child has no children. -/
theorem childrenAt_of_first (h : (s.recordAt o).firstChild = none) : s.childrenAt o = [] := by
  simp only [State.childrenAt, h, siblingsFrom_none]

/-- The children of a slot are process slots. -/
theorem childrenAt_lt (hw : s.WellFormed) (h : x ∈ s.childrenAt o) :
    x < s.table.capacity .process :=
  siblingsFrom_lt (n := s.table.capacity .process) (y := (s.recordAt o).firstChild) hw
    (fun _ hz => link_lt hw o (.inl hz)) x h

/-! ## `State.linked` and the chains -/

/-- The children of a linked slot are its whole chain. -/
theorem chained_of_linked (ho : o < s.table.capacity .process) (h : s.linked o = true) :
    Chained s.recordAt o (s.childrenAt o) := by
  simp only [State.linked, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hn, -⟩, hp⟩, hl⟩, he⟩, -⟩ := h
  have hz : ∀ z, (s.childrenAt o).getLast? = some z → (s.recordAt z).nextSibling = none := by
    intro z hz
    rw [← hl, hz] at he
    simpa using he
  have hw := links_of_walk (s := s) (n := s.table.capacity .process)
    (y := (s.recordAt o).firstChild) (p := none) (fun h0 => by omega) hz hp
  exact ⟨hn, hw.1, hl.symm, hw.2⟩

/-- The children of a linked slot are the processes that its process owns. -/
theorem mem_childrenAt (hw : s.WellFormed) (h : s.linked o = true) :
    x ∈ s.childrenAt o ↔ s.ownerAt .process x = some (.process (s.processRef o)) := by
  simp only [State.linked, Bool.and_eq_true] at h
  have key : x < s.table.capacity .process → (x ∈ s.childrenAt o ↔
      s.ownerAt .process x = some (.process (s.processRef o))) := fun hx => by
    have hm := List.all_eq_true.1 h.1.1.1.1.2 x (List.mem_range.2 hx)
    simp only [beq_iff_eq] at hm
    rw [← List.contains_iff_mem, hm, State.owns, beq_iff_eq]
  exact ⟨fun hx => (key (childrenAt_lt hw hx)).1 hx, fun hx => (key (lt_of_ownerAt hx)).2 hx⟩

/-- A linked process of the kernel domain has no sibling. -/
theorem alone_of_linked (h : s.linked o = true) (hk : s.ownerAt .process o = some .kernel) :
    (s.recordAt o).previousSibling = none ∧ (s.recordAt o).nextSibling = none := by
  simp only [State.linked, Bool.and_eq_true] at h
  have h2 := h.2
  rw [hk] at h2
  simpa using h2

/-- A slot is linked when it has a chain of the processes that its process owns, and no sibling when
the kernel domain owns it. -/
theorem linked_of_chained (h : Chained s.recordAt o l)
    (hm : ∀ x, x ∈ l ↔ s.ownerAt .process x = some (.process (s.processRef o)))
    (hk : s.ownerAt .process o = some .kernel →
      (s.recordAt o).previousSibling = none ∧ (s.recordAt o).nextSibling = none) :
    s.linked o = true := by
  have hc : s.childrenAt o = l := childrenAt_eq h fun x hx => lt_of_ownerAt ((hm x).1 hx)
  simp only [State.linked, hc, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  refine ⟨⟨⟨⟨⟨h.nodup, ?_⟩, map_previous h.links⟩, h.last.symm⟩, ?_⟩, ?_⟩
  · refine List.all_eq_true.2 fun x _ => ?_
    have hb : l.contains x = s.owns (s.processRef o) .process x := by
      rw [Bool.eq_iff_iff, List.contains_iff_mem, hm, State.owns, beq_iff_eq]
    exact beq_iff_eq.2 hb
  · rw [h.last]
    rcases hz : l.getLast? with _ | z
    · rfl
    · simp [links_last h.links hz]
  · by_cases hko : s.ownerAt .process o = some .kernel
    · simp [(hk hko).1, (hk hko).2]
    · rw [Bool.or_eq_true]
      exact .inl (bne_iff_ne.2 hko)

/-- A child is owned by the process of its parent, which is there. -/
theorem owner_of_child (hw : s.WellFormed) (hc : s.ChildrenLinked) (h : x ∈ s.childrenAt o) :
    s.occupied .process o = true ∧
      s.ownerAt .process x = some (.process (s.processRef o)) := by
  cases ho : s.occupied .process o with
  | false =>
    rw [childrenAt_of_first (congrArg Record.firstChild (recordAt_free hw ho))] at h
    exact nomatch h
  | true => exact ⟨rfl, (mem_childrenAt hw (hc o (lt_of_occupied ho) ho)).1 h⟩

/-- Two slots with a common child are the same. -/
theorem parent_unique {o' : Nat} (hw : s.WellFormed) (hc : s.ChildrenLinked)
    (h : x ∈ s.childrenAt o) (h' : x ∈ s.childrenAt o') : o = o' := by
  obtain ⟨ho, h1⟩ := owner_of_child hw hc h
  obtain ⟨ho', h2⟩ := owner_of_child hw hc h'
  rw [h1] at h2
  exact processRef_inj (lt_of_occupied ho) (lt_of_occupied ho')
    (Owner.process.inj (Option.some.inj h2))

/-! ## The writes of the links

`State.unlink` and `State.init` write a link in one of two places: in a sibling, or at an end of the
owner when there is no sibling. -/

private def either (s : State) (p : Option Nat) (o : Nat) (k k' : Record → Record) : State :=
  match p with
  | some j => s.modifyRecord j k
  | none => s.modifyRecord o k'

private theorem modifyRecord_length (s : State) (i : Nat) (k : Record → Record) :
    (s.modifyRecord i k).processes.length = s.processes.length := by
  simp [State.modifyRecord]

private theorem either_length (s : State) (p : Option Nat) (o : Nat) (k k' : Record → Record) :
    (either s p o k k').processes.length = s.processes.length := by
  cases p with
  | none => exact modifyRecord_length s o k'
  | some j => exact modifyRecord_length s j k

private theorem recordAt_modifyRecord (h : i < s.processes.length) (k : Record → Record)
    (x : Nat) :
    (s.modifyRecord i k).recordAt x = if x = i then k (s.recordAt x) else s.recordAt x := by
  simp only [State.recordAt, State.modifyRecord, List.getD_eq_getElem?_getD]
  by_cases hx : x = i
  · rw [hx, List.getElem?_modify_eq, List.getElem?_eq_getElem h]
    simp
  · rw [List.getElem?_modify_ne k _ (Ne.symm hx), ite_eq_right hx]

private theorem recordAt_either (hp : ∀ j, p = some j → j < s.processes.length)
    (ho : o < s.processes.length) (k k' : Record → Record) (x : Nat) :
    (either s p o k k').recordAt x = if p = none ∧ x = o then k' (s.recordAt x)
      else if p = some x then k (s.recordAt x) else s.recordAt x := by
  cases p with
  | none =>
    refine (recordAt_modifyRecord ho k' x).trans ?_
    by_cases hx : x = o
    · simp [hx]
    · simp [hx]
  | some j =>
    refine (recordAt_modifyRecord (hp j rfl) k x).trans ?_
    by_cases hx : x = j
    · simp [hx]
    · simp [hx, Ne.symm hx]

private theorem either_excl {c : Prop} (h : p = none ∧ c) : ¬ p = some x := fun e => by
  rw [h.1] at e
  cases e

/-- Two writes of a link each, one forwards and one backwards, as one record. -/
private theorem two_links (r : Record) {c d c' d' : Prop} {_ : Decidable c}
    {_ : Decidable d} {_ : Decidable c'} {_ : Decidable d'} (h : c → ¬ d) (h' : c' → ¬ d')
    (u v : Option Nat) :
    (if c' then { (if c then { r with firstChild := u } else if d then { r with nextSibling := u }
        else r : Record) with lastChild := v }
      else if d' then { (if c then { r with firstChild := u } else if d then
        { r with nextSibling := u } else r : Record) with previousSibling := v }
      else if c then { r with firstChild := u } else if d then { r with nextSibling := u } else r) =
    { r with
      firstChild := if c then u else r.firstChild
      lastChild := if c' then v else r.lastChild
      previousSibling := if d' then v else r.previousSibling
      nextSibling := if d then u else r.nextSibling } := by
  cases r
  by_cases h1 : c <;> by_cases h2 : d <;> by_cases h3 : c' <;> by_cases h4 : d' <;> simp_all

private theorem relink_congr (r : Record) {u u' v v' w w' z z' : Option Nat} (h1 : u = u')
    (h2 : v = v') (h3 : w = w') (h4 : z = z') :
    ({ r with firstChild := u, lastChild := v, previousSibling := w, nextSibling := z } : Record) =
      { r with firstChild := u', lastChild := v', previousSibling := w', nextSibling := z' } := by
  rw [h1, h2, h3, h4]

private theorem recordAt_cleared {t : State} (h : s'.processes = t.processes.set i .cleared)
    (hx : x ≠ i) : s'.recordAt x = t.recordAt x := by
  simp only [State.recordAt, h, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hx)]

/-! ## The unlinking -/

private theorem unlink_eq {u v : Option Nat} (hu : (s.recordAt i).previousSibling = u)
    (hv : (s.recordAt i).nextSibling = v) : s.unlink i o =
      either (either s u o ({ · with nextSibling := v }) ({ · with firstChild := v })) v o
        ({ · with previousSibling := u }) ({ · with lastChild := u }) := by
  cases u <;> cases v <;> simp only [State.unlink, hu, hv, either]

/-- The record of every slot after the unlinking of the member `i` of the chain of `o`. -/
theorem unlink_recordAt (h : Chained s.recordAt o (a ++ i :: b)) (ho : o < s.processes.length)
    (hl : ∀ x ∈ a ++ i :: b, x < s.processes.length) (x : Nat) :
    (s.unlink i o).recordAt x = { s.recordAt x with
      firstChild := if x = o then (a ++ b).head? else (s.recordAt x).firstChild
      lastChild := if x = o then (a ++ b).getLast? else (s.recordAt x).lastChild
      previousSibling := if b.head? = some x then a.getLast? else (s.recordAt x).previousSibling
      nextSibling := if a.getLast? = some x then b.head? else (s.recordAt x).nextSibling } := by
  obtain ⟨hp, hn, -⟩ := links_cons.1 (links_append.1 h.links).2
  rw [Option.or_none] at hp hn
  have hpl : ∀ j, a.getLast? = some j → j < s.processes.length := fun j hj =>
    hl j (List.mem_append_left _ (List.mem_of_getLast? hj))
  have hnl : ∀ j, b.head? = some j → j < s.processes.length := fun j hj =>
    hl j (List.mem_append_right a (List.mem_cons_of_mem i (List.mem_of_head? hj)))
  have hF : (if a.getLast? = none ∧ x = o then b.head? else (s.recordAt x).firstChild) =
      if x = o then (a ++ b).head? else (s.recordAt x).firstChild := by
    by_cases hx : x = o
    · rw [hx, h.first]
      cases a <;> simp
    · simp [hx]
  have hL : (if b.head? = none ∧ x = o then a.getLast? else (s.recordAt x).lastChild) =
      if x = o then (a ++ b).getLast? else (s.recordAt x).lastChild := by
    by_cases hx : x = o
    · rw [hx, h.last]
      cases b <;> simp
    · simp [hx]
  rw [unlink_eq hp hn]
  refine (recordAt_either (fun j hj => by rw [either_length]; exact hnl j hj)
    (by rw [either_length]; exact ho) _ _ x).trans ?_
  rw [recordAt_either hpl ho]
  exact (two_links (s.recordAt x) either_excl either_excl b.head? a.getLast?).trans
    (relink_congr (s.recordAt x) hF hL rfl rfl)

/-! ## `init` -/

private theorem init_eq {r w : ObjectRef} {u : Option Nat} (hr : r.slot.toNat = i)
    (hv : w.slot.toNat = o)
    (hu : ((s.modifyRecord i fun _ => .new).recordAt o).lastChild = u) :
    s.init r (.process w) =
      either (either ((s.modifyRecord i fun _ => .new).modifyRecord i
        ({ · with previousSibling := u })) u o ({ · with nextSibling := some i })
        ({ · with firstChild := some i })) none o ({ · with previousSibling := some i })
        ({ · with lastChild := some i }) := by
  subst hr hv
  cases u <;> simp only [State.init, State.link, hu, either]

/-- The record of every slot after the `init` of the process of slot `i` with the process of slot
`o`, whose chain is `l`, as its owner. -/
theorem init_recordAt {r w : ObjectRef} (hr : r.slot.toNat = i) (hv : w.slot.toNat = o)
    (h : Chained s.recordAt o l) (hio : i ≠ o) (hil : i ∉ l) (hi : i < s.processes.length)
    (ho : o < s.processes.length) (hl : ∀ x ∈ l, x < s.processes.length) :
    (s.init r (.process w)).recordAt i = { Record.new with previousSibling := l.getLast? } ∧
      ∀ x, x ≠ i → (s.init r (.process w)).recordAt x = { s.recordAt x with
        firstChild := if x = o then (l ++ [i]).head? else (s.recordAt x).firstChild
        lastChild := if x = o then some i else (s.recordAt x).lastChild
        nextSibling := if l.getLast? = some x then some i else (s.recordAt x).nextSibling } := by
  have h1 : ∀ y, (s.modifyRecord i fun _ => .new).recordAt y =
      if y = i then Record.new else s.recordAt y := recordAt_modifyRecord hi _
  have hu : ((s.modifyRecord i fun _ => .new).recordAt o).lastChild = l.getLast? := by
    rw [h1, ite_eq_right (Ne.symm hio)]
    exact h.last
  obtain ⟨t, ht⟩ : ∃ t, t = (s.modifyRecord i fun _ => .new).modifyRecord i
    ({ · with previousSibling := l.getLast? }) := ⟨_, rfl⟩
  have hlen : t.processes.length = s.processes.length := by
    rw [ht, modifyRecord_length, modifyRecord_length]
  have hi' : i < (s.modifyRecord i fun _ => .new).processes.length := by
    rw [modifyRecord_length]
    exact hi
  have hti : t.recordAt i = { Record.new with previousSibling := l.getLast? } := by
    rw [ht, recordAt_modifyRecord hi', h1]
    simp
  have htx : ∀ y, y ≠ i → t.recordAt y = s.recordAt y := fun y hy => by
    rw [ht, recordAt_modifyRecord hi', ite_eq_right hy, h1, ite_eq_right hy]
  have h2 : ∀ j, l.getLast? = some j → j < t.processes.length := fun j hj => by
    rw [hlen]
    exact hl j (List.mem_of_getLast? hj)
  have h3 : o < t.processes.length := by rw [hlen]; exact ho
  have key : ∀ x, (s.init r (.process w)).recordAt x = { t.recordAt x with
      firstChild := if x = o then (l ++ [i]).head? else (t.recordAt x).firstChild
      lastChild := if x = o then some i else (t.recordAt x).lastChild
      previousSibling := (t.recordAt x).previousSibling
      nextSibling := if l.getLast? = some x then some i else (t.recordAt x).nextSibling } := by
    intro x
    have hF : (if l.getLast? = none ∧ x = o then some i else (t.recordAt x).firstChild) =
        if x = o then (l ++ [i]).head? else (t.recordAt x).firstChild := by
      by_cases hx : x = o
      · rw [hx, htx o (Ne.symm hio), h.first]
        cases l <;> simp
      · simp [hx]
    rw [init_eq hr hv hu, ← ht]
    refine (recordAt_either (fun j hj => by cases hj) (by rw [either_length]; exact h3)
      _ _ x).trans ?_
    rw [recordAt_either h2 h3]
    refine (two_links (t.recordAt x) either_excl either_excl (some i) (some i)).trans
      (relink_congr (t.recordAt x) hF ?_ ?_ rfl)
    · by_cases hx : x = o
      · simp [hx]
      · simp [hx]
    · simp
  refine ⟨(key i).trans ?_, fun x hx => (key x).trans (by simp only [htx x hx])⟩
  rw [hti]
  exact relink_congr { Record.new with previousSibling := l.getLast? } (ite_eq_right hio)
    (ite_eq_right hio) rfl (ite_eq_right fun e => hil (List.mem_of_getLast? e))

/-! ## Chains after a write

The chain of `o` has the slots `m` between `a` and `b` afterwards, none or the slot `i`. -/

private structure Spliced (f g : Nat → Record) (i o : Nat) (a m b : List Nat) : Prop where
  first : ∀ x, x ≠ i →
    (g x).firstChild = if x = o then (a ++ (m ++ b)).head? else (f x).firstChild
  last : ∀ x, x ≠ i →
    (g x).lastChild = if x = o then (a ++ (m ++ b)).getLast? else (f x).lastChild
  previous : ∀ x, x ≠ i →
    (g x).previousSibling = if b.head? = some x then (a ++ m).getLast? else (f x).previousSibling
  next : ∀ x, x ≠ i →
    (g x).nextSibling = if a.getLast? = some x then (m ++ b).head? else (f x).nextSibling

private theorem spliced_chained (h : Spliced f g i o a m b) (hoi : o ≠ i)
    (hn : (a ++ (m ++ b)).Nodup) (hi : i ∉ a ++ b) (hA : Links f none a q) (hB : Links f p b none)
    (hM : Links g a.getLast? m b.head?) : Chained g o (a ++ (m ++ b)) := by
  obtain ⟨hna, hmb, hab⟩ := List.nodup_append.1 hn
  have hd : ∀ y ∈ a, y ∉ b := fun y hy hy' => hab y hy y (List.mem_append_right m hy') rfl
  have hia : ∀ y ∈ a, y ≠ i := fun y hy e => hi (by rw [← e]; exact List.mem_append_left b hy)
  have hib : ∀ y ∈ b, y ≠ i := fun y hy e => hi (by rw [← e]; exact List.mem_append_right a hy)
  refine ⟨hn, (h.first o hoi).trans (ite_eq_left rfl), (h.last o hoi).trans (ite_eq_left rfl),
    links_append.2 ⟨?_, links_append.2 ⟨?_, ?_⟩⟩⟩
  · rw [Option.or_none]
    exact links_setNext hA hna
      (fun y hy => (h.previous y (hia y hy)).trans
        (ite_eq_right fun e => hd y hy (List.mem_of_head? e)))
      (fun y hy e => (h.next y (hia y hy)).trans (ite_eq_right e))
      fun y e => (h.next y (hia y (List.mem_of_getLast? e))).trans (ite_eq_left e)
  · rw [Option.or_none, Option.or_none]
    exact hM
  · rw [Option.or_none, ← List.getLast?_append]
    exact links_setPrevious hB (List.nodup_append.1 hmb).2.1
      (fun y hy => (h.next y (hib y hy)).trans
        (ite_eq_right fun e => hd y (List.mem_of_getLast? e) hy))
      (fun y hy e => (h.previous y (hib y hy)).trans (ite_eq_right e))
      fun y e => (h.previous y (hib y (List.mem_of_head? e))).trans (ite_eq_left e)

private theorem spliced_other (h : Spliced f g i o a m b) (hx : Chained f x l) (hxo : x ≠ o)
    (hxi : x ≠ i) (hd : ∀ y ∈ l, y ≠ i ∧ y ∉ a ++ b) : Chained g x l :=
  chained_congr hx
    ⟨(h.first x hxi).trans (ite_eq_right hxo), (h.last x hxi).trans (ite_eq_right hxo)⟩
    fun y hy => ⟨(h.previous y (hd y hy).1).trans (ite_eq_right fun e =>
        (hd y hy).2 (List.mem_append_right a (List.mem_of_head? e))),
      (h.next y (hd y hy).1).trans (ite_eq_right fun e =>
        (hd y hy).2 (List.mem_append_left b (List.mem_of_getLast? e)))⟩

/-- Every slot but `i` is linked after the write, with the chain that the write leaves. -/
private theorem spliced_linked {m' : List Nat}
    (hg : Spliced s.recordAt s'.recordAt i o a m' b) (hw : s.WellFormed) (hc : s.ChildrenLinked)
    (h : OthersKept s s' i) (ho : s.occupied .process o = true) (hoi : o ≠ i)
    (he : s.childrenAt o = a ++ (m ++ b)) (hm : ∀ y, y ∈ m ∨ y ∈ m' → y = i)
    (hn : (a ++ (m' ++ b)).Nodup) (hi : i ∉ a ++ b)
    (hM : Links s'.recordAt a.getLast? m' b.head?) (hiu : ∀ x, x ≠ o → i ∉ s.childrenAt x)
    (hir : ∀ r, s'.ownerAt .process i = some (.process r) ↔ i ∈ m' ∧ r = s.processRef o)
    (hx : x ≠ i) (hox : s.occupied .process x = true) : s'.linked x = true ∧
      s'.childrenAt x = if x = o then a ++ (m' ++ b) else s.childrenAt x := by
  have hlx := hc x (lt_of_occupied hox) hox
  have hlo := hc o (lt_of_occupied ho) ho
  have hco := chained_of_linked (lt_of_occupied ho) hlo
  rw [he] at hco
  obtain ⟨hA, hB⟩ := links_append.1 hco.links
  have hsub : ∀ y, y ∈ a ∨ y ∈ b → y ∈ s.childrenAt o := fun y hy => by
    rw [he, List.mem_append, List.mem_append]
    exact hy.elim .inl fun hy => .inr (.inr hy)
  have key : ∀ l, Chained s'.recordAt x l → (∀ y, y ≠ i → (y ∈ l ↔ y ∈ s.childrenAt x)) →
      (i ∈ l ↔ i ∈ m' ∧ x = o) → s'.linked x = true ∧ s'.childrenAt x = l := by
    intro l hl h1 h2
    have hmem : ∀ y, y ∈ l ↔ s'.ownerAt .process y = some (.process (s'.processRef x)) := by
      intro y
      rw [h.ref x hx]
      by_cases hy : y = i
      · rw [hy, hir, h2]
        exact ⟨fun e => ⟨e.1, by rw [e.2]⟩,
          fun e => ⟨e.1, processRef_inj (lt_of_occupied hox) (lt_of_occupied ho) e.2⟩⟩
      · rw [h1 y hy, h.owner y hy]
        exact mem_childrenAt hw hlx
    refine ⟨linked_of_chained hl hmem fun hk => ?_,
      childrenAt_eq hl fun y hy => lt_of_ownerAt ((hmem y).1 hy)⟩
    rw [h.owner x hx] at hk
    obtain ⟨h3, h4⟩ := alone_of_linked hlx hk
    have hxo : ¬ (x ∈ a ∨ x ∈ b) := fun hy => by
      have hko := (mem_childrenAt hw hlo).1 (hsub x hy)
      rw [hk] at hko
      cases hko
    exact ⟨((hg.previous x hx).trans (ite_eq_right fun e => hxo (.inr (List.mem_of_head? e)))).trans
        h3, ((hg.next x hx).trans (ite_eq_right fun e => hxo (.inl (List.mem_of_getLast? e)))).trans
        h4⟩
  by_cases hxo : x = o
  · rw [ite_eq_left hxo]
    refine key _ ?_ (fun y hy => ?_) ?_
    · rw [hxo]
      exact spliced_chained hg hoi hn hi hA (links_append.1 hB).2 hM
    · have h1 : y ∉ m := fun e => hy (hm y (.inl e))
      have h2 : y ∉ m' := fun e => hy (hm y (.inr e))
      rw [hxo, he]
      simp [h1, h2]
    · rw [List.mem_append] at hi
      have h1 : i ∉ a := fun e => hi (.inl e)
      have h2 : i ∉ b := fun e => hi (.inr e)
      simp [h1, h2, hxo]
  · rw [ite_eq_right hxo]
    refine key _ (spliced_other hg (chained_of_linked (lt_of_occupied hox) hlx) hxo hx
      fun y hy => ⟨fun e => hiu x hxo (by rw [← e]; exact hy), fun hy' => hxo ?_⟩)
      (fun _ _ => Iff.rfl) ⟨fun e => absurd e (hiu x hxo), fun e => absurd e.2 hxo⟩
    exact parent_unique hw hc hy (hsub y (List.mem_append.1 hy'))

/-! ## The children after the release of a slot and after the entry of a process -/

/-- After the process of slot `i` has been unlinked from the chain of its owner `o`, its slot
released and its row cleared, the children are linked, and those of every other process are as they
were, without the released one. The unlinking starts in a state `t` with the records of `s`. -/
theorem childrenLinked_unlink {t : State} (hw : s.WellFormed) (hc : s.ChildrenLinked)
    (h : OthersKept s s' i) (ho : s.occupied .process o = true) (hoi : o ≠ i)
    (hi : s.ownerAt .process i = some (.process (s.processRef o)))
    (hf : s'.ownerAt .process i = none) (ht : t.processes = s.processes)
    (hp : s'.processes = (t.unlink i o).processes.set i .cleared) :
    s'.ChildrenLinked ∧ ∀ x, x ≠ i → s.occupied .process x = true →
      s'.childrenAt x = (s.childrenAt x).filter (s'.occupied .process ·) := by
  have hlo := hc o (lt_of_occupied ho) ho
  have him := (mem_childrenAt hw hlo).2 hi
  obtain ⟨a, b, hab⟩ := List.append_of_mem him
  have hch := chained_of_linked (lt_of_occupied ho) hlo
  rw [hab] at hch
  have hrt : t.recordAt = s.recordAt := funext fun x => by simp only [State.recordAt, ht]
  have hlen : t.processes.length = s.table.capacity .process := by rw [ht, processes_length hw]
  have hr := fun x => unlink_recordAt (s := t) (i := i) (o := o) (a := a) (b := b)
    (by rw [hrt]; exact hch)
    (by rw [hlen]; exact lt_of_occupied ho)
    (fun y hy => by rw [hlen]; exact childrenAt_lt (o := o) hw (by rw [hab]; exact hy)) x
  rw [hrt] at hr
  have hr' := fun x (hx : x ≠ i) => (recordAt_cleared hp hx).trans (hr x)
  have hg : Spliced s.recordAt s'.recordAt i o a [] b := ⟨
    fun x hx => congrArg Record.firstChild (hr' x hx),
    fun x hx => congrArg Record.lastChild (hr' x hx),
    fun x hx => by rw [List.append_nil]; exact congrArg Record.previousSibling (hr' x hx),
    fun x hx => congrArg Record.nextSibling (hr' x hx)⟩
  obtain ⟨hin, hn⟩ := List.nodup_cons.1 (List.perm_middle.nodup_iff.1 hch.nodup)
  have key := fun x (hx : x ≠ i) => spliced_linked (x := x) (m := [i]) hg hw hc h ho hoi hab
    (fun _ hy => hy.elim List.mem_singleton.1 fun e => nomatch e) hn hin links_nil
    (fun y hy hm => hy (parent_unique hw hc hm him)) (fun r => by simp [hf]) hx
  refine ⟨fun x _ hx => ?_, fun x hx hox => (key x hx hox).2.trans ?_⟩
  · have hxi : x ≠ i := fun e => by
      rw [e, free_iff.2 hf] at hx
      cases hx
    obtain ⟨w, hv⟩ := occupied_iff.1 hx
    rw [h.owner x hxi] at hv
    exact (key x hxi (occupied_iff.2 ⟨w, hv⟩)).1
  · have hp' : ∀ y, y ∈ s.childrenAt x → y ≠ i → s'.occupied .process y = true := fun y hy hyi =>
      occupied_iff.2 ⟨_, (h.owner y hyi).trans (owner_of_child hw hc hy).2⟩
    by_cases hxo : x = o
    · have hpi : ¬ s'.occupied .process i = true := by simp [free_iff.2 hf]
      rw [ite_eq_left hxo]
      rw [hxo, hab] at hp' ⊢
      rw [List.filter_append, List.filter_cons_of_neg (p := (s'.occupied .process ·)) hpi,
        ← List.filter_append]
      refine (List.filter_eq_self.2 fun y hy => hp' y ?_ fun e => hin (by rw [← e]; exact hy)).symm
      rcases List.mem_append.1 hy with hy | hy
      · exact List.mem_append_left _ hy
      · exact List.mem_append_right a (List.mem_cons_of_mem i hy)
    · rw [ite_eq_right hxo]
      exact (List.filter_eq_self.2 fun y hy => hp' y hy fun e =>
        hxo (parent_unique hw hc hy (by rw [e]; exact him))).symm

/-- After a process has entered the free slot `i` with the process of slot `o` as its owner, and
`init` has written its record, the children are linked: the new process is the last child of `o` and
has no child, and the children of every other process are as they were. The `init` starts in a state
`t` with the records of `s`. -/
theorem childrenLinked_init {t : State} {r w : ObjectRef} (hr : r.slot.toNat = i)
    (hv : w.slot.toNat = o) (hw : s.WellFormed) (hc : s.ChildrenLinked) (h : OthersKept s s' i)
    (ho : s.occupied .process o = true) (hf : s.ownerAt .process i = none)
    (hn : s'.ownerAt .process i = some (.process (s.processRef o)))
    (hno : ∀ x, s.ownerAt .process x ≠ some (.process (s'.processRef i)))
    (ht : t.processes = s.processes) (hp : s'.processes = (t.init r (.process w)).processes) :
    s'.ChildrenLinked ∧ s'.childrenAt i = [] ∧ ∀ x, x ≠ i → s.occupied .process x = true →
      s'.childrenAt x = if x = o then s.childrenAt o ++ [i] else s.childrenAt x := by
  have hlo := hc o (lt_of_occupied ho) ho
  have hoi : o ≠ i := fun e => by
    rw [e, free_iff.2 hf] at ho
    cases ho
  have hnot : ∀ x, i ∉ s.childrenAt x := fun x hx => by
    have hox := (owner_of_child hw hc hx).2
    rw [hf] at hox
    cases hox
  have hch := chained_of_linked (lt_of_occupied ho) hlo
  have hrt : t.recordAt = s.recordAt := funext fun x => by simp only [State.recordAt, ht]
  have hrs : s'.recordAt = (t.init r (.process w)).recordAt := funext fun x => by
    simp only [State.recordAt, hp]
  have hlen : t.processes.length = s.table.capacity .process := by rw [ht, processes_length hw]
  obtain ⟨h1, h2⟩ := init_recordAt (s := t) (l := s.childrenAt o) hr hv
    (by rw [hrt]; exact hch) (Ne.symm hoi) (hnot o)
    (by rw [hlen, ← h.capacity]; exact lt_of_ownerAt hn) (by rw [hlen]; exact lt_of_occupied ho)
    (fun y hy => by rw [hlen]; exact childrenAt_lt hw hy)
  rw [← hrs] at h1 h2
  rw [hrt] at h2
  have hg : Spliced s.recordAt s'.recordAt i o (s.childrenAt o) [i] [] := ⟨
    fun x hx => congrArg Record.firstChild (h2 x hx),
    fun x hx => by
      rw [List.append_nil, List.getLast?_concat]
      exact congrArg Record.lastChild (h2 x hx),
    fun x hx => by
      rw [List.head?_nil, ite_eq_right (Option.some_ne_none x).symm]
      have e := congrArg Record.previousSibling (h2 x hx)
      exact e,
    fun x hx => congrArg Record.nextSibling (h2 x hx)⟩
  have hm : Links s'.recordAt (s.childrenAt o).getLast? [i] ([] : List Nat).head? := by
    rw [links_cons]
    exact ⟨congrArg Record.previousSibling h1, congrArg Record.nextSibling h1, links_nil⟩
  have hnd : (s.childrenAt o ++ [i]).Nodup := by
    refine List.nodup_append.2 ⟨hch.nodup, List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩, ?_⟩
    intro y hy z hz e
    rw [e, List.mem_singleton.1 hz] at hy
    exact hnot o hy
  have hir : ∀ v, s'.ownerAt .process i = some (.process v) ↔
      i ∈ [i] ∧ v = s.processRef o := fun v => by
    rw [hn]
    exact ⟨fun e => ⟨List.mem_cons_self, (Owner.process.inj (Option.some.inj e)).symm⟩,
      fun e => by rw [e.2]⟩
  have key := fun x (hx : x ≠ i) => spliced_linked (x := x) (m := []) hg hw hc h ho hoi
    (List.append_nil _).symm (fun _ hy => hy.elim (fun e => nomatch e) List.mem_singleton.1) hnd
    (by rw [List.append_nil]; exact hnot o) hm (fun y _ => hnot y) hir hx
  have hc0 : Chained s'.recordAt i [] :=
    chained_nil (congrArg Record.firstChild h1) (congrArg Record.lastChild h1)
  refine ⟨fun x _ hx => ?_, childrenAt_of_first hc0.first, fun x hx hox => (key x hx hox).2⟩
  by_cases hxi : x = i
  · rw [hxi]
    refine linked_of_chained hc0
      (fun y => ⟨fun hy => absurd hy List.not_mem_nil, fun hy => ?_⟩) fun hk => ?_
    · by_cases hyi : y = i
      · rw [hyi] at hy
        have he := congrArg (fun v : ObjectRef => v.slot.toNat) ((hir _).1 hy).2
        have hi' := processRef_slot (lt_of_ownerAt hn)
        exact absurd ((hi'.symm.trans he).trans (processRef_slot (lt_of_occupied ho))).symm hoi
      · rw [h.owner y hyi] at hy
        exact absurd hy (hno y)
    · rw [hn] at hk
      cases hk
  · obtain ⟨v, hox⟩ := occupied_iff.1 hx
    rw [h.owner x hxi] at hox
    exact (key x hxi (occupied_iff.2 ⟨v, hox⟩)).1

end Krepi.Proofs.Lifecycle.ChainLemmas
