module

public import Krepi.SpecProperties.Creation.Invariants
import Krepi.Proofs.Objects.TableLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Creation: lemmas about the processes and their children

Lemmas about the fields of the process slots that the invariant `State.ChildrenLinked`
reads, for any state of the component:

- the object and the owner of a slot (`Core.objectAt`, `Core.ownerAt`): `resolve`
  succeeds exactly on the reference that a slot holds (`objectAt_of_resolve`,
  `resolve_of_objectAt`), and they read no more of a slot than its owner and its
  generation (`objectAt_congr`);
- the steps that enter no process and no thread (`SameObjects`), and those that enter one
  of each, in slots that were free (`Entered`);
- the chains of children (`Linked`): the children of a process by its links are the
  processes that it owns, each once, those of two processes are disjoint, and the walk
  ends by itself (`Linked.siblingsFrom_first`);
- the links after a commit, which links the child last among the children of its creator
  (`Entered.linked_child`), after the boot, whose process has no creator
  (`Entered.linked_root`), and after a step that enters no process (`SameObjects.linked`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Creation.LinkLemmas

open Krepi.Spec.Creation
open Krepi.Spec.Objects (Kind ObjectRef ObjectTable Owner Pool Slot)
open Krepi.Proofs.Objects

/-! ## The objects of the slots -/

/-- A slot holds the reference `r` exactly when it is allocated and `r` has its pool
number, its slot number and its generation. -/
theorem objectAt_eq_some_iff {c : Core} {q : Pool} {i : Nat} {r : ObjectRef} :
    c.objectAt q i = some r ↔ ∃ s, c.table.slot? q i = some s ∧ s.owner?.isSome = true ∧
      r = ⟨c.table.number q, UInt32.ofNat i, s.generation⟩ := by
  unfold Core.objectAt
  rcases c.table.slot? q i with _ | s
  · simp
  · rcases hs : s.owner? with _ | o
    · simp [hs]
    · simpa [hs] using eq_comm

/-- The object and the owner of an allocated slot. -/
theorem objectAt_of_slot {c : Core} {q : Pool} {i : Nat} {s : Slot} {o : Owner}
    (hs : c.table.slot? q i = some s) (ho : s.owner? = some o) :
    c.objectAt q i = some ⟨c.table.number q, UInt32.ofNat i, s.generation⟩ ∧
      c.ownerAt q i = some o := by
  simp [Core.objectAt, Core.ownerAt, hs, ho]

/-- A slot holds no object exactly when it has no owner. -/
theorem objectAt_none_iff {c : Core} {q : Pool} {i : Nat} :
    c.objectAt q i = none ↔ c.ownerAt q i = none := by
  unfold Core.objectAt Core.ownerAt
  rcases c.table.slot? q i with _ | s <;> simp

/-- A slot with an owner holds an object. -/
theorem objectAt_of_ownerAt {c : Core} {q : Pool} {i : Nat} {o : Owner}
    (h : c.ownerAt q i = some o) : ∃ r, c.objectAt q i = some r :=
  Option.ne_none_iff_exists'.1 fun hn => by simp [objectAt_none_iff.1 hn] at h

/-- The reference of the object of a slot has the number of the slot, which is below the
capacity of the pool. -/
theorem slot_of_objectAt {c : Core} {q : Pool} {i : Nat} {r : ObjectRef}
    (h : c.objectAt q i = some r) : r.slot.toNat = i ∧ i < c.table.capacity q := by
  obtain ⟨s, hs, _, rfl⟩ := objectAt_eq_some_iff.1 h
  have hi := (slot?_eq_some_iff.1 hs).1
  exact ⟨toNat_ofNat_of_lt_capacity hi, hi⟩

/-- A reference that `resolve` accepts is that of the object of its slot. -/
theorem objectAt_of_resolve {c : Core} {r : ObjectRef} {k : Kind} {q : Pool} {s : Slot}
    (h : c.table.resolve r k = .ok s) (hq : k.pool? = some q) :
    c.objectAt q r.slot.toNat = some r ∧ c.table.slot? q r.slot.toNat = some s := by
  obtain ⟨p, hp, hn, hs, hl⟩ := resolve_ok h
  obtain rfl : p = q := Option.some.inj (hp.symm.trans hq)
  obtain ⟨ho, hg⟩ := (liveAt_iff _ _).1 hl
  refine ⟨objectAt_eq_some_iff.2 ⟨s, hs, ho, ?_⟩, hs⟩
  obtain ⟨n, i, g⟩ := r
  simp only at hn hg
  rw [hg, ObjectTable.number, hn]
  simp

/-- `resolve` accepts the reference of the object of a slot of a well-formed table. -/
theorem resolve_of_objectAt {c : Core} {r : ObjectRef} {k : Kind} {q : Pool} {i : Nat}
    (hw : c.table.WellFormed) (hq : k.pool? = some q) (h : c.objectAt q i = some r) :
    ∃ s, c.table.resolve r k = .ok s ∧ c.table.slot? q i = some s ∧
      s.owner? = c.ownerAt q i := by
  have hi := slot_of_objectAt h
  obtain ⟨s, hs, ho, rfl⟩ := objectAt_eq_some_iff.1 h
  refine ⟨s, ?_, hs, by simp [Core.ownerAt, hs]⟩
  have hn := wf_number_toNat hw q
  unfold ObjectTable.resolve
  simp only at hi
  simp [hq, hn, hi.1, hs, Slot.liveAt, ho]

/-- In a well-formed table, `resolve` accepts exactly the references that the slots of the
pool of the kind hold. -/
theorem resolve_isOk_iff {c : Core} {r : ObjectRef} {k : Kind} {q : Pool}
    (hw : c.table.WellFormed) (hq : k.pool? = some q) :
    (c.table.resolve r k).isOk = true ↔ c.objectAt q r.slot.toNat = some r := by
  constructor
  · intro h
    rcases hr : c.table.resolve r k with e | s
    · rw [hr] at h; cases h
    · exact (objectAt_of_resolve hr hq).1
  · intro h
    obtain ⟨s, hs, _⟩ := resolve_of_objectAt hw hq h
    rw [hs]; rfl

/-- The object and the owner of a slot depend on the first pool number and on the owner and
the generation of the slot alone, not on its quota record. -/
theorem objectAt_congr {c c' : Core} {q : Pool} {i : Nat}
    (hf : c'.table.first = c.table.first)
    (h : (c'.table.slot? q i).map (fun s => (s.owner?, s.generation)) =
      (c.table.slot? q i).map fun s => (s.owner?, s.generation)) :
    c'.objectAt q i = c.objectAt q i ∧ c'.ownerAt q i = c.ownerAt q i := by
  have hn : c'.table.number q = c.table.number q := by
    simp [ObjectTable.number, ObjectTable.numberNat, hf]
  unfold Core.objectAt Core.ownerAt
  revert h
  rcases c'.table.slot? q i with _ | s' <;> rcases c.table.slot? q i with _ | s <;> simp [hn]
  intro h1 h2
  simp [h1, h2]

private theorem objectAt_of_allFree {c : Core} {q : Pool}
    (h : (c.table.pools.get q).slots.all (·.isFree) = true) (i : Nat) :
    c.objectAt q i = none := by
  rw [objectAt_none_iff, Core.ownerAt]
  rcases hs : c.table.slot? q i with _ | s
  · rfl
  · exact owner?_none_of_isFree
      (List.all_eq_true.1 h s (List.mem_of_getElem? (slot?_eq_some_iff.1 hs).2))

/-- Before the boot of the root no slot holds a process or a thread. -/
theorem objectAt_of_unused {c : Core} (h : c.unused = true) (i : Nat) :
    c.objectAt .process i = none ∧ c.objectAt .thread i = none := by
  simp only [Core.unused, Bool.and_eq_true] at h
  exact ⟨objectAt_of_allFree (q := .process) h.1.1.1 i,
    objectAt_of_allFree (q := .thread) h.1.1.2 i⟩

/-- `c'` has the processes and the threads of `c`, each in its slot with its owner. -/
structure SameObjects (c c' : Core) : Prop where
  capacity : c'.table.capacity .process = c.table.capacity .process
  process : ∀ i, c'.objectAt .process i = c.objectAt .process i ∧
    c'.ownerAt .process i = c.ownerAt .process i
  thread : ∀ i, c'.objectAt .thread i = c.objectAt .thread i ∧
    c'.ownerAt .thread i = c.ownerAt .thread i

/-- A step that keeps the owner and the generation of every process slot and thread slot
keeps the processes and the threads. -/
theorem SameObjects.of_slots {c c' : Core} (hc : c'.table.caps = c.table.caps)
    (hf : c'.table.first = c.table.first)
    (h : ∀ q, q = .process ∨ q = .thread → ∀ i,
      (c'.table.slot? q i).map (fun s => (s.owner?, s.generation)) =
        (c.table.slot? q i).map fun s => (s.owner?, s.generation)) : SameObjects c c' :=
  ⟨by simp [ObjectTable.capacity, hc], fun i => objectAt_congr hf (h _ (.inl rfl) i),
    fun i => objectAt_congr hf (h _ (.inr rfl) i)⟩

/-- A step that keeps the object table keeps the processes and the threads. -/
theorem SameObjects.of_table {c c' : Core} (h : c'.table = c.table) : SameObjects c c' :=
  .of_slots (by rw [h]) (by rw [h]) fun _ _ _ => by rw [h]

/-- `c'` has the object `r`, owned by `o`, in a slot of the pool `q` that held none in `c`;
every other slot of the pool keeps its object and its owner. -/
structure Placed (c c' : Core) (q : Pool) (r : ObjectRef) (o : Owner) : Prop where
  free : c.objectAt q r.slot.toNat = none
  new : c'.objectAt q r.slot.toNat = some r
  owner : c'.ownerAt q r.slot.toNat = some o
  kept : ∀ i, i ≠ r.slot.toNat →
    c'.objectAt q i = c.objectAt q i ∧ c'.ownerAt q i = c.ownerAt q i

/-- The occupation of a slot without an owner, at its generation, by a step that keeps the
owner and the generation of every other slot of the pool. -/
theorem Placed.of_slots {c c' : Core} {q : Pool} {i : Nat} {s s' : Slot} {o : Owner}
    (hf : c'.table.first = c.table.first) (hs : c.table.slot? q i = some s)
    (hs' : c'.table.slot? q i = some s') (ho : s.owner? = none) (ho' : s'.owner? = some o)
    (hk : ∀ j, j ≠ i → (c'.table.slot? q j).map (fun s => (s.owner?, s.generation)) =
      (c.table.slot? q j).map fun s => (s.owner?, s.generation)) :
    Placed c c' q ⟨c'.table.number q, UInt32.ofNat i, s'.generation⟩ o := by
  have hn := objectAt_of_slot hs' ho'
  have hi := (slot_of_objectAt hn.1).1
  simp only at hi
  constructor <;> simp only [hi]
  · simp [Core.objectAt, hs, ho]
  · exact hn.1
  · exact hn.2
  · exact fun j hj => objectAt_congr hf (hk j hj)

/-- An object that was live is in another slot and stays with its owner. -/
theorem Placed.live {c c' : Core} {q : Pool} {r x : ObjectRef} {o : Owner} {i : Nat}
    (h : Placed c c' q r o) (hx : c.objectAt q i = some x) : i ≠ r.slot.toNat ∧ x ≠ r ∧
      c'.objectAt q i = some x ∧ c'.ownerAt q i = c.ownerAt q i := by
  have hi : i ≠ r.slot.toNat := by
    rintro rfl
    simp [h.free] at hx
  exact ⟨hi, fun he => hi (he ▸ (slot_of_objectAt hx).1.symm), (h.kept i hi).1.trans hx,
    (h.kept i hi).2⟩

/-- `c'` has the process `p` with its thread `t`, both owned by `o`, in two slots that were
free in `c`, with the fields that `Core.start` writes; every other process slot and thread
slot keeps its object and its owner. The links are not compared. -/
structure Entered (c c' : Core) (p t : ObjectRef) (o : Owner) : Prop where
  capacity : ∀ q, c'.table.capacity q = c.table.capacity q
  process : Placed c c' .process p o
  thread : Placed c c' .thread t o
  alive : c'.alive = c.alive.set p.slot.toNat true
  spaces : ∃ a, c'.spaces = c.spaces.set p.slot.toNat (some a)
  processOf : c'.processOf = c.processOf.set t.slot.toNat (some p)
  ready : c'.ready = c.ready.set t.slot.toNat true
  contexts : c'.contexts = c.contexts

/-- A list read at another place than that of its new element. -/
theorem getD_set_ne {α : Type} {l : List α} {i j : Nat} {a d : α} (h : j ≠ i) :
    (l.set i a).getD j d = l.getD j d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h)]

/-! ## Chains -/

/-- `xs` is the whole chain of `next` from `s`: each the next of the one before, and the
last without a next. -/
private def Chain (next : Nat → Option Nat) : Option Nat → List Nat → Prop
  | s, [] => s = none
  | s, x :: xs => s = some x ∧ Chain next (next x) xs

private theorem Chain.congr {f g : Nat → Option Nat} : ∀ {xs : List Nat} {s : Option Nat},
    Chain f s xs → (∀ x ∈ xs, g x = f x) → Chain g s xs
  | [], _, h, _ => h
  | x :: xs, _, h, hg => by
    refine ⟨h.1, ?_⟩
    rw [hg x (by simp)]
    exact Chain.congr h.2 fun y hy => hg y (by simp [hy])

/-- A chain after `b` has been put behind its last element. -/
private theorem Chain.concat {f g : Nat → Option Nat} {b : Nat} (hb : g b = none) :
    ∀ {xs : List Nat} {s : Option Nat}, Chain f s xs → xs.Nodup →
      (∀ x ∈ xs, xs.getLast? ≠ some x → g x = f x) →
      (∀ x, xs.getLast? = some x → g x = some b) → Chain g (s.or (some b)) (xs ++ [b])
  | [], _, h, _, _, _ => by
    obtain rfl : _ = none := h
    exact ⟨rfl, hb⟩
  | [x], _, h, _, _, hl => by
    obtain ⟨rfl, _⟩ := h
    exact ⟨rfl, hl x rfl, hb⟩
  | x :: y :: ys, _, h, hn, hg, hl => by
    obtain ⟨rfl, hc⟩ := h
    have hx : x ∉ y :: ys := (List.nodup_cons.1 hn).1
    have hxf : g x = f x := hg x (by simp) fun he => by
      rw [List.getLast?_cons_cons] at he
      exact hx (List.mem_of_getLast? he)
    have ih := Chain.concat hb hc (List.nodup_cons.1 hn).2
      (fun z hz hzl => hg z (List.mem_cons_of_mem _ hz) (by rwa [List.getLast?_cons_cons]))
      (fun z hz => hl z (by rwa [List.getLast?_cons_cons]))
    refine ⟨rfl, ?_⟩
    rw [hxf]
    have hy : f x = some y := hc.1
    rw [hy] at ih ⊢
    exact ih

private theorem siblingsFrom_none (c : Core) (n : Nat) : c.siblingsFrom none n = [] := by
  cases n <;> rfl

private theorem siblingsFrom_zero (c : Core) (s : Option Nat) : c.siblingsFrom s 0 = [] := by
  cases s <;> rfl

private theorem siblingsFrom_of_chain {c : Core} : ∀ {xs : List Nat} {s : Option Nat} {n : Nat},
    Chain (fun j => (c.linksAt j).next) s xs → xs.length ≤ n → c.siblingsFrom s n = xs
  | [], _, n, h, _ => by
    obtain rfl : _ = none := h
    exact siblingsFrom_none c n
  | _ :: _, _, 0, _, hn => absurd hn (by simp)
  | x :: xs, _, n + 1, h, hn => by
    obtain ⟨rfl, hc⟩ := h
    rw [Core.siblingsFrom, siblingsFrom_of_chain hc (by simpa using hn)]

private theorem chain_of_siblingsFrom {c : Core} : ∀ {n : Nat} {s : Option Nat},
    (n = 0 → s = none) →
      (∀ l, (c.siblingsFrom s n).getLast? = some l → (c.linksAt l).next = none) →
      Chain (fun j => (c.linksAt j).next) s (c.siblingsFrom s n)
  | 0, _, h0, _ => by
    obtain rfl := h0 rfl
    exact (rfl : (none : Option Nat) = none)
  | n + 1, none, _, _ => (rfl : (none : Option Nat) = none)
  | n + 1, some i, _, hl => by
    rw [Core.siblingsFrom] at hl ⊢
    refine ⟨rfl, chain_of_siblingsFrom ?_ ?_⟩
    · rintro rfl
      exact hl i (by rw [siblingsFrom_zero]; rfl)
    · intro l h
      exact hl l (by simp [List.getLast?_cons, h])

private theorem dropLast_concat_last (xs : List Nat) :
    (none :: xs.map some).dropLast ++ [xs.getLast?] = none :: xs.map some := by
  rcases List.eq_nil_or_concat xs with rfl | ⟨ys, y, rfl⟩
  · rfl
  · simp [List.dropLast_cons_of_ne_nil]

private theorem length_le_of_lt {xs : List Nat} {n : Nat} (hn : xs.Nodup)
    (hl : ∀ x ∈ xs, x < n) : xs.length ≤ n := by
  simpa using hn.length_le_of_subset (l₂ := List.range n) fun x hx => List.mem_range.2 (hl x hx)

/-! ## The links of a process slot -/

/-- What `Core.linked` says of a slot that holds the process `p`. -/
private structure LinkedAt (c : Core) (i : Nat) (p : ObjectRef) : Prop where
  nodup : (c.childrenAt i).Nodup
  owned : ∀ j ∈ c.childrenAt i, c.ownerAt .process j = some (.process p)
  previous : (c.childrenAt i).map (fun j => (c.linksAt j).previous) =
    (none :: (c.childrenAt i).map some).dropLast
  last : (c.childrenAt i).getLast? = (c.linksAt i).last
  ends : ∀ j, (c.linksAt i).last = some j → (c.linksAt j).next = none
  owner : ∀ o, c.ownerAt .process i = some (.process o) →
    o ≠ p ∧ c.objectAt .process o.slot.toNat = some o ∧ i ∈ c.childrenAt o.slot.toNat
  alone : (∀ o, c.ownerAt .process i ≠ some (.process o)) →
    (c.linksAt i).previous = none ∧ (c.linksAt i).next = none

private theorem linked_iff_of_live {c : Core} {i : Nat} {p : ObjectRef}
    (hp : c.objectAt .process i = some p) : c.linked i = true ↔ LinkedAt c i p := by
  unfold Core.linked
  simp only [hp, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
    refine ⟨h1, h2, h3, h4, fun j hj => by simpa [hj] using h5,
      fun o ho => by simpa [ho, and_assoc] using h6, fun hn => ?_⟩
    rcases ho : c.ownerAt .process i with _ | _ | o
    · simpa [ho] using h6
    · simpa [ho] using h6
    · exact absurd ho (hn o)
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, ?_⟩, ?_⟩
    · rcases hl : (c.linksAt i).last with _ | j
      · rfl
      · simpa using h5 j hl
    · rcases ho : c.ownerAt .process i with _ | _ | o
      · simpa using h7 (by simp [ho])
      · simpa using h7 (by simp [ho])
      · simpa [and_assoc] using h6 o ho

/-- The links of a slot without a process match when it has none, is not alive and has no
address space. -/
theorem linked_iff_of_free {c : Core} {i : Nat} (hi : c.objectAt .process i = none) :
    c.linked i = true ↔ c.linksAt i = .none ∧ c.alive.getD i false = false ∧
      c.spaces.getD i none = none := by
  unfold Core.linked
  simp only [hi, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none,
    and_assoc]

/-- The links of every process slot match, and there is one for each: `State.ChildrenLinked`
with the number of the links that `State.WellFormed` gives. -/
def Linked (c : Core) : Prop :=
  c.links.length = c.table.capacity .process ∧ ∀ i < c.links.length, c.linked i = true

namespace Linked

variable {c : Core} {i j : Nat} {p o : ObjectRef}

private theorem live (h : Linked c) (hp : c.objectAt .process i = some p) : LinkedAt c i p :=
  (linked_iff_of_live hp).1 (h.2 i (h.1 ▸ (slot_of_objectAt hp).2))

/-- A slot without a process has no links. -/
theorem linksAt_free (h : Linked c) (hi : c.objectAt .process i = none) :
    c.linksAt i = .none := by
  by_cases hl : i < c.links.length
  · exact ((linked_iff_of_free hi).1 (h.2 i hl)).1
  · simp [Core.linksAt, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hl)]

/-- A slot without a process has no children. -/
theorem childrenAt_free (h : Linked c) (hi : c.objectAt .process i = none) :
    c.childrenAt i = [] := by
  rw [Core.childrenAt, h.linksAt_free hi]
  exact siblingsFrom_none c _

/-- The process that owns another is live, in another slot, and has it as a child. -/
theorem owner (h : Linked c) (hj : c.ownerAt .process j = some (.process o)) :
    c.objectAt .process o.slot.toNat = some o ∧ o.slot.toNat ≠ j ∧
      j ∈ c.childrenAt o.slot.toNat := by
  obtain ⟨r, hr⟩ := objectAt_of_ownerAt hj
  obtain ⟨h1, h2, h3⟩ := (h.live hr).owner o hj
  refine ⟨h2, ?_, h3⟩
  rintro rfl
  exact h1 (Option.some.inj (h2.symm.trans hr))

/-- The children of a process by its links are the processes that it owns. -/
theorem mem_childrenAt (h : Linked c) (hp : c.objectAt .process i = some p) :
    j ∈ c.childrenAt i ↔ c.ownerAt .process j = some (.process p) := by
  refine ⟨(h.live hp).owned j, fun hj => ?_⟩
  have := (h.owner hj).2.2
  rwa [(slot_of_objectAt hp).1] at this

/-- A child is a live process with a live owner, the process of the slot. -/
theorem of_mem (h : Linked c) (hj : j ∈ c.childrenAt i) :
    ∃ p r, c.objectAt .process i = some p ∧ c.objectAt .process j = some r ∧
      c.ownerAt .process j = some (.process p) := by
  rcases hp : c.objectAt .process i with _ | p
  · simp [h.childrenAt_free hp] at hj
  · have ho := (h.mem_childrenAt hp).1 hj
    obtain ⟨r, hr⟩ := objectAt_of_ownerAt ho
    exact ⟨p, r, rfl, hr, ho⟩

/-- No process is its own child. -/
theorem not_mem_self (h : Linked c) : i ∉ c.childrenAt i := fun hi => by
  obtain ⟨p, _, hp, _, ho⟩ := h.of_mem hi
  exact (h.owner ho).2.1 (slot_of_objectAt hp).1

/-- Two different processes have no child in common. -/
theorem disjoint {i' : Nat} (h : Linked c) (hj : j ∈ c.childrenAt i)
    (hj' : j ∈ c.childrenAt i') : i = i' := by
  obtain ⟨p, _, hp, _, ho⟩ := h.of_mem hj
  obtain ⟨p', _, hp', _, ho'⟩ := h.of_mem hj'
  obtain rfl : p = p' := by simpa [ho] using ho'
  exact (slot_of_objectAt hp).1.symm.trans (slot_of_objectAt hp').1

/-- Each child is listed once. -/
theorem nodup (h : Linked c) (i : Nat) : (c.childrenAt i).Nodup := by
  rcases hp : c.objectAt .process i with _ | p
  · simp [h.childrenAt_free hp]
  · exact (h.live hp).nodup

/-- The last child of a process is the last of its children. -/
theorem getLast? (h : Linked c) (i : Nat) : (c.childrenAt i).getLast? = (c.linksAt i).last := by
  rcases hp : c.objectAt .process i with _ | p
  · rw [h.childrenAt_free hp, h.linksAt_free hp]; rfl
  · exact (h.live hp).last

/-- The last child of a process is one of its children. -/
theorem last_mem (h : Linked c) (hl : (c.linksAt i).last = some j) : j ∈ c.childrenAt i :=
  List.mem_of_getLast? ((h.getLast? i).trans hl)

/-- A process has at most as many children as there are process slots. -/
theorem length_le (h : Linked c) (i : Nat) :
    (c.childrenAt i).length ≤ c.table.capacity .process :=
  length_le_of_lt (h.nodup i) fun _ hj => by
    obtain ⟨_, _, _, hr, _⟩ := h.of_mem hj
    exact (slot_of_objectAt hr).2

private theorem chain (h : Linked c) (i : Nat) :
    Chain (fun j => (c.linksAt j).next) (c.linksAt i).first (c.childrenAt i) := by
  rcases hp : c.objectAt .process i with _ | p
  · rw [h.childrenAt_free hp, h.linksAt_free hp]
    exact (rfl : (none : Option Nat) = none)
  · have hi := (slot_of_objectAt hp).2
    exact chain_of_siblingsFrom (fun h0 => by omega) fun l hl =>
      (h.live hp).ends l ((h.live hp).last.symm.trans hl)

/-- The walk of the children of a process ends by itself: every bound that is at least
their number gives the same list. -/
theorem siblingsFrom_first {n : Nat} (h : Linked c) (hn : (c.childrenAt i).length ≤ n) :
    c.siblingsFrom (c.linksAt i).first n = c.childrenAt i :=
  siblingsFrom_of_chain (h.chain i) hn

end Linked

/-! ## A step that enters no process -/

private theorem childrenAt_congr {c c' : Core}
    (hc : c'.table.capacity .process = c.table.capacity .process) (hl : c'.links = c.links)
    (i : Nat) : c'.childrenAt i = c.childrenAt i := by
  have hx : ∀ j, c'.linksAt j = c.linksAt j := fun j => by rw [Core.linksAt, hl, Core.linksAt]
  have hs : ∀ n s, c'.siblingsFrom s n = c.siblingsFrom s n := by
    intro n
    induction n with
    | zero => intro s; cases s <;> rfl
    | succ n ih =>
      intro s
      cases s with
      | none => rfl
      | some j => rw [Core.siblingsFrom, Core.siblingsFrom, ih, hx]
  rw [Core.childrenAt, Core.childrenAt, hc, hx, hs]

/-- A step that keeps the processes, the links, the states and the address spaces keeps
the children of every process slot and whether its links match. -/
theorem SameObjects.linked {c c' : Core} (h : SameObjects c c') (hl : c'.links = c.links)
    (ha : c'.alive = c.alive) (hs : c'.spaces = c.spaces) (i : Nat) :
    c'.linked i = c.linked i ∧ c'.childrenAt i = c.childrenAt i := by
  have hk := childrenAt_congr h.capacity hl
  have hx : ∀ j, c'.linksAt j = c.linksAt j := fun j => by rw [Core.linksAt, hl, Core.linksAt]
  refine ⟨?_, hk i⟩
  unfold Core.linked
  simp only [fun i => (h.process i).1, fun i => (h.process i).2, hk, hx, ha, hs]

/-! ## The links after a commit -/

/-- `linkChild` keeps the number of the links. -/
theorem length_linkChild (c : Core) (a b : Nat) :
    (c.linkChild a b).links.length = c.links.length := by
  simp only [Core.linkChild]
  split <;> simp

/-- The links of each process slot after `linkChild`: those of the creator, of the child,
of the former last child of the creator, and of every other slot. -/
theorem linksAt_linkChild {c : Core} {a b : Nat} (ha : a < c.links.length)
    (hb : b < c.links.length)
    (hl : ∀ l, (c.linksAt a).last = some l → l < c.links.length ∧ l ≠ b) (x : Nat) :
    (c.linkChild a b).linksAt x =
      if x = a then { c.linksAt a with
        first := (c.linksAt a).first.or (some b), last := some b }
      else if x = b then ⟨none, none, (c.linksAt a).last, none⟩
      else if (c.linksAt a).last = some x then { c.linksAt x with next := some b }
      else c.linksAt x := by
  have hx : c.linksAt x = c.links[x]?.getD .none := List.getD_eq_getElem?_getD
  rw [show (c.linkChild a b).linksAt x = (c.linkChild a b).links[x]?.getD .none from
    List.getD_eq_getElem?_getD, hx]
  simp only [Core.linkChild]
  rcases ho : (c.linksAt a).last with _ | l
  · simp only [List.getElem?_set, List.length_set]
    grind
  · obtain ⟨hl1, hl2⟩ := hl l ho
    simp only [List.getElem?_set, List.length_set, List.getElem?_modify, List.length_modify]
    grind

/-! ## The links after a new process -/

namespace Entered

variable {c c' : Core} {p t : ObjectRef} {o : Owner}

/-- The matching of a slot that holds no process, whose links are none after the step. -/
private theorem linked_free (h : Entered c c' p t o) (hc : Linked c) {i : Nat}
    (hl : i < c.links.length) (hi : c'.objectAt .process i = none) (hx : c'.linksAt i = .none) :
    c'.linked i = true := by
  have hip : i ≠ p.slot.toNat := by
    rintro rfl
    simp [h.process.new] at hi
  obtain ⟨_, ha, hs⟩ :=
    (linked_iff_of_free ((h.process.kept i hip).1.symm.trans hi)).1 (hc.2 i hl)
  obtain ⟨a, he⟩ := h.spaces
  exact (linked_iff_of_free hi).2 ⟨hx, by rw [h.alive, getD_set_ne hip, ha],
    by rw [he, getD_set_ne hip, hs]⟩

/-- **The links after the boot.** A new process of the kernel domain without links, in a
state that held no process: every slot matches, and none has a child. -/
theorem linked_root (h : Entered c c' p t .kernel) (hc : Linked c)
    (hn : ∀ i, c.objectAt .process i = none)
    (hl : c'.links = c.links.set p.slot.toNat .none) :
    Linked c' ∧ ∀ i, c'.childrenAt i = [] := by
  have hx : ∀ i, c'.linksAt i = .none := fun i => by
    have := hc.linksAt_free (hn i)
    simp only [Core.linksAt, List.getD_eq_getElem?_getD, hl, List.getElem?_set] at this ⊢
    grind
  have hk : ∀ i, c'.childrenAt i = [] := fun i => by
    rw [Core.childrenAt, hx]
    exact siblingsFrom_none c' _
  refine ⟨⟨by simp [hl, hc.1, h.capacity], fun i hi => ?_⟩, hk⟩
  by_cases hip : i = p.slot.toNat
  · subst hip
    refine (linked_iff_of_live h.process.new).2 ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [hk, hx, Links.none, h.process.owner]
  · exact h.linked_free hc (by simpa [hl] using hi) ((h.process.kept i hip).1.trans (hn i)) (hx i)

/-- **The links after a commit.** A new process of the live process `r`, linked by
`linkChild`: every slot matches, the new process is the last child of `r`, and the
children of every other slot stay. -/
theorem linked_child {r : ObjectRef} (h : Entered c c' p t (.process r)) (hc : Linked c)
    (hr : c.objectAt .process r.slot.toNat = some r)
    (hl : c'.links = (c.linkChild r.slot.toNat p.slot.toNat).links) :
    Linked c' ∧ ∀ i, c'.childrenAt i =
      c.childrenAt i ++ if i = r.slot.toNat then [p.slot.toNat] else [] := by
  have hcap : c'.table.capacity .process = c.links.length := (h.capacity _).trans hc.1.symm
  have hlen : c'.links.length = c.links.length := by rw [hl, length_linkChild]
  have ha : r.slot.toNat < c.links.length := hc.1 ▸ (slot_of_objectAt hr).2
  have hb : p.slot.toNat < c.links.length := hcap ▸ (slot_of_objectAt h.process.new).2
  obtain ⟨hfree, hnew, hown, hkept⟩ := h.process
  have hlive := fun i x => h.process.live (i := i) (x := x)
  obtain ⟨hab, hrp, hr', -⟩ := hlive _ _ hr
  generalize hae : r.slot.toNat = a at *
  generalize p.slot.toNat = b at *
  -- A child is a live process, so it is not the new one.
  have hmem : ∀ {i j}, j ∈ c.childrenAt i → j ≠ b ∧ j < c.links.length := fun hj => by
    obtain ⟨_, _, _, hj, _⟩ := hc.of_mem hj
    exact ⟨(hlive _ _ hj).1, hc.1 ▸ (slot_of_objectAt hj).2⟩
  -- The links of every slot: the first child, the last, the previous and the next sibling.
  have hx : ∀ x, c'.linksAt x = _ := fun x =>
    (show c'.linksAt x = (c.linkChild a b).linksAt x by rw [Core.linksAt, hl, Core.linksAt]).trans
      (linksAt_linkChild ha hb
        (fun l hl => ⟨(hmem (hc.last_mem hl)).2, (hmem (hc.last_mem hl)).1⟩) x)
  have hxa : c'.linksAt a = { c.linksAt a with
      first := (c.linksAt a).first.or (some b), last := some b } := by simp [hx]
  have hxb : c'.linksAt b = ⟨none, none, (c.linksAt a).last, none⟩ := by simp [hx, Ne.symm hab]
  have hends : ∀ x, x ≠ a → x ≠ b → (c'.linksAt x).first = (c.linksAt x).first ∧
      (c'.linksAt x).last = (c.linksAt x).last := by grind
  have hprev : ∀ x, x ≠ b → (c'.linksAt x).previous = (c.linksAt x).previous := by grind
  have hnext : ∀ x, x ≠ b → (c.linksAt a).last ≠ some x →
      (c'.linksAt x).next = (c.linksAt x).next := by grind
  -- The children of every slot.
  have hnd : (c.childrenAt a ++ [b]).Nodup := List.nodup_append.2
    ⟨hc.nodup a, by simp, fun x hm y hy => List.mem_singleton.1 hy ▸ (hmem hm).1⟩
  have hka : c'.childrenAt a = c.childrenAt a ++ [b] := by
    refine siblingsFrom_of_chain ?_ (length_le_of_lt hnd fun x hm => ?_)
    · rw [hxa]
      refine Chain.concat (by simp [hxb]) (hc.chain a) (hc.nodup a)
        (fun x hm hne => hnext x (hmem hm).1 (hc.getLast? a ▸ hne)) fun x hm => ?_
      have hm' := List.mem_of_getLast? hm
      have hxa' : x ≠ a := fun he => hc.not_mem_self (he ▸ hm')
      simp [hx, hxa', (hmem hm').1, (hc.getLast? a).symm.trans hm]
    · rw [hcap]
      rcases List.mem_append.1 hm with hm | hm
      · exact (hmem hm).2
      · exact List.mem_singleton.1 hm ▸ hb
  have hko : ∀ i, i ≠ a → c'.childrenAt i = c.childrenAt i := fun i hi => by
    by_cases hib : i = b
    · rw [hib, hc.childrenAt_free hfree, Core.childrenAt, hxb]
      exact siblingsFrom_none c' _
    · refine siblingsFrom_of_chain ?_ ((h.capacity _).symm ▸ hc.length_le i)
      rw [(hends i hi hib).1]
      exact (hc.chain i).congr fun x hm => hnext x (hmem hm).1 fun he =>
        hi (hc.disjoint hm (hc.last_mem he))
  have hk : ∀ i, c'.childrenAt i = c.childrenAt i ++ if i = a then [b] else [] := fun i => by
    by_cases hi : i = a
    · simpa [hi] using hka
    · simpa [hi] using hko i hi
  refine ⟨⟨hlen.trans hcap.symm, fun i hi => ?_⟩, hk⟩
  rw [hlen] at hi
  by_cases hib : i = b
  · -- The new process.
    subst hib
    have h0 : c'.childrenAt i = [] := by rw [hko i (Ne.symm hab), hc.childrenAt_free hfree]
    refine (linked_iff_of_live hnew).2 ⟨by simp [h0], by simp [h0], by simp [h0],
      by simp [h0, hxb], by simp [hxb], fun o ho => ?_, fun hn => absurd hown (hn r)⟩
    obtain rfl : r = o := by simpa [hown] using ho
    exact ⟨hrp, by rw [hae, hr'], by simp [hae, hka]⟩
  rcases hq : c.objectAt .process i with _ | q
  · -- A slot that stays free.
    have hia : i ≠ a := by rintro rfl; simp [hr] at hq
    have hil : (c.linksAt a).last ≠ some i := fun he => by
      obtain ⟨_, _, _, hj, _⟩ := hc.of_mem (hc.last_mem he)
      simp [hj] at hq
    exact h.linked_free hc hi ((hkept i hib).1.trans hq) (by
      simp [hx, hia, hib, hil, hc.linksAt_free hq])
  -- A process that was live before.
  obtain ⟨_, _, hq', ho'⟩ := hlive _ _ hq
  have L := hc.live hq
  have howned : ∀ x ∈ c.childrenAt i, c'.ownerAt .process x = some (.process q) := fun x hm =>
    (hkept x (hmem hm).1).2.trans (L.owned x hm)
  have hm : (c.childrenAt i).map (fun j => (c'.linksAt j).previous) =
      (none :: (c.childrenAt i).map some).dropLast :=
    (List.map_congr_left fun x hm => hprev x (hmem hm).1).trans L.previous
  have howner : ∀ o, c'.ownerAt .process i = some (.process o) →
      o ≠ q ∧ c'.objectAt .process o.slot.toNat = some o ∧
        i ∈ c'.childrenAt o.slot.toNat := fun o ho => by
    obtain ⟨h1, h2, h3⟩ := L.owner o (ho'.symm.trans ho)
    exact ⟨h1, (hlive _ _ h2).2.2.1, by rw [hk]; exact List.mem_append_left _ h3⟩
  have halone : (∀ o, c'.ownerAt .process i ≠ some (.process o)) →
      (c'.linksAt i).previous = none ∧ (c'.linksAt i).next = none := by
    intro hn
    rw [ho'] at hn
    rw [hprev i hib, hnext i hib fun he => hn r ((hc.mem_childrenAt hr).1 (hc.last_mem he))]
    exact L.alone hn
  by_cases hia : i = a
  · subst hia
    obtain rfl : q = r := Option.some.inj (hq.symm.trans hr)
    refine (linked_iff_of_live hq').2 ⟨hka ▸ hnd, fun x hx => ?_, ?_, by simp [hka, hxa],
      by simp [hxa, hxb], howner, halone⟩
    · rcases List.mem_append.1 (hka ▸ hx) with hx | hx
      · exact howned x hx
      · rw [List.mem_singleton.1 hx, hown]
    · rw [hka, List.map_append, hm, List.map_append, List.map_singleton, List.map_singleton,
        ← List.cons_append, List.dropLast_concat, hxb, ← L.last, dropLast_concat_last]
  · rw [← hko i hia] at howned hm
    refine (linked_iff_of_live hq').2 ⟨hko i hia ▸ L.nodup, howned, hm,
      by rw [hko i hia, (hends i hia hib).2, L.last], fun x hx => ?_, howner, halone⟩
    rw [(hends i hia hib).2] at hx
    rw [hnext x (hmem (hc.last_mem hx)).1 fun he =>
      hia (hc.disjoint (hc.last_mem hx) (hc.last_mem he))]
    exact L.ends x hx

end Entered

end Krepi.Proofs.Creation.LinkLemmas
