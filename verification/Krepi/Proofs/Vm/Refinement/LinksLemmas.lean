module

public import Krepi.Statements.Vm.Representation
import Mathlib.Util.CountHeartbeats

/-!
# VM: numbers that are linked in both directions

`Linked` of the representation is an equation for the first number and two equations of lists. The
rows of a region table and the frames of a chain change at one place, so the proofs of both use
segments: `Seg` is a part of a walk between the number before it and the number after it.
`linked_splice` replaces a part of a walk by another one, when its two ends are turned to the new
part.
-/

@[expose] public section

open Krepi.Statements.Vm (Linked)

namespace Krepi.Proofs.Vm.Refinement.RowsLemmas

variable {no first first' p q : Nat} {next previous next' previous' : Nat → Nat}

/-- `l` is linked in both directions between `p` before it and `q` after it. -/
def Seg (next previous : Nat → Nat) : Nat → List Nat → Nat → Prop
  | _, [], _ => True
  | p, x :: t, q => previous x = p ∧ next x = t.headD q ∧ Seg next previous x t q

/-! ## Ends of lists -/

theorem head_append (a b : List Nat) (q : Nat) :
    (a ++ b).headD q = a.headD (b.headD q) := by cases a <;> rfl

theorem last_cons (x : Nat) (t : List Nat) (p : Nat) :
    (x :: t).getLastD p = t.getLastD x := by cases t <;> rfl

theorem last_append : ∀ (a b : List Nat) (p : Nat),
    (a ++ b).getLastD p = b.getLastD (a.getLastD p)
  | [], _, _ => rfl
  | x :: t, b, p => by rw [List.cons_append, last_cons, last_cons, last_append t b x]

private theorem last_mem : ∀ (x : Nat) (t : List Nat) (p : Nat), (x :: t).getLastD p ∈ x :: t
  | _, [], _ => .head _
  | x, y :: t, p => by rw [last_cons]; exact .tail _ (last_mem y t x)

theorem last_cases (a : List Nat) (p : Nat) : a.getLastD p = p ∨ a.getLastD p ∈ a := by
  cases a with
  | nil => exact .inl rfl
  | cons x t => exact .inr (last_mem x t p)

theorem head_cases (b : List Nat) (q : Nat) : b.headD q = q ∨ b.headD q ∈ b := by
  cases b with
  | nil => exact .inl rfl
  | cons x t => exact .inr (.head _)

/-! ## Segments -/

private theorem maps_iff : ∀ (l : List Nat) (p : Nat),
    (l.map next = (l ++ [q]).tail ∧ l.map previous = (p :: l).dropLast) ↔
      Seg next previous p l q
  | [], _ => ⟨fun _ => trivial, fun _ => ⟨rfl, rfl⟩⟩
  | x :: t, p => by
    have e : (next x :: t.map next = t ++ [q]) ↔
        (next x = t.headD q ∧ t.map next = (t ++ [q]).tail) := by
      cases t <;> simp
    change (next x :: t.map next = t ++ [q] ∧
      previous x :: t.map previous = p :: (x :: t).dropLast) ↔
        previous x = p ∧ next x = t.headD q ∧ Seg next previous x t q
    rw [e, List.cons.injEq, ← maps_iff t x]
    exact ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨h3, h1, h2, h4⟩, fun ⟨h3, h1, h2, h4⟩ => ⟨⟨h1, h2⟩, h3, h4⟩⟩

/-- A walk is a segment between `no` and `no` from its first number. -/
theorem linked_iff {l : List Nat} : Linked no first next previous l ↔
    first = l.headD no ∧ Seg next previous no l no :=
  and_congr_right fun _ => maps_iff l no

theorem seg_append {b : List Nat} : ∀ {a : List Nat} {p : Nat}, Seg next previous p (a ++ b) q ↔
    Seg next previous p a (b.headD q) ∧ Seg next previous (a.getLastD p) b q
  | [], p => (and_iff_right (a := Seg next previous p [] (b.headD q)) trivial).symm
  | x :: t, p => by
    change (previous x = p ∧ next x = (t ++ b).headD q ∧ Seg next previous x (t ++ b) q) ↔
      (previous x = p ∧ next x = t.headD (b.headD q) ∧ Seg next previous x t (b.headD q)) ∧
        Seg next previous ((x :: t).getLastD p) b q
    rw [seg_append (a := t), head_append, last_cons]
    simp only [and_assoc]

/-- The links of a number of a segment. -/
theorem seg_mem {a b : List Nat} {x : Nat} (h : Seg next previous p (a ++ x :: b) q) :
    previous x = a.getLastD p ∧ next x = b.headD q := by
  obtain ⟨-, h1, h2, -⟩ := seg_append.mp h
  exact ⟨h1, h2⟩

theorem seg_congr : ∀ {l : List Nat} {p : Nat}, Seg next previous p l q →
    (∀ x ∈ l, next' x = next x ∧ previous' x = previous x) → Seg next' previous' p l q
  | [], _, _, _ => trivial
  | x :: _, _, ⟨h1, h2, h3⟩, k => ⟨(k x (.head _)).2.trans h1, (k x (.head _)).1.trans h2,
      seg_congr h3 fun y hy => k y (.tail _ hy)⟩

/-- The end of a segment turned to `q'`. -/
private theorem seg_end {q' : Nat} : ∀ {a : List Nat} {p : Nat}, Seg next previous p a q →
    a.Nodup → (∀ x ∈ a, next' x = if x = a.getLastD p then q' else next x) →
    (∀ x ∈ a, previous' x = previous x) → Seg next' previous' p a q'
  | [], _, _, _, _, _ => trivial
  | x :: t, p, ⟨h1, h2, h3⟩, nd, kn, kp => by
    obtain ⟨hx, nd⟩ := List.nodup_cons.mp nd
    rw [last_cons] at kn
    refine ⟨(kp x (.head _)).trans h1, (kn x (.head _)).trans ?_,
      seg_end h3 nd (fun y hy => kn y (.tail _ hy)) fun y hy => kp y (.tail _ hy)⟩
    cases t with
    | nil => exact ite_eq_left rfl
    | cons y t =>
      exact (ite_eq_right fun o => hx (by rw [o]; exact last_mem y t x)).trans h2

/-- The start of a segment turned to `p'`. -/
private theorem seg_start {p' : Nat} {b : List Nat} (h : Seg next previous p b q) (nd : b.Nodup)
    (kn : ∀ x ∈ b, next' x = next x)
    (kp : ∀ x ∈ b, previous' x = if x = b.headD no then p' else previous x) :
    Seg next' previous' p' b q := by
  cases b with
  | nil => trivial
  | cons x t =>
    obtain ⟨-, h2, h3⟩ := h
    refine ⟨(kp x (.head _)).trans (ite_eq_left rfl), (kn x (.head _)).trans h2,
      seg_congr h3 fun y hy => ⟨kn y (.tail _ hy), (kp y (.tail _ hy)).trans
        (ite_eq_right fun o => ?_)⟩⟩
    have o : y = x := o
    exact (List.nodup_cons.mp nd).1 (by rw [← o]; exact hy)

/-- The numbers between `a` and `b` replaced: `m'` for `m`, and the two ends turned to it. -/
theorem linked_splice {a m m' b : List Nat} (h : Linked no first next previous (a ++ m ++ b))
    (nd : (a ++ b).Nodup) (h0 : no ∉ a ++ b)
    (hm : Seg next' previous' (a.getLastD no) m' (b.headD no))
    (hf : first' = if a.getLastD no = no then (m' ++ b).headD no else first)
    (kn : ∀ x ∈ a ++ b, next' x = if x = a.getLastD no then (m' ++ b).headD no else next x)
    (kp : ∀ x ∈ a ++ b, previous' x =
      if x = b.headD no then (a ++ m').getLastD no else previous x) :
    Linked no first' next' previous' (a ++ m' ++ b) := by
  obtain ⟨e, hs⟩ := linked_iff.mp h
  obtain ⟨ha, hb⟩ := seg_append.mp hs
  obtain ⟨ha, -⟩ := seg_append.mp ha
  obtain ⟨na, nb, nab⟩ := List.nodup_append.mp nd
  have la : ∀ x ∈ b, x ≠ a.getLastD no := fun x hx o => by
    rcases last_cases a no with z | z
    · exact h0 (List.mem_append_right _ (by rw [← o.trans z]; exact hx))
    · exact nab _ z x hx o.symm
  have fb : ∀ x ∈ a, x ≠ b.headD no := fun x hx o => by
    rcases head_cases b no with z | z
    · exact h0 (List.mem_append_left _ (by rw [← o.trans z]; exact hx))
    · exact nab x hx _ z o
  refine linked_iff.mpr ⟨?_, seg_append.mpr ⟨seg_append.mpr ⟨?_, hm⟩, ?_⟩⟩
  · rw [hf, e]
    cases a with
    | nil => exact ite_eq_left rfl
    | cons x t =>
      exact ite_eq_right fun o => h0 (List.mem_append_left _ (by
        have k := last_mem x t no
        rw [o] at k
        exact k))
  · rw [← head_append]
    exact seg_end ha na (fun x hx => kn x (List.mem_append_left _ hx)) fun x hx =>
      (kp x (List.mem_append_left _ hx)).trans (ite_eq_right (fb x hx))
  · exact seg_start hb nb (fun x hx => (kn x (List.mem_append_right _ hx)).trans
      (ite_eq_right (la x hx))) fun x hx => kp x (List.mem_append_right _ hx)

end Krepi.Proofs.Vm.Refinement.RowsLemmas
