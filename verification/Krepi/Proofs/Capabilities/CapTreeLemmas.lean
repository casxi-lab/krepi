module

public import Krepi.SpecProperties.Capabilities.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Capabilities.CapTableLemmas
import Krepi.Proofs.Capabilities.CapChainLemmas
import Krepi.Proofs.Capabilities.CapLinkLemmas

/-!
# Capabilities: the derivation tree

Facts of the derivation tree that the invariants give:

- the check of the links of a cell as propositions (`LinkFacts`,
  `linkOk_iff`) and of its children (`childrenOk_iff`);
- paths: the live references of the path of an entry after its `k`-th live
  one are those of the path of the entry that it names (`pathOk_filter`),
  so the live references of a path are its nearest live ancestor followed by
  those of the path of that ancestor (`path_nearest`), one more than those
  of the ancestor (`depth_nearest`); a path that starts with a live entry
  followed by the live references of its path matches (`pathOk_cons`);
- sibling chains: the siblings after an entry have its nearest live
  ancestor (`nearest_of_mem_chainFrom`), the children of an entry have it as
  their nearest live ancestor (`nearest_of_mem_children`), and a chain
  that ends at an entry whose next sibling becomes a new last entry grows by
  that entry (`chainFrom_extend`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Capabilities.CapTreeLemmas

open Krepi.Spec.Capabilities
open Krepi.Proofs.Capabilities.CapTableLemmas Krepi.Proofs.Capabilities.CapChainLemmas
open Krepi.Proofs.Capabilities.CapLinkLemmas

/-! ## The checks of a cell as propositions -/

/-- The conjuncts of `State.linkOk` of a cell, as propositions. -/
structure LinkFacts (s : State) (c : Cell) : Prop where
  prevLive : c.entry.previous.isNone = true ∨ s.live c.entry.previous = true
  nextLive : c.entry.next.isNone = true ∨ s.live c.entry.next = true
  firstLive : c.entry.firstChild.isNone = true ∨ s.live c.entry.firstChild = true
  lastLive : c.entry.lastChild.isNone = true ∨ s.live c.entry.lastChild = true
  prev : s.live c.entry.previous = false ∨ (s.entryOf c.entry.previous).next = c.ref
  next : s.live c.entry.next = false ∨
    ((s.entryOf c.entry.next).previous = c.ref ∧
      s.nearest (s.entryOf c.entry.next).path = s.nearest c.entry.path)
  ends : c.entry.firstChild.isNone = c.entry.lastChild.isNone
  first : s.live c.entry.firstChild = false ∨
    ((s.entryOf c.entry.firstChild).previous.isNone = true ∧
      s.nearest (s.entryOf c.entry.firstChild).path = c.ref)
  last : s.live c.entry.lastChild = false ∨
    ((s.entryOf c.entry.lastChild).next.isNone = true ∧
      s.nearest (s.entryOf c.entry.lastChild).path = c.ref)
  head : (c.entry.previous.isNone = false ∨ (s.nearest c.entry.path).isNone = true) ∨
    (s.entryOf (s.nearest c.entry.path)).firstChild = c.ref
  tail : (c.entry.next.isNone = false ∨ (s.nearest c.entry.path).isNone = true) ∨
    (s.entryOf (s.nearest c.entry.path)).lastChild = c.ref
  acyclic : (s.chainFrom c.entry.next s.filledCount).contains c.ref = false

theorem linkOk_iff {s : State} {c : Cell} : s.linkOk c = true ↔ LinkFacts s c := by
  unfold State.linkOk
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', beq_iff_eq, State.liveOrNone]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨a1, a2, a3, a4⟩, b⟩, c'⟩, d⟩, e⟩, f⟩, g⟩, h⟩, i⟩
    exact ⟨a1, a2, a3, a4, b, c', d, e, f, g, h, i⟩
  · intro h
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨h.prevLive, h.nextLive, h.firstLive, h.lastLive⟩, h.prev⟩, h.next⟩, h.ends⟩,
      h.first⟩, h.last⟩, h.head⟩, h.tail⟩, h.acyclic⟩

theorem childrenOk_iff {s : State} {c : Cell} :
    s.childrenOk c = true ↔
      (s.children c.ref).length = (s.childrenOf c.ref).length ∧
        (∀ x ∈ s.children c.ref, x ∈ s.childrenOf c.ref) ∧
        (s.children c.ref).getLast?.getD .none = (s.entryOf c.ref).lastChild := by
  unfold State.childrenOk
  simp [List.all_eq_true, and_assoc]

/-! ## Paths -/

theorem filter_drop_index {α : Type} (p : α → Bool) :
    ∀ (l : List α) (k : Nat) (hk : k < (l.filter p).length),
      ∃ m, l[m]? = some (l.filter p)[k] ∧ (l.drop (m + 1)).filter p = (l.filter p).drop (k + 1)
  | [], k, hk => by simp at hk
  | a :: l, k, hk => by
    by_cases ha : p a = true
    · have hf : (a :: l).filter p = a :: l.filter p := List.filter_cons_of_pos ha
      cases k with
      | zero => exact ⟨0, by simp [hf], by simp [hf]⟩
      | succ k =>
        have hk' : k < (l.filter p).length := by rw [hf] at hk; simpa using hk
        obtain ⟨m, hm, hd⟩ := filter_drop_index p l k hk'
        refine ⟨m + 1, ?_, ?_⟩
        · simp only [List.getElem?_cons_succ, hm, hf, List.getElem_cons_succ]
        · simp only [List.drop_succ_cons, hd, hf]
    · have hf : (a :: l).filter p = l.filter p := List.filter_cons_of_neg ha
      have hk' : k < (l.filter p).length := by rw [hf] at hk; exact hk
      obtain ⟨m, hm, hd⟩ := filter_drop_index p l k hk'
      refine ⟨m + 1, ?_, ?_⟩
      · simp only [List.getElem?_cons_succ, hm, hf]
      · simp only [List.drop_succ_cons, hd, hf]

/-- After the `k`-th live reference of a matching path, the live references are
those of the path of the entry that it names. -/
theorem pathOk_filter {s : State} {e : Entry} (h : s.pathOk e = true) (k : Nat)
    (hk : k < (e.path.filter s.live).length) :
    (e.path.filter s.live).drop (k + 1) =
      (s.entryOf (e.path.filter s.live)[k]).path.filter s.live := by
  obtain ⟨m, hm, hd⟩ := filter_drop_index s.live e.path k hk
  have hq : s.live (e.path.filter s.live)[k] = true :=
    (List.mem_filter.1 (List.getElem_mem hk)).2
  unfold State.pathOk at h
  rw [List.all_eq_true] at h
  have := h ((e.path.filter s.live)[k], m) (List.mem_zipIdx_iff_getElem?.2 hm)
  simp only [hq, Bool.not_true, Bool.false_or, beq_iff_eq] at this
  rw [← hd, this]

theorem nearest_eq_head (s : State) (l : List EntryRef) :
    s.nearest l = ((l.filter s.live).head?).getD .none := by
  rw [State.nearest, List.head?_filter]

/-- The live references of a matching path with a live ancestor: the nearest
one, then those of its path. -/
theorem path_nearest {s : State} {e : Entry} (h : s.pathOk e = true)
    (ha : s.nearest e.path ≠ .none) :
    e.path.filter s.live = s.nearest e.path :: (s.entryOf (s.nearest e.path)).path.filter s.live := by
  rw [nearest_eq_head] at ha ⊢
  cases hl : e.path.filter s.live with
  | nil => rw [hl] at ha; exact absurd rfl ha
  | cons a l =>
    have := pathOk_filter h 0 (by rw [hl]; simp)
    simp only [hl, List.drop_succ_cons, List.drop_zero, List.getElem_cons_zero] at this
    simp only [List.head?_cons, Option.getD_some]
    rw [this]

/-- The depth of the live references: a live ancestor has one fewer. -/
theorem depth_nearest {s : State} {e : Entry} (h : s.pathOk e = true)
    (ha : s.nearest e.path ≠ .none) :
    ((s.entryOf (s.nearest e.path)).path.filter s.live).length + 1 =
      (e.path.filter s.live).length := by
  rw [path_nearest h ha]; rfl

/-- A path that starts with a live entry and continues with the live
references of its matching path matches. -/
theorem pathOk_cons {s : State} {e : Entry} {P : EntryRef}
    (hpe : s.pathOk (s.entryOf P) = true)
    (he : e.path = P :: (s.entryOf P).path.filter s.live) : s.pathOk e = true := by
  have hL : ((s.entryOf P).path.filter s.live).filter s.live = (s.entryOf P).path.filter s.live := by
    rw [List.filter_filter]; simp
  unfold State.pathOk
  rw [List.all_eq_true]
  rintro ⟨q, k⟩ hqk
  rw [List.mem_zipIdx_iff_getElem?, he] at hqk
  simp only at hqk
  rw [he]
  cases k with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hqk
    subst hqk
    simp [hL]
  | succ k =>
    simp only [List.getElem?_cons_succ] at hqk
    obtain ⟨hk, hq⟩ := List.getElem?_eq_some_iff.1 hqk
    subst hq
    have h1 := pathOk_filter hpe k hk
    simp [List.drop_succ_cons, h1]

/-! ## Sibling chains -/

theorem live_of_mem_chainFrom_head {s : State} {q y : EntryRef} {n : Nat}
    (h : y ∈ s.chainFrom q n) : s.live q = true := by
  cases hq : s.live q
  · rw [chainFrom_of_not_live hq] at h; simp at h
  · rfl

theorem linkFacts_of_live {s : State} (hl : s.LinksMatch) {x : EntryRef} (hx : s.live x = true) :
    ∃ c ∈ s.cells, c.entry.filled = true ∧ c.ref = x ∧ c.entry = s.entryOf x ∧ LinkFacts s c := by
  obtain ⟨e, -, hf, hc, href, he⟩ := live_cell hx
  exact ⟨_, hc, hf, href, he.symm, linkOk_iff.1 (hl _ hc hf)⟩

/-- The siblings after an entry share its nearest live ancestor. -/
theorem nearest_of_mem_chainFrom {s : State} (hl : s.LinksMatch) {x y : EntryRef} {n : Nat}
    (h : y ∈ s.chainFrom x n) : s.nearest (s.entryOf y).path = s.nearest (s.entryOf x).path := by
  induction n generalizing x with
  | zero => simp [State.chainFrom] at h
  | succ n ih =>
    by_cases hx : s.live x = true
    · rw [chainFrom_of_live hx, List.mem_cons] at h
      rcases h with rfl | h
      · rfl
      · rw [ih h]
        have hn : s.live (s.entryOf x).next = true := live_of_mem_chainFrom_head h
        obtain ⟨c, -, -, href, hce, hlf⟩ := linkFacts_of_live hl hx
        rcases hlf.next with h' | h'
        · rw [← hce] at hn; rw [hn] at h'; cases h'
        · rw [← hce]; exact h'.2
    · rw [chainFrom_of_not_live (Bool.eq_false_iff.2 hx)] at h; simp at h

/-- The children of an entry have it as their nearest live ancestor. -/
theorem nearest_of_mem_children {s : State} (hl : s.LinksMatch) {x y : EntryRef}
    (hx : s.live x = true) (h : y ∈ s.children x) : s.nearest (s.entryOf y).path = x := by
  unfold State.children at h
  rw [nearest_of_mem_chainFrom hl h]
  have hf : s.live (s.entryOf x).firstChild = true := live_of_mem_chainFrom_head h
  obtain ⟨c, -, -, href, hce, hlf⟩ := linkFacts_of_live hl hx
  rcases hlf.first with h' | h'
  · rw [← hce] at hf; rw [hf] at h'; cases h'
  · rw [← hce, ← href]; exact h'.2

/-- A chain from a reference other than `R` on a state `t` that links the last
entry `prev` of the chains of `s` to the new last entry `R`: the chain of `s`,
and `R` after it when it passes `prev`. The chain of `s` has ended within the
bound. -/
theorem chainFrom_extend {s t : State} {R prev : EntryRef}
    (hlive : ∀ x, x ≠ R → t.live x = s.live x) (hR : t.live R = true)
    (hRnext : t.live (t.entryOf R).next = false)
    (hnext : ∀ x, s.live x = true → x ≠ prev → (t.entryOf x).next = (s.entryOf x).next)
    (hnR : ∀ x, s.live x = true → (s.entryOf x).next ≠ R)
    (hpn : s.live prev = true → s.live (s.entryOf prev).next = false)
    (hpt : s.live prev = true → (t.entryOf prev).next = R) :
    ∀ n x, x ≠ R → s.chainFrom x (n + 1) = s.chainFrom x n →
      t.chainFrom x (n + 1) = s.chainFrom x n ++ if prev ∈ s.chainFrom x n then [R] else [] := by
  intro n
  induction n with
  | zero =>
    intro x hx hend
    have : s.live x = false := by
      cases hq : s.live x
      · rfl
      · rw [chainFrom_of_live hq] at hend; simp [State.chainFrom] at hend
    rw [chainFrom_of_not_live (by rw [hlive x hx]; exact this)]
    simp [State.chainFrom]
  | succ n ih =>
    intro x hx hend
    by_cases hl : s.live x = true
    · have hlt : t.live x = true := by rw [hlive x hx]; exact hl
      rw [chainFrom_of_live hl, chainFrom_of_live hl, List.cons.injEq] at hend
      rw [chainFrom_of_live hlt, chainFrom_of_live hl]
      by_cases hxp : x = prev
      · subst hxp
        rw [hpt hl, chainFrom_of_live hR, chainFrom_of_not_live hRnext,
          chainFrom_of_not_live (hpn hl)]
        simp
      · rw [hnext x hl hxp, ih _ (hnR x hl) hend.2]
        simp [List.mem_cons, Ne.symm hxp]
    · have hlf := Bool.eq_false_iff.2 hl
      rw [chainFrom_of_not_live (by rw [hlive x hx]; exact hlf), chainFrom_of_not_live hlf]
      simp

end Krepi.Proofs.Capabilities.CapTreeLemmas
