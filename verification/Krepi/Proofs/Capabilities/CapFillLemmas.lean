module

public import Krepi.SpecProperties.Capabilities.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Capabilities.CapTableLemmas
import Krepi.Proofs.Capabilities.CapFrameLemmas
import Krepi.Proofs.Capabilities.CapChainLemmas
import Krepi.Proofs.Capabilities.CapLinkLemmas

/-!
# Capabilities: filling an empty slot of a table

The first write of `State.place`: `setEntry` of a filled entry `e` whose
reference is `R` into a slot that holds no filled entry and whose earlier
references are all below `R` (`Fill`). On the state after it:

- a reference is live exactly when it was live or is `R` (`Fill.live_iff`),
  the entries that the live references named are unchanged
  (`Fill.entryOf_of_live`), every fresh reference stays fresh
  (`Fill.fresh`) and none is `R` (`Fill.fresh_ne`), so on a state where the
  references are fresh no filled entry holds `R` (`Fill.refs_ne`);
- the filled entries count one more (`Fill.filledCount`, `Fill.filledIn`),
  and the chains from every reference but `R` are the same
  (`Fill.chainFrom`);
- for a root entry (`RootEntry`: no moving, link, path or mark) and not a
  reservation for a move, the seven invariants that read the tables alone
  hold after it when they held before (`Fill.rootRefsFresh`,
  `Fill.rootLinksMatch`, `Fill.rootChildrenListed`, `Fill.rootPathsMatch`,
  `Fill.rootAttenuated`, `Fill.rootMarksShaped`, `Fill.rootMovesMatch`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Capabilities.CapFillLemmas

open Krepi.Spec.Capabilities
open Krepi.Proofs.Capabilities.CapTableLemmas Krepi.Proofs.Capabilities.CapFrameLemmas
open Krepi.Proofs.Capabilities.CapChainLemmas Krepi.Proofs.Capabilities.CapLinkLemmas

/-- The order of a reference against the generations of an entry, as the
freshness of the reference reads it, on `Nat`. -/
def FreshAt (q : EntryRef) (e : Entry) : Prop :=
  q.epoch.toNat < e.epoch.toNat ∨
    (q.epoch.toNat = e.epoch.toNat ∧ (q.generation.toNat < e.generation.toNat ∨
      (q.generation.toNat = e.generation.toNat ∧ e.state ≠ .empty)))

theorem fresh_iff {s : State} {q : EntryRef} :
    s.fresh q = true ↔ q.isNone = true ∨ ∃ x, s.deref? q = some x ∧ FreshAt q x := by
  unfold State.fresh FreshAt
  cases h : s.deref? q with
  | none => simp
  | some x =>
    simp only [Bool.or_eq_true, Option.any_some, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq, bne_iff_ne, ne_eq, Option.some.injEq, exists_eq_left']
    have h1 : q.epoch = x.epoch ↔ q.epoch.toNat = x.epoch.toNat := UInt64.toNat_inj.symm
    have h2 : q.generation = x.generation ↔ q.generation.toNat = x.generation.toNat :=
      UInt64.toNat_inj.symm
    rw [h1, h2]

theorem fresh_none (s : State) : s.fresh .none = true := rfl

@[simp] theorem isNone_none : EntryRef.none.isNone = true := rfl

/-- The premises of filling slot `i` of table `p` with the filled entry `e`
whose reference is `R`: a well-formed state; the slot holds an entry that is
not filled, whose epoch is below that of `R`, or equal to it with the
generation of `R` while it is empty; and `R` names the slot at the epoch and
generation of `e` and is not none. -/
structure Fill (s : State) (p i : Nat) (e : Entry) (R : EntryRef) : Prop where
  wf : s.WellFormed
  old : ∃ e₀, s.entry? p i = some e₀ ∧ e₀.filled = false ∧
    (e₀.epoch.toNat < R.epoch.toNat ∨
      (e₀.epoch = R.epoch ∧ e₀.generation = R.generation ∧ e₀.state = .empty))
  filled : e.filled = true
  epoch : e.epoch = R.epoch
  generation : e.generation = R.generation
  process : R.process.toNat = p
  slot : R.slot.toNat = i
  notNone : R.isNone = false

/-- A root entry: no moving, link, path or mark. -/
def RootEntry (e : Entry) : Prop :=
  e.moving = .none ∧ e.previous = .none ∧ e.next = .none ∧ e.firstChild = .none ∧
    e.lastChild = .none ∧ e.path = [] ∧ e.revocation = .clear

namespace Fill

variable {s : State} {p i : Nat} {e : Entry} {R : EntryRef}

theorem isSome (hf : Fill s p i e R) : (s.entry? p i).isSome = true := by
  obtain ⟨e₀, h, -⟩ := hf.old; simp [h]

theorem entry? (hf : Fill s p i e R) (q j : Nat) :
    (s.setEntry p i e).entry? q j = if q = p ∧ j = i then some e else s.entry? q j := by
  rw [entry?_setEntry]; simp [hf.isSome]

theorem deref? (hf : Fill s p i e R) (q : EntryRef) :
    (s.setEntry p i e).deref? q =
      if q.process.toNat = p ∧ q.slot.toNat = i then some e else s.deref? q :=
  hf.entry? _ _

theorem not_live_X (hf : Fill s p i e R) {q : EntryRef}
    (hn : q.process.toNat = p ∧ q.slot.toNat = i) : s.live q = false := by
  obtain ⟨e₀, h, hfl, -⟩ := hf.old
  unfold State.live
  rw [deref?_eq, hn.1, hn.2, h]
  simp [hfl]

theorem eq_R (hf : Fill s p i e R) {q : EntryRef} (hn : q.process.toNat = p ∧ q.slot.toNat = i)
    (he : q.epoch = R.epoch) (hg : q.generation = R.generation) : q = R :=
  ref_ext (by rw [hn.1, hf.process]) (by rw [hn.2, hf.slot]) he hg

theorem live_iff (hf : Fill s p i e R) (q : EntryRef) :
    (s.setEntry p i e).live q = true ↔ s.live q = true ∨ q = R := by
  by_cases hn : q.process.toNat = p ∧ q.slot.toNat = i
  · have hd : (s.setEntry p i e).deref? q = some e := by rw [hf.deref?]; simp [hn]
    rw [hf.not_live_X hn, CapTableLemmas.live_iff, hd]
    constructor
    · rintro ⟨-, e', he', -, h1, h2⟩
      cases he'
      exact Or.inr (hf.eq_R hn (h1.symm.trans hf.epoch) (h2.symm.trans hf.generation))
    · rintro (h | rfl)
      · cases h
      · exact ⟨hf.notNone, e, rfl, hf.filled, hf.epoch, hf.generation⟩
  · have hd : (s.setEntry p i e).deref? q = s.deref? q := by rw [hf.deref?]; simp [hn]
    have hne : q ≠ R := fun h => hn (h ▸ ⟨hf.process, hf.slot⟩)
    rw [CapTableLemmas.live_iff, CapTableLemmas.live_iff, hd]
    simp [hne]

theorem live_ne (hf : Fill s p i e R) {q : EntryRef} (hq : q ≠ R) :
    (s.setEntry p i e).live q = s.live q := by
  apply Bool.eq_iff_iff.2
  rw [hf.live_iff]; simp [hq]

theorem live_R (hf : Fill s p i e R) : (s.setEntry p i e).live R = true :=
  (hf.live_iff R).2 (Or.inr rfl)

theorem not_live_R (hf : Fill s p i e R) : s.live R = false :=
  hf.not_live_X ⟨hf.process, hf.slot⟩

theorem ne_R_of_live (hf : Fill s p i e R) {q : EntryRef} (h : s.live q = true) : q ≠ R := by
  rintro rfl; rw [hf.not_live_R] at h; cases h

theorem entryOf_of_live (hf : Fill s p i e R) {q : EntryRef} (h : s.live q = true) :
    (s.setEntry p i e).entryOf q = s.entryOf q := by
  have hn : ¬ (q.process.toNat = p ∧ q.slot.toNat = i) := fun hn => by
    rw [hf.not_live_X hn] at h; cases h
  rw [entryOf_eq, entryOf_eq, hf.deref?]; simp [hn]

theorem entryOf_R (hf : Fill s p i e R) : (s.setEntry p i e).entryOf R = e := by
  rw [entryOf_eq, hf.deref?]; simp [hf.process, hf.slot]

theorem fresh_ne (hf : Fill s p i e R) {q : EntryRef} (hq : s.fresh q = true) : q ≠ R := by
  rintro rfl
  obtain ⟨e₀, h, -, hgen⟩ := hf.old
  rw [fresh_iff, hf.notNone] at hq
  rcases hq with hq | ⟨x, hx, hq⟩
  · cases hq
  · rw [deref?_eq, hf.process, hf.slot, h] at hx
    cases hx
    unfold FreshAt at hq
    rcases hgen with hlt | ⟨he, hg, hst⟩
    · omega
    · rw [he, hg] at hq
      rcases hq with h1 | ⟨-, h2 | ⟨-, h3⟩⟩
      · omega
      · omega
      · exact h3 hst

theorem fresh (hf : Fill s p i e R) {q : EntryRef} (hq : s.fresh q = true) :
    (s.setEntry p i e).fresh q = true := by
  by_cases hn : q.process.toNat = p ∧ q.slot.toNat = i
  · obtain ⟨e₀, h, -, hgen⟩ := hf.old
    rw [fresh_iff] at hq ⊢
    rcases hq with hq | ⟨x, hx, hq⟩
    · exact Or.inl hq
    · rw [deref?_eq, hn.1, hn.2, h] at hx
      cases hx
      right
      refine ⟨e, by rw [hf.deref?]; simp [hn], ?_⟩
      have hfe := hf.filled
      have hse : e.state ≠ .empty := by
        intro h'; unfold Entry.filled at hfe; rw [h'] at hfe; cases hfe
      unfold FreshAt at hq ⊢
      rw [hf.epoch, hf.generation]
      rcases hgen with hlt | ⟨he, hg, hst⟩
      · left; omega
      · rw [he, hg] at hq
        rcases hq with h1 | ⟨h1, h2 | ⟨-, h3⟩⟩
        · left; exact h1
        · right; exact ⟨h1, Or.inl h2⟩
        · exact absurd hst h3
  · have : (s.setEntry p i e).fresh q = s.fresh q := by
      unfold State.fresh; rw [hf.deref?]; simp [hn]
    rw [this]; exact hq

theorem nearest (hf : Fill s p i e R) {l : List EntryRef} (h : ∀ x ∈ l, x ≠ R) :
    (s.setEntry p i e).nearest l = s.nearest l :=
  nearest_congr (fun x hx => hf.live_ne (h x hx))

theorem nearest_ne (hf : Fill s p i e R) {l : List EntryRef} (h : ∀ x ∈ l, x ≠ R) :
    (s.setEntry p i e).nearest l ≠ R := by
  rw [hf.nearest h]
  rcases nearest_cases s l with h' | h'
  · rw [h']; intro h''; rw [← h''] at hf; have := hf.notNone; simp [EntryRef.isNone, EntryRef.none] at this
  · exact hf.ne_R_of_live h'.1

theorem filledCount (hf : Fill s p i e R) :
    (s.setEntry p i e).filledCount = s.filledCount + 1 := by
  obtain ⟨e₀, h, hfl, -⟩ := hf.old
  have := sum_countP_setEntry s Entry.filled h e
  rw [filledCount_eq, filledCount_eq]
  simp only [hfl, hf.filled] at this
  simpa using this

theorem filledIn (hf : Fill s p i e R) (q : Nat) :
    (s.setEntry p i e).filledIn q = s.filledIn q + if q = p then 1 else 0 := by
  obtain ⟨e₀, h, hfl, -⟩ := hf.old
  have := filledIn_setEntry s h e q
  simp only [hfl, hf.filled] at this
  simpa using this

/-- The cells after the fill: the new one, and the others of the old state. -/
theorem mem_cells (hf : Fill s p i e R) {c : Cell} :
    c ∈ (s.setEntry p i e).cells ↔
      (c.process = p ∧ c.slot = i ∧ c.entry = e) ∨ (¬ (c.process = p ∧ c.slot = i) ∧ c ∈ s.cells) := by
  rw [CapTableLemmas.mem_cells, CapTableLemmas.mem_cells, hf.entry?]
  by_cases hn : c.process = p ∧ c.slot = i
  · rw [ite_eq_left_iff.2 (fun h' => absurd hn h')]
    constructor
    · intro h; cases h; exact Or.inl ⟨hn.1, hn.2, rfl⟩
    · rintro (⟨-, -, h⟩ | ⟨h, -⟩)
      · rw [h]
      · exact absurd hn h
  · rw [ite_eq_right_iff.2 (fun h' => absurd h' hn)]
    constructor
    · intro h; exact Or.inr ⟨hn, h⟩
    · rintro (⟨h1, h2, -⟩ | ⟨-, h⟩)
      · exact absurd ⟨h1, h2⟩ hn
      · exact h

theorem ref_new (hf : Fill s p i e R) : (⟨p, i, e⟩ : Cell).ref = R := by
  have hw := hf.wf
  obtain ⟨e₀, h, -⟩ := hf.old
  have hc : (⟨p, i, e₀⟩ : Cell) ∈ s.cells := mk_mem_cells.2 h
  obtain ⟨h1, h2⟩ := cell_ref_names hw hc
  exact ref_ext (by rw [hf.process]; exact h1) (by rw [hf.slot]; exact h2) hf.epoch hf.generation

/-- On a state where the references are fresh, no filled entry holds `R`. -/
theorem refs_ne (hf : Fill s p i e R) (hr : s.RefsFresh) {c : Cell} (hc : c ∈ s.cells)
    (hfl : c.entry.filled = true) : ∀ q ∈ c.entry.refs, q ≠ R :=
  fun q hq => hf.fresh_ne (hr c hc hfl q hq)

theorem refs_ne_live (hf : Fill s p i e R) (hr : s.RefsFresh) {x : EntryRef} (hx : s.live x = true) :
    ∀ q ∈ (s.entryOf x).refs, q ≠ R := by
  obtain ⟨e', -, hfl, hc, -, he⟩ := live_cell hx
  rw [he]; exact hf.refs_ne hr hc hfl

theorem chainFrom (hf : Fill s p i e R) (hr : s.RefsFresh) {q : EntryRef} (hq : q ≠ R) (n : Nat) :
    (s.setEntry p i e).chainFrom q n = s.chainFrom q n :=
  chainFrom_congr (fun _ hx => hf.live_ne hx) (fun _ hx => by rw [hf.entryOf_of_live hx])
    (fun x hx => hf.refs_ne_live hr hx _ (by simp [Entry.refs])) n q hq

theorem chainFrom_stable (hf : Fill s p i e R) (hr : s.RefsFresh) (hl : s.LinksMatch)
    {q : EntryRef} (hq : q ≠ R) :
    (s.setEntry p i e).chainFrom q (s.setEntry p i e).filledCount = s.chainFrom q s.filledCount := by
  rw [hf.filledCount, hf.chainFrom hr hq, CapChainLemmas.chainFrom_stable hl q (by omega)]

theorem reservedAt_ne (hf : Fill s p i e R) {q : EntryRef} (hq : q ≠ R) :
    (s.setEntry p i e).reservedAt q = s.reservedAt q := by
  unfold State.reservedAt
  rw [hf.deref?]
  by_cases hn : q.process.toNat = p ∧ q.slot.toNat = i
  · obtain ⟨e₀, h, hfl, -⟩ := hf.old
    rw [ite_eq_left_iff.2 (fun h' => absurd hn h'), deref?_eq, hn.1, hn.2, h]
    have hA : (e.reserved && e.epoch == q.epoch && e.generation == q.generation) = false := by
      rw [Bool.eq_false_iff]
      intro h3
      simp only [Bool.and_eq_true, beq_iff_eq] at h3
      exact hq (hf.eq_R hn (h3.1.2.symm.trans hf.epoch) (h3.2.symm.trans hf.generation))
    have hB : (e₀.reserved && e₀.epoch == q.epoch && e₀.generation == q.generation) = false := by
      have h1 : e₀.reserved = false := by
        unfold Entry.filled at hfl; unfold Entry.reserved; split at hfl <;> simp_all
      simp [h1]
    simp only [Option.any_some]
    rw [hA, hB]
  · rw [ite_eq_right_iff.2 (fun h' => absurd h' hn)]

theorem headD_ne (hf : Fill s p i e R) {l : List EntryRef} (h : ∀ x ∈ l, x ≠ R) :
    l.headD .none ≠ R := by
  cases l with
  | nil =>
    intro h'; have := hf.notNone; rw [← h'] at this; simp [EntryRef.isNone, EntryRef.none] at this
  | cons x l => exact h x List.mem_cons_self

/-- The entries of the tables of a state are the entries of its cells. -/
theorem mem_tables_entry {t : List Entry} {x : Entry} (ht : t ∈ s.tables) (hx : x ∈ t) :
    ∃ q j, s.entry? q j = some x := by
  obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem ht
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  exact ⟨q, j, by rw [entry?_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq]; simp⟩

/-! ## Invariants that read the tables, after the fill of a root entry -/

section Root

variable (hf : Fill s p i e R) (hroot : RootEntry e)
include hf hroot

theorem rootRefsFresh (hr : s.RefsFresh) : (s.setEntry p i e).RefsFresh := by
  intro c hc hfl q hq
  rcases hf.mem_cells.1 hc with ⟨-, -, he⟩ | ⟨-, hc⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := hroot
    rw [he] at hq
    simp only [Entry.refs, h1, h2, h3, h4, h5, h6, List.mem_cons, List.not_mem_nil, or_false,
      or_self] at hq
    rw [hq]; rfl
  · exact hf.fresh (hr c hc hfl q hq)

theorem rootMarksShaped (hm : s.MarksShaped) : (s.setEntry p i e).MarksShaped := by
  intro c hc hrv
  rcases hf.mem_cells.1 hc with ⟨-, -, he⟩ | ⟨-, hc⟩
  · rw [he, hroot.2.2.2.2.2.2] at hrv; cases hrv
  · exact hm c hc hrv

theorem rootMovesMatch (hst : e.state ≠ .reservedMove) (hr : s.RefsFresh) (hm : s.MovesMatch) :
    (s.setEntry p i e).MovesMatch := by
  intro c hc hfl
  rcases hf.mem_cells.1 hc with ⟨-, -, he⟩ | ⟨-, hc⟩
  · unfold State.moveOk
    simp only [he]
    simp [hroot.1, hst]
  · have hR := hf.refs_ne hr hc hfl
    have hpath : ∀ x ∈ c.entry.path, x ≠ R := fun x hx => hR x (by simp [Entry.refs, hx])
    have hsrc := hf.headD_ne hpath
    rw [moveOk_congr (hf.reservedAt_ne (hR _ (by simp [Entry.refs])))
      (fun h => hf.entryOf_of_live (live_of_reservedAt h)) (hf.live_ne hsrc)
      (fun h => by rw [hf.entryOf_of_live h])]
    exact hm c hc hfl

theorem rootPathsMatch (hr : s.RefsFresh) (hp : s.PathsMatch) : (s.setEntry p i e).PathsMatch := by
  intro c hc hfl
  rcases hf.mem_cells.1 hc with ⟨-, -, he⟩ | ⟨-, hc⟩
  · rw [he]; unfold State.pathOk; rw [hroot.2.2.2.2.2.1]; rfl
  · have hR := hf.refs_ne hr hc hfl
    have hpath : ∀ x ∈ c.entry.path, x ≠ R := fun x hx => hR x (by simp [Entry.refs, hx])
    rw [pathOk_congr (fun x hx => hf.live_ne (hpath x hx)) (fun x _ hx => by
      rw [hf.entryOf_of_live hx]
      exact filter_live_congr (fun y hy =>
        hf.live_ne (hf.refs_ne_live hr hx y (by simp [Entry.refs, hy]))))]
    exact hp c hc hfl

theorem rootAttenuated (hr : s.RefsFresh) (ha : s.Attenuated) : (s.setEntry p i e).Attenuated := by
  intro c hc hfl
  rcases hf.mem_cells.1 hc with ⟨-, -, he⟩ | ⟨-, hc⟩
  · rw [he]; unfold State.attenuated; rw [hroot.2.2.2.2.2.1]; rfl
  · have hR := hf.refs_ne hr hc hfl
    have hpath : ∀ x ∈ c.entry.path, x ≠ R := fun x hx => hR x (by simp [Entry.refs, hx])
    rw [attenuated_congr (hf.nearest hpath) (fun h => hf.entryOf_of_live h)]
    exact ha c hc hfl

theorem rootLinksMatch (hr : s.RefsFresh) (hl : s.LinksMatch) : (s.setEntry p i e).LinksMatch := by
  intro c hc hfl
  rcases hf.mem_cells.1 hc with ⟨h1, h2, he⟩ | ⟨-, hc⟩
  · obtain ⟨r1, r2, r3, r4, r5, r6, -⟩ := hroot
    obtain ⟨p', i', e'⟩ := c
    simp only at h1 h2 he
    subst h1 h2 he
    unfold State.linkOk
    simp [r2, r3, r4, r5, r6, State.liveOrNone, not_live_none, State.nearest,
      chainFrom_of_not_live (not_live_none _)]
  · have hR := hf.refs_ne hr hc hfl
    have hpath : ∀ x ∈ c.entry.path, x ≠ R := fun x hx => hR x (by simp [Entry.refs, hx])
    have hnear : ∀ x, s.live x = true →
        (s.setEntry p i e).nearest ((s.setEntry p i e).entryOf x).path =
          s.nearest (s.entryOf x).path := fun x hx => by
      rw [hf.entryOf_of_live hx]
      exact hf.nearest (fun y hy => hf.refs_ne_live hr hx y (by simp [Entry.refs, hy]))
    rw [linkOk_congr (hf.live_ne (hR _ (by simp [Entry.refs])))
      (hf.live_ne (hR _ (by simp [Entry.refs]))) (hf.live_ne (hR _ (by simp [Entry.refs])))
      (hf.live_ne (hR _ (by simp [Entry.refs]))) (hf.nearest hpath)
      (fun h => by rw [hf.entryOf_of_live h])
      (fun h => ⟨by rw [hf.entryOf_of_live h], hnear _ h⟩)
      (fun h => ⟨by rw [hf.entryOf_of_live h], hnear _ h⟩)
      (fun h => ⟨by rw [hf.entryOf_of_live h], hnear _ h⟩)
      (fun h => ⟨by rw [hf.entryOf_of_live h], by rw [hf.entryOf_of_live h]⟩)
      (hf.chainFrom_stable hr hl (hR _ (by simp [Entry.refs])))]
    exact hl c hc hfl

theorem childrenOf_len (hr : s.RefsFresh) {r : EntryRef} (hrn : r.isNone = false) :
    ((s.setEntry p i e).childrenOf r).length = (s.childrenOf r).length := by
  obtain ⟨e₀, h, hfl, -⟩ := hf.old
  rw [length_childrenOf, length_childrenOf]
  have h1 := sum_countP_setEntry s
    (fun x => x.filled && (s.setEntry p i e).nearest x.path == r) h e
  have h2 : (e.filled && (s.setEntry p i e).nearest e.path == r) = false := by
    rw [hroot.2.2.2.2.2.1]
    have : (s.setEntry p i e).nearest [] = .none := rfl
    rw [this]
    cases hb : (EntryRef.none == r)
    · simp
    · rw [beq_iff_eq] at hb; rw [← hb] at hrn; cases hrn
  simp only [hfl, Bool.false_and, h2] at h1
  simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at h1
  rw [h1]
  congr 1
  apply List.map_congr_left
  intro t ht
  apply List.countP_congr
  intro x hx
  obtain ⟨q, j, hqj⟩ := mem_tables_entry ht hx
  cases hxf : x.filled
  · simp
  · have hc : (⟨q, j, x⟩ : Cell) ∈ s.cells := mk_mem_cells.2 hqj
    have := hf.refs_ne hr hc hxf
    simp only [Bool.true_and]
    rw [hf.nearest (fun y hy => this y (by simp [Entry.refs, hy]))]

theorem mem_childrenOf' (hr : s.RefsFresh) {r x : EntryRef} (hrn : r.isNone = false) :
    x ∈ (s.setEntry p i e).childrenOf r ↔ x ∈ s.childrenOf r := by
  rw [CapTableLemmas.mem_childrenOf, CapTableLemmas.mem_childrenOf]
  constructor
  · rintro ⟨d, hd, hdf, hdn, rfl⟩
    rcases hf.mem_cells.1 hd with ⟨-, -, he⟩ | ⟨-, hd⟩
    · rw [he, hroot.2.2.2.2.2.1] at hdn
      have : (s.setEntry p i e).nearest [] = .none := rfl
      rw [this] at hdn; rw [← hdn] at hrn; cases hrn
    · have := hf.refs_ne hr hd hdf
      rw [hf.nearest (fun y hy => this y (by simp [Entry.refs, hy]))] at hdn
      exact ⟨d, hd, hdf, hdn, rfl⟩
  · rintro ⟨d, hd, hdf, hdn, rfl⟩
    have hdn' : ¬ (d.process = p ∧ d.slot = i) := by
      rintro ⟨h1, h2⟩
      obtain ⟨e₀, h, hfl, -⟩ := hf.old
      have := CapTableLemmas.mem_cells.1 hd
      rw [h1, h2, h] at this; cases this; rw [hdf] at hfl; cases hfl
    have := hf.refs_ne hr hd hdf
    refine ⟨d, hf.mem_cells.2 (Or.inr ⟨hdn', hd⟩), hdf, ?_, rfl⟩
    rw [hf.nearest (fun y hy => this y (by simp [Entry.refs, hy]))]; exact hdn

theorem rootChildrenListed (hr : s.RefsFresh) (hl : s.LinksMatch) (hch : s.ChildrenListed) :
    (s.setEntry p i e).ChildrenListed := by
  intro c hc hfl
  rcases hf.mem_cells.1 hc with ⟨h1, h2, he⟩ | ⟨-, hc⟩
  · obtain ⟨p', i', e'⟩ := c
    simp only at h1 h2 he
    subst h1 h2 he
    have hnil : (s.setEntry p' i' e').childrenOf R = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      intro x hx
      rw [CapTableLemmas.mem_childrenOf] at hx
      obtain ⟨d, hd, hdf, hdn, -⟩ := hx
      rcases hf.mem_cells.1 hd with ⟨-, -, he⟩ | ⟨-, hd⟩
      · rw [he, hroot.2.2.2.2.2.1] at hdn
        have : (s.setEntry p' i' e').nearest [] = .none := rfl
        rw [this] at hdn
        have := hf.notNone; rw [← hdn] at this; cases this
      · have := hf.refs_ne hr hd hdf
        exact hf.nearest_ne (fun y hy => this y (by simp [Entry.refs, hy])) hdn
    unfold State.childrenOk State.children
    rw [hf.ref_new, hnil, hf.entryOf_R, hroot.2.2.2.1, hroot.2.2.2.2.1,
      chainFrom_of_not_live (not_live_none _)]
    rfl
  · have hrl := live_cell_ref hf.wf hc hfl
    have hrn := cell_ref_isNone hf.wf hc
    have hrR := hf.ne_R_of_live hrl
    have hR := hf.refs_ne hr hc hfl
    have he := hf.entryOf_of_live hrl
    rw [entryOf_cell_ref hf.wf hc] at he
    have hall : (s.chainFrom c.entry.firstChild s.filledCount).all
        ((s.setEntry p i e).childrenOf c.ref).contains =
        (s.chainFrom c.entry.firstChild s.filledCount).all (s.childrenOf c.ref).contains :=
      all_congr_mem (fun x _ => Bool.eq_iff_iff.2 (by
        simp only [List.contains_iff_mem]; exact hf.mem_childrenOf' hroot hr hrn))
    have h := hch c hc hfl
    unfold State.childrenOk State.children at h ⊢
    simp only [entryOf_cell_ref hf.wf hc] at h
    have hcs := hf.chainFrom_stable hr hl (q := c.entry.firstChild)
      (hR c.entry.firstChild (by simp [Entry.refs]))
    simp only [he, hcs, hf.childrenOf_len hroot hr hrn, hall]
    exact h

end Root

end Fill

end Krepi.Proofs.Capabilities.CapFillLemmas
