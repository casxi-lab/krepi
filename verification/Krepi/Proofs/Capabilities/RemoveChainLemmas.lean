module

public import Krepi.Proofs.Capabilities.RemoveLinkLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Capabilities.CapTableLemmas
import Krepi.Proofs.Capabilities.CapChainLemmas
import Krepi.Proofs.Capabilities.CapLinkLemmas
public import Krepi.Proofs.Capabilities.CapTreeLemmas
import Krepi.Proofs.Capabilities.PlaceChildLemmas

/-!
# Capabilities: the deletion of an entry, its links and children

On the tables after the deletion of a filled entry `E` (`delState`), the
children of `E` take its place in the sibling chain of its parent: the links
of every live entry still match (`linksMatch_del`) and list its children
(`childrenListed_del`). `LF` states the link facts of an entry by its
reference.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Capabilities.RemoveChainLemmas

open Krepi.Spec.Capabilities
open Krepi.Proofs.Capabilities.CapTableLemmas Krepi.Proofs.Capabilities.RemoveLemmas
open Krepi.Proofs.Capabilities.CapTreeLemmas Krepi.Proofs.Capabilities.PlaceChildLemmas
open Krepi.Proofs.Capabilities.CapChainLemmas Krepi.Proofs.Capabilities.RemoveLinkLemmas

/-- The facts of `State.linkOk` of the entry `x` with reference `y`. -/
structure LF (s : State) (y : EntryRef) (x : Entry) : Prop where
  prevLive : x.previous.isNone = true ∨ s.live x.previous = true
  nextLive : x.next.isNone = true ∨ s.live x.next = true
  firstLive : x.firstChild.isNone = true ∨ s.live x.firstChild = true
  lastLive : x.lastChild.isNone = true ∨ s.live x.lastChild = true
  prev : s.live x.previous = false ∨ (s.entryOf x.previous).next = y
  next : s.live x.next = false ∨
    ((s.entryOf x.next).previous = y ∧ s.nearest (s.entryOf x.next).path = s.nearest x.path)
  ends : x.firstChild.isNone = x.lastChild.isNone
  first : s.live x.firstChild = false ∨
    ((s.entryOf x.firstChild).previous.isNone = true ∧ s.nearest (s.entryOf x.firstChild).path = y)
  last : s.live x.lastChild = false ∨
    ((s.entryOf x.lastChild).next.isNone = true ∧ s.nearest (s.entryOf x.lastChild).path = y)
  head : (x.previous.isNone = false ∨ (s.nearest x.path).isNone = true) ∨
    (s.entryOf (s.nearest x.path)).firstChild = y
  tail : (x.next.isNone = false ∨ (s.nearest x.path).isNone = true) ∨
    (s.entryOf (s.nearest x.path)).lastChild = y
  acyclic : (s.chainFrom x.next s.filledCount).contains y = false

theorem lf_iff {s : State} {c : Cell} : LinkFacts s c ↔ LF s c.ref c.entry :=
  ⟨fun ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ =>
    ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩,
   fun ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ =>
    ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩⟩

theorem lf_of_live {s : State} (hl : s.LinksMatch) {y : EntryRef} (hy : s.live y = true) :
    LF s y (s.entryOf y) := by
  obtain ⟨c, -, -, hcr, hce, f⟩ := linkFacts_of_live hl hy
  have := lf_iff.1 f; rwa [hcr, hce] at this

theorem isNone_or_live {s : State} {q : EntryRef} (h : q.isNone = false)
    (h' : q.isNone = true ∨ s.live q = true) :
    s.live q = true := by
  rcases h' with h' | h'
  · rw [h] at h'; cases h'
  · exact h'

theorem live_or_isNone {s : State} {q : EntryRef} (h : q.isNone = true ∨ s.live q = true) :
    s.live q = false → q.isNone = true := by
  intro hl; rcases h with h | h
  · exact h
  · rw [hl] at h; cases h

theorem isNone_of_not_live {s : State} {q : EntryRef} (h : s.live q = false) :
    (s.liveOr q).isNone = true := by simp [State.liveOr, h]

/-- `RemoveLinkLemmas.Ctx`, extended here. -/
abbrev Ctx := RemoveLinkLemmas.Ctx

namespace Ctx

variable {s : State} {p i : Nat} {e : Entry}

theorem fE (hc : Ctx s p i e) : LF s (e.ref p i) e := by
  have := lf_of_live hc.links hc.live; rwa [hc.entryOf] at this

theorem live_T (hc : Ctx s p i e) {z : EntryRef} :
    (delState s p i e).live z = true ↔ s.live z = true ∧ z ≠ e.ref p i := by
  rw [hc.live_del]; simp

theorem mem_chain (hc : Ctx s p i e) {q z : EntryRef} (n : Nat) (h : z ∈ s.chainFrom q n) :
    (s.chainFrom q s.filledCount).contains z = true := by
  have := mem_chainFrom_mono (Nat.le_add_right n s.filledCount) h
  rw [chainFrom_stable hc.links q (Nat.le_add_left _ _)] at this
  simpa using this

theorem N_ne (hc : Ctx s p i e) : e.next ≠ e.ref p i := by
  intro h
  have := hc.fE.acyclic
  rw [h, hc.mem_chain 1 (by rw [chainFrom_of_live hc.live]; simp)] at this
  cases this

theorem P_ne (hc : Ctx s p i e) (hP : s.live e.previous = true) : e.previous ≠ e.ref p i := by
  intro h
  rcases hc.fE.prev with h' | h'
  · rw [hP] at h'; cases h'
  · rw [h, hc.entryOf] at h'; exact hc.N_ne h'

theorem P_next (hc : Ctx s p i e) (hP : s.live e.previous = true) :
    (s.entryOf e.previous).next = e.ref p i := by
  rcases hc.fE.prev with h' | h'
  · rw [hP] at h'; cases h'
  · exact h'

theorem N_prev (hc : Ctx s p i e) (hN : s.live e.next = true) :
    (s.entryOf e.next).previous = e.ref p i ∧
      s.nearest (s.entryOf e.next).path = s.nearest e.path := by
  rcases hc.fE.next with h' | h'
  · rw [hN] at h'; cases h'
  · exact h'

theorem F_facts (hc : Ctx s p i e) (hF : s.live e.firstChild = true) :
    (s.entryOf e.firstChild).previous.isNone = true ∧
      s.nearest (s.entryOf e.firstChild).path = e.ref p i := by
  rcases hc.fE.first with h' | h'
  · rw [hF] at h'; cases h'
  · exact h'

theorem L_facts (hc : Ctx s p i e) (hL : s.live e.lastChild = true) :
    (s.entryOf e.lastChild).next.isNone = true ∧
      s.nearest (s.entryOf e.lastChild).path = e.ref p i := by
  rcases hc.fE.last with h' | h'
  · rw [hL] at h'; cases h'
  · exact h'

theorem live_FL (hc : Ctx s p i e) : s.live e.lastChild = s.live e.firstChild := by
  have he := hc.fE.ends
  cases hF : s.live e.firstChild
  · have := live_or_isNone hc.fE.firstLive hF
    rw [this] at he
    exact PlaceChildLemmas.not_live_of_isNone he.symm
  · have h1 : e.firstChild.isNone = false := by
      cases h : e.firstChild.isNone
      · rfl
      · rw [PlaceChildLemmas.not_live_of_isNone h] at hF; cases hF
    rw [h1] at he
    exact isNone_or_live he.symm hc.fE.lastLive

theorem near_P (hc : Ctx s p i e) (hP : s.live e.previous = true) :
    s.nearest (s.entryOf e.previous).path = s.nearest e.path := by
  have f := (lf_of_live hc.links hP).next
  rw [hc.P_next hP, hc.entryOf] at f
  rcases f with f | f
  · rw [hc.live] at f; cases f
  · exact f.2.symm

theorem near_ne_self {z : EntryRef} (hc : Ctx s p i e) (hz : s.live z = true) :
    s.nearest (s.entryOf z).path ≠ z := by
  intro h
  rcases CapLinkLemmas.nearest_cases s (s.entryOf z).path with h' | ⟨hl, hm⟩
  · rw [h] at h'; exact ne_none_of_live hz h'
  · rw [h] at hl hm; exact self_not_mem hc.paths hz (List.mem_filter.2 ⟨hm, hl⟩)

theorem dep (hc : Ctx s p i e) {z : EntryRef} (hz : s.live z = true)
    (hn : s.nearest (s.entryOf z).path ≠ .none) :
    ((s.entryOf (s.nearest (s.entryOf z).path)).path.filter s.live).length + 1 =
      ((s.entryOf z).path.filter s.live).length :=
  depth_nearest (hc.pathOk hz) hn

/-- An entry whose nearest live ancestor is `E` is not the nearest live
ancestor of `E`. -/
theorem ne_a (hc : Ctx s p i e) {z : EntryRef} (hz : s.live z = true)
    (h : s.nearest (s.entryOf z).path = e.ref p i) : z ≠ s.nearest e.path := by
  intro ha
  have h1 := hc.dep hz (by rw [h]; exact ne_none_of_live hc.live)
  have h2 := hc.dep hc.live (by rw [hc.entryOf, ← ha]; exact ne_none_of_live hz)
  rw [h, hc.entryOf] at h1; rw [hc.entryOf, ← ha] at h2
  omega

theorem F_ne (hc : Ctx s p i e) (hF : s.live e.firstChild = true) : e.firstChild ≠ e.ref p i := by
  intro h; have := (hc.F_facts hF).2; rw [h, hc.entryOf] at this; exact hc.a_ne this

theorem L_ne (hc : Ctx s p i e) (hL : s.live e.lastChild = true) : e.lastChild ≠ e.ref p i := by
  intro h; have := (hc.L_facts hL).2; rw [h, hc.entryOf] at this; exact hc.a_ne this

theorem ne_of_near {z w : EntryRef}
    (h : s.nearest (s.entryOf z).path ≠ s.nearest (s.entryOf w).path) : z ≠ w := by
  rintro rfl; exact h rfl

theorem P_ne_N (hc : Ctx s p i e) (hP : s.live e.previous = true) (hN : s.live e.next = true) :
    e.previous ≠ e.next := by
  intro h
  have := hc.fE.acyclic
  rw [hc.mem_chain 2 (by
    rw [chainFrom_of_live hN, ← h, hc.P_next hP, chainFrom_of_live hc.live]; simp)] at this
  cases this

/-- The nearest live ancestor of a live reference after the deletion. -/
theorem tnear (hc : Ctx s p i e) {y : EntryRef} (hy : s.live y = true) (hne : y ≠ e.ref p i) :
    (delState s p i e).nearest ((delState s p i e).entryOf y).path =
      if s.nearest (s.entryOf y).path = e.ref p i then s.nearest e.path
      else s.nearest (s.entryOf y).path := by
  rw [hc.entryOf_del hy hne, (rmEntry_keep ..).path, hc.nearest_del hy]

theorem tnear_E (hc : Ctx s p i e) {y : EntryRef} (hy : s.live y = true)
    (h : s.nearest (s.entryOf y).path = e.ref p i) :
    (delState s p i e).nearest ((delState s p i e).entryOf y).path = s.nearest e.path := by
  rw [hc.tnear hy (fun h' => hc.a_ne (by rw [← h, h', hc.entryOf])),
    ite_eq_left h]

theorem tnear_ne (hc : Ctx s p i e) {y : EntryRef} (hy : s.live y = true) (hne : y ≠ e.ref p i)
    (h : s.nearest (s.entryOf y).path ≠ e.ref p i) :
    (delState s p i e).nearest ((delState s p i e).entryOf y).path =
      s.nearest (s.entryOf y).path := by
  rw [hc.tnear hy hne, ite_eq_right h]

theorem nn {q : EntryRef} (h : s.live q = true) : q.isNone = false := (live_iff.1 h).1

theorem liveOr_T (hc : Ctx s p i e) {r : EntryRef} (hr : s.live r = true → r ≠ e.ref p i) :
    (s.liveOr r).isNone = true ∨ (delState s p i e).live (s.liveOr r) = true := by
  cases h : s.live r
  · exact Or.inl (isNone_of_not_live h)
  · right; rw [liveOr_of_live h, hc.live_T]; exact ⟨h, hr h⟩

theorem nt (hc : Ctx s p i e) {q : EntryRef} (h : s.live q = false) :
    (delState s p i e).live q = false := by rw [hc.live_del, h]; rfl

theorem nt_or {r : EntryRef} (h : s.live r = false) :
    (delState s p i e).live (s.liveOr r) = false := by
  have : s.liveOr r = .none := by simp [State.liveOr, h]
  rw [this]; exact not_live_none _

section Fields

variable (hc : Ctx s p i e) {y : EntryRef} (hy : s.live y = true) (hne : y ≠ e.ref p i)
include hc hy hne

theorem prevLive_del : ((delState s p i e).entryOf y).previous.isNone = true ∨
    (delState s p i e).live ((delState s p i e).entryOf y).previous = true := by
  have fy := lf_of_live hc.links hy
  rw [hc.entryOf_del hy hne, rmEntry_previous]
  have hPo := hc.liveOr_T (hc.P_ne)
  split
  · split
    · rename_i hF; right; rw [hc.live_T, hc.live_FL]; exact ⟨hF, hc.L_ne (by rw [hc.live_FL]; exact hF)⟩
    · exact hPo
  split
  · exact hPo
  · rename_i h1 _
    rcases fy.prevLive with h | h
    · exact Or.inl h
    · right; rw [hc.live_T]; refine ⟨h, fun hE => h1 ?_⟩
      have := fy.prev; rw [hE, hc.live, hc.entryOf] at this
      rcases this with h' | h'
      · cases h'
      · rw [h']; exact ⟨hy, rfl⟩

theorem nextLive_del : ((delState s p i e).entryOf y).next.isNone = true ∨
    (delState s p i e).live ((delState s p i e).entryOf y).next = true := by
  have fy := lf_of_live hc.links hy
  rw [hc.entryOf_del hy hne, rmEntry_next]
  have hNo := hc.liveOr_T (fun _ => hc.N_ne)
  split
  · exact hNo
  split
  · split
    · rename_i hF; right; rw [hc.live_T]; exact ⟨hF, hc.F_ne hF⟩
    · exact hNo
  · rename_i _ h2
    rcases fy.nextLive with h | h
    · exact Or.inl h
    · right; rw [hc.live_T]; refine ⟨h, fun hE => h2 ?_⟩
      have := fy.next; rw [hE, hc.live, hc.entryOf] at this
      rcases this with h' | h'
      · cases h'
      · rw [h'.1]; exact ⟨hy, rfl⟩

theorem firstLive_del : ((delState s p i e).entryOf y).firstChild.isNone = true ∨
    (delState s p i e).live ((delState s p i e).entryOf y).firstChild = true := by
  have fy := lf_of_live hc.links hy
  rw [hc.entryOf_del hy hne, rmEntry_firstChild]
  split
  · split
    · rename_i hF; right; rw [hc.live_T]; exact ⟨hF, hc.F_ne hF⟩
    · exact hc.liveOr_T (fun _ => hc.N_ne)
  · rename_i h1
    rcases fy.firstLive with h | h
    · exact Or.inl h
    · right; rw [hc.live_T]; refine ⟨h, fun hE => h1 ?_⟩
      have := fy.first; rw [hE, hc.live, hc.entryOf] at this
      rcases this with h' | h'
      · cases h'
      · exact ⟨PlaceChildLemmas.not_live_of_isNone h'.1, h'.2.symm⟩

theorem lastLive_del : ((delState s p i e).entryOf y).lastChild.isNone = true ∨
    (delState s p i e).live ((delState s p i e).entryOf y).lastChild = true := by
  have fy := lf_of_live hc.links hy
  rw [hc.entryOf_del hy hne, rmEntry_lastChild]
  split
  · split
    · rename_i hF; right; rw [hc.live_T, hc.live_FL]
      exact ⟨hF, hc.L_ne (by rw [hc.live_FL]; exact hF)⟩
    · exact hc.liveOr_T hc.P_ne
  · rename_i h1
    rcases fy.lastLive with h | h
    · exact Or.inl h
    · right; rw [hc.live_T]; refine ⟨h, fun hE => h1 ?_⟩
      have := fy.last; rw [hE, hc.live, hc.entryOf] at this
      rcases this with h' | h'
      · cases h'
      · exact ⟨PlaceChildLemmas.not_live_of_isNone h'.1, h'.2.symm⟩

end Fields

theorem L_live (hc : Ctx s p i e) (hF : s.live e.firstChild = true) : s.live e.lastChild = true := by
  rw [hc.live_FL]; exact hF

theorem F_ne_N (hc : Ctx s p i e) (hF : s.live e.firstChild = true) (hN : s.live e.next = true) :
    e.firstChild ≠ e.next :=
  ne_of_near (by rw [(hc.F_facts hF).2, (hc.N_prev hN).2]; exact hc.a_ne.symm)

theorem P_ne_L (hc : Ctx s p i e) (hF : s.live e.firstChild = true) (hP : s.live e.previous = true) :
    e.previous ≠ e.lastChild :=
  ne_of_near (by rw [(hc.L_facts (hc.L_live hF)).2, hc.near_P hP]; exact hc.a_ne)

theorem TnL (hc : Ctx s p i e) (hF : s.live e.firstChild = true) :
    ((delState s p i e).entryOf e.lastChild).next = s.liveOr e.next := by
  rw [hc.entryOf_del (hc.L_live hF) (hc.L_ne (hc.L_live hF)), rmEntry_next, ite_eq_left ⟨hF, rfl⟩]

theorem TnP (hc : Ctx s p i e) (hP : s.live e.previous = true) :
    ((delState s p i e).entryOf e.previous).next =
      if s.live e.firstChild = true then e.firstChild else s.liveOr e.next := by
  rw [hc.entryOf_del hP (hc.P_ne hP), rmEntry_next, ite_eq_right (fun h => hc.P_ne_L h.1 hP h.2),
    ite_eq_left ⟨hP, rfl⟩]

theorem TpN (hc : Ctx s p i e) (hN : s.live e.next = true) :
    ((delState s p i e).entryOf e.next).previous =
      if s.live e.firstChild = true then e.lastChild else s.liveOr e.previous := by
  rw [hc.entryOf_del hN hc.N_ne, rmEntry_previous, ite_eq_left ⟨hN, rfl⟩]

theorem TpF (hc : Ctx s p i e) (hF : s.live e.firstChild = true) :
    ((delState s p i e).entryOf e.firstChild).previous = s.liveOr e.previous := by
  rw [hc.entryOf_del hF (hc.F_ne hF), rmEntry_previous,
    ite_eq_right (fun h => hc.F_ne_N hF h.1 h.2), ite_eq_left ⟨hF, rfl⟩]

theorem TfA (hc : Ctx s p i e) (ha : s.live (s.nearest e.path) = true)
    (hP : s.live e.previous = false) :
    ((delState s p i e).entryOf (s.nearest e.path)).firstChild =
      if s.live e.firstChild = true then e.firstChild else s.liveOr e.next := by
  rw [hc.entryOf_del ha hc.a_ne, rmEntry_firstChild, ite_eq_left ⟨hP, rfl⟩]

theorem TlA (hc : Ctx s p i e) (ha : s.live (s.nearest e.path) = true)
    (hN : s.live e.next = false) :
    ((delState s p i e).entryOf (s.nearest e.path)).lastChild =
      if s.live e.firstChild = true then e.lastChild else s.liveOr e.previous := by
  rw [hc.entryOf_del ha hc.a_ne, rmEntry_lastChild, ite_eq_left ⟨hN, rfl⟩]

theorem tnear_F (hc : Ctx s p i e) (hF : s.live e.firstChild = true) :
    (delState s p i e).nearest ((delState s p i e).entryOf e.firstChild).path = s.nearest e.path :=
  hc.tnear_E hF (hc.F_facts hF).2

theorem tnear_L (hc : Ctx s p i e) (hL : s.live e.lastChild = true) :
    (delState s p i e).nearest ((delState s p i e).entryOf e.lastChild).path = s.nearest e.path :=
  hc.tnear_E hL (hc.L_facts hL).2

theorem tnear_N (hc : Ctx s p i e) (hN : s.live e.next = true) :
    (delState s p i e).nearest ((delState s p i e).entryOf e.next).path = s.nearest e.path := by
  rw [hc.tnear_ne hN hc.N_ne (by rw [(hc.N_prev hN).2]; exact hc.a_ne), (hc.N_prev hN).2]

theorem tnear_P (hc : Ctx s p i e) (hP : s.live e.previous = true) :
    (delState s p i e).nearest ((delState s p i e).entryOf e.previous).path = s.nearest e.path := by
  rw [hc.tnear_ne hP (hc.P_ne hP) (by rw [hc.near_P hP]; exact hc.a_ne), hc.near_P hP]

theorem aF (hc : Ctx s p i e) (hP : s.live e.previous = false)
    (ha : s.live (s.nearest e.path) = true) : (s.entryOf (s.nearest e.path)).firstChild = e.ref p i := by
  rcases hc.fE.head with (h | h) | h
  · rw [live_or_isNone hc.fE.prevLive hP] at h; cases h
  · rw [nn ha] at h; cases h
  · exact h

theorem aL (hc : Ctx s p i e) (hN : s.live e.next = false)
    (ha : s.live (s.nearest e.path) = true) : (s.entryOf (s.nearest e.path)).lastChild = e.ref p i := by
  rcases hc.fE.tail with (h | h) | h
  · rw [live_or_isNone hc.fE.nextLive hN] at h; cases h
  · rw [nn ha] at h; cases h
  · exact h

section Fields2

variable (hc : Ctx s p i e) {y : EntryRef} (hy : s.live y = true) (hne : y ≠ e.ref p i)
include hc hy hne

theorem prev_del : (delState s p i e).live ((delState s p i e).entryOf y).previous = false ∨
    ((delState s p i e).entryOf ((delState s p i e).entryOf y).previous).next = y := by
  have fy := lf_of_live hc.links hy
  rw [hc.entryOf_del hy hne, rmEntry_previous]
  split
  · rename_i h1
    split
    · rename_i hF; right; rw [hc.TnL hF, liveOr_of_live h1.1, h1.2]
    · rename_i hF
      cases hP : s.live e.previous
      · exact Or.inl (nt_or hP)
      · right; rw [liveOr_of_live hP, hc.TnP hP, ite_eq_right hF, liveOr_of_live h1.1, h1.2]
  split
  · rename_i _ h1
    cases hP : s.live e.previous
    · exact Or.inl (nt_or hP)
    · right; rw [liveOr_of_live hP, hc.TnP hP, ite_eq_left h1.1, h1.2]
  · rename_i _ h2
    cases hw : s.live (s.entryOf y).previous
    · exact Or.inl (hc.nt hw)
    by_cases hwE : (s.entryOf y).previous = e.ref p i
    · exact Or.inl (by rw [hc.live_del, hwE]; simp)
    right
    have hwn : (s.entryOf (s.entryOf y).previous).next = y := by
      rcases fy.prev with h | h
      · rw [hw] at h; cases h
      · exact h
    rw [hc.entryOf_del hw hwE, rmEntry_next]
    split
    · rename_i h
      have hL := (hc.L_facts (hc.L_live h.1)).1
      rw [← h.2, hwn, nn hy] at hL; cases hL
    split
    · rename_i _ h; rw [h.2, hc.P_next h.1] at hwn; exact absurd hwn.symm hne
    · exact hwn

theorem next_del : (delState s p i e).live ((delState s p i e).entryOf y).next = false ∨
    (((delState s p i e).entryOf ((delState s p i e).entryOf y).next).previous = y ∧
      (delState s p i e).nearest ((delState s p i e).entryOf ((delState s p i e).entryOf y).next).path =
        (delState s p i e).nearest ((delState s p i e).entryOf y).path) := by
  have fy := lf_of_live hc.links hy
  rw [hc.tnear hy hne, hc.entryOf_del hy hne, rmEntry_next]
  split
  · rename_i h1
    cases hN : s.live e.next
    · exact Or.inl (nt_or hN)
    · right
      rw [liveOr_of_live hN, hc.TpN hN, ite_eq_left h1.1, hc.tnear_N hN, h1.2,
        (hc.L_facts (hc.L_live h1.1)).2]
      exact ⟨rfl, (ite_eq_left rfl).symm⟩
  split
  · rename_i _ h1
    split
    · rename_i hF; right
      rw [hc.TpF hF, liveOr_of_live h1.1, hc.tnear_F hF, h1.2, hc.near_P h1.1, ite_eq_right hc.a_ne]
      exact ⟨rfl, rfl⟩
    · rename_i hF
      cases hN : s.live e.next
      · exact Or.inl (nt_or hN)
      · right
        rw [liveOr_of_live hN, hc.TpN hN, ite_eq_right hF, liveOr_of_live h1.1, hc.tnear_N hN, h1.2,
          hc.near_P h1.1, ite_eq_right hc.a_ne]
        exact ⟨rfl, rfl⟩
  · rename_i _ h2
    cases hw : s.live (s.entryOf y).next
    · exact Or.inl (hc.nt hw)
    obtain ⟨hwp, hwn⟩ : (s.entryOf (s.entryOf y).next).previous = y ∧
        s.nearest (s.entryOf (s.entryOf y).next).path = s.nearest (s.entryOf y).path := by
      rcases fy.next with h | h
      · rw [hw] at h; cases h
      · exact h
    have hwE : (s.entryOf y).next ≠ e.ref p i := fun hE => h2 (by
      rw [hE, hc.entryOf] at hwp; rw [hwp]; exact ⟨hy, rfl⟩)
    right
    rw [hc.tnear hw hwE, hwn]
    refine ⟨?_, rfl⟩
    rw [hc.entryOf_del hw hwE, rmEntry_previous]
    split
    · rename_i h; rw [h.2, (hc.N_prev h.1).1] at hwp; exact absurd hwp.symm hne
    split
    · rename_i _ h
      have := (hc.F_facts h.1).1; rw [← h.2, hwp, nn hy] at this; cases this
    · exact hwp

theorem ends_del : ((delState s p i e).entryOf y).firstChild.isNone =
    ((delState s p i e).entryOf y).lastChild.isNone := by
  have fy := lf_of_live hc.links hy
  rw [hc.entryOf_del hy hne, rmEntry_firstChild, rmEntry_lastChild]
  by_cases ha : y = s.nearest e.path
  · have hal : s.live (s.nearest e.path) = true := ha ▸ hy
    cases hP : s.live e.previous <;> cases hN : s.live e.next
    · have hc1 : false = false ∧ y = s.nearest e.path := ⟨rfl, ha⟩
      rw [ite_eq_left hc1, ite_eq_left hc1]
      split
      · rename_i hF; rw [nn hF, nn (hc.L_live hF)]
      · rw [isNone_of_not_live hN, isNone_of_not_live hP]
    · have hc1 : false = false ∧ y = s.nearest e.path := ⟨rfl, ha⟩
      have hc2 : ¬(true = false ∧ y = s.nearest e.path) := fun h => by cases h.1
      rw [ite_eq_left hc1, ite_eq_right hc2]
      have : (s.entryOf y).firstChild = e.ref p i := by rw [ha]; exact hc.aF hP hal
      rw [← fy.ends, this, nn hc.live]
      split
      · rename_i hF; exact nn hF
      · rw [liveOr_of_live hN]; exact nn hN
    · have hc1 : false = false ∧ y = s.nearest e.path := ⟨rfl, ha⟩
      have hc2 : ¬(true = false ∧ y = s.nearest e.path) := fun h => by cases h.1
      rw [ite_eq_right hc2, ite_eq_left hc1]
      have : (s.entryOf y).lastChild = e.ref p i := by rw [ha]; exact hc.aL hN hal
      rw [fy.ends, this, nn hc.live]
      split
      · rename_i hF; exact (nn (hc.L_live hF)).symm
      · rw [liveOr_of_live hP]; exact (nn hP).symm
    · have hc2 : ¬(true = false ∧ y = s.nearest e.path) := fun h => by cases h.1
      rw [ite_eq_right hc2, ite_eq_right hc2]; exact fy.ends
  · rw [ite_eq_right (fun h => ha h.2), ite_eq_right (fun h => ha h.2)]; exact fy.ends

theorem first_del : (delState s p i e).live ((delState s p i e).entryOf y).firstChild = false ∨
    (((delState s p i e).entryOf ((delState s p i e).entryOf y).firstChild).previous.isNone = true ∧
      (delState s p i e).nearest
        ((delState s p i e).entryOf ((delState s p i e).entryOf y).firstChild).path = y) := by
  have fy := lf_of_live hc.links hy
  rw [hc.entryOf_del hy hne, rmEntry_firstChild]
  split
  · rename_i h1
    split
    · rename_i hF; right
      rw [hc.TpF hF, hc.tnear_F hF, h1.2]; exact ⟨isNone_of_not_live h1.1, rfl⟩
    · rename_i hF
      cases hN : s.live e.next
      · exact Or.inl (nt_or hN)
      · right
        rw [liveOr_of_live hN, hc.TpN hN, ite_eq_right hF, hc.tnear_N hN, h1.2]
        exact ⟨isNone_of_not_live h1.1, rfl⟩
  · rename_i h1
    cases hw : s.live (s.entryOf y).firstChild
    · exact Or.inl (hc.nt hw)
    obtain ⟨hwp, hwn⟩ : (s.entryOf (s.entryOf y).firstChild).previous.isNone = true ∧
        s.nearest (s.entryOf (s.entryOf y).firstChild).path = y := by
      rcases fy.first with h | h
      · rw [hw] at h; cases h
      · exact h
    have hwE : (s.entryOf y).firstChild ≠ e.ref p i := fun hE => h1 (by
      rw [hE, hc.entryOf] at hwp hwn
      exact ⟨PlaceChildLemmas.not_live_of_isNone hwp, hwn.symm⟩)
    right
    rw [hc.tnear_ne hw hwE (by rw [hwn]; exact hne), hwn]
    refine ⟨?_, rfl⟩
    rw [hc.entryOf_del hw hwE, rmEntry_previous]
    split
    · rename_i h; rw [h.2, (hc.N_prev h.1).1, nn hc.live] at hwp; cases hwp
    split
    · rename_i _ h; rw [h.2, (hc.F_facts h.1).2] at hwn; exact absurd hwn.symm hne
    · exact hwp

theorem last_del : (delState s p i e).live ((delState s p i e).entryOf y).lastChild = false ∨
    (((delState s p i e).entryOf ((delState s p i e).entryOf y).lastChild).next.isNone = true ∧
      (delState s p i e).nearest
        ((delState s p i e).entryOf ((delState s p i e).entryOf y).lastChild).path = y) := by
  have fy := lf_of_live hc.links hy
  rw [hc.entryOf_del hy hne, rmEntry_lastChild]
  split
  · rename_i h1
    split
    · rename_i hF; right
      rw [hc.TnL hF, hc.tnear_L (hc.L_live hF), h1.2]; exact ⟨isNone_of_not_live h1.1, rfl⟩
    · rename_i hF
      cases hP : s.live e.previous
      · exact Or.inl (nt_or hP)
      · right
        rw [liveOr_of_live hP, hc.TnP hP, ite_eq_right hF, hc.tnear_P hP, h1.2]
        exact ⟨isNone_of_not_live h1.1, rfl⟩
  · rename_i h1
    cases hw : s.live (s.entryOf y).lastChild
    · exact Or.inl (hc.nt hw)
    obtain ⟨hwp, hwn⟩ : (s.entryOf (s.entryOf y).lastChild).next.isNone = true ∧
        s.nearest (s.entryOf (s.entryOf y).lastChild).path = y := by
      rcases fy.last with h | h
      · rw [hw] at h; cases h
      · exact h
    have hwE : (s.entryOf y).lastChild ≠ e.ref p i := fun hE => h1 (by
      rw [hE, hc.entryOf] at hwp hwn
      exact ⟨PlaceChildLemmas.not_live_of_isNone hwp, hwn.symm⟩)
    right
    rw [hc.tnear_ne hw hwE (by rw [hwn]; exact hne), hwn]
    refine ⟨?_, rfl⟩
    rw [hc.entryOf_del hw hwE, rmEntry_next]
    split
    · rename_i h; rw [h.2, (hc.L_facts (hc.L_live h.1)).2] at hwn; exact absurd hwn.symm hne
    split
    · rename_i _ h; rw [h.2, hc.P_next h.1, nn hc.live] at hwp; cases hwp
    · exact hwp

theorem head_del : (((delState s p i e).entryOf y).previous.isNone = false ∨
    ((delState s p i e).nearest ((delState s p i e).entryOf y).path).isNone = true) ∨
    ((delState s p i e).entryOf
      ((delState s p i e).nearest ((delState s p i e).entryOf y).path)).firstChild = y := by
  have fy := lf_of_live hc.links hy
  rw [hc.tnear hy hne, hc.entryOf_del hy hne, rmEntry_previous]
  split
  · rename_i h1
    rw [h1.2, (hc.N_prev h1.1).2, ite_eq_right hc.a_ne]
    split
    · rename_i hF; exact Or.inl (Or.inl (nn (hc.L_live hF)))
    · rename_i hF
      cases hP : s.live e.previous
      · rcases CapLinkLemmas.nearest_isNone_or_live s e.path with ha | ha
        · exact Or.inl (Or.inr ha)
        · right; rw [hc.TfA ha hP, ite_eq_right hF, liveOr_of_live h1.1]
      · exact Or.inl (Or.inl (by rw [liveOr_of_live hP]; exact nn hP))
  split
  · rename_i _ h1
    rw [h1.2, (hc.F_facts h1.1).2, ite_eq_left rfl]
    cases hP : s.live e.previous
    · rcases CapLinkLemmas.nearest_isNone_or_live s e.path with ha | ha
      · exact Or.inl (Or.inr ha)
      · right; rw [hc.TfA ha hP, ite_eq_left h1.1]
    · exact Or.inl (Or.inl (by rw [liveOr_of_live hP]; exact nn hP))
  · rename_i _ h2
    cases hpn : (s.entryOf y).previous.isNone
    · exact Or.inl (Or.inl rfl)
    rcases fy.head with (h | h) | h
    · rw [hpn] at h; cases h
    · rw [ite_eq_right (fun hE => by rw [hE, nn hc.live] at h; cases h)]; exact Or.inl (Or.inr h)
    · have hzE : s.nearest (s.entryOf y).path ≠ e.ref p i := fun hE => h2 (by
        rw [hE, hc.entryOf] at h; rw [← h]; exact ⟨h ▸ hy, rfl⟩)
      rw [ite_eq_right hzE]
      rcases CapLinkLemmas.nearest_isNone_or_live s (s.entryOf y).path with hz | hz
      · exact Or.inl (Or.inr hz)
      · right; rw [hc.entryOf_del hz hzE, rmEntry_firstChild]
        split
        · rename_i h'; rw [h'.2, hc.aF h'.1 (h'.2 ▸ hz)] at h; exact absurd h.symm hne
        · exact h

theorem tail_del : (((delState s p i e).entryOf y).next.isNone = false ∨
    ((delState s p i e).nearest ((delState s p i e).entryOf y).path).isNone = true) ∨
    ((delState s p i e).entryOf
      ((delState s p i e).nearest ((delState s p i e).entryOf y).path)).lastChild = y := by
  have fy := lf_of_live hc.links hy
  rw [hc.tnear hy hne, hc.entryOf_del hy hne, rmEntry_next]
  split
  · rename_i h1
    rw [h1.2, (hc.L_facts (hc.L_live h1.1)).2, ite_eq_left rfl]
    cases hN : s.live e.next
    · rcases CapLinkLemmas.nearest_isNone_or_live s e.path with ha | ha
      · exact Or.inl (Or.inr ha)
      · right; rw [hc.TlA ha hN, ite_eq_left h1.1]
    · exact Or.inl (Or.inl (by rw [liveOr_of_live hN]; exact nn hN))
  split
  · rename_i _ h1
    rw [h1.2, hc.near_P h1.1, ite_eq_right hc.a_ne]
    split
    · rename_i hF; exact Or.inl (Or.inl (nn hF))
    · rename_i hF
      cases hN : s.live e.next
      · rcases CapLinkLemmas.nearest_isNone_or_live s e.path with ha | ha
        · exact Or.inl (Or.inr ha)
        · right; rw [hc.TlA ha hN, ite_eq_right hF, liveOr_of_live h1.1]
      · exact Or.inl (Or.inl (by rw [liveOr_of_live hN]; exact nn hN))
  · rename_i h1 _
    cases hpn : (s.entryOf y).next.isNone
    · exact Or.inl (Or.inl rfl)
    rcases fy.tail with (h | h) | h
    · rw [hpn] at h; cases h
    · rw [ite_eq_right (fun hE => by rw [hE, nn hc.live] at h; cases h)]; exact Or.inl (Or.inr h)
    · have hzE : s.nearest (s.entryOf y).path ≠ e.ref p i := fun hE => h1 (by
        rw [hE, hc.entryOf] at h; rw [← h]; exact ⟨by rw [← hc.live_FL, h]; exact hy, rfl⟩)
      rw [ite_eq_right hzE]
      rcases CapLinkLemmas.nearest_isNone_or_live s (s.entryOf y).path with hz | hz
      · exact Or.inl (Or.inr hz)
      · right; rw [hc.entryOf_del hz hzE, rmEntry_lastChild]
        split
        · rename_i h'; rw [h'.2, hc.aL h'.1 (h'.2 ▸ hz)] at h; exact absurd h.symm hne
        · exact h

end Fields2

end Ctx

/-! ## Chains as runs -/

/-- The list `l` is the walk by next siblings from `q`, each live, ending at `z`. -/
def Run (t : State) : List EntryRef → EntryRef → EntryRef → Prop
  | [], q, z => q = z
  | x :: l, q, z => x = q ∧ t.live x = true ∧ Run t l (t.entryOf x).next z

theorem run_append {t : State} : ∀ {l₁ l₂ : List EntryRef} {q m z : EntryRef},
    Run t l₁ q m → Run t l₂ m z → Run t (l₁ ++ l₂) q z
  | [], _, _, _, _, h, h' => by cases h; exact h'
  | _ :: _, _, _, _, _, ⟨h1, h2, h3⟩, h' => ⟨h1, h2, run_append h3 h'⟩

theorem run_split {t : State} : ∀ {l₁ l₂ : List EntryRef} {q z : EntryRef},
    Run t (l₁ ++ l₂) q z → ∃ m, Run t l₁ q m ∧ Run t l₂ m z
  | [], _, _, _, h => ⟨_, rfl, h⟩
  | _ :: _, _, _, _, ⟨h1, h2, h3⟩ => by
    obtain ⟨m, hm, hm'⟩ := run_split h3; exact ⟨m, ⟨h1, h2, hm⟩, hm'⟩

theorem run_live {t : State} : ∀ {l : List EntryRef} {q z x : EntryRef}, Run t l q z → x ∈ l →
    t.live x = true
  | _ :: _, _, _, _, ⟨_, h2, h3⟩, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h2
    · exact run_live h3 hx

theorem run_next {t : State} : ∀ {l : List EntryRef} {q z x : EntryRef}, Run t l q z → x ∈ l →
    (t.entryOf x).next ∈ l ∨ (t.entryOf x).next = z
  | [_], _, _, _, ⟨rfl, _, h3⟩, hx => by
    rw [List.mem_singleton.1 hx]; exact Or.inr h3
  | _ :: y :: l, _, _, _, ⟨rfl, _, h3⟩, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Or.inl (by rw [← h3.1]; simp)
    · rcases run_next h3 hx with h | h
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · exact Or.inr h

theorem run_keep {s t : State} : ∀ {l : List EntryRef} {q z : EntryRef}, Run s l q z →
    (∀ x ∈ l, t.live x = true ∧ (t.entryOf x).next = (s.entryOf x).next) → Run t l q z
  | [], _, _, h, _ => h
  | _ :: _, _, _, ⟨h1, _, h3⟩, h => by
    obtain ⟨g1, g2⟩ := h _ List.mem_cons_self
    exact ⟨h1, g1, g2 ▸ run_keep h3 fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

theorem chainFrom_run {t : State} : ∀ {l : List EntryRef} {q z : EntryRef} {n : Nat}, Run t l q z →
    t.live z = false → l.length ≤ n → t.chainFrom q n = l
  | [], _, _, _, h, hz, _ => by cases h; exact chainFrom_of_not_live hz _
  | _ :: _, _, _, n + 1, ⟨rfl, h2, h3⟩, hz, hn => by
    rw [chainFrom_of_live h2, chainFrom_run h3 hz (by simpa using hn)]
  | _ :: _, _, _, 0, _, _, hn => by simp at hn

theorem run_of_chain {t : State} (hl : t.LinksMatch) (q : EntryRef) :
    ∃ z, Run t (t.chainFrom q t.filledCount) q z ∧ t.live z = false := by
  suffices h : ∀ n q, t.chainFrom q (n + 1) = t.chainFrom q n →
      ∃ z, Run t (t.chainFrom q n) q z ∧ t.live z = false from
    h _ q (chainFrom_succ_of_length (length_chainFrom_le_filled hl (Nat.le_refl _) q))
  intro n
  induction n with
  | zero =>
    intro q h
    refine ⟨q, rfl, ?_⟩
    cases hq : t.live q
    · rfl
    · rw [chainFrom_of_live hq] at h; cases h
  | succ n ih =>
    intro q h
    cases hq : t.live q
    · exact ⟨q, by rw [chainFrom_of_not_live hq]; rfl, hq⟩
    · rw [chainFrom_of_live hq, chainFrom_of_live hq] at h
      obtain ⟨z, hz, hz'⟩ := ih _ (List.cons.inj h).2
      exact ⟨z, by rw [chainFrom_of_live hq]; exact ⟨rfl, hq, hz⟩, hz'⟩

theorem pairwise_zipIdx {α : Type} : ∀ (l : List α) (k : Nat),
    (l.zipIdx k).Pairwise (fun a b => a.2 < b.2)
  | [], _ => List.Pairwise.nil
  | x :: l, k => by
    rw [List.zipIdx_cons, List.pairwise_cons]
    refine ⟨fun b hb => ?_, pairwise_zipIdx l (k + 1)⟩
    have := List.le_snd_of_mem_zipIdx hb; simp only at this ⊢; omega

/-- On a well-formed state, the children of an entry are listed once each. -/
theorem childrenOf_nodup {s : State} (hw : s.WellFormed) (r : EntryRef) : (s.childrenOf r).Nodup := by
  have hc : s.cells.Pairwise
      (fun c c' => c.process < c'.process ∨ (c.process = c'.process ∧ c.slot < c'.slot)) := by
    unfold State.cells
    rw [List.pairwise_flatMap]
    refine ⟨fun a _ => ?_, (pairwise_zipIdx s.tables 0).imp fun h x hx y hy => ?_⟩
    · rw [List.pairwise_map]; exact (pairwise_zipIdx a.1 0).imp fun h => Or.inr ⟨rfl, h⟩
    · simp only [List.mem_map] at hx hy
      obtain ⟨_, _, rfl⟩ := hx; obtain ⟨_, _, rfl⟩ := hy; exact Or.inl h
  unfold State.childrenOf State.filledCells
  show List.Pairwise _ _
  rw [List.pairwise_map]
  refine ((hc.filter _).filter _).imp_of_mem fun hc1 hc2 h href => ?_
  simp only [List.mem_filter] at hc1 hc2
  have n1 := cell_ref_names hw hc1.1.1; have n2 := cell_ref_names hw hc2.1.1
  rw [href] at n1; omega

/-- On a state whose children are listed, every child is in the chain. -/
theorem mem_children {s : State} (hl : s.LinksMatch) (hch : s.ChildrenListed)
    {y x : EntryRef} (hy : s.live y = true) (hx : x ∈ s.childrenOf y) : x ∈ s.children y := by
  obtain ⟨c, -, hf, hc, hcr, -⟩ := live_cell hy
  obtain ⟨h1, h2, -⟩ := childrenOk_iff.1 (hch _ hc hf)
  rw [hcr] at h1 h2
  refine Decidable.byContradiction fun hn => ?_
  have := (chainFrom_nodup hl _ (Nat.le_succ _) _).length_le_of_subset
    (l₂ := (s.childrenOf y).erase x) fun z hz => (List.mem_erase_of_ne (by
      rintro rfl; exact hn hz)).2 (h2 z hz)
  rw [List.length_erase_of_mem hx] at this
  unfold State.children at h1
  have : 0 < (s.childrenOf y).length := List.length_pos_of_mem hx
  omega

namespace Ctx

variable {s : State} {p i : Nat} {e : Entry}

theorem tkeep (hc : Ctx s p i e) {x : EntryRef} (hx : s.live x = true) (hxE : x ≠ e.ref p i)
    (hxL : ¬(s.live e.firstChild = true ∧ x = e.lastChild))
    (hxP : ¬(s.live e.previous = true ∧ x = e.previous)) :
    (delState s p i e).live x = true ∧ ((delState s p i e).entryOf x).next = (s.entryOf x).next :=
  ⟨hc.live_T.2 ⟨hx, hxE⟩, by rw [hc.entryOf_del hx hxE, rmEntry_next, ite_eq_right hxL, ite_eq_right hxP]⟩

theorem near_mem (hc : Ctx s p i e) {q x : EntryRef} (h : x ∈ s.chainFrom q s.filledCount) :
    s.nearest (s.entryOf x).path = s.nearest (s.entryOf q).path :=
  nearest_of_mem_chainFrom hc.links h

theorem P_mem (hc : Ctx s p i e) {l : List EntryRef} {q z : EntryRef} (hr : Run s l q z)
    (hz : s.live z = false) (hP : s.live e.previous = true) (hm : e.previous ∈ l) : e.ref p i ∈ l := by
  rcases run_next hr hm with h | h
  · rwa [hc.P_next hP] at h
  · rw [hc.P_next hP] at h; rw [← h, hc.live] at hz; cases hz

/-- The walk after the last child of `E`, or after `E` without children: the
siblings from the next sibling of `E`. -/
theorem runAfter (hc : Ctx s p i e) : ∃ w, Run (delState s p i e) (s.chainFrom e.next s.filledCount)
    (s.liveOr e.next) w ∧ (delState s p i e).live w = false := by
  cases hN : s.live e.next
  · rw [chainFrom_of_not_live hN, show s.liveOr e.next = .none by simp [State.liveOr, hN]]
    exact ⟨.none, rfl, not_live_none _⟩
  obtain ⟨z, hr, hz⟩ := run_of_chain hc.links e.next
  refine ⟨z, ?_, hc.nt hz⟩
  rw [liveOr_of_live hN]
  refine run_keep hr fun x hx => hc.tkeep (live_of_mem_chainFrom hx) ?_ ?_ ?_
  · rintro rfl; have := hc.fE.acyclic; rw [List.contains_iff_mem.2 hx] at this; cases this
  · rintro ⟨hF, rfl⟩
    have := hc.near_mem hx
    rw [(hc.L_facts (hc.L_live hF)).2, (hc.N_prev hN).2] at this; exact hc.a_ne this.symm
  · rintro ⟨hP, rfl⟩
    have := hc.P_mem hr hz hP hx
    have h2 := hc.fE.acyclic; rw [List.contains_iff_mem.2 this] at h2; cases h2

theorem near_N_mem (hc : Ctx s p i e) {x : EntryRef} (hx : x ∈ s.chainFrom e.next s.filledCount) :
    s.nearest (s.entryOf x).path = s.nearest e.path := by
  rw [hc.near_mem hx, (hc.N_prev (live_of_mem_chainFrom_head hx)).2]

/-- The walk through the children of `E`, ending at its next sibling. -/
theorem runC (hc : Ctx s p i e) (hF : s.live e.firstChild = true) :
    ∃ C', s.children (e.ref p i) = C' ++ [e.lastChild] ∧
      Run (delState s p i e) (C' ++ [e.lastChild]) e.firstChild (s.liveOr e.next) := by
  obtain ⟨-, -, hlast⟩ := childrenOk_iff.1 (hc.children _ hc.mem hc.filled)
  have hch : s.children (e.ref p i) = s.chainFrom e.firstChild s.filledCount := by
    unfold State.children; rw [hc.entryOf]
  change (s.children (e.ref p i)).getLast?.getD .none = (s.entryOf (e.ref p i)).lastChild at hlast
  rw [hc.entryOf, hch] at hlast
  obtain ⟨z, hr, hz⟩ := run_of_chain hc.links e.firstChild
  cases hg : (s.chainFrom e.firstChild s.filledCount).getLast? with
  | none =>
    rw [List.getLast?_eq_none_iff] at hg
    have := hc.mem_chain 1 (q := e.firstChild) (z := e.firstChild) (by
      rw [chainFrom_of_live hF]; simp)
    rw [hg] at this; cases this
  | some w =>
    rw [hg] at hlast; simp only [Option.getD_some] at hlast; subst hlast
    obtain ⟨C', hC⟩ := List.getLast?_eq_some_iff.1 hg
    refine ⟨C', by rw [hch, hC], ?_⟩
    have hnd := chainFrom_nodup hc.links _ (Nat.le_succ _) e.firstChild
    rw [hC] at hr hnd
    obtain ⟨m, hr1, hr2⟩ := run_split hr
    obtain ⟨rfl, -, -⟩ := hr2
    refine run_append (run_keep hr1 fun x hx => ?_) ⟨rfl, hc.live_T.2 ⟨hc.L_live hF,
      hc.L_ne (hc.L_live hF)⟩, hc.TnL hF⟩
    have hxm : x ∈ s.chainFrom e.firstChild s.filledCount := by rw [hC]; simp [hx]
    have hxn := hc.near_mem hxm
    rw [(hc.F_facts hF).2] at hxn
    refine hc.tkeep (live_of_mem_chainFrom hxm) ?_ ?_ ?_
    · rintro rfl; rw [hc.entryOf] at hxn; exact hc.a_ne hxn
    · rintro ⟨-, rfl⟩; exact (List.nodup_append.1 hnd).2.2 _ hx _ (List.mem_singleton_self _) rfl
    · rintro ⟨hP, rfl⟩; rw [hc.near_P hP] at hxn; exact hc.a_ne hxn

theorem nodup_splice {A B C : List EntryRef} {x : EntryRef} (h : (A ++ x :: B).Nodup) (hC : C.Nodup)
    (hd : ∀ c ∈ C, c ∉ A ∧ c ∉ B) : (A ++ (C ++ B)).Nodup := by
  rw [List.nodup_append, List.nodup_cons] at h
  obtain ⟨hA, ⟨-, hB⟩, hAB⟩ := h
  rw [List.nodup_append, List.nodup_append]
  refine ⟨hA, ⟨hC, hB, fun c hc b hb h' => (hd c hc).2 (h' ▸ hb)⟩, fun a ha y hy => ?_⟩
  rcases List.mem_append.1 hy with hy | hy
  · rintro rfl; exact (hd _ hy).1 ha
  · exact hAB a ha y (List.mem_cons_of_mem _ hy)

/-- The walk after the deletion from a live reference but `E`: no repeats, the
siblings but `E`, the children of `E` in its place, the siblings after them. -/
theorem trun (hc : Ctx s p i e) {q : EntryRef} (hq : s.live q = true) (hqE : q ≠ e.ref p i) :
    ∃ l w, Run (delState s p i e) l q w ∧ (delState s p i e).live w = false ∧ l.Nodup ∧
      (∀ x ∈ s.chainFrom q s.filledCount, x ≠ e.ref p i → x ∈ l) ∧
      (e.ref p i ∈ s.chainFrom q s.filledCount → ∀ x ∈ s.children (e.ref p i), x ∈ l) ∧
      (s.live e.firstChild = true → e.lastChild ∈ s.chainFrom q s.filledCount →
        ∀ x ∈ s.chainFrom e.next s.filledCount, x ∈ l) := by
  obtain ⟨z, hS, hz⟩ := run_of_chain hc.links q
  have hnd := chainFrom_nodup hc.links _ (Nat.le_succ _) q
  have hlen := length_chainFrom_le s q s.filledCount
  obtain ⟨w, hB, hw⟩ := hc.runAfter
  have hBnd := chainFrom_nodup hc.links _ (Nat.le_succ _) e.next
  have hPS : s.live e.previous = true → e.previous ∈ s.chainFrom q s.filledCount →
      e.ref p i ∈ s.chainFrom q s.filledCount := fun hP hm => hc.P_mem hS hz hP hm
  have hch : s.children (e.ref p i) = s.chainFrom e.firstChild s.filledCount := by
    unfold State.children; rw [hc.entryOf]
  by_cases hE : e.ref p i ∈ s.chainFrom q s.filledCount
  · obtain ⟨A, B, hAB⟩ := List.append_of_mem hE
    have hqa : s.nearest (s.entryOf q).path = s.nearest e.path := by
      rw [← hc.near_mem hE, hc.entryOf]
    rw [hAB] at hS hnd hlen
    obtain ⟨m, hA, ⟨rfl, -, hB'⟩⟩ := run_split hS
    rw [hc.entryOf] at hB'
    have hBeq : s.chainFrom e.next s.filledCount = B :=
      chainFrom_run hB' hz (by simp at hlen; omega)
    rcases List.eq_nil_or_concat A with rfl | ⟨A', P', rfl⟩
    · cases hA; exact absurd rfl hqE
    simp only [List.concat_eq_append] at hA hnd hAB
    obtain ⟨m', hA', ⟨rfl, hP', hP'n⟩⟩ := run_split hA
    have hPP : e.previous = P' := by
      have f := (lf_of_live hc.links hP').next
      rw [hP'n, hc.live, hc.entryOf] at f
      rcases f with f | f
      · cases f
      · exact f.1
    subst hPP
    have hmemS : ∀ x, x ∈ A' ++ [e.previous] ++ e.ref p i :: B → s.nearest (s.entryOf x).path =
        s.nearest e.path := fun x hx => by rw [hc.near_mem (hAB ▸ hx), hqa]
    have hnd1 := List.nodup_append.1 hnd
    have hTP : Run (delState s p i e) [e.previous] e.previous
        (if s.live e.firstChild = true then e.firstChild else s.liveOr e.next) :=
      ⟨rfl, hc.live_T.2 ⟨hP', hc.P_ne hP'⟩, hc.TnP hP'⟩
    have hTA : Run (delState s p i e) A' q e.previous := run_keep hA' fun x hx => by
      have hx1 : x ∈ A' ++ [e.previous] := List.mem_append_left _ hx
      refine hc.tkeep (run_live hA' hx) ?_ ?_ ?_
      · rintro rfl; exact hnd1.2.2 _ hx1 _ List.mem_cons_self rfl
      · rintro ⟨hF, rfl⟩
        have := hmemS _ (List.mem_append_left _ hx1)
        rw [(hc.L_facts (hc.L_live hF)).2] at this; exact hc.a_ne this.symm
      · rintro ⟨-, rfl⟩
        exact (List.nodup_append.1 hnd1.1).2.2 _ hx _ (List.mem_singleton_self _) rfl
    have hmem : ∀ x ∈ s.chainFrom q s.filledCount, x ≠ e.ref p i → x ∈ A' ++ [e.previous] ∨ x ∈ B :=
      fun x hx hxE => by
        rw [hAB] at hx
        rcases List.mem_append.1 hx with hx | hx
        · exact Or.inl hx
        · rcases List.mem_cons.1 hx with rfl | hx
          · exact absurd rfl hxE
          · exact Or.inr hx
    rw [hBeq] at hB
    by_cases hF : s.live e.firstChild = true
    · obtain ⟨C', hC, hTC⟩ := hc.runC hF
      rw [ite_eq_left hF] at hTP
      have hCn : ∀ x ∈ C' ++ [e.lastChild], s.nearest (s.entryOf x).path = e.ref p i := by
        intro x hx; rw [← hC, hch] at hx; rw [hc.near_mem hx, (hc.F_facts hF).2]
      refine ⟨A' ++ [e.previous] ++ (C' ++ [e.lastChild] ++ B), w,
        run_append (run_append hTA hTP) (run_append hTC hB), hw, ?_, ?_, ?_, ?_⟩
      · refine nodup_splice hnd
          (by rw [← hC, hch]; exact chainFrom_nodup hc.links _ (Nat.le_succ _) _) fun c hcm => ?_
        have h1 := hCn c hcm
        exact ⟨fun h => hc.a_ne ((hmemS c (List.mem_append_left _ h)).symm.trans h1),
          fun h => hc.a_ne ((hmemS c (List.mem_append_right _ (List.mem_cons_of_mem _ h))).symm.trans h1)⟩
      · intro x hx hxE
        rcases hmem x hx hxE with h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ (List.mem_append_right _ h)
      · intro _ x hx; rw [hC] at hx; exact List.mem_append_right _ (List.mem_append_left _ hx)
      · intro _ hL; exfalso
        have := hc.near_mem hL; rw [(hc.L_facts (hc.L_live hF)).2, hqa] at this; exact hc.a_ne this.symm
    · rw [ite_eq_right hF] at hTP
      refine ⟨A' ++ [e.previous] ++ B, w, run_append (run_append hTA hTP) hB, hw, ?_, ?_, ?_, ?_⟩
      · simpa using nodup_splice (C := []) hnd List.nodup_nil (fun _ h => by cases h)
      · intro x hx hxE
        rcases hmem x hx hxE with h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ h
      · intro _ x hx; rw [hch, chainFrom_of_not_live (Bool.eq_false_iff.2 hF)] at hx; cases hx
      · intro h; exact absurd h hF
  · by_cases hL : s.live e.firstChild = true ∧ e.lastChild ∈ s.chainFrom q s.filledCount
    · obtain ⟨hF, hLm⟩ := hL
      obtain ⟨A, B, hAB⟩ := List.append_of_mem hLm
      rw [hAB] at hS hnd
      obtain ⟨m, hA, ⟨rfl, -, hB'⟩⟩ := run_split hS
      have hB0 : B = [] := by
        cases B with
        | nil => rfl
        | cons b B =>
          have h1 := hB'.2.1
          rw [hB'.1] at h1
          have h2 := nn h1; rw [(hc.L_facts (hc.L_live hF)).1] at h2; cases h2
      subst hB0
      have hSn : ∀ x ∈ A ++ [e.lastChild], s.nearest (s.entryOf x).path = e.ref p i :=
        fun x hx => by
          rw [hc.near_mem (hAB ▸ hx), ← hc.near_mem hLm, (hc.L_facts (hc.L_live hF)).2]
      have hTA : Run (delState s p i e) A q e.lastChild := run_keep hA fun x hx => by
        refine hc.tkeep (run_live hA hx) ?_ ?_ ?_
        · rintro rfl; exact hE (hAB ▸ List.mem_append_left _ hx)
        · rintro ⟨-, rfl⟩
          exact (List.nodup_append.1 hnd).2.2 _ hx _ (List.mem_singleton_self _) rfl
        · rintro ⟨hP, rfl⟩; exact hE (hPS hP (hAB ▸ List.mem_append_left _ hx))
      refine ⟨A ++ [e.lastChild] ++ s.chainFrom e.next s.filledCount, w,
        run_append (run_append hTA ⟨rfl, hc.live_T.2 ⟨hc.L_live hF, hc.L_ne (hc.L_live hF)⟩,
          hc.TnL hF⟩) hB, hw, ?_, ?_, fun h => absurd h hE, fun _ _ x hx => List.mem_append_right _ hx⟩
      · refine List.nodup_append.2 ⟨hnd, hBnd, fun x hx y hy hxy => hc.a_ne ?_⟩
        rw [← hSn x hx, hxy, hc.near_N_mem hy]
      · intro x hx _; rw [hAB] at hx; exact List.mem_append_left _ hx
    · refine ⟨_, z, run_keep hS fun x hx => hc.tkeep (live_of_mem_chainFrom hx) ?_ ?_ ?_, hc.nt hz,
        hnd, fun x hx _ => hx, fun h => absurd h hE, fun hF hLm => absurd ⟨hF, hLm⟩ hL⟩
      · rintro rfl; exact hE hx
      · rintro ⟨hF, rfl⟩; exact hL ⟨hF, hx⟩
      · rintro ⟨hP, rfl⟩; exact hE (hPS hP hx)

end Ctx

/-- On a state whose children are listed, the last child of a live entry is
none or live. -/
theorem lc_none_or_live {s : State} (hch : s.ChildrenListed) {y : EntryRef}
    (hy : s.live y = true) :
    (s.entryOf y).lastChild = .none ∨ s.live (s.entryOf y).lastChild = true := by
  obtain ⟨d, -, hdf, hd, hdr, -⟩ := live_cell hy
  have hg := (childrenOk_iff.1 (hch _ hd hdf)).2.2
  rw [hdr] at hg
  cases hgl : (s.children y).getLast? with
  | none => rw [hgl] at hg; exact Or.inl hg.symm
  | some z =>
    rw [hgl] at hg; simp only [Option.getD_some] at hg
    rw [← hg]; exact Or.inr (live_of_mem_chainFrom (List.mem_of_getLast? hgl))

theorem length_le_filled {t : State} {l : List EntryRef} (hnd : l.Nodup)
    (hl : ∀ x ∈ l, t.live x = true) : l.length ≤ t.filledCount := by
  have hsub : l ⊆ t.filledCells.map Cell.ref := by
    intro x hx
    obtain ⟨e, -, hf, hc, href, -⟩ := live_cell (hl x hx)
    exact List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hc, hf⟩, href⟩
  have := hnd.length_le_of_subset hsub
  rwa [List.length_map, State.filledCells, ← List.countP_eq_length_filter,
    ← filledCount_cells] at this

theorem mem_childrenOf_of_live {t : State} {x r : EntryRef} (hx : t.live x = true)
    (h : t.nearest (t.entryOf x).path = r) : x ∈ t.childrenOf r := by
  obtain ⟨d, -, hf, hd, hr, he⟩ := live_cell hx
  exact CapTableLemmas.mem_childrenOf.2 ⟨_, hd, hf, by show t.nearest d.path = r; rw [← he]; exact h, hr⟩

/-- The children check of a live entry from the links, its children by
descendants in its chain, and its last child none or live. -/
theorem childrenOk_of {t : State} (hl : t.LinksMatch) (hw : t.WellFormed) {y : EntryRef}
    (hy : t.live y = true) (hsub : ∀ x ∈ t.childrenOf y, x ∈ t.children y)
    (hlc : (t.entryOf y).lastChild = .none ∨ t.live (t.entryOf y).lastChild = true) :
    (t.children y).length = (t.childrenOf y).length ∧ (∀ x ∈ t.children y, x ∈ t.childrenOf y) ∧
      (t.children y).getLast?.getD .none = (t.entryOf y).lastChild := by
  have hsup : ∀ x ∈ t.children y, x ∈ t.childrenOf y := fun x hx =>
    mem_childrenOf_of_live (live_of_mem_chainFrom hx) (nearest_of_mem_children hl hy hx)
  have hn1 : (t.children y).Nodup := chainFrom_nodup hl _ (Nat.le_succ _) _
  refine ⟨Nat.le_antisymm (hn1.length_le_of_subset hsup)
    ((childrenOf_nodup hw y).length_le_of_subset hsub), hsup, ?_⟩
  cases hg : (t.children y).getLast? with
  | none =>
    rcases hlc with h | h
    · rw [h]; rfl
    · have f := (lf_of_live hl hy).last
      rw [h] at f
      rcases f with f | ⟨-, f⟩
      · cases f
      · have := hsub _ (mem_childrenOf_of_live h f)
        rw [List.getLast?_eq_none_iff] at hg; rw [hg] at this; cases this
  | some z =>
    obtain ⟨C, hC⟩ := List.getLast?_eq_some_iff.1 hg
    have hz : z ∈ t.children y := by rw [hC]; simp
    obtain ⟨w, hr, hw'⟩ := run_of_chain hl (t.entryOf y).firstChild
    change Run t (t.children y) _ w at hr
    rw [hC] at hr
    obtain ⟨m, -, hzm, hzl, hzn⟩ := run_split hr
    subst hzm
    have h1 := live_or_isNone (lf_of_live hl hzl).nextLive (by rw [show _ = w from hzn]; exact hw')
    have fz := (lf_of_live hl hzl).tail
    rw [nearest_of_mem_children hl hy hz, (live_iff.1 hy).1, h1] at fz
    rcases fz with (f | f) | f
    · cases f
    · cases f
    · exact f.symm

namespace Ctx

variable {s : State} {p i : Nat} {e : Entry}

theorem tchain (hc : Ctx s p i e) {q : EntryRef} (hq : s.live q = true) (hqE : q ≠ e.ref p i) :
    (∀ x ∈ s.chainFrom q s.filledCount, x ≠ e.ref p i →
        x ∈ (delState s p i e).chainFrom q (delState s p i e).filledCount) ∧
      (e.ref p i ∈ s.chainFrom q s.filledCount → ∀ x ∈ s.children (e.ref p i),
        x ∈ (delState s p i e).chainFrom q (delState s p i e).filledCount) ∧
      (s.live e.firstChild = true → e.lastChild ∈ s.chainFrom q s.filledCount →
        ∀ x ∈ s.chainFrom e.next s.filledCount,
          x ∈ (delState s p i e).chainFrom q (delState s p i e).filledCount) := by
  obtain ⟨l, w, hr, hw, hnd, h1, h2, h3⟩ := hc.trun hq hqE
  rw [chainFrom_run hr hw (length_le_filled hnd fun x hx => run_live hr hx)]
  exact ⟨h1, h2, h3⟩

theorem acyclic_del (hc : Ctx s p i e) {y : EntryRef} (hy : s.live y = true) (hne : y ≠ e.ref p i) :
    ((delState s p i e).chainFrom ((delState s p i e).entryOf y).next
      (delState s p i e).filledCount).contains y = false := by
  obtain ⟨l, w, hr, hw, hnd, -⟩ := hc.trun hy hne
  have hlen := length_le_filled hnd fun x hx => run_live hr hx
  cases l with
  | nil =>
    have : (delState s p i e).live y = true := hc.live_T.2 ⟨hy, hne⟩
    rw [show y = w from hr, hw] at this; cases this
  | cons x l =>
    obtain ⟨rfl, -, hr'⟩ := hr
    rw [chainFrom_run hr' hw (by simp at hlen; omega)]
    cases h : l.contains x
    · rfl
    · exact absurd (List.contains_iff_mem.1 h) (List.nodup_cons.1 hnd).1

theorem linksMatch_del (hc : Ctx s p i e) : (delState s p i e).LinksMatch := by
  intro c hcm hf
  obtain ⟨hy, hne, -⟩ := hc.filled_del hcm hf
  rw [linkOk_iff, lf_iff, ← entryOf_cell_ref hc.wellFormed_del hcm]
  exact ⟨hc.prevLive_del hy hne, hc.nextLive_del hy hne, hc.firstLive_del hy hne,
    hc.lastLive_del hy hne, hc.prev_del hy hne, hc.next_del hy hne, hc.ends_del hy hne,
    hc.first_del hy hne, hc.last_del hy hne, hc.head_del hy hne, hc.tail_del hy hne,
    hc.acyclic_del hy hne⟩

theorem lc_del (hc : Ctx s p i e) {y : EntryRef} (hy : s.live y = true) (hne : y ≠ e.ref p i) :
    ((delState s p i e).entryOf y).lastChild = .none ∨
      (delState s p i e).live ((delState s p i e).entryOf y).lastChild = true := by
  rw [hc.entryOf_del hy hne, rmEntry_lastChild]
  split
  · split
    · rename_i hF
      exact Or.inr (hc.live_T.2 ⟨hc.L_live hF, hc.L_ne (hc.L_live hF)⟩)
    · cases hP : s.live e.previous
      · left; simp [State.liveOr, hP]
      · right; rw [liveOr_of_live hP]; exact hc.live_T.2 ⟨hP, hc.P_ne hP⟩
  · rename_i h1
    obtain ⟨d, -, hdf, hd, hdr, -⟩ := live_cell hy
    have hg := (childrenOk_iff.1 (hc.children _ hd hdf)).2.2
    rw [hdr] at hg
    cases hgl : (s.children y).getLast? with
    | none => rw [hgl] at hg; exact Or.inl hg.symm
    | some z =>
      rw [hgl] at hg; simp only [Option.getD_some] at hg
      rw [← hg]
      have hz : z ∈ s.children y := List.mem_of_getLast? hgl
      refine Or.inr (hc.live_T.2 ⟨live_of_mem_chainFrom hz, fun hzE => h1 ⟨?_, ?_⟩⟩)
      · have f := (lf_of_live hc.links hy).last
        rw [← hg, hzE, hc.live, hc.entryOf] at f
        rcases f with f | f
        · cases f
        · cases hN : s.live e.next
          · rfl
          · have := nn hN; rw [f.1] at this; cases this
      · have := nearest_of_mem_children hc.links hy hz
        rw [hzE, hc.entryOf] at this; exact this.symm

theorem fc_ne (hc : Ctx s p i e) {y : EntryRef} (hy : s.live y = true)
    (h : ¬(s.live e.previous = false ∧ y = s.nearest e.path)) :
    (s.entryOf y).firstChild ≠ e.ref p i := by
  intro hq
  have f := (lf_of_live hc.links hy).first
  rw [hq, hc.live, hc.entryOf] at f
  rcases f with f | ⟨f1, f2⟩
  · cases f
  · refine h ⟨?_, f2.symm⟩
    cases hP : s.live e.previous
    · rfl
    · have := nn hP; rw [f1] at this; cases this

theorem L_mem (hc : Ctx s p i e) (hF : s.live e.firstChild = true) :
    e.lastChild ∈ s.chainFrom e.firstChild s.filledCount := by
  obtain ⟨C', hC, -⟩ := hc.runC hF
  have hch : s.children (e.ref p i) = s.chainFrom e.firstChild s.filledCount := by
    unfold State.children; rw [hc.entryOf]
  rw [← hch, hC]; simp

theorem sub_del (hc : Ctx s p i e) {y : EntryRef} (hy : s.live y = true) (hne : y ≠ e.ref p i) :
    ∀ x ∈ (delState s p i e).childrenOf y, x ∈ (delState s p i e).children y := by
  intro x hx
  obtain ⟨d, hd, hdf, hdn, rfl⟩ := CapTableLemmas.mem_childrenOf.1 hx
  obtain ⟨hxl, hxE, -⟩ := hc.filled_del hd hdf
  rw [← entryOf_cell_ref hc.wellFormed_del hd, hc.tnear hxl hxE] at hdn
  have hxc : ∀ r, s.live r = true → s.nearest (s.entryOf d.ref).path = r →
      d.ref ∈ s.chainFrom (s.entryOf r).firstChild s.filledCount :=
    fun r hr h => mem_children hc.links hc.children hr (mem_childrenOf_of_live hxl h)
  unfold State.children
  rw [hc.entryOf_del hy hne, rmEntry_firstChild]
  split
  · rename_i h1
    have hEa : (s.entryOf y).firstChild = e.ref p i := by
      rcases hc.fE.head with (f | f) | f
      · rw [live_or_isNone hc.fE.prevLive h1.1] at f; cases f
      · rw [← h1.2, (live_iff.1 hy).1] at f; cases f
      · rw [h1.2]; exact f
    have hsa : ∀ z ∈ s.chainFrom (s.entryOf y).firstChild s.filledCount, z ≠ e.ref p i →
        z ∈ s.chainFrom e.next s.filledCount := by
      intro z hz hzE
      rw [hEa] at hz
      cases hfc : s.filledCount with
      | zero => rw [hfc] at hz; cases hz
      | succ n =>
        rw [hfc, chainFrom_of_live hc.live, hc.entryOf] at hz
        rcases List.mem_cons.1 hz with h | hz
        · exact absurd h hzE
        · rw [← hfc]; exact List.contains_iff_mem.1 (hc.mem_chain n hz)
    split
    · rename_i hF
      obtain ⟨t1, -, t3⟩ := hc.tchain hF (hc.F_ne hF)
      split at hdn
      · rename_i hn
        have := hxc _ hc.live hn; rw [hc.entryOf] at this
        exact t1 _ this hxE
      · exact t3 hF (hc.L_mem hF) _ (hsa _ (hxc _ hy hdn) hxE)
    · rename_i hF
      split at hdn
      · rename_i hn
        have := hxc _ hc.live hn
        rw [hc.entryOf, chainFrom_of_not_live (Bool.eq_false_iff.2 hF)] at this; cases this
      · have hm := hsa _ (hxc _ hy hdn) hxE
        rw [liveOr_of_live (live_of_mem_chainFrom_head hm)]
        exact (hc.tchain (live_of_mem_chainFrom_head hm) hc.N_ne).1 _ hm hxE
  · rename_i h1
    have hq := hc.fc_ne hy h1
    split at hdn
    · rename_i hn
      subst hdn
      have hE : e.ref p i ∈ s.chainFrom (s.entryOf (s.nearest e.path)).firstChild s.filledCount :=
        mem_children hc.links hc.children hy (mem_childrenOf_of_live hc.live (by rw [hc.entryOf]))
      have := hxc _ hc.live hn; rw [hc.entryOf] at this
      exact (hc.tchain (live_of_mem_chainFrom_head hE) hq).2.1 hE _
        (by unfold State.children; rw [hc.entryOf]; exact this)
    · have hm := hxc _ hy hdn
      exact (hc.tchain (live_of_mem_chainFrom_head hm) hq).1 _ hm hxE

theorem childrenListed_del (hc : Ctx s p i e) : (delState s p i e).ChildrenListed := by
  intro c hcm hf
  obtain ⟨hy, hne, -⟩ := hc.filled_del hcm hf
  rw [childrenOk_iff]
  exact childrenOk_of hc.linksMatch_del hc.wellFormed_del (hc.live_T.2 ⟨hy, hne⟩)
    (hc.sub_del hy hne) (hc.lc_del hy hne)

end Ctx

end Krepi.Proofs.Capabilities.RemoveChainLemmas
