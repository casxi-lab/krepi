module

public import Krepi.Proofs.Vm.Refinement.PoolWordsLemmas
public import Krepi.Proofs.Vm.Refinement.LinksLemmas
public import Krepi.Proofs.Vm.PoolLemmas
public import Krepi.Proofs.Vm.SlotLemmas
import Mathlib.Util.CountHeartbeats

/-!
# VM: the take of a frame from the page pool

- `Sound`, what the proofs take from the invariants on the pool alone, and what follows from it:
  each frame is free or on one chain, once, its number is not the link of no frame, and its
  address fits 64 bits.
- `hold`: `HoldWords` is what it leaves of the words, and `HoldWords.repr` says that the pool then
  stands for that of `Pool.take`.
- `take_committed`, whose loop is as many takes as it is given pages.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Vm
open Krepi.Spec.Vm
open Krepi.Spec.PageTables (PAGE_SIZE)
open Krepi.Statements Krepi.Statements.Vm
open Krepi.Proofs.Objects.Refinement
open Krepi.Proofs.Vm.PoolLemmas (getD_modify)
open Krepi.Proofs.Vm.SlotLemmas (Frames frame_of_chain frame_of_stack holds_iff)
open Krepi.Proofs.Vm.Refinement.TryLemmas
open Krepi.Proofs.Vm.Refinement.RowsLemmas (linked_iff linked_splice)

namespace Krepi.Proofs.Vm.Refinement.PoolLemmas

variable {p : vm.Pool} {P : Pool} {i f : Nat}

/-! ## The frames of a pool -/

/-- The frames of the chains, before and after a change of that of slot `i`: those of the other
chains stay beside it. -/
theorem flatMap_modify (g : List Holding → List Holding) : ∀ (l : List (List Holding)) (i : Nat),
    i < l.length → ∃ r : List Nat,
      (l.flatMap (·.map (·.frame))).Perm ((l.getD i []).map (·.frame) ++ r) ∧
        ((l.modify i g).flatMap (·.map (·.frame))).Perm ((g (l.getD i [])).map (·.frame) ++ r)
  | c :: l, 0, _ => by
    refine ⟨l.flatMap (·.map (·.frame)), ?_, ?_⟩
    · rw [List.flatMap_cons, List.getD_cons_zero]
    · change ((g c :: l).flatMap _).Perm _
      rw [List.flatMap_cons, List.getD_cons_zero]
  | c :: l, i + 1, h => by
    obtain ⟨r, h1, h2⟩ := flatMap_modify g l i (Nat.lt_of_succ_lt_succ h)
    refine ⟨c.map (·.frame) ++ r, ?_, ?_⟩
    · rw [List.flatMap_cons, List.getD_cons_succ]
      exact (h1.append_left _).trans (List.perm_append_comm_assoc _ _ _)
    · change ((c :: l.modify i g).flatMap _).Perm _
      rw [List.flatMap_cons, List.getD_cons_succ]
      exact (h2.append_left _).trans (List.perm_append_comm_assoc _ _ _)

/-- What the proofs take from the invariants on the pool alone: its size, its range, and each frame
once, on the stack or on a chain. -/
structure Sound (P : Pool) : Prop where
  small : P.frames ≤ MAX_POOL_PAGES
  within : P.base.toNat + PAGE_SIZE * P.frames ≤ 2 ^ 48
  perm : (P.stack ++ P.chains.flatMap (·.map (·.frame))).Perm (List.range P.frames)

theorem sound_of_holds {s : State} (h : s.Holds) : Sound s.pool := by
  obtain ⟨b, f, -⟩ := holds_iff.mp h
  exact ⟨Nat.le_trans (Nat.le_of_eq b.frames) b.most, b.within, f.perm⟩

/-- A state around the pool, for the lemmas that read of it the frames alone. -/
theorem frames_of_sound (hS : Sound P) : Frames ⟨default, default, P, [], []⟩ :=
  ⟨hS.perm, fun _ _ => by simp [State.contentAt], fun _ hi => absurd hi (Nat.not_lt_zero _)⟩

/-- A chain has each of its frames once; a frame of it is not free and on no other chain. -/
theorem Sound.chain (hS : Sound P) (i : Nat) : ((P.chainAt i).map (·.frame)).Nodup ∧
    ∀ f ∈ (P.chainAt i).map (·.frame), f < P.frames ∧ f ∉ P.stack ∧
      ∀ j, j ≠ i → f ∉ (P.chainAt j).map (·.frame) := by
  refine ⟨?_, fun f hf => frame_of_chain (frames_of_sound hS) hf⟩
  by_cases hi : i < P.chains.length
  · obtain ⟨r, e, -⟩ := flatMap_modify id P.chains i hi
    have hn := ((e.append_left P.stack).symm.trans hS.perm).nodup_iff.mpr List.nodup_range
    rw [List.nodup_append, List.nodup_append] at hn
    exact hn.2.1.1
  · simp [Pool.chainAt, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi)]

/-- The stack has each free frame once, and no chain has one. -/
theorem Sound.free (hS : Sound P) : P.stack.Nodup ∧
    ∀ f ∈ P.stack, f < P.frames ∧ ∀ j, f ∉ (P.chainAt j).map (·.frame) :=
  frame_of_stack (frames_of_sound hS)

/-- A pool whose stack and chain `i` have together the frames that they had. -/
theorem Sound.modify (hS : Sound P) (hi : i < P.chains.length) {g : List Holding → List Holding}
    {l : List Nat} (hp : (l ++ (g (P.chainAt i)).map (·.frame)).Perm
      (P.stack ++ (P.chainAt i).map (·.frame))) :
    Sound { P with stack := l, chains := P.chains.modify i g } := by
  obtain ⟨r, e1, e2⟩ := flatMap_modify g P.chains i hi
  refine ⟨hS.small, hS.within,
    .trans ((e2.append_left l).trans (.trans ?_ (e1.append_left _).symm)) hS.perm⟩
  rw [← List.append_assoc, ← List.append_assoc]
  exact hp.append_right r

theorem chainAt_modify {l : List Nat} {g : List Holding → List Holding} {j : Nat}
    (hi : i < P.chains.length) :
    Pool.chainAt { P with stack := l, chains := P.chains.modify i g } j =
      if j = i then g (P.chainAt i) else P.chainAt j :=
  (getD_modify P.chains i g j).trans (by simp only [hi, and_true, Pool.chainAt])

/-! ## Addresses and links -/

theorem addressOf_eq (h : PoolSizes p P) (f : Nat) : P.addressOf f = p.base.val + 4096 * f := by
  change P.base.toNat + 4096 * f = _
  rw [← h.base_eq, word64_toNat]

theorem Sound.fits (hS : Sound P) (h : PoolSizes p P) :
    p.frames.val ≤ 4194304 ∧ p.base.val + 4096 * p.frames.val ≤ 2 ^ 48 := by
  have h1 : P.frames ≤ 4194304 := hS.small
  have h2 : P.addressOf P.frames ≤ 2 ^ 48 := hS.within
  rw [addressOf_eq h, ← h.frames_eq] at h2
  exact ⟨Nat.le_trans (Nat.le_of_eq h.frames_eq) h1, h2⟩

/-- The address that `address_or_none` gives for the link to a frame of the pool, or to none. -/
theorem link_address (h : PoolSizes p P) (hS : Sound P) {w : Nat} {o : Option Nat}
    (hw : w = o.getD NO_FRAME) (ho : ∀ g, o = some g → g < P.frames) :
    (w ≠ NO_FRAME → p.base.val + 4096 * w < 2 ^ 64) ∧
      (if w = NO_FRAME then none else some (p.base.val + 4096 * w)) = o.map P.addressOf := by
  obtain ⟨h1, h2⟩ := hS.fits h
  have h3 := no_frame_eq
  have h4 := h.frames_eq
  cases o with
  | none =>
    have hw : w = NO_FRAME := hw
    exact ⟨fun c => absurd hw c, ite_eq_left hw⟩
  | some g =>
    have hw : w = g := hw
    have hg := ho g rfl
    refine ⟨fun _ => by omega, (ite_eq_right (by omega)).trans ?_⟩
    rw [Option.map_some, addressOf_eq h, hw]

/-! ## Walks -/

theorem walkFrom_congr {next next' : Nat → Nat} {n f : Nat}
    (h : ∀ x ∈ walkFrom next f n, next' x = next x) : walkFrom next' f n = walkFrom next f n := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [walkFrom] at h ⊢
    rw [h f List.mem_cons_self, ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

/-- The top of a stack that is not empty, and the walk below it. -/
theorem top_eq (hR : PoolRepr p P) {rest : List Nat} (hs : P.stack = f :: rest) :
    p.top.val = f ∧ p.count.val = rest.length + 1 ∧
      walkFrom (nextFrame p) (nextFrame p f) rest.length = rest := by
  have hc := hR.sizes.count_eq
  have h := hR.stack_eq
  rw [hs, List.length_cons] at hc
  rw [hs, hc, walkFrom] at h
  obtain ⟨h1, h2⟩ := List.cons.inj h
  exact ⟨h1, hc, by rw [h1] at h2; exact h2⟩

/-- The head of a chain is one of its frames, or the link of no frame. -/
theorem head_cases {no first : Nat} {next previous : Nat → Nat} {l : List Nat}
    (h : Linked no first next previous l) : first = no ∨ first ∈ l := by
  rw [(linked_iff.mp h).1]
  cases l with
  | nil => exact .inl rfl
  | cons x t => exact .inr List.mem_cons_self

/-- A number put before a walk, whose first number links back to it. -/
theorem linked_cons {no first first' f : Nat} {n n' q q' : Nat → Nat} {l : List Nat}
    (h : Linked no first n q l) (nd : l.Nodup) (h0 : no ∉ l) (hf : first' = f) (h1 : n' f = first)
    (h2 : q' f = no) (kn : ∀ x ∈ l, n' x = n x)
    (kp : ∀ x ∈ l, q' x = if x = first then f else q x) : Linked no first' n' q' (f :: l) := by
  have hd := (linked_iff.mp h).1
  refine linked_splice (a := []) (m := []) (m' := [f]) (b := l) h nd h0 ⟨h2, h1.trans hd, trivial⟩
    (hf.trans (ite_eq_left rfl).symm) (fun x hx => (kn x hx).trans
      (ite_eq_right fun o => h0 ?_).symm) fun x hx => (kp x hx).trans ?_
  · have o : x = no := o
    rw [← o]
    exact hx
  · rw [hd]
    rfl

/-- A chain that keeps its words stands for what it stood for. -/
theorem chainRepr_congr {q : vm.Pool} {c : List Holding} (h : ChainRepr p i c)
    (hH : chainHead q i = chainHead p i) (k : ∀ x ∈ c.map (·.frame), nextFrame q x = nextFrame p x ∧
      previousFrame q x = previousFrame p x ∧ kindWord q x = kindWord p x) : ChainRepr q i c := by
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
  exact ⟨⟨hH.trans h1, (List.map_congr_left fun x hx => (k x hx).1).trans h2,
    (List.map_congr_left fun x hx => (k x hx).2.1).trans h3⟩,
    (List.map_congr_left fun x hx => (k x.frame (List.mem_map.mpr ⟨x, hx, rfl⟩)).2.2).trans h4⟩

/-! ## `hold` -/

/-- The pool `p` with another stack and other words. -/
abbrev moved (p : vm.Pool) (t c : U32) (m : Slice U32) : vm.Pool :=
  { p with top := t, count := c, metadata := m }

/-- What a take of the top frame `f` with the kind word `k` for process slot `i` leaves: the frame
below it on top, one free frame less, and `f` before the head of the chain. -/
structure HoldWords (p : vm.Pool) (i f k : Nat) (t c : U32) (m : Slice U32) : Prop where
  top : t.val = nextFrame p f
  count : c.val + 1 = p.count.val
  length : m.val.length = p.metadata.val.length
  words : ∀ j, word m j =
    if j = 4 * p.frames.val + 2 * i then f else if j = 4 * f + 2 then k
    else if j = 4 * f + 1 then NO_FRAME else if j = 4 * f then chainHead p i
    else if chainHead p i ≠ NO_FRAME ∧ j = 4 * chainHead p i + 1 then f
    else word p.metadata j

/-- `hold` on any words with room, for a process slot of the pool, a count that is not 0, a top that
is a frame of the pool with an address of 64 bits, and a head that is a frame or none. -/
theorem hold_words (p : vm.Pool) (slot kind : U32)
    (hm : 4 * p.frames.val + 2 * p.processes.val ≤ p.metadata.val.length)
    (ht : p.top.val < p.frames.val) (hs : slot.val < p.processes.val) (hc : 0 < p.count.val)
    (hh : chainHead p slot.val = NO_FRAME ∨ chainHead p slot.val < p.frames.val)
    (hb : p.base.val + 4096 * p.top.val < 2 ^ 64) :
    vm.pool.Pool.hold p slot kind ⦃ a p' back => a.val = p.base.val + 4096 * p.top.val ∧
      PoolInPlace p p' back ∧ ∃ t c m, p' = moved p t c m ∧
        HoldWords p slot.val p.top.val kind.val t c m ⦄ := by
  have hM : p.metadata.val.length ≤ Usize.max := p.metadata.property
  obtain ⟨w, n, q, k, _, hw, hn, hq, hk, -, vn, vq, vk, -⟩ := places (f := p.top) (by omega)
  obtain ⟨d, hd, vd⟩ := spec_iff.mp (head_of_spec p.frames slot (by omega))
  obtain ⟨x, hx, vx⟩ := word_index p.metadata (i := d) (by omega)
  obtain ⟨y, hy, vy⟩ := word_index p.metadata (i := n) (by omega)
  have vx : x.val = chainHead p slot.val := vx.trans (congrArg (word p.metadata) vd)
  have vy : y.val = nextFrame p p.top.val := vy.trans (congrArg (word p.metadata) vn)
  obtain ⟨m0, h0, l0, w0⟩ := spec_iff.mp (set_previous_spec p.metadata x p.top (by omega))
  obtain ⟨m1, h1, l1, w1⟩ := word_update m0 (i := n) x (by omega)
  obtain ⟨m2, h2, l2, w2⟩ := word_update m1 (i := q) vm.pool.NONE (by omega)
  obtain ⟨m3, h3, l3, w3⟩ := word_update m2 (i := k) kind (by omega)
  obtain ⟨m4, h4, l4, w4⟩ := word_update m3 (i := d) p.top (by omega)
  obtain ⟨c, hc', vc⟩ := sub_one p.count hc
  obtain ⟨a, ha, va⟩ := spec_iff.mp (address_of_spec p.base p.top hb)
  have hl : m4.val.length = p.metadata.val.length := by omega
  refine spec_of_eq (a := (a, { p with top := y, count := c, metadata := m4 },
    fun s => { p with metadata := s.metadata })) ?_
    ⟨va, ⟨hl, fun _ => rfl⟩, y, c, m4, rfl, vy, vc, hl, fun j => ?_⟩
  · simp only [vm.pool.Pool.hold, hw, hd, hx, hn, hy, h0, h1, hq, h2, hk, h3, h4, hc', ha, bind_ok]
  · rw [w4, w3, w2, w1, w0, vx, vd, vk, vq, vn, none_val]

namespace HoldWords

variable {k : Nat} {t c : U32} {m : Slice U32} {g : Nat}

theorem next (h : HoldWords p i f k t c m) (hg : g < p.frames.val) :
    nextFrame (moved p t c m) g = if g = f then chainHead p i else nextFrame p g := by
  refine (h.words (4 * g)).trans ?_
  split_ifs <;> first | omega | rfl

theorem previous (h : HoldWords p i f k t c m) (hg : g < p.frames.val) :
    previousFrame (moved p t c m) g =
      if g = f then NO_FRAME else if g = chainHead p i then f else previousFrame p g := by
  have h1 := u32_lt p.frames
  have h2 := no_frame_eq
  refine (h.words (4 * g + 1)).trans ?_
  split_ifs <;> first | omega | rfl

theorem kind (h : HoldWords p i f k t c m) (hg : g < p.frames.val) :
    kindWord (moved p t c m) g = if g = f then k else kindWord p g := by
  refine (h.words (4 * g + 2)).trans ?_
  split_ifs <;> first | omega | rfl

theorem head (h : HoldWords p i f k t c m) (hf : f < p.frames.val) (j : Nat) :
    chainHead (moved p t c m) j = if j = i then f else chainHead p j := by
  refine (h.words (4 * p.frames.val + 2 * j)).trans ?_
  split_ifs <;> first | omega | rfl

/-- The pool after the take stands for that of `Pool.take`. -/
theorem repr {kind : FrameKind} {rest : List Nat} (h : HoldWords p i f (wordOfKind kind) t c m)
    (hR : PoolRepr p P) (hS : Sound P) (hs : P.stack = f :: rest) (hi : i < P.chains.length) :
    PoolRepr (moved p t c m)
      { P with stack := rest, chains := P.chains.modify i (⟨f, kind⟩ :: ·) } := by
  obtain ⟨-, hc, hw⟩ := top_eq hR hs
  have hF := hR.sizes.frames_eq
  have hN := no_frame_eq
  have hu := u32_lt p.frames
  obtain ⟨sn, sf⟩ := hS.free
  rw [hs] at sn sf
  have fr := (List.nodup_cons.mp sn).1
  obtain ⟨hf, hn⟩ := sf f List.mem_cons_self
  have hf : f < p.frames.val := Nat.lt_of_lt_of_eq hf hF.symm
  obtain ⟨hL, hK⟩ := hR.chains_eq i hi
  -- The frames of the chains and those that stay free are frames of the pool other than `f`.
  have lc : ∀ j, ∀ x ∈ (P.chainAt j).map (·.frame), x < p.frames.val ∧ x ≠ f := fun j x hx =>
    ⟨Nat.lt_of_lt_of_eq ((hS.chain j).2 x hx).1 hF.symm, fun e => hn j (e ▸ hx)⟩
  have lr : ∀ x ∈ rest, x < p.frames.val ∧ x ≠ f := fun x hx =>
    ⟨Nat.lt_of_lt_of_eq (sf x (List.mem_cons_of_mem _ hx)).1 hF.symm, fun e => fr (e ▸ hx)⟩
  have h0 : NO_FRAME ∉ (P.chainAt i).map (·.frame) := fun hx => by
    have := (lc i _ hx).1
    omega
  have e1 : c.val = rest.length := by
    have := h.count
    omega
  refine ⟨⟨hR.sizes.base_eq, hF, hR.sizes.processes_eq.trans (List.length_modify ..).symm, e1, ?_⟩,
    ?_, fun g hg => ?_, fun j hj => ?_⟩
  · change 4 * P.frames + 2 * (P.chains.modify i _).length ≤ m.val.length
    rw [List.length_modify, h.length]
    exact hR.sizes.room
  · change walkFrom (nextFrame (moved p t c m)) t.val c.val = rest
    rw [h.top, e1]
    refine (walkFrom_congr (next := nextFrame p) fun x hx => ?_).trans hw
    rw [hw] at hx
    exact (h.next (lr x hx).1).trans (ite_eq_right (lr x hx).2)
  · have hg : g ∈ rest := hg
    have hg' : g ∈ P.stack := by rw [hs]; exact List.mem_cons_of_mem _ hg
    exact ⟨(hR.stack_free g hg').1, (h.kind (lr g hg).1).trans
      ((ite_eq_right (lr g hg).2).trans (hR.stack_free g hg').2)⟩
  have hj : j < P.chains.length := Nat.lt_of_lt_of_eq hj (List.length_modify ..)
  rw [chainAt_modify hi]
  by_cases e : j = i
  · rw [ite_eq_left e, e]
    change ChainRepr (moved p t c m) i (⟨f, kind⟩ :: P.chainAt i)
    refine ⟨?_, List.map_congr_left fun x hx => ?_⟩
    · exact linked_cons hL (hS.chain i).1 h0 ((h.head hf i).trans (ite_eq_left rfl))
        ((h.next hf).trans (ite_eq_left rfl)) ((h.previous hf).trans (ite_eq_left rfl))
        (fun x hx => (h.next (lc i x hx).1).trans (ite_eq_right (lc i x hx).2))
        fun x hx => (h.previous (lc i x hx).1).trans (ite_eq_right (lc i x hx).2)
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact (h.kind hf).trans (ite_eq_left rfl)
      · have hm : x.frame ∈ (P.chainAt i).map (·.frame) := List.mem_map.mpr ⟨x, hx, rfl⟩
        exact (h.kind (lc i _ hm).1).trans ((ite_eq_right (lc i _ hm).2).trans
          (List.map_inj_left.mp hK x hx))
  · rw [ite_eq_right e]
    refine chainRepr_congr (hR.chains_eq j hj) ((h.head hf j).trans (ite_eq_right e))
      fun x hx => ?_
    obtain ⟨h1, h2⟩ := lc j x hx
    have h3 : x ≠ chainHead p i := fun o => by
      rcases head_cases hL with z | z
      · omega
      · exact ((hS.chain i).2 _ z).2.2 j e (by rw [← o]; exact hx)
    exact ⟨(h.next h1).trans (ite_eq_right h2),
      (h.previous h1).trans ((ite_eq_right h2).trans (ite_eq_right h3)),
      (h.kind h1).trans (ite_eq_right h2)⟩

end HoldWords

theorem take_top {rest : List Nat} (hs : P.stack = f :: rest) (i : Nat) (k : FrameKind) :
    P.take i k = some (f, { P with
      stack := rest, chains := P.chains.modify i (⟨f, k⟩ :: ·) }) := by
  rw [Pool.take, hs]

/-- `hold`: the address of the top frame, and the pool of `Pool.take` (`take_top`). -/
theorem hold_spec (hR : PoolRepr p P) (hS : Sound P) {rest : List Nat} (hs : P.stack = f :: rest)
    {slot kind : U32} (hi : slot.val < P.chains.length) {k : FrameKind}
    (hk : kind.val = wordOfKind k) :
    vm.pool.Pool.hold p slot kind ⦃ a p' back => a.val = P.addressOf f ∧ PoolInPlace p p' back ∧
      PoolRepr p' { P with stack := rest, chains := P.chains.modify slot.val (⟨f, k⟩ :: ·) } ∧
      Sound { P with stack := rest, chains := P.chains.modify slot.val (⟨f, k⟩ :: ·) } ⦄ := by
  obtain ⟨ht, hc, -⟩ := top_eq hR hs
  obtain ⟨hF, hB⟩ := hS.fits hR.sizes
  have h1 := hR.sizes.frames_eq
  have h2 := hR.sizes.processes_eq
  have h3 := hR.sizes.room
  have hf := (hS.free.2 f (by rw [hs]; exact List.mem_cons_self)).1
  have hh : chainHead p slot.val = NO_FRAME ∨ chainHead p slot.val < p.frames.val :=
    (head_cases (hR.chains_eq slot.val hi).1).imp_right fun hm =>
      Nat.lt_of_lt_of_eq ((hS.chain slot.val).2 _ hm).1 h1.symm
  obtain ⟨⟨a, p', back⟩, e, va, hI, t, c, m, rfl, w⟩ := spec_iff.mp (hold_words p slot kind
    (by omega) (by omega) (by omega) (by omega) hh (by omega))
  rw [ht, hk] at w
  refine spec_of_eq e ⟨va.trans ?_, hI, w.repr hR hS hs hi, hS.modify hi ?_⟩
  · rw [addressOf_eq hR.sizes, ht]
  · rw [hs]
    change (rest ++ f :: (P.chainAt slot.val).map (·.frame)).Perm
      (f :: (rest ++ (P.chainAt slot.val).map (·.frame)))
    exact List.perm_middle

/-! ## `take_committed` -/

theorem committed_val : vm.pool.COMMITTED.val = wordOfKind .committed := by rw [committed_eq]; rfl
theorem loaded_val : vm.pool.LOADED.val = wordOfKind .loaded := by rw [loaded_eq]; rfl

/-- The loop of `take_committed`, from `taken` takes on: those that are left. -/
theorem take_committed_loop_spec {b : vm.Pool → Slice U32} {slot : U32} {pages taken : U64}
    (hR : PoolRepr p P) (hS : Sound P) (hi : slot.val < P.chains.length)
    (ht : taken.val ≤ pages.val) (hn : pages.val - taken.val ≤ P.stack.length)
    (hb : ∀ x, b x = x.metadata) :
    vm.pool.Pool.take_committed_loop b p slot pages taken ⦃ bs fr tp ct pr m back =>
      (PoolRepr ⟨bs, fr, tp, ct, pr, m⟩ (P.takeCommitted slot.val (pages.val - taken.val)) ∧
        Sound (P.takeCommitted slot.val (pages.val - taken.val))) ∧
      m.val.length = p.metadata.val.length ∧ ∀ s, back s = s ⦄ := by
  unfold vm.pool.Pool.take_committed_loop
  apply loop.spec_decr_nat
    (measure := fun (x : (vm.Pool → Slice U32) × vm.Pool × U64) => pages.val - x.2.2.val)
    (inv := fun (x : (vm.Pool → Slice U32) × vm.Pool × U64) => x.2.2.val ≤ pages.val ∧
      (∀ y, x.1 y = y.metadata) ∧ x.2.1.metadata.val.length = p.metadata.val.length ∧
      ∃ Q : Pool, PoolRepr x.2.1 Q ∧ Sound Q ∧ slot.val < Q.chains.length ∧
        pages.val - x.2.2.val ≤ Q.stack.length ∧
        Q.takeCommitted slot.val (pages.val - x.2.2.val) =
          P.takeCommitted slot.val (pages.val - taken.val))
  · rintro ⟨b, q, n⟩ ⟨h1, h2, h3, Q, hR, hS, hi, hn, hQ⟩
    have h1 : n.val ≤ pages.val := h1
    have h2 : ∀ y, b y = y.metadata := h2
    have h3 : q.metadata.val.length = p.metadata.val.length := h3
    have hn : pages.val - n.val ≤ Q.stack.length := hn
    have hQ : Q.takeCommitted slot.val (pages.val - n.val) =
      P.takeCommitted slot.val (pages.val - taken.val) := hQ
    by_cases h : n < pages
    · have h' : n.val < pages.val := by scalar_tac
      cases hs : Q.stack with
      | nil =>
        rw [hs, List.length_nil] at hn
        omega
      | cons f rest =>
        rw [hs, List.length_cons] at hn
        obtain ⟨⟨a, q', back⟩, e, -, hI, hR', hS'⟩ :=
          spec_iff.mp (hold_spec hR hS hs hi committed_val)
        obtain ⟨n', hn', vn⟩ :=
          spec_iff.mp (U64.add_spec (x := n) (y := 1#u64) (by scalar_tac))
        have vn : n'.val = n.val + 1 := vn
        refine spec_of_eq (a := .cont (fun x => b { q with metadata := (back x).metadata }, q', n'))
          ?_ ⟨⟨show n'.val ≤ pages.val by omega, fun y => ?_, hI.1.trans h3, _, hR', hS',
            Nat.lt_of_lt_of_eq hi (List.length_modify ..).symm,
            show pages.val - n'.val ≤ rest.length by omega, ?_⟩,
            show pages.val - n'.val < pages.val - n.val by omega⟩
        · simp only [vm.pool.Pool.take_committed_loop.body, h, ↓reduceIte, e, bind_ok,
            uncurry_apply_pair, hn']
        · have hb : (back y).metadata = y.metadata := by rw [hI.2 y]
          exact (h2 _).trans hb
        · change Pool.takeCommitted _ slot.val (pages.val - n'.val) = _
          rw [← hQ, show pages.val - n.val = (pages.val - n'.val) + 1 by omega]
          simp only [Pool.takeCommitted, take_top hs]
    · have h' : pages.val - n.val = 0 := by scalar_tac
      refine spec_of_eq (a := .done (q.base, q.frames, q.top, q.count, q.processes, q.metadata,
        fun s => b { q with metadata := s })) ?_ ⟨?_, h3, fun s => h2 _⟩
      · simp only [vm.pool.Pool.take_committed_loop.body, h, ↓reduceIte]
      · rw [← hQ, h']
        exact ⟨hR, hS⟩
  · exact ⟨ht, hb, rfl, P, hR, hS, hi, hn, rfl⟩

/-- `take_committed`: as many takes as pages, of which as many frames are free. -/
theorem take_committed_spec {slot : U32} {pages : U64} (hR : PoolRepr p P) (hS : Sound P)
    (hi : slot.val < P.chains.length) (hn : pages.val ≤ P.stack.length) :
    vm.pool.Pool.take_committed p slot pages ⦃ p' back => PoolInPlace p p' back ∧
      PoolRepr p' (P.takeCommitted slot.val pages.val) ∧
      Sound (P.takeCommitted slot.val pages.val) ⦄ := by
  have h0 : pages.val - (0#u64 : U64).val = pages.val := Nat.sub_zero _
  unfold vm.pool.Pool.take_committed
  refine WP.spec_bind (take_committed_loop_spec hR hS hi (Nat.zero_le _) (by rw [h0]; exact hn)
    fun x => ?_) ?_
  · cases x; rfl
  · rintro ⟨bs, fr, tp, ct, pr, m, back⟩ ⟨h1, h2, h3⟩
    rw [h0] at h1
    exact spec_of_eq (a := (⟨bs, fr, tp, ct, pr, m⟩,
      fun x => { p with metadata := back x.metadata })) rfl
      ⟨⟨h2, fun q => by simp only [h3]⟩, h1⟩

end Krepi.Proofs.Vm.Refinement.PoolLemmas
