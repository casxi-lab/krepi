module

public import Krepi.Proofs.Vm.Refinement.PoolHoldLemmas
import Mathlib.Util.CountHeartbeats

/-!
# VM: the return of a frame to the page pool

- The words of a frame of a chain: its links are the frames `after` and `before` it, and its kind
  word is that of its kind (`held`).
- `give_back`: `ReturnWords` is what it leaves of the words, on each path: a frame at the head of
  its chain or after another one, and with or without a frame after it. `ReturnWords.repr` says
  that the pool then stands for that of `Pool.giveBack`.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Vm
open Krepi.Spec.Vm
open Krepi.Statements Krepi.Statements.Vm
open Krepi.Proofs.Objects.Refinement
open Krepi.Proofs.Vm.PoolLemmas (filter_frame before_eq after_eq chainAt_giveBack)
open Krepi.Proofs.Vm.Refinement.TryLemmas
open Krepi.Proofs.Vm.Refinement.RowsLemmas (linked_iff linked_splice seg_mem)

namespace Krepi.Proofs.Vm.Refinement.PoolLemmas

variable {p : vm.Pool} {P : Pool} {i f : Nat} {k : FrameKind}

/-! ## The words of a frame of a chain -/

theorem after_mem {f g : Nat} : ∀ c : List Holding, after f c = some g → g ∈ c.map (·.frame)
  | [], h => by simp [after] at h
  | [_], h => by simp [after] at h
  | x :: y :: c, h => by
    rw [after] at h
    split at h
    · rw [← Option.some.inj h]
      exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (after_mem (y :: c) h)

theorem before_mem {f g : Nat} : ∀ c : List Holding, before f c = some g → g ∈ c.map (·.frame)
  | [], h => by simp [before] at h
  | [_], h => by simp [before] at h
  | x :: y :: c, h => by
    rw [before] at h
    split at h
    · rw [← Option.some.inj h]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (before_mem (y :: c) h)

theorem slot_lt {x : Holding} (hx : x ∈ P.chainAt i) : i < P.chains.length :=
  Nat.lt_of_not_le fun h => by
    simp [Pool.chainAt, List.getD_eq_getElem?_getD, List.getElem?_eq_none h] at hx

theorem getLastD_frame (no : Nat) : ∀ a : List Holding,
    (a.map (·.frame)).getLastD no = (a.getLast?.map (·.frame)).getD no
  | [] => rfl
  | [_] => rfl
  | _ :: y :: a => getLastD_frame no (y :: a)

/-- The words of a frame of a chain: the links are the frames after and before it. -/
theorem held (hR : PoolRepr p P) (hS : Sound P) (hf : ⟨f, k⟩ ∈ P.chainAt i) :
    nextFrame p f = (after f (P.chainAt i)).getD NO_FRAME ∧
      previousFrame p f = (before f (P.chainAt i)).getD NO_FRAME ∧
      kindWord p f = wordOfKind k := by
  obtain ⟨a, b, e⟩ := List.append_of_mem hf
  obtain ⟨hL, hK⟩ := hR.chains_eq i (slot_lt hf)
  have nd := (hS.chain i).1
  have h3 : kindWord p f = wordOfKind k := List.map_inj_left.mp hK ⟨f, k⟩ hf
  rw [e] at nd ⊢
  rw [e, List.map_append, List.map_cons] at hL
  obtain ⟨h1, h2⟩ := seg_mem (linked_iff.mp hL).2
  rw [after_eq nd, before_eq nd]
  refine ⟨h2.trans ?_, h1.trans (getLastD_frame _ a), h3⟩
  cases b <;> rfl

/-- The links of a frame of a chain are frames of the chain, or that of no frame. -/
theorem held_mem (hR : PoolRepr p P) (hS : Sound P) (hf : ⟨f, k⟩ ∈ P.chainAt i) :
    (nextFrame p f = NO_FRAME ∨ nextFrame p f ∈ (P.chainAt i).map (·.frame)) ∧
      (previousFrame p f = NO_FRAME ∨ previousFrame p f ∈ (P.chainAt i).map (·.frame)) := by
  obtain ⟨h1, h2, -⟩ := held hR hS hf
  rw [h1, h2]
  constructor
  · cases h : after f (P.chainAt i) with
    | none => exact .inl rfl
    | some g => exact .inr (after_mem _ h)
  · cases h : before f (P.chainAt i) with
    | none => exact .inl rfl
    | some g => exact .inr (before_mem _ h)

/-- A number taken out of a walk, whose neighbours are linked to each other. -/
theorem linked_out {no first first' : Nat} {n n' q q' : Nat → Nat} {a b : List Nat}
    (h : Linked no first n q (a ++ f :: b)) (nd : (f :: (a ++ b)).Nodup) (h0 : no ∉ a ++ b)
    (hf : first' = if q f = no then n f else first)
    (kn : ∀ x ∈ a ++ b, n' x = if x = q f then n f else n x)
    (kp : ∀ x ∈ a ++ b, q' x = if x = n f then q f else q x) :
    Linked no first' n' q' (a ++ b) := by
  obtain ⟨hp, hn⟩ := seg_mem (linked_iff.mp h).2
  have h' : Linked no first n q (a ++ [f] ++ b) := by
    rw [List.append_assoc]
    exact h
  rw [← List.append_nil a]
  refine linked_splice h' (List.nodup_cons.mp nd).2 h0 trivial (hf.trans ?_)
    (fun x hx => (kn x hx).trans ?_) fun x hx => (kp x hx).trans ?_
  · simp only [hp, hn, List.nil_append]
  · simp only [hp, hn, List.nil_append]
  · simp only [hp, hn, List.append_nil]

/-! ## `give_back` -/

/-- What the return of frame `f` of process slot `i` leaves: `f` on top of the stack, one free
frame more, and the two neighbours of `f`, or the head of the chain, linked to each other. -/
structure ReturnWords (p : vm.Pool) (i f : Nat) (t c : U32) (m : Slice U32) : Prop where
  top : t.val = f
  count : c.val = p.count.val + 1
  length : m.val.length = p.metadata.val.length
  words : ∀ j, word m j =
    if j = 4 * f + 2 then 0 else if j = 4 * f + 1 then NO_FRAME
    else if j = 4 * f then p.top.val
    else if nextFrame p f ≠ NO_FRAME ∧ j = 4 * nextFrame p f + 1 then previousFrame p f
    else if previousFrame p f = NO_FRAME ∧ j = 4 * p.frames.val + 2 * i then nextFrame p f
    else if previousFrame p f ≠ NO_FRAME ∧ j = 4 * previousFrame p f then nextFrame p f
    else word p.metadata j

/-- `give_back` on any words with room and a count below the largest of 32 bits, for a process slot
of the pool and the address of a frame whose links are frames or none. -/
theorem give_back_words (p : vm.Pool) (slot : U32) (a : U64)
    (hm : 4 * p.frames.val + 2 * p.processes.val ≤ p.metadata.val.length)
    (hf : f < p.frames.val) (hs : slot.val < p.processes.val) (hc : p.count.val < 4294967295)
    (hx : nextFrame p f = NO_FRAME ∨ nextFrame p f < p.frames.val)
    (hy : previousFrame p f = NO_FRAME ∨ previousFrame p f < p.frames.val)
    (ha : a.val = p.base.val + 4096 * f) :
    vm.pool.Pool.give_back p slot a ⦃ p' back => PoolInPlace p p' back ∧
      ∃ t c m, p' = moved p t c m ∧ ReturnWords p slot.val f t c m ⦄ := by
  have hM : p.metadata.val.length ≤ Usize.max := p.metadata.property
  obtain ⟨g, hg, vg⟩ := frame_at_held hf ha
  obtain ⟨w, n, q, k, _, hw, hn, hq, hk, -, vn, vq, vk, -⟩ := places (f := g) (by omega)
  rw [vg] at vn vq vk
  obtain ⟨x, hx', vx⟩ := word_index p.metadata (i := n) (by omega)
  obtain ⟨y, hy', vy⟩ := word_index p.metadata (i := q) (by omega)
  have vx : x.val = nextFrame p f := vx.trans (congrArg (word p.metadata) vn)
  have vy : y.val = previousFrame p f := vy.trans (congrArg (word p.metadata) vq)
  obtain ⟨l, hl, vl⟩ : ∃ l : Usize,
      (if y = vm.pool.NONE then vm.pool.head_of p.frames slot
        else do
          let i2 ← vm.pool.words_of y
          i2 + vm.pool.NEXT) = ok l ∧
      ((previousFrame p f = NO_FRAME ∧ l.val = 4 * p.frames.val + 2 * slot.val) ∨
        (previousFrame p f ≠ NO_FRAME ∧ l.val = 4 * previousFrame p f)) := by
    by_cases z : y = vm.pool.NONE
    · obtain ⟨l, hl, vl⟩ := spec_iff.mp (head_of_spec p.frames slot (by omega))
      refine ⟨l, ?_, .inl ⟨vy.symm.trans (eq_none_iff.mp z), vl⟩⟩
      rw [ite_eq_left z, hl]
    · have z' : previousFrame p f ≠ NO_FRAME := fun o => z (eq_none_iff.mpr (vy.trans o))
      obtain ⟨w', l, _, _, _, hw', hl, -, -, -, vl, -⟩ := places (f := y) (by omega)
      refine ⟨l, ?_, .inr ⟨z', by omega⟩⟩
      rw [ite_eq_right z, hw', bind_ok, hl]
  obtain ⟨m1, h1, l1, w1⟩ := word_update p.metadata (i := l) x (by omega)
  obtain ⟨m2, h2, l2, w2⟩ := spec_iff.mp (set_previous_spec m1 x y (by omega))
  obtain ⟨m3, h3, l3, w3⟩ := word_update m2 (i := n) p.top (by omega)
  obtain ⟨m4, h4, l4, w4⟩ := word_update m3 (i := q) vm.pool.NONE (by omega)
  obtain ⟨m5, h5, l5, w5⟩ := word_update m4 (i := k) vm.pool.FREE (by omega)
  obtain ⟨c, hc', vc⟩ := add_one p.count hc
  have hl5 : m5.val.length = p.metadata.val.length := by omega
  refine spec_of_eq (a := ({ p with top := g, count := c, metadata := m5 },
    fun s => { p with metadata := s.metadata })) ?_
    ⟨⟨hl5, fun _ => rfl⟩, g, c, m5, rfl, vg, vc, hl5, fun j => ?_⟩
  · simp only [vm.pool.Pool.give_back, hg, hw, hn, hx', hq, hy', hl, h1, h2, h3, h4, hk, h5, hc',
      bind_ok]
  · rw [w5, w4, w3, w2, w1, vk, vq, vn, vx, vy, none_val, free_val]
    rcases vl with ⟨z, vl⟩ | ⟨z, vl⟩ <;> rw [vl] <;> split_ifs <;> omega

namespace ReturnWords

variable {t c : U32} {m : Slice U32} {g : Nat}

theorem next (h : ReturnWords p i f t c m) (hg : g < p.frames.val) :
    nextFrame (moved p t c m) g = if g = f then p.top.val
      else if g = previousFrame p f then nextFrame p f else nextFrame p g := by
  have h1 := u32_lt p.frames
  have h2 := no_frame_eq
  refine (h.words (4 * g)).trans ?_
  split_ifs <;> first | omega | rfl

theorem previous (h : ReturnWords p i f t c m) (hg : g < p.frames.val) :
    previousFrame (moved p t c m) g = if g = f then NO_FRAME
      else if g = nextFrame p f then previousFrame p f else previousFrame p g := by
  have h1 := u32_lt p.frames
  have h2 := no_frame_eq
  refine (h.words (4 * g + 1)).trans ?_
  split_ifs <;> first | omega | rfl

theorem kind (h : ReturnWords p i f t c m) (hg : g < p.frames.val) :
    kindWord (moved p t c m) g = if g = f then 0 else kindWord p g := by
  refine (h.words (4 * g + 2)).trans ?_
  split_ifs <;> first | omega | rfl

theorem head (h : ReturnWords p i f t c m) (hf : f < p.frames.val)
    (hy : previousFrame p f = NO_FRAME ∨ previousFrame p f < p.frames.val) (j : Nat) :
    chainHead (moved p t c m) j =
      if previousFrame p f = NO_FRAME ∧ j = i then nextFrame p f else chainHead p j := by
  refine (h.words (4 * p.frames.val + 2 * j)).trans ?_
  split_ifs <;> first | omega | rfl

/-- The pool after the return stands for that of `Pool.giveBack`. -/
theorem repr (h : ReturnWords p i f t c m) (hR : PoolRepr p P) (hS : Sound P)
    (hf : ⟨f, k⟩ ∈ P.chainAt i) : PoolRepr (moved p t c m) (P.giveBack i f) := by
  have hF := hR.sizes.frames_eq
  have hN := no_frame_eq
  have hu := u32_lt p.frames
  have hm : f ∈ (P.chainAt i).map (·.frame) := List.mem_map.mpr ⟨_, hf, rfl⟩
  have lt : ∀ j, ∀ x ∈ (P.chainAt j).map (·.frame), x < p.frames.val := fun j x hx =>
    Nat.lt_of_lt_of_eq ((hS.chain j).2 x hx).1 hF.symm
  have hl := lt i f hm
  obtain ⟨mn, mp⟩ := held_mem hR hS hf
  have hy := mp.imp_right (lt i _)
  -- A frame that is not on the chain is neither `f` nor a neighbour of it.
  have off : ∀ x, x < p.frames.val → x ∉ (P.chainAt i).map (·.frame) →
      x ≠ f ∧ x ≠ nextFrame p f ∧ x ≠ previousFrame p f := fun x hx hn => by
    refine ⟨fun o => hn (by rw [o]; exact hm), fun o => ?_, fun o => ?_⟩
    · rcases mn with z | z
      · omega
      · exact hn (by rw [o]; exact z)
    · rcases mp with z | z
      · omega
      · exact hn (by rw [o]; exact z)
  have free : ∀ x ∈ P.stack, x < p.frames.val ∧
      x ≠ f ∧ x ≠ nextFrame p f ∧ x ≠ previousFrame p f := fun x hx => by
    have hx' := Nat.lt_of_lt_of_eq (hS.free.2 x hx).1 hF.symm
    exact ⟨hx', off x hx' ((hS.free.2 x hx).2 i)⟩
  refine ⟨⟨hR.sizes.base_eq, hF, hR.sizes.processes_eq.trans (List.length_modify ..).symm, ?_, ?_⟩,
    ?_, fun g hg => ?_, fun j hj => ?_⟩
  · change c.val = (f :: P.stack).length
    rw [h.count, List.length_cons, hR.sizes.count_eq]
  · change 4 * P.frames + 2 * (P.chains.modify i _).length ≤ m.val.length
    rw [List.length_modify, h.length]
    exact hR.sizes.room
  · change walkFrom (nextFrame (moved p t c m)) t.val c.val = f :: P.stack
    rw [h.top, h.count, walkFrom, (h.next hl).trans (ite_eq_left rfl)]
    refine congrArg (f :: ·)
      ((walkFrom_congr (next := nextFrame p) fun x hx => ?_).trans hR.stack_eq)
    rw [hR.stack_eq] at hx
    obtain ⟨h0, h1, -, h3⟩ := free x hx
    exact (h.next h0).trans ((ite_eq_right h1).trans (ite_eq_right h3))
  · have hg : g ∈ f :: P.stack := hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact ⟨Nat.lt_of_lt_of_eq hl hF, (h.kind hl).trans (ite_eq_left rfl)⟩
    · obtain ⟨h0, h1, -⟩ := free g hg
      obtain ⟨g1, g2⟩ := hR.stack_free g hg
      exact ⟨g1, (h.kind h0).trans ((ite_eq_right h1).trans g2)⟩
  have hj : j < P.chains.length := Nat.lt_of_lt_of_eq hj (List.length_modify ..)
  rw [chainAt_giveBack P i f j]
  by_cases o : j = i
  · obtain ⟨hL, hK⟩ := hR.chains_eq i (slot_lt hf)
    obtain ⟨a, b, e⟩ := List.append_of_mem hf
    have nd := (hS.chain i).1
    rw [e] at nd
    have pm : ((a ++ ⟨f, k⟩ :: b).map (·.frame)).Perm (f :: (a ++ b).map (·.frame)) :=
      List.perm_middle.map _
    have nd' := pm.nodup_iff.mp nd
    have rest : ∀ x ∈ (a ++ b).map (·.frame), x < p.frames.val ∧ x ≠ f := fun x hx =>
      ⟨lt i x (by rw [e]; exact pm.mem_iff.mpr (List.mem_cons_of_mem _ hx)),
        fun o => (List.nodup_cons.mp nd').1 (by rw [← o]; exact hx)⟩
    rw [ite_eq_left o, o, e, filter_frame nd]
    refine ⟨?_, List.map_congr_left fun x hx => ?_⟩
    · rw [e, List.map_append, List.map_cons] at hL
      rw [List.map_append] at nd' rest ⊢
      refine linked_out (f := f) hL nd' (fun hx => ?_)
        ((h.head hl hy i).trans (by simp only [and_true]))
        (fun x hx => (h.next (rest x hx).1).trans (ite_eq_right (rest x hx).2))
        fun x hx => (h.previous (rest x hx).1).trans (ite_eq_right (rest x hx).2)
      have := (rest _ hx).1
      omega
    · obtain ⟨h1, h2⟩ := rest x.frame (List.mem_map.mpr ⟨x, hx, rfl⟩)
      refine (h.kind h1).trans ((ite_eq_right h2).trans (List.map_inj_left.mp hK x ?_))
      rw [e]
      exact List.perm_middle.mem_iff.mpr (List.mem_cons_of_mem _ hx)
  · rw [ite_eq_right o]
    refine chainRepr_congr (hR.chains_eq j hj)
      ((h.head hl hy j).trans (ite_eq_right fun z => o z.2)) fun x hx => ?_
    have h0 := lt j x hx
    obtain ⟨h1, h2, h3⟩ := off x h0 (((hS.chain j).2 x hx).2.2 i (Ne.symm o))
    exact ⟨(h.next h0).trans ((ite_eq_right h1).trans (ite_eq_right h3)),
      (h.previous h0).trans ((ite_eq_right h1).trans (ite_eq_right h2)),
      (h.kind h0).trans (ite_eq_right h1)⟩

end ReturnWords

/-- The pool after the return of a frame of a chain is sound. -/
theorem sound_give_back (hS : Sound P) (hf : ⟨f, k⟩ ∈ P.chainAt i) :
    Sound (P.giveBack i f) := by
  obtain ⟨a, b, e⟩ := List.append_of_mem hf
  have nd := (hS.chain i).1
  rw [e] at nd
  refine hS.modify (slot_lt hf) ?_
  change ((f :: P.stack) ++ ((P.chainAt i).filter (·.frame != f)).map (·.frame)).Perm _
  rw [e, filter_frame nd, List.map_append, List.map_append, List.map_cons]
  change (f :: (P.stack ++ (a.map (·.frame) ++ b.map (·.frame)))).Perm _
  exact List.perm_middle.symm.trans (List.perm_middle.symm.append_left _)

/-- `give_back` of the address of a frame of the chain of a slot: the pool of `Pool.giveBack`. -/
theorem give_back_spec (hR : PoolRepr p P) (hS : Sound P) {slot : U32} {a : U64}
    (hf : f ∈ (P.chainAt slot.val).map (·.frame)) (ha : a.val = P.addressOf f) :
    vm.pool.Pool.give_back p slot a ⦃ p' back => PoolInPlace p p' back ∧
      PoolRepr p' (P.giveBack slot.val f) ∧ Sound (P.giveBack slot.val f) ⦄ := by
  obtain ⟨⟨g, k⟩, hm, o⟩ := List.mem_map.mp hf
  have o : g = f := o
  subst o
  have h1 := hR.sizes.frames_eq
  have h2 := hR.sizes.processes_eq
  have h3 := hR.sizes.room
  have h4 := hR.sizes.count_eq
  have h5 := hS.perm.length_eq
  rw [List.length_append, List.length_range] at h5
  obtain ⟨h6, -⟩ := hS.fits hR.sizes
  have lt : ∀ x ∈ (P.chainAt slot.val).map (·.frame), x < p.frames.val := fun x hx =>
    Nat.lt_of_lt_of_eq ((hS.chain slot.val).2 x hx).1 h1.symm
  have hi := slot_lt hm
  obtain ⟨mn, mp⟩ := held_mem hR hS hm
  rw [addressOf_eq hR.sizes] at ha
  obtain ⟨⟨p', back⟩, e, hI, t, c, m, rfl, w⟩ := spec_iff.mp (give_back_words p slot a (by omega)
    (lt _ hf) (by omega) (by omega) (mn.imp_right (lt _))
    (mp.imp_right (lt _)) ha)
  exact spec_of_eq e ⟨hI, w.repr hR hS hm, sound_give_back hS hm⟩

end Krepi.Proofs.Vm.Refinement.PoolLemmas
