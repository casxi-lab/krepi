module

public import Krepi.Statements.Vm.Pool
public import Krepi.Proofs.Vm.OperationLemmas
public import Krepi.Proofs.Vm.Refinement.ObjectsLemmas
public import Krepi.Proofs.Vm.Refinement.PoolReturnLemmas
import Mathlib.Util.CountHeartbeats

/-!
# VM: the other functions of the page pool that other files call

Of those that the target reaches, `take_committed` is in `PoolHoldLemmas` and `give_back` in
`PoolReturnLemmas`. Here are:

- `next`, `previous` and `kind` of any address: `address_cases` tells the address of a frame of a
  chain from every other one, and the `_held` forms are for the first.
- `head`, `top_frame` and `free`.
- `take`, with each error of the object table and with an empty stack.
- `new`, with the loops of `free_frames` and `empty_chains`.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Vm
open Krepi.Spec.Vm
open Krepi.Statements Krepi.Statements.Vm
open Krepi.Statements.Vm.Objects (refOf tableOf InPlace)
open Krepi.Proofs.Objects.Refinement
open Krepi.Proofs.Vm.OperationLemmas (take_iff)
open Krepi.Proofs.Vm.PoolLemmas (after_eq_none)
open Krepi.Proofs.Vm.SlotLemmas (resolve_ok lt_of_occupied)
open Krepi.Proofs.Vm.Refinement.ObjectsLemmas (objectErrorOf resolve_spec refOf_slot_toNat)
open Krepi.Proofs.Vm.Refinement.TryLemmas
open Krepi.Proofs.Vm.Refinement.RowsLemmas (linked_iff)

namespace Krepi.Proofs.Vm.Refinement.PoolLemmas

variable {p : vm.Pool} {P : Pool} {i f : Nat} {k : FrameKind} {a : U64}

/-! ## The frame at an address -/

theorem frameAt_eq_some {v : UInt64} :
    P.frameAt v = some f ↔ f < P.frames ∧ P.addressOf f = v.toNat := by
  unfold Pool.frameAt
  rw [List.find?_range_eq_some]
  simp only [Pool.addressOf, Krepi.Spec.PageTables.PAGE_SIZE, beq_iff_eq, List.mem_range,
    Bool.not_eq_true', beq_eq_false_iff_ne]
  exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, fun j hj => by omega⟩⟩

theorem chain_eq (hi : i < P.chains.length) : P.chains[i] = P.chainAt i := by
  simp [Pool.chainAt, List.getD_eq_getElem?_getD, hi]

theorem before_eq_none {f : Nat} : ∀ {c : List Holding}, f ∉ c.map (·.frame) → before f c = none
  | [], _ => rfl
  | [_], _ => rfl
  | x :: y :: c, h => by
    have h' : f ∉ (y :: c).map (·.frame) := fun hm => h (List.mem_cons_of_mem _ hm)
    have hy : ¬ y.frame = f := fun o => h' (by rw [← o]; exact List.mem_cons_self)
    rw [before, ite_eq_right hy]
    exact before_eq_none h'

/-- The address of a frame of a chain names the frame, and no other chain has it. -/
theorem bind_held (hS : Sound P) {g : Nat → List Holding → Option Nat}
    (g0 : ∀ {f : Nat} {c : List Holding}, f ∉ c.map (·.frame) → g f c = none)
    (hf : ⟨f, k⟩ ∈ P.chainAt i) (ha : a.val = P.addressOf f) :
    ((P.frameAt (word64 a)).bind fun f => P.chains.findSome? (g f)) = g f (P.chainAt i) := by
  have hi := slot_lt hf
  obtain ⟨hl, -, hn⟩ := (hS.chain i).2 f (List.mem_map.mpr ⟨_, hf, rfl⟩)
  have hv : P.frameAt (word64 a) = some f :=
    frameAt_eq_some.mpr ⟨hl, ha.symm.trans (word64_toNat a).symm⟩
  rw [hv, Option.bind_some]
  cases e : P.chains.findSome? (g f) with
  | none => exact (List.findSome?_eq_none_iff.1 e _ (chain_eq hi ▸ List.getElem_mem hi)).symm
  | some x =>
    obtain ⟨c, hc, eg⟩ := List.exists_of_findSome?_eq_some e
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hc
    rw [chain_eq hj] at eg
    by_cases o : j = i
    · rw [← o, eg]
    · rw [g0 (hn j o)] at eg
      cases eg

/-- An address is that of a frame of a chain, or of none, and then a frame there is free. -/
theorem address_cases (hR : PoolRepr p P) (hS : Sound P) (a : U64) :
    (∃ i f k, ⟨f, k⟩ ∈ P.chainAt i ∧ a.val = P.addressOf f) ∨
      (∀ i, ∀ f ∈ (P.chainAt i).map (·.frame), a.val ≠ P.addressOf f) ∧
        ∀ f < p.frames.val, a.val = p.base.val + 4096 * f → kindWord p f = 0 := by
  by_cases h : ∃ i f k, ⟨f, k⟩ ∈ P.chainAt i ∧ a.val = P.addressOf f
  · exact .inl h
  refine .inr ⟨fun i f hf ha => ?_, fun f hf ha => ?_⟩
  · obtain ⟨⟨g, k⟩, hg, o⟩ := List.mem_map.mp hf
    exact h ⟨i, g, k, hg, ha.trans (congrArg P.addressOf o.symm)⟩
  · rw [← addressOf_eq hR.sizes] at ha
    have hm := hS.perm.mem_iff.mpr
      (List.mem_range.mpr (Nat.lt_of_lt_of_eq hf hR.sizes.frames_eq))
    rcases List.mem_append.mp hm with hm | hm
    · exact (hR.stack_free f hm).2
    · obtain ⟨c, hc, hm⟩ := List.mem_flatMap.mp hm
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
      obtain ⟨⟨g, k⟩, hg, o⟩ := List.mem_map.mp hm
      rw [chain_eq hi] at hg
      exact absurd ⟨i, g, k, hg, ha.trans (congrArg P.addressOf o.symm)⟩ h

theorem kind_pos (k : FrameKind) : wordOfKind k ≠ 0 := by cases k <;> decide

/-- `linked` of any address, for a word `l` that holds the link `g` of each frame of a chain. -/
theorem linked_spec (hR : PoolRepr p P) (hS : Sound P) (a : U64) {l : Usize} (hl : l.val ≤ 3)
    {g : Nat → List Holding → Option Nat}
    (g0 : ∀ {f : Nat} {c : List Holding}, f ∉ c.map (·.frame) → g f c = none)
    (g1 : ∀ {f x : Nat} (c : List Holding), g f c = some x → x ∈ c.map (·.frame))
    (hw : ∀ i f k, ⟨f, k⟩ ∈ P.chainAt i →
      word p.metadata (4 * f + l.val) = (g f (P.chainAt i)).getD NO_FRAME) :
    vm.pool.linked p.metadata p.base p.frames a l ⦃ x => x.map (·.val) =
      ((P.frameAt (word64 a)).bind fun f => P.chains.findSome? (g f)).map P.addressOf ⦄ := by
  have h1 := hR.sizes.frames_eq
  have h2 := hR.sizes.room
  rcases address_cases hR hS a with ⟨i, f, k, hf, ha⟩ | ⟨hn, hk⟩
  · have hc := (hS.chain i).2
    have hlt := (hc f (List.mem_map.mpr ⟨_, hf, rfl⟩)).1
    obtain ⟨hx, e⟩ := link_address hR.sizes hS (hw i f k hf) fun x hx => (hc x (g1 _ hx)).1
    rw [bind_held hS g0 hf ha, ← e]
    exact linked_held (by omega) (by omega) (ha.trans (addressOf_eq hR.sizes f))
      (fun o => kind_pos k ((held hR hS hf).2.2.symm.trans o)) hl hx
  · refine spec_of_eq (linked_none (by omega) hk) ?_
    cases e : P.frameAt (word64 a) with
    | none => rfl
    | some f =>
      have hz : P.chains.findSome? (g f) = none :=
        List.findSome?_eq_none_iff.2 fun c hc => g0 fun hm => by
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
          rw [chain_eq hi] at hm
          exact hn i f hm ((frameAt_eq_some.mp e).2.trans (word64_toNat a)).symm
      exact (congrArg (Option.map P.addressOf) hz).symm

/-- `next` of any address: the frame after the one there on its chain, if any. -/
theorem next_spec (hR : PoolRepr p P) (hS : Sound P) (a : U64) :
    vm.pool.Pool.next p a ⦃ x => x.map (·.val) =
      ((P.frameAt (word64 a)).bind fun f => P.chains.findSome? (after f)).map P.addressOf ⦄ := by
  have h := next_val
  unfold vm.pool.Pool.next
  refine linked_spec (g := after) hR hS a (by omega) after_eq_none after_mem fun i f k hf => ?_
  rw [h]
  exact (held hR hS hf).1

/-- `next` of any address is that of `Pool.next`. -/
theorem next_word (hR : PoolRepr p P) (hS : Sound P) (a : U64) :
    vm.pool.Pool.next p a ⦃ x => x.map word64 = P.next (word64 a) ⦄ := by
  obtain ⟨x, e, hx⟩ := spec_iff.mp (next_spec hR hS a)
  refine spec_of_eq e ?_
  have h : x.map word64 = (x.map (·.val)).map UInt64.ofNat := by cases x <;> rfl
  rw [h, hx, Pool.next]
  cases P.frameAt (word64 a) with
  | none => rfl
  | some f =>
    change ((P.chains.findSome? (after f)).map P.addressOf).map UInt64.ofNat =
      (P.chains.findSome? (after f)).bind _
    cases P.chains.findSome? (after f) <;> rfl

/-- `previous` of any address: the frame before the one there on its chain, if any. -/
theorem previous_spec (hR : PoolRepr p P) (hS : Sound P) (a : U64) :
    vm.pool.Pool.previous p a ⦃ x => x.map (·.val) =
      ((P.frameAt (word64 a)).bind fun f => P.chains.findSome? (before f)).map P.addressOf ⦄ := by
  have h := previous_val
  unfold vm.pool.Pool.previous
  refine linked_spec (g := before) hR hS a (by omega) before_eq_none before_mem
    fun i f k hf => ?_
  rw [h]
  exact (held hR hS hf).2.1

theorem next_held (hR : PoolRepr p P) (hS : Sound P) (hf : ⟨f, k⟩ ∈ P.chainAt i)
    (ha : a.val = P.addressOf f) : vm.pool.Pool.next p a ⦃ x =>
      x.map (·.val) = (after f (P.chainAt i)).map P.addressOf ⦄ := by
  rw [← bind_held (g := after) hS after_eq_none hf ha]
  exact next_spec hR hS a

theorem previous_held (hR : PoolRepr p P) (hS : Sound P) (hf : ⟨f, k⟩ ∈ P.chainAt i)
    (ha : a.val = P.addressOf f) : vm.pool.Pool.previous p a ⦃ x =>
      x.map (·.val) = (before f (P.chainAt i)).map P.addressOf ⦄ := by
  rw [← bind_held (g := before) hS before_eq_none hf ha]
  exact previous_spec hR hS a

theorem kind_held (hR : PoolRepr p P) (hS : Sound P) (hf : ⟨f, k⟩ ∈ P.chainAt i)
    (ha : a.val = P.addressOf f) : vm.pool.Pool.kind p a ⦃ w => w.val = wordOfKind k ⦄ := by
  have h1 := hR.sizes.frames_eq
  have h2 := hR.sizes.room
  have hl := ((hS.chain i).2 f (List.mem_map.mpr ⟨_, hf, rfl⟩)).1
  rw [addressOf_eq hR.sizes] at ha
  unfold vm.pool.Pool.kind
  obtain ⟨w, e, ⟨g, -, hb, hw⟩ | ⟨-, hw⟩⟩ :=
    spec_iff.mp (kind_in_spec p.metadata p.base p.frames a (by omega))
  · have o : g = f := by omega
    rw [o] at hw
    exact spec_of_eq e (hw.trans (held hR hS hf).2.2)
  · exact absurd ha (hw f (by omega))

/-- `kind` of any address: the word of the kind of a frame of a chain, and `FREE` for a free frame
and for an address at which no frame is. -/
theorem kind_spec (hR : PoolRepr p P) (hS : Sound P) (a : U64) : vm.pool.Pool.kind p a ⦃ w =>
    (∃ i f k, ⟨f, k⟩ ∈ P.chainAt i ∧ a.val = P.addressOf f ∧ w.val = wordOfKind k) ∨
      (w = vm.pool.FREE ∧ ∀ i, ∀ f ∈ (P.chainAt i).map (·.frame), a.val ≠ P.addressOf f) ⦄ := by
  have h1 := hR.sizes.frames_eq
  have h2 := hR.sizes.room
  rcases address_cases hR hS a with ⟨i, f, k, hf, ha⟩ | ⟨hn, hk⟩
  · obtain ⟨w, e, hw⟩ := spec_iff.mp (kind_held hR hS hf ha)
    exact spec_of_eq e (.inl ⟨i, f, k, hf, ha, hw⟩)
  · unfold vm.pool.Pool.kind
    obtain ⟨w, e, ⟨g, hg, ha, hw⟩ | ⟨rfl, -⟩⟩ :=
      spec_iff.mp (kind_in_spec p.metadata p.base p.frames a (by omega))
    · exact spec_of_eq e
        (.inr ⟨UScalar.eq_of_val_eq ((hw.trans (hk g hg ha)).trans free_val.symm), hn⟩)
    · exact spec_of_eq e (.inr ⟨rfl, hn⟩)

/-! ## The head of a chain and the free stack -/

/-- `head` of the chain of a process slot, empty or not. -/
theorem head_spec (hR : PoolRepr p P) (hS : Sound P) {slot : U32}
    (hi : slot.val < P.chains.length) : vm.pool.Pool.head p slot ⦃ x =>
      x.map (·.val) = (P.chainAt slot.val).head?.map (P.addressOf ·.frame) ⦄ := by
  have h1 := hR.sizes.frames_eq
  have h2 := hR.sizes.room
  have hM : p.metadata.val.length ≤ Usize.max := p.metadata.property
  obtain ⟨d, hd, vd⟩ := spec_iff.mp (head_of_spec p.frames slot (by omega))
  obtain ⟨x, hx, vx⟩ := word_index p.metadata (i := d) (by omega)
  have e : x.val = ((P.chainAt slot.val).head?.map (·.frame)).getD NO_FRAME := by
    rw [vx, vd]
    refine (linked_iff.mp (hR.chains_eq slot.val hi).1).1.trans ?_
    cases P.chainAt slot.val <;> rfl
  obtain ⟨h3, h4⟩ := link_address hR.sizes hS e fun g hg => by
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hg
    exact ((hS.chain slot.val).2 _ (List.mem_map.mpr ⟨y, List.mem_of_head? hy, rfl⟩)).1
  obtain ⟨o, ho, vo⟩ := spec_iff.mp (address_or_none_spec p.base x h3)
  exact spec_of_eq (a := o) (by simp only [vm.pool.Pool.head, hd, hx, ho, bind_ok])
    (vo.trans (h4.trans (Option.map_map ..)))

/-- `top_frame`, for a pool with a free frame. -/
theorem top_frame_spec (hR : PoolRepr p P) (hS : Sound P) {rest : List Nat}
    (hs : P.stack = f :: rest) : vm.pool.Pool.top_frame p ⦃ a => a.val = P.addressOf f ⦄ := by
  have h1 := hR.sizes.frames_eq
  have ht := (top_eq hR hs).1
  have hB := (hS.fits hR.sizes).2
  have hf := (hS.free.2 f (by rw [hs]; exact List.mem_cons_self)).1
  rw [addressOf_eq hR.sizes, ← ht]
  exact address_of_spec p.base p.top (by omega)

/-- `free`, which reads the numbers of the pool alone. -/
theorem free_spec (h : PoolSizes p P) : vm.pool.Pool.free p ⦃ n => n.val = P.free ⦄ :=
  spec_of_eq rfl ((U32.cast_U64_val_eq _).trans h.count_eq)

/-! ## `take` -/

theorem resolve_error {T : Krepi.Spec.Objects.ObjectTable} {r : Krepi.Spec.Objects.ObjectRef}
    {y : Krepi.Spec.Objects.ObjectError} (h : T.resolve r .process = .error y) :
    y = .wrongPool ∨ y = .staleReference := by
  simp only [Krepi.Spec.Objects.ObjectTable.resolve, Krepi.Spec.Objects.Kind.pool?] at h
  split at h
  · exact .inl (Except.error.inj h).symm
  · split at h
    · split at h
      · cases h
      · exact .inr (Except.error.inj h).symm
    · exact .inr (Except.error.inj h).symm

/-- `take`: the frame of `State.take` and its pool, or the error of the reference or of an empty
stack with the pool as it was. -/
theorem take_spec {s : State} (h : s.Holds) {t : objects.ObjectTable}
    (ht : tableOf t = s.kernel.table) (hR : PoolRepr p s.pool) (r : objects.ObjectRef) :
    vm.pool.Pool.take p t r ⦃ x p' poolBack t' back =>
      (t' = t ∧ InPlace t back ∧ PoolInPlace p p' poolBack) ∧
        match x, s.take (refOf r) with
        | .Ok address, .ok (s', frame) =>
          word64 address = frame ∧ tableOf t' = s'.kernel.table ∧ PoolRepr p' s'.pool
        | .Err e, .error y => errorOf e = y ∧ p' = p
        | _, _ => False ⦄ := by
  have hS := sound_of_holds h
  obtain ⟨x, hx, ha⟩ := spec_iff.mp (resolve_spec t r .Process)
  rw [ht] at ha
  unfold vm.pool.Pool.take
  rw [hx, bind_ok]
  cases x with
  | Err e =>
    have ha : s.kernel.table.resolve (refOf r) .process = .error (objectErrorOf e) :=
      agrees_err_iff.mp ha
    have hr : s.resolve (refOf r) = .error (.ofObject (objectErrorOf e)) := by
      simp only [State.resolve, ha]
    have hs : s.take (refOf r) = .error (.ofObject (objectErrorOf e)) := by
      unfold State.take
      rw [hr]
      rfl
    rcases resolve_error ha with o | o <;> cases e <;>
      first
      | exact spec_of_eq rfl ⟨⟨rfl, inPlace_refl t, poolInPlace_refl p⟩, by
          rw [hs]
          exact ⟨rfl, rfl⟩⟩
      | cases o
  | Ok l =>
    obtain ⟨b, ha, -⟩ := agrees_ok_iff.mp ha
    have ha : s.kernel.table.resolve (refOf r) .process = .ok b := ha
    have hr : s.resolve (refOf r) = .ok r.slot.val := by
      simp only [State.resolve, ha, refOf_slot_toNat]
    cases hs : s.pool.stack with
    | nil =>
      have hc : p.count = 0#u32 :=
        UScalar.eq_of_val_eq (hR.sizes.count_eq.trans (congrArg List.length hs))
      have hs : s.take (refOf r) = .error .outOfPages := by
        unfold State.take Pool.take
        rw [hr, hs]
        rfl
      change WP.spec (if p.count = 0#u32 then _ else _) _
      rw [ite_eq_left hc]
      exact spec_of_eq rfl ⟨⟨rfl, inPlace_refl t, poolInPlace_refl p⟩, by
        rw [hs]
        exact ⟨rfl, rfl⟩⟩
    | cons f rest =>
      have hc : p.count ≠ 0#u32 := fun o => by
        have h1 := (top_eq hR hs).2.1
        have h2 : p.count.val = 0 := congrArg UScalar.val o
        omega
      have hi := (lt_of_occupied h (resolve_ok h hr).2.1).2
      obtain ⟨⟨a, p', back⟩, e, va, hI, hR', -⟩ :=
        spec_iff.mp (hold_spec hR hS hs hi loaded_val)
      have hs := take_iff.mpr ⟨_, hr, f, rest, hs, rfl⟩
      change WP.spec (if p.count = 0#u32 then _ else _) _
      rw [ite_eq_right hc, e, bind_ok]
      exact spec_of_eq rfl ⟨⟨rfl, inPlace_refl t, poolInPlace_handed hI⟩, by
        rw [hs]
        exact ⟨congrArg UInt64.ofNat va, ht, hR'⟩⟩

/-! ## `new` -/

/-- A loop over the words that counts from 0 to `n` and keeps what each round keeps. -/
theorem words_loop {body : Slice U32 × U32 → Result (ControlFlow (Slice U32 × U32) (Slice U32))}
    {n : Nat} {I : Nat → Slice U32 → Prop} {m : Slice U32} (h0 : I 0 m)
    (hc : ∀ m i, i.val < n → I i.val m →
      ∃ m' j, body (m, i) = ok (.cont (m', j)) ∧ j.val = i.val + 1 ∧ I (i.val + 1) m')
    (hd : ∀ m i, i.val = n → body (m, i) = ok (.done m)) :
    loop body (m, 0#u32) ⦃ r => I n r ⦄ := by
  apply loop.spec_decr_nat (measure := fun t : Slice U32 × U32 => n - t.2.val)
    (inv := fun t => t.2.val ≤ n ∧ I t.2.val t.1)
  · rintro ⟨m, i⟩ ⟨hi, hI⟩
    have hi : i.val ≤ n := hi
    have hI : I i.val m := hI
    rcases Nat.lt_or_eq_of_le hi with h | h
    · obtain ⟨m', j, hb, hj, hI'⟩ := hc m i h hI
      exact spec_of_eq hb ⟨⟨show j.val ≤ n by omega, show I j.val m' from hj ▸ hI'⟩,
        show n - j.val < n - i.val by omega⟩
    · exact spec_of_eq (hd m i h) (show I n m from h ▸ hI)
  · exact ⟨Nat.zero_le _, h0⟩

/-- The four words of frame `f` of a pool of `n` frames that are all free. -/
def FreeAt (n : Nat) (m : Slice U32) (f : Nat) : Prop :=
  word m (4 * f) = (if f + 1 < n then f + 1 else NO_FRAME) ∧ word m (4 * f + 1) = NO_FRAME ∧
    word m (4 * f + 2) = 0 ∧ word m (4 * f + 3) = 0

/-- `free_frames`: each frame is free and linked to the one after it, the last one to none, and the
words past the frames stay. -/
theorem free_frames_spec (m : Slice U32) (n : U32) (h : 4 * n.val ≤ m.val.length) :
    vm.pool.free_frames m n ⦃ m' => m'.val.length = m.val.length ∧
      (∀ f < n.val, FreeAt n.val m' f) ∧ ∀ c, 4 * n.val ≤ c → word m' c = word m c ⦄ := by
  have hM : m.val.length ≤ Usize.max := m.property
  have hn := u32_lt n
  unfold vm.pool.free_frames vm.pool.free_frames_loop
  refine words_loop (I := fun k m' => m'.val.length = m.val.length ∧
      (∀ f < k, FreeAt n.val m' f) ∧ ∀ c, 4 * k ≤ c → word m' c = word m c)
    ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩ (fun m' i hi => ?_)
    fun m' i hi => ?_
  · rintro ⟨hl, hf, hw⟩
    have hi' : i < n := by scalar_tac
    obtain ⟨w, x, q, k, u, hw', hx, hq, hk, hu, vx, vq, vk, vu⟩ := places (f := i) (by omega)
    obtain ⟨j, hj, vj⟩ := add_one i (by omega)
    obtain ⟨b, hb, vb⟩ : ∃ b : U32, (if j < n then ok j else ok vm.pool.NONE) = ok b ∧
        b.val = if i.val + 1 < n.val then i.val + 1 else NO_FRAME := by
      by_cases z : j < n
      · have z' : i.val + 1 < n.val := by scalar_tac
        exact ⟨j, ite_eq_left z, vj.trans (ite_eq_left z').symm⟩
      · have z' : ¬ i.val + 1 < n.val := by scalar_tac
        exact ⟨_, ite_eq_right z, none_val.trans (ite_eq_right z').symm⟩
    obtain ⟨m1, h1, l1, w1⟩ := word_update m' (i := x) b (by omega)
    obtain ⟨m2, h2, l2, w2⟩ := word_update m1 (i := q) vm.pool.NONE (by omega)
    obtain ⟨m3, h3, l3, w3⟩ := word_update m2 (i := k) vm.pool.FREE (by omega)
    obtain ⟨m4, h4, l4, w4⟩ := word_update m3 (i := u) 0#u32 (by omega)
    have u0 : (0#u32 : U32).val = 0 := rfl
    have ws : ∀ c, word m4 c = if c = 4 * i.val + 3 then 0 else if c = 4 * i.val + 2 then 0
        else if c = 4 * i.val + 1 then NO_FRAME
        else if c = 4 * i.val then b.val else word m' c := fun c => by
      rw [w4, w3, w2, w1, vu, vk, vq, vx, none_val, free_val, u0]
    have old : ∀ c, c < 4 * i.val ∨ 4 * i.val + 3 < c → word m4 c = word m' c := fun c hc => by
      rw [ws]
      split_ifs <;> omega
    refine ⟨m4, j, ?_, vj, by omega, fun f hf' => ?_, fun c hc =>
      (old c (by omega)).trans (hw c (by omega))⟩
    · show vm.pool.free_frames_loop.body n m' i = _
      simp only [vm.pool.free_frames_loop.body, hi', ↓reduceIte, hw', hj, hb, hx, h1, hq, h2, hk,
        h3, hu, h4, bind_ok]
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hf') with o | rfl
      · obtain ⟨g0, g1, g2, g3⟩ := hf f o
        exact ⟨(old _ (by omega)).trans g0, (old _ (by omega)).trans g1,
          (old _ (by omega)).trans g2, (old _ (by omega)).trans g3⟩
      · refine ⟨Eq.trans ?_ vb, ?_, ?_, ?_⟩ <;> rw [ws] <;> split_ifs <;> omega
  · have hi' : ¬ i < n := by scalar_tac
    show vm.pool.free_frames_loop.body n m' i = _
    simp only [vm.pool.free_frames_loop.body, hi', ↓reduceIte]

/-- `empty_chains`: each head is the link of no frame and the word after it 0, and all but the two
words of each process slot stay. -/
theorem empty_chains_spec (m : Slice U32) (frames n : U32)
    (h : 4 * frames.val + 2 * n.val ≤ m.val.length) :
    vm.pool.empty_chains m frames n ⦃ m' => m'.val.length = m.val.length ∧
      (∀ i < n.val, word m' (4 * frames.val + 2 * i) = NO_FRAME ∧
        word m' (4 * frames.val + 2 * i + 1) = 0) ∧
      ∀ c, c < 4 * frames.val ∨ 4 * frames.val + 2 * n.val ≤ c → word m' c = word m c ⦄ := by
  have hM : m.val.length ≤ Usize.max := m.property
  have hn := u32_lt n
  have c1 : (1#usize : Usize).val = 1 := rfl
  unfold vm.pool.empty_chains vm.pool.empty_chains_loop
  refine words_loop (I := fun k m' => m'.val.length = m.val.length ∧
      (∀ i < k, word m' (4 * frames.val + 2 * i) = NO_FRAME ∧
        word m' (4 * frames.val + 2 * i + 1) = 0) ∧
      ∀ c, c < 4 * frames.val ∨ 4 * frames.val + 2 * k ≤ c → word m' c = word m c)
    ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩ (fun m' i hi => ?_)
    fun m' i hi => ?_
  · rintro ⟨hl, hf, hw⟩
    have hi' : i < n := by scalar_tac
    obtain ⟨d, hd, vd⟩ := spec_iff.mp (head_of_spec frames i (by omega))
    obtain ⟨u, hu, vu⟩ := spec_iff.mp (Usize.add_spec (x := d) (y := 1#usize) (by omega))
    obtain ⟨j, hj, vj⟩ := add_one i (by omega)
    obtain ⟨m1, h1, l1, w1⟩ := word_update m' (i := d) vm.pool.NONE (by omega)
    obtain ⟨m2, h2, l2, w2⟩ := word_update m1 (i := u) 0#u32 (by omega)
    have u0 : (0#u32 : U32).val = 0 := rfl
    have ws : ∀ c, word m2 c = if c = 4 * frames.val + 2 * i.val + 1 then 0
        else if c = 4 * frames.val + 2 * i.val then NO_FRAME else word m' c := fun c => by
      rw [w2, w1, vu, c1, vd, none_val, u0]
    have old : ∀ c, c < 4 * frames.val + 2 * i.val ∨ 4 * frames.val + 2 * i.val + 1 < c →
        word m2 c = word m' c := fun c hc => by
      rw [ws]
      split_ifs <;> omega
    refine ⟨m2, j, ?_, vj, by omega, fun f hf' => ?_, fun c hc =>
      (old c (by omega)).trans (hw c (by omega))⟩
    · show vm.pool.empty_chains_loop.body frames n m' i = _
      simp only [vm.pool.empty_chains_loop.body, hi', ↓reduceIte, hd, h1, hu, h2, hj, bind_ok]
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hf') with o | rfl
      · exact ⟨(old _ (by omega)).trans (hf f o).1, (old _ (by omega)).trans (hf f o).2⟩
      · constructor <;> rw [ws] <;> split_ifs <;> omega
  · have hi' : ¬ i < n := by scalar_tac
    show vm.pool.empty_chains_loop.body frames n m' i = _
    simp only [vm.pool.empty_chains_loop.body, hi', ↓reduceIte]

/-- The walk along links to the next number. -/
theorem walk_range {next : Nat → Nat} : ∀ (n f : Nat),
    (∀ x, x + 1 < f + n → next x = x + 1) → walkFrom next f n = List.range' f n
  | 0, _, _ => rfl
  | 1, _, _ => rfl
  | n + 2, f, h => by
    rw [walkFrom, h f (by omega), List.range'_succ,
      walk_range (n + 1) (f + 1) fun x hx => h x (by omega)]

/-- `new`: the pool of `Pool.new` on all of the storage, which it gives back. -/
theorem new_spec (base : U64) (pages : U32) (m : Slice U32) (processes : U32)
    (h : 4 * pages.val + 2 * processes.val ≤ m.val.length) :
    vm.pool.Pool.new base pages m processes ⦃ p back =>
      PoolRepr p (.new (word64 base) pages.val processes.val) ∧
        p.metadata.val.length = m.val.length ∧ ∀ q, back q = q.metadata ⦄ := by
  obtain ⟨m1, e1, l1, f1, -⟩ := spec_iff.mp (free_frames_spec m pages (by omega))
  obtain ⟨m2, e2, l2, f2, w2⟩ := spec_iff.mp (empty_chains_spec m1 pages processes (by omega))
  refine spec_of_eq (a := (⟨base, pages, 0#u32, pages, processes, m2⟩, fun q => q.metadata))
    (by simp only [vm.pool.Pool.new, e1, e2, bind_ok])
    ⟨⟨⟨rfl, rfl, (List.length_replicate ..).symm, (List.length_range ..).symm, ?_⟩, ?_,
      fun f hf => ?_, fun i hi => ?_⟩, l2.trans l1, fun _ => rfl⟩
  · change 4 * pages.val + 2 * (List.replicate processes.val _).length ≤ m2.val.length
    rw [List.length_replicate]
    omega
  · refine (walk_range pages.val 0 fun x hx => ?_).trans (List.range_eq_range' ..).symm
    exact (w2 (4 * x) (.inl (by omega))).trans ((f1 x (by omega)).1.trans (ite_eq_left (by omega)))
  · have hf : f < pages.val := List.mem_range.mp hf
    exact ⟨hf, (w2 (4 * f + 2) (.inl (by omega))).trans (f1 f hf).2.2.1⟩
  · have hi : i < processes.val := Nat.lt_of_lt_of_eq hi (List.length_replicate ..)
    have e : (Pool.new (word64 base) pages.val processes.val).chainAt i = [] := by
      simp [Pool.chainAt, Pool.new, List.getD_eq_getElem?_getD, hi]
    rw [e]
    exact ⟨⟨(f2 i hi).1, rfl, rfl⟩, rfl⟩

end Krepi.Proofs.Vm.Refinement.PoolLemmas
