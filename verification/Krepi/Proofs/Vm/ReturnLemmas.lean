module

public import Krepi.Proofs.Vm.KernelLemmas
public import Krepi.Proofs.Vm.OperationLemmas
import Mathlib.Util.CountHeartbeats

/-!
# VM: the return of a frame

The acknowledgement of a zero plan returns the frame of the plan to the pool. This module says what
the return leaves, for a state on which the invariants hold:

- `returnFrame_eq` and `returnPage_eq`: the return of a frame of the chain succeeds, with the state
  after it (`returned`) and the credit that it makes as a step `count` of the objects component;
- `holds_returned`: the invariants hold after the return and a change of the space of the same
  process, when the changed space fits the chain without the frame;
- `fits_decommit_zero`, `fits_release_zero` and `fits_revoke_zero`: it does, with the next cursor of
  each operation.

It also holds what the entries that return a frame or take some share: the step that a cursor gives
(`stepOf`), and what a step `count` writes (`only_count`) and leaves of the usages (`usage_count`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Vm.ReturnLemmas

open Krepi.Spec.Vm
open Krepi.Spec.Objects (CountedItem Direction Kernel ObjectRef)
open Krepi.Proofs.Vm.FitsLemmas Krepi.Proofs.Vm.KernelLemmas Krepi.Proofs.Vm.OperationLemmas
open Krepi.Proofs.Vm.PoolLemmas Krepi.Proofs.Vm.RangeLemmas Krepi.Proofs.Vm.SlotLemmas

variable {s : State} {p : ObjectRef} {i f : Nat} {kernel : Kernel} {rows : Nat} {x : Space}
  {c : List Holding} {w : Work}

/-! ## The space of one process slot -/

/-- What an entry gives when it leaves the cursor `cu`: the plan of the cursor or, without one, the
end `last` of the operation or of its step. -/
def stepOf (last : Step) : Option Cursor → Step
  | none => last
  | some c => .plan c.plan

/-- A new cursor and its plan, as a change of the space of the slot. -/
theorem give_eq (s : State) (i : Nat) (c : Cursor) :
    s.give i c = (s.changeSpace i (withCursor · (some c)), .plan c.plan) := rfl

/-- The end of an operation, as a change of the space of the slot. -/
theorem settle_eq (s : State) (i : Nat) (e : Step) :
    s.settle i e = (s.changeSpace i (withCursor · none), e) := rfl

/-- A change of a space reads that space alone. -/
theorem changeSpace_congr {g g' : Space → Space} (e : g (s.spaceAt i) = g' (s.spaceAt i)) :
    s.changeSpace i g = s.changeSpace i g' := by
  have : s.spaces.modify i g = s.spaces.modify i g' := by
    apply List.ext_getElem?
    intro j
    by_cases hj : i = j
    · subst hj
      cases hx : s.spaces[i]? with
      | none => simp [hx]
      | some y =>
        have : s.spaceAt i = y := by simp [State.spaceAt, List.getD_eq_getElem?_getD, hx]
        simp [hx, ← this, e]
    · simp [hj]
  simp [State.changeSpace, this]

/-- A reference that resolves here resolves in the object table. -/
theorem isOk_of_resolve (e : s.resolve p = .ok i) :
    (s.kernel.table.resolve p .process).isOk = true := by
  unfold State.resolve at e
  split at e <;> simp_all [Except.isOk, Except.toBool]

/-- In a state with a process a step `count` is one of the composed layer. -/
theorem apply_count (h : s.Holds) (ho : s.occupied i = true) (c : CountedItem) (n : UInt64)
    (d : Direction) : s.kernel.apply (.count p c n d false) = some (s.kernel.count p c n d false) :=
  ite_eq_left (booted_of_occupied h ho)

/-- **What a step `count` writes**: with it, a pool that keeps the other chains and as many numbers
for the bytes of the frames, an entry writes for one process slot alone. -/
theorem only_count (h : s.Holds) (e : s.resolve p = .ok i) {item : CountedItem} {n : UInt64}
    {d : Direction} (hc : s.kernel.count p item n d false = .ok kernel) {pool : Pool}
    {contents : List Nat} (base : pool.base = s.pool.base) (frames : pool.frames = s.pool.frames)
    (length : contents.length = s.contents.length)
    (chains : pool.chains.length = s.pool.chains.length)
    (chain : ∀ j, j ≠ i → pool.chainAt j = s.pool.chainAt j) (g : Space → Space) :
    Only s (State.changeSpace { s with kernel, pool, contents } i g) i := by
  obtain ⟨rfl, -, -⟩ := resolve_ok h e
  obtain ⟨wf, caps, boot, own, oth, -⟩ := count_effect (holds_iff.mp h).1.kernel hc
  refine ⟨wf, boot, caps, rfl, base, frames, length, chains, ?_, own, fun j hj => ?_, chain,
    fun j hj => (oth j hj).1, fun j hj => (oth j hj).2⟩
  · simp [State.changeSpace]
  · rw [spaceAt_changeSpace]; exact ite_eq_right fun hn => hj hn.1

/-- **The usages after a step `count`** of the item of the frames of kind `k`, with a pool `q` whose
chain holds as many frames of the kind more, or less, and as many of the other. -/
theorem usage_count (h : s.Holds) (e : s.resolve p = .ok i) {k : FrameKind} {n : UInt64}
    {d : Direction} (hc : s.kernel.count p k.item n d false = .ok kernel) {q : Pool}
    {contents : List Nat} {g : Space → Space}
    (same : ∀ j, j ≠ k → q.heldBy i j = s.pool.heldBy i j)
    (moved : match d with
      | .charge => q.heldBy i k = s.pool.heldBy i k + n.toNat
      | .credit => q.heldBy i k + n.toNat = s.pool.heldBy i k)
    (cap : q.heldBy i .committed ≤ s.config.vmPageCap.toNat)
    (untaken : (g (s.spaceAt i)).untaken = (s.spaceAt i).untaken)
    (outside : (g (s.spaceAt i)).outside = (s.spaceAt i).outside) :
    Usage (State.changeSpace { s with kernel, pool := q, contents } i g) i := by
  obtain ⟨rfl, ho, hl⟩ := resolve_ok h e
  obtain ⟨-, -, -, own, -, -, ctl, oth, amount⟩ := count_effect (holds_iff.mp h).1.kernel hc
  have key (j : FrameKind) (m : Nat)
      (u : s.Uses p.slot.toNat j.item (s.pool.heldBy p.slot.toNat j + m)) :
      ((recordIn kernel p.slot.toNat).get j.item.item).ordinary.toNat =
          q.heldBy p.slot.toNat j + m ∧
        ((recordIn kernel p.slot.toNat).get j.item.item).control.toNat = 0 ∧
        (kernel.heldAt p.slot.toNat).get j.item = q.heldBy p.slot.toNat j + m := by
    obtain ⟨u1, u2, u3⟩ := u
    change ((recordIn s.kernel p.slot.toNat).get j.item.item).ordinary.toNat = _ at u1
    by_cases hj : j = k
    · subst hj
      refine ⟨?_, (congrArg _ ctl).trans u2, ?_⟩ <;> cases d <;>
        dsimp only at moved amount <;> omega
    · obtain ⟨a, b⟩ := oth j.item (by cases j <;> cases k <;> simp_all [FrameKind.item])
      rw [same j hj, a, b]
      exact ⟨u1, u2, u3⟩
  have hx := spaceAt_self (s := { s with kernel, pool := q, contents }) hl g
  obtain ⟨u, -, v, o⟩ := ((holds_iff.mp h).2.2 _ hl).2
  have own' : (State.changeSpace { s with kernel, pool := q, contents } p.slot.toNat g).ownerAt
      p.slot.toNat = s.ownerAt p.slot.toNat := own _
  unfold Usage
  rw [hx, own']
  change _ ∧ _ ∧ State.Uses _ _ _ (_ + (g (s.spaceAt p.slot.toNat)).untaken +
    (g (s.spaceAt p.slot.toNat)).outside) ∧
      if _ then (g (s.spaceAt _)).untaken = 0 else (g (s.spaceAt _)).outside = 0
  rw [untaken, outside, Nat.add_assoc]
  rw [Nat.add_assoc] at v
  exact ⟨key .committed 0 u, cap, key .loaded _ v, o⟩

/-! ## The state after the return -/

/-- The state after the return of the frame `f` of process slot `i`, whose credit leaves the layer
`kernel`: the frame has left the chain for the top of the stack, and reads 0. -/
def returned (s : State) (i f : Nat) (kernel : Kernel) : State :=
  { s with kernel, pool := s.pool.giveBack i f, contents := s.contents.set f 0 }

/-- The bytes of the frames after the return: those of `f` are 0. -/
theorem contentAt_returned (s : State) (i f g : Nat) (kernel : Kernel) :
    (returned s i f kernel).contentAt g = if g = f then 0 else s.contentAt g := by
  simp only [State.contentAt, returned, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases hg : f = g
  · subst hg; by_cases hl : f < s.contents.length <;> simp [hl]
  · simp [hg, Ne.symm hg]

/-- The chain after the return: the frame has left it. -/
theorem chainAt_returned (s : State) (i f : Nat) (kernel : Kernel) :
    (returned s i f kernel).pool.chainAt i = (s.pool.chainAt i).filter (·.frame != f) :=
  (chainAt_giveBack s.pool i f i).trans (ite_eq_left rfl)

/-- **The return of a frame of the chain succeeds.** The ordinary usage of the item of its kind
counts it, so the credit of one page is a step of the objects component. -/
theorem returnFrame_eq (h : s.Holds) (e : s.resolve p = .ok i) {k : FrameKind}
    (hf : ⟨f, k⟩ ∈ s.pool.chainAt i) :
    ∃ kernel, s.kernel.count p k.item 1 .credit false = .ok kernel ∧
      s.returnFrame p i f = .ok (returned s i f kernel) := by
  obtain ⟨rfl, ho, hl⟩ := resolve_ok h e
  have hk := (kindOf_eq_some (fits_of_holds h hl ho).shape.chain).mpr hf
  have pos : 1 ≤ s.pool.heldBy p.slot.toNat k :=
    List.countP_pos_iff.mpr ⟨_, hf, by simp⟩
  obtain ⟨⟨u, -, -⟩, -, ⟨v, -, -⟩, -⟩ := ((holds_iff.mp h).2.2 _ hl).2
  have hn : (1 : UInt64).toNat ≤
      ((recordIn s.kernel p.slot.toNat).get k.item.item).ordinary.toNat := by
    change 1 ≤ ((s.recordAt p.slot.toNat).get k.item.item).ordinary.toNat
    cases k
    · rw [show FrameKind.committed.item = .committedPages from rfl, u]; exact pos
    · rw [show FrameKind.loaded.item = .loadedPages from rfl, v]; omega
  obtain ⟨kernel, hc⟩ := count_credit (holds_iff.mp h).1.kernel (isOk_of_resolve e) hn
  refine ⟨kernel, hc, ?_⟩
  simp only [State.returnFrame, hk, State.count, hc]
  rfl

/-- The usages after the return: the item of the kind of the frame counts one page less, and the
chain holds one frame less of it. -/
theorem usage_returned (h : s.Holds) (e : s.resolve p = .ok i) {k : FrameKind}
    (hf : ⟨f, k⟩ ∈ s.pool.chainAt i)
    (hc : s.kernel.count p k.item 1 .credit false = .ok kernel) {g : Space → Space}
    (untaken : (g (s.spaceAt i)).untaken = (s.spaceAt i).untaken)
    (outside : (g (s.spaceAt i)).outside = (s.spaceAt i).outside) :
    Usage ((returned s i f kernel).changeSpace i g) i := by
  obtain ⟨-, ho, hl⟩ := resolve_ok h e
  obtain ⟨a, b, hab⟩ := List.append_of_mem hf
  have hd := (fits_of_holds h hl ho).shape.chain
  rw [hab] at hd
  have held (j : FrameKind) : (s.pool.giveBack i f).heldBy i j + (if k = j then 1 else 0) =
      s.pool.heldBy i j := by
    rw [Pool.heldBy, (chainAt_giveBack s.pool i f i).trans (ite_eq_left rfl), Pool.heldBy, hab,
      filter_frame hd]
    simp only [List.countP_append, List.countP_cons, beq_iff_eq]
    omega
  refine usage_count (contents := s.contents.set f 0) h e hc
    (fun j hj => (Nat.add_zero _).symm.trans ((congrArg _ (ite_eq_right hj.symm).symm).trans
      (held j))) ((congrArg _ (ite_eq_left rfl).symm).trans (held k)) ?_ untaken outside
  exact Nat.le_trans (Nat.le.intro (held .committed)) ((holds_iff.mp h).2.2 _ hl).2.2.1

/-- **The invariants after the return of a frame** and a change of the space of its process that
leaves no commit in progress and keeps the private pages to take and outside the pool: they hold
when the changed space fits the chain without the frame. -/
theorem holds_returned (h : s.Holds) (e : s.resolve p = .ok i) {k : FrameKind}
    (hf : ⟨f, k⟩ ∈ s.pool.chainAt i)
    (hc : s.kernel.count p k.item 1 .credit false = .ok kernel) {g : Space → Space}
    (untaken : (g (s.spaceAt i)).untaken = (s.spaceAt i).untaken)
    (outside : (g (s.spaceAt i)).outside = (s.spaceAt i).outside)
    (commit : ∀ w, (g (s.spaceAt i)).head.cursor ≠ some (.commit w))
    (fits : Fits s.rows (g (s.spaceAt i)) ((s.pool.chainAt i).filter (·.frame != f))) :
    ((returned s i f kernel).changeSpace i g).Holds := by
  obtain ⟨-, ho, hl⟩ := resolve_ok h e
  have hx := spaceAt_self (s := returned s i f kernel) hl g
  have hch : ((returned s i f kernel).changeSpace i g).pool.chainAt i =
    (s.pool.chainAt i).filter (·.frame != f) := chainAt_returned s i f kernel
  have only : Only s ((returned s i f kernel).changeSpace i g) i := by
    refine only_count (pool := s.pool.giveBack i f) (contents := s.contents.set f 0) h e hc rfl rfl
      (List.length_set ..) (List.length_modify ..) (fun j hj => ?_) g
    exact (chainAt_giveBack s.pool i f j).trans (ite_eq_right hj)
  refine holds_of_only h only ho ?_ (fun a ha => ?_) (fun a _ hn => ?_)
    (fun w hw => absurd (hx ▸ hw) (commit w)) (by rw [hx, hch]; exact fits)
    (usage_returned h e hf hc untaken outside)
  · obtain ⟨a, b, hab⟩ := List.append_of_mem hf
    have hd := (fits_of_holds h hl ho).shape.chain
    rw [hab] at hd
    rw [hch, hab, filter_frame hd]
    change ((f :: s.pool.stack) ++ (a ++ b).map (·.frame)).Perm _
    simp only [List.map_append, List.map_cons, List.cons_append, ← List.append_assoc]
    exact List.perm_middle.symm
  · refine (contentAt_returned s i f a kernel).trans ?_
    split
    · rfl
    · next hne => exact (holds_iff.mp h).2.1.stack a ((List.mem_cons.mp ha).resolve_left hne)
  · refine (contentAt_returned s i f a kernel).trans (ite_eq_right fun ha => hn ?_)
    exact ha ▸ List.mem_map_of_mem hf

/-! ## The space without the frame -/

/-- The space with one page less in the count of the region that starts at `v`. -/
def lowered (v : Nat) (x : Space) : Space :=
  { x with head := x.head.change v fun r => { r with count := r.count - 1 } }

/-- **The return of the frame of the page in flight** of a decommit or a release: the frame is
returned, and the row of its region counts one page less. -/
theorem returnPage_eq (h : s.Holds) (e : s.resolve p = .ok i) {k : FrameKind}
    (hf : ⟨w.frame, k⟩ ∈ s.pool.chainAt i) {r : Region} (hr : r ∈ (s.spaceAt i).head.regions)
    (hw : r.start = w.region) :
    ∃ kernel, s.kernel.count p k.item 1 .credit false = .ok kernel ∧
      s.returnPage p i w = .ok ((returned s i w.frame kernel).changeSpace i (lowered w.region),
        { r with count := r.count - 1 }) := by
  obtain ⟨-, ho, hl⟩ := resolve_ok h e
  have rows := (fits_of_holds h hl ho).shape.rows
  obtain ⟨kernel, hc, er⟩ := returnFrame_eq h e hf
  refine ⟨kernel, hc, ?_⟩
  have hs : ((returned s i w.frame kernel).spaceAt i).head.startingAt w.region = some r :=
    (startingAt_eq_some rows).mpr ⟨hr, hw⟩
  simp only [State.returnPage, er]
  change (match ((returned s i w.frame kernel).spaceAt i).head.startingAt w.region with
    | none => throw Error.invalidState
    | some r => pure _) = _
  rw [hs]
  refine congrArg Except.ok (Prod.ext (changeSpace_congr ?_) rfl)
  have (q : Region) (hq : q ∈ (s.spaceAt i).head.regions) :
      (if q.start = w.region then { r with count := r.count - 1 } else q) =
        if q.start = w.region then { q with count := q.count - 1 } else q := by
    split
    · next hs => rw [eq_of_start rows hq hr (hs.trans hw.symm)]
    · rfl
  exact congrArg (fun l => ({ s.spaceAt i with
    head := { (s.spaceAt i).head with regions := l } } : Space)) (List.map_congr_left this)

/-- The next page of an operation stays with the return of a frame, which changes no leaf. -/
theorem next_returned (hl : i < s.spaces.length) {q : Leaf → Bool} {v region page stop : Nat} :
    (((returned s i f kernel).changeSpace i (lowered v)).spaceAt i).next q region page stop =
      (s.spaceAt i).next q region page stop := by
  rw [spaceAt_self (s := returned s i f kernel) hl]; rfl

/-- The shape of a space does not read its cursor. -/
theorem shape_withCursor (h : Shape rows x c) (o : Option Cursor) : Shape rows (withCursor x o) c :=
  shape_head h rfl h.length h.rows fun _ _ r hr hc => ⟨r, hr, hc⟩

/-- A page less in the count of a region keeps `Swept` and `SweptFrom`, which read no count. -/
theorem swept_lowered (h : Swept x) (v : Nat) : Swept (lowered v x) := by
  intro q hq l hl hc
  obtain ⟨r, hr, rfl⟩ := mem_change.1 hq
  have := h r hr l hl
  split at hc <;> split <;> exact this hc

@[inherit_doc swept_lowered] theorem sweptFrom_lowered {u page : Nat} (h : SweptFrom x u page)
    (v : Nat) : SweptFrom (lowered v x) u page := by
  intro q hq l hl hc
  obtain ⟨r, hr, rfl⟩ := mem_change.1 hq
  have := h r hr l hl
  split at hc <;> split <;> exact this hc

/-- The shape of a space for its chain without a frame that no leaf maps. -/
theorem shape_filter (h : Shape rows x c) (hf : ∀ l ∈ x.leaves, l.frame ≠ f) :
    Shape rows x (c.filter (·.frame != f)) where
  length := h.length
  rows := h.rows
  chain := h.chain.sublist (List.filter_sublist.map _)
  pages := h.pages
  frames := h.frames
  held l hl := by
    have hm {k : FrameKind} (hk : ⟨l.frame, k⟩ ∈ c) :
        ⟨l.frame, k⟩ ∈ c.filter (·.frame != f) :=
      List.mem_filter.mpr ⟨hk, by simpa using hf l hl⟩
    rcases h.held l hl with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩
    · exact .inl ⟨h1, h2, hm h3, h4⟩
    · exact .inr ⟨h1, hm h2, h3⟩
  unmapped := h.unmapped
  root := h.root
  counted := h.counted

/-- **The space after the return of the frame in transit of a region**, whose count falls by one
with it, is quiet for the chain without the frame. -/
theorem quiet_return (h : Fits rows x c) (hr : x.reset = false) {v : Nat} (ht : transit x c = [f])
    (hv : x.head.cursor.bind (·.region) = some v) (hf : ∀ l ∈ x.leaves, l.frame ≠ f) :
    Quiet rows (lowered v x) (c.filter (·.frame != f)) where
  shape := shape_filter (shape_change h.shape fun r hr _ => ⟨rfl, rfl,
    Nat.le_trans (Nat.sub_le _ _) (h.shape.rows.shape r hr).2.2.2.1,
    (h.shape.rows.shape r hr).2.2.2.2⟩) hf
  mapped _ g hg := by
    obtain ⟨hg, hne⟩ := List.mem_filter.mp hg
    refine (h.mapped hr g hg).resolve_right fun hg => ?_
    rw [ht, List.mem_singleton] at hg
    simp [hg] at hne
  counts _ q hq := by
    obtain ⟨r, hm, rfl⟩ := mem_change.1 hq
    have hc := h.counts hr r hm
    by_cases hs : r.start = v
    · subst hs
      simp only [transitOf, hv, ite_true, ht, List.length_singleton] at hc
      simp only [ite_true]
      exact Nat.sub_eq_of_eq_add hc
    · simp only [transitOf, hv, Option.some.injEq, Ne.symm hs, ite_false, Nat.add_zero] at hc
      simp only [hs, ite_false]
      exact hc

/-! ## The next cursor after a zero plan -/

/-- The space after the zero plan of a page of a decommit: the cursor of the next page or none. -/
theorem fits_decommit_zero (h : Fits rows x c) (hc : x.head.cursor = some (.decommit w true)) :
    Fits rows (withCursor (lowered w.region x)
      ((x.next (fun _ => true) w.region (w.page + 1) w.stop).map (.decommit · false)))
      (c.filter (·.frame != w.frame)) := by
  have hs := h.settled
  simp only [Settled, hc, InFlight, ite_true] at hs
  obtain ⟨hr, ⟨r, hm, e, hl, h1, h2, h3⟩, ⟨-, hf⟩, later⟩ := hs
  have q := quiet_return h hr (by simp [transit, hc, Cursor.inTransit])
    (v := w.region) (by simp [hc, Cursor.region]) hf.2
  have sw := swept_lowered (swept_of_fits h hr (by simp [hc])) w.region
  cases hn : x.next (fun _ => true) w.region (w.page + 1) w.stop with
  | none => exact fits_idle q fun _ => sw
  | some w' =>
    exact next_decommit_fits q hr sw (r := { r with count := r.count - 1 })
      (mem_change.2 ⟨r, hm, ite_eq_left e⟩) hl (Nat.le_succ_of_le h1) h3
      (fun p hp => later p hp) (e ▸ hn)

/-- The space after the zero plan of a page of a step of a release: the cursor of the next page or,
without one, the end of the step, whose row counts one page less. -/
theorem fits_release_zero (h : Fits rows x c) (hc : x.head.cursor = some (.release w true))
    {r : Region} (hm : r ∈ x.head.regions) (e : r.start = w.region) :
    Fits rows
      (match x.next (fun _ => true) w.region (w.page + 1) w.stop with
        | none => ended { r with count := r.count - 1 } (lowered w.region x)
        | some w' => withCursor (lowered w.region x) (some (.release w' false)))
      (c.filter (·.frame != w.frame)) := by
  have hs := h.settled
  simp only [Settled, hc, InFlight, ite_true] at hs
  obtain ⟨hr, ⟨r', hm', e', ⟨hp, hstop⟩, h1, h2, h3⟩, hpage, hf⟩ := hs
  obtain rfl := eq_of_start h.shape.rows hm' hm (e'.trans e.symm)
  have q := quiet_return h hr (by simp [transit, hc, Cursor.inTransit])
    (v := w.region) (by simp [hc, Cursor.region]) hf.2
  have sw : SweptFrom x w.region (w.page + 1) := by
    intro g hg l hl hin
    have := h.swept hr g hg l hl hin
    simp only [Regions.sweptTo, hc] at this
    split
    · next he =>
      rw [ite_eq_left he] at this
      exact Nat.lt_of_le_of_ne this (Ne.symm (leafAt_eq_none.mp hpage l hl))
    · next he => rwa [ite_eq_right he] at this
  have sw : SweptFrom (lowered w.region x) r'.start (w.page + 1) :=
    sweptFrom_lowered (e'.symm ▸ sw) w.region
  have hmem : { r' with count := r'.count - 1 } ∈ (lowered w.region x).head.regions :=
    mem_change.2 ⟨r', hm', ite_eq_left e⟩
  split
  · next hn =>
    rw [← e, hstop] at hn
    exact endRelease_fits q hr hmem (swept_of_next q hmem sw hn)
  · next w' hn =>
    rw [← e, hstop] at hn
    exact next_release_fits q hr hmem hp sw (Nat.le_succ_of_le h1) hn

/-- The next cursor of a step of a revocation that may still take `left` frames, the one of the plan
in flight among them, with `rest` the chain after that frame. -/
def revokeNext (rest : List Holding) (left : Nat) : Option Cursor :=
  if 2 ≤ left then rest.head?.map fun g => .revoke g.frame (left - 1) else none

/-- The space after a zero plan of a revocation, whose frame headed the chain. -/
theorem fits_revoke_zero {k : FrameKind} {left : Nat} {rest : List Holding}
    (h : Fits rows x (⟨f, k⟩ :: rest)) (hc : x.head.cursor = some (.revoke f left)) :
    Fits rows (withCursor x (revokeNext rest left)) rest := by
  have hs := h.settled
  simp only [Settled, hc] at hs
  obtain ⟨hr, -, h1, h2⟩ := hs
  have hl := h.shape.unmapped hr
  have hrest : (⟨f, k⟩ :: rest).filter (·.frame != f) = rest := filter_frame (a := []) h.shape.chain
  have shape := shape_withCursor
    (shape_filter (f := f) h.shape (by simp [hl])) (revokeNext rest left)
  rw [hrest] at shape
  have hf : x.reset ≠ false := by simp [hr]
  refine ⟨shape, fun hn => absurd hn hf, fun hn => absurd hn hf, fun hn => absurd hn hf, ?_⟩
  unfold revokeNext
  split
  · cases rest with
    | nil => simp only [Settled, withCursor, List.head?_nil, Option.map_none]
    | cons g rest =>
      simp only [Settled, withCursor, List.head?_cons, Option.map_some]
      exact ⟨hr, ⟨g, rest, rfl, rfl⟩, by omega, by omega⟩
  · simp only [Settled, withCursor]

end Krepi.Proofs.Vm.ReturnLemmas
