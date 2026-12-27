module

public import Krepi.SpecProperties.Vm.AlignCreation
public import Krepi.Proofs.Vm.OperationLemmas
import Krepi.Proofs.Vm.KernelLemmas
import Krepi.Proofs.Vm.OtherLemmas
import Mathlib.Util.CountHeartbeats

/-!
# VM: the takes and the private pages of a creation

The lemmas about the creation component that `Krepi.SpecProperties.Vm.AlignCreation` needs:

- `spawn_awaits`: a process that the step `spawn` of the objects component creates waits for the
  takes of its private pages;
- `commit_counts`: a commit of a creation finds its private pages among the free frames that the
  creation counts, and lowers that count by them;
- `takes_ok`: as many takes as there are pages left to take succeed, with the state after them;
- `next_of_chain` and `next_eq_none`: what `Pool::next` gives for an address;
- `commitPlans_named`: the plans of an image name the private pages in the order of a chain, by an
  induction over blocks of plans (`Covers`) that holds for any plan and any limits.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Vm.CreationLemmas

open Krepi.Spec
open Krepi.Spec.Vm
open Krepi.Spec.Objects (Limits ObjectRef)
open Krepi.SpecProperties.Vm
open Krepi.Proofs.Objects (except_bind_ok except_pure_ok toNat_ofNat_of_lt_capacity)
open Krepi.Proofs.Vm.KernelLemmas Krepi.Proofs.Vm.OperationLemmas Krepi.Proofs.Vm.OtherLemmas
open Krepi.Proofs.Vm.PoolLemmas Krepi.Proofs.Vm.SlotLemmas

variable {s s' : State} {i : Nat} {p : ObjectRef}

/-! ## The commit of a creation -/

/-- A process that the objects component creates with `pages` private pages waits for as many
takes, and its creation does not change the pool. -/
theorem spawn_awaits {creator : ObjectRef} {shares : Limits} {pages caps : UInt64} (h : s.Holds)
    (e : s.other (.kernel (.spawn creator shares pages caps false)) = some s') :
    s'.pool = s.pool ∧ ∃ child : ObjectRef,
      s.occupied child.slot.toNat = false ∧ Awaits s' child pages.toNat := by
  obtain ⟨-, -, i, o, -⟩ := spawn_effect h.1.1 (other_slots h e).1
  obtain ⟨g, hg⟩ := o.live
  have hi : (UInt32.ofNat i).toNat = i := toNat_ofNat_of_lt_capacity o.slot
  have h0 : s.occupied i = false := (occupied_eq s i).trans (congrArg Option.isSome o.before)
  have h1 : s'.occupied i = true := (occupied_eq s' i).trans (congrArg Option.isSome o.after)
  obtain ⟨hx, -, hc⟩ := other_creates h e h0 h1
  refine ⟨other_pool e, ⟨s'.kernel.table.number .process, UInt32.ofNat i, g⟩, hi.symm ▸ h0, ?_⟩
  unfold Awaits State.Running
  simp only [hi, hx, hc, Space.created, Regions.new, Regions.inFlight, Option.isSome_none, and_true]
  revert hg
  unfold State.resolve
  cases s'.kernel.table.resolve _ .process <;> exact id

private theorem mapError_ok {α ε ε' : Type} {x : Except ε α} {f : ε → ε'} {a : α}
    (h : x.mapError f = .ok a) : x = .ok a := by
  cases x <;> cases h
  rfl

/-- A check that a success has passed. -/
private theorem guard_ok {α ε : Type} {q : Prop} [Decidable q] {e : ε} {x : Except ε α} {b : α}
    (h : (if q then (throw e : Except ε PUnit) >>= fun _ => x else x) = .ok b) :
    ¬q ∧ x = .ok b := by
  split at h
  · cases h
  · next hq => exact ⟨hq, h⟩

private theorem commitStep_pages {plan : Loader.Plan} {entry : UInt64} {l : Loader.Limits} {n : Nat}
    (h : Loader.commitStep (some plan) entry l = .ok n) : n = plan.privatePages l := by
  dsimp only [Loader.commitStep] at h
  repeat' split at h
  all_goals cases h
  rfl

/-- The checks of a commit give what is staged and the private pages of its image, at most as many
as the free frames that the creation counts. -/
private theorem checks_ok {c : Creation.State} {decode : Creation.ClassDecoding}
    {creator thread : ObjectRef} {a : Creation.CommitArguments} {k : Creation.Checked}
    (h : c.spawnCommitChecks decode creator thread a = .ok k) :
    (c.recordAt creator).staging = some k.staged ∧
      k.pages = k.staged.plan.privatePages c.limits ∧ k.pages ≤ c.core.freeFrames := by
  unfold Creation.State.spawnCommitChecks at h
  dsimp only at h
  split at h
  case h_2 => cases h
  obtain ⟨-, h⟩ := guard_ok h
  obtain ⟨_, -, h⟩ := except_bind_ok.1 h
  obtain ⟨⟨_, _⟩, -, h⟩ := except_bind_ok.1 h
  obtain ⟨_, -, h⟩ := except_bind_ok.1 h
  dsimp only at h
  split at h
  case h_2 => cases h
  next staged hs =>
  obtain ⟨_, -, h⟩ := except_bind_ok.1 h
  obtain ⟨_, -, h⟩ := except_bind_ok.1 h
  obtain ⟨_, -, h⟩ := except_bind_ok.1 h
  obtain ⟨_, -, h⟩ := except_bind_ok.1 h
  obtain ⟨pages, hp, h⟩ := except_bind_ok.1 h
  obtain ⟨-, h⟩ := guard_ok h
  obtain ⟨_, -, h⟩ := except_bind_ok.1 h
  obtain ⟨_, -, h⟩ := except_bind_ok.1 h
  obtain ⟨_, -, h⟩ := except_bind_ok.1 h
  obtain ⟨_, -, h⟩ := except_bind_ok.1 h
  obtain ⟨_, -, h⟩ := except_bind_ok.1 h
  obtain ⟨_, hf, h⟩ := except_bind_ok.1 h
  obtain ⟨_, -, h⟩ := except_bind_ok.1 h
  obtain rfl := except_pure_ok.1 h
  rw [hs] at hp
  refine ⟨hs, commitStep_pages (mapError_ok hp), ?_⟩
  unfold Creation.Core.checkFrames at hf
  split at hf
  · next hn => exact hn
  · cases hf

private theorem requeue_frames {c c' : Creation.Core} {thread : ObjectRef} {now : UInt64}
    (h : c.requeue thread now = .ok c') : c'.freeFrames = c.freeFrames := by
  unfold Creation.Core.requeue at h
  split at h
  · split at h
    · obtain ⟨_, -, h⟩ := except_bind_ok.1 h
      cases except_pure_ok.1 h; rfl
    · cases except_pure_ok.1 h; rfl
  · cases except_pure_ok.1 h; rfl

/-- **The count of a commit of a creation**: the private pages of what is staged are at most the
free frames that it counts, and it lowers that count by them. -/
theorem commit_counts {c c' : Creation.State} {decode : Creation.ClassDecoding}
    {creator thread : ObjectRef} {a : Creation.CommitArguments} {now : UInt64}
    {given : Creation.Step}
    (h : c.spawnCommit decode creator thread a now false = .ok (c', given)) :
    ∃ staged, (c.recordAt creator).staging = some staged ∧
      staged.plan.privatePages c.limits ≤ c.core.freeFrames ∧
      c'.core.freeFrames = c.core.freeFrames - staged.plan.privatePages c.limits := by
  unfold Creation.State.spawnCommit at h
  obtain ⟨k, hk, h⟩ := except_bind_ok.1 h
  obtain ⟨⟨core, new⟩, hm, h⟩ := except_bind_ok.1 h
  obtain ⟨rfl, -⟩ := Prod.mk.inj (except_pure_ok.1 (guard_ok h).2)
  obtain ⟨hs, hp, hf⟩ := checks_ok hk
  refine ⟨_, hs, hp ▸ hf, ?_⟩
  unfold Creation.Core.makeChild at hm
  obtain ⟨⟨_, _⟩, -, hm⟩ := except_bind_ok.1 hm
  obtain ⟨_, hr, hm⟩ := except_bind_ok.1 hm
  obtain ⟨_, -, hm⟩ := except_bind_ok.1 hm
  obtain ⟨rfl, -⟩ := Prod.mk.inj (except_pure_ok.1 hm)
  rw [← hp, ← requeue_frames hr]
  rfl

/-! ## The takes -/

/-- **The takes of a creation**: for a process with `n` pages left to take and at least as many free
frames, `n` takes succeed. They give the frames of the top of the stack in its order and link each
at the head of the chain. No page is then left to take, and the other chains and the state of the
objects component are as they were. -/
theorem takes_ok {n : Nat} (h : s.Holds) (hr : s.Running p)
    (hc : (s.spaceAt p.slot.toNat).head.inFlight = false)
    (hu : (s.spaceAt p.slot.toNat).untaken = n) (hn : n ≤ s.pool.stack.length) :
    ∃ r, takes p n s = some r ∧
      r.2 = (s.pool.stack.take n).map (physicalAddress s.pool) ∧
      r.1.pool.stack = s.pool.stack.drop n ∧
      r.1.pool.chainAt p.slot.toNat =
        (s.pool.stack.take n).reverse.map (⟨·, .loaded⟩) ++ s.pool.chainAt p.slot.toNat ∧
      (∀ j, j ≠ p.slot.toNat → r.1.pool.chainAt j = s.pool.chainAt j) ∧
      (r.1.spaceAt p.slot.toNat).untaken = 0 ∧ r.1.kernel = s.kernel := by
  induction n generalizing s with
  | zero => exact ⟨(s, []), rfl, by simp, by simp, by simp, fun _ _ => rfl, hu, rfl⟩
  | succ n ih =>
    cases e : s.pool.stack with
    | nil => simp [e] at hn
    | cons f rest =>
      cases hj : s.resolve p with
      | error x => have := hr.1; rw [hj] at this; cases this
      | ok j =>
      obtain ⟨rfl, ho, -⟩ := SlotLemmas.resolve_ok h hj
      have ht := take_iff.2 ⟨_, hj, f, rest, e, rfl⟩
      obtain ⟨hx, hl⟩ := takeState_slot h ho f rest
      obtain ⟨r, e1, e2, e3, e4, e5, e6, e7⟩ := ih (take_holds h ⟨hr, hc, by omega⟩ ht)
        ⟨hr.1, by rw [hx]; exact hr.2⟩ (by rw [hx]; exact hc)
        (by rw [hx]; exact Nat.sub_eq_of_eq_add hu)
        (by rw [e] at hn; exact Nat.le_of_succ_le_succ hn)
      refine ⟨(r.1, .ofNat (s.pool.addressOf f) :: r.2), ?_, ?_, e3, ?_,
        fun j hj => (e5 j hj).trans ?_, e6, e7⟩
      · simp only [takes, ht, e1, Option.map_some]
      · rw [List.take_succ_cons, List.map_cons, e2]; rfl
      · rw [e4, hl, List.take_succ_cons]
        simp [takeState, State.changeSpace]
      · show (s.pool.chains.modify _ _).getD j [] = _
        rw [getD_modify, ite_eq_right fun q => hj q.1]
        rfl

/-! ## `Pool::next` -/

private theorem frameAt_physicalAddress {q : Pool} {f : Nat} (hf : f < q.frames)
    (hq : q.base.toNat + 4096 * q.frames ≤ 2 ^ 48) :
    q.frameAt (physicalAddress q f) = some f := by
  have ht : (physicalAddress q f).toNat = q.base.toNat + 4096 * f :=
    UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)
  unfold Pool.frameAt
  rw [List.find?_range_eq_some, ht]
  simp only [Pool.addressOf, PageTables.PAGE_SIZE, beq_self_eq_true, List.mem_range, hf, true_and,
    Bool.not_eq_true', beq_eq_false_iff_ne]
  omega

private theorem next_of_frameAt {q : Pool} {address : UInt64} {f : Nat}
    (hf : q.frameAt address = some f) :
    q.next address = (q.chains.findSome? (after f)).map (physicalAddress q) := by
  simp only [Pool.next, hf, Option.bind_eq_bind, Option.bind_some]
  cases q.chains.findSome? (after f) <;> rfl

private theorem chain_eq {j : Nat} (hj : j < s.pool.chains.length) :
    s.pool.chains[j] = s.pool.chainAt j := by
  simp [Pool.chainAt, List.getD_eq_getElem?_getD, hj]

/-- `Pool::next` of the frame at place `k` of a chain is the frame at the next place, if any. -/
theorem next_of_chain (h : s.Holds) {k : Nat} {q : Holding}
    (hq : (s.pool.chainAt i)[k]? = some q) : s.pool.next (physicalAddress s.pool q.frame) =
      (s.pool.chainAt i)[k + 1]?.map (physicalAddress s.pool ·.frame) := by
  obtain ⟨hb, hf, hs⟩ := holds_iff.1 h
  have hi : i < s.pool.chains.length := Decidable.byContradiction fun hn => by
    simp [Pool.chainAt, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (Nat.le_of_not_lt hn)] at hq
  have hn : ((s.pool.chainAt i).map (·.frame)).Nodup := by
    rcases (hs i (hb.spaces.trans hb.chains.symm ▸ hi)).1 with ⟨-, f⟩ | ⟨-, -, e⟩
    · exact f.shape.chain
    · simp [e] at hq
  obtain ⟨h1, -, h3⟩ := frame_of_chain hf (i := i)
    (List.mem_map.2 ⟨q, List.mem_of_getElem? hq, rfl⟩)
  have only : s.pool.chains.findSome? (after q.frame) = after q.frame (s.pool.chainAt i) := by
    cases e : s.pool.chains.findSome? (after q.frame) with
    | none =>
      exact (List.findSome?_eq_none_iff.1 e _ (chain_eq hi ▸ List.getElem_mem hi)).symm
    | some g =>
      obtain ⟨c, hc, eg⟩ := List.exists_of_findSome?_eq_some e
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hc
      rw [chain_eq hj] at eg
      by_cases hji : j = i
      · rw [← hji, eg]
      · rw [after_eq_none (h3 j hji)] at eg; cases eg
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 hq
  have split := (List.take_append_drop k (s.pool.chainAt i)).symm.trans
    (congrArg _ (List.drop_eq_getElem_cons hk))
  rw [next_of_frameAt (frameAt_physicalAddress h1 hb.within), only, congrArg (after _) split,
    after_eq (split ▸ hn), List.head?_drop, Option.map_map]
  rfl

/-- `Pool::next` gives nothing for an address that is not that of a frame on a chain. -/
theorem next_eq_none {address : UInt64} (hn : ∀ chain ∈ s.pool.chains, ∀ q ∈ chain,
    physicalAddress s.pool q.frame ≠ address) : s.pool.next address = none := by
  cases e : s.pool.frameAt address with
  | none => simp only [Pool.next, e]; rfl
  | some f =>
    have ha : physicalAddress s.pool f = address := by
      unfold Pool.frameAt at e
      have := List.find?_some e
      rw [beq_iff_eq] at this
      exact (congrArg UInt64.ofNat this).trans UInt64.ofNat_toNat
    rw [next_of_frameAt e, List.findSome?_eq_none_iff.2 fun c hc => after_eq_none fun hm => ?_]
    · rfl
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hm
      exact hn c hc q hq ha

/-! ## The private pages in the order of the plans -/

section Plans

variable {q : Pool} {chain : List UInt64}

/-- The block `l` of the plans of a creation leads from the private page `m` to the page `n`: when
the plans after it, from the frame at place `n` of `chain`, name each page with the frame at its
place, so do the block and those plans from the frame at place `m`. -/
private def Covers (q : Pool) (chain : List UInt64) (l : List Creation.Plan) (m n : Nat) : Prop :=
  ∀ rest, (∀ x ∈ pagesNamed q chain[n]? rest, x.1 < chain.length ∧ x.2 = chain[x.1]?) →
    ∀ x ∈ pagesNamed q chain[m]? (l ++ rest), x.1 < chain.length ∧ x.2 = chain[x.1]?

private theorem Covers.nil (m : Nat) : Covers q chain [] m m := fun _ h => h

private theorem Covers.append {l l' : List Creation.Plan} {a b c : Nat} (h : Covers q chain l a b)
    (h' : Covers q chain l' b c) : Covers q chain (l ++ l') a c := fun rest hr => by
  rw [List.append_assoc]
  exact h _ (h' rest hr)

private theorem covers_range {f : Nat → List Creation.Plan} {g : Nat → Nat} {n : Nat}
    (h : ∀ j < n, Covers q chain (f j) (g j) (g (j + 1))) :
    Covers q chain ((List.range n).flatMap f) (g 0) (g n) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    exact (ih fun j hj => h j (Nat.lt_succ_of_lt hj)).append (h n (Nat.lt_succ_self n))

private theorem covers_map (hq : ∀ k, chain[k]?.bind q.next = chain[k + 1]?) {m : Nat}
    (hm : m < chain.length) (address : Nat) (access : Creation.Access) :
    Covers q chain [.map address (.privatePage m) access] m (m + 1) := fun rest hr x hx => by
  rcases List.mem_cons.1 hx with rfl | hx
  · exact ⟨hm, rfl⟩
  · exact hr x (hq m ▸ hx)

private theorem covers_copy {m : Nat} (hm : m < chain.length) (offset bytes : Nat) :
    Covers q chain [.copy offset m bytes] m m := fun _ hr x hx => by
  rcases List.mem_cons.1 hx with rfl | hx
  · exact ⟨hm, rfl⟩
  · exact hr x hx

private theorem covers_segments (hq : ∀ k, chain[k]?.bind q.next = chain[k + 1]?) (base : Nat)
    (ts : List Loader.Segment) (first : Nat) (h : first + Loader.rwPages ts ≤ chain.length) :
    Covers q chain (Creation.segmentPlans base first ts) first (first + Loader.rwPages ts) := by
  induction ts generalizing first with
  | nil => exact .nil _
  | cons t ts ih =>
    have e : Loader.rwPages (t :: ts) = Loader.rwPages [t] + Loader.rwPages ts := by
      unfold Loader.rwPages
      rw [← List.sum_append, ← List.map_append, ← List.filter_append]
      rfl
    rw [e, ← Nat.add_assoc] at h ⊢
    refine .append (b := first + Loader.rwPages [t]) ?_ (ih _ h)
    by_cases hf : t.flags = Loader.FLAGS_RW
    · have hr : Loader.rwPages [t] = t.memoryPages := by simp [Loader.rwPages, hf]
      rw [hr] at h ⊢
      refine covers_range (g := (first + ·)) fun j hj => ?_
      have hm : first + j < chain.length := by omega
      simp only [Creation.pagePlans, hf, ite_true]
      refine .append (b := first + j) ?_ (covers_map hq hm _ _)
      split
      · exact covers_copy hm _ _
      · exact .nil _
    · have hr : Loader.rwPages [t] = 0 := by simp [Loader.rwPages, hf]
      rw [hr]
      refine covers_range (g := fun _ => first) fun j _ => ?_
      simp only [Creation.pagePlans, hf, ite_false]
      split <;> exact fun _ hr => hr

/-- **The private pages of an image in the order of a chain**: when `Pool::next` of each address of
`chain` is the next one, and the chain has an address for each private page of the image, every
private page that a plan of its commit names is a place of the chain, and the frame that the cursor
holds is the one at that place. -/
theorem commitPlans_named (hq : ∀ k, chain[k]?.bind q.next = chain[k + 1]?) (plan : Loader.Plan)
    (limits : Loader.Limits) (h : chain.length = plan.privatePages limits) :
    ∀ x ∈ pagesNamed q chain.head? (Creation.commitPlans plan limits),
      x.1 < chain.length ∧ x.2 = chain[x.1]? := by
  unfold Loader.Plan.privatePages at h
  have hs := covers_segments hq plan.offset.toNat plan.segments 0 (by omega)
  rw [Nat.zero_add] at hs
  have ht : Covers q chain (Creation.stackPlans limits (Loader.rwPages plan.segments))
      (Loader.rwPages plan.segments)
      (Loader.rwPages plan.segments + limits.imageStackPages.toNat) := by
    unfold Creation.stackPlans
    rw [List.map_eq_flatMap]
    exact covers_range (g := (Loader.rwPages plan.segments + ·)) fun j hj =>
      covers_map hq (by omega) _ _
  have := (hs.append ht) [] fun _ hx => absurd hx List.not_mem_nil
  rw [List.append_nil, ← List.head?_eq_getElem?] at this
  exact this

end Plans

end Krepi.Proofs.Vm.CreationLemmas
