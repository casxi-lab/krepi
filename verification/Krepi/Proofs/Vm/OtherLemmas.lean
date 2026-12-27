module

public import Krepi.Proofs.Vm.KernelLemmas
public import Krepi.Proofs.Vm.SlotLemmas
public import Krepi.SpecProperties.Vm.Align
public import Krepi.SpecProperties.Vm.AlignPages
import Krepi.Proofs.Vm.PoolLemmas
import Krepi.Proofs.Vm.RangeLemmas
import Mathlib.Util.CountHeartbeats

/-!
# VM: the steps of the other components

For each step of `State.other`, what its success says and the state after it:

- a step of the objects component gives `kernelState`; `other_slots` says what it leaves of each
  process slot, by the three cases of `SlotAfter`: the slot is kept, it holds a new process, or its
  process is gone;
- `other_tables`, `other_copy`, `other_mapLoaded`, `other_write` and `other_reset` give the
  premises of the other steps and the state after them as an explicit change.

From these follow the invariants after any such step (`other_holds`), that none changes the pool
(`other_pool`), what stays of a process whose tables the step does not write (`other_keeps`), the
space of a process that a step creates (`other_creates`), and the statement
`Krepi.SpecProperties.Vm.OthersWriteWithin` (`others_write_within`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Vm.OtherLemmas

open Krepi.Spec.Vm
open Krepi.Spec.Objects (Action CountedItem Kernel ObjectRef Owner)
open Krepi.SpecProperties.Vm (OthersWriteWithin bytesBy spaceBy writesTables)
open Krepi.Proofs.Vm.KernelLemmas Krepi.Proofs.Vm.SlotLemmas
open Krepi.Proofs.Vm.PoolLemmas (kindOf_eq_some)
open Krepi.Proofs.Vm.RangeLemmas (contains_iff leafAt_eq_none leafAt_eq_some window_of_rows)

variable {s s' : State} {i j : Nat} {p : ObjectRef} {a : Action} {k : Kernel}

/-! ## What a step of the objects component leaves -/

/-- The state after a step `a` of the objects component that leaves the layer `k`. -/
def kernelState (s : State) (a : Action) (k : Kernel) : State :=
  { s with kernel := k, spaces := s.spaces.mapIdx (s.spaceAfter a k) }

/-- A step of the objects component is one that its layer makes and that this component admits. -/
theorem other_kernel (e : s.other (.kernel a) = some s') :
    ∃ k, s.kernel.apply a = some (.ok k) ∧ s.admits a = true ∧ s' = kernelState s a k := by
  simp only [State.other] at e
  split at e
  · next k hk =>
    split at e
    · next ha => exact ⟨k, hk, ha, (Option.some.inj e).symm⟩
    · cases e
  all_goals cases e

private theorem space_after (hj : j < s.spaces.length) :
    (kernelState s a k).spaceAt j = s.spaceAfter a k j (s.spaceAt j) := by
  simp [kernelState, State.spaceAt, List.getD_eq_getElem?_getD, hj]

private theorem occupied_of_owner {o : Option Owner} (e : ownerIn s.kernel j = o) :
    s.occupied j = o.isSome :=
  (occupied_eq s j).trans (congrArg Option.isSome e)

/-- What a step `a` of the objects component from `s` to `s'` leaves of process slot `j`. -/
inductive SlotAfter (s s' : State) (a : Action) (j : Nat) : Prop where
  /-- The slot keeps its process, or stays empty, with its usages and its space. -/
  | kept (keep : Kept s.kernel s'.kernel j) (space : s'.spaceAt j = s.spaceAt j)
  /-- The slot was empty and holds a new process, that of the boot of the root with the limit of
  committed pages of the `Config`. -/
  | created (before : s.occupied j = false) (after : s'.occupied j = true)
      (space : s'.spaceAt j = .created a)
      (new : ∃ u v, Space.created a = ⟨.new, [], 1, false, u, v⟩) (usage : Usage s' j)
      (limit : s'.ownerAt j = some .kernel →
        ((s'.recordAt j).get .committedPages).limit.toNat = s.config.rootVmPages.toNat)
  /-- The step reaps the process of the slot, which had no region and no frame. -/
  | freed (before : s.occupied j = true) (after : s'.occupied j = false)
      (ends : writesTables j (.kernel a) = true) (space : s'.spaceAt j = .empty)
      (was : { s.spaceAt j with tables := 0, reset := false } = Space.empty)
      (chain : s.pool.chainAt j = []) (usage : Usage s' j)

private theorem slot_kept (hj : j < s.spaces.length) (h : Kept s.kernel k j) :
    SlotAfter s (kernelState s a k) a j := by
  refine .kept h ?_
  have e : ({ s with kernel := k } : State).occupied j = s.occupied j :=
    (occupied_of_owner (s := { s with kernel := k }) h.owner).trans (occupied_of_owner rfl).symm
  rw [space_after hj]
  unfold State.spaceAfter
  rw [e]
  cases s.occupied j <;> rfl

private theorem heldBy_nil (e : s.pool.chainAt j = []) (q : FrameKind) : s.pool.heldBy j q = 0 := by
  unfold Pool.heldBy; rw [e]; rfl

/-- The usages of a slot whose chain is empty, from the values of the layer. -/
private theorem usage_nil {x : Space} (hx : (kernelState s a k).spaceAt j = x)
    (hc : s.pool.chainAt j = [])
    (committed : ((recordIn k j).get .committedPages).ordinary.toNat = 0 ∧
      ((recordIn k j).get .committedPages).control.toNat = 0 ∧
      (k.heldAt j).get .committedPages = 0)
    (loaded : ((recordIn k j).get .loadedPages).ordinary.toNat = x.untaken + x.outside ∧
      ((recordIn k j).get .loadedPages).control.toNat = 0 ∧
      (k.heldAt j).get .loadedPages = x.untaken + x.outside)
    (own : (ownerIn k j = some .kernel → x.untaken = 0) ∧
      (ownerIn k j ≠ some .kernel → x.outside = 0)) : Usage (kernelState s a k) j := by
  have h1 : (kernelState s a k).pool.heldBy j .committed = 0 := heldBy_nil (s := s) hc _
  have h2 : (kernelState s a k).pool.heldBy j .loaded = 0 := heldBy_nil (s := s) hc _
  unfold Usage State.Uses
  rw [hx, h1, h2, Nat.zero_add]
  refine ⟨committed, Nat.zero_le _, loaded, ?_⟩
  split
  · next e => exact own.1 e
  · next e => exact own.2 e

private theorem slot_created (h : s.Holds) (hj : j < s.spaces.length) {owner : Owner}
    {pages : UInt64} {u v : Nat} (o : Occupied s.kernel k j owner pages)
    (hs : Space.created a = ⟨.new, [], 1, false, u, v⟩) (hu : pages.toNat = u + v)
    (hw : (owner = .kernel → u = 0) ∧ (owner ≠ .kernel → v = 0))
    (hl : owner = .kernel →
      ((recordIn k j).get .committedPages).limit.toNat = s.config.rootVmPages.toNat) :
    SlotAfter s (kernelState s a k) a j := by
  have h0 : s.occupied j = false := occupied_of_owner o.before
  have h1 : (kernelState s a k).occupied j = true :=
    occupied_of_owner (s := kernelState s a k) o.after
  have hx : (kernelState s a k).spaceAt j = .created a := by
    rw [space_after hj]
    unfold State.spaceAfter
    simp only [h0, show ({ s with kernel := k } : State).occupied j = true from h1]
  obtain ⟨ok, ⟨-, -, u1⟩, -, ⟨-, -, u2⟩, -⟩ := (holds_iff.mp h).2.2 j hj
  obtain ⟨-, he, hc⟩ := ok.resolve_left fun e => by simp [h0] at e
  rw [heldBy_nil hc] at u1 u2
  rw [he] at u2
  refine .created h0 h1 hx ⟨u, v, hs⟩ (usage_nil (hx.trans hs) hc ⟨?_, ?_, ?_⟩ ⟨?_, ?_, ?_⟩
    ⟨fun e => hw.1 (Option.some.inj (o.after.symm.trans e)),
      fun e => hw.2 fun e' => e (o.after.trans (congrArg some e'))⟩)
    fun e => hl (Option.some.inj (o.after.symm.trans e))
  · rw [o.committed.1]; rfl
  · rw [o.committed.2.1]; rfl
  · rw [o.committed.2.2]; exact u1
  · rw [o.loaded.1]; exact hu
  · rw [o.loaded.2.1]; rfl
  · rw [o.loaded.2.2, u2]; exact (Nat.zero_add _).trans hu

private theorem slot_freed (h : s.Holds) (hj : j < s.spaces.length)
    (before : (ownerIn s.kernel j).isSome = true) (after : ownerIn k j = none)
    (record : recordIn k j = .zero) (held : k.heldAt j = s.kernel.heldAt j)
    (none : ∀ c, Paged c → ((recordIn s.kernel j).get c.item).ordinary = 0)
    (ends : writesTables j (.kernel a) = true) (head : (s.spaceAt j).head = .new) :
    SlotAfter s (kernelState s a k) a j := by
  have h0 : s.occupied j = true := (occupied_eq s j).trans before
  have h1 : (kernelState s a k).occupied j = false :=
    occupied_of_owner (s := kernelState s a k) after
  have hx : (kernelState s a k).spaceAt j = .empty := by
    rw [space_after hj]
    unfold State.spaceAfter
    simp only [h0, show ({ s with kernel := k } : State).occupied j = false from h1]
  obtain ⟨-, ⟨u1, -, u2⟩, -, ⟨u3, -, u4⟩, -⟩ := (holds_iff.mp h).2.2 j hj
  have z1 : ((s.recordAt j).get CountedItem.committedPages.item).ordinary = 0 := none _ (.inl rfl)
  have z2 : ((s.recordAt j).get CountedItem.loadedPages.item).ordinary = 0 := none _ (.inr rfl)
  rw [z1, UInt64.toNat_zero] at u1
  rw [z2, UInt64.toNat_zero] at u3
  have hc : s.pool.chainAt j = [] := by
    have n1 := List.countP_eq_zero.mp u1.symm
    have n2 := List.countP_eq_zero.mp (Nat.eq_zero_of_add_eq_zero_right
      (Nat.eq_zero_of_add_eq_zero_right u3.symm))
    refine List.eq_nil_iff_forall_not_mem.mpr fun q hq => ?_
    cases e : q.kind
    · exact n1 q hq (by simp [e])
    · exact n2 q hq (by simp [e])
  have hl : (s.spaceAt j).leaves = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun l hl => ?_
    have := (fits_of_holds h hj h0).shape.held l hl
    simp [LeafIn, hc] at this
  have hu : (s.spaceAt j).untaken = 0 ∧ (s.spaceAt j).outside = 0 := by omega
  refine .freed h0 h1 ends hx (by simp only [head, hl, hu.1, hu.2, Space.empty]) hc
    (usage_nil hx hc ?_ ?_ ⟨fun _ => rfl, fun _ => rfl⟩)
  · rw [record, held]
    exact ⟨rfl, rfl, u2.trans u1.symm⟩
  · rw [record, held]
    exact ⟨rfl, rfl, u4.trans u3.symm⟩

/-- **What a step of the objects component leaves**: the layer stays well-formed with its
capacities, and every process slot is as one of the cases of `SlotAfter` says. -/
private theorem kernel_step (h : s.Holds) (e : s.kernel.apply a = some (.ok k))
    (ha : s.admits a = true) :
    Stable s.kernel k ∧ ∀ j < s.spaces.length, SlotAfter s (kernelState s a k) a j := by
  have hk := h.1.1
  cases a with
  | bootRoot committed loaded pages caps armed =>
    obtain ⟨-, st, i, o, hl, keep⟩ := bootRoot_effect hk e
    refine ⟨st, fun j hj => ?_⟩
    by_cases hji : j = i
    · subst hji
      refine slot_created h hj o rfl (Nat.zero_add _).symm ⟨fun _ => rfl, fun n => absurd rfl n⟩
        fun _ => ?_
      rw [hl]
      exact beq_iff_eq.mp ha
    · exact slot_kept hj (keep j hji)
  | spawn creator shares pages caps armed =>
    obtain ⟨-, st, i, o, keep⟩ := spawn_effect hk e
    refine ⟨st, fun j hj => ?_⟩
    by_cases hji : j = i
    · subst hji
      exact slot_created h hj o rfl rfl ⟨nofun, fun _ => rfl⟩ nofun
    · exact slot_kept hj (keep j hji)
  | reap target thread cls armed =>
    obtain ⟨-, st, h1, h2, h3, h4, h5, keep⟩ := reap_effect hk e
    refine ⟨st, fun j hj => ?_⟩
    by_cases hji : j = target.slot.toNat
    · subst hji
      exact slot_freed h hj h1 h2 h3 h4 (fun c hc => (h5 c hc).1) (beq_iff_eq.mpr rfl)
        (beq_iff_eq.mp ha)
    · exact slot_kept hj (keep j hji)
  | create caller q cls armed =>
    obtain ⟨-, st, keep⟩ := create_effect hk e
    exact ⟨st, fun j hj => slot_kept hj (keep j)⟩
  | releaseObject r q cls holder armed =>
    obtain ⟨-, st, keep⟩ := releaseObject_effect hk e
    exact ⟨st, fun j hj => slot_kept hj (keep j)⟩
  | count d c n dir armed =>
    cases c with
    | capabilitySlots =>
      obtain ⟨-, st, keep⟩ := countSlots_effect hk e
      exact ⟨st, fun j hj => slot_kept hj (keep j)⟩
    | committedPages => cases ha
    | loadedPages => cases ha

/-- What the invariants say of the space of a new process, whose chain is empty. -/
private theorem fits_new (rows u v : Nat) : Fits rows ⟨.new, [], 1, false, u, v⟩ [] where
  shape :=
    { length := Nat.zero_le _
      rows := ⟨fun _ hr => absurd hr List.not_mem_nil, .nil⟩
      chain := List.nodup_nil
      pages := List.nodup_nil
      frames := List.nodup_nil
      held := fun _ hl => absurd hl List.not_mem_nil
      unmapped := fun _ => rfl
      root := fun _ => rfl
      counted := fun _ => ⟨List.nodup_nil, fun _ hq => absurd hq List.not_mem_nil,
        fun _ hl => absurd hl List.not_mem_nil, Nat.le_refl 1,
        (by decide : 1 ≤ TABLES_PER_SPACE)⟩ }
  mapped := fun _ _ hf => absurd hf List.not_mem_nil
  counts := fun _ _ hr => absurd hr List.not_mem_nil
  swept := fun _ _ hr => absurd hr List.not_mem_nil
  settled := trivial

/-- The usages of a slot that is kept with its space and its chain. -/
private theorem usage_kept (keep : Kept s.kernel k j)
    (hx : (kernelState s a k).spaceAt j = s.spaceAt j) (u : Usage s j) :
    Usage (kernelState s a k) j := by
  obtain ⟨⟨u1, u2, u3⟩, u4, ⟨u5, u6, u7⟩, u8⟩ := u
  unfold Usage State.Uses
  rw [hx, show (kernelState s a k).ownerAt j = s.ownerAt j from keep.owner]
  have c : Paged .committedPages := .inl rfl
  have l : Paged .loadedPages := .inr rfl
  exact ⟨⟨(congrArg UInt64.toNat (keep.ordinary _ c)).trans u1,
      (congrArg UInt64.toNat (keep.control _ c)).trans u2, (keep.held _ c).trans u3⟩, u4,
    ⟨(congrArg UInt64.toNat (keep.ordinary _ l)).trans u5,
      (congrArg UInt64.toNat (keep.control _ l)).trans u6, (keep.held _ l).trans u7⟩, u8⟩

/-- The invariants after a step of the objects component. -/
private theorem kernel_holds (h : s.Holds) (e : s.kernel.apply a = some (.ok k))
    (ha : s.admits a = true) : (kernelState s a k).Holds := by
  obtain ⟨st, sl⟩ := kernel_step h e ha
  obtain ⟨b, f, ok⟩ := holds_iff.mp h
  have hl : (kernelState s a k).spaces.length = s.spaces.length := List.length_mapIdx
  have hc : k.table.capacity .process = s.kernel.table.capacity .process :=
    congrArg (·.capacity .process) st.caps
  have hr : (kernelState s a k).rows = s.rows := congrArg (·.record.vmRegions.toNat) st.caps
  refine holds_iff.mpr ⟨⟨st.wellFormed, .inl st.booted, (hl.trans b.spaces).trans hc.symm,
    b.chains.trans hc.symm, b.contents, b.frames, b.root, b.cap, b.least, b.most, b.aligned,
    b.within⟩, ⟨f.perm, f.stack, fun j hj w e g hg => ?_⟩, fun j hj => ?_⟩
  · rw [hl] at hj
    rcases sl j hj with ⟨-, hx⟩ | ⟨-, -, hx, ⟨u, v, hn⟩, -, -⟩ | ⟨-, -, -, hx, -, -, -⟩
    · rw [hx] at e hg
      exact f.commit j hj w e g hg
    · rw [hx, hn] at e
      simp [Regions.new] at e
    · rw [hx] at e
      simp [Space.empty, Regions.new] at e
  · rw [hl] at hj
    obtain ⟨h1, h2⟩ := ok j hj
    unfold SlotOk
    rcases sl j hj with ⟨keep, hx⟩ | ⟨h0, h3, hx, ⟨u, v, hn⟩, hu, -⟩ | ⟨-, h3, -, hx, -, hc, hu⟩
    · refine ⟨?_, usage_kept keep hx h2⟩
      rw [hr, hx, show (kernelState s a k).occupied j = s.occupied j from
        (occupied_of_owner (s := kernelState s a k) keep.owner).trans (occupied_of_owner rfl).symm]
      exact h1
    · have hc := (h1.resolve_left fun e => by simp [h0] at e).2.2
      refine ⟨.inl ⟨h3, ?_⟩, hu⟩
      rw [hx, hn, show (kernelState s a k).pool.chainAt j = [] from hc]
      exact fits_new _ u v
    · exact ⟨.inr ⟨h3, hx, hc⟩, hu⟩

/-! ## The other steps, as explicit changes -/

/-- A reference that resolves names an occupied slot. -/
theorem slot_of_resolve (h : s.Holds) (hp : (s.resolve p).isOk = true) :
    s.occupied p.slot.toNat = true ∧ p.slot.toNat < s.spaces.length := by
  cases e : s.resolve p with
  | error x => rw [e] at hp; cases hp
  | ok j =>
    obtain ⟨rfl, h1, h2⟩ := SlotLemmas.resolve_ok h e
    exact ⟨h1, h2⟩

/-- The tables of a creation are added to those in use, within the segment. -/
theorem other_tables {n : Nat} (e : s.other (.tables p n) = some s') :
    s.Idle p ∧ (s.spaceAt p.slot.toNat).tables + n ≤ TABLES_PER_SPACE ∧
      s' = s.changeSpace p.slot.toNat fun x => { x with tables := x.tables + n } := by
  simp only [State.other] at e
  split at e
  · next c => exact ⟨c.1, c.2, (Option.some.inj e).symm⟩
  · cases e

/-- A copy writes a loaded frame of its process that no page maps. -/
theorem other_copy {f b : Nat} (e : s.other (.copy p f b) = some s') :
    s.Idle p ∧ s.unmapped p.slot.toNat f = true ∧
      s' = { s with contents := s.contents.set f b } := by
  simp only [State.other] at e
  split at e
  · next c => exact ⟨c.1, c.2, (Option.some.inj e).symm⟩
  · cases e

/-- A page of an image is mapped once, below the window, on a loaded frame that no page maps. -/
theorem other_mapLoaded {page f : Nat} (e : s.other (.mapLoaded p page f) = some s') :
    s.Idle p ∧ s.unmapped p.slot.toNat f = true ∧ addressOf page < WINDOW.start ∧
      (s.spaceAt p.slot.toNat).leafAt page = none ∧
      s' = s.changeSpace p.slot.toNat (·.map ⟨page, f, .userReadWrite⟩) := by
  simp only [State.other] at e
  split at e
  · next c => exact ⟨c.1, c.2.1, c.2.2.1, c.2.2.2, (Option.some.inj e).symm⟩
  · cases e

/-- A store writes the frame of a page that is mapped read-write. -/
theorem other_write {page b : Nat} (e : s.other (.write p page b) = some s') :
    ∃ l, (s.spaceAt p.slot.toNat).leafAt page = some l ∧ s.Running p ∧
      l.kind = .userReadWrite ∧ s' = { s with contents := s.contents.set l.frame b } := by
  simp only [State.other] at e
  split at e
  · next l hl =>
    split at e
    · next c => exact ⟨l, hl, c.1, c.2, (Option.some.inj e).symm⟩
    · cases e
  · cases e

/-- The reset leaves no page mapped and the root table alone in use. -/
theorem other_reset (e : s.other (.reset p) = some s') :
    s.Idle p ∧ s' = s.changeSpace p.slot.toNat fun x =>
      { x with leaves := [], tables := 1, reset := true } := by
  simp only [State.other] at e
  split at e
  · next c => exact ⟨c, (Option.some.inj e).symm⟩
  · cases e

private theorem idle_slot (h : s.Holds) (hp : s.Idle p) :
    s.occupied p.slot.toNat = true ∧ p.slot.toNat < s.spaces.length ∧
      (s.spaceAt p.slot.toNat).reset = false ∧ (s.spaceAt p.slot.toNat).head.cursor = none := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := hp
  obtain ⟨h4, h5⟩ := slot_of_resolve h h1
  exact ⟨h4, h5, h2, by simpa [Regions.inFlight] using h3⟩

/-- A loaded frame of a process that no page of it maps, as members of the chain and the leaves. -/
private theorem unmapped_loaded (h : s.Holds) (ho : s.occupied i = true) {f : Nat}
    (hu : s.unmapped i f = true) :
    ⟨f, .loaded⟩ ∈ s.pool.chainAt i ∧ ∀ l ∈ (s.spaceAt i).leaves, l.frame ≠ f := by
  have hc := (fits_of_holds h (lt_of_occupied h ho).1 ho).shape.chain
  simpa only [State.unmapped, Bool.and_eq_true, beq_iff_eq, kindOf_eq_some hc, Bool.not_eq_true',
    List.any_eq_false] using hu

/-! ### The bytes of a frame -/

/-- What stands for the bytes of a frame after a write of those of `f`. -/
private theorem contentAt_set (s : State) (f b g : Nat) :
    ({ s with contents := s.contents.set f b } : State).contentAt g =
      if g = f ∧ f < s.contents.length then b else s.contentAt g := by
  simp only [State.contentAt, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : g = f
  · subst h
    by_cases hl : g < s.contents.length <;> simp [hl]
  · simp [h, Ne.symm h]

/-- The invariants after a write of the bytes of a frame that a process holds and that no commit of
it has in transit. -/
private theorem holds_contents (h : s.Holds) (ho : s.occupied i = true) {f : Nat} (b : Nat)
    (hf : f ∈ (s.pool.chainAt i).map (·.frame))
    (ht : ∀ w, (s.spaceAt i).head.cursor = some (.commit w) →
      f ∉ transit (s.spaceAt i) (s.pool.chainAt i)) :
    ({ s with contents := s.contents.set f b } : State).Holds := by
  obtain ⟨-, fr, sl⟩ := holds_iff.mp h
  have hi := (lt_of_occupied h ho).1
  have other : ∀ g, g ≠ f →
      ({ s with contents := s.contents.set f b } : State).contentAt g = s.contentAt g :=
    fun g hg => by rw [contentAt_set, ite_eq_right fun e => hg e.1]
  refine holds_of_only (i := i) h ⟨h.1.1, rfl, rfl, rfl, rfl, rfl, List.length_set, rfl, rfl,
    fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ ho (.refl _)
    (fun g hg => ?_) (fun g _ hg => other g fun e => hg (e ▸ hf)) (fun w e g hg => ?_)
    (fits_of_holds h hi ho) (sl i hi).2
  · rw [other g fun e => (frame_of_chain fr hf).2.1 (e ▸ hg)]
    exact fr.stack g hg
  · rw [other g fun e' => ht w e (e' ▸ hg)]
    exact fr.commit i hi w e g hg

/-- The frame of a leaf lies on the chain. -/
private theorem frame_of_leaf {x : Space} {c : List Holding} {l : Leaf} (h : LeafIn x c l) :
    l.frame ∈ c.map (·.frame) := by
  rcases h with ⟨-, -, h, -⟩ | ⟨-, h, -⟩ <;> exact List.mem_map.mpr ⟨_, h, rfl⟩

/-! ### The space of a process in its creation and its destruction -/

variable {rows : Nat} {x : Space} {c : List Holding}

/-- A slot fits with more tables, within the segment. -/
private theorem fits_tables {n : Nat} (f : Fits rows x c) (hx : x.reset = false)
    (hn : x.tables + n ≤ TABLES_PER_SPACE) : Fits rows { x with tables := x.tables + n } c where
  shape :=
    { length := f.shape.length
      rows := f.shape.rows
      chain := f.shape.chain
      pages := f.shape.pages
      frames := f.shape.frames
      held := f.shape.held
      unmapped := f.shape.unmapped
      root := fun e => absurd (hx.symm.trans e) nofun
      counted := fun _ =>
        have q := f.shape.counted hx
        ⟨q.nodup, q.small, q.mapped, Nat.le_trans q.used (Nat.le_add_right _ _), hn⟩ }
  mapped := f.mapped
  counts := f.counts
  swept := f.swept
  settled := f.settled

/-- A slot without a cursor fits with a page below the window that maps a loaded frame. -/
private theorem fits_mapLoaded {page g : Nat} (f : Fits rows x c) (hx : x.reset = false)
    (hc : x.head.cursor = none) (hp : addressOf page < VM_START) (hl : x.leafAt page = none)
    (hg : ⟨g, .loaded⟩ ∈ c) (hu : ∀ l ∈ x.leaves, l.frame ≠ g) :
    Fits rows (x.map ⟨page, g, .userReadWrite⟩) c := by
  have out : ∀ r ∈ x.head.regions, r.contains (addressOf page) = false := fun r hr => by
    rw [Bool.eq_false_iff]
    intro e
    have h1 := (contains_iff r _).mp e
    have h2 := (window_of_rows f.shape.rows hr).1
    omega
  exact
    { shape :=
        { length := f.shape.length
          rows := f.shape.rows
          chain := f.shape.chain
          pages := List.nodup_cons.mpr ⟨fun e => by
            obtain ⟨l, h1, h2⟩ := List.mem_map.mp e
            exact leafAt_eq_none.mp hl l h1 h2, f.shape.pages⟩
          frames := List.nodup_cons.mpr ⟨fun e => by
            obtain ⟨l, h1, h2⟩ := List.mem_map.mp e
            exact hu l h1 h2, f.shape.frames⟩
          held := fun l hm => by
            rcases List.mem_cons.mp hm with rfl | hm
            · exact .inr ⟨hp, hg, rfl⟩
            · exact f.shape.held l hm
          unmapped := fun e => absurd (hx.symm.trans e) nofun
          root := fun e => absurd (hx.symm.trans e) nofun
          counted := fun _ =>
            have q := f.shape.counted hx
            ⟨q.nodup, q.small, fun l hm h1 h2 => by
              rcases List.mem_cons.mp hm with rfl | hm
              · exact absurd hp (Nat.not_lt.mpr h1)
              · exact q.mapped l hm h1 h2, q.used, q.bound⟩ }
      mapped := fun _ q hq => (f.mapped hx q hq).imp_left fun ⟨l, h1, h2⟩ =>
        ⟨l, List.mem_cons_of_mem _ h1, h2⟩
      counts := fun _ r hr => by
        have e : (x.map ⟨page, g, .userReadWrite⟩).mappedIn r = x.mappedIn r :=
          List.countP_cons_of_neg (by simp [out r hr])
        rw [e]
        exact f.counts hx r hr
      swept := fun _ r hr l hm hi => by
        rcases List.mem_cons.mp hm with rfl | hm
        · exact absurd (hi.symm.trans (out r hr)) nofun
        · exact f.swept hx r hr l hm hi
      settled := by
        unfold Settled
        rw [show (x.map ⟨page, g, .userReadWrite⟩).head.cursor = none from hc]
        trivial }

/-- A slot without a cursor fits after the reset of its tables. -/
private theorem fits_reset (f : Fits rows x c) (hc : x.head.cursor = none) :
    Fits rows { x with leaves := [], tables := 1, reset := true } c where
  shape :=
    { length := f.shape.length
      rows := f.shape.rows
      chain := f.shape.chain
      pages := List.nodup_nil
      frames := List.nodup_nil
      held := fun _ hl => absurd hl List.not_mem_nil
      unmapped := fun _ => rfl
      root := fun _ => rfl
      counted := nofun }
  mapped := nofun
  counts := nofun
  swept := nofun
  settled := by
    unfold Settled
    rw [show ({ x with leaves := [], tables := 1, reset := true } : Space).head.cursor = none
      from hc]
    trivial

/-! ## The invariants -/

/-- **A step of another component keeps the eleven invariants.** -/
theorem other_holds (h : s.Holds) (st : s.OtherStep s') : s'.Holds := by
  obtain ⟨o, e⟩ := st
  cases o with
  | kernel a =>
    obtain ⟨k, hk, ha, rfl⟩ := other_kernel e
    exact kernel_holds h hk ha
  | tables p n =>
    obtain ⟨hp, hn, rfl⟩ := other_tables e
    obtain ⟨ho, hi, hx, hc⟩ := idle_slot h hp
    exact holds_changeSpace h ho rfl rfl (fun w e => absurd (hc.symm.trans e) nofun)
      (fits_tables (fits_of_holds h hi ho) hx hn)
  | copy p f b =>
    obtain ⟨hp, hu, rfl⟩ := other_copy e
    obtain ⟨ho, hi, hx, hc⟩ := idle_slot h hp
    exact holds_contents h ho b (List.mem_map.mpr ⟨_, (unmapped_loaded h ho hu).1, rfl⟩)
      fun w e => absurd (hc.symm.trans e) nofun
  | mapLoaded p page f =>
    obtain ⟨hp, hu, ha, hl, rfl⟩ := other_mapLoaded e
    obtain ⟨ho, hi, hx, hc⟩ := idle_slot h hp
    obtain ⟨h1, h2⟩ := unmapped_loaded h ho hu
    exact holds_changeSpace h ho rfl rfl (fun w e => absurd (hc.symm.trans e) nofun)
      (fits_mapLoaded (fits_of_holds h hi ho) hx hc ha hl h1 h2)
  | write p page b =>
    obtain ⟨l, hl, hp, -, rfl⟩ := other_write e
    obtain ⟨ho, hi⟩ := slot_of_resolve h hp.1
    have f := fits_of_holds h hi ho
    have hm := ((leafAt_eq_some f.shape.pages).mp hl).1
    refine holds_contents h ho b (frame_of_leaf (f.shape.held l hm)) fun w e ht => ?_
    have hs := f.settled
    simp only [Settled, e] at hs
    exact (hs.2.2.2.2 _ ht).2 l hm rfl
  | reset p =>
    obtain ⟨hp, rfl⟩ := other_reset e
    obtain ⟨ho, hi, hx, hc⟩ := idle_slot h hp
    exact holds_changeSpace h ho rfl rfl (fun w e => absurd (hc.symm.trans e) nofun)
      (fits_reset (fits_of_holds h hi ho) hc)

/-! ## What a step leaves alone -/

/-- No step of another component changes the pool. -/
theorem other_pool {o : Other} (e : s.other o = some s') : s'.pool = s.pool := by
  cases o with
  | kernel a => obtain ⟨k, -, -, rfl⟩ := other_kernel e; rfl
  | tables p n => obtain ⟨-, -, rfl⟩ := other_tables e; rfl
  | copy p f b => obtain ⟨-, -, rfl⟩ := other_copy e; rfl
  | mapLoaded p page f => obtain ⟨-, -, -, -, rfl⟩ := other_mapLoaded e; rfl
  | write p page b => obtain ⟨l, -, -, -, rfl⟩ := other_write e; rfl
  | reset p => obtain ⟨-, rfl⟩ := other_reset e; rfl

/-- A step of the objects component as the layer after it, with what it leaves of each slot. -/
theorem other_slots (h : s.Holds) (e : s.other (.kernel a) = some s') :
    s.kernel.apply a = some (.ok s'.kernel) ∧ s'.config = s.config ∧ s'.contents = s.contents ∧
      Stable s.kernel s'.kernel ∧ ∀ j < s.spaces.length, SlotAfter s s' a j := by
  obtain ⟨k, hk, ha, rfl⟩ := other_kernel e
  obtain ⟨st, sl⟩ := kernel_step h hk ha
  exact ⟨hk, rfl, rfl, st, sl⟩

private theorem space_change (hi : i < s.spaces.length) (f : Space → Space) :
    (s.changeSpace j f).spaceAt i = if j = i then f (s.spaceAt i) else s.spaceAt i := by
  rw [spaceAt_changeSpace]
  by_cases e : j = i
  · subst e; rw [ite_eq_left ⟨rfl, hi⟩, ite_eq_left rfl]
  · rw [ite_eq_right fun q => e q.1.symm, ite_eq_right e]

/-- **A step that neither writes the lower tables of a process nor ends it** leaves its slot
occupied and its whole space as it was: the region table with its cursor, the leaves, the tables,
the reset and the private pages. -/
theorem other_keeps {o : Other} (h : s.Holds) (e : s.other o = some s')
    (hw : writesTables i o = false) (ho : s.occupied i = true) :
    s'.occupied i = true ∧ s'.spaceAt i = s.spaceAt i := by
  have hi := (lt_of_occupied h ho).1
  cases o with
  | kernel a =>
    rcases (other_slots h e).2.2.2.2 i hi with ⟨keep, hx⟩ | ⟨h0, -⟩ | ⟨-, -, he, -⟩
    · refine ⟨?_, hx⟩
      rw [occupied_eq] at ho ⊢
      exact (congrArg Option.isSome keep.owner).trans ho
    · exact absurd (h0.symm.trans ho) nofun
    · exact absurd (hw.symm.trans he) nofun
  | tables p n =>
    obtain ⟨-, -, rfl⟩ := other_tables e
    exact ⟨ho, (space_change hi _).trans (ite_eq_right (beq_eq_false_iff_ne.mp hw))⟩
  | copy p f b => obtain ⟨-, -, rfl⟩ := other_copy e; exact ⟨ho, rfl⟩
  | mapLoaded p page f =>
    obtain ⟨-, -, -, -, rfl⟩ := other_mapLoaded e
    exact ⟨ho, (space_change hi _).trans (ite_eq_right (beq_eq_false_iff_ne.mp hw))⟩
  | write p page b => obtain ⟨l, -, -, -, rfl⟩ := other_write e; exact ⟨ho, rfl⟩
  | reset p =>
    obtain ⟨-, rfl⟩ := other_reset e
    exact ⟨ho, (space_change hi _).trans (ite_eq_right (beq_eq_false_iff_ne.mp hw))⟩

/-- A slot that a step occupies has the space of a new process, and had an empty chain. -/
theorem other_creates (h : s.Holds) (e : s.other (.kernel a) = some s')
    (h0 : s.occupied i = false) (h1 : s'.occupied i = true) :
    s'.spaceAt i = .created a ∧ (∃ u v, Space.created a = ⟨.new, [], 1, false, u, v⟩) ∧
      s'.pool.chainAt i = [] := by
  have hl : s'.spaces.length = s.spaces.length := by
    obtain ⟨k, -, -, rfl⟩ := other_kernel e
    exact List.length_mapIdx
  have hi := hl ▸ (lt_of_occupied (other_holds h ⟨_, e⟩) h1).1
  have hc := (((holds_iff.mp h).2.2 i hi).1.resolve_left fun q => by simp [h0] at q).2.2
  rcases (other_slots h e).2.2.2.2 i hi with ⟨keep, -⟩ | ⟨-, -, hx, hn, -⟩ | ⟨h2, -⟩
  · rw [occupied_eq] at h0 h1
    rw [show s'.ownerAt i = s.ownerAt i from keep.owner, h0] at h1
    cases h1
  · exact ⟨hx, hn, by rw [other_pool e]; exact hc⟩
  · exact absurd (h0.symm.trans h2) nofun

/-! ## The statement of what a step writes -/

private theorem owner_stays (e : s'.kernel = s.kernel) {q : Prop} (h0 : s.occupied i = false)
    (h1 : s'.ownerAt i = some .kernel) : q := by
  rw [occupied_eq, ← show s'.ownerAt i = s.ownerAt i by unfold State.ownerAt; rw [e], h1] at h0
  cases h0

/-- The space of a slot after a step of the objects component, and the limit of a new root. -/
private theorem kernel_writes (h : s.Holds) (e : s.other (.kernel a) = some s')
    (hi : i < s.spaces.length) : s'.spaceAt i = spaceBy s s' (.kernel a) i ∧
      (s.occupied i = false → s'.ownerAt i = some .kernel →
        ((s'.recordAt i).get .committedPages).limit.toNat = s.config.rootVmPages.toNat) := by
  unfold spaceBy
  rcases (other_slots h e).2.2.2.2 i hi with
    ⟨keep, hx⟩ | ⟨h0, h1, hx, ⟨u, v, hn⟩, -, hl⟩ | ⟨h0, h1, -, hx, was, -, -⟩
  · have o : s'.ownerAt i = s.ownerAt i := keep.owner
    refine ⟨?_, fun h0 h1 => ?_⟩
    · simp only [occupied_eq, o, ite_true]
      exact hx
    · rw [occupied_eq, ← o, h1] at h0
      cases h0
  · refine ⟨?_, fun _ => hl⟩
    simp only [h0, h1, hx, hn, Bool.true_eq_false, ite_true, ite_false]
    rfl
  · refine ⟨?_, fun q => absurd (q.symm.trans h0) nofun⟩
    simp only [h0, h1, Bool.false_eq_true, ite_false]
    exact hx.trans was.symm

/-- **A step of another component writes what is its own.** -/
theorem others_write_within : OthersWriteWithin := by
  intro s s' o h e
  have hf := (holds_iff.mp h).1.contents
  cases o with
  | kernel a =>
    obtain ⟨h1, h2, h3, -, -⟩ := other_slots h e
    refine ⟨h2, h1, fun f _ => ?_, fun i hi => kernel_writes h e hi⟩
    unfold State.contentAt bytesBy
    rw [h3]
    rfl
  | tables p n =>
    obtain ⟨-, -, rfl⟩ := other_tables e
    exact ⟨rfl, rfl, fun _ _ => rfl, fun i hi => ⟨space_change hi _, owner_stays rfl⟩⟩
  | copy p f b =>
    obtain ⟨hp, hu, rfl⟩ := other_copy e
    refine ⟨rfl, rfl, fun g hg => ?_, fun i hi => ⟨rfl, owner_stays rfl⟩⟩
    rw [contentAt_set]
    unfold bytesBy
    simp only [State.unmapped, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hu
    by_cases hgf : f = g
    · subst hgf
      rw [ite_eq_left ⟨rfl, hf ▸ hg⟩]
      exact (ite_eq_left ⟨rfl, hu.1, hu.2⟩).symm
    · rw [ite_eq_right fun q => hgf q.1.symm]
      exact (ite_eq_right fun q => hgf q.1).symm
  | mapLoaded p page f =>
    obtain ⟨-, -, -, -, rfl⟩ := other_mapLoaded e
    exact ⟨rfl, rfl, fun _ _ => rfl, fun i hi => ⟨space_change hi _, owner_stays rfl⟩⟩
  | write p page b =>
    obtain ⟨l, hl, -, hk, rfl⟩ := other_write e
    refine ⟨rfl, rfl, fun g hg => ?_, fun i hi => ⟨rfl, owner_stays rfl⟩⟩
    rw [contentAt_set]
    unfold bytesBy
    simp only [hl, hk, Option.any_some, beq_self_eq_true, Bool.and_true, beq_iff_eq]
    by_cases hgf : l.frame = g
    · rw [ite_eq_left ⟨hgf.symm, by omega⟩, ite_eq_left hgf]
    · rw [ite_eq_right fun q => hgf q.1.symm, ite_eq_right hgf]
  | reset p =>
    obtain ⟨-, rfl⟩ := other_reset e
    exact ⟨rfl, rfl, fun _ _ => rfl, fun i hi => ⟨space_change hi _, owner_stays rfl⟩⟩

end Krepi.Proofs.Vm.OtherLemmas
