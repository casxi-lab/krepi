module

public import Krepi.Proofs.Creation.ExactLemmas
public import Krepi.Proofs.Creation.GiveLemmas
public import Krepi.Proofs.Creation.OccupyLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Objects.TableLemmas
import Krepi.Proofs.Objects.QuotaLemmas
import Krepi.Proofs.Objects.HoldsLemmas
import Krepi.Proofs.Capabilities.CapTableLemmas
import Krepi.Proofs.Capabilities.CapFrameLemmas
import Krepi.Proofs.Capabilities.PlaceLemmas
import Krepi.Proofs.Capabilities.InstallLemmas
import Krepi.Proofs.Capabilities.CapReachableLemmas
import Krepi.Proofs.Capabilities.ComposedEntryLemmas
import Krepi.Proofs.Capabilities.ComposedKernelLemmas

/-!
# Creation: the transaction of a commit

`FirstCaps.spawnCommit` in the layer of the first capabilities, as its steps:

- `Occupied`: what the occupation of the slots of a child and of its thread leaves;
- `Steps`: that occupation, the two installations into the table of the creator, the grants of the
  initial capabilities to the child, and the state that these give. A call that succeeds had
  these steps (`spawnCommit_ok`);
- `SpawnReady`: what the checks of a commit give of its arguments. The call then succeeds, with
  every grant `Ready` before the first of them and `Given` after the last (`spawnCommit_run`);
- a call that succeeds keeps the four invariants of the layer, with any arguments
  (`spawnCommit_keeps`, `spawnCommit_step`), and after the boot of the root it is the step `spawn`
  of the objects component with the number of the initial capabilities (`spawnCommit_projects`).

No lemma asks that the object table is well-formed. Mathlib is imported so that the gate counts the
heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Creation.SpawnLemmas

open Krepi.Spec.Capabilities
open Krepi.Spec.Creation (Grant PROCESS_SLOT THREAD_SLOT)
open Krepi.Spec.Creation.FirstCaps
open Krepi.Spec.Objects (Kernel Kind Limits ObjectRef ObjectTable)
open Krepi.Proofs.Objects
open Krepi.Proofs.Capabilities.CapTableLemmas Krepi.Proofs.Capabilities.CapFrameLemmas
open Krepi.Proofs.Capabilities.PlaceLemmas (checkTarget_ok alive_lt)
open Krepi.Proofs.Capabilities.InstallLemmas (installCap install_ok)
open Krepi.Proofs.Capabilities.CapReachableLemmas (after_self after_step bump pat pat_setSlot
  rel_congr)
open Krepi.Proofs.Capabilities.ComposedEntryLemmas (after_keeps map_ok)
open Krepi.Proofs.Capabilities.ComposedKernelLemmas (epochOk_iff)
open Krepi.Proofs.Creation.OccupyStepLemmas Krepi.Proofs.Creation.OccupyLemmas
open Krepi.Proofs.Creation.InstallEffectLemmas Krepi.Proofs.Creation.GiveLemmas
open Krepi.Proofs.Creation.ExactLemmas

variable {c c' : Composed} {creator child thread : ObjectRef} {a : Spawn} {r : Spawned}
  {k : Kernel} {s s' s1 s2 s3 : State}

/-! ## The occupation -/

/-- What the occupation of the slots of `child` and of its `thread` for `creator` leaves, with the
kernel state `k`: the facts of the checks and the explicit state; the invariants and the capacities;
the three objects live, and every object that was; the table of the child, in another slot than that
of the creator, without a filled entry, each entry vacant at generation 1, and the usage of its
capability slots within the limit. -/
structure Occupied (c : Composed) (creator : ObjectRef) (a : Spawn) (k : Kernel)
    (child thread : ObjectRef) : Prop where
  facts : ∃ cs x y p q, PairFacts c.kernel creator a.shares a.pages cs x y p q ∧
    k = pairState c.kernel creator a.shares a.pages cs x y p.toNat q.toNat ∧
    child = ⟨c.kernel.table.number .process, p, x.generation⟩ ∧
    thread = ⟨c.kernel.table.number .thread, q, y.generation⟩
  wellFormed : ({ c with kernel := k } : Composed).WellFormed
  holds : ({ c with kernel := k } : Composed).Holds
  caps : k.table.caps = c.kernel.table.caps
  creatorLive : ({ c with kernel := k } : Composed).state.alive creator
  childLive : ({ c with kernel := k } : Composed).state.alive child
  threadLive : ∃ sl, k.table.resolve thread .thread = .ok sl
  kept : ∀ o kd, (∃ sl, c.kernel.table.resolve o kd = .ok sl) →
    ∃ sl, k.table.resolve o kd = .ok sl
  other : child.slot.toNat ≠ creator.slot.toNat
  empty : c.state.filledIn child.slot.toNat = 0
  fits : Fits ({ c with kernel := k } : Composed).state child.slot.toNat 0
  vacant : ∀ i < c.state.slots, c.state.checkTarget child i = .ok () ∧
    (c.state.view child i).generation = 1

/-- An occupation keeps every live reference. -/
private theorem occupies_resolve {t t' : ObjectTable} (h : Occupies t t') {o : ObjectRef}
    {kd : Kind} (ho : ∃ sl, t.resolve o kd = .ok sl) : ∃ sl, t'.resolve o kd = .ok sl := by
  obtain ⟨sl, ho⟩ := ho
  obtain ⟨q, h1, h2, h3, h4⟩ := resolve_ok ho
  have hn : t'.numberNat q = o.pool.toNat := by
    rw [← h2]; unfold ObjectTable.numberNat; rw [h.2.1]
  rcases h.2.2 q o.slot.toNat with e | ⟨x, y, hx, hy, -, hg, hs⟩
  · exact ⟨sl, by simp [ObjectTable.resolve, h1, hn, e, h3, h4]⟩
  · cases h3.symm.trans hx
    have hl : y.liveAt o.generation = true := by
      rcases hs with hs | hs
      · rw [not_free_of_owner ((liveAt_iff _ _).1 h4).1] at hs; cases hs
      · rw [slot_liveAt_congr hs.1 hg]; exact h4
    exact ⟨y, by simp [ObjectTable.resolve, h1, hn, hy, hl]⟩

/-- A successful occupation of a pair leaves what `Occupied` states. -/
theorem occupied_of (hc : FirstCapsHold c)
    (h : occupyPair c.kernel creator a.shares a.pages = .ok (k, child, thread)) :
    Occupied c creator a k child thread := by
  obtain ⟨hw, hh, h0⟩ := occupyPair_keeps hc.1 hc.2 h
  obtain ⟨cs, x, y, p, q, hF, rfl, rfl, rfl⟩ := occupyPair_ok h
  have hO := pair_occupies hF
  obtain ⟨l1, l2, l3⟩ := pair_live hF
  have hx := hF.processVacant
  refine ⟨⟨cs, x, y, p, q, hF, rfl, rfl, rfl⟩, hw, hh, hO.1, ⟨_, l1⟩, ⟨_, l2⟩,
    ⟨_, l3⟩, fun _ _ => occupies_resolve hO, (pair_ne hF).symm, h0, ⟨_, (resolve_slot? l2).1, ?_⟩,
    fun i hi => ?_⟩
  · show (0 : UInt64).toNat + 0 ≤ _
    exact Nat.zero_le _
  · have hp : p.toNat < c.state.tables.length := by
      rw [hc.1.1.2.1]; exact (slot?_eq_some_iff.1 hx).1
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (entry?_isSome_of_lt hc.1.1 hp hi)
    refine target_new (e := e) he fun hg => ?_
    obtain ⟨z, hz, hlt, -⟩ := epochOk_iff.1 (hc.2.1.1 _ (mk_mem_cells.2 he))
    cases hx.symm.trans hz
    rcases hlt with hlt | ⟨-, hlt⟩
    · exact Nat.lt_irrefl _ (hg ▸ hlt)
    · rw [hF.processFree] at hlt; cases hlt

/-- The occupation keeps the invariants on the usage of capability slots. -/
theorem Occupied.exact (h : Occupied c creator a k child thread) (hc : c.WellFormed)
    (hx : Exact c) : Exact { c with kernel := k } := by
  obtain ⟨cs, x, y, p, q, hF, rfl, -, -⟩ := h.facts
  have hv : (c.kernel.table.setSlot .process creator.slot.toNat
      { cs with record := creatorRecord cs.record a.shares }).slot? .process p.toNat = some x := by
    rw [slot?_setSlot_ne _ (.inr (pair_ne hF).symm)]; exact hF.processVacant
  have h1 := TableStep.setProcess
    (y := { cs with record := creatorRecord cs.record a.shares }) (resolve_slot? hF.live).1
    (.inl ⟨rfl, rfl, rfl⟩)
  have h2 := TableStep.setProcess
    (y := taken (.process creator) x (startRecord c.kernel.table a.shares a.pages)) hv
    (.inr ⟨owner?_none_of_isFree hF.processFree, rfl, rfl, by
      show (UInt64.ofNat c.kernel.table.caps.record.capabilitySlots.toNat).toNat = _
      have := c.kernel.table.caps.record.capabilitySlots.toNat_lt
      rw [setSlot_caps, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)], rfl⟩)
  exact exact_occupied hc hx (h1.trans ((h2.trans (.setCounts _ _)).trans
    (.trans (.setOther (by simp) _ _) (.setCounts _ _))))

/-! ## Charges -/

/-- The invariants on the usage of capability slots read the object table and the tables. -/
private theorem exact_congr {d d' : Composed} (hk : d'.kernel.table = d.kernel.table)
    (ht : d'.tables = d.tables) (h : Exact d) : Exact d' := by
  obtain ⟨⟨t, _, _, _, _⟩, ts, _⟩ := d
  obtain ⟨⟨t', _, _, _, _⟩, ts', _⟩ := d'
  cases hk; cases ht
  exact h

/-- A charge to another process leaves what fits. -/
theorem fits_charged {p q n m : Nat} (h : Charged s s' p n) (hq : q ≠ p) (hf : Fits s q m) :
    Fits s' q m := by
  obtain ⟨sl, x, -, -, ho⟩ := h
  exact hf.imp fun y h1 => ⟨by rw [ho, slot?_setSlot_ne _ (.inr hq)]; exact h1.1, h1.2⟩

/-- The kernel state after steps that filled `n` entries of the table of process slot `p`, each with
its charge, is that before them with `n` capability slots charged. -/
theorem after_charged {p n : Nat} (hc : c.HeldCovers) (hp : p < c.tables.length) (hn : n < 2 ^ 64)
    (hs : Charged s s' p n) (hf : ∀ q, s'.filledIn q = s.filledIn q + if q = p then n else 0) :
    HasRoom (c.after s).kernel p (UInt64.ofNat n) ∧
      (c.after s').kernel = fill (c.after s).kernel p (UInt64.ofNat n) := by
  obtain ⟨sl, x, hsl, hx, ho⟩ := hs
  obtain ⟨hroom, rfl⟩ := charge_iff.1 hx
  have hs' : (c.after s).kernel.table.slot? .process p = some sl := hsl
  have hN : (UInt64.ofNat n).toNat = n := UInt64.toNat_ofNat_of_lt' hn
  refine ⟨fun x hx => by rw [hs'] at hx; cases hx; exact hroom, ?_⟩
  have hpat : ∀ q, pat s'.objects q = pat s.objects q := fun q => by
    rw [ho]
    exact pat_setSlot (y := { sl with record := addUse sl.record .capabilitySlots _ }) hsl rfl q
  rw [← after_step (t := s) (P := p) (f := (·.add .capabilitySlots n)) (rel_congr hpat)
    (fun q hq => by rw [hf q, ite_eq_right hq, Nat.add_zero]) fun hl => ?_]
  · refine kernel_ext ?_ ?_ (by simp only [fill_rest]; exact ⟨rfl, rfl, rfl⟩)
    · rw [fill_table hs', changeHeld_table]; exact ho
    · rw [fill_held hs', held_changeHeld, hN]
  · have h1 := hf p
    rw [ite_eq_left rfl] at h1
    have h2 : c.state.filledIn p ≤ c.kernel.held[p].capabilitySlots := by
      have := hc p hp
      rwa [Kernel.heldAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl] at this
    simp only [bump, Krepi.Spec.Objects.Held.add]
    congr 1; omega

/-- The number of the filled entries of a table is a 64-bit number. -/
private theorem filledIn_lt (hw : s.WellFormed) (p : Nat) : s.filledIn p < 2 ^ 64 := by
  have h1 : s.filledIn p ≤ (s.tables.getD p []).length := List.length_filter_le _ _
  have h2 : (s.tables.getD p []).length ≤ s.slots := by
    rw [List.getD_eq_getElem?_getD]
    cases h : s.tables[p]? with
    | none => exact Nat.zero_le _
    | some l => exact Nat.le_of_eq (hw.2.2.1 l (List.mem_of_getElem? h))
  have := slots_le hw
  omega

/-! ## The steps -/

/-- The first capability of a new object `o` of the kind `kd`, with every right of the kind. -/
abbrev firstCap (kd : Kind) (o : ObjectRef) : Capability :=
  installCap kd o (UInt64.ofNat (kindRights kd)) 0

/-- The steps of a commit from `c` to `c'` with the result `r`: the occupation, with the kernel
state `k`; the installations of the first capabilities of the child, which gives `s1`, and of its
thread, which gives `s2`, into two slots of the table of the creator; the initial capabilities,
which give `s3`; and the final state. -/
structure Steps (c c' : Composed) (creator : ObjectRef) (a : Spawn) (r : Spawned) (k : Kernel)
    (s1 s2 s3 : State) : Prop where
  occupied : Occupied c creator a k r.child r.thread
  first : Installed ({ c with kernel := k } : Composed).state s1 creator a.processSlot.toNat
    (firstCap .process r.child)
  second : Installed s1 s2 creator a.threadSlot.toNat (firstCap .thread r.thread)
  slots : a.processSlot ≠ a.threadSlot
  processVacant : c.state.checkTarget creator a.processSlot.toNat = .ok ()
  threadVacant : c.state.checkTarget creator a.threadSlot.toNat = .ok ()
  process : r.process = Handle.make a.processSlot.toNat
    (c.state.view creator a.processSlot.toNat).generation.toNat
  threadHandle : r.threadHandle = Handle.make a.threadSlot.toNat
    (c.state.view creator a.threadSlot.toNat).generation.toNat
  grants : (a.initial r.process r.threadHandle).foldlM (fun s g => give s creator r.child g) s2 =
    .ok s3
  wellFormed : s3.WellFormed
  holds : s3.Holds
  charged : Charged s2 s3 r.child.slot.toNat (a.initial r.process r.threadHandle).length
  grown : Grown s2 s3
  filledIn : ∀ q, s3.filledIn q = s2.filledIn q +
    if q = r.child.slot.toNat then (a.initial r.process r.threadHandle).length else 0
  state : c' = ({ c with kernel := k } : Composed).after s3

/-- The parts of a call that succeed give its steps. -/
private theorem steps_of (hO : Occupied c creator a k child thread) {hp ht : UInt64}
    (h1 : ({ c with kernel := k } : Composed).state.install creator a.processSlot .process child
      (UInt64.ofNat (kindRights .process)) 0 = .ok (s1, hp))
    (h2 : s1.install creator a.threadSlot .thread thread (UInt64.ofNat (kindRights .thread)) 0 =
      .ok (s2, ht))
    (h3 : (a.initial hp ht).foldlM (fun s g => give s creator child g) s2 = .ok s3) :
    Steps c (({ c with kernel := k } : Composed).after s3) creator a ⟨child, thread, hp, ht⟩ k
      s1 s2 s3 := by
  obtain ⟨i1, e1⟩ := install_installed hO.wellFormed.1 hO.holds.1 hO.creatorLive h1
  obtain ⟨i2, e2⟩ := install_installed i1.wellFormed i1.holds (i1.grown.alive hO.creatorLive) h2
  have t2 := (install_ok h2).2.2.2.2.2.1
  have hne : a.processSlot ≠ a.threadSlot := fun e => by
    have := (checkTarget_ok t2).1
    rw [← e, i1.view_new] at this
    cases this
  have hv := i1.view_other (q := creator) fun h => hne (UInt64.toNat_inj.1 h.2.symm)
  obtain ⟨k1, k2, k3, k4, k5⟩ := gives_keeps i2.wellFormed i2.holds
    (i2.grown.alive (i1.grown.alive hO.childLive))
    (fits_charged i2.charged hO.other (fits_charged i1.charged hO.other hO.fits)) h3
  refine ⟨hO, i1, i2, hne, (install_ok h1).2.2.2.2.2.1, ?_, e1, by rw [e2, hv]; rfl, h3, k1, k2, k3,
    k4, k5, rfl⟩
  unfold State.checkTarget at t2 ⊢
  rw [hv] at t2; exact t2

private theorem mapError_ok {ε ε' α : Type} {x : Except ε α} {f : ε → ε'} {b : α} :
    x.mapError f = .ok b ↔ x = .ok b := by
  cases x <;> simp [Except.mapError]

/-- A commit that succeeds had its steps. -/
theorem spawnCommit_ok (hc : FirstCapsHold c) (h : spawnCommit c creator a = .ok (c', r)) :
    ∃ k s1 s2 s3, Steps c c' creator a r k s1 s2 s3 := by
  unfold spawnCommit at h
  obtain ⟨⟨k, child, thread⟩, h0, h⟩ := cap_bind_ok.1 h
  obtain ⟨⟨s1, hp⟩, h1, h⟩ := cap_bind_ok.1 h
  obtain ⟨⟨s2, ht⟩, h2, h⟩ := cap_bind_ok.1 h
  obtain ⟨s3, h3, h⟩ := cap_bind_ok.1 h
  cases h
  exact ⟨k, s1, s2, s3, steps_of (occupied_of hc (mapError_ok.1 h0)) h1 h2 h3⟩

/-- A commit whose steps succeed succeeds. -/
private theorem spawnCommit_eq {hp ht : UInt64}
    (h0 : occupyPair c.kernel creator a.shares a.pages = .ok (k, child, thread))
    (h1 : ({ c with kernel := k } : Composed).state.install creator a.processSlot .process child
      (UInt64.ofNat (kindRights .process)) 0 = .ok (s1, hp))
    (h2 : s1.install creator a.threadSlot .thread thread (UInt64.ofNat (kindRights .thread)) 0 =
      .ok (s2, ht))
    (h3 : (a.initial hp ht).foldlM (fun s g => give s creator child g) s2 = .ok s3) :
    spawnCommit c creator a =
      .ok (({ c with kernel := k } : Composed).after s3, ⟨child, thread, hp, ht⟩) := by
  unfold spawnCommit
  rw [mapError_ok.2 h0]
  simp only [ok_bind, h1, h2, h3]
  rfl

/-! ## The initial capabilities -/

/-- The number of the initial capabilities: one for each mask that is not 0 and one for each
grant. -/
theorem initial_length (a : Spawn) (hp ht : UInt64) : (a.initial hp ht).length =
    (if a.processMask = 0 then 0 else 1) + (if a.threadMask = 0 then 0 else 1) +
      a.grants.length := by
  by_cases h1 : a.processMask = 0 <;> by_cases h2 : a.threadMask = 0 <;>
    simp [Spawn.initial, h1, h2] <;> omega

/-- An initial capability is that of one of the two fixed slots, whose mask is not 0, or a
grant. -/
theorem mem_initial {hp ht : UInt64} {g : Grant} : g ∈ a.initial hp ht ↔
    (g = ⟨hp, a.processMask, PROCESS_SLOT⟩ ∧ a.processMask ≠ 0) ∨
      (g = ⟨ht, a.threadMask, THREAD_SLOT⟩ ∧ a.threadMask ≠ 0) ∨ g ∈ a.grants := by
  by_cases h1 : a.processMask = 0 <;> by_cases h2 : a.threadMask = 0 <;>
    simp [Spawn.initial, h1, h2]

/-- The slots of the initial capabilities differ when those of the grants do and none of these is
a fixed one. -/
private theorem initial_nodup {hp ht : UInt64}
    (h : ((0 : UInt64) :: 1 :: a.grants.map (·.slot)).Nodup) :
    ((a.initial hp ht).map (·.slot)).Nodup := by
  refine h.sublist ?_
  by_cases h1 : a.processMask = 0 <;> by_cases h2 : a.threadMask = 0 <;>
    simp [Spawn.initial, h1, h2, PROCESS_SLOT, THREAD_SLOT, List.Sublist.cons]

/-! ## What the checks give -/

/-- What the checks of a commit give of its arguments: a live creator that has room for the shares;
the private pages within the share of loaded pages; a free slot of each of the two pools; two
different vacant slots of the table of the creator; masks of 5 and of 4 bits; and grants with
well-formed rights, whose slots are slots of a table and differ from each other and from the fixed
ones, and whose sources resolve with GRANT and these rights and are not too deep. -/
structure SpawnReady (c : Composed) (creator : ObjectRef) (a : Spawn) : Prop where
  room : ∃ sl, c.kernel.table.resolve creator .process = .ok sl ∧
    ∀ i, sl.record.checkShare a.shares i = .ok ()
  pages : a.pages.toNat ≤ a.shares.loadedPages.toNat
  process : ∃ i, c.kernel.table.choose (c.kernel.table.number .process) .ordinary = .ok i
  thread : ∃ i, c.kernel.table.choose (c.kernel.table.number .thread) .ordinary = .ok i
  processSlot : c.state.checkTarget creator a.processSlot.toNat = .ok ()
  threadSlot : c.state.checkTarget creator a.threadSlot.toNat = .ok ()
  slots : a.processSlot ≠ a.threadSlot
  processMask : a.processMask.toNat < 32
  threadMask : a.threadMask.toNat < 16
  grants : ∀ g ∈ a.grants, g.slot.toNat < c.state.slots ∧
    Rights.wellFormed g.rights.toNat = true
  distinct : ((0 : UInt64) :: 1 :: a.grants.map (·.slot)).Nodup
  sources : ∀ g ∈ a.grants, ∃ x, c.state.resolveHandle creator g.source
    (.source g.rights.toNat) = .ok x ∧ ∃ y, c.state.newPath creator x.1 x.2 = .ok y

/-- A handle that resolves before the occupation resolves after it. -/
private theorem Occupied.source (h : Occupied c creator a k child thread) {hd : UInt64}
    {ch : Krepi.Spec.Capabilities.Checks} {x : Nat × Entry}
    (hs : c.state.resolveHandle creator hd ch = .ok x) :
    ({ c with kernel := k } : Composed).state.resolveHandle creator hd ch = .ok x := by
  obtain ⟨i, e⟩ := x
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := resolve_iff.1 hs
  refine resolve_iff.2 ⟨h1, h2, ?_, h4, h5, fun ho => h.kept _ _ (h6 ho), h7⟩
  unfold State.slots at h3 ⊢
  exact (congrArg (·.record.capabilitySlots.toNat) h.caps).symm ▸ h3

private theorem process_mask : ∀ m < 32, Rights.holds 31 (GRANT ||| m) = true := by decide

private theorem thread_mask : ∀ m < 16, Rights.holds 15 (GRANT ||| m) = true := by decide

/-- A commit whose checks passed succeeds: every initial capability is ready after the two
installations, and each is given. -/
theorem spawnCommit_run (hc : Holds c) (h : SpawnReady c creator a) :
    ∃ c' r k s1 s2 s3, spawnCommit c creator a = .ok (c', r) ∧
      Steps c c' creator a r k s1 s2 s3 ∧
      (∀ g ∈ a.initial r.process r.threadHandle, Ready s2 creator r.child g) ∧
      Given s2 s3 creator r.child (a.initial r.process r.threadHandle) := by
  -- the occupation
  obtain ⟨k, child, thread, h0⟩ : ∃ k child thread,
      occupyPair c.kernel creator a.shares a.pages = .ok (k, child, thread) := by
    obtain ⟨cs, hl, hq⟩ := h.room
    obtain ⟨p, hp⟩ := h.process
    obtain ⟨q, hq'⟩ := h.thread
    obtain ⟨x, hx, hxf⟩ := choose_slot hp
    obtain ⟨y, hy, hyf⟩ := choose_slot hq'
    exact ⟨_, _, _, occupyPair_eq ⟨hl, hp, hx, hxf, hq', hy, hyf, hq, h.pages⟩⟩
  have hO := occupied_of hc.1 h0
  have hX := hO.exact hc.1.1 hc.2
  have hne : a.threadSlot.toNat ≠ a.processSlot.toNat :=
    fun e => h.slots (UInt64.toNat_inj.1 e.symm)
  have hlt1 := target_lt hc.1.1.1 h.processSlot
  have hlt2 := target_lt hc.1.1.1 h.threadSlot
  -- the installations
  have hf : Fits ({ c with kernel := k } : Composed).state creator.slot.toNat 2 :=
    fits_of_vacant hO.wellFormed hO.holds hX hO.creatorLive
      (l := [a.processSlot.toNat, a.threadSlot.toNat]) (by simpa using hne.symm)
      (by simpa using ⟨h.processSlot, h.threadSlot⟩)
  obtain ⟨s1, h1, i1⟩ := install_run hO.wellFormed.1 hO.holds.1 hO.creatorLive h.processSlot
    (k := .process) (r := child) (rights := UInt64.ofNat (kindRights .process)) hO.childLive
    (by decide) (by decide) (hf.mono (by omega))
  obtain ⟨s2, h2, i2⟩ := install_run i1.wellFormed i1.holds (i1.grown.alive hO.creatorLive)
    (slot := a.threadSlot) (k := .thread) (r := thread)
    (rights := UInt64.ofNat (kindRights .thread))
    ((checkTarget_unlinked (by rw [i1.other _ _ fun e => hne e.2]; rfl)).trans h.threadSlot)
    (i1.grown.resolve_ok hO.threadLive) (by decide) (by decide) (i1.charged.fits hf)
  have hG := i1.grown.trans i2.grown
  have e1 : ∀ j, s1.entry? child.slot.toNat j = c.state.entry? child.slot.toNat j :=
    fun j => i1.other _ _ fun e => hO.other e.1
  have e2 : ∀ j, s2.entry? child.slot.toNat j = s1.entry? child.slot.toNat j :=
    fun j => i2.other _ _ fun e => hO.other e.1
  -- the grants
  obtain ⟨hp, ehp⟩ : ∃ hp, hp = Handle.make a.processSlot.toNat
    (c.state.view creator a.processSlot.toNat).generation.toNat := ⟨_, rfl⟩
  obtain ⟨ht, eht⟩ : ∃ ht, ht = Handle.make a.threadSlot.toNat
    (s1.view creator a.threadSlot.toNat).generation.toNat := ⟨_, rfl⟩
  have hs0 : PROCESS_SLOT.toNat < c.state.slots := by
    show 0 < _
    omega
  have hs1 : THREAD_SLOT.toNat < c.state.slots := by
    show 1 < _
    omega
  have hg : ∀ g ∈ a.initial hp ht, g.slot.toNat < c.state.slots ∧ Ready s2 creator child g := by
    intro g hg
    rcases mem_initial.1 hg with ⟨rfl, hm⟩ | ⟨rfl, hm⟩ | hg
    · exact ⟨hs0, ((ready_installed i1 hO.wellFormed.1 rfl rfl hO.childLive ehp hm
        (process_mask _ h.processMask) ((checkTarget_unlinked (by rw [e1])).trans
          (hO.vacant _ hs0).1)).1.after i1.holds.2.2.1 i2.grown (by rw [e2])).1⟩
    · exact ⟨hs1, (ready_installed i2 i1.wellFormed rfl rfl (i1.grown.resolve_ok hO.threadLive)
        eht hm (thread_mask _ h.threadMask) ((checkTarget_unlinked (by rw [e2, e1])).trans
          (hO.vacant _ hs1).1)).1⟩
    · obtain ⟨hs, hr⟩ := h.grants g hg
      obtain ⟨x, hx, y, hy⟩ := h.sources g hg
      refine ⟨hs, ((ready_of (s := ({ c with kernel := k } : Composed).state) (fun h0 => ?_)
        (hO.source hx) hy (hO.vacant _ hs).1).after hO.holds.1.2.2.1 hG (by rw [e2, e1]; rfl)).1⟩
      rw [h0] at hr; cases hr
  have hd := initial_nodup (hp := hp) (ht := ht) h.distinct
  have hf' : Fits ({ c with kernel := k } : Composed).state child.slot.toNat
      (a.initial hp ht).length := by
    have := fits_of_vacant hO.wellFormed hO.holds hX hO.childLive
      (l := (a.initial hp ht).map (·.slot.toNat))
      (List.pairwise_map.2 ((List.pairwise_map.1 hd).imp fun hn e => hn (UInt64.toNat_inj.1 e)))
      fun i hi => by
        obtain ⟨g, hg', rfl⟩ := List.mem_map.1 hi
        exact (hO.vacant _ (hg g hg').1).1
    rwa [List.length_map] at this
  obtain ⟨s3, h3, hV⟩ := gives_run i2.wellFormed i2.holds (hG.alive hO.childLive)
    (fun g hg' => (hg g hg').2) hd
    (fits_charged i2.charged hO.other (fits_charged i1.charged hO.other hf'))
  have h1 : ({ c with kernel := k } : Composed).state.install creator a.processSlot .process child
      (UInt64.ofNat (kindRights .process)) 0 = .ok (s1, hp) := by rw [ehp]; exact h1
  rw [← eht] at h2
  exact ⟨_, ⟨child, thread, hp, ht⟩, k, s1, s2, s3, spawnCommit_eq h0 h1 h2 h3,
    steps_of hO h1 h2 h3, fun g hg' => (hg g hg').2, hV⟩

/-! ## The invariants -/

namespace Steps

variable (h : Steps c c' creator a r k s1 s2 s3)
include h

/-- The two installations as one charge to the creator. -/
theorem two : Charged ({ c with kernel := k } : Composed).state s2 creator.slot.toNat 2 ∧
    (∀ q, s2.filledIn q = c.state.filledIn q + if q = creator.slot.toNat then 2 else 0) ∧
    Grown ({ c with kernel := k } : Composed).state s2 := by
  refine ⟨h.first.charged.trans h.second.charged, fun q => ?_,
    h.first.grown.trans h.second.grown⟩
  rw [h.second.filledIn, h.first.filledIn, Nat.add_assoc]
  split <;> rfl

/-- The state after a commit is well-formed and keeps the invariants of the capabilities
component. -/
theorem firstCapsHold : FirstCapsHold c' := by
  rw [h.state]
  exact after_keeps h.occupied.wellFormed h.occupied.holds h.wellFormed h.holds
    (h.grown.objects.1.trans h.two.2.2.objects.1)

/-- A commit keeps the four invariants of the layer. -/
theorem keeps (hc : Holds c) : Holds c' := by
  refine ⟨h.firstCapsHold, ?_⟩
  obtain ⟨t1, t2, t3⟩ := h.two
  have hO := h.occupied
  obtain ⟨hw, hh⟩ :=
    after_keeps hO.wellFormed hO.holds h.second.wellFormed h.second.holds t3.objects.1
  have hx := exact_filled hO.wellFormed hw (hO.exact hc.1.1 hc.2) hO.creatorLive t1 t2
  have hx' := exact_filled hw (after_keeps hw hh h.wellFormed h.holds h.grown.objects.1).1 hx
    (t3.alive hO.childLive) h.charged h.filledIn
  rw [h.state]
  exact exact_congr rfl rfl hx'

/-- The kernel state after a commit: that of the occupation with two capability slots charged to
the creator, and one for each initial capability to the child. -/
theorem kernel : HasRoom k creator.slot.toNat 2 ∧
    HasRoom k r.child.slot.toNat (UInt64.ofNat (a.initial r.process r.threadHandle).length) ∧
    c'.kernel = fill (fill k creator.slot.toNat 2) r.child.slot.toNat
      (UInt64.ofNat (a.initial r.process r.threadHandle).length) := by
  have hO := h.occupied
  obtain ⟨t1, t2, -⟩ := h.two
  have hn : (a.initial r.process r.threadHandle).length < 2 ^ 64 := by
    have h1 := filledIn_lt h.wellFormed r.child.slot.toNat
    rw [h.filledIn, ite_eq_left rfl] at h1
    omega
  obtain ⟨r1, k1⟩ :=
    after_charged hO.holds.2 (alive_lt hO.wellFormed.1 hO.creatorLive) (by omega) t1 t2
  obtain ⟨r2, k2⟩ :=
    after_charged hO.holds.2 (alive_lt hO.wellFormed.1 hO.childLive) hn h.charged h.filledIn
  rw [after_self] at r1 k1
  rw [k1] at r2 k2
  exact ⟨r1, (hasRoom_fill_ne hO.other).1 r2, by rw [h.state]; exact k2⟩

end Steps

/-- A commit that succeeds keeps the four invariants of the layer. -/
theorem spawnCommit_keeps (hc : Holds c) (h : spawnCommit c creator a = .ok (c', r)) :
    Holds c' := by
  obtain ⟨k, s1, s2, s3, hS⟩ := spawnCommit_ok hc.1 h
  exact hS.keeps hc

/-- The transition of a commit, with any arguments, keeps the four invariants of the layer. -/
theorem spawnCommit_step (hc : Holds c) (h : StepBy .spawnCommit c c') : Holds c' := by
  obtain ⟨x, hx, h⟩ := h
  cases x <;> cases hx
  simp only [Krepi.Spec.Creation.FirstCaps.apply] at h
  split at h
  · obtain ⟨r, h⟩ := map_ok (Option.some.inj h)
    exact spawnCommit_keeps hc h
  · cases h

/-! ## The projections -/

/-- After the boot of the root, a commit that succeeds is the step `spawn` of the objects component
with the number of the initial capabilities, and the step of its own kind of the layer. -/
theorem spawnCommit_projects (hc : FirstCapsHold c) (hb : c.kernel.booted = true)
    (h : spawnCommit c creator a = .ok (c', r)) :
    c.kernel.apply (.spawn creator a.shares a.pages (UInt64.ofNat
        ((if a.processMask = 0 then 0 else 1) + (if a.threadMask = 0 then 0 else 1) +
          a.grants.length)) false) = some (.ok c'.kernel) ∧
      Krepi.Spec.Creation.FirstCaps.apply c (.spawnCommit creator a) = some (.ok c') := by
  constructor
  · obtain ⟨k, s1, s2, s3, hS⟩ := spawnCommit_ok hc h
    obtain ⟨r1, r2, hk⟩ := hS.kernel
    obtain ⟨cs, x, y, p, q, hF, rfl, h1, h2⟩ := hS.occupied.facts
    rw [initial_length] at r2 hk
    have h0 := occupyPair_eq hF
    rw [← h1, ← h2] at h0
    simp only [Kernel.apply, hb, ite_true]
    rw [hk, spawn_of_occupy h0 r1 r2]
  · simp only [Krepi.Spec.Creation.FirstCaps.apply, hb, ite_true, h]
    rfl

end Krepi.Proofs.Creation.SpawnLemmas
