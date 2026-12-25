module

public import Krepi.Proofs.Creation.ExactLemmas
public import Krepi.Proofs.Creation.OccupyRootLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Objects.TableLemmas
import Krepi.Proofs.Capabilities.CapTableLemmas
import Krepi.Proofs.Capabilities.CapWritesLemmas
import Krepi.Proofs.Capabilities.ComposedEntryLemmas
import Krepi.Proofs.Capabilities.ComposedKernelLemmas
import Krepi.Proofs.Capabilities.CapReachableLemmas

/-!
# Creation: the boot of the root in the layer of the first capabilities

`FirstCaps.bootRoot` as one step with a result that is known field by field (`Booted`): the
occupation of the two slots of the root, and two entries filled in its table, each charged.
A success gives it (`bootRoot_ok`), and the call succeeds from what its checks and the
invariants give (`bootRoot_run`). Read off it: the step `bootRoot` of the objects component
(`Booted.projects`), the slots of the object table (`Booted.slot?`), and that the four
invariants of the layer are kept (`bootRoot_keeps`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Creation.BootLayerLemmas

open Krepi.Spec.Objects
open Krepi.Spec.Capabilities (Composed Entry State kindRights objectKey objectKind)
open Krepi.Spec.Creation (PROCESS_SLOT THREAD_SLOT)
open Krepi.Spec.Creation.FirstCaps (Holds StepBy bootRoot occupyRoot)
open Krepi.Proofs.Objects
open Krepi.Proofs.Capabilities.CapTableLemmas Krepi.Proofs.Capabilities.CapWritesLemmas
open Krepi.Proofs.Capabilities.PlaceLemmas (placed)
open Krepi.Proofs.Capabilities.InstallLemmas (installCap)
open Krepi.Proofs.Capabilities.ComposedEntryLemmas (after_keeps map_ok)
open Krepi.Proofs.Capabilities.ComposedKernelLemmas (epochOk_iff)
open Krepi.Proofs.Capabilities.CapReachableLemmas (after_self)
open Krepi.Proofs.Creation.OccupyStepLemmas Krepi.Proofs.Creation.OccupyRootLemmas
open Krepi.Proofs.Creation.InstallEffectLemmas Krepi.Proofs.Creation.ExactLemmas

variable {c c' : Composed} {committed loaded pages : UInt64} {x y : Slot} {p q : UInt32}

/-! ## The result -/

/-- The reference of the root in process slot `p`, which held the free slot `x`. -/
abbrev rootRef (k : Kernel) (x : Slot) (p : UInt32) : ObjectRef :=
  ⟨k.table.number .process, p, x.generation⟩

/-- The reference of the thread of the root in thread slot `q`, which held the free slot `y`. -/
abbrev threadRef (k : Kernel) (y : Slot) (q : UInt32) : ObjectRef :=
  ⟨k.table.number .thread, q, y.generation⟩

/-- The kernel state after the occupation of the two slots. -/
abbrev rooted (k : Kernel) (committed loaded pages : UInt64) (x y : Slot) (p q : UInt32) :
    Kernel :=
  rootState k committed loaded pages x y p.toNat q.toNat (rootRecord k.table committed loaded pages)

/-- The state between the occupation and the installations. -/
abbrev laid (c : Composed) (committed loaded pages : UInt64) (x y : Slot) (p q : UInt32) :
    Composed :=
  { c with kernel := rooted c.kernel committed loaded pages x y p q }

/-- The entry of a first capability of `root`, to the object `r` of the kind `k` with every right,
in slot `i` of its table. -/
abbrev firstEntry (s : State) (root : ObjectRef) (i : Nat) (k : Kind) (r : ObjectRef) : Entry :=
  placed s root i (installCap k r (UInt64.ofNat (kindRights k)) 0) .none

theorem mapError_ok {ε ε' α : Type} {r : Except ε α} {f : ε → ε'} {a : α} :
    r.mapError f = .ok a ↔ r = .ok a := by
  cases r <;> simp [Except.mapError]

/-- The items that the boot writes. -/
def bootKeys (p q : Nat) : List Krepi.Spec.Capabilities.Key :=
  [.object .process p, .record p, .object .thread q, .counts .process, .counts .thread, .kernel,
    .entry p 0, .entry p 1]

/-- The state `c'` of the layer after the boot of the root in process slot `p` and thread slot `q`,
which held the free slots `x` and `y`. -/
structure Booted (c c' : Composed) (committed loaded pages : UInt64) (x y : Slot)
    (p q : UInt32) : Prop where
  facts : RootFacts c.kernel loaded pages x y p q
  room : HasRoom (rooted c.kernel committed loaded pages x y p q) p.toNat 2
  kernel : c'.kernel = fill (rooted c.kernel committed loaded pages x y p q) p.toNat 2
  keeps : Holds c'
  process : c'.state.entry? p.toNat 0 =
    some (firstEntry c.state (rootRef c.kernel x p) 0 .process (rootRef c.kernel x p))
  thread : c'.state.entry? p.toNat 1 =
    some (firstEntry c.state (rootRef c.kernel x p) 1 .thread (threadRef c.kernel y q))
  outside : State.SameOutside (bootKeys p.toNat q.toNat) c.state c'.state

/-! ## The occupation -/

private theorem slots_toNat (c : Composed) :
    (UInt64.ofNat c.state.slots).toNat = c.state.slots :=
  UInt64.toNat_ofNat_of_lt' (Nat.lt_trans (UInt32.toNat_lt _) (by decide))

private theorem occupied_exact (hh : Holds c) (hF : RootFacts c.kernel loaded pages x y p q) :
    Exact (laid c committed loaded pages x y p q) := by
  refine exact_occupied hh.1.1 hh.2 <|
    ((((TableStep.setProcess
      (y := taken .kernel x (rootRecord c.kernel.table committed loaded pages)) hF.processVacant
      (.inr ⟨owner?_none_of_isFree hF.processFree, rfl, rfl, slots_toNat c, rfl⟩)).trans (.setCounts _ _)).trans
        (.setOther (by decide) _ _)).trans (.setCounts _ _)).trans (.setKernel ?_)
  rw [setCounts_kernel, setSlot_kernel, setCounts_kernel, setSlot_kernel]
  rfl

/-- After the occupation the invariants hold, and the root and its thread are live. -/
private theorem occupied_layer (hh : Holds c) (hF : RootFacts c.kernel loaded pages x y p q) :
    Holds (laid c committed loaded pages x y p q) ∧
      (laid c committed loaded pages x y p q).state.alive (rootRef c.kernel x p) ∧
      ∃ z, (laid c committed loaded pages x y p q).state.objects.resolve
        (threadRef c.kernel y q) .thread = .ok z := by
  obtain ⟨hw, hh', -⟩ := occupyRoot_keeps hh.1.1 hh.1.2 (occupyRoot_eq (committed := committed) hF)
  obtain ⟨h₁, h₂⟩ := root_live (committed := committed) hF
    (rootRecord c.kernel.table committed loaded pages)
  exact ⟨⟨⟨hw, hh'⟩, occupied_exact hh hF⟩, ⟨_, h₁⟩, _, h₂⟩

/-- One free slot taken changes the slot with its record and the counts of its pool. -/
private theorem take_outside {K : List Krepi.Spec.Capabilities.Key} {t : ObjectTable}
    (T : List (List Entry)) (C : PerPool (List Nat)) {u : Pool} {i : Nat} {z : Slot}
    {r : QuotaRecord} (hz : t.slot? u i = some z) (hs : .object u i ∈ K)
    (hr : u = .process → .record i ∈ K) (hc : .counts u ∈ K) (h : u ≠ .process → r = z.record)
    (o : Owner) : State.SameOutside K ⟨t, T, C⟩ ⟨take t u i (taken o z r), T, C⟩ := by
  refine so_trans (so_setSlot (t := ⟨t.setSlot u i (taken o z r), T, C⟩) rfl rfl rfl hz
    (fun h => absurd hs h) fun h' => ?_) (so_setCounts (s := ⟨t.setSlot u i _, T, C⟩) hc)
  by_cases hu : u = .process
  · exact absurd (hr hu) (h' hu)
  · exact h hu

private theorem occupied_outside (hF : RootFacts c.kernel loaded pages x y p q) :
    State.SameOutside (bootKeys p.toNat q.toNat) c.state
      (laid c committed loaded pages x y p q).state :=
  so_trans (take_outside c.tables c.counts hF.processVacant (by simp [bootKeys])
      (by simp [bootKeys]) (by simp [bootKeys]) (fun h => absurd rfl h) _) <|
    so_trans (take_outside c.tables c.counts (two_vacant hF.processVacant hF.threadVacant _)
      (by simp [bootKeys]) (fun h => by cases h) (by simp [bootKeys]) (fun _ => rfl) _)
      (so_kernel (by simp [bootKeys]))

/-! ## The call -/

/-- The two installations into the table of the live process `root`. -/
private theorem installs {root th : ObjectRef} (h : Holds c) (ha : c.state.alive root)
    {s₁ s₂ : State} {h₁ h₂ : UInt64}
    (e₁ : c.state.install root PROCESS_SLOT .process root
      (UInt64.ofNat (kindRights .process)) 0 = .ok (s₁, h₁))
    (e₂ : s₁.install root THREAD_SLOT .thread th
      (UInt64.ofNat (kindRights .thread)) 0 = .ok (s₂, h₂)) :
    HasRoom c.kernel root.slot.toNat 2 ∧
      (c.after s₂).kernel = fill c.kernel root.slot.toNat 2 ∧ Holds (c.after s₂) ∧
      s₂.entry? root.slot.toNat 0 = some (firstEntry c.state root 0 .process root) ∧
      s₂.entry? root.slot.toNat 1 = some (firstEntry c.state root 1 .thread th) ∧
      State.SameOutside (bootKeys root.slot.toNat th.slot.toNat) c.state s₂ := by
  obtain ⟨⟨hw, hh⟩, hx⟩ := h
  have i₁ := (install_installed hw.1 hh.1 ha e₁).1
  have i₂ := (install_installed i₁.wellFormed i₁.holds (i₁.grown.alive ha) e₂).1
  have hp : root.slot.toNat < c.tables.length := by
    rw [show c.tables.length = _ from hw.1.2.1]
    exact (slot?_eq_some_iff.1 (resolve_slot? ha.choose_spec).1).1
  have f₁ := after_fill (c := c) (s := c.state) hh.2 hp i₁.charged i₁.filledIn
  rw [after_self] at f₁
  have f₂ := after_fill (c := c) hh.2 hp i₂.charged i₂.filledIn
  rw [f₁.2] at f₂
  have f := fill_add f₁.1 f₂.1
  have hk := after_keeps hw hh i₂.wellFormed i₂.holds
    (i₂.grown.objects.1.trans i₁.grown.objects.1)
  refine ⟨f.2, f₂.2.trans f.1, ⟨hk, exact_filled hw hk.1 hx ha (i₁.charged.trans i₂.charged)
      fun q => ?_⟩,
    (i₂.other _ _ fun e => by cases e.2).trans i₁.entry, i₂.entry.trans ?_,
    so_trans (so_mono ?_ (install_so e₁)) (so_mono ?_ (install_so e₂))⟩
  · rw [i₂.filledIn, i₁.filledIn]; split <;> rfl
  · have hv := i₁.view_other (q := root) (j := 1) fun e => by cases e.2
    unfold firstEntry placed
    rw [← hv]
    rfl
  · simp [State.installKeys, objectKey, objectKind, Kind.pool?, bootKeys, PROCESS_SLOT]
  · simp [State.installKeys, objectKey, objectKind, Kind.pool?, bootKeys, THREAD_SLOT]

/-- The two installations after the occupation give `Booted`. -/
private theorem booted_of (hh : Holds c) (hF : RootFacts c.kernel loaded pages x y p q)
    {s₁ s₂ : State} {h₁ h₂ : UInt64}
    (e₁ : (laid c committed loaded pages x y p q).state.install (rootRef c.kernel x p)
      PROCESS_SLOT .process (rootRef c.kernel x p) (UInt64.ofNat (kindRights .process)) 0 =
        .ok (s₁, h₁))
    (e₂ : s₁.install (rootRef c.kernel x p) THREAD_SLOT .thread (threadRef c.kernel y q)
        (UInt64.ofNat (kindRights .thread)) 0 = .ok (s₂, h₂)) :
    Booted c ((laid c committed loaded pages x y p q).after s₂) committed loaded pages x y p q := by
  obtain ⟨h, ha, -⟩ := occupied_layer (committed := committed) hh hF
  obtain ⟨g₁, g₂, g₃, g₄, g₅, g₆⟩ := installs h ha e₁ e₂
  exact ⟨hF, g₁, g₂, g₃, g₄, g₅, so_trans (occupied_outside hF) g₆⟩

/-- A success of `FirstCaps.bootRoot`: the state is `Booted`, with the references of the root and
of its thread. -/
theorem bootRoot_ok (hh : Holds c) {r th : ObjectRef}
    (e : bootRoot c committed loaded pages = .ok (c', r, th)) :
    ∃ x y p q, Booted c c' committed loaded pages x y p q ∧ r = rootRef c.kernel x p ∧
      th = threadRef c.kernel y q := by
  unfold bootRoot at e
  rw [except_bind_ok] at e; obtain ⟨⟨k, r', th'⟩, e₀, e⟩ := e
  obtain ⟨x, y, p, q, hF, rfl, rfl, rfl⟩ := occupyRoot_ok (mapError_ok.1 e₀)
  simp only at e
  rw [except_bind_ok] at e; obtain ⟨⟨s₁, h₁⟩, e₁, e⟩ := e
  rw [except_bind_ok] at e; obtain ⟨⟨s₂, h₂⟩, e₂, e⟩ := e
  cases e
  exact ⟨x, y, p, q, booted_of hh hF e₁ e₂, rfl, rfl⟩

/-- `FirstCaps.bootRoot` succeeds from the facts of the occupation, for tables of two slots. -/
theorem bootRoot_run (hh : Holds c) (hs : 2 ≤ c.state.slots)
    (hF : RootFacts c.kernel loaded pages x y p q) :
    ∃ c', bootRoot c committed loaded pages =
      .ok (c', rootRef c.kernel x p, threadRef c.kernel y q) := by
  obtain ⟨⟨⟨hw, hh₁⟩, -⟩, ha, ht⟩ := occupied_layer (committed := committed) hh hF
  have hfit : Fits (laid c committed loaded pages x y p q).state p.toNat 2 := by
    refine ⟨_, (root_slot? (committed := committed) hF _ .process p.toNat).trans
      (ite_eq_left ⟨rfl, rfl⟩), ?_⟩
    change 0 + 2 ≤ (UInt64.ofNat c.state.slots).toNat
    rw [slots_toNat]
    omega
  have hv : ∀ i < 2, (laid c committed loaded pages x y p q).state.checkTarget
      (rootRef c.kernel x p) i = .ok () := fun i hi => by
    have hp : p.toNat < c.state.tables.length := by
      rw [hh.1.1.1.2.1]; exact (slot?_eq_some_iff.1 hF.processVacant).1
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.1
      (entry?_isSome_of_lt hh.1.1.1 hp (Nat.lt_of_lt_of_le hi hs))
    refine (target_new (s := (laid c committed loaded pages x y p q).state)
      (proc := rootRef c.kernel x p) he fun hg => ?_).1
    obtain ⟨z, hz, h, -⟩ := epochOk_iff.1 (hh.1.2.1.1 _ (mk_mem_cells.2 he))
    cases hF.processVacant.symm.trans hz
    rcases h with h | h
    · exact Nat.lt_irrefl _ (hg ▸ h)
    · exact absurd hF.processFree (by simp [h.2])
  obtain ⟨s₁, e₁, i₁⟩ := install_run (slot := PROCESS_SLOT) (k := .process)
    (rights := UInt64.ofNat (kindRights .process)) hw.1 hh₁.1 ha (hv 0 (by decide)) ha (by decide)
    (by decide) (hfit.mono (by decide))
  obtain ⟨s₂, e₂, -⟩ := install_run (slot := THREAD_SLOT) (k := .thread)
    (rights := UInt64.ofNat (kindRights .thread)) i₁.wellFormed i₁.holds (i₁.grown.alive ha)
    ((checkTarget_unlinked (by rw [i₁.other _ _ fun e => by cases e.2])).trans (hv 1 (by decide)))
    (i₁.grown.resolve_ok ht) (by decide) (by decide) (i₁.charged.fits hfit)
  refine ⟨(laid c committed loaded pages x y p q).after s₂, ?_⟩
  unfold bootRoot
  rw [occupyRoot_eq hF]
  simp only [Except.mapError, ok_bind]
  rw [e₁, ok_bind]
  simp only
  rw [e₂, ok_bind]
  rfl

/-- The boot of the root keeps the four invariants of the layer. -/
theorem bootRoot_keeps (hh : Holds c) (h : StepBy .bootRoot c c') : Holds c' := by
  obtain ⟨a, ha, e⟩ := h
  cases a <;> cases ha
  simp only [Krepi.Spec.Creation.FirstCaps.apply] at e
  split at e
  · cases e
  obtain ⟨b, hb⟩ := map_ok (Option.some.inj e)
  obtain ⟨_, _, _, _, hB, -⟩ := bootRoot_ok (r := b.1) (th := b.2) hh hb
  exact hB.keeps

/-! ## What the result gives -/

namespace Booted

/-- The boot is the step `bootRoot` of the objects component with two capability slots. -/
theorem projects (h : Booted c c' committed loaded pages x y p q) :
    c.kernel.bootRoot committed loaded pages 2 false = .ok c'.kernel :=
  (bootRoot_of_occupy (occupyRoot_eq h.facts) h.room).trans (by rw [h.kernel])

/-- The slots of the object table after the boot. -/
theorem slot? (h : Booted c c' committed loaded pages x y p q) (u : Pool) (j : Nat) :
    c'.kernel.table.slot? u j =
      if u = .process ∧ j = p.toNat then some (taken .kernel x
        (addUse (rootRecord c.kernel.table committed loaded pages) .capabilitySlots 2))
      else if u = .thread ∧ j = q.toNat then some (taken .kernel y y.record)
      else c.kernel.table.slot? u j := by
  rw [h.kernel, fill_slot?, root_slot? h.facts]
  split
  · rfl
  · rfl

/-- The other fields of the kernel state after the boot. -/
theorem frame (h : Booted c c' committed loaded pages x y p q) :
    c'.kernel.table.caps = c.kernel.table.caps ∧ c'.kernel.table.first = c.kernel.table.first ∧
      c'.kernel.table.kernel = kernelRecord c.kernel.table.kernel ∧ c'.kernel.booted = true := by
  have hs := (root_slot? (committed := committed) h.facts
    (rootRecord c.kernel.table committed loaded pages) .process p.toNat).trans
      (ite_eq_left ⟨rfl, rfl⟩)
  have ho := root_occupies (committed := committed) h.facts
    (rootRecord c.kernel.table committed loaded pages)
  rw [h.kernel, (fill_rest _ _ _).2.1, fill_table hs, setSlot_caps, setSlot_first, setSlot_kernel]
  exact ⟨ho.1, ho.2.1, rfl, rfl⟩

end Booted

end Krepi.Proofs.Creation.BootLayerLemmas
