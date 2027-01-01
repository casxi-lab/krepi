module

public import Krepi.Proofs.Lifecycle.CommitLemmas
public import Krepi.Proofs.Creation.BootLayerLemmas
import Krepi.Proofs.BudgetLedger.ComposedBootLemmas
import Krepi.Proofs.BudgetLedger.ComposedInitLemmas
import Krepi.Proofs.BudgetLedger.InitLemmas
import Krepi.Proofs.BudgetLedger.StateLemmas
import Krepi.Proofs.Capabilities.CapInitLemmas
import Krepi.Proofs.Creation.InitLemmas
import Krepi.Proofs.Ipc.IpcStateLemmas
import Krepi.Proofs.Lifecycle.ChainLemmas
import Krepi.Proofs.Lifecycle.InitLemmas
import Krepi.Proofs.Lifecycle.OwnerLemmas
import Krepi.Proofs.Objects.BootRootLemmas
import Krepi.Proofs.Objects.HoldsLemmas
import Krepi.Proofs.Objects.InitLemmas
import Krepi.Proofs.Vm.InitLemmas
import Krepi.Proofs.Vm.KernelLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Lifecycle: the state after the boot of the root

- `booted_ok`: a boot is the entry of one process, of the kernel domain, into a state without one.
- `boot_holds`: the twelve invariants hold after it.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Lifecycle.BootLemmas

open Krepi.Spec
open Krepi.Spec.Lifecycle
open Krepi.Spec.Objects (ObjectRef ObjectTable Owner Pool)
open Krepi.Proofs.BudgetLedger (exc_bind_ok exc_mapError_ok)
open Krepi.Proofs.Ipc.IpcStateLemmas (getD_replicate)
open Krepi.Proofs.Lifecycle.CommitLemmas
open Krepi.Proofs.Lifecycle.FrameLemmas
open Krepi.Proofs.Lifecycle.ReapLemmas (Gone getD_set)

variable {s : State}

/-- What a boot has run: the entry of the root `p` with its thread `h` into the state `z` without a
process, a thread, an endpoint, a notification or a wait; and that the layers below hold after it
(`layers`). -/
structure FromBoot (z s : State) (p h : ObjectRef) : Prop where
  none : ∀ P, P ≠ .deviceDirectory → ∀ x, z.ownerAt P x = none
  before : ∃ t tables l config base bounds, z = State.before t tables l config base bounds ∧
    ∀ u ∈ tables, ∀ e ∈ u, e = Capabilities.Entry.fresh
  table : z.table.WellFormed
  entered : Entered z s p h .kernel
  entries : ∃ m l n x y i j,
    Creation.BootLayerLemmas.Booted z.caps s.caps m l n x y i j
  layers : s.LayersHold

/-- **A boot is the entry of one process** into a state without one, and the layers below hold after
it. -/
theorem booted_ok (hs : State.Booted s) : ∃ z p h, FromBoot z s p h := by
  obtain @⟨capacities, first, storage, t, n, tables, pa, f, epoch, l, record, config, base, bounds,
    a, now, _, ht, htab, hl, hconf, hb1, hb2, hs⟩ := hs
  have hnone : ∀ P, P ≠ .deviceDirectory → ∀ x,
      (State.before t tables l config base bounds).ownerAt P x = none := fun P hP x => by
    change (t.slot? P x).bind (·.owner?) = none
    have h := Objects.new_slots ht P
    rw [ite_eq_right hP] at h
    simp only [ObjectTable.slot?, h, List.getElem?_replicate]
    split <;> rfl
  have hv : (State.before t tables l config base bounds).vm.Holds :=
    Vm.InitLemmas.initial_holds (.new ht hconf hb1 hb2)
  have hc : Creation.FirstCaps.Holds (State.before t tables l config base bounds).caps :=
    ⟨Creation.InitLemmas.init_firstCapsHold ht htab, Creation.InitLemmas.init_slotsExact ht htab,
      Creation.InitLemmas.init_slotLimits ht htab, Creation.InitLemmas.init_ordinaryOnly ht tables⟩
  have hk := Objects.init_holds ht
  have hlw := BudgetLedger.composedInit_keeps ht hl
  have h0 : ∀ i < (State.before t tables l config base bounds).table.capacity .process,
      (((State.before t tables l config base bounds).table.slot? .process i).all fun slot =>
        (slot.record.get .childProcesses).control == 0) = true := fun i _ => by
    change ((t.slot? .process i).all _) = true
    have h := Objects.new_slots ht .process
    rw [ite_eq_right (by decide)] at h
    simp only [ObjectTable.slot?, h, List.getElem?_replicate]
    split <;> rfl
  have hw : (State.before t tables l config base bounds).spaces.length =
      (State.before t tables l config base bounds).table.capacity .process := List.length_replicate
  have hsh := (Capabilities.CapInitLemmas.tablesNew_shape htab).2
  unfold State.boot at hs
  obtain ⟨⟨c, p, h⟩, h1, hs⟩ := exc_bind_ok.1 hs
  obtain ⟨m, h2, hs⟩ := exc_bind_ok.1 hs
  have h1 := exc_mapError_ok.1 h1
  have h2 := exc_mapError_ok.1 h2
  have hT := bootRoot_seated h1
  have hB := bootRoot_booked hlw.1 hlw.2 (BudgetLedger.new_rootAdmitted hl)
    (BudgetLedger.composedInit_creatorAt t l _) h2
  obtain ⟨x, y, i, j, hbt, rfl, rfl⟩ := Creation.BootLayerLemmas.bootRoot_ok hc h1
  have hka : (State.before t tables l config base bounds).caps.kernel.apply
      (.bootRoot config.rootVmPages.toUInt64 a.loaded a.pages 2 false) = some (.ok c.kernel) :=
    Objects.apply_bootRoot_ok.2 ⟨rfl, hbt.projects⟩
  obtain ⟨b, hb, -, he, -⟩ := start_ok hs
  have hst : s = { started (State.before t tables l config base bounds) _ _ .kernel _ a.entry
      a.stack b with caps := c, ledger := m } := he
  have hE : Entered (State.before t tables l config base bounds) s _ _ .kernel :=
    { table := by rw [hst]; exact hT
      ledger := by rw [hst]; exact hB
      owner := fun q e => nomatch e
      start := ⟨_, _, _, b, hb, rfl, by rw [hst]⟩
      staged := by rw [hst]; exact ⟨rfl, fun y hy => hy⟩
      filled := fun w hw' _ k => by
        have h3 := hbt.outside.2.2.2.2.1 w.slot.toNat k (by
          simp only [Creation.BootLayerLemmas.bootKeys, List.mem_cons, reduceCtorEq,
            Capabilities.Key.entry.injEq, List.not_mem_nil, or_false, false_or]
          exact fun e => hw' (e.elim (·.1) (·.1)))
        rw [hst]
        exact Creation.InstallEffectLemmas.unlinked_filled
          (Creation.InstallEffectLemmas.view_unlinked (by rw [h3])) }
  refine ⟨_, _, _, hnone, ⟨_, _, _, _, _, _, rfl, fun u hu => (hsh u hu).2⟩,
    Objects.new_wellFormed ht, hE,
    ⟨_, _, _, _, _, _, _, by rw [hst]; exact hbt⟩, hE.layers ?_ ?_ ?_ ?_ h0⟩
  · rw [hst]; exact hbt.keeps
  · rw [hst]; exact Objects.bootRoot_holds hk.1 hk.2 hka
  · rw [hst]; exact hbt.frame.2.2.2
  · exact entered_vm hv hka (by simp [Vm.State.admits, State.before, State.vm, Vm.State.init]) hT hw
      rfl rfl hs

/-- The state before the boot satisfies what the entry of a process asks for. -/
theorem before_facts {z : State} {p h : ObjectRef} (hb : FromBoot z s p h) :
    z.WellFormed ∧ z.ReasonMatches ∧ z.WatchesDistinct ∧ z.ChildrenLinked ∧ z.ThreadsRemoved ∧
      z.Swept ∧ z.RootAlive ∧ z.SpacesMatch ∧ z.PlansSettled ∧ z.ThreadsPaired := by
  have hn := hb.none
  obtain ⟨t, tables, l, config, base, bounds, rfl, -⟩ := hb.before
  have ho : ∀ P, P ≠ .deviceDirectory → ∀ x,
      (State.before t tables l config base bounds).occupied P x = false := fun P hP x => by
    rw [State.occupied, hn P hP x]; rfl
  have hh : ∀ x, (State.before t tables l config base bounds).homeAt x = none := fun x =>
    getD_replicate _ _ _
  have hp := ho .process (by decide)
  have hp' : ∀ {q : Prop} {x : Nat},
      (State.before t tables l config base bounds).occupied .process x = true → q := fun e => by
    rw [hp] at e; cases e
  refine ⟨⟨by simp [State.before, State.table, Capabilities.Composed.init, Objects.Kernel.init,
      Vm.State.init], fun r hr => ?_, fun x _ _ => ⟨getD_replicate _ _ _, getD_replicate _ _ _⟩,
      fun x _ _ => getD_replicate _ _ _, fun x _ hx => ?_⟩, fun x _ hx => hp' hx, fun r hr => ?_,
    fun x _ hx => hp' hx, fun x _ q hq => ?_, fun x _ hx => hp' hx, fun x _ hx => ?_,
    ⟨fun x _ => ?_, fun x _ hx => ?_⟩, fun x _ hx => hp' hx, fun x _ => ?_, fun x _ hx => hp' hx,
    rfl, rfl, fun x _ => rfl⟩
  · rw [List.eq_of_mem_replicate hr]
    simp [State.recordShaped, Record.cleared, Record.new, noWatches]
  · rw [ho _ (by decide)] at hx; cases hx
  · rw [List.eq_of_mem_replicate hr]
    exact ⟨by decide, fun w hw => absurd hw (by simp [Record.cleared, Record.new, noWatches])⟩
  · rw [hh] at hq; cases hq
  · rw [hn _ (by decide)] at hx; cases hx
  · have e : (State.before t tables l config base bounds).addressSpaces.getD x none = none :=
      getD_replicate _ _ _
    rw [State.spaceMatched, e, hp]
    rfl
  · simp only [State.before, List.getElem?_replicate] at hx
    split at hx <;> cases hx
  · rw [State.paired, hh, ho _ (by decide)]
    rfl

/-- **The twelve invariants hold after the boot of the root.** -/
theorem boot_holds (hs : State.Booted s) : s.Holds := by
  obtain ⟨z, p, h, hb⟩ := booted_ok hs
  obtain ⟨z1, z2, z3, z4, z6, z7, z8, z9, z10, z11⟩ := before_facts hb
  have hE := hb.entered
  have hn := hb.none .process (by decide)
  have r := hE.reads z1 z11 z4
  obtain ⟨k1, k2, k3, k6, k7, k8, k9, k10, k11⟩ := InitLemmas.entered_nine hE z1 z2 z3 z4 z6 z7 z8
    z9 z10 z11 hb.table
    (fun x => by rw [hn]; exact nofun)
  have hown : ∀ x, s.ownerAt .process x = if x = p.slot.toNat then some .kernel else none :=
    fun x => by rw [r.ownerAt, hn]; simp [Gone]
  have hlt : p.slot.toNat < s.table.capacity .process := by rw [r.capacity]; exact r.process.2.1
  have hocc : ∀ x, s.occupied .process x = true → x = p.slot.toNat := fun x hx => by
    rw [State.occupied, hown] at hx
    split at hx
    · assumption
    · cases hx
  have hrec : s.recordAt p.slot.toNat = .new := by
    obtain ⟨_, _, _, _, -, -, he⟩ := hE.start
    rw [he]
    exact (recordAt_modifyRecord (by rw [z1.1.1]; exact r.process.2.1) (fun _ => .new) _).trans
      (ite_eq_left rfl)
  refine ⟨k1, k2, k3, fun x hx ho => ?_, ⟨fun x hx ho => ?_, ?_⟩, k6, k7, k8, k9, k10, k11,
    hb.layers⟩
  · rw [hocc x ho]
    have hc : s.childrenAt p.slot.toNat = [] :=
      ChainLemmas.childrenAt_of_first (by rw [hrec]; rfl)
    have hno : ∀ y, s.owns (s.processRef p.slot.toNat) .process y = false := fun y => by
      rw [State.owns, hown]
      split <;> rfl
    simp [State.linked, hc, hrec, hno, Record.new]
  · obtain ⟨n, hn⟩ : ∃ n, s.table.capacity .process = n + 1 :=
      ⟨s.table.capacity .process - 1, by omega⟩
    rw [hn]
    exact OwnerLemmas.reachesKernel_kernel (by rw [hown, ite_eq_left (hocc x ho)]) n
  · rw [List.filter_congr (q := (· == p.slot.toNat)) fun x _ => by
      rw [hown]; by_cases e : x = p.slot.toNat <;> simp [e], ← List.countP_eq_length_filter]
    exact List.nodup_range.count_of_mem (List.mem_range.2 hlt)

end Krepi.Proofs.Lifecycle.BootLemmas
