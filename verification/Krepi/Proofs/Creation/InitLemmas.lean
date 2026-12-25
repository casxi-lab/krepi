module

public import Krepi.SpecProperties.Creation.Invariants
import Krepi.Proofs.BudgetLedger.ComposedInitLemmas
import Krepi.Proofs.BudgetLedger.InitLemmas
import Krepi.Proofs.Capabilities.CapInitLemmas
import Krepi.Proofs.Capabilities.ComposedKernelLemmas
import Krepi.Proofs.Creation.LinkLemmas
import Krepi.Proofs.Loader.StepLemmas
import Krepi.Proofs.Objects.InitLemmas
import Krepi.Proofs.Objects.TableLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Creation: lemmas about the states before the boot of the root

The states that the entries of the boot build hold the four invariants of the layer of the
first capabilities (`init_firstCapsHold`, `init_slotsExact`, `init_slotLimits`,
`init_ordinaryOnly`, together `initial_caps`) and the eight of the component
(`initial_holds`): every slot of a process or of a thread is free, and every record,
link, ASID and context is as `State.init` writes it.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Creation.InitLemmas

open Krepi.Spec
open Krepi.Spec.Creation
open Krepi.Spec.Capabilities (Composed Entry)
open Krepi.Spec.Objects (Capacities ObjectTable Slot Storage)
open Krepi.Proofs
open Krepi.Proofs.Objects
open Krepi.Proofs.Capabilities
open Krepi.Proofs.Capabilities.ComposedKernelLemmas
open Krepi.Proofs.Creation.LinkLemmas

/-! ## The layer of the first capabilities -/

section Layer

variable {caps : Capacities} {first : UInt64} {st : Storage} {t : ObjectTable} {n : Nat}
  {tables : List (List Entry)}

private theorem process_fresh (ht : ObjectTable.new caps first st = .ok t)
    (hs : Capabilities.Tables.new caps n = .ok tables) {p : Nat}
    (hp : p < (Composed.init t tables).tables.length) :
    (Composed.init t tables).kernel.table.slot? .process p = some Slot.fresh := by
  refine CapInitLemmas.new_process_slot ht ?_
  rw [ObjectTable.capacity, CapInitLemmas.new_caps ht, ← (CapInitLemmas.tablesNew_shape hs).1]
  exact hp

/-- The layer below the first capabilities is well-formed at the start and holds its invariants. -/
theorem init_firstCapsHold (ht : ObjectTable.new caps first st = .ok t)
    (hs : Capabilities.Tables.new caps n = .ok tables) :
    FirstCaps.FirstCapsHold (Composed.init t tables) :=
  ⟨composedInit_wellFormed ht hs, composedInit_holds ht hs⟩

/-- No capability slot is charged at the start, and no entry is filled. -/
theorem init_slotsExact (ht : ObjectTable.new caps first st = .ok t)
    (hs : Capabilities.Tables.new caps n = .ok tables) :
    FirstCaps.SlotsExact (Composed.init t tables) := by
  intro p hp
  have hx := process_fresh ht hs hp
  have h0 : (Composed.init t tables).state.filledIn p = 0 := CapInitLemmas.init_filledIn hs t p
  rw [FirstCaps.slotsExactAt, hx]
  simp only [h0]
  rfl

/-- At the start no process has a limit of capability slots. -/
theorem init_slotLimits (ht : ObjectTable.new caps first st = .ok t)
    (hs : Capabilities.Tables.new caps n = .ok tables) :
    FirstCaps.SlotLimits (Composed.init t tables) := by
  intro p hp
  rw [FirstCaps.slotLimitAt, process_fresh ht hs hp]
  rfl

/-- At the start nothing is charged to a control usage. -/
theorem init_ordinaryOnly (ht : ObjectTable.new caps first st = .ok t)
    (tables : List (List Entry)) : FirstCaps.OrdinaryOnly (Composed.init t tables) := by
  refine ⟨?_, fun sl hsl ho => ?_⟩
  · rw [show (Composed.init t tables).kernel.table.kernel = .zero from new_kernel ht]
    decide
  · rw [show (Composed.init t tables).kernel.table.pools.process.slots =
      List.replicate (t.capacity .process) Slot.fresh from new_slots ht .process] at hsl
    rw [List.eq_of_mem_replicate hsl] at ho
    cases ho

end Layer

/-! ## The states of the component -/

private theorem getD_replicate {α : Type} (n i : Nat) (a : α) :
    (List.replicate n a).getD i a = a := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

/-- The states before the boot of the root hold the invariants of the layer below. -/
theorem initial_caps {s : State} (h : Initial s) : FirstCaps.Holds s.core.caps := by
  obtain ⟨ht, hs, -, -, -⟩ := h
  exact ⟨init_firstCapsHold ht hs, init_slotsExact ht hs, init_slotLimits ht hs,
    init_ordinaryOnly ht _⟩

/-- The states before the boot of the root hold the eight invariants. -/
theorem initial_holds {s : State} (h : Initial s) : s.Holds := by
  obtain @⟨caps, first, st, t, n, tables, p, f, now, l, frames, dir, b, limits, ht, hs, hl, hb,
    hlim⟩ := h
  generalize hc : Core.init (Composed.init t tables) (BudgetLedger.Composed.init t l) frames = c
  have hs' : State.init (Composed.init t tables) (BudgetLedger.Composed.init t l) frames dir
      limits = ⟨c, List.replicate (t.capacity .process) .empty, dir, limits⟩ := by rw [← hc]; rfl
  rw [hs']
  have hled := BudgetLedger.composedInit_keeps ht hl
  have hlim' : Loader.validate none (.limits b) limits = .ok (.limits limits) := by
    rw [Loader.validate, hlim]; rfl
  obtain ⟨-, hcomp, -, -, -, -, hent⟩ := Proofs.Loader.limits_ok hlim'
  have hun : c.unused = true := by
    rw [← hc]
    have h1 := new_slots ht .process
    have h2 := new_slots ht .thread
    simp only [Objects.PerPool.get, reduceCtorEq, ite_false] at h1 h2
    simp [Core.unused, Core.init, Core.table, Composed.init, Objects.Kernel.init, h1, h2,
      new_kernel ht, Slot.fresh, Slot.isFree]
    decide
  have hfree := fun i => objectAt_of_unused hun i
  have hrec : ∀ r ∈ List.replicate (t.capacity .process) Record.empty, r = .empty :=
    fun r => List.eq_of_mem_replicate
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, hb ▸ hent, fun r hr => by rw [hrec r hr]; rfl⟩,
    fun i hi => .inr ?_, fun r hr => by rw [hrec r hr]; rfl, fun r hr => by rw [hrec r hr]; rfl,
    ⟨fun i hi => ?_, fun j _ => .inl (by rw [(hfree j).2]; rfl)⟩,
    fun i _ => (linked_iff_of_free (hfree i).1).2 ?_,
    ⟨fun i _ => ?_, fun i _ => by rw [(hfree i).1]; rfl, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, fun i _ => ?_⟩
  · rw [← hc]; exact (composedInit_objects tables ht).1
  · rw [← hc]; exact hled.1
  · rw [← hc]
    simp [Core.init, Core.table, Composed.init, Objects.Kernel.init]
  · rw [← hc]
    simp [Core.init, Core.table, Composed.init, Objects.Kernel.init]
  · rw [← hc]
    simp [Core.init, Core.table, Composed.init, Objects.Kernel.init]
  · simp only [Loader.Limits.Compatible] at hcomp
    simp only [Loader.Limits.checkCompatible, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne,
      ne_eq, ← UInt32.toNat_inj, UInt32.le_iff_toNat_le, UInt32.toNat_zero]
    simp only [Loader.MAX_WINDOW_PAGES, Loader.MAX_SEGMENTS, Loader.MAX_BUNDLE_PAGES]
    omega
  · rw [List.getElem?_replicate, ite_eq_left (by simpa using hi)]
  · unfold State.cursorSettled
    simp only [getD_replicate, Record.empty]
  · rw [← hc]
    exact ⟨getD_replicate _ _ _, getD_replicate _ _ _, getD_replicate _ _ _⟩
  · unfold Core.threadPaired
    rw [(hfree i).2, ← hc]
    simp [Core.init, getD_replicate, -List.getD_eq_getElem?_getD]
  · rw [← hc]; rfl
  · rw [← hc]; exact hled.2
  · rw [← hc]; rfl
  · rw [← hc]; rfl
  · rw [← hc]; rfl
  · rw [← hc]; exact BudgetLedger.new_rootAdmitted hl
  · rw [hun, Bool.or_true]
  · rw [Core.spaceHeld, (hfree i).1]; rfl

end Krepi.Proofs.Creation.InitLemmas
