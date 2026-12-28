module

public import Krepi.SpecProperties.Ipc.Composition
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.BudgetLedger.StateLemmas
import Krepi.Proofs.BudgetLedger.AdmissionLemmas
import Krepi.Proofs.BudgetLedger.ComposedReachableLemmas
import Krepi.Proofs.Capabilities.CapInitLemmas
import Krepi.Proofs.Objects.InitLemmas
import Krepi.Proofs.Objects.TableLemmas
import Krepi.Proofs.Objects.WriteSetLemmas
import Krepi.Proofs.Ipc.ComposedLemmas
import Krepi.Proofs.Ipc.HomesLemmas
import Krepi.Proofs.Ipc.IpcBootLemmas

/-!
# IPC: the state after the boot is sound

The boot gives the capabilities component the object table that holds the root's
thread. Its occupation of a thread slot keeps the table well-formed, its capacities and
its process slots (`occupyThread_frame`), and the initial state of the capabilities
component reads nothing else of a table (`capsInit_frame`), so what holds of it on the
table of `ObjectTable::new` holds on this one. No thread waits or has a call, so the
other conjuncts of `State.Sound` are those of `boot_holdsFor` or say nothing
(`boot_sound`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Ipc.BootSoundLemmas

open Krepi.Spec Krepi.Spec.Ipc
open Krepi.Spec.Objects (ObjectRef ObjectTable Owner Slot)
open Krepi.Proofs.BudgetLedger (exc_bind_ok exc_pure_ok exc_mapError_ok admitRoot_ok)
open Krepi.Proofs.Objects (occupyCopy_ok wellFormed_setSlot_setCounts shaped_occupy wf_shaped tally_set
  slot?_eq_some_iff wf_counts slot?_setCounts slot?_setSlot_ne new_wellFormed)
open Krepi.Proofs.Capabilities.CapInitLemmas (init_filled init_wellFormed init_holds)
open Krepi.Proofs.Ipc.HomesLemmas (receiversWaitIn_iff)
open Krepi.Proofs.Ipc.IpcBootLemmas

/-- The occupation of a thread slot keeps the table well-formed and its process slots. -/
theorem occupyThread_frame {t t' : ObjectTable} {i : UInt32} {o : Owner} {r : ObjectRef}
    (ht : t.WellFormed) (h : BudgetLedger.occupyThread t i o = .ok (t', r)) :
    t'.WellFormed ∧ ∀ p, t'.slot? .process p = t.slot? .process p := by
  unfold BudgetLedger.occupyThread at h
  split at h
  · cases h
  rename_i sl hsl
  obtain ⟨⟨sl', c', r'⟩, h1, h⟩ := exc_bind_ok.1 h
  obtain ⟨-, hfree, rfl, rfl, -⟩ := occupyCopy_ok h1
  simp only [exc_pure_ok, Prod.mk.injEq] at h
  obtain ⟨rfl, -⟩ := h
  refine ⟨wellFormed_setSlot_setCounts ht (by decide) hsl
    (shaped_occupy (wf_shaped ht hsl) o _ fun hp => by simp) ?_, fun p => ?_⟩
  · rw [tally_set (slot?_eq_some_iff.1 hsl).2, ← wf_counts ht]
    rcases sl with ⟨_ | _ | _, g, rec⟩ <;> simp_all [Slot.isFree, Slot.owner?, Slot.isRetired]
  · rw [slot?_setCounts, slot?_setSlot_ne _ (Or.inl (by decide))]

/-- The initial state of the capabilities component, on a table with the capacities and
the process slots of another, is as well-formed as on that one, and its invariants hold. -/
theorem capsInit_frame {t t' : ObjectTable} {caps : Objects.Capacities} {n : Nat}
    {tables : List (List Capabilities.Entry)} (hT : Capabilities.Tables.new caps n = .ok tables)
    (hc : t'.caps = t.caps) (hp : ∀ p, t'.slot? .process p = t.slot? .process p)
    (h : (Capabilities.State.init t tables).WellFormed ∧
      (Capabilities.State.init t tables).Holds) :
    (Capabilities.State.init t' tables).WellFormed ∧
      (Capabilities.State.init t' tables).Holds := by
  have hz : Capabilities.zeroCounts t' = Capabilities.zeroCounts t := by
    simp only [Capabilities.zeroCounts, ObjectTable.capacity, hc]
  have hf : ∀ u, ∀ x ∈ (Capabilities.State.init u tables).cells, x.entry.filled = false :=
    fun u _ hx => init_filled hT u hx
  have hn : ∀ {P : Capabilities.Cell → Prop}, ∀ x ∈ (Capabilities.State.init t' tables).cells,
      x.entry.filled = true → P x := fun x hx h' => by rw [hf _ x hx] at h'; cases h'
  obtain ⟨w, i1, -, i3, -, -, i6, i7, i8, i9, i10, i11⟩ := h
  refine ⟨?_, fun x hx => ?_, hn, i3, hn, hn, i6, i7, fun q hq i hi => ?_, fun p hl => ?_, i10, i11⟩
  · simp only [Capabilities.State.WellFormed, Capabilities.State.slots, Capabilities.State.init,
      ObjectTable.capacity, hc, hz] at w ⊢
    exact w
  · have h1 := i1 x hx
    simp only [Capabilities.State.epochOk, Capabilities.State.init, hp] at h1 ⊢
    exact h1
  · have h0 : ∀ u, (Capabilities.State.init u tables).holders q i = 0 := fun u => by
      rw [Capabilities.State.holders, List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro x hx
      simp [Capabilities.State.countsFor, hf u x hx]
    simp only [Capabilities.State.init, ObjectTable.capacity, hc] at hi
    have h1 := i8 q hq i hi
    rw [h0] at h1 ⊢
    simpa only [Capabilities.State.countAt, Capabilities.State.init, hz] using h1
  · have h1 := i9 p hl
    simp only [Capabilities.State.usageOk, Capabilities.State.init, hp] at h1 ⊢
    exact h1

/-- After the boot the capabilities state and its object table are well-formed, its
invariants hold, and the ledger layer has that very table. -/
theorem boot_caps {s : State} (h : s.Boot) :
    s.caps.WellFormed ∧ s.caps.objects.WellFormed ∧ s.caps.Holds ∧ s.ThreadPoolsAgree := by
  obtain ⟨caps, first, st, t, n, tables, p, f, now, l, i, c, ht, hT, -, hb, rfl⟩ := h
  unfold BudgetLedger.Composed.bootRoot at hb
  obtain ⟨⟨t', root⟩, h1, hb⟩ := exc_bind_ok.1 hb
  rw [exc_mapError_ok] at h1
  obtain ⟨σ, h2, hb⟩ := exc_bind_ok.1 hb
  rw [exc_mapError_ok] at h2
  rw [exc_pure_ok] at hb
  obtain ⟨j, -, -, rfl⟩ := admitRoot_ok h2
  subst hb
  obtain ⟨ho, hp⟩ := occupyThread_frame (new_wellFormed ht) h1
  obtain ⟨hw, hh⟩ := capsInit_frame hT (occupyThread_caps h1) hp
    ⟨init_wellFormed ht hT, init_holds ht hT⟩
  exact ⟨hw, ho, hh, rfl, rfl, fun _ => rfl⟩

/-- After the boot the state is sound over distinct processes. -/
theorem boot_sound {own : Homes} {s : State} (hd : s.HomesDistinct own) (h : s.Boot) :
    s.Sound own := by
  obtain ⟨lw, lh⟩ := Krepi.Proofs.BudgetLedger.composedReachable_keeps
    (ComposedLemmas.boot_reachable h)
  obtain ⟨cw, co, ch, hp⟩ := boot_caps h
  obtain ⟨hr, -, hq, hw, hrest⟩ := boot_holdsFor hd h
  obtain ⟨-, -, -, -, -, -, -, he, ht, -⟩ := boot_facts h
  have hE : ∀ i, s.endpointAt i = .cleared := fun i => by
    rw [State.endpointAt, he, IpcStateLemmas.getD_replicate]
  have hT : ∀ i, s.threadAt i = .fresh := fun i => by
    rw [State.threadAt, ht, IpcStateLemmas.getD_replicate]
  have hc : ∀ i, (s.replyAt i).call = .none := fun i => by rw [State.replyAt, hT]; rfl
  refine ⟨⟨boot_wellFormed h, cw, co, lw⟩, ⟨ch, lh, hp, hr⟩,
    ⟨hd, hq, receiversWaitIn_iff.2 ⟨hw, fun i _ hn => ?_⟩, hrest⟩,
    fun i _ hf => ?_, fun c _ hq => ?_, fun c _ hq => ?_⟩
  · rw [hE] at hn; exact absurd rfl hn
  · rw [State.InFlight, State.waitAt, hT] at hf
    rcases hf with hf | hf <;> cases hf
  · rw [hc] at hq; cases hq
  · rw [hc] at hq; cases hq

end Krepi.Proofs.Ipc.BootSoundLemmas
