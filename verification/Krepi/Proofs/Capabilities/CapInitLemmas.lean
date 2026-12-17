module

public import Krepi.SpecProperties.Capabilities.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Objects.TableLemmas
import Krepi.Proofs.Objects.InitLemmas
import Krepi.Proofs.Capabilities.CapTableLemmas

/-!
# Capabilities: lemmas about `Tables::new` and the initial state

`Tables::new` gives one table for each process slot, of `capability_slots`
entries, each empty at generation 1 with the epoch 0 (`tablesNew_ok`); on
the state after `ObjectTable::new` and `Tables::new` every entry is that
entry (`init_entry`), so no entry is filled, and the state is well-formed
and every functional invariant holds (`init_wellFormed`, `init_holds`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Capabilities.CapInitLemmas

open Krepi.Spec.Capabilities
open Krepi.Spec.Objects (Kind ObjectRef ObjectTable Pool Slot Capacities Storage)
open Krepi.Proofs.Capabilities.CapTableLemmas

theorem tablesNew_ok {caps : Capacities} {n : Nat} {tables : List (List Entry)}
    (h : Tables.new caps n = .ok tables) :
    tables = List.replicate (caps.capacity .process)
      (List.replicate caps.record.capabilitySlots.toNat Entry.fresh) := by
  simp only [Tables.new] at h
  split at h
  · exact absurd h (by simp)
  · simp only [Except.ok.injEq] at h
    exact h.symm

/-- `Tables::new` gives one table for each process slot, of
`capability_slots` entries, each empty at generation 1 with the epoch 0. -/
theorem tablesNew_shape {caps : Capacities} {n : Nat} {tables : List (List Entry)}
    (h : Tables.new caps n = .ok tables) :
    tables.length = caps.capacity .process ∧
      ∀ t ∈ tables, t.length = caps.record.capabilitySlots.toNat ∧ ∀ e ∈ t, e = Entry.fresh := by
  rw [tablesNew_ok h]
  refine ⟨by simp, fun t ht => ?_⟩
  rw [List.eq_of_mem_replicate ht]
  exact ⟨by simp, fun e he => List.eq_of_mem_replicate he⟩

theorem getD_replicate_zero (n i : Nat) : (List.replicate n 0)[i]?.getD 0 = 0 := by
  rw [List.getElem?_replicate]; split <;> rfl

theorem fresh_shaped : Entry.fresh.shaped = true := by decide

theorem fresh_filled : Entry.fresh.filled = false := rfl

/-- Every entry of the initial state is empty at generation 1 with the epoch 0. -/
theorem init_entry {caps : Capacities} {n : Nat} {tables : List (List Entry)}
    (h : Tables.new caps n = .ok tables) (t : ObjectTable) {c : Cell}
    (hc : c ∈ (State.init t tables).cells) : c.entry = Entry.fresh := by
  rw [mem_cells, entry?_eq, List.getD_eq_getElem?_getD] at hc
  rw [tablesNew_ok h] at hc
  simp only [State.init, List.getElem?_replicate] at hc
  split at hc
  · simp only [Option.getD_some] at hc
    exact List.eq_of_mem_replicate (List.mem_of_getElem? hc)
  · simp at hc

theorem init_filled {caps : Capacities} {n : Nat} {tables : List (List Entry)}
    (h : Tables.new caps n = .ok tables) (t : ObjectTable) {c : Cell}
    (hc : c ∈ (State.init t tables).cells) : c.entry.filled = false := by
  rw [init_entry h t hc]; rfl

theorem init_filledIn {caps : Capacities} {n : Nat} {tables : List (List Entry)}
    (h : Tables.new caps n = .ok tables) (t : ObjectTable) (p : Nat) :
    (State.init t tables).filledIn p = 0 := by
  rw [filledIn_eq, List.countP_eq_zero]
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  have hc : (⟨p, i, _⟩ : Cell) ∈ (State.init t tables).cells :=
    mk_mem_cells.2 (by rw [entry?_eq, List.getElem?_eq_getElem hi])
  simpa using init_filled h t hc

theorem init_filledCount {caps : Capacities} {n : Nat} {tables : List (List Entry)}
    (h : Tables.new caps n = .ok tables) (t : ObjectTable) :
    (State.init t tables).filledCount = 0 := by
  rw [filledCount_cells, List.countP_eq_zero]
  intro c hc
  simp [init_filled h t hc]

/-- The slots of the process pool of the table of `ObjectTable::new`. -/
theorem new_process_slot {caps : Capacities} {first : UInt64} {st : Storage} {t : ObjectTable}
    (ht : ObjectTable.new caps first st = .ok t) {p : Nat} (hp : p < t.capacity .process) :
    t.slot? .process p = some Slot.fresh := by
  have hs := Krepi.Proofs.Objects.new_slots ht .process
  simp only [reduceCtorEq, ite_false] at hs
  simp [ObjectTable.slot?, hp, hs]

theorem new_caps {caps : Capacities} {first : UInt64} {st : Storage} {t : ObjectTable}
    (ht : ObjectTable.new caps first st = .ok t) : t.caps = caps := by
  obtain ⟨-, -, -, -, rfl⟩ := Krepi.Proofs.Objects.new_ok ht
  rfl

theorem init_wellFormed {caps : Capacities} {first : UInt64} {st : Storage} {t : ObjectTable}
    {n : Nat} {tables : List (List Entry)} (ht : ObjectTable.new caps first st = .ok t)
    (h : Tables.new caps n = .ok tables) : (State.init t tables).WellFormed := by
  obtain ⟨hv, -⟩ := Krepi.Proofs.Objects.new_ok ht
  have hc := new_caps ht
  have hn := tablesNew_ok h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [State.slots, State.init, hc]
    simp only [Capacities.valid, Krepi.Spec.Objects.Record.check2, Bool.and_eq_true,
      decide_eq_true_eq] at hv
    have := hv.1.1.1.2
    simpa [Krepi.Spec.Objects.MAX_CAPABILITY_SLOTS, HANDLE_SLOTS] using this
  · simp [State.init, hn, ObjectTable.capacity, hc]
  · intro x hx
    simp only [State.init, hn] at hx
    rw [List.eq_of_mem_replicate hx]
    simp [State.slots, State.init, hc]
  · intro q _
    cases q <;> simp [State.init, zeroCounts, Krepi.Spec.Objects.PerPool.get]
  · intro c hc
    rw [init_entry h t hc]; exact fresh_shaped

theorem init_holds {caps : Capacities} {first : UInt64} {st : Storage} {t : ObjectTable}
    {n : Nat} {tables : List (List Entry)} (ht : ObjectTable.new caps first st = .ok t)
    (h : Tables.new caps n = .ok tables) : (State.init t tables).Holds := by
  have hw := init_wellFormed ht h
  have hf : ∀ c ∈ (State.init t tables).cells, c.entry.filled = false :=
    fun c hc => init_filled h t hc
  refine ⟨?_, fun c hc h' => by simp [hf c hc] at h', fun c hc h' => by simp [hf c hc] at h',
    fun c hc h' => by simp [hf c hc] at h', fun c hc h' => by simp [hf c hc] at h',
    fun c hc h' => by simp [hf c hc] at h', fun c hc h' => by simp [hf c hc] at h', ?_, ?_, ?_,
    fun c hc h' => by simp [hf c hc] at h'⟩
  · intro c hc
    have hp := (entry?_lt hw (mem_cells.1 hc)).1
    have hp' : c.process < t.capacity .process := by
      have := hw.2.1; simp only [State.init] at this hp; omega
    simp only [State.epochOk, State.init, new_process_slot ht hp', init_entry h t hc]
    decide
  · intro q _ i _
    have h1 : (State.init t tables).countAt q i = 0 := by
      cases q <;> simp [State.countAt, State.init, zeroCounts, Krepi.Spec.Objects.PerPool.get,
        getD_replicate_zero]
    rw [h1, State.holders, eq_comm, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro c hc
    simp [State.countsFor, hf c hc]
  · intro p hp
    have hp' : p < t.capacity .process := by
      have := hw.2.1; simp only [State.init] at this hp; omega
    simp only [State.usageOk, State.init, new_process_slot ht hp']
    have := init_filledIn h t p
    simp only [State.init] at this
    simp [this]
  · intro c hc h'
    rw [init_entry h t hc] at h'
    cases h'

end Krepi.Proofs.Capabilities.CapInitLemmas
