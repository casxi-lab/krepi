module

public import Krepi.SpecProperties.Objects.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Objects.TableLemmas
import Krepi.Proofs.Objects.WriteSetLemmas

/-!
# Objects: lemmas about the state of the composed layer

Lemmas about the state of the composed layer of the specification of the
`objects` component, for general states, that the proofs of its
transitions share:

- the abstract counts: `held_get_add`, `held_get_sub`, `heldAt_changeHeld`
  and the fields that `changeHeld` keeps;
- the end and the enabling of a transition: `commitWith_ok`, and
  `apply_bootRoot_ok` to `apply_count_ok`, which take `Kernel.apply` apart;
- owners: `mem_domains_owner`, `ownedIn_eq_zero_of_not_mem` and
  `processRef_not_mem_domains`, by which a process slot that is occupied
  starts owning nothing;
- frames, which fields of the state each invariant reads and that a state
  that agrees on them keeps it: `kernel_wellFormed_frame` for
  `Kernel.WellFormed`, and `ownersLive_frame`, `threadsMatchProcesses_frame`,
  `heldOnlyLive_frame`, `grantsFree_frame`, `recordsWithinLimits_frame`,
  `usagesOwned_frame`, `usagesAllocated_frame` and `limitsConserved_frame`
  for the conjuncts of `Kernel.Holds`, with `owned_frame` and
  `allocatedFor_frame` for what a domain owns and what is allocated, and
  `holds_frame` for all of them.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Objects

open Krepi.Spec.Objects Krepi.SpecProperties.Objects

/-! ## Abstract counts -/

@[simp] theorem held_get_zero (i : CountedItem) : Held.zero.get i = 0 := by
  cases i <;> rfl

theorem held_get_add (h : Held) (i j : CountedItem) (n : Nat) :
    (h.add i n).get j = h.get j + (if j = i then n else 0) := by
  cases i <;> cases j <;> simp [Held.add, Held.get]

theorem held_get_sub (h : Held) (i j : CountedItem) (n : Nat) :
    (h.sub i n).get j = if j = i then h.get j - n else h.get j := by
  cases i <;> cases j <;> simp [Held.sub, Held.get]

@[simp] theorem changeHeld_table (s : Kernel) (i : Nat) (f : Held → Held) :
    (s.changeHeld i f).table = s.table := rfl

@[simp] theorem changeHeld_audit (s : Kernel) (i : Nat) (f : Held → Held) :
    (s.changeHeld i f).audit = s.audit := rfl

@[simp] theorem changeHeld_booted (s : Kernel) (i : Nat) (f : Held → Held) :
    (s.changeHeld i f).booted = s.booted := rfl

@[simp] theorem changeHeld_rootStart (s : Kernel) (i : Nat) (f : Held → Held) :
    (s.changeHeld i f).rootStart = s.rootStart := rfl

@[simp] theorem changeHeld_held_length (s : Kernel) (i : Nat) (f : Held → Held) :
    (s.changeHeld i f).held.length = s.held.length := by
  simp [Kernel.changeHeld]

theorem heldAt_changeHeld (s : Kernel) (i : Nat) (f : Held → Held) (j : Nat) :
    (s.changeHeld i f).heldAt j = if j = i ∧ i < s.held.length then f (s.heldAt i) else s.heldAt j := by
  simp only [Kernel.heldAt, Kernel.changeHeld, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases hj : j = i
  · subst hj
    by_cases hl : j < s.held.length <;> simp [hl]
  · simp [hj, Ne.symm hj]

theorem heldAt_of_le {s : Kernel} {i : Nat} (h : s.held.length ≤ i) : s.heldAt i = Held.zero := by
  simp [Kernel.heldAt, List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

/-! ## The end and the enabling of a transition -/

theorem commitWith_ok {s s' : Kernel} {ws : WriteSet} {armed : Bool}
    (h : s.commitWith ws armed = .ok s') :
    armed = false ∧
      s' = { s with
        table := ws.result s.table
        audit := ws.entries.foldl (fun a e => Audit.count a s.table e.1 e.2) s.audit } := by
  unfold Kernel.commitWith at h
  rw [except_bind_ok] at h
  obtain ⟨⟨t, a⟩, h₁, h₂⟩ := h
  obtain ⟨rfl, rfl, rfl⟩ := commit_ok h₁
  simp only [pure, Except.pure, Except.ok.injEq] at h₂
  exact ⟨rfl, h₂.symm⟩

theorem apply_bootRoot_ok {s s' : Kernel} {c l p n : UInt64} {a : Bool} :
    s.apply (.bootRoot c l p n a) = some (.ok s') ↔ s.booted = false ∧ s.bootRoot c l p n a = .ok s' := by
  cases hb : s.booted <;> simp [Kernel.apply, hb]

theorem apply_create_ok {s s' : Kernel} {r : ObjectRef} {k : SimpleKind} {c : AllocClass} {a : Bool} :
    s.apply (.create r k c a) = some (.ok s') ↔ s.booted = true ∧ s.create r k c a = .ok s' := by
  cases hb : s.booted <;> simp [Kernel.apply, hb]

theorem apply_spawn_ok {s s' : Kernel} {r : ObjectRef} {sh : Limits} {p n : UInt64} {a : Bool} :
    s.apply (.spawn r sh p n a) = some (.ok s') ↔ s.booted = true ∧ s.spawn r sh p n a = .ok s' := by
  cases hb : s.booted <;> simp [Kernel.apply, hb]

theorem apply_releaseObject_ok {s s' : Kernel} {r : ObjectRef} {k : SimpleKind} {c : AllocClass}
    {h : Option ObjectRef} {a : Bool} :
    s.apply (.releaseObject r k c h a) = some (.ok s') ↔
      s.booted = true ∧ s.releaseObject r k c h a = .ok s' := by
  cases hb : s.booted <;> simp [Kernel.apply, hb]

theorem apply_reap_ok {s s' : Kernel} {r th : ObjectRef} {c : AllocClass} {a : Bool} :
    s.apply (.reap r th c a) = some (.ok s') ↔ s.booted = true ∧ s.reap r th c a = .ok s' := by
  cases hb : s.booted <;> simp [Kernel.apply, hb]

theorem apply_count_ok {s s' : Kernel} {d : ObjectRef} {i : CountedItem} {n : UInt64}
    {dir : Direction} {a : Bool} :
    s.apply (.count d i n dir a) = some (.ok s') ↔ s.booted = true ∧ s.count d i n dir a = .ok s' := by
  cases hb : s.booted <;> simp [Kernel.apply, hb]

/-! ## Owners and live domains -/

/-- On a well-formed table, an owner of a live domain is the kernel domain or
the process of an allocated process slot. -/
theorem mem_domains_owner {t : ObjectTable} (ht : t.WellFormed) {o : Owner}
    (h : o ∈ t.domains.map (·.owner)) :
    o = .kernel ∨ ∃ i x, t.slot? .process i = some x ∧ x.owner?.isSome = true ∧
      o = .process (t.processRef i x) := by
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h
  rcases (wf_mem_domains ht).1 hd with rfl | ⟨i, x, hx, ho, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨i, x, hx, ho, rfl⟩

/-- With the owners live, an owner that is no live domain owns no slot. -/
theorem ownedIn_eq_zero_of_not_mem {s : Kernel} (h : s.OwnersLive) {o : Owner}
    (ho : o ∉ s.table.domains.map (·.owner)) (p : Pool) : s.table.ownedIn p o = 0 := by
  unfold ObjectTable.ownedIn
  rw [List.count_eq_zero]
  exact fun hm => ho (h p (mem_pool_all p) o hm)

/-- The reference of a process slot that holds no process is the owner of no
live domain, at any generation. -/
theorem processRef_not_mem_domains {t : ObjectTable} (ht : t.WellFormed) {i : Nat} {x : Slot}
    (hs : t.slot? .process i = some x) (hf : x.owner?.isSome = false) (g : Slot) :
    Owner.process (t.processRef i g) ∉ t.domains.map (·.owner) := by
  intro hm
  rcases mem_domains_owner ht hm with h | ⟨j, y, hy, ho, h⟩
  · cases h
  · simp only [Owner.process.injEq] at h
    have hi := (slot?_eq_some_iff.1 hs).1
    have hj := (slot?_eq_some_iff.1 hy).1
    obtain ⟨rfl, -⟩ := processRef_inj hi hj h
    rw [hs] at hy
    cases hy
    simp_all

/-! ## Frames -/

/-- `Kernel.WellFormed` reads the table, the length of the abstract counts,
the capacities and whether the root has booted with its starting limits. -/
theorem kernel_wellFormed_frame {s s' : Kernel} (hs : s.WellFormed) (ht : s'.table.WellFormed)
    (hc : s'.table.caps = s.table.caps) (hl : s'.held.length = s.held.length)
    (hr : s'.booted = false → s.booted = false ∧ s'.rootStart = s.rootStart) : s'.WellFormed := by
  refine ⟨ht, ?_, fun hb => ?_⟩
  · rw [hl, hs.2.1]; simp [ObjectTable.capacity, hc]
  · obtain ⟨h₁, h₂⟩ := hr hb
    rw [h₂]; exact hs.2.2 h₁

/-- `Kernel.OwnersLive` reads the owners of the pools and the owners of the
live domains. -/
theorem ownersLive_frame {s s' : Kernel} (h : s.OwnersLive)
    (ho : ∀ p, s'.table.ownersIn p = s.table.ownersIn p)
    (hd : s'.table.domains.map (·.owner) = s.table.domains.map (·.owner)) : s'.OwnersLive := by
  intro p hp o hm
  rw [hd]
  rw [ho] at hm
  exact h p hp o hm

/-- `Kernel.ThreadsMatchProcesses` reads the owners of the process and the
thread pools. -/
theorem threadsMatchProcesses_frame {s s' : Kernel} (h : s.ThreadsMatchProcesses)
    (hp : s'.table.ownersIn .process = s.table.ownersIn .process)
    (ht : s'.table.ownersIn .thread = s.table.ownersIn .thread) : s'.ThreadsMatchProcesses := by
  intro o ho
  simp only [ObjectTable.ownedIn, hp, ht] at ho ⊢
  exact h o ho

/-- `Kernel.HeldOnlyLive` reads the abstract counts and which process slots
hold a process. -/
theorem heldOnlyLive_frame {s s' : Kernel} (h : s.HeldOnlyLive) (hh : s'.held = s.held)
    (hp : ∀ i, (s'.table.slot? .process i).any (·.owner?.isSome) =
      (s.table.slot? .process i).any (·.owner?.isSome)) : s'.HeldOnlyLive := by
  intro i hi hn
  have e : s'.heldAt i = s.heldAt i := by simp [Kernel.heldAt, hh]
  rw [e]
  rw [hh] at hi
  rw [hp] at hn
  exact h i hi hn

/-- `Kernel.GrantsFree` reads the owners of the device-grant pool. -/
theorem grantsFree_frame {s s' : Kernel} (h : s.GrantsFree)
    (hg : s'.table.ownersIn .deviceGrant = s.table.ownersIn .deviceGrant) : s'.GrantsFree := by
  show s'.table.allocatedIn .deviceGrant = 0
  rw [allocatedIn_eq_length, hg, ← allocatedIn_eq_length]
  exact h

/-- `Kernel.RecordsWithinLimits` reads the records of the live domains. -/
theorem recordsWithinLimits_frame {s s' : Kernel} (h : s.RecordsWithinLimits)
    (hd : ∀ d ∈ s'.table.domains, d ∈ s.table.domains ∨ d.record.WithinLimits) :
    s'.RecordsWithinLimits := by
  intro d hm
  rcases hd d hm with hm | hw
  · exact h d hm
  · exact hw

/-- What a domain owns reads the owners of the pools, the abstract counts and
the pages of a table pool. -/
theorem owned_frame {s s' : Kernel} (ho : ∀ p, s'.table.ownersIn p = s.table.ownersIn p)
    (hh : ∀ i, s'.heldAt i = s.heldAt i) (htp : s'.table.caps.tablePool = s.table.caps.tablePool)
    (d : Domain) (i : Item) : s'.owned d i = s.owned d i := by
  cases i <;> simp [Kernel.owned, ObjectTable.ownedIn, ho, hh, htp]

/-- What is allocated for an item reads the owners of the pools, the live
domains, the abstract counts and the pages of a table pool. -/
theorem allocatedFor_frame {s s' : Kernel} (hd : s'.table.domains = s.table.domains)
    (ho : ∀ p, s'.table.ownersIn p = s.table.ownersIn p) (hh : ∀ i, s'.heldAt i = s.heldAt i)
    (htp : s'.table.caps.tablePool = s.table.caps.tablePool) (i : Item) :
    s'.allocatedFor i = s.allocatedFor i := by
  cases i <;> simp [Kernel.allocatedFor, allocatedIn_eq_length, ho, hd, hh, htp]

/-- `Kernel.UsagesOwned` reads the live domains and what they own. -/
theorem usagesOwned_frame {s s' : Kernel} (h : s.UsagesOwned) (hd : s'.table.domains = s.table.domains)
    (ho : ∀ p, s'.table.ownersIn p = s.table.ownersIn p) (hh : ∀ i, s'.heldAt i = s.heldAt i)
    (htp : s'.table.caps.tablePool = s.table.caps.tablePool) : s'.UsagesOwned := by
  intro d hm i hi
  rw [owned_frame ho hh htp]
  rw [hd] at hm
  exact h d hm i hi

/-- `Kernel.UsagesAllocated` reads the live domains and what is allocated. -/
theorem usagesAllocated_frame {s s' : Kernel} (h : s.UsagesAllocated)
    (hd : s'.table.domains = s.table.domains) (ho : ∀ p, s'.table.ownersIn p = s.table.ownersIn p)
    (hh : ∀ i, s'.heldAt i = s.heldAt i) (htp : s'.table.caps.tablePool = s.table.caps.tablePool) :
    s'.UsagesAllocated := by
  intro i hi
  rw [allocatedFor_frame hd ho hh htp, hd]
  exact h i hi

/-- `Kernel.LimitsConserved` reads the records of the live domains and the
root's starting limits. -/
theorem limitsConserved_frame {s s' : Kernel} (h : s.LimitsConserved)
    (hd : s'.table.domains.map (·.record) = s.table.domains.map (·.record))
    (hr : s'.rootStart = s.rootStart) : s'.LimitsConserved := by
  intro i hi
  have e : ∀ t : ObjectTable, (t.domains.map fun d => (d.record.get i.item).limit.toNat) =
      (t.domains.map (·.record)).map fun r => (r.get i.item).limit.toNat := fun t => by
    simp [List.map_map, Function.comp_def]
  rw [e, hd, ← e, hr]
  exact h i hi

/-- A state that agrees with one that keeps the invariants on the live
domains, the owners of the pools, the process slots that hold a process, the
abstract counts, the pages of a table pool and the root's starting limits
keeps them. -/
theorem holds_frame {s s' : Kernel} (h : s.Holds) (hd : s'.table.domains = s.table.domains)
    (ho : ∀ p, s'.table.ownersIn p = s.table.ownersIn p)
    (hp : ∀ i, (s'.table.slot? .process i).any (·.owner?.isSome) =
      (s.table.slot? .process i).any (·.owner?.isSome))
    (hh : s'.held = s.held) (htp : s'.table.caps.tablePool = s.table.caps.tablePool)
    (hr : s'.rootStart = s.rootStart) : s'.Holds := by
  have hh' : ∀ i, s'.heldAt i = s.heldAt i := fun i => by simp [Kernel.heldAt, hh]
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := h
  exact ⟨ownersLive_frame h₁ ho (by rw [hd]), threadsMatchProcesses_frame h₂ (ho _) (ho _),
    heldOnlyLive_frame h₃ hh hp, grantsFree_frame h₄ (ho _),
    recordsWithinLimits_frame h₅ (fun d hm => Or.inl (hd ▸ hm)),
    usagesOwned_frame h₆ hd ho hh' htp, usagesAllocated_frame h₇ hd ho hh' htp,
    limitsConserved_frame h₈ (by rw [hd]) hr⟩

end Krepi.Proofs.Objects
