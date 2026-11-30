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
- frames, which fields of the state an invariant reads and that a state
  that agrees on them keeps it: `kernel_wellFormed_frame` for
  `Kernel.WellFormed`, and `ownersLive_frame`, `threadsMatchProcesses_frame`,
  `heldOnlyLive_frame`, `grantsFree_frame` and `recordsWithinLimits_frame`
  for five of the conjuncts of `Kernel.Holds`.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Objects

open Krepi.Spec.Objects Krepi.SpecProperties.Objects

/-! ## Abstract counts -/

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

end Krepi.Proofs.Objects
