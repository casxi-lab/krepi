module

public import Krepi.Proofs.Lifecycle.TeardownLemmas
public import Krepi.SpecProperties.Lifecycle.Properties
import Krepi.Proofs.Capabilities.CapTableLemmas
import Krepi.Proofs.Capabilities.RevokeStepLemmas
import Krepi.Proofs.Capabilities.Refinement.RevokeSpecLemmas
import Krepi.Proofs.Ipc.CapsRevokeLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Lifecycle: the capabilities that a pending revocation still removes

`State.pendingAt` counts the capabilities below a marked one. A step of the table of a dying process
makes none of these counts grow (`pendingAt_le`), for any process; and one that takes a step of a
pending revocation clears the mark of the target, or deletes 4 capabilities below it and leaves at
least one (`revoke_below`). So the steps that the pending revocations of a table still take do not
grow, and fall with a pending target (`teardown_pendingSteps`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Lifecycle.PendingLemmas

open Krepi.Spec
open Krepi.Spec.Lifecycle
open Krepi.Spec.Capabilities (Entry EntryRef TeardownResult RevokeResult refAt)
open Krepi.SpecProperties.Lifecycle (batches pendingSteps)
open Krepi.Proofs.Capabilities.CapTableLemmas
open Krepi.Proofs.Capabilities.RemoveLemmas
open Krepi.Proofs.Capabilities.Refinement
open Krepi.Proofs.Lifecycle.TeardownLemmas

local notation "CState" => Krepi.Spec.Capabilities.State

variable {s s' : State} {c c' u : CState} {r : EntryRef} {i j w : Nat}

/-! ## One capability table -/

/-- The deletion of the leaf that a step of a revocation takes, one of those below its target. -/
private theorem below_leaf (h : Closable c) (hr : c.live r = true) (hc : c.hasChild r = true) :
    ∃ u, c.remove (c.leafFrom r Capabilities.MAX_DEPTH).process.toNat
        (c.leafFrom r Capabilities.MAX_DEPTH).slot.toNat = .ok u ∧
      Closable u ∧ u.live r = true ∧ below u r + 1 = below c r := by
  obtain ⟨hne, hp, -⟩ := Ipc.CapsRevokeLemmas.leaf_below h.holds hr hc
  have hl := Capabilities.RevokeStepLemmas.leaf_live hc
  generalize c.leafFrom r Capabilities.MAX_DEPTH = y at hne hp hl ⊢
  obtain ⟨e, he, hf, -, hy, ho⟩ := live_cell hl
  rw [deref?_eq] at he
  have hA : At c y.process.toNat y.slot.toNat e := ⟨h.wf, he, hf⟩
  obtain ⟨u, hu, hC⟩ := h.remove he hf
  refine ⟨u, hu, hC, ?_, ?_⟩
  · rw [live_remove hA hu, hr, Bool.true_and, bne_iff_ne]
    exact fun h => hne (hy.symm.trans h.symm)
  · have := hA.sum_del (Q := fun x => x.filled && x.path.contains r) fun x y hk => by
      rw [hk.filled, hk.path]
    rw [ho] at hp
    unfold below
    rw [(tables_remove hA hu).1]
    simpa only [deleted_filled, hf, List.contains_iff_mem.2 hp, Bool.and_self, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, Nat.add_zero] using this

private theorem removeLeaves_below : ∀ (n : Nat) {c u : CState} {ks : List Capabilities.Key},
    Closable c → c.live r = true → c.removeLeaves r n = .ok (u, ks) →
      Closable u ∧ u.live r = true ∧ (u.hasChild r = true → below u r + n = below c r)
  | 0, c, u, ks, h, hr, e => by
    cases e
    exact ⟨h, hr, fun _ => rfl⟩
  | n + 1, c, u, ks, h, hr, e => by
    unfold Krepi.Spec.Capabilities.State.removeLeaves at e
    split at e
    · rename_i hc
      obtain ⟨t, ht, e⟩ := cap_bind_ok.1 e
      obtain ⟨⟨v, ks'⟩, hv, e⟩ := cap_bind_ok.1 e
      obtain ⟨rfl, -⟩ := Prod.mk.inj (cap_pure_ok.1 e)
      obtain ⟨t', ht', h1, h2, h3⟩ := below_leaf h hr hc
      obtain rfl : t = t' := Except.ok.inj (ht.symm.trans ht')
      obtain ⟨h4, h5, h6⟩ := removeLeaves_below n h1 h2 hv
      exact ⟨h4, h5, fun hc => by have := h6 hc; omega⟩
    · rename_i hc
      cases e
      exact ⟨h, hr, fun h => absurd h hc⟩

/-- **A step of a pending revocation** clears the mark of its target, or deletes 4 capabilities
below it and leaves at least one. -/
theorem revoke_below {v : RevokeResult} (h : Closable c) (hr : c.live r = true)
    (e : c.revokeStep r = .ok (c', v)) : c'.live r = true ∧
      ((c'.entryOf r).revocation = .clear ∨ 1 ≤ below c' r ∧ below c' r + 4 = below c r) := by
  obtain ⟨u, ks, -, hu, -⟩ := revoke_step h.wf h.holds h.table hr Capabilities.REVOKE_BATCH
  rw [Krepi.Spec.Capabilities.State.revokeStep, revokeStepKeyed_of_removeLeaves hu] at e
  obtain ⟨h1, h2, h3⟩ := removeLeaves_below _ h hr hu
  by_cases hc : u.hasChild r = true
  · rw [ite_eq_left hc] at e
    cases e
    obtain ⟨t, -, -, -, h4⟩ := below_leaf h1 h2 hc
    exact ⟨h2, .inr ⟨by omega, h3 hc⟩⟩
  · rw [ite_eq_right hc] at e
    cases e
    obtain ⟨x, hx, hq⟩ := update_of_live ({ · with revocation := .clear }) h2
    refine ⟨(congrFun (Capabilities.RevokeStepLemmas.mark_live h2) r).trans h2, .inl ?_⟩
    rw [deref?_eq] at hx
    rw [hq, entryOf_eq, deref?_eq, entry?_setEntry_self _ (by rw [hx]; rfl)]
    rfl

/-! ## The pending revocations of a process -/

/-- The count of a marked capability is that of the capabilities below it. -/
theorem pendingAt_eq (s : State) (i j : Nat) : s.pendingAt i j =
    if (s.caps.state.view (s.processRef i) j).filled = true ∧
        (s.caps.state.view (s.processRef i) j).revocation = .removing then
      some (below s.caps.state
        (refAt (s.processRef i) j (s.caps.state.view (s.processRef i) j).generation))
    else none := by
  have he : ∀ p : Objects.ObjectRef, (s.caps.state.view p j).epoch = p.generation := fun p => by
    unfold Krepi.Spec.Capabilities.State.view
    split
    · split
      · rename_i h; exact beq_iff_eq.1 h
      · rfl
    · rfl
  unfold State.pendingAt below
  simp only [Bool.and_eq_true, beq_iff_eq, List.countP_eq_length_filter]
  refine ite_congr rfl (fun _ => ?_) fun _ => rfl
  unfold Entry.ref refAt
  rw [he]
  rfl

/-- **No pending count grows**: after deletions, each is at most the one from before. -/
theorem pendingAt_le (h : Pruned s.caps.state s'.caps.state) (hp : s'.processRef = s.processRef)
    (i j : Nat) : (s'.pendingAt i j).all (fun n => (s.pendingAt i j).any (n ≤ ·)) = true := by
  rw [pendingAt_eq s', hp]
  split
  · rename_i hv
    rcases h.view (s.processRef i) j with ⟨hk, hm⟩ | ⟨-, hf, -⟩
    · rw [hv.2] at hm
      have hf : (s.caps.state.view (s.processRef i) j).filled = true :=
        (Keep.filled hk :).symm.trans hv.1
      rw [pendingAt_eq s, ite_eq_left ⟨hf, (hm.resolve_right nofun).symm⟩,
        show (s'.caps.state.view (s.processRef i) j).generation = _ from hk.2.1]
      exact decide_eq_true (h.fewer _)
    · rw [hf] at hv; exact absurd hv.1 nofun
  · rfl

private theorem sum_map_le {f g : Nat → Nat} : ∀ {l : List Nat}, (∀ x ∈ l, f x ≤ g x) →
    (l.map f).sum ≤ (l.map g).sum ∧ ∀ a ∈ l, f a < g a → (l.map f).sum < (l.map g).sum
  | [], _ => ⟨Nat.le_refl _, nofun⟩
  | b :: l, h => by
    have ih := sum_map_le (l := l) fun x hx => h x (List.mem_cons_of_mem b hx)
    have hb := h b (List.mem_cons_self ..)
    simp only [List.map_cons, List.sum_cons]
    refine ⟨by omega, fun a ha hlt => ?_⟩
    rcases List.mem_cons.1 ha with rfl | ha
    · omega
    · have := ih.2 a ha hlt; omega

private theorem steps_le {a b : Option Nat}
    (h : a.all (fun n => b.any (n ≤ ·)) = true) :
    (a.map fun n => max 1 (batches 4 n)).getD 0 ≤ (b.map fun n => max 1 (batches 4 n)).getD 0 := by
  cases a with
  | none => exact Nat.zero_le _
  | some n =>
    cases b with
    | none => cases h
    | some m =>
      have h : n ≤ m := of_decide_eq_true h
      simp only [Option.map_some, Option.getD_some, batches]
      omega

/-- The steps that the pending revocations of a table still take do not grow with deletions. -/
theorem pendingSteps_le (h : Pruned s.caps.state s'.caps.state)
    (hp : s'.processRef = s.processRef) (i : Nat) : pendingSteps s' i ≤ pendingSteps s i := by
  unfold pendingSteps
  rw [show s'.caps.state.slots = s.caps.state.slots from
    congrArg (fun c : Objects.Capacities => c.record.capabilitySlots.toNat) h.threads.1]
  exact (sum_map_le fun j _ => steps_le (pendingAt_le h hp i j)).1

/-- **The steps of the pending revocations after a step of the table of the process of slot `w`**:
for no process more than before, and fewer for that one when it has met a pending target. The state
`s'` has the capabilities that the step leaves. -/
theorem teardown_pendingSteps {n : UInt64} {v : TeardownResult} (h : Closable s.caps.state)
    (e : s.caps.state.teardownStep (s.processRef w) n = .ok (s'.caps.state, v))
    (hp : s'.processRef = s.processRef) :
    (∀ i, pendingSteps s' i ≤ pendingSteps s i) ∧
      (s.caps.state.pendingTarget? (s.processRef w) n.toNat ≠ none →
        pendingSteps s' w < pendingSteps s w) := by
  obtain ⟨-, hC, hP, hE⟩ := teardown_effect h e
  refine ⟨pendingSteps_le hP hp, fun ht => ?_⟩
  obtain ⟨j, x, ht, -, he, -⟩ := hE.resolve_right fun h => ht h.1
  obtain ⟨⟨-, -, hj⟩, hf, hm, hl, -⟩ := target_live h.wf ht
  obtain ⟨hl', hb⟩ := revoke_below h hl he
  unfold pendingSteps
  rw [show s'.caps.state.slots = s.caps.state.slots from
    congrArg (fun c : Objects.Capacities => c.record.capabilitySlots.toNat) hP.threads.1]
  refine (sum_map_le fun j _ => steps_le (pendingAt_le hP hp w j)).2 j (List.mem_range.2 hj) ?_
  rw [pendingAt_eq s, ite_eq_left ⟨hf, hm⟩, pendingAt_eq s', hp]
  split
  · rename_i hv
    obtain ⟨-, hd, -, hs⟩ := teardown_view hC.wf hv.1
    obtain ⟨-, z, hz, -, -, hg⟩ := live_iff.1 hl'
    have hd' : s'.caps.state.deref? (refAt (s.processRef w) j
        (s.caps.state.view (s.processRef w) j).generation) =
        some (s'.caps.state.view (s.processRef w) j) := by
      rw [deref?_eq]; unfold refAt; rw [hs]; exact hd
    obtain rfl := Option.some.inj (hz.symm.trans hd')
    rw [entryOf_eq, hd'] at hb
    rcases hb with hb | ⟨hb, hb'⟩
    · exact absurd (hv.2.symm.trans hb) nofun
    · simp only [Option.map_some, Option.getD_some, batches, hg]
      simp only [refAt] at hb hb' ⊢
      omega
  · simp only [Option.map_none, Option.getD_none, Option.map_some, Option.getD_some]
    omega

end Krepi.Proofs.Lifecycle.PendingLemmas
