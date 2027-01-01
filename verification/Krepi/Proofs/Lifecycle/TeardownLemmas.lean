module

public import Krepi.Proofs.Lifecycle.LayerLemmas
public import Krepi.Proofs.Lifecycle.FrameLemmas
public import Krepi.Proofs.Lifecycle.ActsLemmas
import Krepi.Proofs.Lifecycle.EndsLemmas
public import Krepi.Proofs.Capabilities.Refinement.TeardownSpecLemmas
public import Krepi.Proofs.Capabilities.TeardownLemmas
public import Krepi.Proofs.Ipc.IpcDeliverLemmas
public import Krepi.Proofs.Ipc.CapsKeptLemmas
import Krepi.Proofs.Capabilities.CapPropertiesLemmas
import Krepi.Proofs.Capabilities.CapReachableLemmas
import Krepi.Proofs.Creation.ExactLemmas
import Krepi.Proofs.Objects.TableLemmas
import Krepi.Proofs.Objects.HoldsLemmas
import Krepi.Proofs.Capabilities.CapTableLemmas
import Krepi.Proofs.Capabilities.Refinement.RevokeSpecLemmas
import Krepi.Proofs.Ipc.CapsRevokeLemmas
import Krepi.Proofs.Ipc.QueueLemmas
import Krepi.Proofs.Ipc.ReplyEntryLemmas
import Krepi.Proofs.Waits.WaitStateLemmas
import Krepi.Proofs.Waits.WaitQueueLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Lifecycle: a step of the table of a dying process

What one step of the teardown of a capability table does, before any thread is woken:

- it succeeds (`teardown_total`) and does one step of a pending revocation or deletes the
  capabilities of its batch (`teardown_effect`); what is left is a part of what there was
  (`Pruned`), and what is not live any more are the `removedEntries` (`mem_removedEntries`);
- a write of such capabilities keeps the components in step when nothing waits on a released object
  (`synced_putCaps`, with the endpoints and notifications after it in `putCaps_objects`);
- from a state that satisfies `State.PartsHold` every entry of a pending wait is live and below no
  marked capability (`waitEntry_held`), so a step for a process that is not alive deletes none
  (`teardown_survives`), releases no object that a thread waits on (`teardown_releases`) and keeps
  the components in step (`teardown_synced`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Lifecycle.TeardownLemmas

open Krepi.Spec
open Krepi.Spec.Lifecycle
open Krepi.Spec.Capabilities (Entry EntryRef TeardownResult refAt)
open Krepi.Spec.Objects (ObjectRef ObjectTable Pool Slot)
open Krepi.Proofs.Lifecycle.RelationLemmas
open Krepi.Proofs.Lifecycle.EndsLemmas (aligned_all kind_of_aligned)
open Krepi.Proofs.Capabilities.CapTableLemmas Krepi.Proofs.Capabilities.CapFrameLemmas
open Krepi.Proofs.Capabilities.RemoveLemmas Krepi.Proofs.Capabilities.RemoveHoldsLemmas
open Krepi.Proofs.Capabilities.TeardownLemmas (Removes removes_holds)
open Krepi.Proofs.Capabilities.Refinement
open Krepi.Proofs.Waits.WaitQueueLemmas (SameButWords chained_of_settled holds_iff queue_congr
  settled_of_words)
open Krepi.Proofs.Ipc.IpcDeliverLemmas (ThreadsKept remove_entries threadsKept_refl)

local notation "CState" => Krepi.Spec.Capabilities.State

variable {s : State} {c c' u : CState} {p r : ObjectRef} {q : Pool} {i j k : Nat} {y : EntryRef}

/-! ## What the deletions of a teardown leave -/

/-- The entry `y` of a slot that had `x`: the same but for its links, its `moving` and a mark that
may be cleared, or that of a slot whose capability is deleted. -/
def Left (x y : Entry) : Prop :=
  Keep x { y with revocation := x.revocation } ∧
      (y.revocation = x.revocation ∨ y.revocation = .clear) ∨
    x.filled = true ∧ y.filled = false ∧ y.epoch = x.epoch ∧ y.kind = .process

/-- The number of the capabilities with `r` in their path. -/
def below (c : CState) (r : EntryRef) : Nat :=
  (c.tables.map (·.countP fun x => x.filled && x.path.contains r)).sum

/-- What `c'` has of `c` once entries are deleted and marks cleared: the threads, every entry as
`Left` says, no more capabilities below any reference, and the object of each live capability. -/
structure Pruned (c c' : CState) : Prop where
  threads : ThreadsKept c.objects c'.objects
  entry : ∀ q j, (c.entry? q j = none ∧ c'.entry? q j = none) ∨
    ∃ x y, c.entry? q j = some x ∧ c'.entry? q j = some y ∧ Left x y
  fewer : ∀ r, below c' r ≤ below c r
  object : ∀ y q, c'.live y = true → (c.entryOf y).kind.pool? = some q →
    resolves c.objects (c.entryOf y).object (c.entryOf y).kind = true →
      (c'.objects.slot? q (c.entryOf y).object.slot.toNat).map sg =
        (c.objects.slot? q (c.entryOf y).object.slot.toNat).map sg

private theorem left_refl (x : Entry) : Left x x := .inl ⟨keep_refl x, .inl rfl⟩

private theorem left_filled {x y : Entry} (h : Left x y) (hy : y.filled = true) :
    x.filled = true := by
  rcases h with ⟨h, -⟩ | h
  · exact (Keep.filled h).symm.trans hy
  · exact h.1

private theorem left_trans {x y z : Entry} (h : Left x y) (h' : Left y z) : Left x z := by
  rcases h' with ⟨k, a⟩ | ⟨h1, h2, h3, h4⟩
  · rcases h with ⟨⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩, b⟩ | ⟨b1, b2, b3, b4⟩
    · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := k
      exact .inl ⟨⟨a1.trans b1, a2.trans b2, a3.trans b3, a4.trans b4, a5.trans b5, rfl,
        a7.trans b7, a8.trans b8, a9.trans b9⟩, a.elim (fun a => a ▸ b) .inr⟩
    · exact .inr ⟨b1, (Keep.filled k :).trans b2, k.2.2.1.trans b3, k.2.2.2.1.trans b4⟩
  · exact .inr ⟨left_filled h h1, h2, h3.trans (h.elim (·.1.2.2.1) (·.2.2.1)), h4⟩

/-- A capability that is live after the deletions was live before, with the same fields. -/
theorem Pruned.before (h : Pruned c c') (hy : c'.live y = true) :
    c.live y = true ∧ Keep (c.entryOf y) { c'.entryOf y with
      revocation := (c.entryOf y).revocation } ∧
      ((c'.entryOf y).revocation = (c.entryOf y).revocation ∨
        (c'.entryOf y).revocation = .clear) := by
  obtain ⟨e, he, hf, -, -, ho⟩ := live_cell hy
  obtain ⟨hn, e', he', -, hp, hg⟩ := live_iff.1 hy
  obtain rfl : e = e' := Option.some.inj (he.symm.trans he')
  rw [deref?_eq] at he
  rcases h.entry y.process.toNat y.slot.toNat with ⟨-, h2⟩ | ⟨x, z, h1, h2, hl⟩
  · rw [h2] at he; cases he
  · obtain rfl : z = e := Option.some.inj (h2.symm.trans he)
    have hx : c.entryOf y = x := by rw [entryOf_eq, deref?_eq, h1]; rfl
    rcases hl with ⟨hk, hm⟩ | ⟨-, hz, -⟩
    · rw [hx, ho]
      exact ⟨live_iff.2 ⟨hn, x, by rw [deref?_eq]; exact h1, (Keep.filled hk).symm.trans hf,
        hk.2.2.1.symm.trans hp, hk.2.1.symm.trans hg⟩, hk, hm⟩
    · rw [hz] at hf; cases hf

private theorem pruned_refl (c : CState) : Pruned c c where
  threads := threadsKept_refl _
  entry q j := by
    cases h : c.entry? q j with
    | none => exact .inl ⟨rfl, rfl⟩
    | some x => exact .inr ⟨x, x, rfl, rfl, left_refl x⟩
  fewer _ := Nat.le_refl _
  object _ _ _ _ _ := rfl

private theorem pruned_trans (h : Pruned c c') (h' : Pruned c' u) : Pruned c u where
  threads := h.threads.trans h'.threads
  entry q j := by
    rcases h.entry q j with ⟨h1, h2⟩ | ⟨x, y, h1, h2, hl⟩
    · rcases h'.entry q j with ⟨-, h4⟩ | ⟨_, _, h3, -⟩
      · exact .inl ⟨h1, h4⟩
      · rw [h2] at h3; cases h3
    · rcases h'.entry q j with ⟨h3, -⟩ | ⟨y', z, h3, h4, hl'⟩
      · rw [h2] at h3; cases h3
      · obtain rfl : y = y' := Option.some.inj (h2.symm.trans h3)
        exact .inr ⟨x, z, h1, h4, left_trans hl hl'⟩
  fewer r := Nat.le_trans (h'.fewer r) (h.fewer r)
  object y q hy hk hr := by
    have hy' := (Pruned.before h' hy).1
    have hb := (Pruned.before h hy').2.1
    have hs := h.object y q hy' hk hr
    have ho : (c'.entryOf y).object = (c.entryOf y).object := hb.2.2.2.2.2.2.1
    have hi : (c'.entryOf y).kind = (c.entryOf y).kind := hb.2.2.2.1
    have := h'.object y q hy (by rw [hi]; exact hk)
      (by rw [hi, ho, resolves_at hk h.threads.2.1 hs]; exact hr)
    rw [ho] at this
    exact this.trans hs

/-- Two capabilities of one kind to the slot of one live object are to that object. -/
private theorem object_unique {o : ObjectTable} {a b : ObjectRef} {k : Objects.Kind}
    (ha : resolves o a k = true) (hb : resolves o b k = true)
    (hs : a.slot.toNat = b.slot.toNat) : a = b := by
  obtain ⟨x, hx⟩ := resolves_iff.1 ha
  obtain ⟨z, hz⟩ := resolves_iff.1 hb
  obtain ⟨q, h1, h2, h3, h4⟩ := Krepi.Proofs.Objects.resolve_ok hx
  obtain ⟨q', h1', h2', h3', h4'⟩ := Krepi.Proofs.Objects.resolve_ok hz
  obtain rfl : q = q' := Option.some.inj (h1.symm.trans h1')
  rw [hs, h3'] at h3
  obtain rfl := Option.some.inj h3
  have e1 := UInt32.toNat_inj.1 hs
  have e2 := ((Krepi.Proofs.Objects.liveAt_iff _ _).1 h4).2.symm.trans
    ((Krepi.Proofs.Objects.liveAt_iff _ _).1 h4').2
  have e3 := UInt64.toNat_inj.1 (h2.symm.trans h2')
  cases a; cases b
  cases e1; cases e2; cases e3
  rfl

private theorem kind_unique {a b : Objects.Kind} (ha : a.pool? = some q) (hb : b.pool? = some q) :
    a = b := by
  cases a <;> cases b <;> first | rfl | (cases ha; cases hb) | cases ha

private theorem dropCount_objects {e : Entry} (hi : Capabilities.releasedItem? e.kind = none)
    (h : c.dropCount e = .ok u) : u.objects = c.objects := by
  unfold Krepi.Spec.Capabilities.State.dropCount at h
  split at h
  · cases h; rfl
  · split at h
    · simp only [hi] at h; cases h; rfl
    · cases h; rfl
  · cases h; rfl

/-- A deletion leaves the object of every other live capability in its slot. -/
private theorem remove_object {e : Entry} (h : Closable c) (hA : At c i j e)
    (hu : c.remove i j = .ok u) (hy : c.live y = true) (hne : y ≠ e.ref i j)
    (hk : (c.entryOf y).kind.pool? = some q)
    (hr : resolves c.objects (c.entryOf y).object (c.entryOf y).kind = true) :
    (u.objects.slot? q (c.entryOf y).object.slot.toNat).map sg =
      (c.objects.slot? q (c.entryOf y).object.slot.toNat).map sg := by
  rcases remove_objects hu with ⟨rfl, -⟩ | ⟨e', he', hf, sl, r', hsl, -, t, ht, hc, hd⟩
  · rfl
  obtain rfl : e = e' := Option.some.inj (hA.entry.symm.trans he')
  have hS : SameSlots c.objects t.objects := by rw [ht]; exact sameSlots_setRecord hsl r'
  rcases dropCount_ok hf hd with ⟨rfl, -⟩ | ⟨q', hq, rfl | ⟨item, h1, h2, hn, hl⟩⟩
  · exact hS.2.2 _ _
  · exact hS.2.2 _ _
  obtain ⟨-, -, hR⟩ := release_ok h1 h2 hl
  by_cases hs : q = q' ∧ (c.entryOf y).object.slot.toNat = e.object.slot.toNat
  · obtain ⟨rfl, hs⟩ := hs
    have hcf := (hq _ _).2 ⟨rfl, rfl⟩
    rw [countsFor_sameSlots hS, countsFor_eq] at hcf
    simp only [Bool.and_eq_true, beq_iff_eq] at hcf
    obtain ⟨⟨⟨-, hp⟩, -⟩, hre⟩ := hcf
    have hke : (c.entryOf y).kind = e.kind := kind_unique hk hp
    by_cases hi : Capabilities.releasedItem? e.kind = none
    · rw [dropCount_objects hi hd]
      exact hS.2.2 _ _
    have h2 := revoke_shared_of_two h.holds (x := e.ref i j) hA.live hy (Ne.symm hne)
      (by rw [hA.entryOf]; exact hke)
      (by rw [hA.entryOf]; exact object_unique (hke ▸ hr) hre hs)
    rw [hA.entryOf] at h2
    have h2 := h2 _ hp (Option.isSome_iff_ne_none.2 hi) (resolves_iff.1 hre)
    have h3 : t.countAt q e.object.slot.toNat = c.countAt q e.object.slot.toNat := by
      unfold Krepi.Spec.Capabilities.State.countAt; rw [hc]
    omega
  · exact (hR.other _ _ fun e1 e2 => hs ⟨e1, e2⟩).trans (hS.2.2 _ _)

private theorem left_deleted {x : Entry} (h : x.filled = true) : Left x x.deleted := by
  refine .inr ⟨h, deleted_filled x, deleted_epoch x, ?_⟩; unfold Entry.deleted; split <;> rfl

private theorem below_setEntry {r : EntryRef} {x y : Entry} (hx : c.entry? i j = some x)
    (h : (y.filled && y.path.contains r) = true → (x.filled && x.path.contains r) = true) :
    below (c.setEntry i j y) r ≤ below c r := by
  have := sum_countP_setEntry c (fun x => x.filled && x.path.contains r) hx y
  unfold below
  simp only at this
  split at this <;> split at this <;> first | omega | (rename_i h1 h2; exact absurd (h h2) h1)

private theorem pruned_remove (h : Closable c) (hu : c.remove i j = .ok u) :
    Closable u ∧ Pruned c u := by
  rcases remove_cases hu with ⟨rfl, -⟩ | ⟨e, he, hf, -⟩
  · exact ⟨h, pruned_refl _⟩
  have hA : At c i j e := ⟨h.wf, he, hf⟩
  obtain ⟨v, hv, hc⟩ := h.remove he hf
  obtain rfl : u = v := Except.ok.inj (hu.symm.trans hv)
  obtain ⟨ht, -⟩ := tables_remove hA hu
  refine ⟨hc, (remove_entries hu).1, fun a b => ?_, fun r => ?_, fun y q hy hk hr => ?_⟩
  · rw [entry?_of_tables ht]
    by_cases hs : a = i ∧ b = j
    · obtain ⟨rfl, rfl⟩ := hs
      exact .inr ⟨e, e.deleted, he, entry?_setEntry_self _ (hA.rm_isSome), left_deleted hf⟩
    · rw [delState, entry?_setEntry_ne _ _ (Decidable.not_and_iff_or_not.1 hs)]
      rcases (kept_rmState c i j e).cases a b with h | ⟨x, y, h1, h2, hk⟩
      · exact .inl h
      · refine .inr ⟨x, y, h1, h2, .inl ⟨?_, .inl hk.revocation⟩⟩
        rw [← hk.revocation]; exact hk
  · have := hA.sum_del (Q := fun x => x.filled && x.path.contains r) fun x y hk => by
      rw [hk.filled, hk.path]
    unfold below
    rw [ht]
    simp only [deleted_filled, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at this
    omega
  · rw [live_remove hA hu, Bool.and_eq_true, bne_iff_ne] at hy
    exact remove_object h hA hu hy.1 hy.2 hk hr

private theorem pruned_clear (h : Closable c) (r : EntryRef) :
    Closable (c.update r ({ · with revocation := .clear })) ∧
      Pruned c (c.update r ({ · with revocation := .clear })) := by
  have hR : Removes c (c.update r ({ · with revocation := .clear })) := .clear r (.refl _)
  refine ⟨⟨(Capabilities.TeardownLemmas.clear_facts r h.wf).1, removes_holds hR h.wf h.holds,
    ?_, ?_, ?_⟩, ?_⟩
  any_goals rw [update_objects]
  · exact h.table
  · exact h.covers
  · exact h.known
  by_cases hr : c.live r = true
  · obtain ⟨e, he, hq⟩ := update_of_live ({ · with revocation := .clear }) hr
    rw [deref?_eq] at he
    rw [hq]
    refine ⟨threadsKept_refl _, fun a b => ?_, fun _ => below_setEntry he id,
      fun _ _ _ _ _ => rfl⟩
    by_cases hs : a = r.process.toNat ∧ b = r.slot.toNat
    · obtain ⟨rfl, rfl⟩ := hs
      exact .inr ⟨e, _, he, entry?_setEntry_self _ (by rw [he]; rfl),
        .inl ⟨keep_refl e, .inr rfl⟩⟩
    · rw [entry?_setEntry_ne _ _ (Decidable.not_and_iff_or_not.1 hs)]
      cases hx : c.entry? a b with
      | none => exact .inl ⟨rfl, rfl⟩
      | some x => exact .inr ⟨x, x, rfl, rfl, left_refl x⟩
  · rw [update_of_not_live _ (Bool.eq_false_iff.2 hr)]
    exact pruned_refl _

/-- Deletions that succeed, with marks cleared between them, leave what `Pruned` says and a state
from which more can succeed. -/
theorem pruned_of_removes (hR : Removes c c') : Closable c → Closable c' ∧ Pruned c c' := by
  induction hR with
  | refl s => exact fun h => ⟨h, pruned_refl _⟩
  | remove i j hu _ ih =>
    intro h
    obtain ⟨h1, h2⟩ := pruned_remove h hu
    exact ⟨(ih h1).1, pruned_trans h2 (ih h1).2⟩
  | clear r _ ih =>
    intro h
    obtain ⟨h1, h2⟩ := pruned_clear h r
    exact ⟨(ih h1).1, pruned_trans h2 (ih h1).2⟩

/-- What a process sees of a slot changes as its entry does. -/
theorem Pruned.view (h : Pruned c c') (p : ObjectRef) (i : Nat) :
    Left (c.view p i) (c'.view p i) := by
  unfold Krepi.Spec.Capabilities.State.view
  rcases h.entry p.slot.toNat i with ⟨h1, h2⟩ | ⟨x, y, h1, h2, hl⟩ <;> rw [h1, h2]
  · exact left_refl _
  · simp only [show y.epoch = x.epoch from hl.elim (·.1.2.2.1) (·.2.2.1)]
    split
    · exact hl
    · exact left_refl _

/-- A slot of a process that is not filled stays so. -/
theorem Pruned.unfilled (h : Pruned c c') (hv : (c.view p i).filled = false) :
    (c'.view p i).filled = false :=
  Bool.eq_false_iff.2 fun hf => by rw [left_filled (h.view p i) hf] at hv; cases hv

/-! ## The step of a teardown -/

/-- The invariants of the layers give what the deletions of a teardown take. -/
theorem closable_of_layers (h : s.LayersHold) : Closable s.caps.state := by
  have hT := Krepi.Proofs.Creation.ExactLemmas.tableExact h.1.1.1 h.1.2
  have hw : s.caps.kernel.table.WellFormed := h.2.1.1.1
  have hu := h.2.1.2.2.2.2.2.2.1
  have hz : ∀ rec : Objects.QuotaRecord, Creation.FirstCaps.ordinaryOnly rec = true →
      (rec.get .endpoints).used = (rec.get .endpoints).ordinary.toNat ∧
        (rec.get .notifications).used = (rec.get .notifications).ordinary.toNat := fun rec hr => by
    simp only [Creation.FirstCaps.ordinaryOnly, List.all_cons, Bool.and_eq_true, beq_iff_eq] at hr
    simp [Objects.ItemQuota.used, hr.1, hr.2.1]
  refine ⟨h.1.1.1.1, h.1.1.2.1, hw, fun q item hi => ?_, fun q item _ o ho => ?_⟩
  · have hk := hu _ (Krepi.Proofs.Objects.kernel_mem_domains _)
    have hk' := hz _ hT.1
    refine ⟨?_, fun o x hx => ?_⟩
    · rcases releasedItem_cases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Nat.le_of_eq ((hk .endpoints (by decide)).symm.trans hk'.1)
      · exact Nat.le_of_eq ((hk .notifications (by decide)).symm.trans hk'.2)
    · obtain ⟨q', hq', -, hs, hl⟩ := Krepi.Proofs.Objects.resolve_ok hx
      cases hq'
      have ho := ((Krepi.Proofs.Objects.liveAt_iff _ _).1 hl).1
      have hr := Krepi.Proofs.Objects.processRef_of_resolve hx
      have hd := hu _ ((Krepi.Proofs.Objects.wf_mem_domains hw).2 (.inr ⟨_, x, hs, ho, rfl⟩))
      have hd' := hz _ ((hT.2.2 _ _ hs).2.2.2 ho)
      rcases releasedItem_cases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Nat.le_of_eq (((congrArg (fun r => s.caps.kernel.table.ownedIn .endpoint
          (.process r)) hr.symm).trans (hd .endpoints (by decide)).symm).trans hd'.1)
      · exact Nat.le_of_eq (((congrArg (fun r => s.caps.kernel.table.ownedIn .notification
          (.process r)) hr.symm).trans (hd .notifications (by decide)).symm).trans hd'.2)
  · have hm := h.2.1.2.1 q (Krepi.Proofs.Objects.mem_pool_all q) _ ho
    rcases Krepi.Proofs.Objects.mem_domains_owner hw hm with h | ⟨i, x, hx, hox, he⟩
    · cases h
    · cases he
      exact ⟨x, (Krepi.Proofs.Capabilities.CapReachableLemmas.resolve_ref hw hx hox).1⟩

/-- The two kinds of a step: one of the revocation of the pending target, or the deletions of the
batch when nothing is pending. -/
theorem teardownStep_eq {n : UInt64} (hn : n.toNat < c.slots) :
    c.teardownStep p n = match c.pendingTarget? p n.toNat with
      | some j => (c.revokeStep (refAt p j (c.view p j).generation)).map fun x => (x.1, .next n)
      | none => (c.closeBatch p (c.batch n.toNat)).map fun x => (x.1,
          if n.toNat + 4 < c.slots then .next (UInt64.ofNat (n.toNat + 4)) else .complete) := by
  unfold Krepi.Spec.Capabilities.State.teardownStep
    Krepi.Spec.Capabilities.State.teardownStepKeyed Krepi.Spec.Capabilities.State.revokeStep
  simp only [ite_eq_right (Nat.not_le.2 hn)]
  cases c.pendingTarget? p n.toNat with
  | none => cases c.closeBatch p (c.batch n.toNat) <;> rfl
  | some j =>
    simp only
    cases c.revokeStepKeyed (refAt p j (c.view p j).generation) <;> rfl

/-- The target of a pending revocation: a marked capability of the batch. -/
theorem target_live {n : Nat} (hw : c.WellFormed) (h : c.pendingTarget? p n = some j) :
    (n ≤ j ∧ j < n + 4 ∧ j < c.slots) ∧ (c.view p j).filled = true ∧
      (c.view p j).revocation = .removing ∧
      c.live (refAt p j (c.view p j).generation) = true ∧
      c.entryOf (refAt p j (c.view p j).generation) = c.view p j := by
  have hm := List.mem_range'_1.1 (List.mem_of_find?_eq_some h)
  have hp := List.find?_some h
  simp only [Bool.and_eq_true, beq_iff_eq, Capabilities.REVOKE_BATCH] at hp hm
  have hj : j < c.slots := by omega
  obtain ⟨h1, h2⟩ := Capabilities.TeardownLemmas.view_live hw hj hp.1
  exact ⟨⟨hm.1, by omega, hj⟩, by unfold Entry.filled; rw [hp.1], hp.2, h2,
    by rw [entryOf_eq, h1]; rfl⟩

/-- A step of the teardown of the table of any process from a slot of the table succeeds. -/
theorem teardown_total {n : UInt64} (h : Closable c) (hn : n.toNat < c.slots) :
    ∃ x, c.teardownStep p n = .ok x := by
  rw [teardownStep_eq hn]
  cases ht : c.pendingTarget? p n.toNat with
  | none =>
    obtain ⟨u, ks, -, hu⟩ := closeBatch_deletes h p n.toNat
    exact ⟨_, by simp only [hu]; rfl⟩
  | some j =>
    obtain ⟨u, ks, -, hu, -⟩ := revoke_step h.wf h.holds h.table (target_live h.wf ht).2.2.2.1
      Capabilities.REVOKE_BATCH
    obtain ⟨x, hx⟩ : ∃ x, c.revokeStep (refAt p j (c.view p j).generation) = .ok x := ⟨_, by
      rw [Krepi.Spec.Capabilities.State.revokeStep, revokeStepKeyed_of_removeLeaves hu]; rfl⟩
    exact ⟨_, by simp only [hx]; rfl⟩

private theorem closeBatch_live : ∀ (l : List Nat) {c c' : CState}
    {ks : List Capabilities.Key}, Closable c → c.closeBatch p l = .ok (c', ks) →
      Removes c c' ∧ ∀ y, c'.live y = true ↔ c.live y = true ∧
        ¬(y.process = p.slot ∧ y.epoch = p.generation ∧ y.slot.toNat ∈ l)
  | [], c, c', ks, _, h => by
    cases h
    exact ⟨.refl _, fun y => by simp⟩
  | i :: l, c, c', ks, hc, h => by
    unfold Krepi.Spec.Capabilities.State.closeBatch at h
    split at h
    · rename_i hf
      obtain ⟨hi, he, hr, hs⟩ := teardown_view hc.wf hf
      obtain ⟨u, hu, h⟩ := cap_bind_ok.1 h
      obtain ⟨⟨t, ks'⟩, ht, h⟩ := cap_bind_ok.1 h
      obtain ⟨rfl, -⟩ := Prod.mk.inj (cap_pure_ok.1 h)
      have hA : At c p.slot.toNat i (c.view p i) := ⟨hc.wf, he, hf⟩
      obtain ⟨hR, hl⟩ := closeBatch_live l (pruned_remove hc hu).1 ht
      refine ⟨.remove _ _ hu hR, fun y => ?_⟩
      rw [hl, live_remove hA hu, Bool.and_eq_true, bne_iff_ne, List.mem_cons, and_assoc]
      refine and_congr_right fun hy => ⟨fun ⟨h1, h2⟩ h3 => ?_, fun h => ⟨fun h1 => h ?_, fun h1 =>
        h ⟨h1.1, h1.2.1, .inr h1.2.2⟩⟩⟩
      · rcases h3.2.2 with h4 | h4
        · exact h1 (hA.eq_of_live hy (congrArg UInt32.toNat h3.1) h4)
        · exact h2 ⟨h3.1, h3.2.1, h4⟩
      · rw [h1, hr]
        exact ⟨rfl, rfl, .inl hs⟩
    · rename_i hf
      obtain ⟨hR, hl⟩ := closeBatch_live l hc h
      refine ⟨hR, fun y => ?_⟩
      rw [hl, List.mem_cons]
      refine and_congr_right fun hy => not_congr ⟨fun h => ⟨h.1, h.2.1, .inr h.2.2⟩, fun h => ?_⟩
      refine ⟨h.1, h.2.1, h.2.2.resolve_left fun h1 => hf ?_⟩
      obtain ⟨-, x, hx, hx', hp, -⟩ := live_iff.1 hy
      rw [deref?_eq, h.1, h1] at hx
      have := mt (fun hv => Capabilities.CapPropertiesLemmas.view_filled.1 hv x hx
        (hp.trans h.2.1)) (by rw [hx']; decide)
      exact Bool.not_eq_false _ ▸ this

/-- **The effect of a step of the teardown of a table.** With a target `r` of a pending revocation
it is a step of that: a capability that is not live any more has `r` in its path, and no object is
released. Else exactly the capabilities of the batch are not live any more. -/
theorem teardown_effect {n : UInt64} {v : TeardownResult} (h : Closable c)
    (e : c.teardownStep p n = .ok (c', v)) :
    n.toNat < c.slots ∧ Closable c' ∧ Pruned c c' ∧
      ((∃ j w, c.pendingTarget? p n.toNat = some j ∧ v = .next n ∧
          c.revokeStep (refAt p j (c.view p j).generation) = .ok (c', w) ∧
          SameSlots c.objects c'.objects ∧ ∀ y, c.live y = true → c'.live y = true ∨
            refAt p j (c.view p j).generation ∈ (c.entryOf y).path) ∨
        c.pendingTarget? p n.toNat = none ∧
          v = (if n.toNat + 4 < c.slots then .next (UInt64.ofNat (n.toNat + 4)) else .complete) ∧
          ∀ y, c'.live y = true ↔ c.live y = true ∧ ¬(y.process = p.slot ∧
            y.epoch = p.generation ∧ y.slot.toNat ∈ c.batch n.toNat)) := by
  obtain ⟨hn, -⟩ := Capabilities.TeardownLemmas.teardownStep_ok e
  have hn := Nat.lt_of_not_le hn
  obtain ⟨h1, h2⟩ := pruned_of_removes (Capabilities.TeardownLemmas.teardownStepCall_objects e) h
  refine ⟨hn, h1, h2, ?_⟩
  rw [teardownStep_eq hn] at e
  cases ht : c.pendingTarget? p n.toNat with
  | none =>
    simp only [ht] at e
    cases hb : c.closeBatch p (c.batch n.toNat) with
    | error x => rw [hb] at e; cases e
    | ok x =>
      rw [hb] at e
      cases e
      exact .inr ⟨rfl, rfl, (closeBatch_live _ h hb).2⟩
  | some j =>
    simp only [ht] at e
    cases hb : c.revokeStep (refAt p j (c.view p j).generation) with
    | error x => rw [hb] at e; cases e
    | ok x =>
      rw [hb] at e
      cases e
      obtain ⟨-, hk, -⟩ := Ipc.CapsRevokeLemmas.revokeStep_step ⟨h.wf, h.holds, h.table⟩
        (target_live h.wf ht).2.2.2.1 hb
      refine .inl ⟨j, x.2, rfl, rfl, hb, hk.same, fun y hy => ?_⟩
      by_cases hp : refAt p j (c.view p j).generation ∈ (c.entryOf y).path
      · exact .inr hp
      · exact .inl (hk.live y hy hp)

/-- The slots of the batch are not filled after a step without a pending revocation. -/
theorem batch_unfilled {n : UInt64} {v : TeardownResult}
    (e : c.teardownStep p n = .ok (c', v)) (ht : c.pendingTarget? p n.toNat = none)
    (hi : i ∈ c.batch n.toNat) : (c'.view p i).filled = false :=
  (Capabilities.CapPropertiesLemmas.td_facts e).2.2 ht i hi

/-- The removed entries are the references that are live before and not after. -/
theorem mem_removedEntries (hw : c.WellFormed) :
    y ∈ removedEntries c c' ↔ c.live y = true ∧ c'.live y = false := by
  unfold removedEntries
  simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap, Option.bind_eq_bind,
    Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true,
    Bool.not_eq_true']
  constructor
  · rintro ⟨i, -, j, -, x, hx, ⟨hf, hl⟩, rfl⟩
    exact ⟨(⟨hw, hx, hf⟩ : At c i j x).live, hl⟩
  · rintro ⟨hy, hl⟩
    obtain ⟨x, hx, hf, -, hr, -⟩ := live_cell hy
    rw [deref?_eq] at hx
    obtain ⟨h1, h2⟩ := entry?_lt hw hx
    exact ⟨_, h1, _, h2, x, hx, ⟨hf, (congrArg c'.live hr).trans hl⟩, hr⟩

/-! ## The components above -/

private theorem left_reply {own : Ipc.Homes} {x : Ipc.State} {w : Nat} {a b : Entry}
    (h : Left a b) (ha : x.replyHeldIn own w a = true) : x.replyHeldIn own w b = true := by
  rcases h with ⟨h, -⟩ | ⟨-, -, -, hk⟩
  · exact (Ipc.IpcDeliverLemmas.replyHeld_keep x w h :).trans ha
  · simp [Ipc.State.replyHeldIn, hk]

/-- The IPC view after deletions, with endpoints cleared on which no call and no receive waits. -/
private theorem ipc_pruned {own : Ipc.Homes} {x : Ipc.State} {b : CState} {l : List Ipc.Endpoint}
    (hw : x.WellFormed) (hh : Ipc.HomesLemmas.HoldsFor own x)
    (hK : ThreadsKept x.caps.objects b.objects) (hn : l.length = x.endpoints.length)
    (hl : ∀ k, l.getD k .cleared = x.endpointAt k ∨ l.getD k .cleared = .cleared ∧
      ∀ t, x.InFlight t → (x.waitAt t).source.slot.toNat ≠ k)
    (hc : ∀ q j e, b.entry? q j = some e → ∃ a, x.caps.entry? q j = some a ∧ Left a e) :
    (({ x with caps := b, endpoints := l } : Ipc.State).WellFormed ∧
      Ipc.HomesLemmas.HoldsFor own { x with caps := b, endpoints := l }) ∧
      (Ipc.HomesLemmas.ReceiversLive x →
        Ipc.HomesLemmas.ReceiversLive { x with caps := b, endpoints := l }) ∧
      (x.ServersLive → ({ x with caps := b, endpoints := l } : Ipc.State).ServersLive) := by
  obtain ⟨hcap, href, -, hlive, hcape, -⟩ := Ipc.IpcDeliverLemmas.reads_of_threadsKept (s := x)
    (s' := { x with caps := b, endpoints := l }) hK
  have hq := hh.2.2.1
  have hr := hh.2.2.2.1
  have hcw := hh.2.2.2.2.1
  -- what the queues and the receivers read of an endpoint is unchanged
  have h1 : ∀ k, (l.getD k .cleared).first = (x.endpointAt k).first ∧
      (l.getD k .cleared).last = (x.endpointAt k).last ∧
      (l.getD k .cleared).receiver = (x.endpointAt k).receiver := fun k => by
    rcases hl k with e | ⟨e, hu⟩
    · rw [e]; exact ⟨rfl, rfl, rfl⟩
    rw [e]
    by_cases hk : k < x.table.capacity .endpoint
    · have q := Ipc.QueueLemmas.queueOk_of_linked (hq.1 k hk)
      have hz : x.queue k = [] := List.eq_nil_iff_forall_not_mem.2 fun c hc =>
        hu c (.inl (q.queued c hc).2.1) (beq_iff_eq.1 (q.queued c hc).2.2)
      refine ⟨(q.first.trans (by rw [hz]; rfl)).symm, (q.last.trans (by rw [hz]; rfl)).symm, ?_⟩
      cases hv : (x.endpointAt k).receiver with
      | none => rfl
      | some v =>
        have := hr.1 k hk
        simp only [Ipc.HomesLemmas.receiverWaitsFor, hv, Option.all_some, Bool.and_eq_true,
          beq_iff_eq] at this
        exact absurd (beq_iff_eq.1 this.1.1.1.1.2) (hu v (.inr this.1.1.1.1.1.2))
    · rw [Ipc.IpcStateLemmas.endpointAt_of_le (Nat.le_trans (Nat.le_of_eq hw.2.1)
        (Nat.le_of_not_lt hk))]
      exact ⟨rfl, rfl, rfl⟩
  have h2 : ∀ t, x.InFlight t → l.getD (x.waitAt t).source.slot.toNat .cleared =
      x.endpointAt (x.waitAt t).source.slot.toNat := fun t ht =>
    (hl _).resolve_right fun h => h.2 t ht rfl
  have h3 : ∀ t, (x.replyAt t).call ≠ .none → l.getD (x.waitAt t).source.slot.toNat .cleared =
      x.endpointAt (x.waitAt t).source.slot.toNat := fun t ht =>
    h2 t (.inl ((hcw t (Ipc.IpcStateLemmas.lt_of_call hw ht)).1.1 ht))
  obtain ⟨hw1, ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩, -⟩ :=
    Ipc.ReplyEntryLemmas.replyEntry_withCaps (k := { x.caps with objects := b.objects }) hw hh hK
      fun q j y hy => .inl ⟨y, hy, keep_refl y⟩
  have h4 : ∀ k, (l.getD k .cleared).receiver ≠ none → l.getD k .cleared = x.endpointAt k :=
    fun k hk => (hl k).resolve_right fun h => hk (by rw [h.1]; rfl)
  have h5 : ∀ t, (x.replyAt t).call ≠ .none →
      ({ x with caps := b, endpoints := l } : Ipc.State).serverOf t = x.serverOf t :=
    fun t ht => congrArg (fun e : Ipc.Endpoint => e.bound.slot.toNat) (h3 t ht)
  have hd : ∀ {c : Ipc.CallState}, c = .delivered → c ≠ .none := fun h h' => by
    rw [h] at h'; cases h'
  refine ⟨⟨⟨hw1.1, hn.trans hw1.2.1, hw1.2.2.1, hw1.2.2.2.1, hw1.2.2.2.2.1, hw1.2.2.2.2.2.1,
    fun e he => ?_, hw1.2.2.2.2.2.2.2.1, hw1.2.2.2.2.2.2.2.2⟩,
    a0, a1, ⟨fun k hk => ?_, a2.2⟩, ⟨fun k hk => ?_, fun r hr hk => ⟨(a3.2 r hr hk).1,
      (h1 _).2.2.trans (a3.2 r hr hk).2⟩⟩, a4, a5, fun t ht => ⟨?_, fun h => ?_⟩, fun t ht => ?_,
    fun t ht => ?_, fun w _ e he => ?_⟩, fun hL k hk hv => ?_, fun hL t ht h => ?_⟩
  · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 he
    have hs := Ipc.IpcStateLemmas.shaped_endpointAt hw1 k
    have he : l.getD k .cleared = e := by rw [List.getD_eq_getElem?_getD, hk]; rfl
    unfold Ipc.Endpoint.shaped at hs ⊢
    rw [← he, (h1 k).1, (h1 k).2.1, (h1 k).2.2]
    exact hs
  · refine Eq.trans ?_ (a2.1 k hk)
    unfold Ipc.State.queueLinked Ipc.State.queue
    simp only [Ipc.IpcStateLemmas.queueFrom_congr (s' := { x with caps := b, endpoints := l })
      (s := { x with caps := { x.caps with objects := b.objects } }) fun _ => rfl,
      show ∀ i, ({ x with caps := b, endpoints := l } : Ipc.State).endpointAt i =
        l.getD i .cleared from fun _ => rfl, h1]
    rfl
  · have := a3.1 k hk
    unfold Ipc.HomesLemmas.receiverWaitsFor at this ⊢
    cases hv : (l.getD k .cleared).receiver with
    | none =>
      simp only [show ({ x with caps := b, endpoints := l } : Ipc.State).endpointAt k =
        l.getD k .cleared from rfl, hv, Option.all_none]
    | some v =>
      rw [show ({ x with caps := b, endpoints := l } : Ipc.State).endpointAt k =
        x.endpointAt k from h4 k (by rw [hv]; simp)]
      exact this
  · have := (a6 t ht).1
    revert this
    change (x.replyAt t).serving.all _ = true → (x.replyAt t).serving.all _ = true
    cases (x.replyAt t).serving with
    | none => exact id
    | some d =>
      simp only [Option.all_some, Bool.and_eq_true, beq_iff_eq]
      exact fun h => ⟨h.1, (h5 d (hd h.1)).trans h.2⟩
  · rw [h5 t (hd h)]
    exact (a6 t ht).2 h
  · have := a7 t ht
    revert this
    change (x.ledger.lentAt t).all _ = true → (x.ledger.lentAt t).all _ = true
    cases x.ledger.lentAt t with
    | none => exact id
    | some d =>
      simp only [Option.all_some, Bool.and_eq_true, beq_iff_eq]
      exact fun h => ⟨h.1, (h5 t (hd h.1)).trans h.2⟩
  · refine (Ipc.IpcStateLemmas.walkEnds_congr (fun u => ?_) _ _).trans (a8 t ht)
    unfold Ipc.State.walkStep Ipc.State.edge? Ipc.State.callEndpoint?
    change (if _ then Option.map _ (if (x.replyAt u.slot.toNat).call == Ipc.CallState.none then _
      else _) else _) = if _ then Option.map _ (if (x.replyAt u.slot.toNat).call ==
        Ipc.CallState.none then _ else _) else _
    by_cases hn : (x.replyAt u.slot.toNat).call = .none
    · simp only [hn, beq_self_eq_true, ↓reduceIte]
      rfl
    · simp only [beq_eq_false_iff_ne.2 hn, Bool.false_eq_true, ↓reduceIte, Option.map_some]
      refine ite_congr rfl (fun _ => ?_) fun _ => rfl
      exact congrArg (fun e : Ipc.Endpoint => some e.bound) (h3 _ hn)
  · obtain ⟨j, hj⟩ := Ipc.IpcDeliverLemmas.entry?_of_mem he
    obtain ⟨a, ha, hl⟩ := hc w j e hj
    have hm := Ipc.IpcDeliverLemmas.mem_of_entry? ha
    exact Ipc.IpcDeliverLemmas.replyHeld_mono (s := x)
      (left_reply hl (hh.2.2.2.2.2.2.2.2.2 w hm.1 a hm.2)) href rfl
      fun h => ⟨h, h5 _ (hd h)⟩
  · have e := h4 k hv
    change ({ x with caps := b, endpoints := l } : Ipc.State).liveThread
      (l.getD k .cleared).bound = true
    rw [hlive, e]
    exact hL k (hcape ▸ hk) (e ▸ hv)
  · change ({ x with caps := b, endpoints := l } : Ipc.State).liveThread
      (l.getD (x.waitAt t).source.slot.toNat .cleared).bound = true
    rw [hlive, h3 t (hd h)]
    exact hL t (hcap ▸ ht) h

/-- The waits view after deletions, with notifications cleared on which no thread waits. -/
private theorem waits_pruned {x : Waits.State} {b : CState} {l : List Waits.Notification}
    (hw : x.WellFormed) (hh : x.Holds) (hK : ThreadsKept x.caps.objects b.objects)
    (hn : l.length = x.notifications.length)
    (hl : ∀ k, l.getD k .cleared = x.notificationAt k ∨ l.getD k .cleared = .cleared ∧
      ∀ t, .waiters k ∉ x.queuesOf t ∧ .direct k ∉ x.queuesOf t)
    (hc : ∀ q j e, b.entry? q j = some e → ∃ a, x.caps.entry? q j = some a ∧ Left a e) :
    ({ x with caps := b, notifications := l } : Waits.State).WellFormed ∧
      ({ x with caps := b, notifications := l } : Waits.State).Holds := by
  obtain ⟨hs, hz⟩ := holds_iff.1 hh
  have hq := chained_of_settled hw hs
  have h0 : ∀ q, (∀ t, q ∉ x.queuesOf t) → x.ends q = .none := fun q h => by
    have e := (hq.chain q).ends
    rw [List.eq_nil_iff_forall_not_mem.2 fun t ht => h t (hq.member q t ht)] at e
    exact e
  have hb : SameButWords x { x with notifications := l } :=
    { caps := rfl, bounds := rfl, threads := rfl, deadlines := rfl, notifications := hn
      waiters := fun k => (hl k).elim (fun e => congrArg (·.waiters) e) fun h =>
        (congrArg (·.waiters) h.1).trans (h0 (.waiters k) fun t => (h.2 t).1).symm
      direct := fun k => (hl k).elim (fun e => congrArg (·.direct) e) fun h =>
        (congrArg (·.direct) h.1).trans (h0 (.direct k) fun t => (h.2 t).2).symm }
  have hw1 := hb.wellFormed hw
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := settled_of_words hb hs
  have hcp : ∀ q, b.objects.capacity q = x.caps.objects.capacity q := fun q =>
    congrArg (fun c : Objects.Capacities => c.capacity q) hK.1
  have lt : ∀ q i, i < b.objects.capacity q → i < x.caps.objects.capacity q := fun q i h =>
    hcp q ▸ h
  have hqu : ({ x with caps := b, notifications := l } : Waits.State).queue =
      ({ x with notifications := l } : Waits.State).queue := queue_congr (hcp .thread) rfl rfl
  have hct : ({ x with caps := b, notifications := l } : Waits.State).threadCapacity =
      ({ x with notifications := l } : Waits.State).threadCapacity := hcp .thread
  have hlk : ∀ q, ({ x with caps := b, notifications := l } : Waits.State).linked q =
      ({ x with notifications := l } : Waits.State).linked q := fun q => by
    unfold Waits.State.linked; rw [hqu, hct]; rfl
  have hkm : ∀ t, ({ x with caps := b, notifications := l } : Waits.State).kindMatches t =
      ({ x with notifications := l } : Waits.State).kindMatches t := fun t => by
    have e : ({ x with caps := b, notifications := l } : Waits.State).threadRef t =
        ({ x with notifications := l } : Waits.State).threadRef t := by
      simp only [Waits.State.threadRef, Waits.State.table, ObjectTable.number,
        ObjectTable.numberNat, hK.2.1, hK.2.2]
    have e' : ∀ r, ({ x with caps := b, notifications := l } : Waits.State).resolveThread r =
        ({ x with notifications := l } : Waits.State).resolveThread r := fun r => by
      unfold Waits.State.resolveThread Waits.State.table
      rw [remove_resolve_congr (q := .thread) rfl hK.2.1 (hK.2.2 _)]
    unfold Waits.State.kindMatches
    rw [e, e']
    rfl
  have hnm : ∀ z, x.sourceNamed z = true →
      ({ x with caps := b, notifications := l } : Waits.State).sourceNamed z = true := fun z => by
    unfold Waits.State.sourceNamed
    simp only [deref?_eq]
    cases hb : b.entry? z.entry.process.toNat z.entry.slot.toNat with
    | none => exact fun _ => rfl
    | some e =>
      obtain ⟨a, ha, hL⟩ := hc _ _ e hb
      rw [ha]
      rcases hL with ⟨hk, -⟩ | ⟨-, hf, -⟩
      · simp only [Option.all_some, show e.filled = a.filled from (Keep.filled hk :),
          show e.epoch = a.epoch from hk.2.2.1, show e.generation = a.generation from hk.2.1,
          show e.kind = a.kind from hk.2.2.2.1, show e.object = a.object from hk.2.2.2.2.2.2.1]
        exact id
      · simp [hf]
  refine ⟨⟨?_, hw1.2.1.trans (hcp _).symm, hw1.2.2.1.trans hct.symm, ?_, ?_, ?_⟩,
    holds_iff.2 ⟨⟨⟨fun i hi => (hlk _).trans (h1.1 i (lt _ i hi)), fun t ht q hq => ?_⟩,
      ⟨fun i hi => ⟨(hlk _).trans (h2.1 i (lt _ i hi)).1, ?_⟩, fun t ht => h2.2 t (lt _ t ht)⟩,
      ⟨(hlk _).trans h3.1, ?_, fun t ht => h3.2.2 t (lt _ t ht)⟩, fun t ht i hi => ?_,
      fun t ht => (hkm t).trans (h5 t (lt _ t ht)), fun t ht => h6 t (lt _ t ht),
      fun t ht => h7 t (lt _ t ht)⟩, fun i hi => ?_⟩⟩
  · rw [show ({ x with caps := b, notifications := l } : Waits.State).caps.slots = x.caps.slots
      from congrArg (fun c : Objects.Capacities => c.record.capabilitySlots.toNat) hK.1]
    exact hw.1
  · rw [hct]; exact hw1.2.2.2.1
  · rw [hct]; exact hw1.2.2.2.2.1
  · rw [hct]; exact hw1.2.2.2.2.2
  · rw [show ({ x with caps := b, notifications := l } : Waits.State).table.capacity .notification
      = x.table.capacity .notification from hcp _]
    exact h1.2 t (lt _ t ht) q hq
  · rw [hqu]; exact (h2.1 i (lt _ i hi)).2
  · rw [hqu]; exact h3.2.1
  · have := h4 t (lt _ t ht) i hi
    revert this
    change (x.registrationAt t i).all _ = true → (x.registrationAt t i).all _ = true
    cases x.registrationAt t i with
    | none => exact id
    | some z =>
      simp only [Option.all_some, Bool.and_eq_true]
      exact fun h => ⟨h.1, hnm _ h.2⟩
  · change (l.getD i .cleared).direct.first ≠ none → (l.getD i .cleared).word = 0
    rcases hl i with e | ⟨e, -⟩
    · rw [e]; exact hz i (lt _ i hi)
    · rw [e]; exact fun _ => rfl

private theorem getD_mapIdx {α : Type} (l : List α) (f : Nat → Bool) (a : α) (k : Nat) :
    (l.mapIdx fun i x => if f i then a else x).getD k a = if f k then a else l.getD k a := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_mapIdx]
  cases l[k]? <;> split <;> simp [*]

/-- The endpoints and notifications after a write of the capabilities: those of the released
objects are cleared. -/
theorem putCaps_objects (s : State) (c : Capabilities.Composed) (k : Nat) :
    (s.putCaps c).ipc.endpointAt k =
        (if releasedAt s.table c.kernel.table .endpoint k then .cleared
          else s.ipc.endpointAt k) ∧
      (s.putCaps c).waits.notificationAt k =
        (if releasedAt s.table c.kernel.table .notification k then .cleared
          else s.waits.notificationAt k) :=
  ⟨getD_mapIdx _ _ _ k, getD_mapIdx _ _ _ k⟩

/-- **A write of capabilities from which some are deleted** keeps the components in step, when no
call and no receive waits on a released endpoint and no thread is in a queue of a released
notification. -/
theorem synced_putCaps {c : Capabilities.Composed} (h : Synced s)
    (hw : c.kernel.table.WellFormed) (hR : SameRoles s (s.putCaps c))
    (hc : ∀ q j e, c.state.entry? q j = some e → ∃ a, s.caps.state.entry? q j = some a ∧ Left a e)
    (he : ∀ k, releasedAt s.table c.kernel.table .endpoint k = true →
      ∀ t, s.ipc.InFlight t → (s.ipc.waitAt t).source.slot.toNat ≠ k)
    (hn : ∀ k, releasedAt s.table c.kernel.table .notification k = true →
      ∀ t, .waiters k ∉ s.waits.queuesOf t ∧ .direct k ∉ s.waits.queuesOf t) :
    Synced (s.putCaps c) := by
  have hK : ThreadsKept s.table c.kernel.table :=
    ⟨hR.caps, hR.first, ActsLemmas.SameRoles.threadSlots hR h.table hw⟩
  have hcp : ∀ q, c.kernel.table.capacity q = s.table.capacity q := fun q =>
    congrArg (fun c : Objects.Capacities => c.capacity q) hK.1
  obtain ⟨-, hh, -, hl, -⟩ := FrameLemmas.SameRoles.reads hR
  have hi := ipc_pruned (b := c.state) (l := (s.putCaps c).endpoints) h.calls.1 h.calls.2 hK
    List.length_mapIdx (fun k => by
      have := (putCaps_objects s c k).1
      split at this
      · rename_i hr; exact .inr ⟨this, he k hr⟩
      · exact .inl this) hc
  refine
    { table := hw
      sizes := ⟨h.sizes.1.trans (hcp _).symm, h.sizes.2.1.trans (hcp _).symm,
        List.length_mapIdx.trans (h.sizes.2.2.1.trans (hcp _).symm),
        List.length_mapIdx.trans (h.sizes.2.2.2.trans (hcp _).symm)⟩
      calls := hi.1, live := ⟨hi.2.1 h.live.1, hi.2.2 h.live.2⟩
      waits := waits_pruned (b := c.state) (l := (s.putCaps c).notifications) h.waits.1 h.waits.2
        hK List.length_mapIdx (fun k => by
          have := (putCaps_objects s c k).2
          split at this
          · rename_i hr; exact .inr ⟨this, hn k hr⟩
          · exact .inl this) hc
      aligned := h.aligned
      owned := ?_
      pools := ⟨h.pools.1.trans hK.2.1.symm, h.pools.2.1.trans (hcp _).symm, fun i hi =>
        (h.pools.2.2 i (hcp .thread ▸ hi)).trans (hK.2.2 i).symm⟩
      ledger := h.ledger
      alive := fun t ht => ?_ }
  · have := h.owned
    unfold State.DispatchOwned at this ⊢
    change s.dispatch.all (fun d => Waits.isOk (c.kernel.table.resolve d.owner .thread)) = true
    simp only [show ∀ r, c.kernel.table.resolve r .thread = s.table.resolve r .thread from
      fun r => remove_resolve_congr (q := .thread) rfl hK.2.1 (hK.2.2 _)]
    exact this
  · have := h.alive t ht
    unfold State.schedulable State.alive at this ⊢
    rw [hh, hl]
    exact this

/-- The entries of a pending wait: those of its record, and those of the registrations of a wait
set. -/
theorem mem_waitEntries {x : Waits.State} {t : Nat} : y ∈ x.waitEntries t ↔
    (x.waitAt t).kind ≠ .none ∧ (y ∈ (x.waitAt t).entries ∨ (x.waitAt t).kind = .waitSet ∧
      ∃ i < Waits.WAIT_SET_SOURCES, ∃ r, x.registrationAt t i = some r ∧ r.source.entry = y) := by
  unfold Waits.State.waitEntries
  cases hk : (x.waitAt t).kind <;> simp [hk, Waits.positions]

/-- The capability `y` holds up the wait of thread `t` on the object in slot `k` of pool `q`. -/
def HoldsUp (s : State) (t : Nat) (q : Pool) (k : Nat) (y : EntryRef) : Prop :=
  y ∈ s.waits.waitEntries t ∧ (s.caps.state.entryOf y).kind.pool? = some q ∧
    resolves s.table (s.caps.state.entryOf y).object (s.caps.state.entryOf y).kind = true ∧
    (s.caps.state.entryOf y).object.slot.toNat = k

private theorem holdsUp_of {t : Nat} {n : ObjectRef} {d : Objects.Kind}
    (hy : y ∈ s.waits.waitEntries t) (hd : d.pool? = some q)
    (hr : Waits.isOk (s.table.resolve n d) = true)
    (he : (s.caps.state.deref? y).any (fun x => x.kind == d && x.object == n) = true) :
    HoldsUp s t q n.slot.toNat y := by
  obtain ⟨x, hx, h⟩ := (Option.any_eq_true _ _).1 he
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have e : s.caps.state.entryOf y = x := by rw [entryOf_eq, hx]; rfl
  refine ⟨hy, by rw [e, h.1]; exact hd, ?_, by rw [e, h.2]⟩
  rw [e, h.1, h.2, resolves_iff]
  cases hv : s.table.resolve n d with
  | ok z => exact ⟨z, rfl⟩
  | error z => rw [hv] at hr; cases hr

/-- A thread in a call or a receive, or in a queue of a notification, waits through a capability to
that object. -/
theorem holdsUp_of_wait (h : Synced s) (hp : s.PartsHold) {t : Nat} :
    (s.ipc.InFlight t → ∃ y, HoldsUp s t .endpoint (s.ipc.waitAt t).source.slot.toNat y) ∧
      (.waiters k ∈ s.waits.queuesOf t ∨ .direct k ∈ s.waits.queuesOf t →
        ∃ y, HoldsUp s t .notification k y) := by
  obtain ⟨hc, hv, -, -, he, -⟩ := hp
  constructor
  · intro hf
    have ht := Ipc.IpcStateLemmas.lt_of_kind hc.1 (c := t) (by
      rcases hf with h | h <;> rw [h] <;> decide)
    obtain ⟨h1, -, h3⟩ := hc.2.2.2.2.2.2.2.2.2.2.1 t ht hf
    obtain ⟨y, hy, h3⟩ := (Option.any_eq_true _ _).1 h3
    refine ⟨y, holdsUp_of ?_ rfl h1 h3⟩
    have hk := kind_of_aligned h.aligned t
    have hy := List.mem_of_head? hy
    rw [aligned_all h.aligned t] at hy
    refine mem_waitEntries.2 ⟨fun h0 => ?_, .inl hy⟩
    rw [Ipc.State.InFlight, hk.1.2 h0] at hf
    exact hf.elim nofun nofun
  · intro hq
    have ht : t < s.table.capacity .thread := Nat.lt_of_lt_of_eq
      (Waits.WaitStateLemmas.lt_of_kind (hq.elim Waits.WaitStateLemmas.kind_of_mem_queuesOf
        Waits.WaitStateLemmas.kind_of_mem_queuesOf)) hv.1.2.2.1
    have hq : (s.waits.waitAt t).kind = .notification ∧
        ((s.waits.waitAt t).source.map (·.slot.toNat)).getD 0 = k ∨
        (s.waits.waitAt t).kind = .waitSet ∧ k ∈ s.waits.sourceSlots t :=
      hq.elim Waits.WaitStateLemmas.waiters_mem_queuesOf.1 fun h =>
        .inl (Waits.WaitStateLemmas.direct_mem_queuesOf.1 h)
    rcases hq with ⟨hk, hs⟩ | ⟨hk, hs⟩
    · have hm := hv.2.2.2.2.2.1 t ht
      simp only [Waits.State.kindMatches, hk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
        reduceCtorEq, false_or] at hm
      obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 hm.2.1
      obtain ⟨y, hy⟩ := List.length_eq_one_iff.1 hm.2.2
      have h1 := (he t ht).1 hk n hn y (by rw [hy]; exact List.mem_singleton_self y)
      rw [hn] at hs
      simp only [State.entryHeld, Bool.and_eq_true] at h1
      obtain rfl : n.slot.toNat = k := hs
      exact ⟨y, holdsUp_of (mem_waitEntries.2 ⟨by rw [hk]; decide,
        .inl (by rw [hy]; exact List.mem_singleton_self y)⟩) rfl h1.1.1.1 h1.2⟩
    · obtain ⟨i, r, hi, hr, hn⟩ := Waits.WaitStateLemmas.mem_sourceSlots.1 hs
      obtain ⟨hk', rfl⟩ := Waits.WaitStateLemmas.names_iff.1 hn
      have h1 := (he t ht).2 hk i hi r hr
      simp only [State.entryHeld, Bool.and_eq_true] at h1
      exact ⟨_, holdsUp_of (mem_waitEntries.2 ⟨by rw [hk]; decide, .inr ⟨hk, i, hi, r, hr, rfl⟩⟩)
        (by rw [hk']; rfl) h1.1.1.1 h1.2⟩

/-- An entry of a pending wait is a live capability of the process of the thread, and no marked one
is above it. -/
theorem waitEntry_held (h : Synced s) (hp : s.PartsHold) {t : Nat}
    (hy : y ∈ s.waits.waitEntries t) : s.caps.state.live y = true ∧
      (s.homeAt t).any (fun p => p.slot == y.process && p.generation == y.epoch) = true ∧
      s.caps.state.markedAncestor (s.caps.state.entryOf y).path = false := by
  obtain ⟨hc, hv, -, hm, he, -⟩ := hp
  obtain ⟨hk, hy'⟩ := mem_waitEntries.1 hy
  have ht : t < s.table.capacity .thread :=
    Nat.lt_of_lt_of_eq (Waits.WaitStateLemmas.lt_of_kind hk) hv.1.2.2.1
  have key : s.caps.state.live y = true ∧
      (s.homeAt t).any (fun p => p.slot == y.process && p.generation == y.epoch) = true := by
    have hkm := hv.2.2.2.2.2.1 t ht
    have hi := hc.2.2.2.2.2.2.2.2.2.2.1 t ht
    have ha := kind_of_aligned h.aligned t
    have held : ∀ {d n}, s.entryHeld t y d n = true → s.caps.state.live y = true ∧
        (s.homeAt t).any (fun p => p.slot == y.process && p.generation == y.epoch) = true := by
      intro d n h
      simp only [State.entryHeld, Bool.and_eq_true] at h
      exact ⟨h.1.1.2, h.1.2⟩
    have hen : (s.ipc.waitAt t).entries = (s.waits.waitAt t).entries := by
      rw [aligned_all h.aligned t]; rfl
    rcases hy' with hy' | ⟨hk, i, hi, r, hr, rfl⟩
    · cases hk' : (s.waits.waitAt t).kind with
      | none => exact absurd hk' hk
      | call => exact (hi (.inl (ha.2.1.2 hk'))).2.1 y (by rw [hen]; exact hy')
      | receive => exact (hi (.inr (ha.2.2.2 hk'))).2.1 y (by rw [hen]; exact hy')
      | notification =>
        simp only [Waits.State.kindMatches, hk', Bool.or_eq_true, Bool.and_eq_true] at hkm
        obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 (hkm.resolve_left nofun).2.1
        exact held ((he t ht).1 hk' n hn y hy')
      | waitSet | sleep =>
        simp [Waits.State.kindMatches, hk', List.isEmpty_iff] at hkm
        rw [show (s.waits.waitAt t).entries = [] by
          first | exact hkm.2.1.2 | exact hkm.2.1.1.2] at hy'
        cases hy'
    · exact held ((he t ht).2 hk i hi r hr)
  refine ⟨key.1, key.2, ?_⟩
  have := hm t ht y hy
  obtain ⟨x, hx, -, -, -, ho⟩ := live_cell key.1
  rw [hx] at this
  rw [ho]
  simpa using this

variable {w : Nat} {n : UInt64} {v : TeardownResult}

/-- **An entry of a thread that waits survives the step of the table of a process that is not
alive**: a marked target is above no entry of a wait, and the thread of that process waits for
nothing. -/
theorem teardown_survives (hs : s.Holds) (hp : s.PartsHold) (ho : s.occupied .process w = true)
    (ha : (s.recordAt w).state ≠ .alive)
    (e : s.caps.state.teardownStep (s.processRef w) n = .ok (c', v)) {t : Nat}
    (hy : y ∈ s.waits.waitEntries t) : c'.live y = true := by
  have hS := FrameLemmas.synced_of_holds hs hp
  obtain ⟨hw, -, -, -, -, hr, -, -, -, -, hq, hl⟩ := hs
  obtain ⟨h1, h2, h3⟩ := waitEntry_held hS hp hy
  have hC := closable_of_layers hl
  obtain ⟨-, -, -, ⟨j, x, ht, -, -, -, h⟩ | ⟨-, -, h⟩⟩ := teardown_effect hC e
  · obtain ⟨-, -, hm, hlr, her⟩ := target_live hC.wf ht
    refine (h y h1).resolve_right fun hp => ?_
    refine absurd h3 (Bool.not_eq_false _ ▸ List.any_eq_true.2 ⟨_, hp, ?_⟩)
    obtain ⟨z, hz, -, -, -, hz'⟩ := live_cell hlr
    rw [hlr, hz, Option.any_some, ← hz', her, hm]
    rfl
  · refine (h y).2 ⟨h1, fun ⟨e1, e2, _⟩ => ?_⟩
    obtain ⟨p', hp', h2⟩ := (Option.any_eq_true _ _).1 h2
    simp only [Bool.and_eq_true, beq_iff_eq] at h2
    obtain ⟨hu, hpr, -⟩ := FrameLemmas.home_unique hw hq hp'
    have hpw : p'.slot.toNat = w := by
      rw [h2.1, e1]; exact FrameLemmas.refAt_slot (FrameLemmas.occupied_lt ho)
    rw [hpw] at hpr
    have := hr t hu p' hp' (by
      rw [← hpr, FrameLemmas.alive_processRef hl.2.1.1.1 ho]
      exact beq_eq_false_iff_ne.2 ha)
    simp only [State.removed, Bool.and_eq_true, beq_iff_eq] at this
    exact (mem_waitEntries.1 hy).1 this.1.1.1.1.1.2

/-- Hence no thread waits on an object that the step releases. -/
theorem teardown_releases (hs : s.Holds) (hp : s.PartsHold) (ho : s.occupied .process w = true)
    (ha : (s.recordAt w).state ≠ .alive)
    (e : s.caps.state.teardownStep (s.processRef w) n = .ok (c', v))
    (hr : releasedAt s.table c'.objects q k = true) (t : Nat) : ¬ HoldsUp s t q k y := by
  rintro ⟨h1, h2, h3, rfl⟩
  have hP := (teardown_effect (closable_of_layers hs.2.2.2.2.2.2.2.2.2.2.2) e).2.2.1
  have hm := KernelLemmas.reads_of_mark
    (hP.object y q (teardown_survives hs hp ho ha e h1) h2 h3)
  unfold releasedAt at hr
  rw [show (c'.objects.slot? q _).bind (·.owner?) = (s.table.slot? q _).bind (·.owner?) from
    hm.1] at hr
  cases h : ((s.table.slot? q (s.caps.state.entryOf y).object.slot.toNat).bind (·.owner?)) <;>
    simp [h] at hr

/-- **The step of the table of a process that is not alive keeps the components in step**, before
any fold over threads starts. What `unpauseHolders` takes besides is in `schedulable_of_paused` and
`thread_of_live`. -/
theorem teardown_synced (hs : s.Holds) (hp : s.PartsHold) (ho : s.occupied .process w = true)
    (ha : (s.recordAt w).state ≠ .alive)
    (e : s.caps.state.teardownStep (s.processRef w) n = .ok (c', v)) :
    Synced (s.putCaps (s.caps.after c')) ∧ SameRoles s (s.putCaps (s.caps.after c')) := by
  have hS := FrameLemmas.synced_of_holds hs hp
  have hl := hs.2.2.2.2.2.2.2.2.2.2.2
  have hR := (LayerLemmas.layers_teardown hl (FrameLemmas.live_processRef hS.table ho) e).2.2.roles
    rfl
  obtain ⟨-, hC, hP, -⟩ := teardown_effect (closable_of_layers hl) e
  refine ⟨synced_putCaps hS hC.table hR (fun q j b hb => ?_) (fun k hr t hf hk => ?_)
    fun k hr t => ?_, hR⟩
  · rcases hP.entry q j with ⟨-, h⟩ | ⟨a, b', h1, h2, h3⟩
    · exact absurd (h.symm.trans hb) nofun
    · obtain rfl : b' = b := Option.some.inj (h2.symm.trans hb)
      exact ⟨a, h1, h3⟩
  · obtain ⟨y, hy⟩ := (holdsUp_of_wait hS hp (k := k)).1 hf
    exact teardown_releases hs hp ho ha e hr t (hk ▸ hy)
  · refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨y, hy⟩ := (holdsUp_of_wait hS hp).2 (.inl h)
      exact teardown_releases hs hp ho ha e hr t hy
    · obtain ⟨y, hy⟩ := (holdsUp_of_wait hS hp).2 (.inr h)
      exact teardown_releases hs hp ho ha e hr t hy

/-- A paused thread is not removed, so its process is alive. -/
theorem schedulable_of_paused (hs : s.Holds) {t : Nat} (ho : s.occupied .thread t = true)
    (hp : (s.waits.waitAt t).pause ≠ none) : s.schedulable t = true := by
  obtain ⟨-, -, -, -, -, hr, -, -, -, -, hq, -⟩ := hs
  have ht := FrameLemmas.occupied_lt ho
  have hpt := hq.1 t ht
  cases hh : s.homeAt t with
  | none => simp [State.paired, hh, ho] at hpt
  | some p =>
    by_cases hap : s.alive p = true
    · simp only [State.schedulable, hh, Option.any_some, hap]
    · have hrm := hr t ht p (Option.mem_def.2 hh) (by simpa using hap)
      simp only [State.removed, Bool.and_eq_true, Option.isNone_iff_eq_none] at hrm
      exact absurd hrm.1.1.1.1.2 hp

/-- The process whose table holds a live capability has a thread. -/
theorem thread_of_live (hs : s.Holds) (hy : s.caps.state.live y = true) :
    ∃ t, s.threadOf (s.processRef y.process.toNat) = some t ∧ s.occupied .thread t = true := by
  obtain ⟨hw, -, -, -, -, -, -, -, -, -, hq, hl⟩ := hs
  obtain ⟨x, hx, hv⟩ := Ipc.CapsKeptLemmas.occupied_of_live hl.1.1.2.1.1 hy 0
  have ho : s.occupied .process y.process.toNat = true := by
    have hx : s.table.slot? .process y.process.toNat = some x := hx
    unfold State.occupied State.ownerAt
    rw [hx]
    exact ((Krepi.Proofs.Objects.liveAt_iff _ _).1 hv).1
  obtain ⟨t, h1, -, h3, -⟩ := FrameLemmas.thread_of_process hw hq ho
  exact ⟨t, h1, (FrameLemmas.home_unique hw hq h3).2.2.2.2.1⟩

end Krepi.Proofs.Lifecycle.TeardownLemmas
