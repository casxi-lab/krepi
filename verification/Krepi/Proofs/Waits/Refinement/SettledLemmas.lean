module

public import Krepi.Statements.Waits.Settled
import Krepi.Proofs.Waits.WaitSmallLemmas
import Krepi.Proofs.Waits.Refinement.ShowsLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Waits: the raw records of a state in which the invariants hold

`waiter_settled` reads the record of a thread that waits, and `wait_set_linked` the wait set of an
arbitrary reference. The set of a present thread is that of the state: the links of a registration
name neighbours in a waiter queue, which wait themselves (`neighbour_waits`). Every other set has
no links and registers no notification twice, by the representation alone.
-/

@[expose] public section

open Aeneas Aeneas.Std
open KrepiGen.Waits
open Krepi.Spec.Objects (WriteSet)
open Krepi.Spec.Waits
open Krepi.Statements.Waits
open Krepi.Statements.Waits.Objects (refOf)
open Krepi.Proofs.Waits.WaitStateLemmas Krepi.Proofs.Waits.WaitCoreLemmas
open Krepi.Proofs.Waits.WaitSmallLemmas Krepi.Proofs.Waits.Refinement.SpecLemmas
open Krepi.Proofs.Waits.Refinement.ViewLemmas Krepi.Proofs.Waits.Refinement.ShowsLemmas

namespace Krepi.Proofs.Waits.Refinement.SettledLemmas

variable {w : waits.Waits} {wc : waits.WaitCopies} {t : objects.ObjectTable}
  {ws : objects.WriteSet} {B : WriteSet} {s : State}

/-- The record of a thread that waits is its own, with six result registers and no pause. -/
theorem waiter_settled (h : StateRepr w wc t ws B s) (hs : s.Holds) {i : Nat}
    (hk : (s.waitAt i).kind ≠ .none) :
    refOf (rawWait w wc i).wait.thread = s.threadRef i ∧ (rawWait w wc i).wait.form = .Six ∧
      (rawWait w wc i).wait.pause = none := by
  obtain ⟨hp, hv, -⟩ := (shows_of_repr h).waiting hk
  have hi : i < s.threadCapacity := (lt_of_kind hk).trans_eq h.threads_len
  refine ⟨hp.1, ?_, ?_⟩
  · have hm := hs.2.2.2.2.1 i hi
    simp only [State.kindMatches, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hm
    have hf : formOf (rawWait w wc i).wait.form = (s.waitAt i).kind.form :=
      (congrArg WaitRecord.form hv).trans (hm.resolve_left hk).1.2
    cases hx : (rawWait w wc i).wait.form with
    | Six => rfl
    | Two =>
      rw [hx] at hf
      cases hq : (s.waitAt i).kind <;> rw [hq] at hf hk <;>
        first | exact absurd rfl hk | exact nomatch hf
  · have hn : (s.waitAt i).pause = none :=
      Classical.byContradiction fun hn => hk (hs.2.2.2.2.2.2.2 i hi hn)
    exact Option.map_eq_none_iff.1 ((congrArg WaitRecord.pause hv).trans hn)

/-- A neighbour that a registered notification of a present thread names has a record of its own
slot, and waits on a notification or on its wait set. -/
theorem neighbour_waits (h : StateRepr w wc t ws B s) (hs : s.Holds) {i p : Nat}
    {x : waits.Registered} {j : U32} (hi : i < s.threadCapacity) (hp : p < WAIT_SET_SOURCES)
    (hx : s.registrationAt i p = some (registrationOf x)) (hk : x.source.kind = .Notification)
    (hj : x.links.prev = some j ∨ x.links.next = some j) :
    (rawWait w wc j.val).wait.thread.slot = j ∧
      ((rawWait w wc j.val).wait.kind = .Notification ∨
        (rawWait w wc j.val).wait.kind = .WaitSet) := by
  have hl : (registrationOf x).links.prev = some j.val ∨
      (registrationOf x).links.next = some j.val :=
    hj.imp (congrArg (Option.map UScalar.val)) (congrArg (Option.map UScalar.val))
  have hn : (registrationOf x).source.names (refOf x.source.object).slot.toNat = true :=
    names_iff.2 ⟨congrArg sourceKindOf hk, rfl⟩
  have hw : (s.waitAt i).kind = .waitSet := by
    have hm := hs.2.2.2.1 i hi p hp
    simp only [hx, Option.all_some, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hm
    refine hm.1.elim (fun e => ?_) And.left
    rw [e] at hl; exact hl.elim nofun nofun
  have hq := waiters_mem_queuesOf.2 (.inr ⟨hw, mem_sourceSlots.2 ⟨p, _, hp, hx, hn⟩⟩)
  rw [← links_of_registration hw ((hs.2.2.2.2.2.1 i hi).2 hw) hx hp hn] at hl
  have hu := (neighbour_of_linked (hs.1.1 _ (of_decide_eq_true (hs.1.2 i hi _ hq)))
    h.threads_len hi hq hl).2
  have hu' := kind_of_mem_queuesOf hu
  have hv := congrArg WaitRecord.kind ((shows_of_repr h).waiting hu').2.1
  refine ⟨UScalar.eq_of_val_eq ((shows_of_repr h).own_slot hu'), ?_⟩
  have hc : waitKindOf (rawWait w wc j.val).wait.kind = .notification ∨
      waitKindOf (rawWait w wc j.val).wait.kind = .waitSet :=
    (waiters_mem_queuesOf.1 hu).imp (fun e => hv.trans e.1) fun e => hv.trans e.1
  cases hr : (rawWait w wc j.val).wait.kind <;> rw [hr] at hc <;>
    first | exact .inl rfl | exact .inr rfl | exact hc.elim nofun nofun

/-- The wait set of every reference is linked in the waiter queues. -/
theorem wait_set_linked (h : StateRepr w wc t ws B s) (hs : s.Holds) (r : objects.ObjectRef) :
    WaitSetLinked w wc r := by
  have hS := shows_of_repr h
  by_cases hp : Present s.table .thread r.slot.val r
  · have hi : r.slot.val < s.threadCapacity := present_lt hp
    have hr : ∀ {p x}, heldAt w wc r p = some x →
        s.registrationAt r.slot.val p = some (registrationOf x) :=
      fun hx => (hS.held hp _).symm.trans (congrArg (Option.map registrationOf) hx)
    refine ⟨fun p q x y hx hy _ _ ho => ?_, fun p x j hx => ?_⟩
    · refine nodup_positions.1 (hs.2.2.2.2.2.1 _ hi).1 p (heldIn_some hx).1 q (heldIn_some hy).1
        (refOf x.source.object) (congrArg (Option.map (·.source.object)) (hr hx)) ?_
      rw [ho]; exact congrArg (Option.map (·.source.object)) (hr hy)
    · exact neighbour_waits h hs hi (heldIn_some hx).1 (hr hx)
  · have hg : ∀ {p x}, heldAt w wc r p = some x → Settles (rawSet w wc r.slot.val) ∧
        (rawSet w wc r.slot.val).positions.val[p]?.bind (·.held) = some x := fun {p x} hx => by
      have ht : (rawSet w wc r.slot.val).thread = r := (heldIn_some hx).2
      have he := congrArg refOf ht
      exact ⟨(hS.set r.slot.val).stale fun hn => hp ⟨he.symm.trans hn.1, hn.2⟩,
        (ite_eq_left he).symm.trans hx⟩
    refine ⟨fun p q x y hx hy => (hg hx).1.1 p q x y (hg hx).2 (hg hy).2,
      fun p x j hx _ hj => ?_⟩
    rw [(hg hx).1.2 p x (hg hx).2] at hj
    exact hj.elim nofun nofun

end Krepi.Proofs.Waits.Refinement.SettledLemmas
