module

public import Krepi.Proofs.Lifecycle.TableProjectLemmas
import Krepi.Proofs.Capabilities.CapTableLemmas
import Krepi.Proofs.Capabilities.RemoveHoldsLemmas
import Krepi.Proofs.Capabilities.RemoveLemmas
import Krepi.Proofs.Capabilities.TeardownLemmas
import Krepi.Proofs.Objects.CountLemmas
import Krepi.Proofs.Objects.HoldsLemmas
import Krepi.Proofs.Objects.TableLemmas
import Krepi.Proofs.Objects.WriteSetLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Lifecycle: the steps of a pending revocation on the objects

`table_credits`: a step of phase 5 with a pending revocation is, on the objects component, one
credit of a capability slot for each capability that it removes, in the order of the tables
(`DestroyStepProjects`). The revocation removes them leaf by leaf, but such credits commute.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Lifecycle.TableCreditLemmas

open Krepi.Spec
open Krepi.Spec.Lifecycle
open Krepi.Spec.Capabilities (Composed Entry)
open Krepi.Spec.Objects (Kernel ObjectRef)
open Krepi.SpecProperties.Lifecycle
open Krepi.Proofs.Objects
open Krepi.Proofs.Capabilities.CapReachableLemmas (after_congr after_self count_run)
open Krepi.Proofs.Capabilities.CapTableLemmas (entry?_lt filledIn_eq update_objects)
open Krepi.Proofs.Capabilities.TeardownLemmas (Removes clear_facts teardownStepCall_objects)
open Krepi.Proofs.Lifecycle.KernelLemmas Krepi.Proofs.Lifecycle.TeardownLemmas
open Krepi.Proofs.Lifecycle.TableLemmas Krepi.Proofs.Lifecycle.TableProjectLemmas

variable {s s' : State} {c0 : Composed} {t u : Capabilities.State} {k k' : Kernel} {p r : ObjectRef}

/-- The credit of one capability slot to the process `p`. -/
private def credit (p : ObjectRef) : Objects.Action := .count p .capabilitySlots 1 .credit false

private theorem credit_ok : k.apply (credit p) = some (.ok k') ↔ k.booted = true ∧
    ∃ x r', k.table.resolve p .process = .ok x ∧
      x.record.credit .capabilitySlots 1 .ordinary = .ok r' ∧ k' = Kernel.changeHeld
        { k with table := k.table.setSlot .process p.slot.toNat { x with record := r' } }
        p.slot.toNat (·.sub .capabilitySlots 1) := by
  refine apply_count_ok.trans (and_congr_right fun _ => ⟨fun h => ?_, ?_⟩)
  · obtain ⟨x, r', -, h1, h2, h3, h4, -⟩ := count_ok h
    have hr : k.table.resolve p .process = .ok x := by
      simp [Objects.ObjectTable.resolve, Objects.Kind.pool?, h1, h2, h3]
    exact ⟨x, r', hr, h4, Except.ok.inj (h.symm.trans (count_run (dir := .credit) hr h4))⟩
  · rintro ⟨x, r', h1, h2, rfl⟩; exact count_run (dir := .credit) h1 h2

private theorem credit_swap {k1 k2 : Kernel} (h1 : k.apply (credit p) = some (.ok k1))
    (h2 : k1.apply (credit r) = some (.ok k2)) :
    ∃ k3, k.apply (credit r) = some (.ok k3) ∧ k3.apply (credit p) = some (.ok k2) := by
  obtain ⟨hb, x, rx, x1, x2, rfl⟩ := credit_ok.1 h1
  obtain ⟨-, y, ry, y1, y2, rfl⟩ := credit_ok.1 h2
  by_cases hs : r.slot.toNat = p.slot.toNat
  · have e : p = r := by
      have hy := (resolve_slot rfl y1).1
      rw [hs, Kernel.changeHeld, slot?_setSlot_self _ (by rw [(resolve_slot rfl x1).1]; rfl)] at hy
      refine (processRef_of_resolve x1).symm.trans (Eq.trans ?_ (processRef_of_resolve y1))
      rw [← Option.some.inj hy, hs]
      simp [Objects.ObjectTable.processRef, Objects.ObjectTable.number, Kernel.changeHeld]
    subst e
    exact ⟨_, h1, h2⟩
  have keep : ∀ {a b : ObjectRef} {z}, a.slot.toNat ≠ b.slot.toNat →
      (k.table.setSlot .process b.slot.toNat z).resolve a .process = k.table.resolve a .process :=
    fun h => by simp [Objects.ObjectTable.resolve, Objects.Kind.pool?, slot?_setSlot_ne _ (.inr h)]
  refine ⟨_, credit_ok.2 ⟨hb, y, ry, (keep hs).symm.trans y1, y2, rfl⟩,
    credit_ok.2 ⟨hb, x, rx, (keep (Ne.symm hs)).trans x1, x2, ?_⟩⟩
  simp only [Kernel.changeHeld, Kernel.heldAt, List.getD_eq_getElem?_getD,
    List.getElem?_set_ne hs, List.getElem?_set_ne (Ne.symm hs),
    setSlot_comm _ _ _ (.inr (Ne.symm hs)), List.set_comm _ _ hs]

/-- One credit from a state, or from none. -/
private def then1 (o : Option Kernel) (p : ObjectRef) : Option Kernel :=
  o.bind fun k => kernelAfter k [credit p]

private theorem then1_some {o : Option Kernel} :
    then1 o p = some k' ↔ ∃ k, o = some k ∧ k.apply (credit p) = some (.ok k') := by
  rcases o with _ | k
  · simp [then1]
  · rcases h : k.apply (credit p) with _ | _ | _ <;> simp [then1, kernelAfter, h]

private theorem credits_fold : ∀ (l : List ObjectRef) (o : Option Kernel),
    (o.bind fun k => kernelAfter k (l.map credit)) = l.foldl then1 o
  | [], o => by cases o <;> rfl
  | p :: l, o => by
    rw [List.foldl_cons, ← credits_fold l]
    rcases o with _ | k
    · rfl
    · rcases h : k.apply (credit p) with _ | _ | _ <;> simp [then1, kernelAfter, h]

/-- Credits give the same in every order. -/
private theorem credits_perm {l m : List ObjectRef} (h : l.Perm m) :
    kernelAfter k (l.map credit) = kernelAfter k (m.map credit) := by
  have swap : ∀ {o : Option Kernel} {p r k2}, then1 (then1 o p) r = some k2 →
      then1 (then1 o r) p = some k2 := fun h => by
    obtain ⟨_, h1, h2⟩ := then1_some.1 h
    obtain ⟨_, h0, h1⟩ := then1_some.1 h1
    obtain ⟨_, h3, h4⟩ := credit_swap h1 h2
    exact then1_some.2 ⟨_, then1_some.2 ⟨_, h0, h3⟩, h4⟩
  exact (credits_fold l (some k)).trans ((h.foldl_eq' (fun _ _ _ _ _ => Option.ext fun _ =>
    ⟨swap, swap⟩) _).trans (credits_fold m (some k)).symm)

/-- Deletions that release no object are credits, one for each filled entry that goes. -/
private theorem credits_of_removes (hb : c0.kernel.booted = true) (hR : Removes t u) :
    Good c0 t → (∀ q k, owned t.objects q k = true → owned u.objects q k = true) →
      ∃ l : List Nat, (∀ a, u.filledIn a + l.count a = t.filledIn a) ∧
        kernelAfter (c0.after t).kernel ((l.map (refOf t.objects .process)).map credit) =
          some (c0.after u).kernel := by
  induction hR with
  | refl => exact fun _ _ => ⟨[], fun _ => rfl, rfl⟩
  | @remove t t' u a j h hR ih =>
    intro G hS
    obtain ⟨G', S1, -⟩ := G.removes hb (.remove _ _ h (.refl _))
    obtain ⟨-, S2, -⟩ := G'.removes hb hR
    obtain ⟨l, h1, h2⟩ := ih G' fun q k h => hS q k (sheds_owned S1 h).1
    have hfi := Capabilities.RemoveHoldsLemmas.remove_filledIn G.close.wf h
    rw [sheds_process S1] at h2
    rcases Capabilities.RemoveHoldsLemmas.remove_objects h with ⟨rfl, -⟩ | ⟨e, he, hf, -⟩
    · exact ⟨l, h1, h2⟩
    rcases remove_exact hb G h he hf with ⟨-, ap⟩ | ⟨sk, x, -, hr, hd, -⟩
    · refine ⟨a :: l, fun q => ?_, ?_⟩
      · have g1 := h1 q
        have g2 := hfi q
        simp only [he, Option.any_some, hf, and_true] at g2
        rw [List.count_cons]
        by_cases hq : a = q
        · subst hq; simp at g2 ⊢; omega
        · simp [hq, Ne.symm hq] at g2 ⊢; omega
      · simpa only [List.map_cons, kernelAfter, credit, ap] using h2
    · exact absurd (hd.symm.trans (sheds_owned S2
        (hS _ _ (ref_of_resolve (simple_pool sk) hr).1)).1) Bool.false_ne_true
  | @clear t u r _ ih =>
    intro G hS
    obtain ⟨-, -, g2⟩ := clear_facts r G.close.wf
    have ho := update_objects t r ({ · with revocation := .clear })
    rw [ho, after_congr ho (funext g2)] at ih
    obtain ⟨l, h1, h2⟩ := ih (G.removes hb (.clear r (.refl _))).1 hS
    exact ⟨l, fun a => (h1 a).trans (g2 a), h2⟩

/-- Whether the capability of a slot is gone, as `takenFrom` asks it. -/
private def lost (o o' : Option Entry) : Bool := o.any fun e => o'.any fun e' =>
  e.filled && !(e'.filled && e'.generation == e.generation)

private theorem lost_map (o o' : Option Entry) (P : Nat → ObjectRef) (a : Nat) :
    (o.bind fun e => o'.bind fun e' =>
      if e.filled && !(e'.filled && e'.generation == e.generation) then some (P a) else none) =
        (if lost o o' then some a else none).map P := by
  rcases o with _ | e <;> rcases o' with _ | e' <;> try rfl
  change (if lost (some e) (some e') then some (P a) else none) = _
  cases lost (some e) (some e') <;> rfl

private theorem lost_count : ∀ (l l' : List Entry) (m : Nat), l.length ≤ m →
    (∀ j : Nat, l[j]? = none ∧ l'[j]? = none ∨
      ∃ x y, l[j]? = some x ∧ l'[j]? = some y ∧ Left x y) →
    l'.countP Entry.filled + (List.range m).countP (fun j => lost l[j]? l'[j]?) =
      l.countP Entry.filled
  | [], [], _, _, _ => (Nat.zero_add _).trans (List.countP_eq_zero.2 fun _ _ => by simp [lost])
  | [], _ :: _, _, _, h => by rcases h 0 with ⟨-, h⟩ | ⟨_, _, h, -⟩ <;> cases h
  | _ :: _, [], _, _, h => by rcases h 0 with ⟨h, -⟩ | ⟨_, _, -, h, -⟩ <;> cases h
  | _ :: _, _ :: _, 0, hm, _ => absurd hm (Nat.not_succ_le_zero _)
  | x :: l, y :: l', m + 1, hm, h => by
    have ih := lost_count l l' m (Nat.le_of_succ_le_succ hm) fun j => h (j + 1)
    have key : (if y.filled then 1 else 0) + (if lost (some x) (some y) then 1 else 0) =
        if x.filled then 1 else 0 := by
      obtain ⟨_, _, ⟨⟩, ⟨⟩, hL⟩ := (h 0).resolve_left fun h => by cases h.1
      rcases hL with ⟨K, -⟩ | ⟨g1, g2, -⟩
      · have g1 : y.filled = x.filled := (Capabilities.RemoveLemmas.Keep.filled K :)
        have g2 : y.generation = x.generation := K.2.1
        cases hx : x.filled <;> simp [lost, g1, g2, hx]
      · simp [lost, g1, g2]
    simp only [List.range_succ_eq_map, List.countP_cons, List.countP_map, Function.comp_def,
      Nat.succ_eq_add_one, List.getElem?_cons_succ, List.getElem?_cons_zero]
    omega

private theorem taken_count (f : Nat → Nat → Bool) (a m : Nat) : ∀ l : List Nat, l.Nodup →
    (l.flatMap fun b => (List.range m).filterMap fun j => if f b j then some b else none).count a =
      if a ∈ l then (List.range m).countP (f a) else 0
  | [], _ => rfl
  | b :: l, h => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 h
    rw [List.flatMap_cons, List.count_append, List.count_filterMap, taken_count f a m l h2]
    by_cases hb : b = a
    · subst hb; simp only [h1, List.mem_cons, true_or, ite_true, ite_false, Nat.add_zero]
      exact List.countP_congr fun j _ => by cases f b j <;> simp
    · rw [List.countP_eq_zero.2 fun j _ => by cases f b j <;> simp [hb]]
      simp [Ne.symm hb]

/-- **The steps on the objects of a step of phase 5 with a pending revocation**, in the form of
`DestroyStepProjects`: one credit for each capability of `takenFrom`. -/
theorem table_credits {s s' : State} {i : Nat} {n now : UInt64} (hs : s.Holds)
    (ho : s.occupied .process i = true) (h : s.stepTable i n now = .ok s')
    (hr : (batchAt s i n).any (·.revocation == .removing) = true) :
    kernelAfter s.caps.kernel ((takenFrom s s').map
      (.count · .capabilitySlots 1 .credit false)) = some s'.caps.kernel := by
  have hl := hs.2.2.2.2.2.2.2.2.2.2.2
  have hC := closable_of_layers hl
  obtain ⟨c, v, d, R, rfl⟩ := table_run hs ho h
  have r1 : (d.setProgress i (nextOf v)).caps = s.caps.after c := R.reads.1
  rw [batch_pending hC ho] at hr
  obtain ⟨-, -, P, ⟨_, _, -, -, -, hS, -⟩ | ⟨ht, -⟩⟩ := teardown_effect hC R.step
  case inr => rw [ht] at hr; cases hr
  obtain ⟨l, h1, h2⟩ := credits_of_removes hl.2.2.2.2.1 (teardownStepCall_objects R.step)
    (good_self hl) fun q k h => (congrArg Option.isSome (reads_of_mark (hS.2.2 q k)).1).trans h
  let gone := fun a j => lost (s.caps.state.entry? a j) (c.entry? a j)
  have e : takenFrom s (d.setProgress i (nextOf v)) =
      ((List.range (s.table.capacity .process)).flatMap fun a =>
        (List.range s.caps.state.slots).filterMap fun j =>
          if gone a j then some a else none).map (refOf s.caps.state.objects .process) := by
    rw [takenFrom, r1, List.map_flatMap]
    refine congrArg (fun f => List.flatMap f _) (funext fun a => ?_)
    rw [List.map_filterMap]
    exact congrArg (fun f => List.filterMap f _) (funext fun j => lost_map _ _ _ a)
  rw [e, r1]
  refine (credits_perm (List.Perm.map _ (List.perm_iff_count.2 fun a => ?_))).trans
    ((congrArg (kernelAfter · _) after_self).symm.trans h2)
  have g1 := h1 a
  have g2 := lost_count (s.caps.state.tables.getD a []) (c.tables.getD a []) s.caps.state.slots
    (Nat.le_of_not_lt fun h => Nat.lt_irrefl _
      (entry?_lt hC.wf (p := a) (List.getElem?_eq_getElem h)).2) (P.entry a)
  rw [filledIn_eq, filledIn_eq] at g1
  rw [taken_count gone _ _ _ List.nodup_range]
  change _ + (List.range s.caps.state.slots).countP (gone a) = _ at g2
  split
  · omega
  rename_i ha
  have h0 : s.caps.state.tables.getD a [] = [] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by
      rw [hC.wf.2.1]; exact Nat.le_of_not_lt fun h => ha (List.mem_range.2 h))]; rfl
  rw [h0, List.countP_nil] at g1
  omega

end Krepi.Proofs.Lifecycle.TableCreditLemmas
