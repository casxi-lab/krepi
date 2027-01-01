module

public import Krepi.Proofs.Lifecycle.TableLemmas
public import Krepi.Proofs.Capabilities.CapReachableLemmas
import Krepi.Proofs.Capabilities.CapFrameLemmas
import Krepi.Proofs.Capabilities.CapTableLemmas
import Krepi.Proofs.Capabilities.RemoveHoldsLemmas
import Krepi.Proofs.Capabilities.RemoveLemmas
import Krepi.Proofs.Capabilities.TeardownLemmas
import Krepi.Proofs.Capabilities.Refinement.TeardownSpecLemmas
import Krepi.Proofs.Objects.CountLemmas
import Krepi.Proofs.Objects.HoldsLemmas
import Krepi.Proofs.Objects.QuotaLemmas
import Krepi.Proofs.Objects.TableLemmas
import Krepi.Proofs.Objects.WriteSetLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Lifecycle: the steps of a step of phase 5 on the layers below

- `remove_exact`: one deletion is one step of the objects component, and which.
- `batch_pending`: a step has a pending revocation when one of its 4 slots is marked.
- `table_deletes`: without a pending revocation, a step of phase 5 is on the objects component the
  steps that `DestroyStepProjects` writes for it, one for each capability of its 4 slots.
- `table_projects_ledger`: on the ledger it is the steps that `DestroyStepProjectsLedger` writes,
  with a pending revocation too, and the dispatch after it is that of these steps.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Lifecycle.TableProjectLemmas

open Krepi.Spec
open Krepi.Spec.Lifecycle
open Krepi.Spec.Capabilities (Composed Entry EntryRef releasedItem? releasedSince)
open Krepi.Spec.Objects (Kernel ObjectRef ObjectTable Pool SimpleKind Slot)
open Krepi.SpecProperties.Lifecycle
open Krepi.Proofs.Objects
open Krepi.Proofs.Capabilities.CapFrameLemmas (SameSlots resolves resolves_iff)
open Krepi.Proofs.Capabilities.CapReachableLemmas
open Krepi.Proofs.Capabilities.CapTableLemmas
open Krepi.Proofs.Capabilities.RemoveLemmas (At Keep)
open Krepi.Proofs.Capabilities.TeardownLemmas (Removes)
open Krepi.Proofs.Capabilities.Refinement
open Krepi.Proofs.Lifecycle.FrameLemmas Krepi.Proofs.Lifecycle.KernelLemmas
open Krepi.Proofs.Lifecycle.LedgerLemmas Krepi.Proofs.Lifecycle.TeardownLemmas
open Krepi.Proofs.Lifecycle.TableLemmas

local notation "CState" => Krepi.Spec.Capabilities.State

variable {s s' : State} {c0 : Composed} {c t u : CState} {a i j : Nat} {e : Entry} {q : Pool}
  {n now : UInt64} {o o' : ObjectTable}

/-! ## Slots of the object table -/

/-- Whether slot `k` of pool `q` holds an object. -/
def owned (o : ObjectTable) (q : Pool) (k : Nat) : Bool :=
  ((o.slot? q k).bind (·.owner?)).isSome

/-- The reference of slot `k` of pool `q`. -/
def refOf (o : ObjectTable) (q : Pool) (k : Nat) : ObjectRef :=
  ⟨o.number q, UInt32.ofNat k, ((o.slot? q k).map (·.generation)).getD 0⟩

/-- The same by the pattern of the pool. -/
theorem owned_pat (hw : o.WellFormed) (q : Pool) (k : Nat) :
    owned o q k = ((pat o q)[k]?).getD false := by
  rw [pat_get hw, owned]
  cases o.slot? q k <;> rfl

/-- A slot that holds an object after releases held it before. -/
theorem sheds_owned (S : Sheds o o') {k : Nat} (h : owned o' q k = true) :
    owned o q k = true ∧ refOf o' q k = refOf o q k := by
  rcases S.slot q k with e | ⟨-, -, e, -⟩
  · obtain ⟨h1, h2⟩ := reads_of_mark e
    refine ⟨(congrArg Option.isSome h1).symm.trans h, ?_⟩
    simp only [refOf, ObjectTable.number, ObjectTable.numberNat, S.first, h2]
  · exact absurd ((congrArg Option.isSome e).symm.trans h) Bool.false_ne_true

/-- Releases keep the references of the processes. -/
theorem sheds_process (S : Sheds o o') : refOf o' .process = refOf o .process := by
  funext k
  rcases S.slot .process k with e | ⟨h | h, -⟩
  · simp only [refOf, ObjectTable.number, ObjectTable.numberNat, S.first, (reads_of_mark e).2]
  · cases h
  · cases h

/-- A reference that resolves is that of its slot, which holds an object. -/
theorem ref_of_resolve {r : ObjectRef} {k : Objects.Kind} {x : Slot}
    (hq : k.pool? = some q) (h : o.resolve r k = .ok x) :
    owned o q r.slot.toNat = true ∧ refOf o q r.slot.toNat = r := by
  obtain ⟨q', h1, h2, h3, h4⟩ := resolve_ok h
  obtain rfl := Option.some.inj (hq.symm.trans h1)
  obtain ⟨h5, h6⟩ := (liveAt_iff _ _).1 h4
  refine ⟨by rw [owned, h3]; exact h5, ?_⟩
  simp only [refOf, h3, Option.map_some, Option.getD_some, h6, ObjectTable.number, h2,
    UInt64.ofNat_toNat, UInt32.ofNat_toNat]

/-- The pool of the objects of a kind that a deletion may release. -/
theorem simple_pool (sk : SimpleKind) : sk.kind.pool? = some sk.pool := by cases sk <;> rfl

/-- The slot of a reference that resolves. -/
theorem resolve_slot {r : ObjectRef} {k : Objects.Kind} {x : Slot}
    (hq : k.pool? = some q) (h : o.resolve r k = .ok x) :
    o.slot? q r.slot.toNat = some x ∧ x.liveAt r.generation = true := by
  obtain ⟨q', h1, -, h3, h4⟩ := resolve_ok h
  obtain rfl := Option.some.inj (hq.symm.trans h1)
  exact ⟨h3, h4⟩

/-- The object of a capability that deletions leave keeps its slot. -/
private theorem kept_owned (P : Pruned c t) (hA : At t a j e) (hk : e.kind.pool? = some q)
    (hr : resolves c.objects e.object e.kind = true) :
    owned t.objects q e.object.slot.toNat = true := by
  obtain ⟨-, hK, -⟩ := P.before hA.live
  rw [hA.entryOf] at hK
  have h1 : e.object = _ := hK.object
  have h2 : e.kind = _ := hK.kind
  have h := P.object _ q hA.live (h2 ▸ hk) (by rw [← h1, ← h2]; exact hr)
  rw [← h1] at h
  obtain ⟨x, hx⟩ := resolves_iff.1 hr
  exact (congrArg Option.isSome (reads_of_mark h).1).trans (ref_of_resolve hk hx).1

/-! ## One deletion -/

/-- Deletions can go on from the capabilities `t`, which earlier ones have left of those of `c0`:
the objects component keeps its invariants, and no slot is occupied that was free in `c0`. -/
structure Good (c0 : Composed) (t : CState) : Prop where
  close : Closable t
  wf : (c0.after t).kernel.WellFormed
  holds : (c0.after t).kernel.Holds
  mono : Mono c0.kernel.table t.objects

/-- The capabilities of a state with its layers are good before any deletion. -/
theorem good_self (hs : s.LayersHold) : Good s.caps s.caps.state :=
  ⟨closable_of_layers hs, by rw [after_self]; exact hs.2.1.1, by rw [after_self]; exact hs.2.1.2,
    fun _ _ => id⟩

/-- Deletions and clearings of marks keep `Good`. -/
theorem Good.removes (hb : c0.kernel.booted = true) (G : Good c0 t) (h : Removes t u) :
    Good c0 u ∧ Sheds t.objects u.objects ∧ Pruned t u := by
  have h1 := removes_proj hb h G.close.wf G.wf G.holds G.mono
  obtain ⟨h2, h3⟩ := steps_holds h1 G.wf G.holds
  obtain ⟨h4, P⟩ := pruned_of_removes h G.close
  have S : Sheds t.objects u.objects := objectSteps_sheds h1
  refine ⟨⟨h4, h2, h3, fun q k h => G.mono q k ?_⟩, S, P⟩
  have h5 : owned u.objects q k = true := by rw [owned_pat h4.table, h]; rfl
  have h6 := (sheds_owned S h5).1
  rw [owned_pat G.close.table] at h6
  cases hx : (pat t.objects q)[k]? with
  | none => rw [hx] at h6; cases h6
  | some b => rw [hx] at h6; exact congrArg some h6

private theorem drop_kind {t t' : CState} (h : t.dropCount e = .ok t') :
    t'.objects = t.objects ∨ ∃ (sk : SimpleKind) (x : Slot) (n : Nat), sk.kind = e.kind ∧
      t.objects.resolve e.object sk.kind = .ok x ∧
        (t.setCount sk.pool e.object.slot.toNat n).release sk.pool e.object sk.item = .ok t' := by
  unfold Capabilities.State.dropCount at h
  cases hk : e.kind <;> simp only [hk, Objects.Kind.pool?, releasedItem?] at h <;>
    (try split at h) <;> (try split at h) <;> first
      | exact .inr ⟨.endpoint, _, _, rfl, ‹_›, h⟩
      | exact .inr ⟨.notification, _, _, rfl, ‹_›, h⟩
      | (cases h; exact .inl rfl)

/-- **One deletion is one step of the objects**: the credit of a capability slot to the process of
the table, which leaves every slot its object, or with it the release of the object of the
capability. -/
theorem remove_exact {t t' : CState} (hb : c0.kernel.booted = true) (G : Good c0 t)
    (h : t.remove a j = .ok t') (he : t.entry? a j = some e) (hf : e.filled = true) :
    (∀ q k, owned t'.objects q k = owned t.objects q k) ∧
        (c0.after t).kernel.apply (.count (refOf t.objects .process a) .capabilitySlots 1 .credit
          false) = some (.ok (c0.after t').kernel) ∨
      ∃ (sk : SimpleKind) (x : Slot), sk.kind = e.kind ∧
        t.objects.resolve e.object sk.kind = .ok x ∧
        owned t'.objects sk.pool e.object.slot.toNat = false ∧
        (∀ q k, owned t.objects q k = true → owned t'.objects q k = false →
          q = sk.pool ∧ k = e.object.slot.toNat) ∧
        (c0.after t).kernel.apply (.releaseObject e.object sk .ordinary
          (some (refOf t.objects .process a)) false) = some (.ok (c0.after t').kernel) := by
  have G' := (G.removes hb (.remove _ _ h (.refl _))).1
  have hwt := G.close.table
  have hwt' := G'.close.table
  have hfi := Capabilities.RemoveHoldsLemmas.remove_filledIn G.close.wf h
  rcases Capabilities.RemoveHoldsLemmas.remove_objects h with ⟨-, h0⟩ |
    ⟨e', he', -, sl, r', hsl, hcr, t1, ht1, -, hd⟩
  · rw [he, Option.any_some, hf] at h0; cases h0
  obtain rfl : e = e' := Option.some.inj (he.symm.trans he')
  simp only [he, Option.any_some, hf, and_true] at hfi
  have hown : sl.owner?.isSome = true := by
    have hs := (hwt.2.2.2.1 .process (by decide)).2.2 sl
      (List.mem_of_getElem? (slot?_eq_some_iff.1 hsl).2)
    rcases hs.2.2 with ⟨-, ho⟩ | hz
    · exact ho
    · obtain ⟨h1, -⟩ := credit_ordinary_ok.1 hcr; rw [hz] at h1; exact absurd h1 (by decide)
  obtain ⟨hres, hpd⟩ := resolve_ref hwt hsl hown
  have href : refOf t.objects .process a = t.objects.processRef a sl := by
    simp only [refOf, ObjectTable.processRef, hsl, Option.map_some, Option.getD_some]
  rw [href]
  have hbk : (c0.after t).kernel.booted = true := hb
  have hq : ∀ q, q ≠ a → t'.filledIn q = t.filledIn q := fun q hq => by simpa [hq] using hfi q
  have hP : ∀ _ : a < c0.kernel.held.length,
      (bump c0 t a c0.kernel.held[a]).sub .capabilitySlots 1 =
        bump c0 t' a c0.kernel.held[a] := fun _ => by
    have := hfi a
    simp only [ite_true] at this
    simp only [bump, Objects.Held.sub]; congr 1; omega
  have same : t'.objects = t1.objects → ∀ q, pat t'.objects q = pat t.objects q := fun h q => by
    rw [h, ht1]; exact pat_setSlot (y := { sl with record := r' }) hsl rfl q
  rcases drop_kind hd with ho | ⟨sk, x, m, hk, hx, hrel⟩
  · refine .inl ⟨fun q k => by rw [owned_pat hwt, owned_pat hwt', same ho], ?_⟩
    rw [← after_step (f := (·.sub .capabilitySlots 1)) (rel_congr (same ho)) hq hP, Kernel.apply]
    refine (ite_eq_left_of_eq_true _ _ (eq_true hbk)).trans (congrArg some
      ((count_run (s := (c0.after t).kernel) (dir := .credit) hres hcr).trans ?_))
    rw [hpd, ho, ht1]; rfl
  have hqp : sk.pool ≠ .process := by cases sk <;> decide
  have hpl := simple_pool sk
  have hx' : t.objects.resolve e.object sk.kind = .ok x := by
    rw [← resolve_setSlot t.objects a { sl with record := r' }, ← ht1]; exact hx
  have hu : (t1.setCount sk.pool e.object.slot.toNat m).objects = (c0.after t).kernel.table.setSlot
      .process (t.objects.processRef a sl).slot.toNat { sl with record := r' } := by
    rw [hpd]; exact ht1
  have hrun := releaseObject_run (s := (c0.after t).kernel) hres hcr hx' hu hrel
  rw [hpd] at hrun
  obtain ⟨-, -, hR⟩ := Capabilities.RemoveHoldsLemmas.release_ok hqp (by cases sk <;> decide) hrel
  have hj : (pat t.objects sk.pool)[e.object.slot.toNat]? = some true := by
    rw [pat_get hwt, (resolve_slot hpl hx').1]
    exact congrArg some ((liveAt_iff _ _).1 (resolve_slot hpl hx').2).1
  have hj' : (pat t'.objects sk.pool)[e.object.slot.toNat]? = some false := by
    obtain ⟨-, y, -, hy, hyo, -⟩ := hR.slot
    rw [pat_get hwt', hy]; simp [hyo]
  have ho : ∀ q k, (q = sk.pool → k ≠ e.object.slot.toNat) →
      (pat t'.objects q)[k]? = (pat t.objects q)[k]? := fun q k hn => by
    rw [pat_get hwt', pat_get hwt, own_of_sg (hR.other q k hn), show (t1.setCount sk.pool
      e.object.slot.toNat m).objects = t1.objects from rfl, ht1, slot?_setSlot]
    split
    · rename_i h; obtain ⟨rfl, rfl, -⟩ := h; rw [hsl]; rfl
    · rfl
  have hpq : pat t'.objects sk.pool = (pat t.objects sk.pool).set e.object.slot.toNat false :=
    List.ext_getElem? fun k => by
      by_cases hk : e.object.slot.toNat = k
      · subst hk; rw [hj', List.getElem?_set_self (List.getElem?_eq_some_iff.1 hj).1]
      · rw [List.getElem?_set_ne hk, ho _ _ fun _ => Ne.symm hk]
  have ha : releasedSince c0.kernel.audit c0.kernel.table t'.objects =
      (releasedSince c0.kernel.audit c0.kernel.table t.objects).set sk.pool
        ⟨((releasedSince c0.kernel.audit c0.kernel.table t.objects).get sk.pool).occupied,
          ((releasedSince c0.kernel.audit c0.kernel.table t.objects).get sk.pool).released + 1⟩ :=
    perPool_ext fun q => by
      rw [perPool_get_set]
      split
      · rename_i hq; subst hq
        rw [releasedSince_get, releasedSince_get, rel, rel, hpq, cnt_set (G.mono _ _ hj) hj,
          UInt64.ofNat_add, UInt64.add_assoc]; rfl
      · rename_i hq
        rw [releasedSince_get, releasedSince_get, rel, rel,
          List.ext_getElem? fun k => ho q k fun h => absurd h hq]
  refine .inr ⟨sk, x, hk, hx', by rw [owned_pat hwt', hj']; rfl, fun q k h1 h2 => ?_, ?_⟩
  · refine Decidable.byContradiction fun h => Bool.false_ne_true ?_
    rw [← h2, owned_pat hwt', ho q k fun h3 h4 => h ⟨h3, h4⟩, ← owned_pat hwt, h1]
  · rw [← after_step (f := (·.sub .capabilitySlots 1)) ha hq hP, Kernel.apply]
    exact (ite_eq_left_of_eq_true _ _ (eq_true hbk)).trans (congrArg some hrun)

/-! ## The batch -/

/-- What a deletion of the batch releases, as `deletionStep` asks it of the states around the step:
the object of `e`, which none of `rest` names. -/
private def Gone (s s' : State) (e : Entry) (rest : List Entry) (q : Pool) : Prop :=
  s.refAt q e.object.slot.toNat = e.object ∧ s.occupied q e.object.slot.toNat = true ∧
    s'.occupied q e.object.slot.toNat = false ∧
    ∀ x ∈ rest, x.kind = e.kind → ¬x.object = e.object

private theorem deletionStep_cases (s s' : State) (p : ObjectRef) (e : Entry) (rest : List Entry) :
    (∃ sk : SimpleKind, sk.kind = e.kind ∧ Gone s s' e rest sk.pool ∧
        deletionStep s s' p e rest = .releaseObject e.object sk .ordinary (some p) false) ∨
      (∀ sk : SimpleKind, sk.kind = e.kind → ¬Gone s s' e rest sk.pool) ∧
        deletionStep s s' p e rest = .count p .capabilitySlots 1 .credit false := by
  have key : ∀ q, (s.refAt q e.object.slot.toNat == e.object && s.occupied q e.object.slot.toNat &&
      !s'.occupied q e.object.slot.toNat &&
      !rest.any (fun x => x.kind == e.kind && x.object == e.object)) = true ↔
        Gone s s' e rest q := fun q => by simp [Gone, and_assoc]
  unfold deletionStep
  cases hk : e.kind <;> simp only [hk] at key ⊢
  case endpoint =>
    by_cases h : Gone s s' e rest .endpoint
    · exact .inl ⟨.endpoint, rfl, h, ite_eq_left ((key _).2 h)⟩
    · exact .inr ⟨fun sk h' => (by cases sk <;> cases h'; exact h), ite_eq_right (mt (key _).1 h)⟩
  case notification =>
    by_cases h : Gone s s' e rest .notification
    · exact .inl ⟨.notification, rfl, h, ite_eq_left ((key _).2 h)⟩
    · exact .inr ⟨fun sk h' => (by cases sk <;> cases h'; exact h), ite_eq_right (mt (key _).1 h)⟩
  all_goals exact .inr ⟨fun sk h => (by cases sk <;> cases h), trivial⟩

/-- The filled entries that the process `p` sees in the slots `l`. -/
private def seen (c : CState) (p : ObjectRef) (l : List Nat) : List Entry :=
  l.filterMap fun j => if (c.view p j).filled then some (c.view p j) else none

/-- The process `p` sees in slot `j` a capability of the same kind to the same object, or none. -/
private def Same (c t : CState) (p : ObjectRef) (j : Nat) : Prop :=
  (t.view p j).filled = (c.view p j).filled ∧ (t.view p j).kind = (c.view p j).kind ∧
    (t.view p j).object = (c.view p j).object

private theorem batch_steps (hs : s.LayersHold) {p : ObjectRef}
    (hP : refOf s.caps.state.objects .process p.slot.toNat = p) :
    ∀ (l : List Nat) {t u : CState} {ks : List Capabilities.Key}, s'.table = u.objects → l.Nodup →
      Removes s.caps.state t →
      (∀ j ∈ l, Same s.caps.state t p j) →
      t.closeBatch p l = .ok (u, ks) →
      kernelAfter (s.caps.after t).kernel (deletionSteps s s' p (seen s.caps.state p l)) =
          some (s.caps.after u).kernel ∧ Removes t u ∧
        ∀ (sk : SimpleKind) k, owned t.objects sk.pool k = true →
          owned u.objects sk.pool k = false →
            ∃ x ∈ seen s.caps.state p l, x.kind = sk.kind ∧ x.object = s.refAt sk.pool k
  | [], t, u, _, _, _, _, _, h => by
    cases h
    exact ⟨rfl, .refl _, fun _ _ h h' => absurd (h'.symm.trans h) Bool.false_ne_true⟩
  | j :: l, t, u, _, hu, hn, hR, hE, h => by
    obtain ⟨hj, hn⟩ := List.nodup_cons.1 hn
    have hb := hs.2.2.2.2.1
    obtain ⟨G, S0, P0⟩ := (good_self hs).removes hb hR
    obtain ⟨f1, f2, f3⟩ := hE j List.mem_cons_self
    unfold Capabilities.State.closeBatch at h
    split at h
    · rename_i hf
      obtain ⟨-, he, -⟩ := teardown_view G.close.wf hf
      have hA : At t p.slot.toNat j (t.view p j) := ⟨G.close.wf, he, hf⟩
      obtain ⟨t', ht, h⟩ := cap_bind_ok.1 h
      obtain ⟨⟨u', ks'⟩, hl, h⟩ := cap_bind_ok.1 h
      obtain ⟨h, -⟩ := Prod.mk.inj (cap_pure_ok.1 h)
      subst h
      obtain ⟨G', S1, P1⟩ := G.removes hb (.remove _ _ ht (.refl _))
      have hE' : ∀ m ∈ l, Same s.caps.state t' p m := fun m hm => by
        have K := teardown_keep hA ht fun h => hj (h ▸ hm)
        obtain ⟨g1, g2, g3⟩ := hE m (List.mem_cons_of_mem _ hm)
        exact ⟨K.filled.trans g1, K.kind.trans g2, K.object.trans g3⟩
      obtain ⟨i1, i2, i3⟩ := batch_steps hs hP l hu hn (hR.trans (.remove _ _ ht (.refl _))) hE' hl
      obtain ⟨-, S2, -⟩ := G'.removes hb i2
      have hc := remove_exact hb G ht he hf
      rw [sheds_process S0, hP] at hc
      have hcons : seen s.caps.state p (j :: l) =
          s.caps.state.view p j :: seen s.caps.state p l := by
        rw [seen, List.filterMap_cons, ← f1, ite_eq_left hf]; rfl
      rw [hcons, deletionSteps]
      refine ⟨?_, .remove _ _ ht i2, fun sk k h1 h2 => ?_⟩
      · have step : (s.caps.after t).kernel.apply (deletionStep s s' p (s.caps.state.view p j)
            (seen s.caps.state p l)) = some (.ok (s.caps.after t').kernel) := by
          rcases hc with ⟨hc, ap⟩ | ⟨sk, x, hk, hx, hd, -, ap⟩ <;>
            rcases deletionStep_cases s s' p (s.caps.state.view p j) (seen s.caps.state p l) with
              ⟨sk', hk', ⟨g1, g2, g3, g4⟩, e⟩ | ⟨g, e⟩
          · have hq' : (t.view p j).kind.pool? = some sk'.pool := by
              rw [f2, ← hk']; cases sk' <;> rfl
            have o1 := kept_owned P0 hA hq' (by
              have := named_refAt hs.2.1.1.1 g2
              rw [g1, ← f3, named_eq hq'] at this
              cases hx : s.table.resolve (t.view p j).object (t.view p j).kind with
              | ok x => exact resolves_iff.2 ⟨x, hx⟩
              | error _ => rw [hx] at this; cases this)
            rw [f3] at o1
            obtain ⟨x, hx, h1, h2⟩ := i3 sk' _ ((hc _ _).trans o1)
              ((congrArg (fun o => owned o _ _) hu).symm.trans g3)
            exact absurd (h2.trans g1) (g4 x hx (h1.trans hk'))
          · rw [e]; exact ap
          · obtain rfl : sk' = sk := by
              have := hk'.trans (f2.symm.trans hk.symm)
              cases sk <;> cases sk' <;> first | rfl | cases this
            rw [e, ← f3]; exact ap
          · refine absurd ?_ (g sk (hk.trans f2))
            have hpl := simple_pool sk
            obtain ⟨o1, o2⟩ := ref_of_resolve hpl hx
            obtain ⟨o3, o4⟩ := sheds_owned S0 o1
            rw [f3] at o2 o3 o4 hd
            refine ⟨o4.symm.trans o2, o3, Bool.eq_false_iff.2 fun h => ?_, fun y hy h1 h2 => ?_⟩
            · exact Bool.false_ne_true (hd.symm.trans (sheds_owned S2
                ((congrArg (fun o => owned o _ _) hu).symm.trans h)).1)
            · obtain ⟨m, hm, hy⟩ := List.mem_filterMap.1 hy
              obtain ⟨hv, hy'⟩ := Option.ite_none_right_eq_some.1 hy
              cases hy'
              obtain ⟨k1, k2, k3⟩ := hE' m hm
              have hf' := k1.trans hv
              have k4 := kept_owned P1 ⟨G'.close.wf, (teardown_view G'.close.wf hf').2.1, hf'⟩
                (show (t'.view p m).kind.pool? = some sk.pool by rw [k2, h1, ← f2, ← hk, hpl])
                (resolves_iff.2 ⟨x, by rw [k3, k2, h1, h2, ← f2, ← hk, ← f3]; exact hx⟩)
              rw [k3, h2] at k4
              exact Bool.false_ne_true (hd.symm.trans k4)
        simp only [kernelAfter, step, i1]
      · by_cases h3 : owned t'.objects sk.pool k = true
        · obtain ⟨x, hx, h⟩ := i3 sk k h3 h2
          exact ⟨x, List.mem_cons_of_mem _ hx, h⟩
        rcases hc with ⟨hc, -⟩ | ⟨sk', x, hk, hx, -, hc, -⟩
        · exact absurd ((hc _ _).trans h1) h3
        obtain ⟨hq, rfl⟩ := hc _ _ h1 (Bool.eq_false_iff.2 h3)
        obtain rfl : sk = sk' := by cases sk <;> cases sk' <;> first | rfl | cases hq
        obtain ⟨-, o2⟩ := ref_of_resolve (simple_pool sk) hx
        exact ⟨_, List.mem_cons_self, (hk.trans f2).symm,
          (f3.symm.trans o2.symm).trans (sheds_owned S0 h1).2⟩
    · rename_i hf
      have hnil : seen s.caps.state p (j :: l) = seen s.caps.state p l := by
        rw [seen, List.filterMap_cons, ← f1, ite_eq_right hf]; rfl
      rw [hnil]
      exact batch_steps hs hP l hu hn hR (fun m hm => hE m (List.mem_cons_of_mem _ hm)) h

/-! ## The step -/

private theorem batchAt_eq (hw : s.caps.state.WellFormed) (ho : s.occupied .process i = true) :
    batchAt s i n = seen s.caps.state (s.processRef i) (s.caps.state.batch n.toNat) := by
  have hi : (s.processRef i).slot.toNat = i := refAt_slot (occupied_lt ho)
  have hj : ∀ j, (s.caps.state.entry? i j).filter (fun e =>
      e.filled && e.epoch == s.generationAt .process i) =
      if (s.caps.state.view (s.processRef i) j).filled then
        some (s.caps.state.view (s.processRef i) j) else none := fun j => by
    unfold Capabilities.State.view
    rw [hi]
    cases s.caps.state.entry? i j with
    | none => rfl
    | some e =>
      change Option.filter (fun e : Entry =>
        e.filled && e.epoch == (s.processRef i).generation) _ = _
      by_cases he : e.epoch = (s.processRef i).generation <;>
        simp [Option.filter, he, Entry.cleared, Entry.filled]
  have hr : ∀ b k : Nat, List.range' b 4 =
      List.range' b (min 4 k) ++ List.range' (b + min 4 k) (4 - min 4 k) := fun b k => by
    rw [List.range'_append_1]; congr 1; omega
  rw [batchAt, List.filter_filterMap, seen, funext hj, hr _ (s.caps.state.slots - n.toNat),
    List.filterMap_append]
  refine (congrArg (_ ++ ·) (List.filterMap_eq_nil_iff.2 fun j hj =>
    ite_eq_right fun hf => ?_)).trans (List.append_nil _)
  have h1 := (teardown_view hw hf).1
  have h2 := List.mem_range'_1.1 hj
  omega

/-- A step has a pending revocation exactly when one of its filled slots is marked. -/
theorem batch_pending (hC : Closable s.caps.state) (ho : s.occupied .process i = true) :
    (batchAt s i n).any (·.revocation == .removing) =
      (s.caps.state.pendingTarget? (s.processRef i) n.toNat).isSome := by
  rw [batchAt_eq hC.wf ho, seen, Capabilities.State.pendingTarget?, Bool.eq_iff_iff,
    List.any_eq_true, List.find?_isSome]
  constructor
  · rintro ⟨e, he, hr⟩
    obtain ⟨j, hj, h⟩ := List.mem_filterMap.1 he
    obtain ⟨hf, h⟩ := Option.ite_none_right_eq_some.1 h
    cases h
    have h := (hC.holds.2.2.2.2.2.2.2.2.2.1 _ (mk_mem_cells.2 (teardown_view hC.wf hf).2.1)
      (beq_iff_eq.1 hr)).1
    exact ⟨j, hj, Bool.and_eq_true_iff.2 ⟨beq_iff_eq.2 h, hr⟩⟩
  · rintro ⟨j, hj, h⟩
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    have hf : (s.caps.state.view (s.processRef i) j).filled = true := by
      unfold Entry.filled; rw [beq_iff_eq.1 h1]
    exact ⟨_, List.mem_filterMap.2 ⟨j, hj, ite_eq_left hf⟩, h2⟩

/-- **The steps of phase 5 on the objects without a pending revocation**, in the form of
`DestroyStepProjects`: one for each capability of the 4 slots, in their order. -/
theorem table_deletes (hs : s.Holds) (ho : s.occupied .process i = true)
    (h : s.stepTable i n now = .ok s')
    (hr : (batchAt s i n).any (·.revocation == .removing) = false) :
    kernelAfter s.caps.kernel (deletionSteps s s' (s.processRef i) (batchAt s i n)) =
      some s'.caps.kernel := by
  have hl := hs.2.2.2.2.2.2.2.2.2.2.2
  have hC := closable_of_layers hl
  obtain ⟨c, v, d, R, rfl⟩ := table_run hs ho h
  have r1 : (d.setProgress i (nextOf v)).caps = s.caps.after c := R.reads.1
  rw [batch_pending hC ho, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hr
  have e := R.step
  rw [teardownStep_eq (teardown_effect hC e).1] at e
  simp only [hr] at e
  cases hb : s.caps.state.closeBatch (s.processRef i) (s.caps.state.batch n.toNat) with
  | error _ => rw [hb] at e; cases e
  | ok x =>
    rw [hb] at e
    cases e
    have h := (batch_steps (s' := d.setProgress i _) hl (congrArg (s.refAt .process)
      (refAt_slot (occupied_lt ho))) _ (congrArg (fun c : Composed => c.kernel.table) r1)
      List.nodup_range' (.refl _) (fun _ _ => ⟨rfl, rfl, rfl⟩) hb).1
    rw [after_self] at h
    rw [batchAt_eq hC.wf ho, r1]
    exact h

/-- **The steps of phase 5 on the ledger, and the dispatch after them**, in the form of
`DestroyStepProjectsLedger`: none with a pending revocation, and otherwise `replySteps`. -/
theorem table_projects_ledger (hs : s.Holds) (ho : s.occupied .process i = true)
    (h : s.stepTable i n now = .ok s') :
    let l := if (batchAt s i n).any (·.revocation == .removing) then [] else
      replySteps now (s.putCaps s'.caps)
        (((batchAt s i n).filter (·.kind == .reply)).map fun e => (e.object, e.badge))
    ledgerAfter s.ledger l = some s'.ledger ∧ s'.dispatch = dispatchAfter s s' l now := by
  have hC := closable_of_layers hs.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨c, v, d, R, rfl⟩ := table_run hs ho h
  have e : ((batchAt s i n).filter (·.kind == .reply)).map (fun e => (e.object, e.badge)) =
      s.replies (s.processRef i) n := by
    rw [batchAt_eq hC.wf ho, seen, List.filter_filterMap, List.map_filterMap]
    refine congrArg (fun f => List.filterMap f _) (funext fun j => ?_)
    cases h1 : (s.caps.state.view (s.processRef i) j).filled <;>
      cases h2 : (s.caps.state.view (s.processRef i) j).kind == .reply <;>
        simp [Option.filter, h1, h2]
  have L := R.ledger
  rw [batch_pending hC ho, e, show (d.setProgress i (nextOf v)).caps = s.caps.after c from
    R.reads.1]
  exact ⟨L.steps, L.dispatchAfter⟩

end Krepi.Proofs.Lifecycle.TableProjectLemmas
