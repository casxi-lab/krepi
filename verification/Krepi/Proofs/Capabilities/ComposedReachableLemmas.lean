module

public import Krepi.SpecProperties.Capabilities.Invariants
public import Krepi.SpecProperties.Objects.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Objects.TableLemmas
import Krepi.Proofs.Objects.QuotaLemmas
import Krepi.Proofs.Objects.WriteSetLemmas
import Krepi.Proofs.Objects.ReachableLemmas
import Krepi.Proofs.Capabilities.CapTableLemmas
import Krepi.Proofs.Capabilities.InstallLemmas
import Krepi.Proofs.Capabilities.DeriveLemmas
import Krepi.Proofs.Capabilities.ReserveLemmas
import Krepi.Proofs.Capabilities.CloseLemmas
public import Krepi.Proofs.Capabilities.RemoveHoldsLemmas
import Krepi.Proofs.Capabilities.RevokeLemmas
public import Krepi.Proofs.Capabilities.TeardownLemmas
public import Krepi.Proofs.Capabilities.CommitLemmas
import Krepi.Proofs.Capabilities.ComposedKernelLemmas
import Krepi.Proofs.Capabilities.ComposedEntryLemmas

/-!
# Capabilities: the reachable states of the composed layer

A transaction projects to steps of the objects layer (`entry_projects`): the
filling of an entry is one `count` charge (`charge_proj`), a deletion one
`count` credit or, at the last capability of an endpoint or a notification,
one `releaseObject` with a holder (`remove_proj`), so a sequence of deletions
is a sequence of steps (`removes_proj`). By induction on `Composed.Reachable`,
every reachable state is well-formed, holds the invariants of the composed
layer, and its kernel state those of the objects layer (`reachable_inv`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Capabilities.ComposedReachableLemmas

open Krepi.Spec.Capabilities
open Krepi.Spec.Objects
open Krepi.Proofs.Objects
open Krepi.Proofs.Capabilities.TeardownLemmas (Removes)

/-! ## Audit counters -/

/-- The allocation pattern of the slots of pool `q`. -/
def pat (t : ObjectTable) (q : Pool) : List Bool := (t.pools.get q).slots.map (·.owner?.isSome)

/-- The slots of pool `q` allocated in `T` and not in `t`. -/
def rel (T t : ObjectTable) (q : Pool) : Nat := ((pat T q).zip (pat t q)).countP fun x => x.1 && !x.2

/-- Every slot allocated in `t` is allocated in `T`. -/
def Mono (T t : ObjectTable) : Prop :=
  ∀ (q : Pool) (j : Nat), (pat t q)[j]? = some true → (pat T q)[j]? = some true

theorem releasedSince_get (a : Audit) (T t : ObjectTable) (q : Pool) :
    (releasedSince a T t).get q =
      ⟨(a.get q).occupied, (a.get q).released + UInt64.ofNat (rel T t q)⟩ := by
  have : ∀ A B : List Slot, ((A.zip B).filter fun (x, y) => x.owner?.isSome && y.owner?.isNone).length =
      ((A.map (·.owner?.isSome)).zip (B.map (·.owner?.isSome))).countP fun x => x.1 && !x.2 := by
    intro A B
    rw [List.zip_map, List.countP_map, List.countP_eq_length_filter]
    simp [Function.comp_def, Option.not_isSome]
  cases q <;> simp [releasedSince, Pool.all, PerPool.get, PerPool.set, rel, pat, this]

theorem cnt_set : ∀ {A B : List Bool} {j : Nat}, A[j]? = some true → B[j]? = some true →
    (A.zip (B.set j false)).countP (fun x => x.1 && !x.2) =
      (A.zip B).countP (fun x => x.1 && !x.2) + 1
  | a :: A, b :: B, 0, ha, hb => by simp_all
  | a :: A, b :: B, j + 1, ha, hb => by
    simp only [List.set_cons_succ, List.zip_cons_cons, List.countP_cons]
    simp only [List.getElem?_cons_succ] at ha hb
    rw [cnt_set ha hb]; omega
  | [], _, _, ha, _ => by simp at ha
  | _ :: _, [], _, _, hb => by simp at hb

theorem pat_get {t : ObjectTable} (hw : t.WellFormed) (q : Pool) (j : Nat) :
    (pat t q)[j]? = (t.slot? q j).map (·.owner?.isSome) := by
  have hl := (hw.2.2.2.1 q (by cases q <;> decide)).1
  unfold pat ObjectTable.slot?
  rw [List.getElem?_map]
  split
  · rfl
  · rw [List.getElem?_eq_none (by omega)]

theorem pat_setSlot {t : ObjectTable} {P : Nat} {x y : Slot} (hx : t.slot? .process P = some x)
    (hy : y.owner? = x.owner?) (q : Pool) : pat (t.setSlot .process P y) q = pat t q := by
  unfold pat; rw [slots_setSlot]
  split
  · rename_i h; obtain ⟨rfl, -⟩ := h
    have h1 := (slot?_eq_some_iff.1 hx).2
    rw [List.map_set, hy]
    apply List.ext_getElem?; intro j
    rw [List.getElem?_set]
    split
    · rename_i hj; subst hj
      obtain ⟨hlt, hP⟩ := List.getElem?_eq_some_iff.1 h1
      simp [hlt, hP]
    · rfl
  · rfl

theorem released_self (c : Composed) :
    releasedSince c.kernel.audit c.kernel.table c.state.objects = c.kernel.audit := by
  have h0 : ∀ l : List Bool, (l.zip l).countP (fun x => x.1 && !x.2) = 0 := by
    intro l; induction l <;> simp_all
  exact perPool_ext fun q => by rw [releasedSince_get]; simp [rel, h0, Composed.state]

theorem after_self {c : Composed} : (c.after c.state).kernel = c.kernel := by
  have ha := released_self c
  have hl : c.kernel.held.mapIdx (fun p h =>
      { h with capabilitySlots := h.capabilitySlots + c.state.filledIn p - c.state.filledIn p }) =
      c.kernel.held := List.ext_getElem (by simp) fun i _ _ => by simp
  simp only [Composed.after, ha, hl]
  rfl

theorem after_congr {c : Composed} {t t' : State} (ho : t'.objects = t.objects)
    (hf : t'.filledIn = t.filledIn) : (c.after t').kernel = (c.after t).kernel := by
  simp only [Composed.after, ho, hf]

theorem mapIdx_set {l : List Held} {g g' : Nat → Held → Held} {P : Nat} (f : Held → Held)
    (hg : ∀ p h, p ≠ P → g' p h = g p h) (hP : ∀ h : P < l.length, f (g P l[P]) = g' P l[P]) :
    (l.mapIdx g).set P (f ((l.mapIdx g).getD P Held.zero)) = l.mapIdx g' := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_set, List.getElem_mapIdx]
  split
  · rename_i hi; subst hi
    simp only [List.length_set, List.length_mapIdx] at h1
    rw [List.getD_eq_getElem?_getD, List.getElem?_mapIdx, List.getElem?_eq_getElem h1]
    exact hP h1
  · exact (hg _ _ (Ne.symm (by assumption))).symm

/-- The abstract counts of a process slot after `t`, relative to `c` (`Composed.after`). -/
def bump (c : Composed) (t : State) (p : Nat) (h : Held) : Held :=
  { h with capabilitySlots := h.capabilitySlots + t.filledIn p - c.state.filledIn p }

/-- The kernel state after a step that changes the table, the audit counters and the abstract
count of one process slot. -/
theorem after_step {c : Composed} {t t' : State} {P : Nat} {f : Held → Held} {a : Audit}
    (ha : releasedSince c.kernel.audit c.kernel.table t'.objects = a)
    (hf : ∀ q, q ≠ P → t'.filledIn q = t.filledIn q)
    (hP : ∀ h : P < c.kernel.held.length,
      f (bump c t P c.kernel.held[P]) = bump c t' P c.kernel.held[P]) :
    ({ (c.after t).kernel with table := t'.objects, audit := a } : Kernel).changeHeld P f =
      (c.after t').kernel := by
  simp only [Kernel.changeHeld, Kernel.heldAt, Composed.after, ha]
  congr 1
  exact mapIdx_set f (fun p h hp => by rw [hf p hp]) hP

theorem rel_congr {a : Audit} {T t t' : ObjectTable} (hp : ∀ q, pat t' q = pat t q) :
    releasedSince a T t' = releasedSince a T t :=
  perPool_ext fun q => by rw [releasedSince_get, releasedSince_get, rel, rel, hp]

/-! ## Steps of the objects layer -/

theorem count_run {s : Kernel} {d : ObjectRef} {x : Slot} {dir : Direction} {r' : QuotaRecord}
    (hd : s.table.resolve d .process = .ok x)
    (hr : (match dir with
        | .charge => x.record.charge .capabilitySlots 1 .ordinary
        | .credit => x.record.credit .capabilitySlots 1 .ordinary) = .ok r') :
    s.count d .capabilitySlots 1 dir false = .ok ((match dir with
        | .charge => fun (s₁ : Kernel) => s₁.changeHeld d.slot.toNat (·.add .capabilitySlots 1)
        | .credit => fun (s₁ : Kernel) => s₁.changeHeld d.slot.toNat (·.sub .capabilitySlots 1))
        { s with table := s.table.setSlot .process d.slot.toNat { x with record := r' } }) := by
  obtain ⟨p, hp, -, hsl, hl⟩ := resolve_ok hd
  simp only [Kind.pool?, Option.some.injEq] at hp; subst hp
  have ho := ((liveAt_iff _ _).1 hl).1
  have hn : x.owner? ≠ none := by simpa [Option.isSome_iff_ne_none] using ho
  have hn' : ({ state := x.state, generation := x.generation, record := r' } : Slot).owner? ≠ none :=
    hn
  have hf : x.isFree = false := by revert ho; unfold Slot.isFree Slot.owner?; cases x.state <;> simp
  cases dir <;>
  simp [Kernel.count, hd, WriteSet.stageAll, WriteSet.stage, WriteSet.empty, WriteSet.keys,
    ObjectTable.item, hsl, W, WriteSet.withRecord, WriteSet.record?, WriteSet.find?, hr,
    WriteSet.setRecord, WriteSet.update, Kernel.commitWith, WriteSet.commit, ObjectTable.writeBack,
    Audit.count, hf, hn', bind, Except.bind, pure, Except.pure, CountedItem.item] at hr ⊢

theorem credit_comm {r r₁ r₂ : QuotaRecord} {i j : Item} (hij : i ≠ j)
    (h₁ : r.credit i 1 .ordinary = .ok r₁) (h₂ : r₁.credit j 1 .ordinary = .ok r₂) :
    ∃ r₃, r.credit j 1 .ordinary = .ok r₃ ∧ r₃.credit i 1 .ordinary = .ok r₂ := by
  obtain ⟨c₁, rfl⟩ := credit_ordinary_ok.1 h₁
  obtain ⟨c₂, rfl⟩ := credit_ordinary_ok.1 h₂
  rw [quota_get_set_ne _ _ (Ne.symm hij)] at c₂ ⊢
  refine ⟨_, credit_ordinary_ok.2 ⟨c₂, rfl⟩, credit_ordinary_ok.2 ⟨?_, ?_⟩⟩
  · rw [quota_get_set_ne _ _ hij]; exact c₁
  · rw [quota_get_set_ne _ _ hij]
    cases i <;> cases j <;> first | exact absurd rfl hij | rfl
/-- `releaseObject` with a holder on the table before the deletion. -/
theorem releaseObject_run {s : Kernel} {d r : ObjectRef} {sk : SimpleKind} {xP x : Slot}
    {rP : QuotaRecord} {u u' : State}
    (hd : s.table.resolve d .process = .ok xP)
    (hcP : xP.record.credit .capabilitySlots 1 .ordinary = .ok rP)
    (hx : s.table.resolve r sk.kind = .ok x)
    (hu : u.objects = s.table.setSlot .process d.slot.toNat { xP with record := rP })
    (hrel : u.release sk.pool r sk.item = .ok u') :
    s.releaseObject r sk .ordinary (some d) false = .ok (Kernel.changeHeld
      { s with
        table := u'.objects
        audit := s.audit.set sk.pool ⟨(s.audit.get sk.pool).occupied, (s.audit.get sk.pool).released + 1⟩ }
      d.slot.toNat (·.sub .capabilitySlots 1)) := by
  obtain ⟨p, hp, -, hsl, hl⟩ := resolve_ok hd
  simp only [Kind.pool?, Option.some.injEq] at hp; subst hp
  obtain ⟨q, hq, hqn, hsq, hlq⟩ := resolve_ok hx
  have hqk : sk.kind.pool? = some sk.pool := by cases sk <;> rfl
  rw [hqk, Option.some.injEq] at hq; subst hq
  have hqp : sk.pool ≠ .process := by cases sk <;> decide
  unfold State.release at hrel
  rw [hu, slot?_setSlot_ne _ (Or.inl hqp), hsq, counts_setSlot] at hrel
  simp only at hrel
  split at hrel
  · cases hrel
  rename_i x' c' hrc
  obtain ⟨-, -, -, hcase⟩ := releaseCopy_ok hrc
  have hx'o : x'.owner? = none := by rcases hcase with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> rfl
  have hown := ((liveAt_iff _ _).1 hlq).1
  have hxn : x.owner? ≠ none := by simpa [Option.isSome_iff_ne_none] using hown
  have hxf : x.isFree = false := by revert hown; unfold Slot.isFree Slot.owner?; cases x.state <;> simp
  have hPo := ((liveAt_iff _ _).1 hl).1
  have hPn0 : xP.owner? ≠ none := by simpa [Option.isSome_iff_ne_none] using hPo
  have hPn : ({ state := xP.state, generation := xP.generation, record := rP } : Slot).owner? ≠ none :=
    hPn0
  have hpq : Pool.process ≠ sk.pool := Ne.symm hqp
  have hPf : xP.isFree = false := by revert hPo; unfold Slot.isFree Slot.owner?; cases xP.state <;> simp
  have hcap : r.slot.toNat < s.table.capacity sk.pool := by
    unfold ObjectTable.slot? at hsq; split at hsq <;> simp_all
  have hcap' : ¬ s.table.capacity sk.pool ≤ r.slot.toNat := Nat.not_le.mpr hcap
  split at hrel
  · rename_i hxo
    split at hrel
    · rename_i k' hk'
      cases hrel
      simp only [setCounts_kernel, setSlot_kernel] at hk'
      rw [setSlot_comm _ _ _ (Or.inl hpq), setSlot_setCounts_comm, setSlot_setKernel_comm]
      simp [Kernel.releaseObject, hx, hxo, ObjectTable.recordKey, hd, WriteSet.stageAll, WriteSet.stage,
        WriteSet.empty, WriteSet.keys, ObjectTable.item, hsl, hsq, W, ObjectTable.release, hqk, hqn,
        WriteSet.slot?, WriteSet.counts?, WriteSet.find?, hrc, WriteSet.withRecord, WriteSet.record?, hk',
        WriteSet.setRecord, WriteSet.update, hcP, Kernel.commitWith, WriteSet.commit, ObjectTable.writeBack,
        Audit.count, hxf, hx'o, hPf, hPn, bind, Except.bind, pure, Except.pure, hqp, hpq, hcap']
    · cases hrel
  · rename_i po hxo
    split at hrel
    · rename_i z hz
      unfold State.withRecord at hrel
      split at hrel
      · rename_i y hy
        split at hrel
        · rename_i cr hcr
          cases hrel
          simp only at hy hcr ⊢
          obtain ⟨_, hzp, hzn, hzs, hzl⟩ := resolve_ok hz
          simp only [Kind.pool?, Option.some.injEq] at hzp; subst hzp
          rw [hzs, Option.some.injEq] at hy; subst hy
          simp only [numberNat_setCounts, numberNat_setSlot] at hzn
          rw [slot?_setCounts, slot?_setSlot_ne _ (Or.inl hpq)] at hzs
          rw [setSlot_comm _ _ _ (Or.inl hpq), setSlot_setCounts_comm]
          have hzo := ((liveAt_iff _ _).1 hzl).1
          have hzf : z.isFree = false := by revert hzo; unfold Slot.isFree Slot.owner?; cases z.state <;> simp
          have hzn' : ({ state := z.state, generation := z.generation, record := cr } : Slot).owner? ≠ none := by
            simpa [Slot.owner?, Option.isSome_iff_ne_none] using hzo
          by_cases hpo : po.slot.toNat = d.slot.toNat
          · rw [hpo, slot?_setSlot_self _ (by rw [hsl]; rfl), Option.some.injEq] at hzs; subst hzs
            have hz0 : s.table.resolve po .process = .ok xP := by
              simp [ObjectTable.resolve, Kind.pool?, hzn, hpo, hsl]; exact hzl
            obtain ⟨r₃, h₃, h₄⟩ := credit_comm (by cases sk <;> decide) hcP hcr
            rw [hpo, setSlot_setSlot]
            simp [Kernel.releaseObject, hx, hxo, ObjectTable.recordKey, hd, WriteSet.stageAll, WriteSet.stage,
              WriteSet.empty, WriteSet.keys, ObjectTable.item, hsl, hsq, W, ObjectTable.release, hqk, hqn,
              WriteSet.slot?, WriteSet.counts?, WriteSet.find?, hrc, WriteSet.withRecord, WriteSet.record?,
              WriteSet.setRecord, WriteSet.update, Kernel.commitWith, WriteSet.commit, ObjectTable.writeBack,
              Audit.count, hxf, hx'o, hPf, bind, Except.bind, pure, Except.pure, hqp, hpq, hcap', hz0,
              hpo, h₃, h₄, hzn']
          · rw [slot?_setSlot_ne _ (Or.inr hpo)] at hzs
            have hz0 : s.table.resolve po .process = .ok z := by
              simp [ObjectTable.resolve, Kind.pool?, hzn, hzs, hzl]
            rw [setSlot_comm _ _ _ (Or.inr (Ne.symm hpo))]
            simp [Kernel.releaseObject, hx, hxo, ObjectTable.recordKey, hd, WriteSet.stageAll, WriteSet.stage,
              WriteSet.empty, WriteSet.keys, ObjectTable.item, hsl, hsq, W, ObjectTable.release, hqk, hqn,
              WriteSet.slot?, WriteSet.counts?, WriteSet.find?, hrc, WriteSet.withRecord, WriteSet.record?,
              WriteSet.setRecord, WriteSet.update, hcP, Kernel.commitWith, WriteSet.commit, ObjectTable.writeBack,
              Audit.count, hxf, hx'o, hPf, hPn, bind, Except.bind, pure, Except.pure, hqp, hpq, hcap', hz0, hzs,
              hcr, hpo, Ne.symm hpo, hzf, hzn']
        · cases hrel
      · cases hrel
    · cases hrel
  · cases hrel

/-! ## Deletions and charges as steps -/

theorem dropCount_cases {t t' : State} {e : Entry} (h : t.dropCount e = .ok t') :
    t'.objects = t.objects ∨ ∃ (sk : SimpleKind) (x : Slot) (n : Nat),
      t.objects.resolve e.object sk.kind = .ok x ∧
        (t.setCount sk.pool e.object.slot.toNat n).release sk.pool e.object sk.item = .ok t' := by
  unfold State.dropCount at h
  split at h
  · cases h; exact Or.inl rfl
  · rename_i q hpq _
    split at h
    · rename_i x hx
      simp only at h
      split at h
      · rename_i item hit
        split at h
        · right
          cases hk : e.kind <;> simp only [hk, releasedItem?, reduceCtorEq] at hit <;>
            simp only [hk, Kind.pool?, Option.some.injEq] at hpq <;> subst hpq <;>
            simp only [Option.some.injEq] at hit <;> subst hit <;> rw [hk] at hx
          · exact ⟨.endpoint, x, _, hx, h⟩
          · exact ⟨.notification, x, _, hx, h⟩
        · cases h; exact Or.inl rfl
      · cases h; exact Or.inl rfl
    · cases h; exact Or.inl rfl
  · cases h; exact Or.inl rfl

theorem resolve_ref {t : ObjectTable} {P : Nat} {x : Slot} (ht : t.WellFormed)
    (hx : t.slot? .process P = some x) (ho : x.owner?.isSome = true) :
    t.resolve (t.processRef P x) .process = .ok x ∧ (t.processRef P x).slot.toNat = P := by
  have h1 := toNat_ofNat_of_lt_capacity (slot?_eq_some_iff.1 hx).1
  refine ⟨?_, h1⟩
  simp [ObjectTable.resolve, Kind.pool?, ObjectTable.processRef, ObjectTable.number, h1, hx,
    Slot.liveAt, ho, UInt64.toNat_ofNat_of_lt' (wf_numberNat_lt ht .process)]

theorem resolve_setSlot (t : ObjectTable) (P : Nat) (y : Slot) (r : ObjectRef) (sk : SimpleKind) :
    (t.setSlot .process P y).resolve r sk.kind = t.resolve r sk.kind := by
  cases sk <;> simp [ObjectTable.resolve, SimpleKind.kind, Kind.pool?, slot?_setSlot]

theorem own_of_sg {a b : Option Slot} (h : a.map RemoveHoldsLemmas.sg = b.map RemoveHoldsLemmas.sg) :
    a.map (·.owner?.isSome) = b.map (·.owner?.isSome) := by
  cases a <;> cases b <;> simp_all [RemoveHoldsLemmas.sg, Slot.owner?]

/-- A deletion projects to no step, a `count` credit or a `releaseObject` with a holder. -/
theorem remove_proj {c : Composed} {t t' : State} {p i : Nat} (hb : c.kernel.booted = true)
    (hw : t.WellFormed) (hk : (c.after t).kernel.WellFormed) (hkh : (c.after t).kernel.Holds)
    (hm : Mono c.kernel.table t.objects) (h : t.remove p i = .ok t') :
    ObjectSteps (c.after t).kernel (c.after t').kernel ∧ Mono c.kernel.table t'.objects := by
  have hwt : t.objects.WellFormed := hk.1
  have hfi := RemoveHoldsLemmas.remove_filledIn hw h
  rcases RemoveHoldsLemmas.remove_objects h with ⟨rfl, -⟩ |
    ⟨e, he, hf, sl, r', hsl, hcr, t1, ht1, -, hd⟩
  · exact ⟨.refl _, hm⟩
  simp only [he, Option.any_some, hf, and_true] at hfi
  have hown : sl.owner?.isSome = true := by
    have hs := (hwt.2.2.2.1 .process (by decide)).2.2 sl
      (List.mem_of_getElem? (slot?_eq_some_iff.1 hsl).2)
    rcases hs.2.2 with ⟨-, ho⟩ | hz
    · exact ho
    · obtain ⟨h1, -⟩ := credit_ordinary_ok.1 hcr; rw [hz] at h1; exact absurd h1 (by decide)
  obtain ⟨hres, hpd⟩ := resolve_ref hwt hsl hown
  have hbk : (c.after t).kernel.booted = true := hb
  have hq : ∀ q, q ≠ p → t'.filledIn q = t.filledIn q := fun q hq => by
    have := hfi q; simpa [hq] using this
  have hP : ∀ _ : p < c.kernel.held.length, (bump c t p c.kernel.held[p]).sub .capabilitySlots 1 =
      bump c t' p c.kernel.held[p] := fun _ => by
    have := hfi p; simp only [ite_true] at this
    simp only [bump, Held.sub]; congr 1; omega
  rcases dropCount_cases hd with ho | ⟨sk, x, n, hx, hrel⟩
  · have ho' : t'.objects = t.objects.setSlot .process p { sl with record := r' } := ho.trans ht1
    have hp : ∀ q, pat t'.objects q = pat t.objects q := fun q => by
      rw [ho']; exact pat_setSlot (y := { sl with record := r' }) hsl rfl q
    have hstep : (c.after t).kernel.apply (.count (t.objects.processRef p sl) .capabilitySlots 1
        .credit false) = some (.ok (c.after t').kernel) := by
      rw [← after_step (f := (·.sub .capabilitySlots 1)) (rel_congr hp) hq hP, Kernel.apply]
      refine (ite_eq_left_of_eq_true _ _ (eq_true hbk)).trans (congrArg some
        ((count_run (s := (c.after t).kernel) (dir := .credit) hres hcr).trans ?_))
      rw [hpd, ho']; rfl
    exact ⟨.step (.refl _) (.inl ⟨_, _, hstep⟩), fun q j => by rw [hp]; exact hm q j⟩
  · have hqp : sk.pool ≠ .process := by cases sk <;> decide
    have hx' : t.objects.resolve e.object sk.kind = .ok x := by
      rw [← resolve_setSlot t.objects p { sl with record := r' }, ← ht1]; exact hx
    have hu : (t1.setCount sk.pool e.object.slot.toNat n).objects = (c.after t).kernel.table.setSlot
        .process (t.objects.processRef p sl).slot.toNat { sl with record := r' } := by
      rw [hpd]; exact ht1
    have hrun := releaseObject_run (s := (c.after t).kernel) hres hcr hx' hu hrel
    rw [hpd] at hrun
    have hRw : t'.objects.WellFormed := (reachable_step_holds hk hkh
      ⟨.releaseObject e.object sk .ordinary (some (t.objects.processRef p sl)) false, by
        rw [Kernel.apply]; exact (ite_eq_left_of_eq_true _ _ (eq_true hbk)).trans (congrArg some hrun)⟩).1.1
    obtain ⟨-, -, hR⟩ := RemoveHoldsLemmas.release_ok hqp (by cases sk <;> decide) hrel
    have hj : (pat t.objects sk.pool)[e.object.slot.toNat]? = some true := by
      obtain ⟨q', hq', -, hs, hl⟩ := resolve_ok hx'
      have : q' = sk.pool := by cases sk <;> simp_all [SimpleKind.kind, SimpleKind.pool, Kind.pool?]
      subst this
      rw [pat_get hwt, hs]; exact congrArg some ((liveAt_iff _ _).1 hl).1
    have hj' : (pat t'.objects sk.pool)[e.object.slot.toNat]? = some false := by
      obtain ⟨-, y, -, hy, hyo, -⟩ := hR.slot
      rw [pat_get hRw, hy]; simp [hyo]
    have ho : ∀ q j, (q = sk.pool → j ≠ e.object.slot.toNat) →
        (pat t'.objects q)[j]? = (pat t.objects q)[j]? := fun q j hn => by
      rw [pat_get hRw, pat_get hwt, own_of_sg (hR.other q j hn), show (t1.setCount sk.pool
        e.object.slot.toNat n).objects = t1.objects from rfl, ht1, slot?_setSlot]
      split
      · rename_i h; obtain ⟨rfl, rfl, -⟩ := h; rw [hsl]; rfl
      · rfl
    have hpq : pat t'.objects sk.pool = (pat t.objects sk.pool).set e.object.slot.toNat false :=
      List.ext_getElem? fun j => by
        by_cases hjj : e.object.slot.toNat = j
        · subst hjj; rw [hj', List.getElem?_set_self (List.getElem?_eq_some_iff.1 hj).1]
        · rw [List.getElem?_set_ne hjj, ho _ _ fun _ => Ne.symm hjj]
    have ha : releasedSince c.kernel.audit c.kernel.table t'.objects =
        (releasedSince c.kernel.audit c.kernel.table t.objects).set sk.pool
          ⟨((releasedSince c.kernel.audit c.kernel.table t.objects).get sk.pool).occupied,
            ((releasedSince c.kernel.audit c.kernel.table t.objects).get sk.pool).released + 1⟩ :=
      perPool_ext fun q => by
        rw [perPool_get_set]
        split
        · rename_i hq; subst hq
          rw [releasedSince_get, releasedSince_get, rel, rel, hpq, cnt_set (hm _ _ hj) hj,
            UInt64.ofNat_add, UInt64.add_assoc]; rfl
        · rename_i hq
          rw [releasedSince_get, releasedSince_get, rel, rel,
            List.ext_getElem? fun j => ho q j fun h => absurd h hq]
    have hstep' : (c.after t).kernel.apply (.releaseObject e.object sk .ordinary
        (some (t.objects.processRef p sl)) false) = some (.ok (c.after t').kernel) := by
      rw [← after_step (f := (·.sub .capabilitySlots 1)) ha hq hP, Kernel.apply]
      exact (ite_eq_left_of_eq_true _ _ (eq_true hbk)).trans (congrArg some hrun)
    refine ⟨.step (.refl _) (.inr ⟨_, _, _, hstep'⟩), fun q j h => hm q j ?_⟩
    by_cases hq : q = sk.pool ∧ j = e.object.slot.toNat
    · obtain ⟨rfl, rfl⟩ := hq; rw [hj'] at h; cases h
    · rw [← ho q j fun h1 h2 => hq ⟨h1, h2⟩]; exact h

theorem steps_trans {k₁ k₂ k₃ : Kernel} (h₁ : ObjectSteps k₁ k₂) (h₂ : ObjectSteps k₂ k₃) :
    ObjectSteps k₁ k₃ := by
  induction h₂ with
  | refl => exact h₁
  | step _ h ih => exact .step ih h

/-- Steps of the objects layer keep its invariants. -/
theorem steps_holds {k k' : Kernel} (h : ObjectSteps k k') (hw : k.WellFormed) (hh : k.Holds) :
    k'.WellFormed ∧ k'.Holds := by
  induction h with
  | refl => exact ⟨hw, hh⟩
  | step _ h ih =>
    exact reachable_step_holds ih.1 ih.2
      (h.elim (fun ⟨_, _, h⟩ => ⟨_, h⟩) fun ⟨_, _, _, h⟩ => ⟨_, h⟩)

/-- A sequence of deletions and clearings of marks projects to steps of the objects layer. -/
theorem removes_proj {c : Composed} (hb : c.kernel.booted = true) {t u : State} (h : Removes t u) :
    t.WellFormed → (c.after t).kernel.WellFormed → (c.after t).kernel.Holds →
      Mono c.kernel.table t.objects → ObjectSteps (c.after t).kernel (c.after u).kernel := by
  induction h with
  | refl => exact fun _ _ _ _ => .refl _
  | remove p i h1 _ ih =>
    intro hw hk hkh hm
    obtain ⟨hs, hm'⟩ := remove_proj hb hw hk hkh hm h1
    obtain ⟨hk', hkh'⟩ := steps_holds hs hk hkh
    exact steps_trans hs (ih (RemoveHoldsLemmas.remove_wellFormed hw h1) hk' hkh' hm')
  | clear r _ ih =>
    intro hw hk hkh hm
    rw [after_congr (CapTableLemmas.update_objects _ r _)
      (funext (TeardownLemmas.clear_facts r hw).2.2)] at ih
    exact ih (TeardownLemmas.clear_facts r hw).1 hk hkh (by rwa [CapTableLemmas.update_objects])

/-- A transaction whose state after it is that of deletions from the state before it. -/
theorem del_proj {c : Composed} {s' t u : State} (hk : c.kernel.WellFormed) (hkh : c.kernel.Holds)
    (hb : c.kernel.booted = true) (ht : t.objects = c.state.objects)
    (htf : t.filledIn = c.state.filledIn) (htw : t.WellFormed) (hr : Removes t u)
    (hu : s'.objects = u.objects) (huf : s'.filledIn = u.filledIn) :
    ObjectSteps c.kernel (c.after s').kernel := by
  have h1 : (c.after t).kernel = c.kernel := (after_congr ht htf).trans after_self
  rw [after_congr hu huf, ← h1]
  exact removes_proj hb hr htw (by rw [h1]; exact hk) (by rw [h1]; exact hkh)
    (by rw [ht]; exact fun _ _ => id)

theorem deletes_proj {c : Composed} {s' : State} (hw : c.WellFormed) (hk : c.kernel.WellFormed)
    (hkh : c.kernel.Holds) (hb : c.kernel.booted = true) (hd : CommitLemmas.Deletes c.state s') :
    ObjectSteps c.kernel (c.after s').kernel := by
  rcases hd with ⟨ho, -, hf⟩ | ⟨t, p, i, htw, ht, -, htf, -, hr⟩
  · exact del_proj hk hkh hb rfl rfl hw.1 (.refl _) ho hf
  · exact del_proj hk hkh hb ht htf htw (.remove p i hr (.refl _)) rfl rfl

/-- The filling of an entry by a live process projects to one `count` charge. -/
theorem charge_proj {c : Composed} {s' : State} {d : ObjectRef} (hb : c.kernel.booted = true)
    (ha : c.state.alive d)
    (ho : ∃ sl r', c.state.objects.slot? .process d.slot.toNat = some sl ∧
      sl.record.charge .capabilitySlots 1 .ordinary = .ok r' ∧
      s'.objects = c.state.objects.setSlot .process d.slot.toNat { sl with record := r' })
    (hf : ∀ q, s'.filledIn q = c.state.filledIn q + if q = d.slot.toNat then 1 else 0) :
    ObjectSteps c.kernel (c.after s').kernel := by
  obtain ⟨sl, r', hsl, hcr, ho⟩ := ho
  obtain ⟨x, hx⟩ := ha
  obtain ⟨_, hp, -, hs, -⟩ := resolve_ok hx
  simp only [Kind.pool?, Option.some.injEq] at hp; subst hp
  rw [hs, Option.some.injEq] at hsl; subst hsl
  have hp : ∀ q, pat s'.objects q = pat c.state.objects q := fun q => by
    rw [ho]; exact pat_setSlot (y := { x with record := r' }) hs rfl q
  have hP : ∀ _ : d.slot.toNat < c.kernel.held.length,
      (bump c c.state d.slot.toNat c.kernel.held[d.slot.toNat]).add .capabilitySlots 1 =
        bump c s' d.slot.toNat c.kernel.held[d.slot.toNat] := fun _ => by
    have := hf d.slot.toNat; simp only [ite_true] at this
    simp only [bump, Held.add]; congr 1; omega
  have hstep : c.kernel.apply (.count d .capabilitySlots 1 .charge false) =
      some (.ok (c.after s').kernel) := by
    rw [← after_step (f := (·.add .capabilitySlots 1)) ((rel_congr hp).trans (released_self c))
      (fun q hq => by rw [hf q]; simp [hq]) hP, after_self, Kernel.apply]
    refine (ite_eq_left_of_eq_true _ _ (eq_true hb)).trans (congrArg some
      ((count_run (s := c.kernel) (dir := .charge) hx hcr).trans ?_))
    rw [ho]; rfl
  exact .step (.refl _) (.inl ⟨_, _, hstep⟩)

/-- Each transaction of a write entry projects to steps of the objects layer. -/
theorem entry_projects {c c' : Composed} {a : Krepi.Spec.Capabilities.Action} (hw : c.WellFormed) (hh : c.Holds)
    (hk : c.kernel.WellFormed) (hkh : c.kernel.Holds) (hb : c.kernel.booted = true)
    (h : c.entry a = .ok c') : ObjectSteps c.kernel c'.kernel := by
  have w := hw.1
  have k := hh.1
  cases a <;> simp only [Composed.entry] at h
  case kernel => cases h; exact .refl _
  case install p _ _ _ _ _ =>
    obtain ⟨ha, s', hs, rfl⟩ := ComposedEntryLemmas.run_ok h
    obtain ⟨_, hi⟩ := ComposedEntryLemmas.map_ok hs
    have hp := ha p (by simp)
    exact charge_proj hb hp (InstallLemmas.installCall_objects hi).1
      (InstallLemmas.installCall_filledIn w k hp hi)
  case derive p _ _ _ _ =>
    obtain ⟨ha, s', hs, rfl⟩ := ComposedEntryLemmas.run_ok h
    obtain ⟨_, hi⟩ := ComposedEntryLemmas.map_ok hs
    have hp := ha p (by simp)
    exact charge_proj hb hp (DeriveLemmas.deriveCall_objects hi).1
      (DeriveLemmas.deriveCall_filledIn w k hp hi)
  case copy p _ _ =>
    obtain ⟨ha, s', hs, rfl⟩ := ComposedEntryLemmas.run_ok h
    obtain ⟨_, hi⟩ := ComposedEntryLemmas.map_ok hs
    have hp := ha p (by simp)
    exact charge_proj hb hp (DeriveLemmas.copyCall_objects hi).1
      (DeriveLemmas.copyCall_filledIn w k hp hi)
  case reserve _ _ _ _ b _ =>
    obtain ⟨ha, s', hs, rfl⟩ := ComposedEntryLemmas.run_ok h
    obtain ⟨_, hi⟩ := ComposedEntryLemmas.map_ok hs
    have hp := ha b (by simp)
    exact charge_proj hb hp (ReserveLemmas.reserveCall_objects hi).1
      (ReserveLemmas.reserveCall_filledIn w k hp hi)
  case close =>
    obtain ⟨-, s', hi, rfl⟩ := ComposedEntryLemmas.run_ok h
    obtain ⟨_, _, -, h2⟩ := CloseLemmas.close_ok hi
    exact del_proj hk hkh hb rfl rfl w (.remove _ _ h2 (.refl _)) rfl rfl
  case revoke =>
    obtain ⟨-, s', hs, rfl⟩ := ComposedEntryLemmas.run_ok h
    obtain ⟨_, hi⟩ := ComposedEntryLemmas.map_ok hs
    obtain ⟨_, n, _, _, h1, h2, -, h3⟩ := RevokeLemmas.revokeCall_objects hi
    exact del_proj hk hkh hb rfl rfl w (TeardownLemmas.removeLeaves_removes n h1) h2 h3
  case commit =>
    obtain ⟨-, s', hs, rfl⟩ := ComposedEntryLemmas.run_ok h
    obtain ⟨_, hi⟩ := ComposedEntryLemmas.map_ok hs
    exact deletes_proj hw hk hkh hb (CommitLemmas.commitCall_objects w hi)
  case abort =>
    obtain ⟨-, s', hs, rfl⟩ := ComposedEntryLemmas.run_ok h
    obtain ⟨_, hi⟩ := ComposedEntryLemmas.map_ok hs
    exact deletes_proj hw hk hkh hb (CommitLemmas.abortCall_objects w hi)
  case teardownStep =>
    obtain ⟨-, s', hs, rfl⟩ := ComposedEntryLemmas.run_ok h
    obtain ⟨_, hi⟩ := ComposedEntryLemmas.map_ok hs
    exact del_proj hk hkh hb rfl rfl w (TeardownLemmas.teardownStepCall_objects hi) rfl rfl

/-- Every reachable state is well-formed and holds the invariants of the composed layer, and
its kernel state those of the objects layer. -/
theorem reachable_inv {c : Composed} (h : Composed.Reachable c) :
    c.WellFormed ∧ c.Holds ∧ c.kernel.WellFormed ∧ c.kernel.Holds := by
  induction h with
  | init ht hc =>
    exact ⟨ComposedKernelLemmas.composedInit_wellFormed ht hc,
      ComposedKernelLemmas.composedInit_holds ht hc, ComposedKernelLemmas.composedInit_objects _ ht⟩
  | step _ hs ih =>
    obtain ⟨hw, hh, hk, hkh⟩ := ih
    obtain ⟨a, hs⟩ := hs
    refine ⟨(ComposedEntryLemmas.apply_keeps hw hh hs).1, (ComposedEntryLemmas.apply_keeps hw hh hs).2, ?_⟩
    cases a with
    | kernel => exact ComposedKernelLemmas.kernel_objects hk hkh hs
    | _ =>
      obtain ⟨hb, he⟩ := ComposedEntryLemmas.apply_entry (fun _ h => by cases h) hs
      exact steps_holds (entry_projects hw hh hk hkh hb he) hk hkh

/-- Each transaction of a write entry from a reachable state projects to steps of the objects
layer. -/
theorem reachable_projects {c c' : Composed} {a : Krepi.Spec.Capabilities.Action} (h : Composed.Reachable c)
    (ha : ∀ k, a ≠ .kernel k) (hs : c.apply a = some (.ok c')) : c.Projects c' := by
  obtain ⟨hw, hh, hk, hkh⟩ := reachable_inv h
  obtain ⟨hb, he⟩ := ComposedEntryLemmas.apply_entry ha hs
  exact entry_projects hw hh hk hkh hb he

end Krepi.Proofs.Capabilities.ComposedReachableLemmas
