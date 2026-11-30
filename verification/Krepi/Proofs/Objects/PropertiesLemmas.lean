module

public import Krepi.SpecProperties.Objects.Properties
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Objects.TableLemmas
import Krepi.Proofs.Objects.QuotaLemmas
import Krepi.Proofs.Objects.WriteSetLemmas

/-!
# Objects: lemmas for the cross-cutting properties

Lemmas about the entries of the specification of the `objects` component,
for general tables, buffers and records, from which the registered module
`Krepi.Proofs.Objects.Properties` proves the properties that concern single
entries:

- the counts of a well-formed table add up to the capacity of each pool
  (`props_countsAddUp`);
- `resolve` is total (`props_resolveTotal`), with the live references of a
  pool;
- `choose` takes the lowest free slot of the range of its class
  (`props_lowestFree_some`, `props_lowestFree_none`, `props_chooseLowest`);
- the quota entries change exactly what their rule names
  (`props_quotaEntriesExact`);
- the write entries change only the items of the write-set table: the copies
  of `occupy` and `release`, the copy that `stage` adds, the items and
  counters that `commit` writes (`props_writesAsListed`);
- the failures of the write phase: `commit` and `stage`
  (`props_commit_faults`, `props_stage_error`), and a transition with its
  fault-injection point armed, which fails with `InjectedFault` exactly where
  it would succeed and otherwise with the same error (`props_apply_armed`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Objects

open Krepi.Spec.Objects Krepi.SpecProperties.Objects

/-! ## The counts add up -/

/-- The free, allocated and retired slots of a list add up to its length. -/
theorem props_tally_sum (l : List Slot) :
    (Counts.tally l).free + (Counts.tally l).allocated + (Counts.tally l).retired = l.length := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    have h₁ := slot_one_state s
    simp only [Counts.tally, List.countP_cons, List.length_cons] at ih h₁ ⊢
    omega

theorem props_countsAddUp : CountsAddUp := by
  intro t ht p _
  rw [wf_counts ht p, props_tally_sum, wf_slots_length ht p]

/-! ## Resolution -/

theorem props_resolveTotal : ResolveTotal := by
  intro t r k
  cases hk : k.pool? with
  | none =>
    have hr : t.resolve r k = .error .wrongPool := by simp [ObjectTable.resolve, hk]
    simp [hr]
  | some p =>
    by_cases hn : t.numberNat p = r.pool.toNat
    · have hpo : t.poolOf? r.pool = some p := poolOf?_eq_some_iff.2 hn
      cases hs : t.slot? p r.slot.toNat with
      | none =>
        have hr : t.resolve r k = .error .staleReference := by
          simp [ObjectTable.resolve, hk, hn, hs]
        have hl : t.live r = false := by simp [ObjectTable.live, hpo, hs]
        simp [hr, hl, hpo]
      | some x =>
        by_cases hx : x.liveAt r.generation = true
        · have hr : t.resolve r k = .ok x := by simp [ObjectTable.resolve, hk, hn, hs, hx]
          have hl : t.live r = true := by simp [ObjectTable.live, hpo, hs, hx]
          simp [hr, hl, hpo, hs]
        · have hr : t.resolve r k = .error .staleReference := by
            simp [ObjectTable.resolve, hk, hn, hs, hx]
          have hl : t.live r = false := by simp [ObjectTable.live, hpo, hs, hx]
          simp [hr, hl, hpo]
    · have hr : t.resolve r k = .error .wrongPool := by simp [ObjectTable.resolve, hk, hn]
      have hpo : t.poolOf? r.pool ≠ some p := fun h => hn (poolOf?_eq_some_iff.1 h)
      simp [hr, hpo]

/-! ## Choice -/

/-- The predicate of `lowestFree` is `freeAt`. -/
theorem props_lowestFree_eq (t : ObjectTable) (p : Pool) (lo hi : Nat) :
    t.lowestFree p lo hi = (List.range' lo (hi - lo)).find? (t.freeAt p ·) := by
  unfold ObjectTable.lowestFree ObjectTable.freeAt
  congr 1
  funext i
  cases t.slot? p i <;> rfl

/-- `lowestFree` gives a free slot of its range below which the range has no
free slot. -/
theorem props_lowestFree_some {t : ObjectTable} {p : Pool} {lo hi j : Nat}
    (h : t.lowestFree p lo hi = some j) :
    lo ≤ j ∧ j < hi ∧ t.freeAt p j = true ∧ ∀ k, lo ≤ k → k < j → t.freeAt p k = false := by
  rw [props_lowestFree_eq, List.find?_eq_some_iff_getElem] at h
  obtain ⟨hf, i, hil, hj, hb⟩ := h
  rw [List.getElem_range'] at hj
  rw [List.length_range'] at hil
  refine ⟨by omega, by omega, hf, fun k hk hkj => ?_⟩
  have hl : k - lo < (List.range' lo (hi - lo)).length := by rw [List.length_range']; omega
  have := hb (k - lo) (by omega)
  rw [List.getElem_range'] at this
  have e : lo + 1 * (k - lo) = k := by omega
  rw [e] at this
  simpa using this

/-- `lowestFree` gives nothing only when its range has no free slot. -/
theorem props_lowestFree_none {t : ObjectTable} {p : Pool} {lo hi : Nat}
    (h : t.lowestFree p lo hi = none) : ∀ k, lo ≤ k → k < hi → t.freeAt p k = false := by
  rw [props_lowestFree_eq, List.find?_eq_none] at h
  intro k hk hkh
  have := h k (List.mem_range'_1.2 ⟨hk, by omega⟩)
  simpa using this

theorem props_chooseLowest : ChooseLowest := by
  intro t n cls
  cases hp : t.poolOf? n with
  | none =>
    have hc : t.choose n cls = .error .wrongPool := by simp [ObjectTable.choose, hp]
    simp [hc]
  | some p =>
    have hcap : ∀ j, j < t.capacity p → (UInt32.ofNat j).toNat = j :=
      fun _ hj => toNat_ofNat_of_lt_capacity hj
    cases cls with
    | ordinary =>
      cases hf : t.lowestFree p 0 (t.capacity p - t.reserve p) with
      | none =>
        have hc : t.choose n .ordinary = .error .poolExhausted := by
          simp [ObjectTable.choose, hp, hf]
        refine ⟨fun i hi => by simp [hc] at hi, fun _ => ⟨p, rfl, fun j _ hj => ?_⟩⟩
        exact props_lowestFree_none hf j (Nat.zero_le _) (hj rfl)
      | some j =>
        have hc : t.choose n .ordinary = .ok (UInt32.ofNat j) := by
          simp [ObjectTable.choose, hp, hf]
        obtain ⟨-, hjo, hfree, hlow⟩ := props_lowestFree_some hf
        have hj := hcap j (by omega)
        refine ⟨fun i hi => ?_, fun he => by simp [hc] at he⟩
        rw [hc, Except.ok.injEq] at hi
        subst hi
        rw [hj]
        exact ⟨p, rfl, hfree, hjo, fun k hk => hlow k (Nat.zero_le _) hk⟩
    | control =>
      cases ht : t.lowestFree p (t.capacity p - t.reserve p) (t.capacity p) with
      | some j =>
        have hc : t.choose n .control = .ok (UInt32.ofNat j) := by
          simp [ObjectTable.choose, hp, ht]
        obtain ⟨hoj, hjc, hfree, hlow⟩ := props_lowestFree_some ht
        have hj := hcap j hjc
        refine ⟨fun i hi => ?_, fun he => by simp [hc] at he⟩
        rw [hc, Except.ok.injEq] at hi
        subst hi
        rw [hj]
        exact ⟨p, rfl, hfree, Or.inl ⟨hoj, hjc, hlow⟩⟩
      | none =>
        have htail := props_lowestFree_none ht
        cases hf : t.lowestFree p 0 (t.capacity p - t.reserve p) with
        | none =>
          have hc : t.choose n .control = .error .poolExhausted := by
            simp [ObjectTable.choose, hp, ht, hf]
          refine ⟨fun i hi => by simp [hc] at hi, fun _ => ⟨p, rfl, fun j hj _ => ?_⟩⟩
          by_cases hjo : j < t.capacity p - t.reserve p
          · exact props_lowestFree_none hf j (Nat.zero_le _) hjo
          · exact htail j (by omega) hj
        | some j =>
          have hc : t.choose n .control = .ok (UInt32.ofNat j) := by
            simp [ObjectTable.choose, hp, ht, hf]
          obtain ⟨-, hjo, hfree, hlow⟩ := props_lowestFree_some hf
          have hj := hcap j (by omega)
          refine ⟨fun i hi => ?_, fun he => by simp [hc] at he⟩
          rw [hc, Except.ok.injEq] at hi
          subst hi
          rw [hj]
          exact ⟨p, rfl, hfree, Or.inr ⟨hjo, htail, fun k hk => hlow k (Nat.zero_le _) hk⟩⟩

/-! ## The quota entries -/

/-- An item that is no split item: the capability slots or the page-table
pages. -/
theorem props_not_split {k : Item} (h : ∀ j ∈ SplitItem.all, j.item ≠ k) :
    k = .capabilitySlots ∨ k = .pageTables := by
  cases k with
  | childProcesses => exact absurd rfl (h .childProcesses (mem_splitItem_all _))
  | endpoints => exact absurd rfl (h .endpoints (mem_splitItem_all _))
  | notifications => exact absurd rfl (h .notifications (mem_splitItem_all _))
  | capabilitySlots => exact Or.inl rfl
  | committedPages => exact absurd rfl (h .committedPages (mem_splitItem_all _))
  | loadedPages => exact absurd rfl (h .loadedPages (mem_splitItem_all _))
  | pageTables => exact Or.inr rfl

theorem props_charge_exact {r r' : QuotaRecord} {i : Item} {n : UInt64} {c : AllocClass} :
    r.charge i n c = .ok r' →
    r' = r.set i (match c with
      | .ordinary => { r.get i with ordinary := (r.get i).ordinary + n }
      | .control => { r.get i with control := (r.get i).control + n }) ∧
    (r.get i).used + n.toNat = (r'.get i).used := by
  intro h
  refine ⟨?_, ?_⟩
  · cases c
    · exact (charge_ordinary_ok.1 h).2
    · exact (charge_control_ok.1 h).2
  · have := (charge_get h i).2.1
    simp only [ite_true] at this
    omega

theorem props_credit_exact {r r' : QuotaRecord} {i : Item} {n : UInt64} {c : AllocClass} :
    r.credit i n c = .ok r' →
    r' = r.set i (match c with
      | .ordinary => { r.get i with ordinary := (r.get i).ordinary - n }
      | .control => { r.get i with control := (r.get i).control - n }) ∧
    (r'.get i).used + n.toNat = (r.get i).used := by
  intro h
  refine ⟨?_, ?_⟩
  · cases c
    · exact (credit_ordinary_ok.1 h).2
    · exact (credit_control_ok.1 h).2
  · have := (credit_get h i).2.1
    simpa using this

theorem props_split_exact {p c p' c' : QuotaRecord} {i : SplitItem} {n : UInt64}
    (h : p.split c i n = .ok (p', c')) :
    (p'.get i.item).limit.toNat + n.toNat = (p.get i.item).limit.toNat ∧
    (c'.get i.item).limit.toNat = (c.get i.item).limit.toNat + n.toNat ∧
    ∀ k ∈ Item.all, k ≠ i.item → p'.get k = p.get k ∧ c'.get k = c.get k := by
  have hi := split_get h i.item
  simp only [ite_true] at hi
  refine ⟨hi.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2, fun k _ hk => ?_⟩
  have hk' := split_get h k
  simp only [hk, ite_false] at hk'
  exact ⟨hk'.1, hk'.2.1⟩

theorem props_merge_exact {p c p' c' : QuotaRecord} (h : p.merge c = .ok (p', c')) :
    (∀ k ∈ Item.all, (∀ j ∈ SplitItem.all, j.item ≠ k) → p'.get k = p.get k ∧ c'.get k = c.get k) ∧
    ∀ j ∈ SplitItem.all, (p'.get j.item).ordinary = (p.get j.item).ordinary ∧
      (p'.get j.item).control = (p.get j.item).control ∧ c'.get j.item = .zero := by
  obtain ⟨hu, -, hp, hc, h₁, h₂, h₃, h₄⟩ := merge_ok h
  refine ⟨fun k _ hk => ?_, fun j _ => ?_⟩
  · rcases props_not_split hk with rfl | rfl
    · exact ⟨h₁, h₃⟩
    · exact ⟨h₂, h₄⟩
  · rw [hp j, hc j]
    have hz := hu j
    simp only [ItemQuota.used] at hz
    have ho : (c.get j.item).ordinary = 0 := UInt64.toNat_inj.1 (by simp; omega)
    have hk : (c.get j.item).control = 0 := UInt64.toNat_inj.1 (by simp; omega)
    refine ⟨rfl, rfl, ?_⟩
    simp only [ho, hk]
    rfl

theorem props_startRoot_exact {r r' : QuotaRecord} {l : Limits} (h : r.startRoot l = .ok r') :
    (∀ j ∈ SplitItem.all, r'.get j.item = ⟨l.get j, 0, 0⟩) ∧
    ∀ k ∈ Item.all, (∀ j ∈ SplitItem.all, j.item ≠ k) → r'.get k = r.get k := by
  obtain ⟨-, hs, h₁, h₂⟩ := startRoot_ok h
  refine ⟨fun j _ => hs j, fun k _ hk => ?_⟩
  rcases props_not_split hk with rfl | rfl
  · exact h₁
  · exact h₂

theorem props_quotaEntriesExact : QuotaEntriesExact :=
  ⟨fun _ _ _ _ _ => props_charge_exact, fun _ _ _ _ _ => props_credit_exact,
    fun _ _ _ _ _ _ h => props_split_exact h, fun _ _ _ _ h => props_merge_exact h,
    fun _ _ _ h => props_startRoot_exact h⟩

/-! ## The writes of the write-set table -/

/-- The capacities and the first pool number after a write-back. -/
theorem props_writeBack_caps (t : ObjectTable) (k : Key) (c : Copy) :
    (t.writeBack k c).caps = t.caps ∧ (t.writeBack k c).first = t.first := by
  rcases k with ⟨p, i⟩ | p | _ | _ <;> rcases c with x | n | r | _ <;>
    simp [ObjectTable.writeBack]

/-- The capacities and the first pool number of the result of a buffer. -/
theorem props_result_caps (ws : WriteSet) (t : ObjectTable) :
    (ws.result t).caps = t.caps ∧ (ws.result t).first = t.first := by
  rcases ws with ⟨l⟩
  induction l generalizing t with
  | nil => exact ⟨rfl, rfl⟩
  | cons e l ih =>
    rw [result_cons]
    obtain ⟨h₁, h₂⟩ := ih (t.writeBack e.1 e.2)
    obtain ⟨h₃, h₄⟩ := props_writeBack_caps t e.1 e.2
    exact ⟨h₁.trans h₃, h₂.trans h₄⟩

/-- Two tables whose items of the key of a slot agree have the same slot. -/
theorem props_slot?_of_item {t t' : ObjectTable} {p : Pool} {j : Nat}
    (h : t'.item (.slot p j) = t.item (.slot p j)) : t'.slot? p j = t.slot? p j := by
  simp only [ObjectTable.item] at h
  revert h
  cases t'.slot? p j <;> cases t.slot? p j <;> simp

/-- The audit counters of a pool whose slots no copy of the list names stay
as they were. -/
theorem props_count_frame (t : ObjectTable) (p : Pool) :
    ∀ (l : List (Key × Copy)) (a : Audit), (l.all fun e => !e.1.isSlotOf p) = true →
      (l.foldl (fun a' e => a'.count t e.1 e.2) a).get p = a.get p
  | [], _, _ => rfl
  | e :: l, a, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [List.foldl_cons, props_count_frame t p l _ h.2]
    rcases e with ⟨⟨q, j⟩ | q | _ | _, x | n | r | _⟩ <;> simp only [Audit.count]
    have hq : q ≠ p := by simpa [Key.isSlotOf] using h.1
    split
    · split
      · exact perPool_get_set_ne _ _ (Ne.symm hq)
      · split
        · exact perPool_get_set_ne _ _ (Ne.symm hq)
        · rfl
    · rfl

theorem props_commit_writes {ws : WriteSet} {t t' : ObjectTable} {a a' : Audit} {armed : Bool}
    (h : ws.commit t a armed = .ok (t', a')) :
    t'.caps = t.caps ∧ t'.first = t.first ∧
      (∀ p j, .slot p j ∉ ws.keys → t'.slot? p j = t.slot? p j) ∧
      (∀ p, .counts p ∉ ws.keys → t'.counts p = t.counts p) ∧
      (Key.kernel ∉ ws.keys → t'.kernel = t.kernel) ∧
      ∀ p, (ws.keys.all fun k => !k.isSlotOf p) = true → a'.get p = a.get p := by
  obtain ⟨-, rfl, rfl⟩ := commit_ok h
  obtain ⟨hc, hf⟩ := props_result_caps ws t
  refine ⟨hc, hf, fun p j hk => props_slot?_of_item (item_result_of_not_mem hk), fun p hk => ?_,
    fun hk => ?_, fun p hk => props_count_frame t p ws.entries a ?_⟩
  · have := item_result_of_not_mem (t := t) hk
    simpa [ObjectTable.item] using this
  · have := item_result_of_not_mem (t := t) hk
    simpa [ObjectTable.item] using this
  · simpa [WriteSet.keys, List.all_map] using hk

theorem props_writesAsListed : WritesAsListed := by
  refine ⟨fun t ws ws' n i o r h => ?_, fun t ws ws' r k h => ?_, fun ws ws' t k h => ?_,
    fun ws t t' a a' armed h => props_commit_writes h, fun _ => rfl⟩
  · obtain ⟨p, -, -, -, -, hp, -, -, -, rfl⟩ := occupy_ok h
    refine ⟨p, hp, by simp, fun k h₁ h₂ => ?_⟩
    rw [find?_update_ne _ h₂, find?_update_ne _ h₁]
  · obtain ⟨p, -, -, -, -, hp, -, -, -, -, -, rfl⟩ := release_ok h
    refine ⟨p, hp, by simp, fun k h₁ h₂ => ?_⟩
    rw [find?_update_ne _ h₂, find?_update_ne _ h₁]
  · rcases stage_ok h with ⟨-, rfl⟩ | ⟨-, -, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl

/-! ## The failures of the write phase -/

theorem props_commit_faults (ws : WriteSet) (t : ObjectTable) (a : Audit) :
    ws.commit t a true = .error .injectedFault ∧ ∃ y, ws.commit t a false = .ok y :=
  ⟨rfl, ⟨_, rfl⟩⟩

theorem props_stage_error {ws : WriteSet} {t : ObjectTable} {k : Key} {e : ObjectError}
    (h : ws.stage t k = .error e) : e = .writeSetFull ∧ k ∉ ws.keys ∧ W ≤ ws.entries.length := by
  unfold WriteSet.stage at h
  by_cases hk : k ∈ ws.keys
  · simp [hk] at h
  · by_cases hw : W ≤ ws.entries.length
    · simp only [List.contains_iff_mem, hk, hw, ite_false, ite_true, Except.error.injEq] at h
      exact ⟨h.symm, hk, hw⟩
    · simp [hk, hw] at h

/-- The result of a transition with its fault-injection point armed, from
that of the same transition without it: `InjectedFault` for a success, the
same error otherwise. -/
def props_inj {α : Type} : Except ObjectError α → Except ObjectError α
  | .ok _ => .error .injectedFault
  | .error e => .error e

theorem props_bootRoot_armed (s : Kernel) (c l p n : UInt64) :
    s.bootRoot c l p n true = props_inj (s.bootRoot c l p n false) := by
  simp only [Kernel.bootRoot, Kernel.commitWith, WriteSet.commit, bind, Except.bind, pure,
    Except.pure, ite_true, Bool.false_eq_true, ite_false]
  repeat' (first | split | rfl)

theorem props_create_armed (s : Kernel) (r : ObjectRef) (k : SimpleKind) (cls : AllocClass) :
    s.create r k cls true = props_inj (s.create r k cls false) := by
  simp only [Kernel.create, Kernel.commitWith, WriteSet.commit, bind, Except.bind, pure,
    Except.pure, ite_true, Bool.false_eq_true, ite_false]
  repeat' (first | split | rfl)

theorem props_spawn_armed (s : Kernel) (r : ObjectRef) (sh : Limits) (p n : UInt64) :
    s.spawn r sh p n true = props_inj (s.spawn r sh p n false) := by
  simp only [Kernel.spawn, Kernel.commitWith, WriteSet.commit, bind, Except.bind, pure,
    Except.pure, ite_true, Bool.false_eq_true, ite_false]
  repeat' (first | split | rfl)

theorem props_releaseObject_armed (s : Kernel) (r : ObjectRef) (k : SimpleKind) (cls : AllocClass)
    (h : Option ObjectRef) :
    s.releaseObject r k cls h true = props_inj (s.releaseObject r k cls h false) := by
  simp only [Kernel.releaseObject, Kernel.commitWith, WriteSet.commit, bind, Except.bind, pure,
    Except.pure, ite_true, Bool.false_eq_true, ite_false]
  repeat' (first | split | rfl)

theorem props_reap_armed (s : Kernel) (r th : ObjectRef) (cls : AllocClass) :
    s.reap r th cls true = props_inj (s.reap r th cls false) := by
  simp only [Kernel.reap, Kernel.commitWith, WriteSet.commit, bind, Except.bind, pure,
    Except.pure, ite_true, Bool.false_eq_true, ite_false]
  repeat' (first | split | rfl)

theorem props_count_armed (s : Kernel) (d : ObjectRef) (i : CountedItem) (n : UInt64)
    (dir : Direction) : s.count d i n dir true = props_inj (s.count d i n dir false) := by
  simp only [Kernel.count, Kernel.commitWith, WriteSet.commit, bind, Except.bind, pure,
    Except.pure, ite_true, Bool.false_eq_true, ite_false]
  repeat' (first | split | rfl)

/-- A transition with its fault-injection point armed gives `InjectedFault`
where the same transition without it succeeds, its error where it fails, and
is enabled exactly when it is. -/
theorem props_apply_armed (s : Kernel) (a : Action) :
    s.apply (a.withArmed true) = (s.apply (a.withArmed false)).map props_inj := by
  cases a <;> simp only [Action.withArmed, Kernel.apply] <;> cases s.booted <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, Option.map_some, Option.map_none,
      props_bootRoot_armed, props_create_armed, props_spawn_armed, props_releaseObject_armed,
      props_reap_armed, props_count_armed]

theorem props_faultInjection_apply (s : Kernel) (a : Action) :
    (∀ s', s.apply (a.withArmed false) = some (.ok s') →
      s.apply (a.withArmed true) = some (.error .injectedFault)) ∧
    (∀ e, s.apply (a.withArmed false) = some (.error e) →
      s.apply (a.withArmed true) = some (.error e)) ∧
    (s.apply (a.withArmed false) = none → s.apply (a.withArmed true) = none) := by
  rw [props_apply_armed]
  refine ⟨fun s' h => ?_, fun e h => ?_, fun h => ?_⟩ <;> rw [h] <;> rfl

theorem props_faultInjection : FaultInjection :=
  ⟨fun ws t a => props_commit_faults ws t a, fun _ _ _ _ h => props_stage_error h,
    props_faultInjection_apply⟩

end Krepi.Proofs.Objects
