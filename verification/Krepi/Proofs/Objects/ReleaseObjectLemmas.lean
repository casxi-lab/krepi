module

public import Krepi.SpecProperties.Objects.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Objects.TableLemmas
import Krepi.Proofs.Objects.QuotaLemmas
import Krepi.Proofs.Objects.WriteSetLemmas
import Krepi.Proofs.Objects.HoldsLemmas
import Krepi.Proofs.Objects.CountLemmas

/-!
# Objects: lemmas about the release of an endpoint or a notification

Lemmas about `Kernel.releaseObject` of the specification of the `objects`
component, and the steps that it shares with `Kernel.reap`:

- `OwnerRecordStep`: the record of one live domain of a table replaced,
  with what the invariants read of it, and its two cases,
  `ownerRecordStep_kernel` for the kernel domain and
  `ownerRecordStep_process` for the process of an allocated slot;
  `release_domain_eq_of_owner`: the live domains of a well-formed table
  have distinct owners;
- `release_table`: the table after a release of a slot on its copies;
- `releaseObject_core`: the release of an endpoint or a notification and the
  credit of its owner keep the state well-formed and every functional
  invariant; the credit of the capability slot of the holder is a step of a
  counted item (`count_credit_holds`);
- `releaseObject_ok`, which takes the transition apart,
  `releaseObject_wellFormed`, and `releaseObject_holds`, the conjunction
  that an induction over the reachable states uses.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Objects

open Krepi.Spec.Objects Krepi.SpecProperties.Objects

/-! ## The record of one live domain -/

/-- On a well-formed table, two live domains with the same owner are the same
domain. -/
theorem release_domain_eq_of_owner {t : ObjectTable} (ht : t.WellFormed) {d D : Domain}
    (hd : d ∈ t.domains) (hD : D ∈ t.domains) (h : d.owner = D.owner) : d = D := by
  rcases (wf_mem_domains ht).1 hd with rfl | ⟨i, y, hy, -, rfl⟩ <;>
    rcases (wf_mem_domains ht).1 hD with rfl | ⟨i', y', hy', -, rfl⟩
  · rfl
  · simp at h
  · simp at h
  · simp only [Owner.process.injEq] at h
    obtain ⟨rfl, -⟩ := processRef_inj (slot?_eq_some_iff.1 hy).1 (slot?_eq_some_iff.1 hy').1 h
    rw [hy] at hy'
    cases hy'
    rfl

/-- The record of the live domain `D₀` of table `t` replaced by `r`, giving
table `t'`: the capacities, the owners of the pools, which process slots hold
a process, the owners and the slot numbers of the live domains unchanged;
every sum over the live domains changed by the replacement of `D₀` alone; and
every live domain after it one of before with another owner, or `D₀` with its
new record. -/
def OwnerRecordStep (t t' : ObjectTable) (D₀ : Domain) (r : QuotaRecord) : Prop :=
  t'.caps = t.caps ∧ (t.WellFormed → t'.WellFormed) ∧ (∀ p, t'.ownersIn p = t.ownersIn p) ∧
    (∀ i, (t'.slot? .process i).map (·.owner?) = (t.slot? .process i).map (·.owner?)) ∧
    D₀ ∈ t.domains ∧ t'.domains.map (·.owner) = t.domains.map (·.owner) ∧
    t'.domains.map (·.slot) = t.domains.map (·.slot) ∧
    (∀ g : Domain → Nat,
      (t'.domains.map g).sum + g D₀ = (t.domains.map g).sum + g { D₀ with record := r }) ∧
    ∀ d ∈ t'.domains, (d ∈ t.domains ∧ d.owner ≠ D₀.owner) ∨ d = { D₀ with record := r }

/-- The record of the kernel domain replaced. -/
theorem ownerRecordStep_kernel (t : ObjectTable) (r : QuotaRecord) :
    OwnerRecordStep t { t with kernel := r } ⟨.kernel, t.kernel, none⟩ r := by
  refine ⟨rfl, fun ht => wellFormed_setKernel ht r, fun _ => rfl, fun _ => rfl,
    kernel_mem_domains t, rfl, rfl, fun g => sum_domains_setKernel t r g, fun d hd => ?_⟩
  rw [domains_setKernel] at hd
  rcases List.mem_cons.1 hd with rfl | hd
  · exact Or.inr rfl
  · refine Or.inl ⟨List.mem_of_mem_tail hd, ?_⟩
    rw [domains_eq] at hd
    simp only [List.tail_cons, List.mem_filterMap] at hd
    obtain ⟨⟨y, i⟩, -, hy⟩ := hd
    split at hy
    · simp only [Option.some.injEq] at hy
      subst hy
      simp
    · simp at hy

/-- The record of the process of an allocated slot replaced. -/
theorem ownerRecordStep_process {t : ObjectTable} (ht : t.WellFormed) {m : Nat} {x : Slot}
    (hsl : t.slot? .process m = some x) (hown : x.owner?.isSome = true) (r : QuotaRecord) :
    OwnerRecordStep t (t.setSlot .process m { x with record := r })
      ⟨.process (t.processRef m x), x.record, some m⟩ r := by
  have hD : (⟨.process (t.processRef m x), x.record, some m⟩ : Domain) ∈ t.domains :=
    (wf_mem_domains ht).2 (Or.inr ⟨_, _, hsl, hown, rfl⟩)
  have hown' : ({ x with record := r } : Slot).owner?.isSome = true := hown
  refine ⟨by simp, fun _ => ?_, ownersIn_setSlot_of_owner hsl rfl, fun i => ?_, hD,
    map_domains_setSlot_process _ hsl rfl (fun _ => rfl),
    map_domains_setSlot_process _ hsl rfl (fun _ => rfl), fun g => ?_, fun d hd => ?_⟩
  · obtain ⟨hg, hret, -⟩ := wf_shaped ht hsl
    exact wellFormed_setSlot ht (by simp) hsl ⟨hg, hret, Or.inl ⟨rfl, hown⟩⟩ rfl rfl rfl
  · rw [slot?_setSlot]
    split
    · rename_i h
      obtain ⟨-, rfl, -⟩ := h
      rw [hsl]
      rfl
    · rfl
  · have := sum_domains_setSlot_process hsl { x with record := r } g
    simp only [hown, hown', ite_true] at this
    exact this
  · rcases (mem_domains_setSlot_process hsl _).1 hd with ⟨hd, hdk⟩ | ⟨-, rfl⟩
    · refine Or.inl ⟨hd, fun ho => hdk ?_⟩
      rw [release_domain_eq_of_owner ht hd hD ho]
    · exact Or.inr rfl

/-- Facts of an `OwnerRecordStep` on what a process slot holds. -/
theorem ownerRecordStep_any {t t' : ObjectTable} {D₀ : Domain} {r : QuotaRecord}
    (h : OwnerRecordStep t t' D₀ r) (i : Nat) :
    (t'.slot? .process i).any (·.owner?.isSome) = (t.slot? .process i).any (·.owner?.isSome) := by
  have := h.2.2.2.1 i
  revert this
  cases t'.slot? .process i <;> cases t.slot? .process i <;> simp_all

/-- Sums over the live domains of a function of their slot numbers are kept by
an `OwnerRecordStep`. -/
theorem ownerRecordStep_sum_slot {t t' : ObjectTable} {D₀ : Domain} {r : QuotaRecord}
    (h : OwnerRecordStep t t' D₀ r) (f : Nat → Nat) :
    (t'.domains.map fun d => d.slot.elim 0 f).sum = (t.domains.map fun d => d.slot.elim 0 f).sum := by
  have e : ∀ u : ObjectTable, (u.domains.map fun d => d.slot.elim 0 f) =
      (u.domains.map (·.slot)).map fun o => o.elim 0 f := fun u => by
    simp [List.map_map, Function.comp_def]
  rw [e, h.2.2.2.2.2.2.1, ← e]

/-! ## The release of a slot on the table -/

/-- The table with a slot and the counts of its pool replaced as `releaseCopy`
gives: well-formed, the slot allocated before and holding no owner and the
record of 0 after. -/
theorem release_table {t : ObjectTable} {p : Pool} {j : Nat} {r : ObjectRef} {x s' : Slot}
    {c' : Counts} (ht : t.WellFormed) (hsl : t.slot? p j = some x)
    (h : ObjectTable.releaseCopy p r x (t.counts p) = .ok (s', c')) :
    ((t.setSlot p j s').setCounts p c').WellFormed ∧ x.owner?.isSome = true ∧ s'.owner? = none ∧
      s'.record = .zero ∧ p ≠ .deviceDirectory ∧ (p = .process → x.record.onlyTables = true) := by
  obtain ⟨hlive, hpd, hot, hcase⟩ := releaseCopy_ok h
  obtain ⟨hg, -, -⟩ := wf_shaped ht hsl
  have hown : x.owner?.isSome = true := ((liveAt_iff x _).1 hlive).1
  have hgl := UInt64.toNat_lt x.generation
  rcases hcase with ⟨hlt, rfl, rfl⟩ | ⟨hge, rfl, rfl⟩
  · refine ⟨?_, hown, rfl, rfl, hpd, hot⟩
    refine wellFormed_setSlot_setCounts ht hpd hsl ⟨?_, by simp [Slot.isRetired], Or.inr rfl⟩ ?_
    · rw [UInt64.toNat_add, UInt64.toNat_one,
        Nat.mod_eq_of_lt (by simp [GENERATION_MAX] at hlt; omega)]
      omega
    · rw [tally_set (slot?_eq_some_iff.1 hsl).2, ← wf_counts ht]
      rcases x with ⟨_ | _ | _, g, rec⟩ <;> simp_all [Slot.isFree, Slot.owner?, Slot.isRetired,
        ObjectTable.counts]
  · refine ⟨?_, hown, rfl, rfl, hpd, hot⟩
    refine wellFormed_setSlot_setCounts ht hpd hsl ⟨hg, fun _ => ?_, Or.inr rfl⟩ ?_
    · simp only [GENERATION_MAX] at hge ⊢; omega
    · rw [tally_set (slot?_eq_some_iff.1 hsl).2, ← wf_counts ht]
      rcases x with ⟨_ | _ | _, g, rec⟩ <;> simp_all [Slot.isFree, Slot.owner?, Slot.isRetired,
        ObjectTable.counts]

/-- What a domain owns reads, of the owners of the pools, only the slots that
its owner owns. -/
theorem release_owned_frame {s s' : Kernel} {d : Domain}
    (ho : ∀ p, s'.table.ownedIn p d.owner = s.table.ownedIn p d.owner) (hh : s'.held = s.held)
    (htp : s'.table.caps.tablePool = s.table.caps.tablePool) (j : Item) :
    s'.owned d j = s.owned d j := by
  cases j <;> simp [Kernel.owned, Kernel.heldAt, ho, hh, htp]

/-- What a domain owns reads its owner and its slot number, not its record. -/
theorem release_owned_record (s : Kernel) (d : Domain) (r : QuotaRecord) (j : Item) :
    s.owned { d with record := r } j = s.owned d j := by
  cases j <;> rfl

/-- The release of the endpoint or notification of slot `j`, owned by `o`,
and the credit of one object to the record of the owner's domain `D₀`: the
state keeps well-formedness and every functional invariant. -/
theorem releaseObject_core {s s₁ : Kernel} {k : SimpleKind} {j : Nat} {r : ObjectRef}
    {x s' : Slot} {c' : Counts} {o : Owner} {D₀ : Domain} {cls : AllocClass} {r' : QuotaRecord}
    {T : ObjectTable} (hs : s.WellFormed) (hh : s.Holds)
    (hsl : s.table.slot? k.pool j = some x) (hxo : x.owner? = some o)
    (hrc : ObjectTable.releaseCopy k.pool r x (s.table.counts k.pool) = .ok (s', c'))
    (hDo : D₀.owner = o) (hcr : D₀.record.credit k.item 1 cls = .ok r')
    (hT : OwnerRecordStep ((s.table.setSlot k.pool j s').setCounts k.pool c') T D₀ r')
    (ht₁ : s₁.table = T) (hh₁ : s₁.held = s.held) (hb₁ : s₁.booted = s.booted)
    (hr₁ : s₁.rootStart = s.rootStart) : s₁.WellFormed ∧ s₁.Holds := by
  obtain ⟨hwf, -, hs'o, -, -, -⟩ := release_table hs.1 hsl hrc
  have hT' := hT
  obtain ⟨hcaps, hTwf, hTo, -, hD₀, hTmo, -, hTsum, hTmem⟩ := hT'
  have hkp : k.pool ≠ .process := by cases k <;> simp [SimpleKind.pool]
  have hd₁ : ((s.table.setSlot k.pool j s').setCounts k.pool c').domains = s.table.domains := by
    rw [domains_setCounts, domains_setSlot_ne _ _ _ hkp]
  have ho₁ : ∀ q, q ≠ k.pool →
      ((s.table.setSlot k.pool j s').setCounts k.pool c').ownersIn q = s.table.ownersIn q :=
    fun q hq => by rw [ownersIn_setCounts, ownersIn_setSlot_ne _ _ _ hq]
  have hO : ∀ q o', s₁.table.ownedIn q o' =
      s.table.ownedIn q o' - (if q = k.pool ∧ o' = o then 1 else 0) := by
    intro q o'
    have e : s₁.table.ownedIn q o' =
        ((s.table.setSlot k.pool j s').setCounts k.pool c').ownedIn q o' := by
      simp only [ObjectTable.ownedIn, ht₁, hTo]
    rw [e]
    by_cases hq : q = k.pool
    · subst hq
      have e₂ : ((s.table.setSlot k.pool j s').setCounts k.pool c').ownedIn k.pool o' =
          (s.table.setSlot k.pool j s').ownedIn k.pool o' := by simp [ObjectTable.ownedIn]
      rw [e₂, ownedIn_setSlot hsl, hs'o, hxo]
      by_cases ho' : o' = o
      · subst ho'; simp
      · simp [ho', Ne.symm ho']
    · simp only [ObjectTable.ownedIn, ho₁ q hq, hq, false_and, ite_false, Nat.sub_zero]
  have hO1 : 1 ≤ s.table.ownedIn k.pool o := ownedIn_le_of_slot? hsl hxo
  have hA : ∀ q, s₁.table.allocatedIn q =
      s.table.allocatedIn q - (if q = k.pool then 1 else 0) := by
    intro q
    have e : s₁.table.allocatedIn q =
        ((s.table.setSlot k.pool j s').setCounts k.pool c').allocatedIn q := by
      rw [allocatedIn_eq_length, allocatedIn_eq_length, ht₁, hTo]
    rw [e]
    by_cases hq : q = k.pool
    · subst hq
      have e₂ : ((s.table.setSlot k.pool j s').setCounts k.pool c').allocatedIn k.pool =
          (s.table.setSlot k.pool j s').allocatedIn k.pool := by
        rw [allocatedIn_eq_length, allocatedIn_eq_length, ownersIn_setCounts]
      rw [e₂, allocatedIn_setSlot hsl, hs'o]
      simp [hxo]
    · rw [allocatedIn_eq_length, allocatedIn_eq_length, ho₁ q hq, ite_eq_right hq, Nat.sub_zero]
  have hA1 : 1 ≤ s.table.allocatedIn k.pool := allocatedIn_le_of_slot? hsl (by simp [hxo])
  have hcaps₁ : s₁.table.caps = s.table.caps := by rw [ht₁, hcaps]; simp
  have hD₀s : D₀ ∈ s.table.domains := hd₁ ▸ hD₀
  have hheld : ∀ m, s₁.heldAt m = s.heldAt m := fun m => by simp [Kernel.heldAt, hh₁]
  obtain ⟨hOL, hTM, hHL, hGF, hRW, hUO, hUA, hLC⟩ := hh
  have hrw : r'.WithinLimits := credit_withinLimits (hRW D₀ hD₀s) hcr
  have hkpt : k.pool ≠ .thread := by cases k <;> simp [SimpleKind.pool]
  have hkpg : k.pool ≠ .deviceGrant := by cases k <;> simp [SimpleKind.pool]
  refine ⟨kernel_wellFormed_frame hs (ht₁ ▸ hTwf hwf) hcaps₁ (by rw [hh₁])
      (fun hb => ⟨by rwa [hb₁] at hb, hr₁⟩), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- OwnersLive
    intro p hp o' ho'
    rw [ht₁, hTmo, hd₁]
    rw [ht₁, hTo] at ho'
    apply hOL p hp o'
    by_cases hq : p = k.pool
    · subst hq
      have h₁ := hO k.pool o'
      simp only [ObjectTable.ownedIn, ht₁, hTo] at h₁
      have h₂ : 0 < List.count o' (((s.table.setSlot k.pool j s').setCounts k.pool c').ownersIn k.pool) :=
        List.count_pos_iff.2 ho'
      exact List.count_pos_iff.1 (by omega)
    · rwa [ho₁ p hq] at ho'
  · -- ThreadsMatchProcesses
    refine threadsMatchProcesses_frame hTM ?_ ?_
    · rw [ht₁, hTo, ho₁ _ (Ne.symm hkp)]
    · rw [ht₁, hTo, ho₁ _ (Ne.symm hkpt)]
  · -- HeldOnlyLive
    refine heldOnlyLive_frame hHL hh₁ (fun i => ?_)
    rw [ht₁, ownerRecordStep_any hT, slot?_setCounts, slot?_setSlot_ne _ (Or.inl (Ne.symm hkp))]
  · -- GrantsFree
    exact grantsFree_frame hGF (by rw [ht₁, hTo, ho₁ _ (Ne.symm hkpg)])
  · -- RecordsWithinLimits
    refine recordsWithinLimits_frame hRW (fun d hd => ?_)
    rw [ht₁] at hd
    rcases hTmem d hd with ⟨hd, -⟩ | rfl
    · exact Or.inl (hd₁ ▸ hd)
    · exact Or.inr hrw
  · -- UsagesOwned
    intro d hd j hj
    rw [ht₁] at hd
    rcases hTmem d hd with ⟨hd, hne⟩ | rfl
    · rw [hd₁] at hd
      rw [release_owned_frame (s := s) (fun q => by
          rw [hO, ite_eq_right (fun h => hne (hDo ▸ h.2)), Nat.sub_zero]) hh₁ (by rw [hcaps₁])]
      exact hUO d hd j hj
    · rw [release_owned_record]
      have h₁ := hUO D₀ hD₀s j hj
      have h₂ := (credit_get hcr j).2.1
      have hm : ∀ m, D₀.slot = some m → s₁.heldAt m = s.heldAt m := fun m _ => hheld m
      have hO' := hO
      cases k <;> cases j <;>
        simp [Kernel.owned, hO', SimpleKind.pool, SimpleKind.item, hheld, hcaps₁, hDo] at h₁ h₂ hO1 ⊢ <;>
        omega
  · -- UsagesAllocated
    intro j hj
    have hold := hUA j hj
    have hsum := hTsum (fun d => (d.record.get j).used)
    have h₂ := (credit_get hcr j).2.1
    have hS : ∀ f : Nat → Nat, (s₁.table.domains.map fun d => d.slot.elim 0 f).sum =
        (s.table.domains.map fun d => d.slot.elim 0 f).sum := fun f => by
      rw [ht₁, ownerRecordStep_sum_slot hT, hd₁]
    rw [hd₁] at hsum
    rw [← ht₁] at hsum
    cases k <;> cases j <;>
      simp [Kernel.allocatedFor, hA, hheld, hS, hcaps₁, SimpleKind.pool, SimpleKind.item] at hold hsum h₂ hA1 ⊢ <;>
      omega
  · -- LimitsConserved
    intro i hi
    have hsum := hTsum (fun d => (d.record.get i.item).limit.toNat)
    have h₂ := (credit_get hcr i.item).1
    simp only [h₂] at hsum
    rw [hd₁] at hsum
    rw [ht₁, hr₁]
    have := hLC i hi
    omega

/-! ## The transition -/

/-- The write set of `Kernel.releaseObject` up to the credit of the owner:
the slot of the reference allocated for its owner `o` and released on its
copy, and the record of the owner's domain `D₀` credited with one object. -/
theorem releaseObject_mid {s : Kernel} {r : ObjectRef} {k : SimpleKind} {cls : AllocClass}
    {x : Slot} {o : Owner} {ok : Key} {extra : List Key} {ws₀ ws₁ ws₂ : WriteSet}
    (hs : s.WellFormed) (hx : s.table.resolve r k.kind = .ok x) (hxo : x.owner? = some o)
    (hok : s.table.recordKey o = .ok ok)
    (hws₀ : WriteSet.empty.stageAll s.table
      ([.slot k.pool r.slot.toNat, .counts k.pool, ok] ++ extra) = .ok ws₀)
    (hws₁ : s.table.release ws₀ r k.kind = .ok ws₁)
    (hws₂ : ws₁.withRecord ok (·.credit k.item 1 cls) = .ok ws₂) :
    ∃ s₂ c₂ D₀ r', s.table.slot? k.pool r.slot.toNat = some x ∧
      ObjectTable.releaseCopy k.pool r x (s.table.counts k.pool) = .ok (s₂, c₂) ∧
      D₀.owner = o ∧ D₀.record.credit k.item 1 cls = .ok r' ∧
      OwnerRecordStep ((s.table.setSlot k.pool r.slot.toNat s₂).setCounts k.pool c₂)
        (ws₂.result s.table) D₀ r' ∧ ws₂.WellFormed s.table := by
  obtain ⟨P, hP, -, hsl, -⟩ := resolve_ok hx
  have hPk : P = k.pool := by
    cases k <;> simp [SimpleKind.kind, SimpleKind.pool, Kind.pool?] at hP ⊢ <;> exact hP.symm
  subst hPk
  have hkp : k.pool ≠ .process := by cases k <;> simp [SimpleKind.pool]
  obtain ⟨hw₀, hres₀, -, hfind₀⟩ := stageAll_empty hws₀
  have hfj : ws₀.find? (.slot k.pool r.slot.toNat) = some (.slot x) := by
    rw [hfind₀ _ (by simp)]; exact congrArg some (item_slot_iff.2 hsl)
  obtain ⟨Q, y, c, s₂, c₂, hQ, -, -, hy, hc, hrc, hws₁e, hw₁, hres₁⟩ := release_result hw₀ hws₁
  have hQk : Q = k.pool := by rw [hP] at hQ; exact (Option.some.inj hQ).symm
  subst hQk
  have hyx : y = x := by
    rw [ws_slot?_eq_some, hfj] at hy; cases hy; rfl
  subst hyx
  have hcc : c = s.table.counts k.pool := by
    rw [ws_counts?_eq_some, hfind₀ _ (by simp)] at hc; cases hc; rfl
  subst hcc
  rw [hres₀] at hres₁
  obtain ⟨hwf₁, -, -, -, -, -⟩ := release_table hs.1 hsl hrc
  obtain ⟨r₀, r', hr₀, hcr, rfl⟩ := withRecord_ok hws₂
  have hok' : ok = .kernel ∨ ∃ m, ok = .slot .process m := by
    rcases recordKey_ok hok with ⟨-, rfl⟩ | ⟨ro, xo, -, -, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨_, rfl⟩
  have hfok : ws₁.find? ok = some (s.table.item ok) := by
    have hk₁ : ok ≠ .counts k.pool := by rcases hok' with rfl | ⟨m, rfl⟩ <;> simp
    have hk₂ : ok ≠ .slot k.pool r.slot.toNat := by
      rcases hok' with rfl | ⟨m, rfl⟩
      · simp
      · simp [Ne.symm hkp]
    rw [hws₁e, find?_update_ne _ hk₁, find?_update_ne _ hk₂]
    exact hfind₀ _ (by simp)
  have hokm : ok ∈ ws₁.keys := find?_isSome_iff.1 (by simp [hfok])
  refine ⟨s₂, c₂, ?_⟩
  suffices hD : ∃ D₀ : Domain, D₀.owner = o ∧ D₀.record.credit k.item 1 cls = .ok r' ∧
      OwnerRecordStep ((s.table.setSlot k.pool r.slot.toNat s₂).setCounts k.pool c₂)
        ((ws₁.setRecord ok r').result s.table) D₀ r' by
    obtain ⟨D₀, h₁, h₂, h₃⟩ := hD
    exact ⟨D₀, r', hsl, hrc, h₁, h₂, h₃, setRecord_wellFormed hw₁ ok r'⟩
  rcases recordKey_ok hok with ⟨rfl, rfl⟩ | ⟨ro, xo, rfl, hro, rfl⟩
  · have hf : ws₁.find? .kernel = some (.record s.table.kernel) := hfok
    have hr₀' : r₀ = s.table.kernel := by
      rw [ws_record?_eq_some, hf] at hr₀
      rcases hr₀ with ⟨-, h₁⟩ | ⟨i, y, h₁, -, -⟩
      · cases h₁; rfl
      · cases h₁
    subst hr₀'
    refine ⟨⟨.kernel, s.table.kernel, none⟩, rfl, hcr, ?_⟩
    rw [setRecord_kernel hf, result_update hw₁ hokm rfl, hres₁]
    have := ownerRecordStep_kernel ((s.table.setSlot k.pool r.slot.toNat s₂).setCounts k.pool c₂) r'
    simp only [setCounts_kernel, setSlot_kernel] at this
    exact this
  · obtain ⟨Q, hQ, -, hxsl, hxlive⟩ := resolve_ok hro
    simp only [Kind.pool?, Option.some.injEq] at hQ
    subst hQ
    have hf : ws₁.find? (.slot .process ro.slot.toNat) = some (.slot xo) := by
      rw [hfok]; exact congrArg some (item_slot_iff.2 hxsl)
    have hr₀' : r₀ = xo.record := by
      rw [ws_record?_eq_some, hf] at hr₀
      rcases hr₀ with ⟨h₁, -⟩ | ⟨i, y, -, h₁, h₂⟩
      · cases h₁
      · cases h₁; exact h₂.symm
    subst hr₀'
    have hxown := ((liveAt_iff _ _).1 hxlive).1
    have hxsl₁ : ((s.table.setSlot k.pool r.slot.toNat s₂).setCounts k.pool c₂).slot? .process
        ro.slot.toNat = some xo := by
      rw [slot?_setCounts, slot?_setSlot_ne _ (Or.inl (Ne.symm hkp)), hxsl]
    refine ⟨⟨.process (((s.table.setSlot k.pool r.slot.toNat s₂).setCounts k.pool c₂).processRef
      ro.slot.toNat xo), xo.record, some ro.slot.toNat⟩, ?_, hcr, ?_⟩
    · simp only [processRef_setCounts, processRef_setSlot]
      rw [processRef_of_resolve hro]
    · rw [setRecord_process hf, result_update hw₁ hokm
        (by simpa [Copy.fits] using fits_of_find? hw₁ hf), hres₁]
      exact ownerRecordStep_process hwf₁ hxsl₁ hxown r'

/-- `Kernel.releaseObject` that succeeds: the slot of the reference allocated
for its owner `o` and released on its copy, the record of the owner's domain
`D₀` credited with one object, and, with a holder, the record of the holder's
live process slot credited with one capability slot and its abstract count
decreased by one. -/
theorem releaseObject_ok {s s' : Kernel} {r : ObjectRef} {k : SimpleKind} {cls : AllocClass}
    {holder : Option ObjectRef} {armed : Bool} (hs : s.WellFormed)
    (h : s.releaseObject r k cls holder armed = .ok s') :
    ∃ x s₂ c₂ o D₀ r' T a, s.table.slot? k.pool r.slot.toNat = some x ∧ x.owner? = some o ∧
      ObjectTable.releaseCopy k.pool r x (s.table.counts k.pool) = .ok (s₂, c₂) ∧
      D₀.owner = o ∧ D₀.record.credit k.item 1 cls = .ok r' ∧
      OwnerRecordStep ((s.table.setSlot k.pool r.slot.toNat s₂).setCounts k.pool c₂) T D₀ r' ∧
      (match holder with
        | none => s' = { s with table := T, audit := a }
        | some hd => ∃ y r'', T.slot? .process hd.slot.toNat = some y ∧ y.owner?.isSome = true ∧
            y.record.credit .capabilitySlots 1 .ordinary = .ok r'' ∧
            s' = ({ s with
              table := T.setSlot .process hd.slot.toNat { y with record := r'' }
              audit := a } : Kernel).changeHeld hd.slot.toNat (·.sub .capabilitySlots 1)) := by
  simp only [Kernel.releaseObject] at h
  rw [except_bind_ok] at h; obtain ⟨x, hx, h⟩ := h
  split at h
  case h_2 => exact absurd h (by simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind])
  rename_i o hxo
  rw [except_bind_ok] at h; obtain ⟨o', ho', h⟩ := h
  rw [except_pure_ok] at ho'
  subst ho'
  rw [except_bind_ok] at h; obtain ⟨ok, hok, h⟩ := h
  cases holder with
  | none =>
    simp only at h
    rw [except_bind_ok] at h; obtain ⟨hk, hhk, h⟩ := h
    rw [except_pure_ok] at hhk
    subst hhk
    rw [except_bind_ok] at h; obtain ⟨ws₀, hws₀, h⟩ := h
    rw [except_bind_ok] at h; obtain ⟨ws₁, hws₁, h⟩ := h
    rw [except_bind_ok] at h; obtain ⟨ws₂, hws₂, h⟩ := h
    simp only at h
    rw [except_bind_ok] at h; obtain ⟨ws₃, hws₃, h⟩ := h
    rw [except_pure_ok] at hws₃
    subst hws₃
    rw [except_bind_ok] at h; obtain ⟨s₁, hs₁, h⟩ := h
    rw [except_pure_ok] at h
    obtain ⟨s₂, c₂, D₀, r', hsl, hrc, hDo, hcr, hstep, -⟩ :=
      releaseObject_mid hs hx hxo hok hws₀ hws₁ hws₂
    obtain ⟨-, rfl⟩ := commitWith_ok hs₁
    exact ⟨x, s₂, c₂, o, D₀, r', _, _, hsl, hxo, hrc, hDo, hcr, hstep, h.symm⟩
  | some hd =>
    simp only at h
    rw [except_bind_ok] at h; obtain ⟨xh, hxh, h⟩ := h
    rw [except_bind_ok] at h; obtain ⟨hk, hhk, h⟩ := h
    rw [except_pure_ok] at hhk
    subst hhk
    rw [except_bind_ok] at h; obtain ⟨ws₀, hws₀, h⟩ := h
    rw [except_bind_ok] at h; obtain ⟨ws₁, hws₁, h⟩ := h
    rw [except_bind_ok] at h; obtain ⟨ws₂, hws₂, h⟩ := h
    simp only at h
    rw [except_bind_ok] at h; obtain ⟨ws₃, hws₃, h⟩ := h
    rw [except_bind_ok] at h; obtain ⟨s₁, hs₁, h⟩ := h
    rw [except_pure_ok] at h
    obtain ⟨s₂, c₂, D₀, r', hsl, hrc, hDo, hcr, hstep, hw₂⟩ :=
      releaseObject_mid hs hx hxo hok hws₀ hws₁ hws₂
    obtain ⟨-, rfl⟩ := commitWith_ok hs₁
    have hkp : k.pool ≠ .process := by cases k <;> simp [SimpleKind.pool]
    obtain ⟨ry, r'', hry, hcr2, rfl⟩ := withRecord_ok hws₃
    rw [ws_record?_eq_some] at hry
    rcases hry with ⟨h₁, -⟩ | ⟨i, y, h₁, hfy, rfl⟩
    · cases h₁
    · cases h₁
      have hys : (ws₂.result s.table).slot? .process hd.slot.toNat = some y :=
        item_slot_iff.1 (item_result hw₂ hfy)
      obtain ⟨Q, hQ, -, hxhsl, hxhlive⟩ := resolve_ok hxh
      simp only [Kind.pool?, Option.some.injEq] at hQ
      subst hQ
      have hyo : y.owner? = xh.owner? := by
        have := hstep.2.2.2.1 hd.slot.toNat
        rw [hys, slot?_setCounts, slot?_setSlot_ne _ (Or.inl (Ne.symm hkp)), hxhsl] at this
        simpa using this
      rw [setRecord_process hfy, result_update hw₂ (find?_isSome_iff.1 (by simp [hfy]))
        (by simpa [Copy.fits] using fits_of_find? hw₂ hfy)] at h
      exact ⟨x, s₂, c₂, o, D₀, r', _, _, hsl, hxo, hrc, hDo, hcr, hstep, y, r'', hys,
        by rw [hyo]; exact ((liveAt_iff _ _).1 hxhlive).1, hcr2, h.symm⟩

/-- The release of an endpoint or a notification keeps the state
well-formed. -/
theorem releaseObject_wellFormed {s s' : Kernel} {r : ObjectRef} {k : SimpleKind}
    {cls : AllocClass} {holder : Option ObjectRef} {armed : Bool} (hs : s.WellFormed)
    (h : s.apply (.releaseObject r k cls holder armed) = some (.ok s')) : s'.WellFormed := by
  rw [apply_releaseObject_ok] at h
  obtain ⟨x, s₂, c₂, o, D₀, r', T, a, hsl, -, hrc, -, -, hstep, hfin⟩ := releaseObject_ok hs h.2
  obtain ⟨hwf, -, -, -, -, -⟩ := release_table hs.1 hsl hrc
  have hT : T.WellFormed := hstep.2.1 hwf
  have hc : T.caps = s.table.caps := by rw [hstep.1]; simp
  cases holder with
  | none =>
    simp only at hfin
    subst hfin
    exact kernel_wellFormed_frame hs hT hc rfl (fun hb => ⟨hb, rfl⟩)
  | some hd =>
    obtain ⟨y, r'', hys, hyo, -, rfl⟩ := hfin
    obtain ⟨hg, hret, -⟩ := wf_shaped hT hys
    have ht := wellFormed_setSlot (s' := { y with record := r'' }) hT (by simp) hys
      ⟨hg, hret, Or.inl ⟨rfl, hyo⟩⟩ rfl rfl rfl
    exact kernel_wellFormed_frame hs ht (by simp [hc]) (by simp) (fun hb => ⟨hb, rfl⟩)

/-- The release of an endpoint or a notification keeps the state well-formed
and every functional invariant. -/
theorem releaseObject_holds {s s' : Kernel} {r : ObjectRef} {k : SimpleKind} {cls : AllocClass}
    {holder : Option ObjectRef} {armed : Bool} :
    s.WellFormed → s.Holds → s.apply (.releaseObject r k cls holder armed) = some (.ok s') →
      s'.WellFormed ∧ s'.Holds := by
  intro hs hh h
  rw [apply_releaseObject_ok] at h
  obtain ⟨x, s₂, c₂, o, D₀, r', T, a, hsl, hxo, hrc, hDo, hcr, hstep, hfin⟩ :=
    releaseObject_ok hs h.2
  have hcore := releaseObject_core (s₁ := { s with table := T, audit := a }) hs hh hsl hxo hrc
    hDo hcr hstep rfl rfl rfl rfl
  cases holder with
  | none =>
    simp only at hfin
    subst hfin
    exact hcore
  | some hd =>
    obtain ⟨y, r'', hys, hyo, hcr2, rfl⟩ := hfin
    exact count_credit_holds (s := { s with table := T, audit := a }) (i := .capabilitySlots)
      (n := 1) hcore.1 hcore.2 hys hyo rfl rfl rfl rfl hcr2

end Krepi.Proofs.Objects
