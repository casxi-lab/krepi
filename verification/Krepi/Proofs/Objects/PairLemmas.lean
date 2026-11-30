module

public import Krepi.SpecProperties.Objects.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Objects.TableLemmas
import Krepi.Proofs.Objects.QuotaLemmas
import Krepi.Proofs.Objects.WriteSetLemmas
import Krepi.Proofs.Objects.HoldsLemmas
import Krepi.Proofs.Objects.OccupyLemmas

/-!
# Objects: lemmas about the creation of a process and its thread

Lemmas, for general tables, buffers and states, that the proofs of the boot
of the root and of `spawn` share; both occupy a free process slot and a free
thread slot for one owner and then change the record of the new process:

- the quota entries on the copy of a process slot or of the record of the
  kernel domain in a buffer (`setRecord_process_spec`, `withRecord_process`,
  `withRecord_kernel`, `withRecords_process`), and on two tracked process
  slots whose buffer writes back to a table with both slots replaced
  (`pair_setRecord_fst`, `pair_setRecord_snd`, `pair_withRecord_fst`,
  `pair_withRecord_snd`, `pair_withRecords`);
- the table after the occupation of the pair (`pair_table`): its process
  slots, live domains, sums over them, owners and allocated slots;
- the table after new records in two allocated process slots
  (`pair_records`);
- each owner owns as many threads as processes, owners of no slot included
  (`threads_eq_processes`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Objects

open Krepi.Spec.Objects Krepi.SpecProperties.Objects

/-! ## Quota entries on the copies of a buffer -/

/-- A new record in the copy of a process slot: the buffer stays well-formed,
the copy holds the record, every other copy is kept, and the buffer writes
back the slot with the new record. -/
theorem setRecord_process_spec {ws : WriteSet} {t : ObjectTable} {i : Nat} {x : Slot}
    (hw : ws.WellFormed t) (hx : ws.find? (.slot .process i) = some (.slot x)) (r : QuotaRecord) :
    (ws.setRecord (.slot .process i) r).WellFormed t ∧
      (ws.setRecord (.slot .process i) r).find? (.slot .process i) =
        some (.slot { x with record := r }) ∧
      (∀ k, k ≠ .slot .process i → (ws.setRecord (.slot .process i) r).find? k = ws.find? k) ∧
      (ws.setRecord (.slot .process i) r).result t =
        (ws.result t).setSlot .process i { x with record := r } := by
  have hmem : Key.slot .process i ∈ ws.keys := find?_isSome_iff.1 (by simp [hx])
  have hfit : Copy.fits t (.slot .process i) (.slot { x with record := r }) = true := by
    have := fits_of_find? hw hx
    simpa [Copy.fits] using this
  rw [setRecord_process hx]
  exact ⟨wellFormed_update hw hfit, find?_update_self _ hmem, fun k hk => find?_update_ne _ hk,
    by rw [result_update hw hmem hfit]; rfl⟩

/-- A quota entry on the copy of a process slot that succeeds. -/
theorem withRecord_process {ws ws' : WriteSet} {t : ObjectTable} {i : Nat} {x : Slot}
    {f : QuotaRecord → Except ObjectError QuotaRecord} (hw : ws.WellFormed t)
    (hx : ws.find? (.slot .process i) = some (.slot x))
    (h : ws.withRecord (.slot .process i) f = .ok ws') :
    ∃ r, f x.record = .ok r ∧ ws'.WellFormed t ∧
      ws'.find? (.slot .process i) = some (.slot { x with record := r }) ∧
      (∀ k, k ≠ .slot .process i → ws'.find? k = ws.find? k) ∧
      ws'.result t = (ws.result t).setSlot .process i { x with record := r } := by
  obtain ⟨q, r, hq, hf, rfl⟩ := withRecord_ok h
  have e : q = x.record := by
    rw [ws_record?_eq_some] at hq
    rcases hq with ⟨h', -⟩ | ⟨_, y, -, hy, rfl⟩
    · cases h'
    · rw [hx] at hy; cases hy; rfl
  subst e
  exact ⟨r, hf, setRecord_process_spec hw hx r⟩

/-- A quota entry on the copy of the record of the kernel domain that
succeeds. -/
theorem withRecord_kernel {ws ws' : WriteSet} {t : ObjectTable} {r₀ : QuotaRecord}
    {f : QuotaRecord → Except ObjectError QuotaRecord} (hw : ws.WellFormed t)
    (hx : ws.find? .kernel = some (.record r₀)) (h : ws.withRecord .kernel f = .ok ws') :
    ∃ r, f r₀ = .ok r ∧ ws'.WellFormed t ∧ ws'.find? .kernel = some (.record r) ∧
      (∀ k, k ≠ .kernel → ws'.find? k = ws.find? k) ∧
      ws'.result t = { ws.result t with kernel := r } := by
  obtain ⟨q, r, hq, hf, rfl⟩ := withRecord_ok h
  have e : q = r₀ := by
    rw [ws_record?_eq_some] at hq
    rcases hq with ⟨-, hy⟩ | ⟨_, y, h', -, -⟩
    · rw [hx] at hy; cases hy; rfl
    · cases h'
  subst e
  have hmem : Key.kernel ∈ ws.keys := find?_isSome_iff.1 (by simp [hx])
  rw [setRecord_kernel hx]
  exact ⟨r, hf, wellFormed_update hw rfl, find?_update_self _ hmem,
    fun k hk => find?_update_ne _ hk, by rw [result_update hw hmem rfl]; rfl⟩

/-- A quota entry of two records on the copies of two process slots that
succeeds. -/
theorem withRecords_process {ws ws' : WriteSet} {t : ObjectTable} {i j : Nat} {x y : Slot}
    {f : QuotaRecord → QuotaRecord → Except ObjectError (QuotaRecord × QuotaRecord)}
    (hw : ws.WellFormed t) (hx : ws.find? (.slot .process i) = some (.slot x))
    (hy : ws.find? (.slot .process j) = some (.slot y))
    (h : ws.withRecords (.slot .process i) (.slot .process j) f = .ok ws') :
    ∃ r₁ r₂, f x.record y.record = .ok (r₁, r₂) ∧ ws'.WellFormed t ∧
      ws'.find? (.slot .process i) = some (.slot { x with record := r₁ }) ∧
      ws'.find? (.slot .process j) = some (.slot { y with record := r₂ }) ∧
      ws'.result t =
        ((ws.result t).setSlot .process i { x with record := r₁ }).setSlot .process j
          { y with record := r₂ } := by
  obtain ⟨q₁, q₂, r₁, r₂, hq₁, hq₂, hne, hf, rfl⟩ := withRecords_ok h
  have e : ∀ {k : Nat} {z : Slot} {q : QuotaRecord}, ws.find? (.slot .process k) = some (.slot z) →
      ws.record? (.slot .process k) = some q → q = z.record := by
    intro k z q hz hq
    rw [ws_record?_eq_some] at hq
    rcases hq with ⟨h', -⟩ | ⟨_, w, -, hw', rfl⟩
    · cases h'
    · rw [hz] at hw'; cases hw'; rfl
  obtain rfl := e hx hq₁
  obtain rfl := e hy hq₂
  obtain ⟨hw₁, hx₁, ho₁, hr₁⟩ := setRecord_process_spec hw hx r₁
  have hy₁ : (ws.setRecord (.slot .process i) r₁).find? (.slot .process j) = some (.slot y) := by
    rw [ho₁ _ (Ne.symm hne)]; exact hy
  obtain ⟨hw₂, hy₂, ho₂, hr₂⟩ := setRecord_process_spec hw₁ hy₁ r₂
  exact ⟨r₁, r₂, hf, hw₂, by rw [ho₂ _ hne]; exact hx₁, hy₂, by rw [hr₂, hr₁]⟩

/-! ## Two tracked process slots -/

/-- A new record in the first of two tracked process slots. -/
theorem pair_setRecord_fst {ws : WriteSet} {t B : ObjectTable} {c p : Nat} {cs sp : Slot}
    {a b : QuotaRecord} (hcp : c ≠ p) (hw : ws.WellFormed t)
    (hc : ws.find? (.slot .process c) = some (.slot { cs with record := a }))
    (hp : ws.find? (.slot .process p) = some (.slot { sp with record := b }))
    (hr : ws.result t =
      (B.setSlot .process c { cs with record := a }).setSlot .process p { sp with record := b })
    (a' : QuotaRecord) :
    (ws.setRecord (.slot .process c) a').WellFormed t ∧
      (ws.setRecord (.slot .process c) a').find? (.slot .process c) =
        some (.slot { cs with record := a' }) ∧
      (ws.setRecord (.slot .process c) a').find? (.slot .process p) =
        some (.slot { sp with record := b }) ∧
      (ws.setRecord (.slot .process c) a').result t =
        (B.setSlot .process c { cs with record := a' }).setSlot .process p { sp with record := b } := by
  obtain ⟨hw₁, hc₁, ho₁, hr₁⟩ := setRecord_process_spec hw hc a'
  refine ⟨hw₁, hc₁, by rw [ho₁ _ (by simp [Ne.symm hcp])]; exact hp, ?_⟩
  rw [hr₁, hr, setSlot_comm _ _ _ (Or.inr (Ne.symm hcp)), setSlot_setSlot]

/-- A new record in the second of two tracked process slots. -/
theorem pair_setRecord_snd {ws : WriteSet} {t B : ObjectTable} {c p : Nat} {cs sp : Slot}
    {a b : QuotaRecord} (hcp : c ≠ p) (hw : ws.WellFormed t)
    (hc : ws.find? (.slot .process c) = some (.slot { cs with record := a }))
    (hp : ws.find? (.slot .process p) = some (.slot { sp with record := b }))
    (hr : ws.result t =
      (B.setSlot .process c { cs with record := a }).setSlot .process p { sp with record := b })
    (b' : QuotaRecord) :
    (ws.setRecord (.slot .process p) b').WellFormed t ∧
      (ws.setRecord (.slot .process p) b').find? (.slot .process c) =
        some (.slot { cs with record := a }) ∧
      (ws.setRecord (.slot .process p) b').find? (.slot .process p) =
        some (.slot { sp with record := b' }) ∧
      (ws.setRecord (.slot .process p) b').result t =
        (B.setSlot .process c { cs with record := a }).setSlot .process p { sp with record := b' } := by
  obtain ⟨hw₁, hp₁, ho₁, hr₁⟩ := setRecord_process_spec hw hp b'
  refine ⟨hw₁, by rw [ho₁ _ (by simp [hcp])]; exact hc, hp₁, ?_⟩
  rw [hr₁, hr, setSlot_setSlot]

/-- A quota entry on the first of two tracked process slots that succeeds. -/
theorem pair_withRecord_fst {ws ws' : WriteSet} {t B : ObjectTable} {c p : Nat} {cs sp : Slot}
    {a b : QuotaRecord} {f : QuotaRecord → Except ObjectError QuotaRecord} (hcp : c ≠ p)
    (hw : ws.WellFormed t)
    (hc : ws.find? (.slot .process c) = some (.slot { cs with record := a }))
    (hp : ws.find? (.slot .process p) = some (.slot { sp with record := b }))
    (hr : ws.result t =
      (B.setSlot .process c { cs with record := a }).setSlot .process p { sp with record := b })
    (h : ws.withRecord (.slot .process c) f = .ok ws') :
    ∃ a', f a = .ok a' ∧ ws'.WellFormed t ∧
      ws'.find? (.slot .process c) = some (.slot { cs with record := a' }) ∧
      ws'.find? (.slot .process p) = some (.slot { sp with record := b }) ∧
      ws'.result t =
        (B.setSlot .process c { cs with record := a' }).setSlot .process p { sp with record := b } := by
  obtain ⟨q, a', hq, hf, rfl⟩ := withRecord_ok h
  have e : q = a := by
    rw [ws_record?_eq_some] at hq
    rcases hq with ⟨h', -⟩ | ⟨_, y, -, hy, rfl⟩
    · cases h'
    · rw [hc] at hy; cases hy; rfl
  subst e
  exact ⟨a', hf, pair_setRecord_fst hcp hw hc hp hr a'⟩

/-- A quota entry on the second of two tracked process slots that succeeds. -/
theorem pair_withRecord_snd {ws ws' : WriteSet} {t B : ObjectTable} {c p : Nat} {cs sp : Slot}
    {a b : QuotaRecord} {f : QuotaRecord → Except ObjectError QuotaRecord} (hcp : c ≠ p)
    (hw : ws.WellFormed t)
    (hc : ws.find? (.slot .process c) = some (.slot { cs with record := a }))
    (hp : ws.find? (.slot .process p) = some (.slot { sp with record := b }))
    (hr : ws.result t =
      (B.setSlot .process c { cs with record := a }).setSlot .process p { sp with record := b })
    (h : ws.withRecord (.slot .process p) f = .ok ws') :
    ∃ b', f b = .ok b' ∧ ws'.WellFormed t ∧
      ws'.find? (.slot .process c) = some (.slot { cs with record := a }) ∧
      ws'.find? (.slot .process p) = some (.slot { sp with record := b' }) ∧
      ws'.result t =
        (B.setSlot .process c { cs with record := a }).setSlot .process p { sp with record := b' } := by
  obtain ⟨q, b', hq, hf, rfl⟩ := withRecord_ok h
  have e : q = b := by
    rw [ws_record?_eq_some] at hq
    rcases hq with ⟨h', -⟩ | ⟨_, y, -, hy, rfl⟩
    · cases h'
    · rw [hp] at hy; cases hy; rfl
  subst e
  exact ⟨b', hf, pair_setRecord_snd hcp hw hc hp hr b'⟩

/-- A quota entry of two records on two tracked process slots that
succeeds. -/
theorem pair_withRecords {ws ws' : WriteSet} {t B : ObjectTable} {c p : Nat} {cs sp : Slot}
    {a b : QuotaRecord} {f : QuotaRecord → QuotaRecord → Except ObjectError (QuotaRecord × QuotaRecord)}
    (hcp : c ≠ p) (hw : ws.WellFormed t)
    (hc : ws.find? (.slot .process c) = some (.slot { cs with record := a }))
    (hp : ws.find? (.slot .process p) = some (.slot { sp with record := b }))
    (hr : ws.result t =
      (B.setSlot .process c { cs with record := a }).setSlot .process p { sp with record := b })
    (h : ws.withRecords (.slot .process c) (.slot .process p) f = .ok ws') :
    ∃ a' b', f a b = .ok (a', b') ∧ ws'.WellFormed t ∧
      ws'.find? (.slot .process c) = some (.slot { cs with record := a' }) ∧
      ws'.find? (.slot .process p) = some (.slot { sp with record := b' }) ∧
      ws'.result t =
        (B.setSlot .process c { cs with record := a' }).setSlot .process p { sp with record := b' } := by
  obtain ⟨q₁, q₂, a', b', hq₁, hq₂, -, hf, rfl⟩ := withRecords_ok h
  have e : ∀ {k : Nat} {z : Slot} {q : QuotaRecord}, ws.find? (.slot .process k) = some (.slot z) →
      ws.record? (.slot .process k) = some q → q = z.record := by
    intro k z q hz hq
    rw [ws_record?_eq_some] at hq
    rcases hq with ⟨h', -⟩ | ⟨_, w, -, hw', rfl⟩
    · cases h'
    · rw [hz] at hw'; cases hw'; rfl
  obtain rfl := e hc hq₁
  obtain rfl := e hp hq₂
  obtain ⟨hw₁, hc₁, hp₁, hr₁⟩ := pair_setRecord_fst hcp hw hc hp hr a'
  exact ⟨a', b', hf, pair_setRecord_snd hcp hw₁ hc₁ hp₁ hr₁ b'⟩

/-! ## The table after the occupation of a pair -/

/-- The table after a free process slot `p` and a free thread slot `q` are
occupied by one owner: its process slots, its live domains with the new
process, sums over them, its owners and allocated slots, and its fields. -/
theorem pair_table {t : ObjectTable} (ht : t.WellFormed) {p q : Nat} {x y sp sq : Slot}
    {cp cq : Counts} {o : Owner} (hx : t.slot? .process p = some x) (hxf : x.isFree = true)
    (hy : t.slot? .thread q = some y) (hyf : y.isFree = true)
    (hsp : sp.owner? = some o) (hsq : sq.owner? = some o) {R : ObjectTable}
    (hR : R = (((t.setSlot .process p sp).setCounts .process cp).setSlot .thread q sq).setCounts
      .thread cq) :
    (∀ i, R.slot? .process i = if i = p then some sp else t.slot? .process i) ∧
      (∀ d, d ∈ R.domains ↔ d ∈ t.domains ∨ d = ⟨.process (t.processRef p sp), sp.record, some p⟩) ∧
      (∀ g : Domain → Nat, (R.domains.map g).sum =
        (t.domains.map g).sum + g ⟨.process (t.processRef p sp), sp.record, some p⟩) ∧
      (∀ r o', R.ownedIn r o' =
        t.ownedIn r o' + if (r = .process ∨ r = .thread) ∧ o' = o then 1 else 0) ∧
      (∀ r, R.allocatedIn r = t.allocatedIn r + if r = .process ∨ r = .thread then 1 else 0) ∧
      (∀ r o', o' ∈ R.ownersIn r → o' ∈ t.ownersIn r ∨ o' = o) ∧
      (∀ r, r ≠ .process → r ≠ .thread → R.ownersIn r = t.ownersIn r) ∧
      R.caps = t.caps ∧ R.kernel = t.kernel ∧ (∀ i z, R.processRef i z = t.processRef i z) := by
  have hsp' : sp.owner?.isSome = true := by rw [hsp]; rfl
  have hsq' : sq.owner?.isSome = true := by rw [hsq]; rfl
  have hy' : ((t.setSlot .process p sp).setCounts .process cp).slot? .thread q = some y := by
    rw [slot?_setCounts, slot?_setSlot_ne _ (Or.inl (by decide))]; exact hy
  have hd : R.domains = (t.setSlot .process p sp).domains := by
    rw [hR, domains_setCounts, domains_setSlot_ne _ _ _ (by decide), domains_setCounts]
  subst hR
  refine ⟨fun i => ?_, fun d => by rw [hd]; exact mem_domains_occupy ht hx hxf hsp',
    fun g => by rw [hd]; exact sum_domains_occupy hx hxf hsp' g, fun r o' => ?_, fun r => ?_,
    fun r o' ho => ?_, fun r h₁ h₂ => ?_, by simp, by simp, fun i z => by simp⟩
  · rw [slot?_setCounts, slot?_setSlot_ne _ (Or.inl (by decide)), slot?_setCounts, slot?_setSlot]
    by_cases hi : i = p
    · subst hi; simp [hx]
    · simp [hi]
  · rw [ownedIn_setCounts, ownedIn_setSlot_free hy' hyf, ownedIn_setCounts,
      ownedIn_setSlot_free hx hxf, hsp, hsq]
    by_cases ho : o' = o
    · subst ho; cases r <;> simp
    · have ho' : o ≠ o' := Ne.symm ho
      cases r <;> simp [ho, ho']
  · rw [allocatedIn_setCounts, allocatedIn_setSlot_free hy' hyf, allocatedIn_setCounts,
      allocatedIn_setSlot_free hx hxf, hsp', hsq']
    cases r <;> simp
  · rw [ownersIn_setCounts] at ho
    rcases mem_ownersIn_setSlot ho with ho | ho
    · rw [ownersIn_setCounts] at ho
      rcases mem_ownersIn_setSlot ho with ho | ho
      · exact Or.inl ho
      · rw [hsp] at ho; exact Or.inr (Option.some.inj ho).symm
    · rw [hsq] at ho; exact Or.inr (Option.some.inj ho).symm
  · rw [ownersIn_setCounts, ownersIn_setSlot_ne _ _ _ h₂, ownersIn_setCounts,
      ownersIn_setSlot_ne _ _ _ h₁]

/-! ## The table after new records in two process slots -/

/-- The table after new records in two allocated process slots `c` and `p`:
its process slots, its live domains, sums over them, and the owners and slot
numbers that it keeps. -/
theorem pair_records {R : ObjectTable} {c p : Nat} {cs sp : Slot} (hcp : c ≠ p)
    (hc : R.slot? .process c = some cs) (hco : cs.owner?.isSome = true)
    (hp : R.slot? .process p = some sp) (hpo : sp.owner?.isSome = true) (a b : QuotaRecord)
    {T : ObjectTable}
    (hT : T = (R.setSlot .process c { cs with record := a }).setSlot .process p
      { sp with record := b }) :
    (∀ i, T.slot? .process i = if i = p then some { sp with record := b }
      else if i = c then some { cs with record := a } else R.slot? .process i) ∧
      (∀ d, d ∈ T.domains ↔ (d ∈ R.domains ∧ d.slot ≠ some c ∧ d.slot ≠ some p) ∨
        d = ⟨.process (R.processRef c cs), a, some c⟩ ∨
        d = ⟨.process (R.processRef p sp), b, some p⟩) ∧
      (∀ g : Domain → Nat, (T.domains.map g).sum + g ⟨.process (R.processRef c cs), cs.record,
          some c⟩ +
          g ⟨.process (R.processRef p sp), sp.record, some p⟩ =
        (R.domains.map g).sum + g ⟨.process (R.processRef c cs), a, some c⟩ +
          g ⟨.process (R.processRef p sp), b, some p⟩) ∧
      (∀ r, T.ownersIn r = R.ownersIn r) ∧ T.domains.map (·.owner) = R.domains.map (·.owner) ∧
      T.domains.map (·.slot) = R.domains.map (·.slot) ∧ T.caps = R.caps := by
  have hp₁ : (R.setSlot .process c { cs with record := a }).slot? .process p = some sp := by
    rw [slot?_setSlot_ne _ (Or.inr (Ne.symm hcp))]; exact hp
  have hpr : (R.setSlot .process c { cs with record := a }).processRef p sp = R.processRef p sp := by
    simp
  subst hT
  refine ⟨fun i => ?_, fun d => ?_, fun g => ?_, fun r => ?_, ?_, ?_, by simp⟩
  · by_cases hi : i = p
    · rw [hi, slot?_setSlot_self _ (by rw [hp₁]; rfl), ite_eq_left rfl]
    · rw [slot?_setSlot_ne _ (Or.inr hi), ite_eq_right hi]
      by_cases hic : i = c
      · rw [hic, slot?_setSlot_self _ (by rw [hc]; rfl), ite_eq_left rfl]
      · rw [slot?_setSlot_ne _ (Or.inr hic), ite_eq_right hic]
  · rw [mem_domains_setRecord hp₁ hpo b, mem_domains_setRecord hc hco a, hpr]
    constructor
    · rintro (⟨⟨h₁, h₂⟩ | rfl, h₃⟩ | rfl)
      · exact Or.inl ⟨h₁, h₂, h₃⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (⟨h₁, h₂, h₃⟩ | rfl | rfl)
      · exact Or.inl ⟨Or.inl ⟨h₁, h₂⟩, h₃⟩
      · exact Or.inl ⟨Or.inr rfl, by simp [hcp]⟩
      · exact Or.inr rfl
  · have h₁ := sum_domains_setRecord hp₁ hpo b g
    have h₂ := sum_domains_setRecord hc hco a g
    rw [hpr] at h₁
    omega
  · rw [ownersIn_setSlot_record hp₁, ownersIn_setSlot_record hc]
  · rw [map_owner_setRecord hp₁, map_owner_setRecord hc]
  · rw [map_slot_setRecord hp₁, map_slot_setRecord hc]

/-- Tables with the same owners of a pool own as many of its slots. -/
theorem ownedIn_of_ownersIn {T R : ObjectTable} (h : ∀ r, T.ownersIn r = R.ownersIn r) (r : Pool)
    (o : Owner) : T.ownedIn r o = R.ownedIn r o := by
  simp only [ObjectTable.ownedIn, h]

/-- Tables with the same owners of a pool have as many allocated slots. -/
theorem allocatedIn_of_ownersIn {T R : ObjectTable} (h : ∀ r, T.ownersIn r = R.ownersIn r)
    (r : Pool) : T.allocatedIn r = R.allocatedIn r := by
  simp only [allocatedIn_eq_length, h]

/-! ## Threads and processes of every owner -/

/-- With as many threads as processes for each owner of a process or thread
slot, every owner has as many: an owner of neither owns none of either. -/
theorem threads_eq_processes {s : Kernel} (h : s.ThreadsMatchProcesses) (o : Owner) :
    s.table.ownedIn .thread o = s.table.ownedIn .process o := by
  by_cases ho : o ∈ s.table.ownersIn .process ++ s.table.ownersIn .thread
  · exact h o ho
  · rw [List.mem_append, not_or] at ho
    simp only [ObjectTable.ownedIn, List.count_eq_zero_of_not_mem ho.1,
      List.count_eq_zero_of_not_mem ho.2]

end Krepi.Proofs.Objects
