module

public import Krepi.SpecProperties.Objects.Invariants
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Objects.TableLemmas
import Krepi.Proofs.Objects.QuotaLemmas
import Krepi.Proofs.Objects.WriteSetLemmas
import Krepi.Proofs.Objects.HoldsLemmas

/-!
# Objects: lemmas about a step of a counted item

Lemmas about `Kernel.count` of the specification of the `objects`
component, the step that changes only a counted item of a live process:

- `count_owned_frame`: what a domain owns, for a state that agrees on the
  owners of the pools, the pages of a table pool and the abstract counts of
  the domain's slot;
- `count_step_holds`: the core, for a general state. The record of a live
  process slot replaced by one with the same limits, within its limits, whose
  usages of the counted items change as its abstract counts do and whose
  other usages are unchanged, keeps the state well-formed and every
  functional invariant. `count_charge_holds` and `count_credit_holds` are its
  two cases, the charge and the credit of an item; the release of an object
  uses the credit for the capability slot of its last capability;
- `count_ok`, which takes the transition apart, `count_wellFormed`, without
  the functional invariants, and `count_holds`, the conjunction that an
  induction over the reachable states uses.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Objects

open Krepi.Spec.Objects Krepi.SpecProperties.Objects

/-! ## What a domain owns -/

/-- What a domain owns reads the owners of the pools, the pages of a table pool
and the abstract counts of its own slot. -/
theorem count_owned_frame {s s' : Kernel} (ho : ∀ p, s'.table.ownersIn p = s.table.ownersIn p)
    (htp : s'.table.caps.tablePool = s.table.caps.tablePool) {d : Domain}
    (hh : ∀ m, d.slot = some m → s'.heldAt m = s.heldAt m) (j : Item) :
    s'.owned d j = s.owned d j := by
  rcases d with ⟨o, rec, _ | m⟩
  · cases j <;> simp [Kernel.owned, ObjectTable.ownedIn, ho]
  · have e := hh m rfl
    cases j <;> simp [Kernel.owned, ObjectTable.ownedIn, ho, htp, e]

/-! ## The core: a record and the abstract counts of one live process slot -/

/-- A state whose record of the live process slot `k` is replaced by `r'` and
whose abstract counts of slot `k` are replaced by `h'` keeps the state
well-formed and every functional invariant, when `r'` has the limits of the
old record, is within them, its usages of the counted items change as the
abstract counts do, and its other usages are unchanged. -/
theorem count_step_holds {s s₁ : Kernel} {k : Nat} {x : Slot} {r' : QuotaRecord} {h' : Held}
    (hs : s.WellFormed) (hh : s.Holds) (hsl : s.table.slot? .process k = some x)
    (hown : x.owner?.isSome = true)
    (ht₁ : s₁.table = s.table.setSlot .process k { x with record := r' })
    (hh₁ : s₁.held = s.held) (hb₁ : s₁.booted = s.booted) (hr₁ : s₁.rootStart = s.rootStart)
    (hlim : ∀ j, (r'.get j).limit = (x.record.get j).limit) (hwl : r'.WithinLimits)
    (hu : ∀ c : CountedItem,
      (r'.get c.item).used + (s.heldAt k).get c = (x.record.get c.item).used + h'.get c)
    (hn : ∀ j : Item, (∀ c : CountedItem, j ≠ c.item) → (r'.get j).used = (x.record.get j).used) :
    (s₁.changeHeld k (fun _ => h')).WellFormed ∧ (s₁.changeHeld k (fun _ => h')).Holds := by
  have hk : k < s.held.length := by rw [hs.2.1]; exact (slot?_eq_some_iff.1 hsl).1
  have hslk : (s.table.pools.get .process).slots[k]? = some x := (slot?_eq_some_iff.1 hsl).2
  have hown' : ({ x with record := r' } : Slot).owner?.isSome = true := hown
  have hheld : ∀ m, (s₁.changeHeld k (fun _ => h')).heldAt m = if m = k then h' else s.heldAt m := by
    intro m
    rw [heldAt_changeHeld]
    by_cases hm : m = k <;> simp [hm, hk, hh₁, Kernel.heldAt]
  have hoi : ∀ p, (s.table.setSlot .process k { x with record := r' }).ownersIn p =
      s.table.ownersIn p := ownersIn_setSlot_of_owner hsl rfl
  have hdo := map_domains_setSlot_process (·.owner) (s := { x with record := r' }) hsl rfl
    (fun _ => rfl)
  have hDk : (⟨.process (s.table.processRef k x), x.record, some k⟩ : Domain) ∈ s.table.domains :=
    (wf_mem_domains hs.1).2 (Or.inr ⟨_, _, hsl, hown, rfl⟩)
  obtain ⟨hg, hret, -⟩ := wf_shaped hs.1 hsl
  have ht := wellFormed_setSlot (s' := { x with record := r' }) hs.1 (by simp) hsl
    ⟨hg, hret, Or.inl ⟨rfl, hown⟩⟩ rfl rfl rfl
  have hT : (s₁.changeHeld k (fun _ => h')).table = s.table.setSlot .process k { x with record := r' } :=
    by rw [changeHeld_table, ht₁]
  obtain ⟨hOL, hTM, hHL, hGF, hRW, hUO, hUA, hLC⟩ := hh
  refine ⟨kernel_wellFormed_frame hs (hT ▸ ht) (by rw [hT]; simp) (by simp [hh₁])
      (fun hb => ⟨by simpa [hb₁] using hb, by simp [hr₁]⟩),
    ownersLive_frame hOL (hT ▸ hoi) (hT ▸ hdo), threadsMatchProcesses_frame hTM (hT ▸ hoi _) (hT ▸ hoi _),
    ?_, grantsFree_frame hGF (hT ▸ hoi _), ?_, ?_, ?_, ?_⟩
  · -- HeldOnlyLive
    intro m hm hf
    rw [hheld]
    simp only [changeHeld_held_length, hh₁] at hm
    rw [hT] at hf
    by_cases hmk : m = k
    · subst hmk
      simp [slot?_setSlot_self _ (by simp [hsl] : (s.table.slot? .process m).isSome), hown'] at hf
    · rw [ite_eq_right hmk]
      rw [slot?_setSlot_ne _ (Or.inr hmk)] at hf
      exact hHL m hm hf
  · -- RecordsWithinLimits
    refine recordsWithinLimits_frame hRW (fun e he => ?_)
    rw [hT] at he
    rcases (mem_domains_setSlot_process hsl _).1 he with ⟨he, -⟩ | ⟨-, rfl⟩
    · exact Or.inl he
    · exact Or.inr hwl
  · -- UsagesOwned
    intro d hd j hj
    rw [hT] at hd
    rcases (mem_domains_setSlot_process hsl _).1 hd with ⟨hdo', hdk⟩ | ⟨-, rfl⟩
    · rw [count_owned_frame (s := s) (hT ▸ hoi) (by rw [hT]; simp) (fun m hm => by
        rw [hheld, ite_eq_right (fun h => hdk (by rw [hm, h]))])]
      exact hUO d hdo' j hj
    · have hold := hUO _ hDk j hj
      have hcur := hheld k
      rw [ite_eq_left rfl] at hcur
      cases j
      · have := hn .childProcesses (by intro c; cases c <;> simp [CountedItem.item])
        simp only [Kernel.owned, hT, ObjectTable.ownedIn, hoi] at hold ⊢
        rw [this, hold]
        rfl
      · have := hn .endpoints (by intro c; cases c <;> simp [CountedItem.item])
        simp only [Kernel.owned, hT, ObjectTable.ownedIn, hoi] at hold ⊢
        rw [this, hold]
        rfl
      · have := hn .notifications (by intro c; cases c <;> simp [CountedItem.item])
        simp only [Kernel.owned, hT, ObjectTable.ownedIn, hoi] at hold ⊢
        rw [this, hold]
        rfl
      · have := hu .capabilitySlots
        simp only [Kernel.owned, Option.elim, hcur] at hold ⊢
        simp only [CountedItem.item, Held.get] at this
        omega
      · have := hu .committedPages
        simp only [Kernel.owned, Option.elim, hcur] at hold ⊢
        simp only [CountedItem.item, Held.get] at this
        omega
      · have := hu .loadedPages
        simp only [Kernel.owned, Option.elim, hcur] at hold ⊢
        simp only [CountedItem.item, Held.get] at this
        omega
      · have := hn .pageTables (by intro c; cases c <;> simp [CountedItem.item])
        simp only [Kernel.owned, hT, setSlot_caps] at hold ⊢
        simp only [Option.isSome_some, ite_true] at hold ⊢
        rw [this, hold]
  · -- UsagesAllocated
    intro j hj
    have hold := hUA j hj
    have hsum := sum_domains_setSlot_process hsl { x with record := r' }
      (fun d => (d.record.get j).used)
    simp only [hown, hown', ite_true] at hsum
    have hfld : ∀ (fld : Held → Nat), ((s.table.setSlot .process k { x with record := r' }).domains.map
        fun d => d.slot.elim 0 fun m => fld ((s₁.changeHeld k (fun _ => h')).heldAt m)).sum +
          fld (s.heldAt k) =
        (s.table.domains.map fun d => d.slot.elim 0 fun m => fld (s.heldAt m)).sum + fld h' := by
      intro fld
      rw [map_domains_setSlot_process _ (s := { x with record := r' }) hsl rfl (fun _ => rfl)]
      have := sum_domains_slot_update s.table
        (fun m => fld ((s₁.changeHeld k (fun _ => h')).heldAt m))
        (fun m => fld (s.heldAt m)) k (fun m hm => by rw [hheld, ite_eq_right hm])
      simp only [hslk, Option.any_some, hown, ite_true, hheld] at this ⊢
      exact this
    have hal : ∀ p, (s.table.setSlot .process k { x with record := r' }).allocatedIn p =
        s.table.allocatedIn p := by
      intro p
      rw [allocatedIn_eq_length, allocatedIn_eq_length, hoi]
    cases j <;> simp only [Kernel.allocatedFor, hT, hal, setSlot_caps] at hold ⊢
    · have := hn .childProcesses (by intro c; cases c <;> simp [CountedItem.item]); omega
    · have := hn .endpoints (by intro c; cases c <;> simp [CountedItem.item]); omega
    · have := hn .notifications (by intro c; cases c <;> simp [CountedItem.item]); omega
    · have h₁ := hfld (·.capabilitySlots)
      have h₂ := hu .capabilitySlots
      simp only [CountedItem.item, Held.get] at h₁ h₂
      omega
    · have h₁ := hfld (·.committedPages)
      have h₂ := hu .committedPages
      simp only [CountedItem.item, Held.get] at h₁ h₂
      omega
    · have h₁ := hfld (·.loadedPages)
      have h₂ := hu .loadedPages
      simp only [CountedItem.item, Held.get] at h₁ h₂
      omega
    · have := hn .pageTables (by intro c; cases c <;> simp [CountedItem.item]); omega
  · -- LimitsConserved
    intro i hi
    have hm := map_domains_setSlot_process (fun d => (d.record.get i.item).limit.toNat)
      (s := { x with record := r' }) hsl rfl (fun _ => by simp [hlim])
    simp only [hT, changeHeld_rootStart, hr₁]
    rw [hm]
    exact hLC i hi

/-- The core for the charge of `n` of item `i` to the live process slot `k`,
with its abstract count increased by `n`. -/
theorem count_charge_holds {s s₁ : Kernel} {k : Nat} {x : Slot} {r' : QuotaRecord}
    {i : CountedItem} {n : UInt64} (hs : s.WellFormed) (hh : s.Holds)
    (hsl : s.table.slot? .process k = some x) (hown : x.owner?.isSome = true)
    (ht₁ : s₁.table = s.table.setSlot .process k { x with record := r' })
    (hh₁ : s₁.held = s.held) (hb₁ : s₁.booted = s.booted) (hr₁ : s₁.rootStart = s.rootStart)
    (hf : x.record.charge i.item n .ordinary = .ok r') :
    (s₁.changeHeld k (·.add i n.toNat)).WellFormed ∧ (s₁.changeHeld k (·.add i n.toNat)).Holds := by
  have e : s₁.changeHeld k (·.add i n.toNat) =
      s₁.changeHeld k (fun _ => (s.heldAt k).add i n.toNat) := by
    simp [Kernel.changeHeld, Kernel.heldAt, hh₁]
  have hx : x.record.WithinLimits := hh.2.2.2.2.1 _
    ((wf_mem_domains hs.1).2 (Or.inr ⟨_, _, hsl, hown, rfl⟩))
  rw [e]
  refine count_step_holds hs hh hsl hown ht₁ hh₁ hb₁ hr₁ (fun j => (charge_get hf j).1)
    (charge_withinLimits hx hf) (fun c => ?_) (fun j hj => ?_)
  · have h₁ := (charge_get hf c.item).2.1
    rw [h₁, held_get_add]
    cases c <;> cases i <;> simp [CountedItem.item] <;> omega
  · have h₁ := (charge_get hf j).2.1
    rw [h₁, ite_eq_right (hj i), Nat.add_zero]

/-- The core for the credit of `n` of item `i` to the live process slot `k`,
with its abstract count decreased by `n`. -/
theorem count_credit_holds {s s₁ : Kernel} {k : Nat} {x : Slot} {r' : QuotaRecord}
    {i : CountedItem} {n : UInt64} (hs : s.WellFormed) (hh : s.Holds)
    (hsl : s.table.slot? .process k = some x) (hown : x.owner?.isSome = true)
    (ht₁ : s₁.table = s.table.setSlot .process k { x with record := r' })
    (hh₁ : s₁.held = s.held) (hb₁ : s₁.booted = s.booted) (hr₁ : s₁.rootStart = s.rootStart)
    (hf : x.record.credit i.item n .ordinary = .ok r') :
    (s₁.changeHeld k (·.sub i n.toNat)).WellFormed ∧ (s₁.changeHeld k (·.sub i n.toNat)).Holds := by
  have e : s₁.changeHeld k (·.sub i n.toNat) =
      s₁.changeHeld k (fun _ => (s.heldAt k).sub i n.toNat) := by
    simp [Kernel.changeHeld, Kernel.heldAt, hh₁]
  have hDk : (⟨.process (s.table.processRef k x), x.record, some k⟩ : Domain) ∈ s.table.domains :=
    (wf_mem_domains hs.1).2 (Or.inr ⟨_, _, hsl, hown, rfl⟩)
  have hx : x.record.WithinLimits := hh.2.2.2.2.1 _ hDk
  have hused : (x.record.get i.item).used = (s.heldAt k).get i := by
    have := hh.2.2.2.2.2.1 _ hDk i.item (mem_item_all _)
    cases i <;> simpa [Kernel.owned, Held.get, CountedItem.item] using this
  rw [e]
  refine count_step_holds hs hh hsl hown ht₁ hh₁ hb₁ hr₁ (fun j => (credit_get hf j).1)
    (credit_withinLimits hx hf) (fun c => ?_) (fun j hj => ?_)
  · have h₁ := (credit_get hf c.item).2.1
    rw [held_get_sub]
    by_cases hc : c = i
    · subst hc
      rw [ite_eq_left rfl] at h₁ ⊢
      omega
    · have hci : c.item ≠ i.item := by cases c <;> cases i <;> simp_all [CountedItem.item]
      rw [ite_eq_right hci] at h₁
      rw [ite_eq_right hc]
      omega
  · have h₁ := (credit_get hf j).2.1
    rw [ite_eq_right (hj i), Nat.add_zero] at h₁
    exact h₁

/-! ## The transition -/

/-- `Kernel.count` that succeeds: the process live in slot `k`, its record
charged or credited, and its abstract count changed by the same amount. -/
theorem count_ok {s s' : Kernel} {d : ObjectRef} {i : CountedItem} {n : UInt64} {dir : Direction}
    {armed : Bool} (h : s.count d i n dir armed = .ok s') :
    ∃ x r' a, s.table.slot? .process d.slot.toNat = some x ∧ x.liveAt d.generation = true ∧
      s.table.numberNat .process = d.pool.toNat ∧
      (match dir with
        | .charge => x.record.charge i.item n .ordinary
        | .credit => x.record.credit i.item n .ordinary) = .ok r' ∧
      s' = (match dir with
        | .charge => fun (s₁ : Kernel) => s₁.changeHeld d.slot.toNat (·.add i n.toNat)
        | .credit => fun (s₁ : Kernel) => s₁.changeHeld d.slot.toNat (·.sub i n.toNat))
        { s with
          table := s.table.setSlot .process d.slot.toNat { x with record := r' }
          audit := a } := by
  simp only [Kernel.count] at h
  rw [except_bind_ok] at h; obtain ⟨x, hx, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨ws, hws, h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨ws', hws', h⟩ := h
  rw [except_bind_ok] at h; obtain ⟨s₁, hs₁, h⟩ := h
  rw [except_pure_ok] at h
  obtain ⟨p, hp, hn, hsl, hlive⟩ := resolve_ok hx
  simp only [Kind.pool?, Option.some.injEq] at hp
  subst hp
  obtain ⟨hw, hres, -, hfind⟩ := stageAll_empty hws
  have hf0 := hfind _ List.mem_cons_self
  rw [item_slot_iff.2 hsl] at hf0
  obtain ⟨r, r', hr, hf, rfl⟩ := withRecord_ok hws'
  have hr' : r = x.record := by
    rw [ws_record?_eq_some] at hr
    rcases hr with ⟨h₁, -⟩ | ⟨j, y, hj, hy, rfl⟩
    · cases h₁
    · rw [hf0] at hy; cases hy; rfl
  subst hr'
  rw [setRecord_process hf0] at hs₁
  obtain ⟨-, rfl⟩ := commitWith_ok hs₁
  rw [result_update hw (find?_isSome_iff.1 (by simp [hf0]))
    (by simpa [Copy.fits] using fits_of_find? hw hf0), hres] at h
  exact ⟨x, r', _, hsl, hlive, hn, hf, by rw [← h]; cases dir <;> rfl⟩

/-- A step of a counted item keeps the state well-formed. -/
theorem count_wellFormed {s s' : Kernel} {d : ObjectRef} {i : CountedItem} {n : UInt64}
    {dir : Direction} {armed : Bool} (hs : s.WellFormed)
    (h : s.apply (.count d i n dir armed) = some (.ok s')) : s'.WellFormed := by
  rw [apply_count_ok] at h
  obtain ⟨x, r', a, hsl, hlive, -, -, rfl⟩ := count_ok h.2
  have hown := ((liveAt_iff _ _).1 hlive).1
  obtain ⟨hg, hret, -⟩ := wf_shaped hs.1 hsl
  have ht := wellFormed_setSlot (s' := { x with record := r' }) hs.1 (by simp) hsl
    ⟨hg, hret, Or.inl ⟨rfl, hown⟩⟩ rfl rfl rfl
  cases dir <;> exact kernel_wellFormed_frame hs ht (by simp) (by simp) (fun hb => ⟨hb, rfl⟩)

/-- A step of a counted item keeps the state well-formed and every functional
invariant. -/
theorem count_holds {s s' : Kernel} {d : ObjectRef} {i : CountedItem} {n : UInt64}
    {dir : Direction} {armed : Bool} :
    s.WellFormed → s.Holds → s.apply (.count d i n dir armed) = some (.ok s') →
      s'.WellFormed ∧ s'.Holds := by
  intro hs hh h
  rw [apply_count_ok] at h
  obtain ⟨x, r', a, hsl, hlive, -, hf, rfl⟩ := count_ok h.2
  have hown := ((liveAt_iff _ _).1 hlive).1
  cases dir
  · exact count_charge_holds hs hh hsl hown rfl rfl rfl rfl hf
  · exact count_credit_holds hs hh hsl hown rfl rfl rfl rfl hf

end Krepi.Proofs.Objects
