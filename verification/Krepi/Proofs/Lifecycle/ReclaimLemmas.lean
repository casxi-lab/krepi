module

public import Krepi.Proofs.Lifecycle.ReapLemmas
public import Krepi.SpecProperties.Lifecycle.Properties
import Krepi.Proofs.Lifecycle.DestroyLemmas
import Krepi.Proofs.Lifecycle.FirstCauseLemmas
import Krepi.Proofs.Lifecycle.InitLemmas
import Krepi.Proofs.Lifecycle.ReclaimStepLemmas
import Krepi.Proofs.Objects.TableLemmas
import Krepi.Proofs.Vm.OperationLemmas
import Krepi.Proofs.Vm.OtherLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Lifecycle: what a process held is reclaimed in order

- `pages_zero`: a process other than the root, without a frame and without a private page left to
  take, uses no page.
- `Goes`, `call_goes`: what the first part of `ReclaimInOrder` says of one process over one call,
  and that every call of an entry does so.
- `reclaim_in_order`: the whole of `ReclaimInOrder`.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Lifecycle.ReclaimLemmas

open Krepi.Spec
open Krepi.Spec.Lifecycle
open Krepi.Spec.Objects (ItemQuota ObjectRef QuotaRecord Slot)
open Krepi.SpecProperties.Lifecycle
open Krepi.Proofs.Lifecycle.FrameLemmas Krepi.Proofs.Lifecycle.DescentLemmas
open Krepi.Proofs.Lifecycle.EntryLemmas Krepi.Proofs.Lifecycle.AcknowledgeLemmas
open Krepi.Proofs.Lifecycle.LedgerLemmas Krepi.Proofs.Lifecycle.FadesLemmas
open Krepi.Proofs.Lifecycle.WaitLemmas Krepi.Proofs.Lifecycle.ReapLemmas
open Krepi.Proofs.Lifecycle.ReclaimStepLemmas

variable {s s' : State} {e : EntryPoint} {i w target : Nat} {now : UInt64} {q : Progress}
  {x : Step}

/-! ## The pages -/

/-- **A process without a frame uses no page**: the process of slot `i`, not the root, with no
private page left to take. -/
theorem pages_zero (h : s.LayersHold) (hk : s.ownerAt .process i ≠ some .kernel)
    (hc : s.pool.chainAt i = []) (hu : (s.spaceAt i).untaken = 0) :
    s.usageAt i .committedPages = 0 ∧ s.usageAt i .loadedPages = 0 := by
  cases hsl : s.table.slot? .process i with
  | none => unfold State.usageAt; rw [hsl]; exact ⟨rfl, rfl⟩
  | some sl =>
    have hus : ∀ x, s.usageAt i x = (sl.record.get x).used := fun x =>
      congrArg (fun o : Option Slot => o.elim 0 fun y => (y.record.get x).used) hsl
    have hrec : s.vm.recordAt i = sl.record :=
      congrArg (fun o : Option Slot => o.elim QuotaRecord.zero (·.record)) hsl
    have hz : ∀ k, s.vm.pool.heldBy i k = 0 := fun k =>
      (congrArg (List.countP fun f : Vm.Holding => f.kind == k) hc).trans List.countP_nil
    have hi : i < s.vm.spaces.length :=
      Nat.lt_of_lt_of_eq (Objects.slot?_eq_some_iff.1 hsl).1 h.2.2.2.1.1.2.2.1.symm
    obtain ⟨⟨c₁, c₂, -⟩, -, ⟨l₁, l₂, -⟩, hout⟩ := h.2.2.2.1.2.2.2.2.2.2.2.1 i hi
    rw [hrec] at c₁ c₂ l₁ l₂
    rw [hz] at c₁ l₁
    rw [ite_eq_right (show ¬s.vm.ownerAt i = some .kernel from hk)] at hout
    rw [show (s.vm.spaceAt i).untaken = 0 from hu, hout] at l₁
    have zero : ∀ q : ItemQuota, q.ordinary.toNat = 0 → q.control.toNat = 0 → q.used = 0 :=
      fun q a b => by unfold ItemQuota.used; omega
    exact ⟨(hus _).trans (zero _ c₁ c₂), (hus _).trans (zero _ l₁ l₂)⟩

/-! ## One process over one call -/

/-- What the first part of `ReclaimInOrder` says of the process of slot `i` over a call of the entry
`e` from `s` to `s'`. -/
abbrev Goes (e : EntryPoint) (s s' : State) (i : Nat) : Prop :=
  let g := (s.recordAt i).stage
  let g' := (s'.recordAt i).stage
  (g ≤ g' ∧ g' ≤ g + 1) ∧ ((g = 6 ∨ g = 7) → e ≠ .acknowledge → g' = g) ∧
    (s'.pool.chainAt i ≠ s.pool.chainAt i → e = .acknowledge ∧ g = 8 ∧
      s'.pool.chainAt i = (s.pool.chainAt i).tail) ∧
    (s'.addressSpaces.getD i none ≠ s.addressSpaces.getD i none →
      (g = 9 ∧ g' = 10) ∧ s.pool.chainAt i = [] ∧ s.usageAt i .committedPages = 0 ∧
        s.usageAt i .loadedPages = 0 ∧ s'.addressSpaces.getD i none = none ∧
        ∀ x ∈ s.addressSpaces.getD i none,
          s'.asids = s.asids.set (x.asid - 1) ⟨false, x.generation⟩)

/-- A process whose stage, pages and address space a call leaves. -/
private theorem goes_still (hg : (s'.recordAt i).stage = (s.recordAt i).stage)
    (hc : s'.pool.chainAt i = s.pool.chainAt i)
    (ha : s'.addressSpaces.getD i none = s.addressSpaces.getD i none) : Goes e s s' i :=
  ⟨⟨Nat.le_of_eq hg.symm, by rw [hg]; exact Nat.le_succ _⟩, fun _ _ => hg, fun h => absurd hc h,
    fun h => absurd ha h⟩

private theorem goes_eq (h : Kept s s') : Goes e s s' i :=
  goes_still (by rw [State.recordAt, State.recordAt, h.1]) (by rw [h.2.1]) (by rw [h.2.2])

/-- A call that writes one record, of slot `w`, whose stage was `g` and is `g'`, and leaves the
pages and the address spaces. -/
private theorem goes_record {f : Record → Record} {g g' : Nat} (hw : w < s.processes.length)
    (hp : s'.processes = s.processes.modify w f) (hl : s'.pool = s.pool)
    (ha : s'.addressSpaces = s.addressSpaces) (h1 : (s.recordAt w).stage = g)
    (h2 : (f (s.recordAt w)).stage = g') (h : g ≤ g' ∧ g' ≤ g + 1)
    (h67 : g = 6 ∨ g = 7 → e ≠ .acknowledge → g' = g) : Goes e s s' i := by
  have hr : ∀ j, s'.recordAt j = if j = w then f (s.recordAt w) else s.recordAt j := fun j =>
    (congrArg (fun l : List Record => l.getD j .cleared) hp).trans (recordAt_modifyRecord hw f j)
  by_cases hi : i = w
  · subst hi
    have hg : (s'.recordAt i).stage = g' := by rw [hr, ite_eq_left rfl, h2]
    exact ⟨by rw [hg, h1]; exact h, by rw [hg, h1]; exact h67, fun h => absurd (by rw [hl]) h,
      fun h => absurd (by rw [ha]) h⟩
  · exact goes_still (by rw [hr, ite_eq_right hi]) (by rw [hl]) (by rw [ha])

/-- The write of the progress `p` after `q`. -/
private theorem goes_progress {b : State} {p : Progress} (hw : w < s.processes.length)
    (hd : (s.recordAt w).state = .dying) (hq : (s.recordAt w).progress = some q)
    (hb : Kept s b) (h : q.stage ≤ p.stage ∧ p.stage ≤ q.stage + 1)
    (h67 : q.stage = 6 ∨ q.stage = 7 → e ≠ .acknowledge → p.stage = q.stage) :
    Goes e s (b.setProgress w p) i :=
  goes_record (f := ({ · with progress := some p })) hw
    (congrArg (fun l : List Record => l.modify w _) hb.1) hb.2.1 hb.2.2 (stage_eq hd hq)
    (by simp only [Record.stage, hd, Option.map_some, Option.getD_some]) h h67

/-- **The release of the ASID in 6d**: the process holds no frame and uses no page. -/
private theorem goes_release (hs : s.Holds) (ho : s.occupied .process w = true)
    (hd : (s.recordAt w).state = .dying) (hq : (s.recordAt w).progress = some .release)
    {x : AddressSpace} (hx : s.heldSpace w = .ok x) :
    Goes e s (State.setProgress { s with
        asids := s.asids.modify (x.asid - 1) ({ · with held := false })
        addressSpaces := s.addressSpaces.set w none } w .children) i := by
  have hw : w < s.processes.length := Nat.lt_of_lt_of_eq (occupied_lt ho) hs.1.1.1.symm
  have hg := stage_eq hd hq
  have hr := recordAt_setProgress (s := { s with
    asids := s.asids.modify (x.asid - 1) ({ · with held := false })
    addressSpaces := s.addressSpaces.set w none }) hw .children
  by_cases hi : i = w
  · subst hi
    have hk : s.ownerAt .process i ≠ some .kernel := fun hk => by
      have := hs.2.2.2.2.2.2.2.1 i (occupied_lt ho) hk
      rw [hd] at this
      cases this
    have hc := ((hs.2.2.2.2.2.2.1 i (occupied_lt ho) ho).2.2.1 (by rw [hg]; decide)).1
    obtain ⟨z1, z2⟩ := pages_zero hs.2.2.2.2.2.2.2.2.2.2.2 hk hc
      (plansAt hs.2.2.2.2.2.2.2.2.2.1 ho hd hq).2.1
    obtain ⟨h1, h2⟩ := heldSpace_inv hx
    have hg' : ((State.setProgress { s with
        asids := s.asids.modify (x.asid - 1) ({ · with held := false })
        addressSpaces := s.addressSpaces.set i none } i .children).recordAt i).stage = 10 := by
      rw [hr, ite_eq_left rfl]
      change Record.stage { s.recordAt i with progress := some .children } = 10
      simp only [Record.stage, hd, Option.map_some, Option.getD_some, Progress.stage]
    have hg : (s.recordAt i).stage = 9 := hg
    refine ⟨by rw [hg, hg']; decide, fun h => ?_, fun h => absurd rfl h,
      fun _ => ⟨⟨hg, hg'⟩, hc, z1, z2, ?_, fun y hy => ?_⟩⟩
    · rw [hg] at h; omega
    · change (s.addressSpaces.set i none).getD i none = none
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_self']
      cases s.addressSpaces[i]? <;> rfl
    · obtain rfl : x = y := Option.some.inj (h1.symm.trans hy)
      obtain ⟨h3, h4⟩ := List.getElem?_eq_some_iff.1 h2
      refine List.ext_getElem? fun j => ?_
      change (s.asids.modify (x.asid - 1) _)[j]? = _
      rw [List.getElem?_modify, List.getElem?_set]
      by_cases hj : x.asid - 1 = j
      · subst hj
        simp [h3, h4]
      · simp [hj]
  · refine goes_still (congrArg Record.stage ((hr i).trans (ite_eq_right hi)) :) rfl ?_
    change (s.addressSpaces.set w none).getD i none = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hi), ← List.getD_eq_getElem?_getD]

/-- A step of a destruction. -/
private theorem goes_advance (hs : s.Holds) (ho : s.occupied .process w = true)
    (hq : (s.recordAt w).progress = some q) (h : Advanced s target w now q s' x) :
    Goes e s s' i := by
  have hw : w < s.processes.length := Nat.lt_of_lt_of_eq (occupied_lt ho) hs.1.1.1.symm
  have hd := dying_of_progress hs.2.1 ho hq
  have hv := hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  by_cases h5 : q.stage ≤ 5
  · obtain ⟨b, p, rfl, hb, h1⟩ := advanced_kept hs ho h5 h
    exact goes_progress hw hd hq hb h1 fun h _ => by omega
  cases h with
  | asid _ _ =>
    exact goes_progress hw hd hq ⟨rfl, rfl, rfl⟩ (by simp [Progress.stage]) fun _ _ => rfl
  | tables =>
    exact goes_progress hw hd hq ⟨rfl, rfl, rfl⟩ (by simp [Progress.stage]) fun _ _ => rfl
  | frame hr =>
    obtain ⟨-, -, -, ⟨-, rfl, -⟩ | ⟨_, _, -, rfl, -⟩⟩ := Vm.OperationLemmas.revokeStep_ok hv hr <;>
      exact goes_eq ⟨rfl, rfl, rfl⟩
  | framesDone hr =>
    obtain ⟨-, -, -, ⟨-, rfl, -⟩ | ⟨_, _, -, rfl, -⟩⟩ := Vm.OperationLemmas.revokeStep_ok hv hr <;>
      exact goes_progress hw hd hq ⟨rfl, rfl, rfl⟩ (by decide) fun h => absurd h (by decide)
  | release hx => exact goes_release hs ho hd hq hx
  | dead =>
    exact goes_record (g' := 11) hw rfl rfl rfl (stage_eq hd hq) rfl (by decide)
      fun h => absurd h (by decide)
  | _ => exact absurd (by simp [Progress.stage]) h5

/-- The end of a process. -/
private theorem goes_leave (hs : s.Holds) (ho : s.occupied .process w = true)
    (ha : (s.recordAt w).state = .alive) {c : Cause} (h : s.leave w c now false = .ok s') :
    Goes e s s' i := by
  have hw : w < s.processes.length := Nat.lt_of_lt_of_eq (occupied_lt ho) hs.1.1.1.symm
  have hb := booked_of_layers hs.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨-, t, s1, s2, -, h1, h2, h3⟩ := leave_ok.1 h
  have n1 : Inner s s1 := by
    unfold State.endWait at h1
    split at h1 <;> first
      | exact inner_calls hb hs.1.1.2.2.2.2.2.2.1 (.inl h1)
      | exact inner_waits hb (.inl ⟨t, h1⟩)
  have h4 := (entries_keep (.inr (.inl ⟨_, h3⟩))).1
  have e1 : s'.pool = s2.pool := (congrArg State.pool h4 :)
  have e2 : s'.addressSpaces = s2.addressSpaces := (congrArg State.addressSpaces h4 :)
  have k := (kept_inner n1).trans (kept_inner (inner_removed (removed_of_ok n1.booked h2)))
  exact goes_record (g' := 1) hw (FirstCauseLemmas.leave_processes h) (e1.trans k.2.1)
    (e2.trans k.2.2) (stage_alive ha) rfl (by decide) fun h => absurd h (by decide)

/-- The release of another process. -/
private theorem goes_reaped {t u : Nat} {o : ObjectRef} (hs : s.Holds)
    (h : Reaped s s' w t u o now) (hi : s'.occupied .process i = true) : Goes e s s' i := by
  have r := h.reads hs
  have hne : i ≠ w := fun e => by
    rw [State.occupied, r.ownerAt, ite_eq_left (.inl ⟨rfl, e⟩)] at hi
    cases hi
  exact goes_still (fields_of_unchained (r.records i hne)).2.1
    (congrArg (fun z : State => z.pool.chainAt i) h.state :)
    (congrArg (fun z : State => z.addressSpaces.getD i none) h.state :)

/-- The commit of a creation. -/
private theorem goes_init (hs : s.Holds) (h : State.StepBy .init s s')
    (hi : s.occupied .process i = true) : Goes e s s' i := by
  obtain ⟨c, a, now, r, hz, -, hE, -⟩ := InitLemmas.init_ok hs h
  have hr := hE.reads hz.1 hz.2.2.2.2.2.2.2.2.2.2.1 hz.2.2.2.1
  have hne : i ≠ r.child.slot.toNat := fun e => by
    have hf := hr.process.2.2
    rw [← e] at hf
    have hi : ((requeued s c.thread now).ownerAt .process i).isSome = true := hi
    rw [hf] at hi
    cases hi
  obtain ⟨y, _, _, _, -, -, hst⟩ := hE.start
  refine goes_still (fields_of_unchained (hr.records i hne)).2.1 (hr.space.2 i hne).2
    ((congrArg (fun z : State => z.addressSpaces.getD i none) hst).trans ?_)
  change (s.addressSpaces.set _ _).getD i none = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hne),
    ← List.getD_eq_getElem?_getD]

/-- A call with a plan in flight is one of `acknowledge`. -/
private theorem acknowledge_of (h : State.StepBy e s s') (hf : s.inFlight w = true) :
    e = .acknowledge := by
  obtain ⟨c, rfl, hp, -⟩ := h
  have no : ¬ s.Quiet := fun hQ => by rw [inFlight_false hQ] at hf; cases hf
  cases c with
  | acknowledge _ => rfl
  | destroyStep _ _ => exact absurd hp no
  | _ => exact absurd hp.2 no

/-- **The stage, the pages and the address space of every process go on in order over a call of an
entry**, for a process that stays in its slot. -/
theorem call_goes (hs : s.Holds) (h : State.StepBy e s s') (hi : staysIn s s' .process i) :
    Goes e s s' i := by
  by_cases h1 : e = .init
  · subst h1; exact goes_init hs h hi.1
  by_cases h2 : e = .reap
  · subst h2
    obtain ⟨_, _, _, _, _, _, R⟩ := ReleaseLemmas.ran_of_step hs h
    have G := goes_reaped (e := .reap) R.holds R.release hi.2.1
    exact G
  have len : ∀ {j}, s.occupied .process j = true → j < s.processes.length := fun ho =>
    Nat.lt_of_lt_of_eq (occupied_lt ho) hs.1.1.1.symm
  cases callCases hs h1 h2 h with
  | same => exact goes_eq ⟨rfl, rfl, rfl⟩
  | leave _ ho ha _ h => exact goes_leave hs ho ha h
  | advance _ ho _ hq h => exact goes_advance hs ho hq h
  | @release _ o _ _ _ _ hd ho _ hw h =>
    have e : (s.processRef o).slot.toNat = o := refAt_slot (occupied_lt ho)
    obtain ⟨_, _, R⟩ := ReleaseLemmas.reaped_of_release hs hd hw (by rw [e]; exact h)
    exact goes_reaped hs R hi.2.1
  | asid ho hf hq =>
    exact goes_progress (len ho) (dying_of_progress hs.2.1 ho hq) hq ⟨rfl, rfl, rfl⟩
      (by simp [Progress.stage]) fun _ hn => absurd (acknowledge_of h hf) hn
  | tables ho hf hq hv =>
    obtain ⟨-, rfl⟩ := Vm.OtherLemmas.other_reset hv
    exact goes_progress (len ho) (dying_of_progress hs.2.1 ho hq) hq ⟨rfl, rfl, rfl⟩
      (by simp [Progress.stage]) fun _ hn => absurd (acknowledge_of h hf) hn
  | @frame w v _ ho hf hq hv =>
    obtain ⟨f, k, rest, _, hc, -, -, -, -, hr, -, hj⟩ := frame_ok hs ho hq hv
    by_cases e : i = w
    · subst e
      have ha : v.pool.chainAt i = rest := hr
      refine ⟨⟨Nat.le_refl _, Nat.le_succ _⟩, fun _ _ => rfl, fun _ => ⟨acknowledge_of h hf,
        stage_eq (dying_of_progress hs.2.1 ho hq) hq, ha.trans (by rw [hc, List.tail_cons])⟩,
        fun h => absurd rfl h⟩
    · exact goes_still rfl (hj i e).2 rfl
  | register _ ho ha _ _ _ =>
    exact goes_record (len ho) rfl rfl rfl (stage_alive ha) (stage_alive ha) (by decide)
      fun _ _ => rfl
  | signal _ _ _ h =>
    have h := (entries_keep (.inl ⟨_, _, h⟩)).1
    exact goes_eq ⟨(congrArg State.processes h :), (congrArg State.pool h :),
      (congrArg State.addressSpaces h :)⟩

/-- **The whole of `ReclaimInOrder`.** -/
theorem reclaim_in_order : ReclaimInOrder := by
  refine ⟨fun e s s' i hs h _ hi => call_goes hs h hi, fun s s' target now step hs hQ h => ?_⟩
  obtain ⟨ho, -, W⟩ := DestroyLemmas.destroyStep_worked hs hQ h
  intro w g
  cases W with
  | leave ha _ _ =>
    have hg : g = 0 := stage_alive ha
    exact ⟨fun h => by omega, fun h => by omega, fun h => by omega⟩
  | release hd _ =>
    have hg : g = 11 := by change (s.recordAt w).stage = 11; rw [Record.stage, hd]
    exact ⟨fun _ h => by omega, fun _ h => by omega, fun h => by omega⟩
  | @advance _ q hd hq h =>
    have hg : g = q.stage := stage_eq hd hq
    exact ⟨fun _ h9 => step_gives hs ho hq (by omega) h,
      fun _ h4 => step_scans hs ho hq (by omega) h, fun h5 => step_tears hs ho hq (by omega) h⟩

end Krepi.Proofs.Lifecycle.ReclaimLemmas
