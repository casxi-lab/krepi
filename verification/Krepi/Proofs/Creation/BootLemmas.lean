module

public import Krepi.SpecProperties.Creation.Align
public import Krepi.SpecProperties.Creation.Properties
public import Krepi.Proofs.Creation.BootLayerLemmas
import Mathlib.Util.CountHeartbeats
public import Krepi.Proofs.Creation.LedgerLemmas
public import Krepi.Proofs.Creation.LinkLemmas
import Krepi.Proofs.Creation.PlanLemmas
import Krepi.Proofs.Creation.RowLemmas
import Krepi.Proofs.Creation.StagingRowLemmas
import Krepi.Proofs.Creation.ThreadLemmas
import Krepi.Proofs.Capabilities.CapWritesLemmas
import Krepi.Proofs.Objects.BootRootLemmas
import Krepi.Proofs.Objects.HoldsLemmas
import Krepi.Proofs.Objects.QuotaLemmas
import Krepi.Proofs.Objects.TableLemmas

/-!
# Creation: the boot of the root

`boot_root` on the state of the component. Before it nothing is allocated for a process
(`unbooted_of`). A success is the explicit state `after` (`bootRoot_ok`), and the call succeeds
from what its checks give (`bootRoot_run`). Everything else is read off that state: the eight
invariants (`bootRoot_holds`) and those of the layer of the first capabilities
(`bootRoot_caps`), the projections (`bootRoot_projects`, `bootRoot_projectsLedger`), and the
parts on `boot_root` of the order of the errors (`bootRoot_errors`), of the charges
(`bootRoot_charged`), of the write sets (`bootRoot_writes`) and of the plans
(`bootRoot_plans`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Creation.BootLemmas

open Krepi.Spec
open Krepi.Spec.Creation
open Krepi.Spec.Capabilities (Composed)
open Krepi.Spec.Objects (Item ObjectRef Pool Slot)
open Krepi.SpecProperties.Creation
open Krepi.Proofs.Objects
open Krepi.Proofs.Creation.BootLayerLemmas (Booted rootRef threadRef)
open Krepi.Proofs.Creation.LinkLemmas Krepi.Proofs.Creation.PlanLemmas
open Krepi.Proofs.Creation.OccupyStepLemmas (ok_bind take taken)

variable {s s' : State} {caps : Composed} {committed now : UInt64} {plan : RootPlan}
  {x y : Slot} {p q : UInt32} {step : Step}

/-! ## The state before the boot -/

/-- A state whose root has not booted: nothing is allocated for a process, and every record, link,
address space and dispatch is empty. -/
structure Unbooted (s : State) : Prop where
  booted : s.core.caps.kernel.booted = false
  unused : s.core.unused = true
  process : ∀ i, s.core.objectAt .process i = none
  thread : ∀ i, s.core.objectAt .thread i = none
  dispatch : s.core.dispatch = none
  records : ∀ r ∈ s.records, r = .empty
  spaces : ∀ b ∈ s.core.spaces, b = none

/-- Before the root is admitted nothing is allocated. -/
theorem unbooted_of (h : s.Holds) (hr : s.core.ledger.state.ledger.rootAdmitted = false) :
    Unbooted s := by
  obtain ⟨hw, hst, -, -, -, hch, hth, hpo⟩ := h
  have hb : s.core.caps.kernel.booted = false := hpo.2.2.2.2.1.symm.trans hr
  have hu : s.core.unused = true := by simpa [hb] using hpo.2.2.2.2.2.1
  have ho := objectAt_of_unused hu
  refine ⟨hb, hu, fun i => (ho i).1, fun i => (ho i).2, ?_, fun r hr => ?_, fun b hb => ?_⟩
  · have := hth.2.2
    rcases hd : s.core.dispatch with _ | d
    · rfl
    · simp [hd, (ho _).2] at this
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    simpa [(ho i).1, List.getElem?_eq_getElem hi] using hst i hi
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    have hi' : i < s.core.links.length :=
      Nat.lt_of_lt_of_eq hi ((hw.2.2.1 _ (by simp)).trans (hw.2.2.1 _ (by simp)).symm)
    simpa [List.getElem?_eq_getElem hi] using ((linked_iff_of_free (ho i).1).1 (hch i hi')).2.2

/-- Before the boot the first ASID is free at generation 0, and is the one chosen. -/
private theorem chooseAsid_zero (hw : s.WellFormed) (u : Unbooted s) :
    s.core.asids[0]? = some ⟨false, 0⟩ ∧ s.core.chooseAsid = .ok 0 := by
  have hl : 0 < s.core.asids.length := by
    rw [hw.2.2.1 s.core.asids.length (by simp)]
    have hv := hw.1.1.1
    simp only [Objects.Capacities.valid, Objects.Record.check2, Bool.and_eq_true,
      decide_eq_true_eq] at hv
    exact hv.1.1.1.1.1.1.1.1.1.1
  have hu := u.unused
  simp only [Core.unused, Bool.and_eq_true] at hu
  rcases ha : s.core.asids with _ | ⟨a, l⟩
  · simp [ha] at hl
  · have h0 : a = ⟨false, 0⟩ := by
      have := hu.1.2
      simp only [ha, List.all_cons, Bool.and_eq_true, beq_iff_eq] at this
      exact this.1
    subst h0
    exact ⟨rfl, by simp [Core.chooseAsid, ha, List.findIdx?_cons]⟩

/-! ## The call -/

/-- The state after the boot of the root in process slot `p` and thread slot `q`, which held the
free slots `x` and `y`, with the state `caps` of the layer of the first capabilities. -/
def after (s : State) (caps : Composed) (plan : RootPlan) (now : UInt64) (x y : Slot)
    (p q : UInt32) : State :=
  let root := rootRef s.core.caps.kernel x p
  { s with
    records := s.records.set p.toNat ⟨none, some ⟨root, plan.entry, 0, some plan⟩⟩
    core := { s.core with
      caps
      ledger := LedgerLemmas.rooted s.core.ledger q y now
      links := s.core.links.set p.toNat .none
      alive := s.core.alive.set p.toNat true
      processOf := s.core.processOf.set q.toNat (some root)
      ready := s.core.ready.set q.toNat true
      asids := s.core.asids.set 0 ⟨true, 1⟩
      spaces := s.core.spaces.set p.toNat (some ⟨1, 1⟩) } }

/-- What a successful boot found, and `caps`, what it made of the layer below. -/
structure Boot (s : State) (caps : Composed) (committed : UInt64) (plan : RootPlan) (x y : Slot)
    (p q : UInt32) : Prop where
  unbooted : Unbooted s
  checks : s.bootRootChecks = .ok ()
  ledger : LedgerLemmas.Boots s.core.ledger q y
  run : FirstCaps.bootRoot s.core.caps committed s.limits.rootPrivatePages.toUInt64
    (UInt64.ofNat (rootPages plan)) =
      .ok (caps, rootRef s.core.caps.kernel x p, threadRef s.core.caps.kernel y q)
  caps : Booted s.core.caps caps committed s.limits.rootPrivatePages.toUInt64
    (UInt64.ofNat (rootPages plan)) x y p q
  pages : rootPages plan ≤ s.limits.rootPrivatePages.toNat

private theorem pages_toNat {m : UInt32} (hp : rootPages plan ≤ m.toNat) :
    (UInt64.ofNat (rootPages plan)).toNat = rootPages plan :=
  UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt hp (Nat.lt_trans m.toNat_lt (by decide)))

/-- After its checks `boot_root` is `after`, for the state that the layer below gives. -/
private theorem bootRoot_eq (hl : FirstCaps.Holds s.core.caps) (h : s.Holds)
    (hk : s.bootRootChecks = .ok ()) (hp : rootPages plan ≤ s.limits.rootPrivatePages.toNat)
    {r th : ObjectRef} (e : FirstCaps.bootRoot s.core.caps committed
      s.limits.rootPrivatePages.toUInt64 (UInt64.ofNat (rootPages plan)) = .ok (caps, r, th)) :
    ∃ x y p q, Boot s caps committed plan x y p q ∧ s.bootRoot committed plan now false =
      .ok (after s caps plan now x y p q, .plan .cloneKernel) := by
  have hr := ((StagingRowLemmas.bootRootChecks_follows s).of_ok hk).2.2
  have u := unbooted_of h hr
  obtain ⟨x, y, p, q, hB, rfl, rfl⟩ := BootLayerLemmas.bootRoot_ok hl e
  have hL := LedgerLemmas.boots_of_holds h.1 h.2.2.2.2.2.2.2 hr hB.facts.threadVacant
    hB.facts.threadFree
  refine ⟨x, y, p, q, ⟨u, hk, hL, e, hB, hp⟩, ?_⟩
  obtain ⟨ha, hc⟩ := chooseAsid_zero h.1 u
  have hp' : ¬ s.limits.rootPrivatePages.toUInt64.toNat < rootPages plan := by
    simpa using hp
  simp only [State.bootRoot, hk, ok_bind, Core.makeRoot, hc, privatePages_eq, hp', ↓reduceIte, e,
    Except.mapError, LedgerLemmas.bootRoot_eq hL now]
  simp only [Core.start, List.getD_eq_getElem?_getD, ha]
  rfl

/-- A success of `boot_root` is `after`, with the copy of the lower kernel set as its plan. -/
theorem bootRoot_ok (hl : FirstCaps.Holds s.core.caps) (h : s.Holds)
    (e : s.bootRoot committed plan now false = .ok (s', step)) :
    step = .plan .cloneKernel ∧ ∃ caps x y p q, Boot s caps committed plan x y p q ∧
      s' = after s caps plan now x y p q := by
  have e' := e
  unfold State.bootRoot at e
  rw [except_bind_ok] at e; obtain ⟨_, hk, e⟩ := e
  rw [except_bind_ok] at e; obtain ⟨_, hm, -⟩ := e
  unfold Core.makeRoot at hm
  rw [except_bind_ok] at hm; obtain ⟨_, -, hm⟩ := hm
  rw [privatePages_eq] at hm
  by_cases hp : s.limits.rootPrivatePages.toUInt64.toNat < rootPages plan
  · simp only [hp, ↓reduceIte] at hm; cases hm
  simp only [hp, ↓reduceIte] at hm
  rw [except_bind_ok] at hm; obtain ⟨⟨caps, r, th⟩, hb, -⟩ := hm
  obtain ⟨x, y, p, q, hB, he⟩ := bootRoot_eq (now := now) hl h hk (by simpa using hp)
    (BootLayerLemmas.mapError_ok.1 hb)
  cases e'.symm.trans he
  exact ⟨rfl, caps, x, y, p, q, hB, rfl⟩

/-- `boot_root` succeeds when its checks do and the private pages of its plan are within the
limit. -/
theorem bootRoot_run (hl : FirstCaps.Holds s.core.caps) (h : s.Holds)
    (hs : 2 ≤ s.core.caps.state.slots) (hr : s.core.ledger.state.ledger.rootAdmitted = false)
    (hp : rootPages plan ≤ s.limits.rootPrivatePages.toNat) :
    ∃ a, s.bootRoot committed plan now false = .ok a := by
  have hu := (unbooted_of h hr).unused
  simp only [Core.unused, Bool.and_eq_true, beq_iff_eq] at hu
  obtain ⟨x, y, p, q, hF⟩ := OccupyRootLemmas.rootFacts_of (k := s.core.caps.kernel) h.1.1.1
    (loaded := s.limits.rootPrivatePages.toUInt64) (pages := UInt64.ofNat (rootPages plan))
    hu.1.1.1 hu.1.1.2 hu.2 (by simpa [pages_toNat hp] using hp)
  obtain ⟨caps, e⟩ := BootLayerLemmas.bootRoot_run (committed := committed) hl hs hF
  have hk : s.bootRootChecks = .ok () := by
    unfold State.bootRootChecks
    simp only [Nat.not_lt.2 hs, hr, ↓reduceIte, Bool.false_eq_true]
    rfl
  obtain ⟨_, _, _, _, -, he⟩ := bootRoot_eq (now := now) hl h hk hp e
  exact ⟨_, he⟩

/-! ## The invariants -/

/-- The slots of the root are within the lists of the state, and the threads are paired. -/
private theorem inRange (h : s.Holds) (hB : Boot s caps committed plan x y p q) :
    ThreadLemmas.Paired s.core ∧ p.toNat < s.records.length ∧ p.toNat < s.core.alive.length ∧
      p.toNat < s.core.spaces.length ∧ q.toNat < s.core.ready.length := by
  have hp := (slot?_eq_some_iff.1 hB.caps.facts.processVacant).1
  have hq := (slot?_eq_some_iff.1 hB.caps.facts.threadVacant).1
  obtain ⟨-, -, hs, ht, -⟩ := h.1
  have hn := fun n hn => Nat.lt_of_lt_of_eq hp (hs n hn).symm
  exact ⟨⟨ht _ (by simp), h.2.2.2.2.2.2.1.1⟩, hn _ (by simp), hn _ (by simp), hn _ (by simp),
    Nat.lt_of_lt_of_eq hq (ht _ (by simp)).symm⟩

/-- The boot enters the root and its thread, owned by the kernel domain. -/
theorem entered (hB : Boot s caps committed plan x y p q) :
    Entered s.core (after s caps plan now x y p q).core (rootRef s.core.caps.kernel x p)
      (threadRef s.core.caps.kernel y q) .kernel := by
  have hF := hB.caps.facts
  have hs := hB.caps.slot?
  obtain ⟨hc, hf, -, -⟩ := hB.caps.frame
  have place : ∀ (u : Pool) (i : UInt32) (z : Slot) (r : Objects.QuotaRecord),
      s.core.caps.kernel.table.slot? u i.toNat = some z → z.isFree = true →
      caps.kernel.table.slot? u i.toNat = some (taken .kernel z r) →
      (∀ j, j ≠ i.toNat → caps.kernel.table.slot? u j = s.core.caps.kernel.table.slot? u j) →
      Placed s.core (after s caps plan now x y p q).core u
        ⟨s.core.caps.kernel.table.number u, i, z.generation⟩ .kernel := by
    intro u i z r h₁ h₂ h₃ h₄
    rw [show s.core.caps.kernel.table.number u = caps.kernel.table.number u by
      unfold Objects.ObjectTable.number Objects.ObjectTable.numberNat; rw [hf]]
    have := Placed.of_slots (c := s.core) (c' := (after s caps plan now x y p q).core) hf h₁ h₃
      (owner?_none_of_isFree h₂) rfl fun j hj => congrArg _ (h₄ j hj)
    rwa [UInt32.ofNat_toNat] at this
  exact ⟨fun u => congrArg (·.capacity u) hc,
    place _ p x _ hF.processVacant hF.processFree (by simp [hs]; rfl) fun j hj => by simp [hs, hj],
    place _ q y _ hF.threadVacant hF.threadFree (by simp [hs]; rfl) fun j hj => by simp [hs, hj],
    rfl, ⟨_, rfl⟩, rfl, rfl, rfl⟩

private theorem take_sameThreads {t t' : Objects.ObjectTable}
    (h : LedgerLemmas.SameThreads t' t) (i : Nat) (z : Slot) :
    LedgerLemmas.SameThreads (take t' .thread i z) (take t .thread i z) := by
  unfold take
  rw [h.reads.2.2]
  exact h.write i z _

/-- After the boot the object table has the thread pool of the ledger. -/
private theorem sameThreads (hB : Boot s caps committed plan x y p q) :
    LedgerLemmas.SameThreads caps.kernel.table
      (LedgerLemmas.occupied s.core.table q.toNat .kernel y) := by
  obtain ⟨z, hz⟩ := hB.caps.table
  rw [hz]
  have h := take_sameThreads (t' := take s.core.table .process p.toNat (taken .kernel x
    (OccupyRootLemmas.rootRecord s.core.table committed s.limits.rootPrivatePages.toUInt64
      (UInt64.ofNat (rootPages plan)))))
    ((LedgerLemmas.sameThreads_setCounts _ (by decide) _).trans
      (LedgerLemmas.sameThreads_setSlot _ (by decide) _ _)) q.toNat (taken .kernel y y.record)
  exact (LedgerLemmas.sameThreads_setSlot _ (by decide) _ _).trans ⟨h.caps, h.first, h.pool⟩

/-- After the boot the cursors are settled: the only one is that of the root, whose thread is the
only one and has no context yet. -/
private theorem after_cursors (h : s.Holds) (hB : Boot s caps committed plan x y p q) :
    (after s caps plan now x y p q).CursorSettled := by
  have u := hB.unbooted
  have hE := entered (now := now) hB
  obtain ⟨hP, hp, -⟩ := inRange h hB
  have hr : (after s caps plan now x y p q).records[p.toNat]? =
      some ⟨none, some ⟨rootRef s.core.caps.kernel x p, plan.entry, 0, some plan⟩⟩ :=
    List.getElem?_set_self hp
  refine ⟨fun i hi => ?_, fun j hj => ?_⟩
  · unfold State.cursorSettled
    by_cases hip : i = p.toNat
    · subst hip
      have h1 : (after s caps plan now x y p q).core.objectAt .process p.toNat = some _ :=
        hE.process.new
      have h2 : (after s caps plan now x y p q).core.ownerAt .process p.toNat = some .kernel :=
        hE.process.owner
      have h3 := hP.context_new hE
      simp only [List.getD_eq_getElem?_getD, hr, Option.getD_some, h1, h2, hP.threadOf_new hE,
        Option.any_some, beq_self_eq_true, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
      rw [List.getD_eq_getElem?_getD] at h3
      exact ⟨(plans_pos ⟨0, 0, 0, []⟩ s.limits plan).2, by rw [h3]; rfl⟩
    · have hi' : i < s.records.length := by simpa [after] using hi
      have h1 : (after s caps plan now x y p q).records.getD i .empty = .empty := by
        rw [show (after s caps plan now x y p q).records = s.records.set p.toNat _ from rfl,
          getD_set_ne hip, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
        exact u.records _ (List.getElem_mem hi')
      simp only [h1]; rfl
  · by_cases hjq : j = q.toNat
    · refine .inr (.inr (List.any_eq_true.2 ⟨_, List.mem_of_getElem? hr, ?_⟩))
      subst hjq
      simpa using hP.entered hE |>.threadOf_iff.1 (hP.threadOf_new hE)
    · exact .inl (by rw [(hE.thread.kept j hjq).1, u.thread]; rfl)

/-- After the boot the only address space is that of the root, with the first ASID. -/
private theorem after_spaces (h : s.Holds) (hB : Boot s caps committed plan x y p q) (i : Nat) :
    (after s caps plan now x y p q).core.spaceHeld i = true := by
  have hF := hB.caps.facts
  unfold Core.spaceHeld
  by_cases hip : i = p.toNat
  · subst hip
    obtain ⟨-, -, -, hp, -⟩ := inRange h hB
    have h0 : (after s caps plan now x y p q).core.asids[0]? = some ⟨true, 1⟩ :=
      List.getElem?_set_self
        (List.getElem?_eq_some_iff.1 (chooseAsid_zero h.1 hB.unbooted).1).1
    have h1 : (after s caps plan now x y p q).core.spaces.getD p.toNat none = some ⟨1, 1⟩ := by
      rw [List.getD_eq_getElem?_getD]
      exact congrArg (·.getD none) (List.getElem?_set_self hp)
    rw [h1]
    simp only [Option.any_some, h0, Bool.or_eq_true, Bool.and_eq_true, beq_self_eq_true,
      List.all_eq_true]
    refine .inr ⟨by decide, fun b hb => ?_⟩
    rw [show (after s caps plan now x y p q).core.spaces = s.core.spaces.set p.toNat _ from rfl,
      List.take_set_of_le (Nat.le_refl _)] at hb
    rw [hB.unbooted.spaces b (List.mem_of_mem_take hb)]; rfl
  · rw [((entered (now := now) hB).process.kept i hip).1, hB.unbooted.process]; rfl

/-- The state after the boot keeps the eight invariants. -/
private theorem after_holds (h : s.Holds) (hB : Boot s caps committed plan x y p q) :
    (after s caps plan now x y p q).Holds := by
  have hC := after_cursors (now := now) h hB
  have hS := after_spaces (now := now) h hB
  have u := hB.unbooted
  obtain ⟨hw, -, -, -, -, hch, hth, hpo⟩ := h
  have hE := entered (now := now) hB
  have hO := LedgerLemmas.rooted_occupies hB.ledger now hw.2.1 hpo.1
  have hT := (hO.sameThreads (LedgerLemmas.sameThreads_of_holds hpo)).trans (sameThreads hB).symm
  have hr : ∀ r ∈ (after s caps plan now x y p q).records, r.staged = none := fun r hr => by
    rcases List.mem_or_eq_of_mem_set hr with hr | rfl
    · rw [u.records r hr]; rfl
    · rfl
  refine ⟨⟨bootRoot_wellFormed_step hw.1 hB.caps.projects, hO.wellFormed, fun n hn => ?_,
      fun n hn => ?_, hw.2.2.2.2.1.trans (hE.capacity _).symm, hw.2.2.2.2.2.1, hw.2.2.2.2.2.2.1,
      fun r h => by rw [hr r h]; rfl⟩,
    fun i hi => ?_, fun r h => by rw [hr r h]; rfl, fun r h => by rw [hr r h]; rfl, hC,
    (hE.linked_root ⟨hw.2.2.1 _ (by simp), hch⟩ u.process rfl).1.2,
    ThreadLemmas.threadsPaired_of_entered hE (hw.2.2.2.1 _ (by simp)) (by simp [after]) rfl hth,
    hO.holds, hT.caps, hT.first, hT.pool, hO.root.trans hB.caps.frame.2.2.2.symm,
    by rw [show (after s caps plan now x y p q).core.caps.kernel.booted = true from
      hB.caps.frame.2.2.2]; rfl, fun i _ => hS i⟩
  · rw [hE.capacity]; exact hw.2.2.1 n (by simpa [after] using hn)
  · rw [hE.capacity]; exact hw.2.2.2.1 n (by simpa [after] using hn)
  · by_cases hip : i = p.toNat
    · subst hip
      exact .inl (Option.isSome_iff_exists.2 ⟨_, hE.process.new⟩)
    · have hi' : i < s.records.length := by simpa [after] using hi
      refine .inr ((List.getElem?_set_ne (Ne.symm hip)).trans ?_)
      rw [List.getElem?_eq_getElem hi', u.records _ (List.getElem_mem hi')]

private theorem stepBy_ok (hl : FirstCaps.Holds s.core.caps) (h : s.Holds)
    (e : StepBy .bootRoot s s') : ∃ caps committed plan now x y p q,
      Boot s caps committed plan x y p q ∧ s' = after s caps plan now x y p q := by
  obtain ⟨c, hc, e⟩ := e
  cases c with
  | bootRoot committed plan now =>
    change (s.bootRoot committed plan now false).map (·.1) = .ok s' at e
    cases hb : s.bootRoot committed plan now false with
    | error => rw [hb] at e; cases e
    | ok b =>
      rw [hb] at e; cases e
      obtain ⟨-, caps, x, y, p, q, hB, he⟩ := bootRoot_ok hl h hb
      exact ⟨caps, _, _, _, x, y, p, q, hB, he⟩
  | _ => cases hc

/-- `boot_root` keeps the eight invariants. -/
theorem bootRoot_holds (hl : FirstCaps.Holds s.core.caps) (h : s.Holds)
    (e : StepBy .bootRoot s s') : s'.Holds := by
  obtain ⟨_, _, _, _, _, _, _, _, hB, rfl⟩ := stepBy_ok hl h e
  exact after_holds h hB

/-- `boot_root` keeps the four invariants of the layer of the first capabilities. -/
theorem bootRoot_caps (hl : FirstCaps.Holds s.core.caps) (h : s.Holds)
    (e : StepBy .bootRoot s s') : FirstCaps.Holds s'.core.caps := by
  obtain ⟨_, _, _, _, _, _, _, _, hB, rfl⟩ := stepBy_ok hl h e
  exact hB.caps.keeps

/-! ## The projections -/

/-- `BootRootProjects` holds. -/
theorem bootRoot_projects : BootRootProjects := by
  intro s s' committed plan now step hl h e
  obtain ⟨-, caps, x, y, p, q, hB, rfl⟩ := bootRoot_ok hl h e
  refine ⟨hB.pages, apply_bootRoot_ok.2 ⟨hB.unbooted.booted, hB.caps.projects⟩, ?_⟩
  simp only [FirstCaps.apply, hB.unbooted.booted, Bool.false_eq_true, ↓reduceIte, hB.run]
  rfl

/-- `BootRootProjectsLedger` holds. -/
theorem bootRoot_projectsLedger : BootRootProjectsLedger := by
  intro s s' committed plan now step hl h e
  obtain ⟨-, caps, x, y, p, q, hB, rfl⟩ := bootRoot_ok hl h e
  refine ⟨?_, rfl⟩
  rw [show s.core.table.choose (s.core.table.number .thread) .control = .ok q from
    hB.caps.facts.thread]
  simp only [Except.toOption, Option.bind_some, ledgerAfter,
    LedgerLemmas.bootRoot_apply hB.ledger now]
  rfl

/-! ## The parts of the properties -/

/-- The part of `ErrorsAsListed` on `boot_root`. -/
theorem bootRoot_errors (hl : FirstCaps.Holds s.core.caps) (h : s.Holds) {e : Error}
    (committed : UInt64) (plan : RootPlan) (now : UInt64)
    (hp : rootPages plan ≤ s.limits.rootPrivatePages.toNat) :
    s.bootRoot committed plan now false = .error e ↔
      firstBroken [(s.core.caps.state.slots < 2, .rootSlots),
        (s.core.ledger.state.ledger.rootAdmitted, .amountRejected)] = some e := by
  refine ((StagingRowLemmas.bootRootChecks_follows s).last (Q := fun _ => True)
    fun _ hk hs => RowLemmas.follows_total ?_).error_iff
  obtain ⟨a, ha⟩ := bootRoot_run (committed := committed) (now := now) hl h hs.1 hs.2 hp
  unfold State.bootRoot at ha
  rw [hk] at ha
  exact ⟨a, ha, trivial⟩

/-- The part of `CreationCharged` on `boot_root`. -/
theorem bootRoot_charged (hl : FirstCaps.Holds s.core.caps) (h : s.Holds)
    (e : s.bootRoot committed plan now false = .ok (s', step)) :
    ∃ i < s'.records.length, ∃ root ∈ s'.core.objectAt .process i,
      ∃ new ∈ childOf s' root, ∃ th ∈ s'.core.objectAt .thread new.2,
        let c := s.core
        let c' := s'.core
        let ordinary (q : Pool) := c.table.capacity q - c.table.reserve q
        let tables := c.table.caps.tablePool.toNat
        new.1 = root ∧ c'.alive[i]? = some true ∧ c'.ready[new.2]? = some true ∧
        (∀ i ∈ Item.all, amounts (c'.table.kernel.get i) =
          let (l, o, x) := amounts (c.table.kernel.get i)
          (l, o, if i = .childProcesses then x + 1 else x)) ∧
        (∀ i ∈ Item.all, amounts (quotaOf c' root i) = match i with
          | .childProcesses => (min (ordinary .process) (ordinary .thread), 0, 0)
          | .endpoints => (ordinary .endpoint, 0, 0)
          | .notifications => (ordinary .notification, 0, 0)
          | .capabilitySlots => (c.caps.state.slots, 2, 0)
          | .committedPages => (committed.toNat, 0, 0)
          | .loadedPages => (s.limits.rootPrivatePages.toNat, rootPages plan, 0)
          | .pageTables => (tables, tables, 0)) ∧
        FirstCapability c c' .process .process .kernel root 0 31 root ∧
        FirstCapability c c' .thread .thread .kernel root 1 15 th := by
  obtain ⟨-, caps, x, y, p, q, hB, rfl⟩ := bootRoot_ok hl h e
  have hF := hB.caps.facts
  have hE := entered (now := now) hB
  obtain ⟨hP, hr, ha, -, hy⟩ := inRange h hB
  refine ⟨p.toNat, by simpa [after] using hr, _, hE.process.new, (_, q.toNat), ?_, _,
    hE.thread.new, rfl, List.getElem?_set_self ha, List.getElem?_set_self hy, fun i _ => ?_,
    fun i _ => ?_, ⟨?_, hE.process.new, hE.process.owner, _, hB.caps.process, ?_⟩,
    ⟨?_, hE.thread.new, hE.thread.owner, _, hB.caps.thread, ?_⟩⟩
  · have h1 : (after s caps plan now x y p q).records[p.toNat]? = some _ :=
      List.getElem?_set_self hr
    unfold childOf
    rw [h1]
    exact congrArg (·.bind fun j => some (rootRef s.core.caps.kernel x p, j)) (hP.threadOf_new hE)
  · rw [show (after s caps plan now x y p q).core.table.kernel = _ from hB.caps.frame.2.2.1]
    unfold OccupyRootLemmas.kernelRecord
    by_cases hi : i = .childProcesses
    · subst hi
      have h1 := (UInt64.toNat_add (s.core.table.kernel.get .childProcesses).control 1).trans
        (Nat.mod_eq_of_lt hF.control)
      rw [quota_get_set_self]
      exact congrArg (fun n => (_, _, n)) h1
    · rw [quota_get_set_ne _ _ hi]
      simp only [hi, ↓reduceIte, amounts]
      rfl
  · have ho : ∀ n u, n ≤ s.core.table.capacity u → (UInt64.ofNat n).toNat = n := fun n u h =>
      UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt h
        (Nat.lt_trans (capacity_lt s.core.table u) (by decide)))
    rw [show quotaOf (after s caps plan now x y p q).core (rootRef s.core.caps.kernel x p) i =
        (OccupyStepLemmas.addUse (OccupyRootLemmas.rootRecord s.core.caps.kernel.table committed
          s.limits.rootPrivatePages.toUInt64 (UInt64.ofNat (rootPages plan)))
            .capabilitySlots 2).get i from
      congrArg (fun o => (o.map (·.record.get i)).getD .zero)
        ((hB.caps.slot? .process p.toNat).trans (ite_eq_left ⟨rfl, rfl⟩))]
    cases i
    · exact congrArg (·, 0, 0) (ho _ .process (Nat.le_trans (Nat.min_le_left _ _) (Nat.sub_le _ _)))
    · exact congrArg (·, 0, 0) (ho _ .endpoint (Nat.sub_le _ _))
    · exact congrArg (·, 0, 0) (ho _ .notification (Nat.sub_le _ _))
    · exact congrArg (·, 2, 0) (UInt64.toNat_ofNat_of_lt'
        (Nat.lt_trans (UInt32.toNat_lt _) (by decide)))
    · rfl
    · exact congr (congrArg (fun a b => (a, b, 0)) (UInt32.toNat_toUInt64 _))
        (pages_toNat hB.pages)
    · rfl
  · rw [show s.core.table.slot? .process _ = some x from hF.processVacant]
    exact hF.processFree
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [show s.core.table.slot? .thread _ = some y from hF.threadVacant]
    exact hF.threadFree
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The items of a boot in process slot `p` and thread slot `q`. -/
private abbrev keys (p q : Nat) : List Key :=
  [.slot .process p, .slot .thread q, .counts .process, .counts .thread, .kernel, .entry p 0,
    .entry p 1, .unallocated, .scheduler, .vmHead p]

private theorem bootKeys_eq (hB : Boot s caps committed plan x y p q) :
    s.bootKeys = keys p.toNat q.toNat := by
  unfold State.bootKeys
  simp only [hB.checks, show s.core.table.choose (s.core.table.number .process) .control = .ok p
    from hB.caps.facts.process, show s.core.table.choose (s.core.table.number .thread) .control =
    .ok q from hB.caps.facts.thread]
  rfl

/-- The part of `WritesWithinKeys` on `boot_root`. -/
theorem bootRoot_writes (hl : FirstCaps.Holds s.core.caps) (h : s.Holds)
    (e : s.bootRoot committed plan now false = .ok (s', step)) :
    State.SameOutside s.bootKeys s s' ∧ s.bootKeys.Nodup ∧ s.bootKeys.length = 10 ∧
      s'.core.freeFrames = s.core.freeFrames ∧
      s'.core.asids = s.core.asids.set 0 ⟨true, 1⟩ := by
  obtain ⟨-, caps, x, y, p, q, hB, rfl⟩ := bootRoot_ok hl h e
  rw [bootKeys_eq hB]
  refine ⟨⟨⟨hB.caps.outside, LedgerLemmas.rooted_sameOutside hB.ledger now,
    fun h => absurd (by simp) h, fun i hi => ?_, fun i hi => ?_, fun _ _ => rfl, List.length_set,
    List.length_set, List.length_set, List.length_set, List.length_set, rfl, rfl, fun _ => rfl⟩,
    List.length_set, fun i hi => ?_, rfl, rfl⟩, by simp, rfl, rfl, rfl⟩
  · have hi : q.toNat ≠ i := fun e => hi (by simp [e])
    exact ⟨(slot?_setCounts _ _ _ _ _).trans (slot?_setSlot_ne _ (.inr (Ne.symm hi))), rfl, rfl,
      List.getElem?_set_ne hi, List.getElem?_set_ne hi, rfl⟩
  · have hi : p.toNat ≠ i := fun e => hi (by simp [e])
    exact ⟨List.getElem?_set_ne hi, List.getElem?_set_ne hi, List.getElem?_set_ne hi⟩
  · exact List.getElem?_set_ne fun e => hi (by simp [e])

/-- The part of `PlansInOrder` on `boot_root`: the first plan, and the cursor at step 0. -/
theorem bootRoot_plans (hl : FirstCaps.Holds s.core.caps) (h : s.Holds)
    (e : s.bootRoot committed plan now false = .ok (s', step)) :
    step = .plan .cloneKernel ∧ ∃ r ∈ s'.records, ∃ k ∈ r.cursor,
      r.staged = none ∧ k.entry = plan.entry ∧ k.step = 0 ∧ k.root = some plan := by
  obtain ⟨rfl, caps, x, y, p, q, hB, rfl⟩ := bootRoot_ok hl h e
  exact ⟨rfl, _, List.mem_of_getElem? (List.getElem?_set_self (inRange h hB).2.1), _, rfl, rfl,
    rfl, rfl, rfl⟩

end Krepi.Proofs.Creation.BootLemmas
