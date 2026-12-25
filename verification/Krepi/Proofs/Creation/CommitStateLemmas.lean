module

public import Krepi.SpecProperties.Creation.Align
public import Krepi.SpecProperties.Creation.Properties
public import Krepi.Proofs.Creation.SpawnLemmas
public import Krepi.Proofs.Creation.StagingRowLemmas
public import Krepi.Proofs.Creation.StagingLemmas
import Mathlib.Util.CountHeartbeats
public import Krepi.Proofs.Creation.LedgerLemmas
public import Krepi.Proofs.Creation.LinkLemmas
import Krepi.Proofs.BudgetLedger.ComposedSpawnLemmas
import Krepi.Proofs.BudgetLedger.StateLemmas
import Krepi.Proofs.BudgetLedger.ThreadSlotLemmas
import Krepi.Proofs.Capabilities.CapFrameLemmas
import Krepi.Proofs.Creation.CreateLemmas
import Krepi.Proofs.Creation.PlanLemmas
import Krepi.Proofs.Creation.SpawnTableLemmas
import Krepi.Proofs.Creation.ThreadLemmas
import Krepi.Proofs.Objects.TableLemmas

/-!
# Creation: the result of `spawn_commit`

`spawn_commit` on the state of the component. `after` is the state after a commit, field by
field, and `Commit` what the call has found and what the layers below have made. A call whose
checks pass gives that state when the thread that makes it is live (`spawnCommit_run`), and a call
that succeeds had a live thread and gave it, whoever made the call (`spawnCommit_ok`). From this
result:

- the child and its thread are the only new process and thread (`Commit.entered`), and those of
  the cursor of the creator (`Commit.childOf_after`);
- the steps of the layers below (`spawnCommit_projects`, `spawnCommit_projectsLedger`);
- the order of the errors (`spawnCommit_errors`, `spawnCommit_succeeds`);
- the first plan with its cursor (`spawnCommit_plans`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Creation.CommitStateLemmas

open Krepi.Spec
open Krepi.Spec.Creation
open Krepi.Spec.Capabilities (Composed)
open Krepi.Spec.Objects (ObjectRef ObjectTable Pool Slot)
open Krepi.SpecProperties.Creation
open Krepi.Proofs.Objects (except_bind_ok owner?_none_of_isFree)
open Krepi.Proofs.Creation.GiveLemmas (Given Ready)
open Krepi.Proofs.Creation.LinkLemmas
open Krepi.Proofs.Creation.OccupyLemmas (PairFacts pairState pair_slot?)
open Krepi.Proofs.Creation.OccupyStepLemmas (fill ok_bind take taken)
open Krepi.Proofs.Creation.SpawnLemmas (Steps)
open Krepi.Proofs.Creation.StagingRowLemmas (CommitChecked spawnCommitChecks_follows)

variable {s s' : State} {decode : ClassDecoding} {creator thread : ObjectRef}
  {a : CommitArguments} {now : UInt64} {k : Checked} {caps : Composed} {new : FirstCaps.Spawned}
  {y : Slot} {step : Step}

/-! ## The state after a commit -/

/-- What a commit passes to the layer of the first capabilities. -/
def layerArgs (k : Checked) : FirstCaps.Spawn :=
  let r := k.staged.request
  { processSlot := r.processSlot, threadSlot := r.threadSlot, processMask := r.processMask
    threadMask := r.threadMask, shares := r.shares, pages := UInt64.ofNat k.pages
    grants := k.staged.grants }

/-- The state after a commit whose checks gave `k` and whose layer of the first capabilities became
`caps` with the new objects `new`; the slot of the new thread held the free slot `y`. -/
def after (s : State) (creator thread : ObjectRef) (a : CommitArguments) (now : UInt64)
    (k : Checked) (caps : Composed) (new : FirstCaps.Spawned) (y : Slot) : State :=
  let c := s.core
  let p := new.child
  let i := new.thread.slot
  let g := (c.asids.getD k.asid default).generation + 1
  { s with
    records := s.records.set creator.slot.toNat ⟨some k.staged, some ⟨p, a.entry, 0, none⟩⟩
    core := { c with
      caps
      ledger := LedgerLemmas.spawned (LedgerLemmas.requeued c thread now) thread i y
        (.process creator) k.cls a.amounts k.ceiling now
      links := (c.linkChild creator.slot.toNat p.slot.toNat).links
      alive := c.alive.set p.slot.toNat true
      processOf := c.processOf.set i.toNat (some p)
      ready := c.ready.set i.toNat true
      dispatch := LedgerLemmas.redispatched c thread now
      asids := c.asids.set k.asid ⟨true, g⟩
      spaces := c.spaces.set p.slot.toNat (some ⟨k.asid + 1, g⟩)
      freeFrames := c.freeFrames - k.pages } }

/-- What a commit has found and made. The checks gave `k`; the thread of the call is live, and the
root is booted; the layer of the first capabilities made `caps` and `new` by its steps, with every
initial capability ready and given, from the facts of a pair of free slots; and the ledger can
charge the dispatch and admit the new thread, whose slot was the free slot `y`. -/
structure Commit (s : State) (decode : ClassDecoding) (creator thread : ObjectRef)
    (a : CommitArguments) (k : Checked) (caps : Composed) (new : FirstCaps.Spawned)
    (y : Slot) : Prop where
  checks : s.spawnCommitChecks decode creator thread a = .ok k
  checked : CommitChecked s decode creator thread a k
  fits : StagingLemmas.Fits s k.staged
  live : s.core.objectAt .thread thread.slot.toNat = some thread
  booted : s.core.caps.kernel.booted = true
  run : FirstCaps.spawnCommit s.core.caps creator (layerArgs k) = .ok (caps, new)
  layer : ∃ kn s1 s2 s3 cs x, Steps s.core.caps caps creator (layerArgs k) new kn s1 s2 s3 ∧
    (∀ g ∈ (layerArgs k).initial new.process new.threadHandle, Ready s2 creator new.child g) ∧
    Given s2 s3 creator new.child ((layerArgs k).initial new.process new.threadHandle) ∧
    PairFacts s.core.caps.kernel creator k.staged.request.shares (UInt64.ofNat k.pages) cs x y
      new.child.slot new.thread.slot ∧
    kn = pairState s.core.caps.kernel creator k.staged.request.shares (UInt64.ofNat k.pages) cs x y
      new.child.slot.toNat new.thread.slot.toNat ∧
    new.child = ⟨s.core.table.number .process, new.child.slot, x.generation⟩ ∧
    new.thread = ⟨s.core.table.number .thread, new.thread.slot, y.generation⟩
  ledger : LedgerLemmas.Ready s.core thread new.thread.slot y k.cls a.amounts k.ceiling

/-! ## The call -/

/-- The private pages of a staged image are a machine word. -/
private theorem pages_lt (h : CommitChecked s decode creator thread a k) : k.pages < 2 ^ 64 :=
  Nat.lt_of_le_of_lt h.within (Nat.lt_trans (UInt32.toNat_lt _) (by decide))

/-- A commit whose checks pass succeeds when the thread that makes it is live. -/
theorem spawnCommit_run (hf : FirstCaps.Holds s.core.caps) (hs : s.Holds)
    (hk : s.spawnCommitChecks decode creator thread a = .ok k)
    (ht : s.core.objectAt .thread thread.slot.toNat = some thread) (now : UInt64) :
    ∃ caps new y, Commit s decode creator thread a k caps new y ∧
      s.spawnCommit decode creator thread a now false =
        .ok (after s creator thread a now k caps new y, .plan .cloneKernel) := by
  have hc := ((spawnCommitChecks_follows hs.1.1.1 decode creator thread a).of_ok hk).2
  obtain ⟨-, hft, -⟩ := StagingLemmas.fits_of_stagedBy hs hc.staged
  have h1 := hft.1
  have h2 := hft.2.1
  simp only [Staged.shaped, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h1
  simp only [Staged.slotsDistinct, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h2
  obtain ⟨caps, new, kn, s1, s2, s3, hrun, hS, hR, hG⟩ :=
    SpawnLemmas.spawnCommit_run (a := layerArgs k) hf ⟨hc.creator,
      by rw [layerArgs, UInt64.toNat_ofNat_of_lt' (pages_lt hc)]; exact hc.share,
      hc.process, hc.thread, hc.processSlot, hc.threadSlot, h2.1, h1.1.1.1.1.2, h1.1.1.1.2,
      h1.1.2, h2.2, hc.sources⟩
  obtain ⟨cs, x, y, p, q, hF, hkn, hp, hq⟩ := hS.occupied.facts
  obtain rfl : new.child.slot = p := by rw [hp]
  obtain rfl : new.thread.slot = q := by rw [hq]
  have hL := LedgerLemmas.ready_of_holds hs.1 hs.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2 ht hF.threadVacant
    hF.threadFree hc.amounts hc.held hc.below.1 hc.below.2
  refine ⟨caps, new, y, ⟨hk, hc, hft, ht, hs.2.2.2.2.2.2.2.2.2.2.2.1.symm.trans hL.root, hrun,
    ⟨kn, s1, s2, s3, cs, x, hS, hR, hG, hF, hkn, hp, hq⟩, hL⟩, ?_⟩
  have hrun' : FirstCaps.spawnCommit s.core.caps creator
    { processSlot := k.staged.request.processSlot, threadSlot := k.staged.request.threadSlot
      processMask := k.staged.request.processMask, threadMask := k.staged.request.threadMask
      shares := k.staged.request.shares, pages := UInt64.ofNat k.pages
      grants := k.staged.grants } = .ok (caps, new) := hrun
  simp only [State.spawnCommit, hk, ok_bind, Core.makeChild, hrun', Except.mapError,
    LedgerLemmas.requeue_eq hL now, LedgerLemmas.requeued_spawn_eq hL now]
  rfl

/-- The thread of a commit that succeeds is live, whoever makes the call: a thread slot that was
free holds nothing of the amounts. -/
private theorem live_of_ok (hs : s.Holds)
    (hc : CommitChecked s decode creator thread a k) {x : Core × FirstCaps.Spawned}
    (hm : s.core.makeChild creator thread k a.amounts now = .ok x) :
    s.core.objectAt .thread thread.slot.toNat = some thread := by
  have ha := hs.2.2.2.2.2.2.2
  by_cases hd : ∃ d ∈ s.core.dispatch, d.owner = thread
  · obtain ⟨d, hd, rfl⟩ := hd
    have := hs.2.2.2.2.2.2.1.2.2
    rw [Option.mem_def.1 hd] at this
    simp only [Option.all_some, Bool.and_eq_true, beq_iff_eq] at this
    exact this.2
  obtain ⟨sl, hl, -⟩ := hc.creator
  have hb : s.core.ledger.state.ledger.rootAdmitted = true :=
    ha.2.2.2.2.1.trans (CreateLemmas.booted_of_live ha hl)
  unfold Core.makeChild at hm
  obtain ⟨⟨caps, new⟩, -, hm⟩ := except_bind_ok.1 hm
  obtain ⟨c1, hq, hm⟩ := except_bind_ok.1 hm
  obtain ⟨l, hl, -⟩ := except_bind_ok.1 hm
  obtain rfl : s.core = c1 := by
    unfold Core.requeue at hq
    split at hq
    · rename_i d hd'
      rw [ite_eq_right fun e => hd ⟨d, hd', e⟩] at hq
      exact Except.ok.inj hq
    · exact Except.ok.inj hq
  rw [BudgetLedger.exc_mapError_ok] at hl
  obtain ⟨t, child, s1, h1, h2, -, -⟩ := BudgetLedger.spawn_apply_ok (c := s.core.ledger)
    (c' := l) ((ite_eq_left hb).trans (congrArg some hl))
  obtain ⟨sl', hsl, hfree, hcap, hn, hkept, -, rfl⟩ := BudgetLedger.occupyThread_ok h1
  have hcl := (ha.1.2.1 new.thread.slot.toNat (Proofs.Objects.slot?_eq_some_iff.1 hsl).1
    (BudgetLedger.threadSlot_allocatedAt_of_free hsl hfree)).1
  obtain ⟨h3, h4, -⟩ := BudgetLedger.spawn_admit_records
    (s := { s.core.ledger.state with table := t })
    ⟨hs.1.2.1.1.1, hs.1.2.1.1.2.trans (hcap _).symm⟩ (d := ⟨s.core.ledger.state.table.number .thread,
      new.thread.slot, sl'.generation⟩) hcl h2
  have h5 := (BudgetLedger.threadSlot_resolve_congr (s := s.core.ledger.state)
    (s' := { s.core.ledger.state with table := t }) (hn _)
    (hkept _ fun e => h4 (UInt32.toNat_inj.1 e))).symm.trans h3
  obtain ⟨-, -, h6, sl', h7, h8⟩ := BudgetLedger.resolve_ok h5
  obtain ⟨r1, r2, -⟩ := (LedgerLemmas.sameThreads_of_holds ha).reads
  rw [r2] at h6
  rw [r1] at h7
  refine (objectAt_of_resolve (k := .thread) (s := sl') ?_ rfl).1
  simp [ObjectTable.resolve, Objects.Kind.pool?, h6, h7, h8]

/-- **The result of `spawn_commit`**, for any arguments: a success is `after`, with the copy of the
lower kernel set as its plan. -/
theorem spawnCommit_ok (hf : FirstCaps.Holds s.core.caps) (hs : s.Holds)
    (e : s.spawnCommit decode creator thread a now false = .ok (s', step)) :
    step = .plan .cloneKernel ∧ ∃ k caps new y, Commit s decode creator thread a k caps new y ∧
      s' = after s creator thread a now k caps new y := by
  have e' := e
  unfold State.spawnCommit at e'
  obtain ⟨k, hk, e'⟩ := except_bind_ok.1 e'
  obtain ⟨x, hm, -⟩ := except_bind_ok.1 e'
  obtain ⟨caps, new, y, hC, h⟩ := spawnCommit_run hf hs hk (live_of_ok hs
    ((spawnCommitChecks_follows hs.1.1.1 decode creator thread a).of_ok hk).2 hm) now
  cases e.symm.trans h
  exact ⟨rfl, k, caps, new, y, hC, rfl⟩

/-- A transition of `spawn_commit` is a commit. -/
theorem stepBy_ok (hf : FirstCaps.Holds s.core.caps) (hs : s.Holds)
    (e : StepBy .spawnCommit s s') : ∃ decode creator thread a now k caps new y,
      Commit s decode creator thread a k caps new y ∧
        s' = after s creator thread a now k caps new y := by
  obtain ⟨c, hc, e⟩ := e
  cases c <;> cases hc
  rename_i decode creator thread a now
  change (s.spawnCommit decode creator thread a now false).map (·.1) = .ok s' at e
  cases hb : s.spawnCommit decode creator thread a now false with
  | error => rw [hb] at e; cases e
  | ok b =>
    rw [hb] at e; cases e
    obtain ⟨-, k, caps, new, y, h⟩ := spawnCommit_ok hf hs hb
    exact ⟨_, _, _, _, _, k, caps, new, y, h⟩

/-! ## The child and its thread -/

namespace Commit

variable (h : Commit s decode creator thread a k caps new y)
include h

/-- The creator is a live process. -/
theorem creator_live : s.core.objectAt .process creator.slot.toNat = some creator := by
  obtain ⟨sl, hl, -⟩ := h.checked.creator
  exact (objectAt_of_resolve hl rfl).1

/-- The object table after a commit has the capacities, the pool numbers, and the states and the
generations of the slots after the occupation: that of the child and that of its thread, both
allocated for the creator, and every other slot as before. -/
theorem table : caps.kernel.table.caps = s.core.table.caps ∧
    caps.kernel.table.first = s.core.table.first ∧ ∀ u j,
      (caps.kernel.table.slot? u j).map (fun x => (x.owner?, x.generation)) =
        if u = .process ∧ j = new.child.slot.toNat then
          some (some (.process creator), new.child.generation)
        else if u = .thread ∧ j = new.thread.slot.toNat then
          some (some (.process creator), new.thread.generation)
        else (s.core.table.slot? u j).map fun x => (x.owner?, x.generation) := by
  obtain ⟨kn, s1, s2, s3, cs, x, hS, -, -, hF, hkn, hp, hq⟩ := h.layer
  have hX := (hS.two.2.2.trans hS.grown).objects
  rw [← SpawnTableLemmas.Steps.final hS] at hX
  have hO := OccupyLemmas.pair_occupies hF
  rw [← hkn] at hO
  refine ⟨hX.1.trans hO.1, hX.2.1.trans hO.2.1, fun u j => ?_⟩
  have h1 : (caps.kernel.table.slot? u j).map (fun x => (x.owner?, x.generation)) =
      (kn.table.slot? u j).map fun x => (x.owner?, x.generation) := by
    cases hz : kn.table.slot? u j with
    | none => rw [show caps.kernel.table.slot? u j = none from hX.slot?_none hz]
    | some z =>
      obtain ⟨z', h1, h2, h3⟩ := hX.slot? hz
      rw [show caps.kernel.table.slot? u j = some z' from h1]
      simp [Slot.owner?, h2, h3]
  rw [h1, hkn, pair_slot? hF]
  split
  · exact congrArg (fun g => some (some _, g)) (congrArg ObjectRef.generation hp).symm
  split
  · exact congrArg (fun g => some (some _, g)) (congrArg ObjectRef.generation hq).symm
  split
  · rename_i e
    rw [e.1, e.2, show s.core.table.slot? .process _ = some cs from
      (OccupyStepLemmas.resolve_slot? hF.live).1]
    rfl
  · rfl

/-- **A commit enters the child and its thread**, both owned by the creator. -/
theorem entered : Entered s.core (after s creator thread a now k caps new y).core new.child
    new.thread (.process creator) := by
  obtain ⟨hc, hf, hs⟩ := h.table
  obtain ⟨kn, s1, s2, s3, cs, x, hS, -, -, hF, hkn, hp, hq⟩ := h.layer
  have place : ∀ (u : Pool) (r : ObjectRef) (z : Slot), s.core.table.slot? u r.slot.toNat = some z →
      z.isFree = true → r.pool = s.core.table.number u →
      (caps.kernel.table.slot? u r.slot.toNat).map (fun x => (x.owner?, x.generation)) =
        some (some (.process creator), r.generation) →
      (∀ j, j ≠ r.slot.toNat →
        (caps.kernel.table.slot? u j).map (fun x => (x.owner?, x.generation)) =
          (s.core.table.slot? u j).map fun x => (x.owner?, x.generation)) →
      Placed s.core (after s creator thread a now k caps new y).core u r (.process creator) := by
    intro u r z h1 h2 h3 h4 h5
    obtain ⟨z', h6, h7⟩ := Option.map_eq_some_iff.1 h4
    obtain ⟨h7, h8⟩ := Prod.mk.inj h7
    have := Placed.of_slots (c := s.core) (c' := (after s creator thread a now k caps new y).core)
      hf h1 h6 (owner?_none_of_isFree h2) h7 h5
    have hn : (after s creator thread a now k caps new y).core.table.number u = r.pool := by
      rw [h3]; unfold ObjectTable.number ObjectTable.numberNat
      rw [show (after s creator thread a now k caps new y).core.table.first = _ from hf]
    rwa [UInt32.ofNat_toNat, h8, hn] at this
  exact ⟨fun u => congrArg (·.capacity u) hc,
    place _ _ x hF.processVacant hF.processFree (congrArg ObjectRef.pool hp) (by simp [hs])
      fun j hj => by simp [hs, hj],
    place _ _ y hF.threadVacant hF.threadFree (congrArg ObjectRef.pool hq) (by simp [hs])
      fun j hj => by simp [hs, hj],
    rfl, ⟨_, rfl⟩, rfl, rfl, rfl⟩

/-- The slot of the creator has a record, which held what was staged and no cursor. -/
theorem record (hs : s.Holds) : creator.slot.toNat < s.records.length ∧
    s.records[creator.slot.toNat]? = some ⟨some k.staged, none⟩ := by
  have h1 := StagingLemmas.slot_lt hs (by rw [h.creator_live]; rfl)
  refine ⟨h1, ?_⟩
  have h2 := h.checked.staged
  unfold stagedBy at h2
  rw [List.getElem?_eq_getElem h1] at h2 ⊢
  split at h2
  · rename_i t e
    rw [e, h2]
  · cases h2

/-- The child that the cursor of the creator names is the new one, and its thread the new one. -/
theorem childOf_after (hs : s.Holds) : childOf (after s creator thread a now k caps new y) creator =
    some (new.child, new.thread.slot.toNat) := by
  have hP : ThreadLemmas.Paired s.core := ⟨hs.1.2.2.2.1 _ (by simp), hs.2.2.2.2.2.2.1.1⟩
  have h1 : (after s creator thread a now k caps new y).records[creator.slot.toNat]? = some _ :=
    List.getElem?_set_self (h.record hs).1
  unfold childOf
  rw [h1]
  exact congrArg (·.bind fun j => some (new.child, j)) (hP.threadOf_new (h.entered (now := now)))

end Commit

/-! ## The steps of the layers below -/

/-- The private pages of a commit are those of its staged image. -/
theorem Commit.pages (h : Commit s decode creator thread a k caps new y) :
    k.pages = privatePages s k.staged := h.checked.pages

/-- `SpawnCommitProjects` holds. -/
theorem spawnCommit_projects : SpawnCommitProjects := by
  intro s s' decode creator thread a now step hf hs e
  obtain ⟨-, k, caps, new, y, h, rfl⟩ := spawnCommit_ok hf hs e
  have h1 := SpawnLemmas.spawnCommit_projects hf.1 h.booted h.run
  simp only [h.checked.staged, Option.bind_some, ← h.pages]
  exact h1

/-- `SpawnCommitProjectsLedger` holds. -/
theorem spawnCommit_projectsLedger : SpawnCommitProjectsLedger := by
  intro s s' decode creator thread a now step hf hs _ e
  obtain ⟨-, k, caps, new, y, h, rfl⟩ := spawnCommit_ok hf hs e
  obtain ⟨_, _, _, _, _, _, -, -, -, hF, -⟩ := h.layer
  have hd := RowLemmas.classAndCeiling_cases decode a.classAndCeiling
  rw [h.checked.classes] at hd
  obtain ⟨h1, h2, h3⟩ := hd
  rw [Nat.mod_eq_of_lt (by omega)] at h3
  refine ⟨?_, rfl⟩
  rw [show s.core.table.choose (s.core.table.number .thread) .ordinary = .ok new.thread.slot from
    hF.thread]
  simp only [Nat.reducePow] at h2 h3
  simp only [Except.toOption, h2, h3]
  exact LedgerLemmas.commit_projects h.ledger now _

/-! ## The order of the errors -/

/-- `spawn_commit` of the thread that the dispatch gives follows its table: it fails with the error
of the first row that holds, and succeeds when none does. -/
theorem spawnCommit_follows (hf : FirstCaps.Holds s.core.caps) (hs : s.Holds)
    (hr : s.core.CreatorRuns creator thread) : RowLemmas.Follows
      (s.spawnCommit decode creator thread a now false)
      (spawnCommitTable s decode creator thread a) fun _ => True := by
  refine (spawnCommitChecks_follows hs.1.1.1 decode creator thread a).last fun k hk _ =>
    RowLemmas.follows_total ?_
  obtain ⟨caps, new, y, -, h⟩ := spawnCommit_run hf hs hk hr.1 now
  unfold State.spawnCommit at h
  rw [hk] at h
  exact ⟨_, h, trivial⟩

/-- The part of `ErrorsAsListed` on `spawn_commit`. -/
theorem spawnCommit_errors (hf : FirstCaps.Holds s.core.caps) (hs : s.Holds) (e : Error)
    (decode : ClassDecoding) (creator thread : ObjectRef) (a : CommitArguments) (now : UInt64)
    (hr : s.core.CreatorRuns creator thread) :
    s.spawnCommit decode creator thread a now false = .error e ↔
      firstBroken (spawnCommitTable s decode creator thread a) = some e :=
  (spawnCommit_follows hf hs hr).error_iff

/-- `spawn_commit` succeeds exactly when no row of its table holds. -/
theorem spawnCommit_succeeds (hf : FirstCaps.Holds s.core.caps) (hs : s.Holds)
    (hr : s.core.CreatorRuns creator thread) :
    (∃ x, s.spawnCommit decode creator thread a now false = .ok x) ↔
      ∀ x ∈ spawnCommitTable s decode creator thread a, x.1 = false :=
  (spawnCommit_follows hf hs hr).ok_iff.trans RowLemmas.firstBroken_eq_none_iff

/-! ## The first plan -/

/-- The part of `PlansInOrder` on `spawn_commit`: the first plan, and the cursor at step 0 beside
what was staged. -/
theorem spawnCommit_plans (hf : FirstCaps.Holds s.core.caps) (hs : s.Holds) (decode : ClassDecoding)
    (creator thread : ObjectRef) (a : CommitArguments) (now : UInt64) (s' : State) (step : Step)
    (e : s.spawnCommit decode creator thread a now false = .ok (s', step)) :
    step = .plan .cloneKernel ∧ ∃ r ∈ s'.records[creator.slot.toNat]?, ∃ k ∈ r.cursor,
      r.staged = stagedBy s creator ∧ k.entry = a.entry ∧ k.step = 0 ∧ k.root = none := by
  obtain ⟨rfl, k, caps, new, y, h, rfl⟩ := spawnCommit_ok hf hs e
  exact ⟨rfl, _, List.getElem?_set_self (h.record hs).1, _, rfl, h.checked.staged.symm, rfl, rfl,
    rfl⟩

end Krepi.Proofs.Creation.CommitStateLemmas
