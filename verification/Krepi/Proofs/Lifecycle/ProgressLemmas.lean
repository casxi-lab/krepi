module

public import Krepi.Proofs.Lifecycle.MeasureLemmas
public import Krepi.Proofs.Lifecycle.FadesLemmas
public import Krepi.Proofs.Lifecycle.PendingLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Lifecycle: each step of a destruction makes its measure smaller

`Stepped s s' w` says what the measure reads of a step on the process of slot `w`: it fades, and
neither the pending revocations nor the frames of any process become more. Then the steps left of
the target fall with those of that process (`Stepped.left_lt`).

- `next_steps`, `cursor_steps`: the steps that the record decides, over the progress that each step
  writes.
- `early_falls`, `table_falls`: the steps of the process fall in the phases 1 to 4 and in phase 5,
  from what the inner steps of these phases leave, as premises.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Lifecycle.ProgressLemmas

open Krepi.Spec
open Krepi.Spec.Lifecycle
open Krepi.Spec.Objects (ObjectRef)
open Krepi.SpecProperties.Lifecycle
open Krepi.Proofs.Lifecycle.RelationLemmas Krepi.Proofs.Lifecycle.FrameLemmas
open Krepi.Proofs.Lifecycle.DescentLemmas Krepi.Proofs.Lifecycle.EntryLemmas
open Krepi.Proofs.Lifecycle.KernelLemmas Krepi.Proofs.Lifecycle.AcknowledgeLemmas
open Krepi.Proofs.Lifecycle.FadesLemmas Krepi.Proofs.Lifecycle.MeasureLemmas

variable {s s' u : State} {i j k w t target : Nat} {r : Record} {p q : Progress} {now : UInt64}
  {x : Step}

/-! ## The progress -/

/-- The progress that a step writes when it has nothing to end, or when it ends a sub-step. -/
inductive Next (s : State) : Progress → Progress → Prop
  | devices : Next s .devices (.endpoints 0)
  | endpoints (c : Nat) : Next s (.endpoints c)
      (scanned (s.table.capacity .endpoint) c .endpoints (.bindings 0))
  | bindings (c : Nat) : Next s (.bindings c)
      (scanned (s.table.capacity .endpoint) c .bindings (.notifications 0))
  | notifications (c : Nat) : Next s (.notifications c)
      (scanned (s.table.capacity .notification) c .notifications (.table 0))
  | table {n m : UInt64} : m.toNat = n.toNat + 4 → m.toNat < s.caps.state.slots →
      Next s (.table n) (.table m)
  | tableEnd {n : UInt64} : Next s (.table n) (.asid false)
  | asid : Next s (.asid false) (.tables false)
  | tables : Next s (.tables false) .frames
  | frames : Next s .frames .release
  | release : Next s .release .children

/-- **Such a write makes the steps that the record decides fewer.** -/
theorem next_steps (hd : r.state = .dying) (hq : r.progress = some q) (h : Next s q p) :
    Ahead s r { r with progress := some p } ∧
      scanSteps s { r with progress := some p } < scanSteps s r := by
  suffices g : (q.stage < p.stage ∨ p.stage = q.stage ∧ ∀ k, q.beyond k = true →
      p.beyond k = true) ∧ scanSteps s { r with progress := some p } < scanSteps s r by
    refine ⟨⟨?_, Nat.le_of_lt g.2, fun n k e => ?_⟩, g.2⟩
    · simp only [Record.stage, hd, hq, Option.map_some, Option.getD_some]
      omega
    · simp only [Record.passed, Record.stage, hd, hq, Option.map_some, Option.getD_some,
        Option.any_some, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at e ⊢
      rcases g.1 with g | ⟨g, h⟩
      · omega
      · rw [g]; exact e.imp_right (.imp_right (h k))
  have far : ∀ {n c m k : Nat}, n + c = m → decide (k < n) = true → decide (k < m) = true :=
    fun h hk => decide_eq_true (by have := of_decide_eq_true hk; omega)
  cases h with
  | table h1 h2 =>
    refine ⟨.inr ⟨rfl, fun k => far h1.symm⟩, ?_⟩
    simp [scanSteps, scansLeft, cursorOf, Record.stage, hd, hq, Progress.stage, batches, h1]
    omega
  | endpoints c | bindings c | notifications c =>
    unfold scanned
    split
    · refine ⟨.inr ⟨rfl, fun k => far rfl⟩, ?_⟩
      simp only [SCAN_BATCH] at *
      simp [scanSteps, scansLeft, cursorOf, Record.stage, hd, hq, Progress.stage, batches]
      omega
    · refine ⟨.inl (by simp [Progress.stage]), ?_⟩
      simp [scanSteps, scansLeft, cursorOf, Record.stage, hd, hq, Progress.stage, batches]
      omega
  | _ =>
    refine ⟨.inl (by simp [Progress.stage]), ?_⟩
    simp [scanSteps, scansLeft, cursorOf, Record.stage, hd, hq, Progress.stage, batches]
    try omega

/-- **A cursor that moves on in its phase** leaves no more of the steps that the record decides. -/
theorem cursor_steps {c c' : Nat} (hd : r.state = .dying) (hq : r.progress = some q) (hc : c ≤ c')
    (h : q = .endpoints c ∧ p = .endpoints c' ∨ q = .bindings c ∧ p = .bindings c' ∨
      q = .notifications c ∧ p = .notifications c') :
    Ahead s r { r with progress := some p } := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  refine ⟨by simp [Record.stage, hd, hq, Progress.stage], by
    simp [scanSteps, scansLeft, cursorOf, Record.stage, hd, hq, Progress.stage, batches]
    omega, fun n k e => ?_⟩ <;>
  simp only [Record.passed, Record.stage, hd, hq, Option.map_some, Option.getD_some,
    Option.any_some, Progress.stage, Progress.beyond, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at e ⊢ <;>
  omega

/-! ## What the measure reads of a step -/

/-- A step on the process of slot `w` that fades, after which no process has more steps of pending
revocations and none has more frames. -/
structure Stepped (s s' : State) (w : Nat) : Prop where
  acts : Acts s s' w
  fades : Fades s s'
  pending : ∀ j, pendingSteps s' j ≤ pendingSteps s j
  chain : ∀ j, (s'.pool.chainAt j).length ≤ (s.pool.chainAt j).length

/-- One step after another. -/
theorem Stepped.trans (h : Stepped s u w) (h' : Stepped u s' w) : Stepped s s' w where
  acts := Acts.trans h.acts h'.acts
  fades := Fades.trans h.fades h'.fades
  pending j := Nat.le_trans (h'.pending j) (h.pending j)
  chain j := Nat.le_trans (h'.chain j) (h.chain j)

/-- **The steps left of a target fall** with those of the process of slot `w`, the target or one of
its descendants. -/
theorem Stepped.left_lt (h : Stepped s s' w) (hw : w ∈ i :: descendants s i)
    (hlt : ownSteps s' w < ownSteps s w) : stepsLeft s' i < stepsLeft s i :=
  stepsLeft_acts h.acts h.fades h.pending h.chain hw hlt

/-- A write of the record that keeps its links and makes no process alive. -/
theorem stepped_record (s : State) (w : Nat) {f : Record → Record}
    (hf : ∀ r : Record, (f r).firstChild = r.firstChild ∧ (f r).lastChild = r.lastChild ∧
      (f r).previousSibling = r.previousSibling ∧ (f r).nextSibling = r.nextSibling)
    (ha : ((s.modifyRecord w f).recordAt w).state = .alive → (s.recordAt w).state = .alive) :
    Stepped s (s.modifyRecord w f) w :=
  ⟨acts_modifyRecord s w hf, fades_record s w hf ha, fun _ => Nat.le_refl _, fun _ => Nat.le_refl _⟩

/-- A write of the progress. -/
theorem stepped_progress (h : w < s.processes.length) (p : Progress) :
    Stepped s (s.setProgress w p) w :=
  stepped_record s w (fun _ => ⟨rfl, rfl, rfl, rfl⟩) fun e => by
    rwa [recordAt_modifyRecord h, ite_eq_left rfl] at e

/-- A step of the VM component, which takes frames from the chains and counts them. -/
theorem stepped_vm {v : Vm.State} (h : Sheds s.table v.kernel.table)
    (hc : ∀ j, (v.pool.chainAt j).length ≤ (s.pool.chainAt j).length) (w : Nat) :
    Stepped s (s.putVm v) w := by
  have ha : Acts s (s.putVm v) w :=
    acts_of_sheds (s := s) (s' := s.putVm v) h rfl rfl rfl rfl rfl w
  refine ⟨ha, fades_of_sheds ha h ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (fun _ => .inl rfl) id,
    fun j => Nat.le_of_eq ?_, hc⟩
  have hs : (s.putVm v).caps.state.slots = s.caps.state.slots :=
    congrArg (fun c : Objects.Capacities => c.record.capabilitySlots.toNat) h.caps
  have hp := congrFun (SameRoles.reads ha.roles).2.2.2.2.1 j
  unfold pendingSteps State.pendingAt
  rw [hs, hp]
  rfl

/-- **The steps of the process fall** when its record goes on and one of its terms is smaller. -/
theorem Stepped.lt (h : Stepped s s' w) (hr : (s.recordAt w).stage ≠ 11)
    (ha : Ahead s (s.recordAt w) (s'.recordAt w)) (hd : Drops s s' w) :
    ownSteps s' w < ownSteps s w :=
  (falls_of_fades h.fades ha (h.pending w) (h.chain w)).lt hr hd

/-- A dying process is not at the last stage. -/
theorem stage_ne (hd : (s.recordAt w).state = .dying) : (s.recordAt w).stage ≠ 11 := by
  unfold Record.stage
  rw [hd]
  cases (s.recordAt w).progress with
  | none => exact nofun
  | some p => cases p <;> simp [Progress.stage]

/-- The steps of a dying process fall with the progress of `Next`. -/
theorem Stepped.next (h : Stepped s s' w) (hd : (s.recordAt w).state = .dying)
    (hq : (s.recordAt w).progress = some q) (hn : Next s q p)
    (hr : s'.recordAt w = { s.recordAt w with progress := some p }) :
    ownSteps s' w < ownSteps s w := by
  obtain ⟨h1, h2⟩ := next_steps hd hq hn
  exact h.lt (stage_ne hd) (hr ▸ h1) (.inr (.inl (hr ▸ h2)))

/-! ## The phases 1 to 5 -/

/-- **The steps of a process fall with a step of the phases 1 to 4**, when its inner steps are
`Stepped` and leave its record but for the progress, and when one that ends a wait on an endpoint
ends a call or a receive there. -/
theorem early_falls (hs : s.Holds) (ho : s.occupied .process w = true)
    (hq : (s.recordAt w).progress = some q) (h4 : q.stage ≤ 4) (h : Advanced s target w now q s' x)
    (g : Stepped s s' w)
    (hr : { s'.recordAt w with progress := (s.recordAt w).progress } = s.recordAt w)
    (ended : ∀ e s1, s.occupied .endpoint e = true →
      s.drainStep (s.refAt .endpoint e) now = .ok (s1, .more) →
        ∃ t < s.table.capacity .thread, waitsAt s e t = true ∧ (s1.ipc.waitAt t).kind = .none) :
    ownSteps s' w < ownSteps s w := by
  have hd := dying_of_progress hs.2.1 ho hq
  have hl : w < s'.processes.length := by
    rw [g.acts.length]; exact Nat.lt_of_lt_of_eq (occupied_lt ho) hs.1.1.1.symm
  have write : ∀ {u : State} {p : Progress}, s' = u.setProgress w p →
      s'.recordAt w = { s.recordAt w with progress := some p } := fun {u p} e => by
    have hp : (s'.recordAt w).progress = some p := by
      subst e
      rw [recordAt_setProgress (Nat.lt_of_lt_of_eq hl (List.length_modify ..)), ite_eq_left rfl]
    exact (congrArg (fun z => { s'.recordAt w with progress := z }) hp).trans
      (congrArg (fun r : Record => { r with progress := some p }) hr)
  have hit : ∀ {u : State} {p : Progress} {c c' : Nat}, s' = u.setProgress w p → c ≤ c' →
      (q = .endpoints c ∧ p = .endpoints c' ∨ q = .bindings c ∧ p = .bindings c' ∨
        q = .notifications c ∧ p = .notifications c') →
      (s'.recordAt w = { s.recordAt w with progress := some p } →
        (∀ {k}, due s' w (s'.recordAt w) k = true → s'.occupied .endpoint k = true ∧
          s.owns (s.processRef w) .endpoint k = s'.owns (s'.processRef w) .endpoint k) →
        Drops s s' w) → ownSteps s' w < ownSteps s w := fun e hc h d => by
    have ha : Ahead s (s.recordAt w) (s'.recordAt w) := write e ▸ cursor_steps hd hq hc h
    exact g.lt (stage_ne hd) ha (d (write e) fun hk =>
      have h := due_fades g.fades ha.passed hk
      ⟨h.1, h.2.1⟩)
  cases h with
  | devices => exact g.next hd hq .devices (write rfl)
  | endpoints => exact g.next hd hq (.endpoints _) (write rfl)
  | bindings => exact g.next hd hq (.bindings _) (write rfl)
  | notifications => exact g.next hd hq (.notifications _) (write rfl)
  | @endpointMore c e s1 hf h1 =>
    obtain ⟨f1, f2, -, f4, -⟩ := scan_some.1 hf
    have f4 : s.owns (s.processRef w) .endpoint e = true := f4
    obtain ⟨t, ht, k1, k2⟩ := ended e s1 (congrArg Option.isSome (beq_iff_eq.1 f4)) h1
    refine hit rfl f1 (.inl ⟨rfl, rfl⟩) fun _ hk => .inr (.inr (.inl ⟨e, f2, ?_, fun h =>
      (waitersAt_fades g.fades (hk h).1).2 t ht k1 k2⟩))
    simp [due, f4, Record.passed, stage_eq hd hq, hq, Progress.stage, Progress.beyond, f1]
  | @endpointDrained c e b s1 s2 s3 hf =>
    obtain ⟨f1, f2, -, f4, -⟩ := scan_some.1 hf
    have f4 : s.owns (s.processRef w) .endpoint e = true := f4
    refine hit rfl (Nat.le_succ_of_le f1) (.inl ⟨rfl, rfl⟩) fun er hk =>
      .inr (.inr (.inl ⟨e, f2, ?_, fun h => absurd h ?_⟩))
    · simp [due, f4, Record.passed, stage_eq hd hq, hq, Progress.stage, Progress.beyond, f1]
    · have h1 := (hk h).2.symm.trans f4
      rw [er]
      simp [due, bindsFor, h1, Record.passed, Record.stage, hd, Progress.stage, Progress.beyond]
  | @bindingMore c t' e s1 ht' hf h1 =>
    obtain ⟨f1, f2, -, f4, -⟩ := scan_some.1 hf
    have f4 : bindsFor s w e = true := by unfold bindsFor; rw [ht', Option.any_some]; exact f4
    have ho : s.occupied .endpoint e = true := by
      simp only [bindsFor, Bool.and_eq_true] at f4; exact f4.1.1
    obtain ⟨t, ht, k1, k2⟩ := ended e s1 ho h1
    refine hit rfl f1 (.inr (.inl ⟨rfl, rfl⟩)) fun _ hk => .inr (.inr (.inl ⟨e, f2, ?_, fun h =>
      (waitersAt_fades g.fades (hk h).1).2 t ht k1 k2⟩))
    simp [due, f4, Record.passed, stage_eq hd hq, hq, Progress.stage, Progress.beyond, f1]
  | @bindingDrained c t' e b s1 ht' hf =>
    obtain ⟨f1, f2, -, f4, -⟩ := scan_some.1 hf
    have f4 : bindsFor s w e = true := by unfold bindsFor; rw [ht', Option.any_some]; exact f4
    refine hit rfl (Nat.le_succ_of_le f1) (.inr (.inl ⟨rfl, rfl⟩)) fun er _ =>
      .inr (.inr (.inl ⟨e, f2, ?_, fun h => absurd h ?_⟩))
    · simp [due, f4, Record.passed, stage_eq hd hq, hq, Progress.stage, Progress.beyond, f1]
    · rw [er]; simp [due, Record.passed, Record.stage, hd, Progress.stage, Progress.beyond]
  | @notification c e s1 s2 hf =>
    obtain ⟨f1, f2, -, f4, -⟩ := scan_some.1 hf
    refine hit rfl (Nat.le_succ_of_le f1) (.inr (.inr ⟨rfl, rfl⟩)) fun er _ =>
      .inr (.inr (.inr (.inl ⟨e, f2, f4, ?_, ?_⟩)))
    · simp [Record.passed, stage_eq hd hq, hq, Progress.stage, Progress.beyond, f1]
    · rw [er]; simp [Record.passed, Record.stage, hd, Progress.stage, Progress.beyond]
  | _ => exact absurd h4 (by simp [Progress.stage])

/-- **The steps of a process fall with a step of phase 5**, with a pending revocation or without,
when the folds after the step of the teardown leave its capabilities, the record but for the
progress and the frames; no process has then more steps of pending revocations. -/
theorem table_falls {n : UInt64} {c : Capabilities.State} {v : Capabilities.TeardownResult}
    (hs : s.Holds) (ho : s.occupied .process w = true)
    (hq : (s.recordAt w).progress = some (.table n))
    (e : s.caps.state.teardownStep (s.processRef w) n = .ok (c, v)) (ha : Acts s s' w)
    (hf : Fades s s') (hc : s'.caps.state = c)
    (hp : ∀ j, (s'.pool.chainAt j).length ≤ (s.pool.chainAt j).length)
    (hr : s'.recordAt w = { s.recordAt w with progress := some (match v with
      | .next n => .table n
      | .complete => .asid false) }) :
    Stepped s s' w ∧ ownSteps s' w < ownSteps s w := by
  subst hc
  have hl := hs.2.2.2.2.2.2.2.2.2.2.2
  have hC := TeardownLemmas.closable_of_layers hl
  have hd := dying_of_progress hs.2.1 ho hq
  obtain ⟨g1, g2⟩ := PendingLemmas.teardown_pendingSteps hC e (SameRoles.reads ha.roles).2.2.2.2.1
  have g : Stepped s s' w := ⟨ha, hf, g1, hp⟩
  refine ⟨g, ?_⟩
  obtain ⟨-, -, -, ⟨j, y, ht, rfl, -⟩ | ⟨-, hv, -⟩⟩ := TeardownLemmas.teardown_effect hC e
  · have er : s'.recordAt w = s.recordAt w :=
      hr.trans (congrArg (fun z => { s.recordAt w with progress := z }) hq.symm)
    refine g.lt (stage_ne hd) (er ▸ .refl _ _) (.inr (.inr (.inr (.inr (.inl ⟨?_, g2 (by
      rw [ht]; exact nofun)⟩)))))
    rw [er, stage_eq hd hq]; exact Nat.le_refl 5
  · by_cases hn : n.toNat + 4 < s.caps.state.slots
    · simp only [hn, ↓reduceIte] at hv
      subst hv
      have hm : (UInt64.ofNat (n.toNat + 4)).toNat = n.toNat + 4 :=
        UInt64.toNat_ofNat_of_lt' (Nat.lt_trans hn
          (Nat.lt_of_le_of_lt (LayerLemmas.slots_pos hl).2 (by decide)))
      exact g.next hd hq (.table hm (by rw [hm]; exact hn)) hr
    · simp only [hn, ↓reduceIte] at hv
      subst hv
      exact g.next hd hq .tableEnd hr

end Krepi.Proofs.Lifecycle.ProgressLemmas
