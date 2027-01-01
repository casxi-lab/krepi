module

public import Krepi.Proofs.Lifecycle.CompletesLemmas
import Krepi.Proofs.Capabilities.CapTableLemmas
import Krepi.Proofs.Lifecycle.BoundLemmas
import Krepi.Proofs.Lifecycle.DestroyLemmas
import Krepi.Proofs.Lifecycle.OrderLemmas
import Krepi.Proofs.Lifecycle.RowLemmas
import Krepi.Proofs.Lifecycle.TableLemmas
import Krepi.Proofs.Vm.OtherLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Lifecycle: the calls of `kill` that end a process

- `Passes`: what the checks of a lookup of a process read of the entry that a handle names.
  `passes_torn` keeps it through a step of phase 5 of another process: such a step deletes the
  entries of that process and those below a marked entry, and marks none.
- `Onward`: what a step for a target leaves for the next call: the caller still reaches the target,
  which keeps its owner, has no new descendant and is not alive again.
- `kill_goes`: one call of `kill` with its plans, for a target that is not dead.
- `destruction_completes`: the whole of `Krepi.SpecProperties.Lifecycle.DestructionCompletes`.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Lifecycle.KillRunLemmas

open Krepi.Spec
open Krepi.Spec.Lifecycle
open Krepi.Spec.Capabilities (Cell Entry TeardownResult)
open Krepi.Spec.Objects (ObjectRef)
open Krepi.SpecProperties.Lifecycle
open Krepi.Proofs.BudgetLedger (exc_bind_ok)
open Krepi.Proofs.Capabilities.CapTableLemmas
open Krepi.Proofs.Lifecycle.RelationLemmas Krepi.Proofs.Lifecycle.FrameLemmas
open Krepi.Proofs.Lifecycle.DescentLemmas Krepi.Proofs.Lifecycle.EntryLemmas
open Krepi.Proofs.Lifecycle.KernelLemmas Krepi.Proofs.Lifecycle.AcknowledgeLemmas
open Krepi.Proofs.Lifecycle.ReapLemmas Krepi.Proofs.Lifecycle.MeasureLemmas
open Krepi.Proofs.Lifecycle.ProgressLemmas Krepi.Proofs.Lifecycle.LateLemmas
open Krepi.Proofs.Lifecycle.CompletesLemmas Krepi.Proofs.Lifecycle.TeardownLemmas

variable {s u : State} {w t : Nat} {p q : ObjectRef} {h now : UInt64} {x : Entry} {y : Step}

/-! ## The entry by which the caller names the target -/

/-- The handle `h` names the entry `x` in the table of the process `q`, and it passes the checks of
the lookup of a process with the right 2. -/
structure Passes (s : State) (q : ObjectRef) (h : UInt64) (x : Entry) : Prop where
  entry : entryOf s q h = some x
  slot : h.toNat % 65536 < s.caps.state.slots
  state : x.state = .usable
  fields : x.generation.toNat = h.toNat / 65536 ∧ x.kind = .process ∧ x.rights.toNat / 2 % 2 ≠ 0
  object : named s .process x.object = true
  mark : x.revocation ≠ .removing
  ancestors : s.caps.state.markedAncestor x.path = false
  moving : x.moving.generation = 0

/-- **No row of the lookup holds exactly when the handle names an entry that passes.** -/
theorem rows_iff : firstBroken (processRows s q h 2) = none ↔ ∃ x, Passes s q h x := by
  have all : ∀ l : List (Bool × Error), firstBroken l = none ↔ ∀ r ∈ l, r.1 = false := fun l => by
    simp [firstBroken, List.find?_eq_none]
  rw [all]
  cases hx : entryOf s q h with
  | none =>
    refine ⟨fun H => ?_, fun ⟨x, P⟩ => absurd (hx.symm.trans P.entry) nofun⟩
    have := H (!(entryOf s q h).any (·.state == .usable), .noCapability)
      (by simp [processRows, resolutionRows])
    simp [hx] at this
  | some x =>
    have ho : objectOf s q h = x.object := by simp [objectOf, hx]
    simp only [processRows, resolutionRows, rightsRows, pendingRows, hx, ho, Option.any_some,
      List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true, Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_false_iff_not,
      bne_eq_false_iff_eq, beq_eq_false_iff_ne, beq_iff_eq]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6, ⟨h7, h8⟩, h9⟩
      exact ⟨x, hx, Nat.lt_of_not_le h1, h2, ⟨h3, h4, h6⟩, h5, h7, h8, h9⟩
    · rintro ⟨_, e, h1, h2, ⟨h3, h4, h6⟩, h5, h7, h8, h9⟩
      obtain rfl := Option.some.inj (hx.symm.trans e)
      exact ⟨Nat.not_le_of_lt h1, h2, h3, h4, h5, h6, ⟨h7, h8⟩, h9⟩

/-- The caller `q` names the process `p` by the handle `h`, in an entry that passes. -/
def Reaches (s : State) (q : ObjectRef) (h : UInt64) (p : ObjectRef) : Prop :=
  ∃ x, Passes s q h x ∧ x.object = p

/-- The lookup of `kill` gives the process that the caller reaches. -/
theorem Reaches.lookup (H : Reaches s q h p) :
    s.lookup q h .kill = .ok p ∧ objectOf s q h = p ∧ named s .process p = true := by
  obtain ⟨x, P, rfl⟩ := H
  have L := (RowLemmas.lookup_looks s q h (u := .kill) rfl rfl (by decide)).follows
  rw [← List.append_assoc] at L
  have ho : objectOf s q h = x.object := by simp [objectOf, P.entry]
  obtain ⟨o, e⟩ := L.ok_iff.2 (rows_iff.2 ⟨x, P⟩)
  rw [e] at L
  obtain ⟨-, L, -⟩ := L
  exact ⟨e.trans (congrArg Except.ok (L.trans ho)), ho, P.object⟩

/-- **The entry passes after a step of a teardown of another table** as before it: no marked entry
is above it, and the step fills and marks none. -/
private theorem passes_torn {r : ObjectRef} {n : UInt64} {v : TeardownResult}
    (hC : Capabilities.Refinement.Closable s.caps.state)
    (e : s.caps.state.teardownStep r n = .ok (u.caps.state, v)) (hq : q.slot ≠ r.slot)
    (hz : u.caps.state.slots = s.caps.state.slots) (ho : named u .process x.object = true)
    (P : Passes s q h x) : ∃ y, Passes u q h y ∧ y.object = x.object := by
  obtain ⟨P1, P2, P3, P4, -, P6, P7, P8⟩ := P
  obtain ⟨hx, hep⟩ : s.caps.state.entry? q.slot.toNat (h.toNat % 65536) = some x ∧
      x.epoch = q.generation := by
    unfold entryOf at P1; simpa [Option.filter_eq_some_iff] using P1
  have hc : (⟨q.slot.toNat, h.toNat % 65536, x⟩ : Cell) ∈ s.caps.state.cells := mem_cells.2 hx
  obtain ⟨n1, n2⟩ := cell_ref_names hC.wf hc
  have hl := live_cell_ref hC.wf hc (by simp [Entry.filled, P3])
  have hr := entryOf_cell_ref hC.wf hc
  dsimp only at n1 n2 hr
  generalize (⟨q.slot.toNat, h.toNat % 65536, x⟩ : Cell).ref = y at n1 n2 hl hr
  obtain ⟨-, hC', hP, H⟩ := teardown_effect hC e
  have clear : ∀ {m}, m ∈ x.path → s.caps.state.live m = true →
      (s.caps.state.entryOf m).revocation ≠ .removing := fun hm hv hk => by
    refine absurd P7 (Bool.not_eq_false _ ▸ List.any_eq_true.2 ⟨_, hm, ?_⟩)
    obtain ⟨z, hz, -, -, -, hz'⟩ := live_cell hv
    rw [hv, hz, Option.any_some, ← hz', hk]; rfl
  have hl' : u.caps.state.live y = true := by
    rcases H with ⟨i, a, ht, -, -, -, g⟩ | ⟨-, -, g⟩
    · refine (g y hl).resolve_right fun hp => ?_
      obtain ⟨-, -, hm, hlr, her⟩ := target_live hC.wf ht
      rw [hr] at hp
      exact clear hp hlr (by rw [her]; exact hm)
    · exact (g y).2 ⟨hl, fun g => hq (UInt32.toNat_inj.1
        (n1.symm.trans (congrArg UInt32.toNat g.1)))⟩
  obtain ⟨-, K, hk⟩ := hP.before hl'
  obtain ⟨z, hz1, hz2, hz3, hz4, hz5⟩ := live_cell hl'
  rw [hr, hz5] at K hk
  rw [deref?_eq, n1, n2] at hz1
  obtain ⟨k1, k2, k3, k4, k5, -, k7, -, k9⟩ := K
  have k1 : z.state = x.state := k1
  have k9 : z.path = x.path := k9
  have k7 : z.object = x.object := k7
  refine ⟨z, ⟨?_, by rw [hz]; exact P2, k1.trans P3, ⟨(congrArg UInt64.toNat k2).trans P4.1,
    Eq.trans k4 P4.2.1, by rw [show z.rights = x.rights from k5]; exact P4.2.2⟩,
    by rw [k7]; exact ho, ?_, ?_, ?_⟩, k7⟩
  · simp [entryOf, hz1, Option.filter, show z.epoch = q.generation from Eq.trans k3 hep]
  · exact hk.elim (fun g => by rw [g]; exact P6) fun g => by rw [g]; decide
  · refine Bool.eq_false_iff.2 fun g => ?_
    obtain ⟨m, hm, g⟩ := List.any_eq_true.1 g
    obtain ⟨b1, b2⟩ := Bool.and_eq_true_iff.1 g
    obtain ⟨c1, -, c3⟩ := hP.before b1
    obtain ⟨a, ha, -, -, -, ha'⟩ := live_cell b1
    rw [ha, Option.any_some, beq_iff_eq, ← ha'] at b2
    exact c3.elim (fun g => clear (k9 ▸ hm) c1 (g.symm.trans b2)) fun g =>
      absurd (g.symm.trans b2) (by decide)
  · by_cases hn : z.moving.isNone = true
    · exact beq_iff_eq.1 hn
    have hn := Bool.eq_false_iff.2 hn
    have hM := hC'.holds.2.2.2.2.2.2.2.2.2.2 _ hz3 hz2
    simp only [Capabilities.State.moveOk, hn, hz4, Bool.false_or, Bool.and_eq_true,
      beq_iff_eq] at hM
    obtain ⟨⟨⟨⟨-, m1⟩, m2⟩, m3⟩, -⟩ := hM
    have hv : u.caps.state.live z.moving = true := by
      unfold Capabilities.State.reservedAt at m1
      unfold Capabilities.State.live
      obtain ⟨m0, m1⟩ := Bool.and_eq_true_iff.1 m1
      obtain ⟨a, ha, m1⟩ := (Option.any_eq_true _ _).1 m1
      rw [m0, ha, Option.any_some]
      cases hs : a.state <;> simp_all [Entry.filled, Entry.reserved]
    obtain ⟨b1, B, -⟩ := hP.before hv
    obtain ⟨a, -, ha2, ha3, ha4, ha5⟩ := live_cell b1
    have hN := hC.holds.2.2.2.2.2.2.2.2.2.2 _ ha3 ha2
    rw [ha5] at B
    have a1 : a.state = .reservedMove :=
      (show (u.caps.state.entryOf z.moving).state = a.state from B.1).symm.trans m2
    have a2 : a.path.headD .none = y := by
      rw [← show (u.caps.state.entryOf z.moving).path = a.path from B.2.2.2.2.2.2.2.2]
      simp [List.headD_eq_head?_getD, m3]
    simp only [Capabilities.State.moveOk, a1, a2, hl, ha4, hr, bne_self_eq_false,
      Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hN
    exact absurd ((beq_iff_eq.2 ((congrArg (·.generation) hN.2).symm.trans P8) :
      z.moving.isNone = true).symm.trans hn) nofun

/-! ## What a step leaves for the next call -/

/-- What a step for the target `p` leaves for the next call of the caller `q`: the caller still
reaches the target by `h`, and the target keeps its owner, is not alive again and has no new
descendant. -/
structure Onward (s u : State) (q : ObjectRef) (h : UInt64) (p : ObjectRef) : Prop where
  reaches : Reaches s q h p → Reaches u q h p
  owner : u.ownerAt .process p.slot.toNat = s.ownerAt .process p.slot.toNat
  state : (s.recordAt p.slot.toNat).state ≠ .alive → (u.recordAt p.slot.toNat).state ≠ .alive
  below : ∀ j ∈ descendants u p.slot.toNat, j ∈ descendants s p.slot.toNat

private theorem Onward.refl (s : State) (q : ObjectRef) (h : UInt64) (p : ObjectRef) :
    Onward s s q h p := ⟨id, rfl, id, fun _ => id⟩

private theorem Onward.trans {v : State} (a : Onward s v q h p) (b : Onward v u q h p) :
    Onward s u q h p :=
  ⟨b.reaches ∘ a.reaches, b.owner.trans a.owner, b.state ∘ a.state,
    fun j hj => a.below j (b.below j hj)⟩

/-- An entry passes after a step that keeps the tables and its object. -/
private theorem passes_same (hc : u.table.caps = s.table.caps)
    (ht : u.caps.tables = s.caps.tables) (ho : named u .process x.object = true)
    (P : Passes s q h x) : Passes u q h x := by
  obtain ⟨P1, P2, P3, P4, -, P6, P7, P8⟩ := P
  exact ⟨(congrArg (fun l : List (List Entry) => ((l.getD q.slot.toNat [])[h.toNat % 65536]?).filter
      (·.epoch == q.generation)) ht :).trans P1,
    Nat.lt_of_lt_of_eq P2 (congrArg
      (fun c : Objects.Capacities => c.record.capabilitySlots.toNat) hc).symm,
    P3, P4, ho, P6, (congrArg (fun l => ({ s.caps.state with tables := l } :
      Capabilities.State).markedAncestor x.path) ht :).trans P7, P8⟩

/-- A step on one record goes on when the entry still passes. -/
private theorem onward_acts (g : Acts s u w) (hr : Reaches s q h p → Reaches u q h p)
    (hw : (s.recordAt w).state ≠ .alive → (u.recordAt w).state ≠ .alive) : Onward s u q h p := by
  refine ⟨hr, congrFun (SameRoles.reads g.roles).2.2.2.2.2.2.2.2.1 _, fun hd => ?_, fun j hj => ?_⟩
  · by_cases e : p.slot.toNat = w
    · rw [e] at hd ⊢; exact hw hd
    · rw [g.records _ e]; exact hd
  · rwa [OwnerLemmas.descendants_congr (congrFun (SameRoles.reads g.roles).1 _)
      (congrFun (childrenAt_congr g.roles.caps fun j =>
        ⟨(Acts.linksAt g j).1, (Acts.linksAt g j).2.2.2⟩))] at hj

private theorem named_acts (g : Acts s u w) (hn : named s .process p = true) :
    named u .process p = true := by
  rw [← live_eq_named] at hn ⊢
  rw [(SameRoles.reads g.roles).2.2.2.1]; exact hn

/-- A step on one record that keeps the tables goes on. -/
private theorem onward_same (g : Acts s u w) (ht : u.caps.tables = s.caps.tables)
    (hw : (s.recordAt w).state ≠ .alive → (u.recordAt w).state ≠ .alive) : Onward s u q h p :=
  onward_acts g (fun ⟨x, P, e⟩ => ⟨x, passes_same g.roles.caps ht (named_acts g P.object) P, e⟩) hw

/-- The steps of a destruction but those of phase 5 keep the tables. -/
private theorem advanced_tables (hs : s.Holds) (ho : s.occupied .process w = true) {n : Progress}
    (hq : (s.recordAt w).progress = some n) (h5 : n.stage ≠ 5)
    (H : Advanced s t w now n u y) : u.caps.tables = s.caps.tables := by
  by_cases h4 : n.stage ≤ 4
  · obtain ⟨_, _, _, rfl, D⟩ := DrainLemmas.drain_run hs ho hq h4 H
    exact D.tables
  · cases H <;> first | rfl | exact absurd rfl h5 | exact absurd h4 (by simp [Progress.stage])

/-- **A step of a destruction goes on** for a caller whose process is neither the target nor one of
its descendants. It takes `State.PartsHold`, and no plan in flight. -/
theorem onward_step (hs : s.Holds) (hp : s.PartsHold) (hQ : s.Quiet)
    (hn : named s .process p = true) (hd : (s.recordAt p.slot.toNat).state = .dying)
    (hq : q.slot.toNat ∉ p.slot.toNat :: descendants s p.slot.toNat)
    (H : s.destroyStep p now false = .ok (u, y)) : Onward s u q h p := by
  have hv := (live_eq_named p).trans hn
  obtain ⟨ho, -, W⟩ := DestroyLemmas.destroyStep_worked hs hQ H
  obtain ⟨⟨r, hr⟩, hm⟩ := dying_descend hs (dying_eq hv hd)
  obtain ⟨D, e, -⟩ := hm r hr
  have hm := D.member
  rw [e] at hm
  generalize s.workerOf p = w at ho W hm
  cases W with
  | leave ha _ hl =>
    obtain ⟨_, _, k1, -, -, -, k2, -⟩ := killed_steps hs hp hQ ho ha now
    obtain ⟨_, -, k3, -⟩ := killed_ok.1 k1
    obtain rfl := Except.ok.inj (hl.symm.trans k3)
    exact onward_same (OrderLemmas.left_acts hs hl) k2 fun g => absurd ha g
  | @advance t n hw hg A =>
    obtain ⟨g1, g2⟩ := OrderLemmas.advanced_acts hs ho hg A
    have g3 : (u.recordAt w).state ≠ .alive := by
      by_cases e : n = .children
      · subst e
        cases A
        have er : (s.stepDead w).recordAt w =
            { s.recordAt w with state := .dead, progress := none } := (recordAt_modifyRecord
          (Nat.lt_of_lt_of_eq (occupied_lt ho) hs.1.1.1.symm) _ w).trans (ite_eq_left rfl)
        rw [er]
        exact nofun
      · rw [g2 e, hw]; decide
    by_cases h5 : n.stage = 5
    · obtain ⟨m, rfl⟩ : ∃ m, n = .table m := by
        cases n <;> first | exact ⟨_, rfl⟩ | exact absurd h5 (by simp [Progress.stage])
      cases A with
      | table h1 =>
        obtain ⟨c, v, d, R, rfl⟩ := TableLemmas.table_run hs ho h1
        obtain rfl : (d.setProgress w (TableLemmas.nextOf v)).caps.state = c := R.reads.2.1
        refine onward_acts g1 (fun ⟨x, P, e⟩ => ?_) fun _ => g3
        obtain ⟨z, Z, e'⟩ := passes_torn (closable_of_layers hs.2.2.2.2.2.2.2.2.2.2.2)
          R.step (fun e => hq (by
            rw [e, show (s.processRef w).slot.toNat = w from refAt_slot (occupied_lt ho)]
            exact hm)) (congrArg (fun c : Objects.Capacities => c.record.capabilitySlots.toNat)
              g1.roles.caps) (named_acts g1 P.object) P
        exact ⟨z, Z, e'.trans e⟩
    · exact onward_same g1 (advanced_tables hs ho hg h5 A) fun _ => g3
  | release hw R =>
    have T := Reaped.reads hs R
    have hi : p.slot.toNat ≠ w := fun e => absurd ((e ▸ hd).symm.trans hw) nofun
    refine ⟨fun ⟨x, P, e⟩ => ⟨x, passes_same T.caps R.tables ?_ P, e⟩,
      (T.ownerAt .process _).trans (ite_eq_right (by simp [Gone, hi])), fun _ => ?_,
      (reaped_left hs R (processRef_of_live hv).2.2 hi ((List.mem_cons.1 hm).resolve_left
        hi.symm)).2⟩
    · rw [e, ← live_eq_named, T.live, hv, bne_iff_ne.2 hi]; rfl
    · rw [(fields_of_unchained (T.records _ hi)).1, hd]; decide

/-- An acknowledgement goes on and keeps the invariants. -/
private theorem onward_ack (hs : s.Holds) (H : s.acknowledge p = .ok (u, y)) :
    u.Holds ∧ Onward s u q h p := by
  obtain ⟨ho, A⟩ := acknowledge_ok hs H
  refine ⟨Acknowledged.holds hs ho A, ?_⟩
  generalize s.workerOf p = w at ho A
  have hl : w < s.processes.length := Nat.lt_of_lt_of_eq (occupied_lt ho) hs.1.1.1.symm
  have still : ∀ {b : State} {n}, b.processes = s.processes → (s.recordAt w).state ≠ .alive →
      ((b.setProgress w n).recordAt w).state ≠ .alive := fun {b n} e g => by
    rw [recordAt_setProgress (by rw [e]; exact hl), ite_eq_left rfl]
    exact fun h => g ((congrArg (fun l : List Record =>
      (l.getD w .cleared).state) e :).symm.trans h)
  cases A with
  | asid hp => exact onward_same (acts_setProgress s w _) rfl (still rfl)
  | tables hp hv =>
    obtain ⟨-, rfl⟩ := Vm.OtherLemmas.other_reset hv
    refine onward_same (Acts.trans (?_ : Acts s (s.putVm _) w) (acts_setProgress _ w _)) rfl
      (still rfl)
    apply acts_of_processes <;> rfl
  | frame hp hv =>
    obtain ⟨_, _, _, _, -, -, hk, -⟩ := frame_ok hs ho hp hv
    exact onward_same (acts_of_sheds (s := s) (s' := s.putVm _) (count_sheds hk) rfl rfl rfl rfl
      rfl w) rfl id

/-- The acknowledgements of the plans of a step go on and keep the invariants. -/
private theorem onward_plans : ∀ (n : Nat) {s : State} {y : Step} {z : State × Step}, s.Holds →
    afterPlans p n (s, y) = .ok z → z.1.Holds ∧ Onward s z.1 q h p
  | 0, s, y, z, hs, e => by
    obtain rfl := Except.ok.inj ((rfl : Except.ok (s, y) = afterPlans p 0 (s, y)).trans e)
    exact ⟨hs, .refl ..⟩
  | n + 1, s, y, z, hs, e => by
    cases y with
    | plan _ =>
      obtain ⟨⟨_, _⟩, h1, h2⟩ :=
        exc_bind_ok.1 (show (s.acknowledge p >>= afterPlans p n) = .ok z from e)
      obtain ⟨k1, k2⟩ := onward_ack hs h1
      obtain ⟨g1, g2⟩ := onward_plans n k1 h2
      exact ⟨g1, k2.trans g2⟩
    | _ =>
      obtain rfl := Except.ok.inj ((afterPlans_done (by exact nofun)).symm.trans e)
      exact ⟨hs, .refl ..⟩

/-! ## The calls -/

/-- **One call of `kill` with its plans**, by a caller that reaches the target, for a target that is
not the root and not dead: it succeeds, the steps left are fewer, and the next call can go on. It
takes `State.PartsHold`, and no plan in flight. -/
theorem kill_goes {c : Ipc.Party} (hs : s.Holds) (hp : s.PartsHold) (hQ : s.Quiet)
    (hr : Reaches s c.process h p) (hk : s.ownerAt .process p.slot.toNat ≠ some .kernel)
    (hq : c.process.slot.toNat ∉ p.slot.toNat :: descendants s p.slot.toNat)
    (hd : (s.recordAt p.slot.toNat).state ≠ .dead) (now : UInt64) :
    ∃ z, killAndSettle c h now s = .ok z ∧ z.1.Holds ∧ z.1.Quiet ∧
      stepsLeft z.1 p.slot.toNat < stepsLeft s p.slot.toNat ∧ Onward s z.1 c.process h p := by
  obtain ⟨hl, ho, hn⟩ := hr.lookup
  have hv := (live_eq_named p).trans hn
  have hroot : s.isRoot p = false := by
    simp only [State.isRoot, hv, Bool.true_and]
    exact beq_eq_false_iff_ne.2 hk
  have run : ∀ {x y : State × Step}, s.kill c h now false = .ok x → afterPlans p 64 x = .ok y →
      killAndSettle c h now s = .ok y := fun {x y} h1 h2 =>
    exc_bind_ok.2 ⟨x, h1, by rw [ho]; exact h2⟩
  cases hst : (s.recordAt p.slot.toNat).state with
  | dead => exact absurd hst hd
  | alive =>
    obtain ⟨u, y, k1, k2, k3, k4, k5, k6, k7⟩ :=
      killed_steps hs hp hQ (processRef_of_live hv).2.2 hst now
    obtain ⟨_, -, hu, -⟩ := killed_ok.1 k1
    have hk' : s.kill c h now false = .ok (u, y) := by
      simp only [State.kill, hl, bind, Except.bind, hroot, hst, Bool.false_eq_true, ↓reduceIte]
      exact k1
    refine ⟨(u, y), run hk' (afterPlans_done k2),
      (LeaveLemmas.leave_holds hs hQ (processRef_of_live hv).2.2 hst hk hu).2 hp, k3,
      k6.left_lt List.mem_cons_self k7, onward_same k6.acts k5 fun g => absurd hst g⟩
  | dying =>
    obtain ⟨⟨u, y⟩, z, k1, k2, -, k4, k5⟩ := completes hs hp hQ hn hst now
    obtain ⟨hw, hb, W⟩ := DestroyLemmas.destroyStep_worked hs hQ k1
    obtain ⟨g1, g2⟩ := onward_plans 64 ((W.keeps hs hQ hw hb).2 hp) k2
    have hk' : s.kill c h now false = .ok (u, y) := by
      simp only [State.kill, hl, bind, Except.bind, hroot, hst, Bool.false_eq_true, ↓reduceIte]
      exact k1
    exact ⟨z, run hk' k2, g1, k4, k5,
      (onward_step hs hp hQ hn hst hq k1).trans g2⟩

/-- **The calls end**: from the state `u` after `n` of them the target is dead within the steps left
there. -/
private theorem kills_end {c : Ipc.Party} {now : Nat → UInt64}
    (parts : ∀ n s', killsFrom s c h now n = .ok s' → s'.PartsHold) (n : Nat) (u : State)
    (e : killsFrom s c h now n = .ok u) (hs : u.Holds) (hQ : u.Quiet)
    (hr : Reaches u c.process h p) (hk : u.ownerAt .process p.slot.toNat ≠ some .kernel)
    (hq : c.process.slot.toNat ∉ p.slot.toNat :: descendants u p.slot.toNat) :
    ∃ k ≤ n + stepsLeft u p.slot.toNat, ∃ s', killsFrom s c h now k = .ok s' ∧
      named s' .process p = true ∧ (s'.recordAt p.slot.toNat).state = .dead := by
  by_cases hd : (u.recordAt p.slot.toNat).state = .dead
  · exact ⟨n, Nat.le_add_right .., u, e, hr.lookup.2.2, hd⟩
  · obtain ⟨z, h1, h2, h3, h4, O⟩ := kill_goes hs (parts n u e) hQ hr hk hq hd (now n)
    obtain ⟨k, hk, g⟩ := kills_end parts (n + 1) z.1
      (exc_bind_ok.2 ⟨u, e, exc_bind_ok.2 ⟨z, h1, rfl⟩⟩) h2 h3 (O.reaches hr)
      (by rw [O.owner]; exact hk) fun g => hq ((List.mem_cons.1 g).elim
        (fun g => List.mem_cons.2 (.inl g)) fun g => List.mem_cons_of_mem _ (O.below _ g))
    exact ⟨k, by omega, g⟩
termination_by stepsLeft u p.slot.toNat
decreasing_by exact h4

/-- **A destruction completes**: each step for a dying target succeeds with its plans and makes the
steps left fewer, these are bounded by the formula, repeated calls of `kill` make the target dead
within them, and a step of another component does not make them more. -/
theorem destruction_completes : DestructionCompletes := by
  refine ⟨fun s p now hs hp hQ hn hd => completes hs hp hQ hn hd now,
    fun s i hs ho => stepsLeft_bound hs ho, fun s c h now hs hc hx hroot hq parts => ?_,
    fun s s' i hs H ho hd hn => BoundLemmas.other_stepsLeft hs H ho hd hn⟩
  obtain ⟨x, P⟩ := rows_iff.1 hx
  have hr : Reaches s c.process h (objectOf s c.process h) := ⟨x, P, by simp [objectOf, P.entry]⟩
  have := kills_end parts 0 s rfl hs hc.2 hr (fun e => by
    simp only [isTheRoot, hr.lookup.2.2, e, beq_self_eq_true, Bool.and_self] at hroot
    cases hroot) hq
  rw [Nat.zero_add] at this
  exact this

end Krepi.Proofs.Lifecycle.KillRunLemmas
