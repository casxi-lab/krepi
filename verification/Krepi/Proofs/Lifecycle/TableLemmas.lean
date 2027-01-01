module

public import Krepi.Proofs.Lifecycle.DrainLemmas
import Krepi.Proofs.BudgetLedger.ComposedReapLemmas
import Krepi.Proofs.BudgetLedger.SameTableLemmas
import Krepi.Proofs.BudgetLedger.StateLemmas
import Krepi.Proofs.Capabilities.CapTableLemmas
import Krepi.Proofs.Ipc.IpcStateLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Lifecycle: phase 5 of a destruction

A step of the table of a dying process writes the capabilities that the teardown leaves (`torn`),
then ends the pauses on what a pending revocation has removed, or the calls of the deleted reply
capabilities, and writes the progress (`nextOf`).

- `table_run`: such a step is one `TableRun`, whatever holds of the waits.
- `TableRun.parts` and `TableRun.runs`: what its fold over threads does, from a state that satisfies
  `State.PartsHold`.
- `table_idle`: from a state that satisfies `State.PartsHold` the thread of a process past phase 3
  serves no call and runs on its own context.
- `table_holds` and `table_total`: the step keeps the invariants (`Keeps`), and it succeeds.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Lifecycle.TableLemmas

open Krepi.Spec
open Krepi.Spec.Lifecycle
open Krepi.Spec.Capabilities (EntryRef TeardownResult)
open Krepi.Spec.Objects (ObjectRef)
open Krepi.SpecProperties.Lifecycle (named replySteps)
open Krepi.Proofs.BudgetLedger (exc_bind_ok)
open Krepi.Proofs.Lifecycle.RelationLemmas Krepi.Proofs.Lifecycle.FrameLemmas
open Krepi.Proofs.Lifecycle.DescentLemmas Krepi.Proofs.Lifecycle.EntryLemmas
open Krepi.Proofs.Lifecycle.KernelLemmas Krepi.Proofs.Lifecycle.LayerLemmas
open Krepi.Proofs.Lifecycle.LedgerLemmas Krepi.Proofs.Lifecycle.AcknowledgeLemmas
open Krepi.Proofs.Lifecycle.EndsLemmas Krepi.Proofs.Lifecycle.CallLemmas
open Krepi.Proofs.Lifecycle.WaitLemmas Krepi.Proofs.Lifecycle.FadesLemmas
open Krepi.Proofs.Lifecycle.TeardownLemmas Krepi.Proofs.Lifecycle.DrainLemmas

variable {s s' b d : State} {c : Capabilities.State} {v : TeardownResult} {i t : Nat}
  {n now : UInt64}

/-! ## The deletion of reply capabilities -/

/-- An end that the deletion of the reply capabilities `m` makes: the delivered call that one of
them answers, with `PeerClosed`, and its thread ready. -/
def Replied (b : State) (m : List (ObjectRef × UInt64)) (e : Ending) : Prop :=
  e.woken = true ∧ e.results = some (.only .peerClosed) ∧
    (b.ipc.replyAt e.thread).call = .delivered ∧
    (b.threadRef e.thread, (b.ipc.replyAt e.thread).generation) ∈ m

private theorem threadRef_of_resolve {r : ObjectRef} {x : Nat}
    (h : b.ipc.resolveThread r = .ok x) : b.threadRef x = r := by
  unfold Ipc.State.resolveThread at h
  split at h
  · rename_i y hy
    obtain rfl := Except.ok.inj h
    have hn : named b .thread r = true := (named_eq (k := .thread) rfl r).trans
      (congrArg Waits.isOk (show b.table.resolve r .thread = .ok y from hy))
    exact (refAt_of_named hn).1
  · cases h

/-- **The deletion of reply capabilities one after the other succeeds** and ends the calls that they
answer. -/
theorem replies_synced (now : UInt64) : ∀ (m : List (ObjectRef × UInt64)) {b : State}, Synced b →
    ∃ d l, m.foldlM (fun s e => s.replyDeleted e.1 e.2 now) b = .ok d ∧ Synced d ∧ Ends b d l ∧
      ∀ e ∈ l, Replied b m e
  | [], b, h => ⟨b, [], rfl, h, Ends.refl h.sizes.1 h.calls.2.2.2.2.2.2.2.1, fun _ h =>
      absurd h List.not_mem_nil⟩
  | x :: m, b, h => by
    obtain ⟨b1, h1, ⟨e, -⟩ | ⟨y, g1, -, g3, g4, h2, E⟩⟩ := replyDeleted_synced h x.1 x.2 now
    · rw [e] at h1
      obtain ⟨d, l, k1, k2, k3, k4⟩ := replies_synced now m h
      refine ⟨d, l, ?_, k2, k3, fun e he => ?_⟩
      · rw [List.foldlM_cons]; exact exc_bind_ok.2 ⟨b, h1, k1⟩
      · obtain ⟨a1, a2, a3, a4⟩ := k4 e he
        exact ⟨a1, a2, a3, List.mem_cons_of_mem _ a4⟩
    · obtain ⟨d, l, k1, k2, k3, k4⟩ := replies_synced now m h2
      refine ⟨d, _, ?_, k2, Ends.trans E k3, fun e he => ?_⟩
      · rw [List.foldlM_cons]; exact exc_bind_ok.2 ⟨b1, h1, k1⟩
      rcases List.mem_append.1 he with he' | he'
      · obtain rfl := List.mem_singleton.1 he'
        refine ⟨rfl, rfl, g3, List.mem_cons.2 (.inl ?_)⟩
        rw [threadRef_of_resolve g1, g4]
      · obtain ⟨a1, a2, a3, a4⟩ := k4 e he'
        obtain ⟨c1, c2⟩ := SlotKept.call (Ends.later E k3 he')
        have hT : b1.threadRef = b.threadRef := (congrArg State.threadRef E.frame :)
        exact ⟨a1, a2, c1.symm.trans a3, List.mem_cons_of_mem _ (by rw [← c2, ← hT]; exact a4)⟩

/-- The same from any state, for a success: an inner step, and the steps of the ledger. -/
theorem replies_run : ∀ (m : List (ObjectRef × UInt64)) {b : State}, Booked b →
    b.threads.length = b.table.capacity .thread →
    m.foldlM (fun s e => s.replyDeleted e.1 e.2 now) b = .ok d →
      Inner b d ∧ LedgerRun b d (replySteps now b m) now
  | [], b, hb, _, h => by cases h; exact ⟨.refl hb, .refl hb⟩
  | (r, g) :: m, b, hb, hl, h => by
    rw [List.foldlM_cons] at h
    obtain ⟨b1, h1, h2⟩ := exc_bind_ok.1 h
    have g1 := inner_calls (t := 0) hb hl (.inr (.inr ⟨_, _, h1⟩))
    obtain ⟨k1, k2⟩ := replies_run m g1.booked (g1.length.trans (hl.trans
      (congrArg (fun x : State => x.table.capacity .thread) g1.frame :).symm)) h2
    refine ⟨g1.trans k1, ?_⟩
    have h1 : b.replyDeleted r g now = .ok b1 := h1
    simp only [replySteps, h1]
    exact (replyDeleted_run hb hl h1).append k2

/-! ## The ends of pauses -/

/-- What the ends of the pauses that name the entries `l` leave: nothing else changes, and the
threads that `PauseAmong` names, which the scheduler has not removed, are ready. -/
structure Unpaused (b d : State) (l : List EntryRef) : Prop where
  frame : { d with threads := b.threads, waiting := b.waiting } = b
  queues : d.waits.queue = b.waits.queue
  calls : ∀ k, d.ipc.queue k = b.ipc.queue k
  slot : ∀ x, PauseAmong b l x ∧ b.schedulable x = true ∧ d.waits.threadAt x =
        { b.waits.threadAt x with wait := { b.waits.waitAt x with pause := none } } ∧
      d.ipc.threadAt x = { b.ipc.threadAt x with
        wait := { b.ipc.waitAt x with pause := none }, run := .ready } ∨
    ¬ PauseAmong b l x ∧ d.waits.threadAt x = b.waits.threadAt x ∧
      d.ipc.threadAt x = b.ipc.threadAt x

/-! ## One step of phase 5 -/

/-- The state after the capabilities `c` are written, before the step turns to any thread. -/
abbrev torn (s : State) (c : Capabilities.State) : State := s.putCaps (s.caps.after c)

/-- The progress after a step of the teardown of a table: its next slot, or sub-step 6a. -/
def nextOf : TeardownResult → Progress
  | .next n => .table n
  | .complete => .asid false

/-- What a step of phase 5 of the process of slot `i` from `n` on has run before it writes its
progress: the step of the teardown, which leaves the capabilities `c`; then, to `d`, the ends of the
pauses on what a pending revocation has removed, or else of the calls of the deleted reply
capabilities, with the steps of the ledger for these. -/
structure TableRun (s : State) (i : Nat) (n now : UInt64) (c : Capabilities.State)
    (v : TeardownResult) (d : State) : Prop where
  step : s.caps.state.teardownStep (s.processRef i) n = .ok (c, v)
  fold : (∃ j, s.caps.state.pendingTarget? (s.processRef i) n.toNat = some j ∧
      (removedEntries s.caps.state c).foldlM (·.unpauseHolder ·) (torn s c) = .ok d) ∨
    s.caps.state.pendingTarget? (s.processRef i) n.toNat = none ∧
      (s.replies (s.processRef i) n).foldlM (fun s e => s.replyDeleted e.1 e.2 now) (torn s c) =
        .ok d
  released : Released s (torn s c)
  layers : (torn s c).LayersHold
  inner : Inner (torn s c) d
  ledger : LedgerRun (torn s c) d
    (if (s.caps.state.pendingTarget? (s.processRef i) n.toNat).isSome then []
      else replySteps now (torn s c) (s.replies (s.processRef i) n)) now

/-- **What a step of phase 5 has run.** -/
theorem table_run (hs : s.Holds) (ho : s.occupied .process i = true)
    (h : s.stepTable i n now = .ok s') :
    ∃ c v d, TableRun s i n now c v d ∧ s' = d.setProgress i (nextOf v) := by
  obtain ⟨k1, -, -, -, -, -, -, -, -, -, -, k12⟩ := id hs
  obtain ⟨c, v, d, e, hf, rfl⟩ := stepTable_ok h
  obtain ⟨-, L, R⟩ := layers_teardown k12 (live_processRef k12.2.1.1.1 ho) e
  have hb := booked_of_layers L
  have hl : (torn s c).threads.length = (torn s c).table.capacity .thread :=
    k1.1.2.2.2.2.2.2.1.trans
      (congrArg (fun c : Objects.Capacities => c.capacity .thread) R.caps).symm
  have F : Inner (torn s c) d ∧ LedgerRun (torn s c) d
      (if (s.caps.state.pendingTarget? (s.processRef i) n.toNat).isSome then []
        else replySteps now (torn s c) (s.replies (s.processRef i) n)) now := by
    rcases hf with ⟨_, ht, h⟩ | ⟨ht, h⟩ <;> rw [ht]
    · have g := (entries_keep (.inr (.inr (.inr (.inr (.inr ⟨_, h⟩)))))).1
      exact ⟨inner_waits hb (.inr (.inr (.inr ⟨_, h⟩))), (LedgerRun.refl hb).congr
        (congrArg State.ledger g :) (congrArg State.dispatch g :) (congrArg State.threadRef g :)⟩
    · exact replies_run _ hb hl h
  exact ⟨c, v, d, ⟨e, hf, ⟨R, rfl⟩, L, F.1, F.2⟩, by cases v <;> rfl⟩

/-- What the state after the folds reads as the capabilities and the process slots. -/
theorem TableRun.reads (R : TableRun s i n now c v d) : d.caps = (torn s c).caps ∧
    d.caps.state = c ∧ SameRoles s d ∧ d.processRef = s.processRef := by
  have h : d.caps = (torn s c).caps := (congrArg State.caps R.inner.frame :)
  have r : SameRoles s d := SameRoles.trans (R.released.sheds.roles rfl)
    (sameRoles_of_table (congrArg State.table R.inner.frame :)
      (congrArg State.homes R.inner.frame :))
  exact ⟨h, congrArg Capabilities.Composed.state h, r, (SameRoles.reads r).2.2.2.2.1⟩

/-- Where the step leaves its cursor: within the table, or at the start of 6a; and a slot that it
passes newly is not filled. -/
theorem TableRun.cursor (h : s.LayersHold) (R : TableRun s i n now c v d) :
    (5 ≤ (nextOf v).stage ∧ (nextOf v).stage ≤ 6) ∧ s.cursorWithin (nextOf v) = true ∧
      ∀ k < s.caps.state.slots, (6 ≤ (nextOf v).stage ∨ (nextOf v).beyond k = true) →
        k < n.toNat ∨ (c.view (s.processRef i) k).filled = false := by
  have hC := closable_of_layers h
  have hz := Capabilities.CapTableLemmas.slots_le hC.wf
  obtain ⟨hn, -, -, ⟨_, _, -, rfl, -⟩ | ⟨ht, e, -⟩⟩ := teardown_effect hC R.step
  · refine ⟨⟨Nat.le_refl 5, Nat.le_succ 5⟩, decide_eq_true hn, fun k _ hk => .inl ?_⟩
    exact hk.elim (fun h => absurd h (Nat.not_succ_le_self 5)) of_decide_eq_true
  have batch : ∀ k < s.caps.state.slots, k < n.toNat + 4 →
      k < n.toNat ∨ (c.view (s.processRef i) k).filled = false := fun k hk h4 => by
    refine (Nat.lt_or_ge k n.toNat).imp_right fun h => batch_unfilled R.step ht ?_
    simp only [Capabilities.State.batch, Capabilities.REVOKE_BATCH, List.mem_range'_1]
    omega
  split at e
  · rename_i h4
    subst e
    have e : (UInt64.ofNat (n.toNat + 4)).toNat = n.toNat + 4 :=
      UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)
    refine ⟨⟨Nat.le_refl 5, Nat.le_succ 5⟩, decide_eq_true (by rw [e]; exact h4), fun k hk h => ?_⟩
    exact batch k hk (e ▸ h.elim (fun h => absurd h (Nat.not_succ_le_self 5)) of_decide_eq_true)
  · subst e
    exact ⟨⟨by decide, Nat.le_refl 6⟩, rfl, fun k hk _ => batch k hk (by omega)⟩

/-- **Both folds succeed** after a step of the teardown from a state that satisfies
`State.PartsHold`, whatever the step met. -/
private theorem folds (hs : s.Holds) (hp : s.PartsHold) (ho : s.occupied .process i = true)
    (ha : (s.recordAt i).state ≠ .alive)
    (e : s.caps.state.teardownStep (s.processRef i) n = .ok (c, v)) (now : UInt64) :
    Synced (torn s c) ∧
      (∃ d, (removedEntries s.caps.state c).foldlM (·.unpauseHolder ·) (torn s c) = .ok d ∧
        Synced d ∧ Unpaused (torn s c) d (removedEntries s.caps.state c)) ∧
      ∃ d l, (s.replies (s.processRef i) n).foldlM (fun s e => s.replyDeleted e.1 e.2 now)
          (torn s c) = .ok d ∧ Synced d ∧ Ends (torn s c) d l ∧
        ∀ e ∈ l, Replied (torn s c) (s.replies (s.processRef i) n) e := by
  obtain ⟨S, hR⟩ := teardown_synced hs hp ho ha e
  obtain ⟨-, hh, hto, hlv, hpr, -, -, -, -, -, -, hoc⟩ := SameRoles.reads hR
  have hsc : (torn s c).schedulable = s.schedulable := by
    funext t
    unfold State.schedulable State.alive
    rw [hh, hlv]
    rfl
  have paused : ∀ x, (torn s c).occupied .thread x = true →
      ((torn s c).waits.waitAt x).pause ≠ none → (torn s c).schedulable x = true :=
    fun x ho hx => by
      rw [hoc] at ho
      rw [hsc]
      exact schedulable_of_paused hs ho hx
  have held : ∀ e ∈ removedEntries s.caps.state c, ∃ x,
      (torn s c).threadOf ((torn s c).processRef e.process.toNat) = some x ∧
        (torn s c).occupied .thread x = true := fun e he => by
    rw [hto, hpr, hoc]
    exact thread_of_live hs
      ((mem_removedEntries (closable_of_layers hs.2.2.2.2.2.2.2.2.2.2.2).wf).1 he).1
  obtain ⟨d, h1, h2, -, h4, h5, h6, h7⟩ := unpauseHolders _ S paused held
  refine ⟨S, ⟨d, h1, h2, h4, h5, h6, fun x => (h7 x).imp_left fun ⟨g1, g2, g3⟩ =>
    ⟨g1, ?_, g2, g3⟩⟩, replies_synced now _ S⟩
  obtain ⟨e, he, hx, ht⟩ := g1
  obtain ⟨y, hy, hy'⟩ := held e he
  obtain rfl := Option.some.inj (ht.symm.trans hy)
  exact paused x hy' (by rw [hx]; exact Option.some_ne_none e)

/-- **What the fold of a step of phase 5 does**, from a state that satisfies `State.PartsHold`. -/
theorem TableRun.parts (R : TableRun s i n now c v d) (hs : s.Holds) (hp : s.PartsHold)
    (ho : s.occupied .process i = true) (ha : (s.recordAt i).state ≠ .alive) :
    Synced (torn s c) ∧ Synced d ∧
      ((∃ j, s.caps.state.pendingTarget? (s.processRef i) n.toNat = some j ∧
          Unpaused (torn s c) d (removedEntries s.caps.state c)) ∨
        s.caps.state.pendingTarget? (s.processRef i) n.toNat = none ∧
          ∃ l, Ends (torn s c) d l ∧
            ∀ e ∈ l, Replied (torn s c) (s.replies (s.processRef i) n) e) := by
  obtain ⟨S, ⟨_, h1, h2, h3⟩, _, l, k1, k2, k3, k4⟩ := folds hs hp ho ha R.step now
  rcases R.fold with ⟨j, ht, h⟩ | ⟨ht, h⟩
  · obtain rfl := Except.ok.inj (h.symm.trans h1)
    exact ⟨S, h2, .inl ⟨j, ht, h3⟩⟩
  · obtain rfl := Except.ok.inj (h.symm.trans k1)
    exact ⟨S, k2, .inr ⟨ht, l, k3, k4⟩⟩

/-- The fold of a step of phase 5 fades. -/
theorem TableRun.runs (R : TableRun s i n now c v d) (hs : s.Holds) (hp : s.PartsHold)
    (ho : s.occupied .process i = true) (ha : (s.recordAt i).state ≠ .alive) :
    Runs (torn s c) d := by
  obtain ⟨S, S', ⟨_, _, U⟩ | ⟨-, l, E, -⟩⟩ := R.parts hs hp ho ha
  · refine ⟨fades_unpaused R.inner U.frame ?_ U.calls fun x => ?_, fun k _ e => ?_⟩
    · exact S'.sizes.2.1.trans ((congrArg (fun x : State => x.table.capacity .thread)
        U.frame :).trans S.sizes.2.1.symm)
    · rcases U.slot x with ⟨-, h1, h2, h3⟩ | ⟨-, h⟩
      · exact .inr ⟨.ready, .inr h1, h2, h3⟩
      · exact .inl h
    · exact (congrArg (fun x : State => x.waits.notificationAt k) U.frame :).trans e
  · exact runs_of_ends S S' E R.inner

/-! ## The thread of the process -/

private theorem loan (S : Synced s) {x y : Nat} (h : s.ledger.lentAt x = some y) :
    (s.ipc.replyAt y).serving = some x := by
  have hx : x < s.ipc.threadCapacity := Nat.lt_of_lt_of_eq
    (BudgetLedger.sameTable_lentAt_lt h) (S.ledger.1.2.2.trans S.pools.2.1)
  have e := S.calls.2.2.2.2.2.2.2.2.1 x hx
  rw [show s.ipc.ledger.lentAt x = some y from h] at e
  simp only [Option.all_some, Bool.and_eq_true, beq_iff_eq] at e
  rw [← e.2]
  exact (S.calls.2.2.2.2.2.2.2.1 x hx).2 e.1

/-- **The thread of a process past phase 3 serves no call and runs on no context of another**: the
drain of phase 3 has ended the calls through every endpoint that binds it. -/
theorem table_idle (hs : s.Holds) (hp : s.PartsHold) (ho : s.occupied .process i = true)
    (hg : 4 ≤ (s.recordAt i).stage) (ht : s.threadOf (s.processRef i) = some t) :
    (s.ipc.replyAt t).serving = none ∧ (s.ledger.state.recordAt t).source = none := by
  have S := synced_of_holds hs hp
  have htl : t < s.ipc.threadCapacity := homeAt_lt hs.1 (threadOf_some ht).2
  have key : (s.ipc.replyAt t).serving = none := by
    cases e : (s.ipc.replyAt t).serving with
    | none => rfl
    | some x =>
    exfalso
    have h1 := (S.calls.2.2.2.2.2.2.2.1 t htl).1
    simp only [e, Option.all_some, Bool.and_eq_true, beq_iff_eq] at h1
    obtain ⟨hd, hv⟩ := h1
    have hn : (s.ipc.replyAt x).call ≠ .none := by rw [hd]; decide
    have hx := Ipc.IpcStateLemmas.lt_of_call S.calls.1 hn
    have hk := (S.calls.2.2.2.2.2.1 x hx).1.1 hn
    obtain ⟨h1, h2, h3⟩ := refAt_of_named ((named_eq (s := s) (k := .endpoint) rfl _).trans
      (hp.1.2.2.2.2.2.2.2.2.2.2.1 x hx (.inl hk)).1)
    have hl := S.live.2 x hx hd
    unfold Ipc.State.liveThread at hl
    split at hl
    · rename_i y hy
      have hb := (refAt_of_named ((named_eq (s := s) (k := .thread) rfl _).trans
        (congrArg Waits.isOk (show s.table.resolve _ .thread = .ok y from hy)))).1
      unfold Ipc.State.serverOf at hv
      rw [hv] at hb
      have g := (hs.2.2.2.2.2.2.1 i (occupied_lt ho) ho).1.2.1 _ h2 (passed_of_lt (by omega)) h3 t
        (Option.mem_def.2 ht) hb.symm
      simp only [State.drainedAt, Bool.and_eq_true, List.all_eq_true, List.mem_range,
        Bool.not_eq_true'] at g
      have g := g.2 x hx
      rw [h1, hk, hd] at g
      simp at g
    · cases hl
  refine ⟨key, ?_⟩
  cases e : (s.ledger.state.recordAt t).source with
  | none => rfl
  | some x =>
    have h2 : (s.ledger.state.recordAt t).source ≠ none := by rw [e]; exact Option.some_ne_none x
    obtain ⟨y, -, hy, -⟩ := BudgetLedger.reap_lender S.ledger.2.2.2.2 (Nat.lt_of_lt_of_eq
      (BudgetLedger.sameTable_source_lt h2) S.ledger.1.1.2) e
    exact absurd (key.symm.trans (loan S hy)) (by simp)

/-! ## The step -/

/-- **A step of phase 5 keeps the invariants.** -/
theorem table_holds (hs : s.Holds) (ho : s.occupied .process i = true) {target : Nat} {x : Step}
    (hq : (s.recordAt i).progress = some (.table n))
    (h : Advanced s target i now (.table n) s' x) : Keeps s s' := by
  cases h with
  | table h =>
  obtain ⟨-, k2, -, -, -, -, -, -, -, -, -, k12⟩ := id hs
  obtain ⟨c, v, d, R, rfl⟩ := table_run hs ho h
  have hd := dying_of_progress k2 ho hq
  have hg : (s.recordAt i).stage = 5 := stage_eq hd hq
  have ha : (s.recordAt i).state ≠ .alive := by rw [hd]; decide
  obtain ⟨-, r2, -, r4⟩ := R.reads
  have P := (teardown_effect (closable_of_layers k12) R.step).2.2.1
  obtain ⟨⟨g1, g2⟩, g3, g4⟩ := R.cursor k12
  refine keeps_released hs ho hq (.refl (booked_of_layers k12)) R.released R.layers R.inner
    ⟨show 5 < 8 by decide, by omega⟩ g3 fun hp => ?_
  have F := R.runs hs hp ho ha
  refine ⟨.refl s, F, fun r k => P.unfilled, fun m k hm hx => ?_, fun _ t ht => ?_⟩
  · rcases Nat.lt_or_eq_of_le hm with hm | rfl
    · exact .inl (passed_of_lt (by omega))
    by_cases hk : k < s.caps.state.slots
    · have hx : 6 ≤ (nextOf v).stage ∨ (nextOf v).beyond k = true := by
        simp only [Record.passed, Record.stage, hd, Option.map_some, Option.getD_some,
          Option.any_some, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hx
        exact hx.imp id And.right
      rcases g4 k hk hx with h | h
      · refine .inl ?_
        simp only [Record.passed, hg, hq, Option.any_some, Progress.beyond, h, decide_true,
          beq_self_eq_true, Bool.and_self, Bool.or_true]
      · refine .inr (.inr fun _ => ?_)
        have e : (d.setProgress i (nextOf v)).caps.state = c := r2
        have e' : (d.setProgress i (nextOf v)).processRef i = s.processRef i := congrFun r4 i
        rw [e, e']
        exact h
    · refine .inr (.inr fun h => absurd (Nat.lt_of_lt_of_eq h ?_) hk)
      exact (congrArg Capabilities.State.slots r2).trans
        (congrArg (fun c : Objects.Capacities => c.record.capabilitySlots.toNat) P.threads.1)
  · obtain ⟨e1, e2⟩ := table_idle hs hp ho (by omega) ht
    exact ⟨F.fades.serving t e1, F.fades.source t e2⟩

/-- The cursor of phase 5 is a slot of the table. -/
theorem table_cursor (hs : s.Holds) (ho : s.occupied .process i = true)
    (hq : (s.recordAt i).progress = some (.table n)) : n.toNat < s.caps.state.slots := by
  have h := (record_shaped hs.1 ho).2.2
  simp only [State.recordShaped, hq, Option.all_some, Bool.and_eq_true] at h
  exact of_decide_eq_true h.1.2

/-- **A step of phase 5 succeeds** from a state that satisfies `State.PartsHold`. -/
theorem table_total (hs : s.Holds) (hp : s.PartsHold) (ho : s.occupied .process i = true)
    (hq : (s.recordAt i).progress = some (.table n)) (now : UInt64) :
    ∃ s', s.stepTable i n now = .ok s' := by
  have ha : (s.recordAt i).state ≠ .alive := by rw [dying_of_progress hs.2.1 ho hq]; decide
  obtain ⟨⟨c, v⟩, e⟩ := teardown_total (p := s.processRef i)
    (closable_of_layers hs.2.2.2.2.2.2.2.2.2.2.2) (table_cursor hs ho hq)
  obtain ⟨-, ⟨d, h1, -⟩, d', -, h2, -⟩ := folds hs hp ho ha e now
  unfold State.stepTable
  cases ht : s.caps.state.pendingTarget? (s.processRef i) n.toNat with
  | none =>
    refine ⟨d'.setProgress i (nextOf v), exc_bind_ok.2 ⟨(c, v), by rw [e]; rfl, ?_⟩⟩
    simp only [ht]
    exact exc_bind_ok.2 ⟨d', h2, by cases v <;> rfl⟩
  | some j =>
    refine ⟨d.setProgress i (nextOf v), exc_bind_ok.2 ⟨(c, v), by rw [e]; rfl, ?_⟩⟩
    simp only [ht]
    exact exc_bind_ok.2 ⟨d, h1, by cases v <;> rfl⟩

end Krepi.Proofs.Lifecycle.TableLemmas
