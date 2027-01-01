module

public import Krepi.Proofs.Lifecycle.TableLemmas
public import Krepi.SpecProperties.Lifecycle.Properties
import Krepi.Proofs.BudgetLedger.StateLemmas
import Krepi.Proofs.Vm.OperationLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Lifecycle: what one step of a dying process gives, and its scan

The second part of `ReclaimInOrder`, for a step of the phases on a process that is dying
(`Advanced`).

- `Kept`, `advanced_kept`: a step of the phases 1 to 5 writes one progress, of its phase or of the
  next one, and leaves the pages and the address spaces.
- `step_gives`: what a step gives in the phases 1 to 6.
- `step_scans`: a step of the phases 1 to 4 is that of the scan.
- `step_tears`: a step of phase 5 leaves the cursor where the teardown of the table leaves it.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Lifecycle.ReclaimStepLemmas

open Krepi.Spec
open Krepi.Spec.Lifecycle
open Krepi.Spec.Objects (ObjectRef SimpleKind)
open Krepi.SpecProperties.Lifecycle
open Krepi.Proofs.Lifecycle.FrameLemmas Krepi.Proofs.Lifecycle.DescentLemmas
open Krepi.Proofs.Lifecycle.EntryLemmas Krepi.Proofs.Lifecycle.KernelLemmas
open Krepi.Proofs.Lifecycle.AcknowledgeLemmas Krepi.Proofs.Lifecycle.LinkLemmas
open Krepi.Proofs.Lifecycle.WaitLemmas Krepi.Proofs.Lifecycle.FadesLemmas
open Krepi.Proofs.Lifecycle.DrainLemmas Krepi.Proofs.Lifecycle.TableLemmas

variable {s s' u b : State} {w c e t target : Nat} {now : UInt64} {p q : Progress} {x : Step}

/-! ## What a step leaves -/

/-- The records, the pages and the address spaces are as they were. -/
def Kept (s b : State) : Prop :=
  b.processes = s.processes ∧ b.pool = s.pool ∧ b.addressSpaces = s.addressSpaces

/-- One step after another. -/
theorem Kept.trans (h : Kept s u) (h' : Kept u b) : Kept s b :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.trans h.2.2⟩

/-- An inner step keeps the three. -/
theorem kept_inner (h : Inner s b) : Kept s b :=
  ⟨(congrArg State.processes h.frame :), (congrArg State.pool h.frame :),
    (congrArg State.addressSpaces h.frame :)⟩

private theorem kept_calls {ep : ObjectRef} {r : Ipc.DrainResult}
    (h : s.drainStep ep now = .ok (b, r)) : Kept s b ∧ b.table = s.table := by
  obtain ⟨_, _, -, rfl⟩ := afterIpc_frame h
  exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩

private theorem kept_waits {d : Waits.DrainTarget} (h : s.drain d = .ok b) :
    Kept s b ∧ b.table = s.table := by
  have h := (entries_keep (.inr (.inr (.inr (.inr (.inl ⟨_, _, h⟩)))))).1
  exact ⟨⟨(congrArg State.processes h :), (congrArg State.pool h :),
    (congrArg State.addressSpaces h :)⟩, (congrArg State.table h :)⟩

private theorem kept_object {a : Objects.Action} (h : s.objectStep a = .ok b) :
    Kept s b ∧ b.threads = s.threads ∧ b.waiting = s.waiting := by
  obtain ⟨_, -, -, -, -, rfl⟩ := objectStep_ok h
  exact ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩

/-- The record after such a step and the write of a progress. -/
theorem record_written (h : Kept s b) (hw : w < s.processes.length) (p : Progress) :
    (b.setProgress w p).recordAt w = { s.recordAt w with progress := some p } := by
  rw [recordAt_setProgress (by rw [h.1]; exact hw), ite_eq_left rfl, State.recordAt, h.1]
  rfl

private theorem scanned_stage (n c : Nat) {f : Nat → Progress} {k : Nat} (hf : ∀ c, (f c).stage = k)
    (hp : p.stage = k + 1) : k ≤ (scanned n c f p).stage ∧ (scanned n c f p).stage ≤ k + 1 := by
  unfold scanned
  split
  · rw [hf]; omega
  · rw [hp]; omega

/-- **A step of the phases 1 to 5 writes one progress**, of its phase or of the next one. -/
theorem advanced_kept (hs : s.Holds) (ho : s.occupied .process w = true) (h5 : q.stage ≤ 5)
    (h : Advanced s target w now q s' x) : ∃ b p, s' = b.setProgress w p ∧ Kept s b ∧
      q.stage ≤ p.stage ∧ p.stage ≤ q.stage + 1 := by
  have self : Kept s s := ⟨rfl, rfl, rfl⟩
  cases h with
  | devices => exact ⟨s, _, rfl, self, by decide, by decide⟩
  | endpoints _ => exact ⟨s, _, rfl, self, scanned_stage _ _ (fun _ => rfl) rfl⟩
  | endpointMore _ h1 => exact ⟨_, _, rfl, (kept_calls h1).1, Nat.le_refl _, Nat.le_succ _⟩
  | endpointDrained _ h1 h2 h3 =>
    exact ⟨_, _, rfl, ((kept_calls h1).1.trans (kept_waits h2).1).trans (kept_object h3).1,
      Nat.le_refl _, Nat.le_succ _⟩
  | bindings _ _ => exact ⟨s, _, rfl, self, scanned_stage _ _ (fun _ => rfl) rfl⟩
  | bindingMore _ _ h1 => exact ⟨_, _, rfl, (kept_calls h1).1, Nat.le_refl _, Nat.le_succ _⟩
  | bindingDrained _ _ h1 => exact ⟨_, _, rfl, (kept_calls h1).1, Nat.le_refl _, Nat.le_succ _⟩
  | notifications _ => exact ⟨s, _, rfl, self, scanned_stage _ _ (fun _ => rfl) rfl⟩
  | notification _ h1 h2 =>
    exact ⟨_, _, rfl, (kept_waits h1).1.trans (kept_object h2).1, Nat.le_refl _, Nat.le_succ _⟩
  | table h1 =>
    obtain ⟨_, _, d, R, rfl⟩ := table_run hs ho h1
    exact ⟨d, _, rfl, Kept.trans (u := torn s _) ⟨rfl, rfl, rfl⟩ (kept_inner R.inner),
      (R.cursor hs.2.2.2.2.2.2.2.2.2.2.2).1⟩
  | _ => exact absurd h5 (by simp [Progress.stage])

/-! ## What a step gives -/

/-- **What a step gives in the phases 1 to 6**: the plan of its sub-step, or `Again`. -/
theorem step_gives (hs : s.Holds) (ho : s.occupied .process w = true)
    (hq : (s.recordAt w).progress = some q) (h9 : q.stage ≤ 9)
    (h : Advanced s target w now q s' x) : x = stepGives s w := by
  have hi : (s.processRef w).slot.toNat = w := refAt_slot (occupied_lt ho)
  have hv := hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  unfold stepGives
  rw [hq]
  cases h with
  | asid hx _ => dsimp only; rw [(heldSpace_inv hx).1]; rfl
  | frame hr =>
    obtain ⟨-, -, -, ⟨-, -, hx⟩ | ⟨g, _, hc, -, hx⟩⟩ := Vm.OperationLemmas.revokeStep_ok hv hr
    · cases hx
    · rw [hi] at hc
      cases hx
      simp only [show s.pool.chainAt w = _ from hc]
  | framesDone hr =>
    obtain ⟨-, -, -, ⟨hc, -, -⟩ | ⟨_, _, -, -, hx⟩⟩ := Vm.OperationLemmas.revokeStep_ok hv hr
    · rw [hi] at hc
      dsimp only
      rw [show s.pool.chainAt w = [] from hc]
    · cases hx
  | dead => exact absurd h9 (by decide)
  | _ => rfl

/-! ## The scan -/

/-- Where a scan of the dying process of slot `w` begins, what it finds and where it goes on, in the
form of the statements. -/
private theorem scan_reads (hd : (s.recordAt w).state = .dying) :
    (∀ c, (s.recordAt w).progress = some (.endpoints c) →
      scanStop s w = scan (s.table.capacity .endpoint) c (s.ownedBy (s.processRef w) .endpoint) ∧
      scanNext s w = scanned (s.table.capacity .endpoint) c .endpoints (.bindings 0)) ∧
    (∀ c t, (s.recordAt w).progress = some (.bindings c) → s.threadOf (s.processRef w) = some t →
      scanStop s w = scan (s.table.capacity .endpoint) c
        (s.boundElsewhere (s.processRef w) (s.threadRef t)) ∧
      scanNext s w = scanned (s.table.capacity .endpoint) c .bindings (.notifications 0)) ∧
    ∀ c, (s.recordAt w).progress = some (.notifications c) →
      scanStop s w = scan (s.table.capacity .notification) c
        (s.ownedBy (s.processRef w) .notification) ∧
      scanNext s w = scanned (s.table.capacity .notification) c .notifications (.table 0) := by
  refine ⟨fun c hq => ?_, fun c t hq ht => ?_, fun c hq => ?_⟩ <;>
    have hg := stage_eq hd hq <;>
    have hc : cursorOf (s.recordAt w) (s.recordAt w).stage = c := by
      simp only [cursorOf, hq, ↓reduceIte]
  · unfold scanStop scanNext
    dsimp only
    rw [hc, hg]
    exact ⟨scan_find _ _ _, rfl⟩
  · unfold scanStop scanNext boundEndpoints
    dsimp only
    rw [hc, hg, ht]
    exact ⟨scan_find _ _ _, rfl⟩
  · unfold scanStop scanNext
    dsimp only
    rw [hc, hg]
    exact ⟨scan_find _ _ _, rfl⟩

private theorem within_none (h : scanStop s w = none)
    (hx : s' = s.setProgress w (scanNext s w)) : scanWithin s s' w now := by
  unfold scanWithin
  rw [h]
  exact hx

/-- A step that ends one wait on an endpoint, or that finds an endpoint of another process
drained. -/
private theorem within_ends {r : Ipc.DrainResult} (hw : w < s.processes.length)
    (h : scanStop s w = some e) (h1 : s.drainStep (s.refAt .endpoint e) now = .ok (b, r))
    (hg : r = .more ∧ ((s.recordAt w).stage = 2 ∧ p = .endpoints e ∨
        (s.recordAt w).stage = 3 ∧ p = .bindings e) ∨
      (∃ v, r = .drained v) ∧ (s.recordAt w).stage = 3 ∧ p = .bindings (e + 1)) :
    scanWithin s (b.setProgress w p) w now := by
  obtain ⟨i, m, hr, rfl⟩ := afterIpc_frame h1
  have hx := record_written (s := s) (b := (s.putIpc i).putWaits m) ⟨rfl, rfl, rfl⟩ hw p
  unfold scanWithin
  rw [h]
  dsimp only
  rw [hr]
  rcases hg with ⟨rfl, ⟨hg, rfl⟩ | ⟨hg, rfl⟩⟩ | ⟨⟨v, rfl⟩, hg, rfl⟩ <;> rw [hg] <;>
    exact ⟨rfl, rfl, rfl, hx⟩

/-- The release of an object in phase 2 or 4, after steps that keep the object table. -/
private theorem within_release {sk : SimpleKind} {s2 s3 : State} (hw : w < s.processes.length)
    (K : Kept s s2) (T : s2.table = s.table)
    (hf : scan (s.table.capacity sk.pool) c (s.ownedBy (s.processRef w) sk.pool) = some e)
    (passed : ∀ j < s.table.capacity sk.pool, j < c → s.owns (s.processRef w) sk.pool j = false)
    (h : s2.objectStep (.releaseObject (s.refAt sk.pool e) sk .ordinary none false) = .ok s3)
    (hp : cursorOf { s.recordAt w with progress := some p } (s.recordAt w).stage = e + 1) :
    (s3.setProgress w p).occupied sk.pool e = false ∧
      releasedInOrder s (s3.setProgress w p) w sk.pool e := by
  obtain ⟨f1, f2, -, f4, f5⟩ := scan_some.1 hf
  obtain ⟨S, G⟩ := objectStep_release h
  have hn : (s.refAt sk.pool e).slot.toNat = e := refAt_slot f2
  refine ⟨congrArg Option.isSome (owner_released ((G sk.pool e).trans
    (decide_eq_true ⟨rfl, hn.symm⟩))), f4, fun j hj => ?_, fun j _ hj => ?_, ?_⟩
  · by_cases hc : j < c
    · exact passed j (Nat.lt_trans hj f2) hc
    · exact f5 j (Nat.le_of_not_lt hc) hj
  · refine congrArg Option.isSome ((S.same ((G sk.pool j).trans
      (decide_eq_false fun h => hj (h.2.trans hn)))).1.trans ?_)
    rw [(reads_of_table T).2.2.2.1]
  · rw [record_written (K.trans (kept_object h).1) hw]
    exact hp

/-- The drain of the waits on a target before such a release. -/
private theorem drained_before {d : Waits.DrainTarget} {a : Objects.Action} {s2 s3 : State}
    (h : b.drain d = .ok s2) (h' : s2.objectStep a = .ok s3) :
    drainedBefore b (s3.setProgress w p) d :=
  ⟨s2, h, by rw [drainFrom_none _ h]; rfl, (kept_object h').2.2, (kept_object h').2.1⟩

/-- **A step of the phases 1 to 4 is that of the scan.** -/
theorem step_scans (hs : s.Holds) (ho : s.occupied .process w = true)
    (hq : (s.recordAt w).progress = some q) (h4 : q.stage ≤ 4)
    (h : Advanced s target w now q s' x) : scanWithin s s' w now := by
  have hw : w < s.processes.length := Nat.lt_of_lt_of_eq (occupied_lt ho) hs.1.1.1.symm
  have hd := dying_of_progress hs.2.1 ho hq
  have hg := stage_eq hd hq
  obtain ⟨r2, r3, r4⟩ := scan_reads hd
  have swept := (hs.2.2.2.2.2.2.1 w (occupied_lt ho) ho).1
  cases h with
  | devices =>
    have h1 : scanStop s w = none := by unfold scanStop; dsimp only; rw [hg]; rfl
    have h2 : scanNext s w = .endpoints 0 := by unfold scanNext; dsimp only; rw [hg]; rfl
    exact within_none h1 (by rw [h2])
  | endpoints hf => exact within_none ((r2 _ hq).1.trans hf) (by rw [(r2 _ hq).2])
  | endpointMore hf h1 =>
    exact within_ends hw ((r2 _ hq).1.trans hf) h1 (.inl ⟨rfl, .inl ⟨hg, rfl⟩⟩)
  | @endpointDrained c e v s1 s2 s3 hf h1 h2 h3 =>
    obtain ⟨k1, t1⟩ := kept_calls h1
    obtain ⟨k2, t2⟩ := kept_waits h2
    have R := within_release (sk := .endpoint) (p := .endpoints (e + 1)) hw (k1.trans k2)
      (t2.trans t1) hf (fun j hj hc => swept.1 j hj (by
        simp [Record.passed, hg, hq, Progress.stage, Progress.beyond, hc])) h3
      (by simp [cursorOf, Record.stage, hd, hq, Progress.stage])
    obtain ⟨i, _, hr, -⟩ := afterIpc_frame h1
    unfold scanWithin
    rw [(r2 _ hq).1.trans hf]
    dsimp only
    rw [hr, hg]
    exact ⟨R.1, R.2, s1, h1, drained_before h2 h3⟩
  | bindings ht hf => exact within_none ((r3 _ _ hq ht).1.trans hf) (by rw [(r3 _ _ hq ht).2])
  | bindingMore ht hf h1 =>
    exact within_ends hw ((r3 _ _ hq ht).1.trans hf) h1 (.inl ⟨rfl, .inr ⟨hg, rfl⟩⟩)
  | bindingDrained ht hf h1 =>
    exact within_ends hw ((r3 _ _ hq ht).1.trans hf) h1 (.inr ⟨⟨_, rfl⟩, hg, rfl⟩)
  | notifications hf => exact within_none ((r4 _ hq).1.trans hf) (by rw [(r4 _ hq).2])
  | @notification c e s2 s3 hf h2 h3 =>
    obtain ⟨k2, t2⟩ := kept_waits h2
    have R := within_release (sk := .notification) (p := .notifications (e + 1)) hw k2 t2 hf
      (fun j hj hc => swept.2.2.1 j hj (by
        simp [Record.passed, hg, hq, Progress.stage, Progress.beyond, hc])) h3
      (by simp [cursorOf, Record.stage, hd, hq, Progress.stage])
    unfold scanWithin
    rw [(r4 _ hq).1.trans hf]
    dsimp only
    rw [hg]
    exact ⟨R.1, R.2, drained_before h2 h3⟩
  | _ => exact absurd h4 (by simp [Progress.stage])

/-! ## The table -/

/-- **A step of phase 5 leaves the cursor where the teardown leaves it.** -/
theorem step_tears (hs : s.Holds) (ho : s.occupied .process w = true)
    (hq : (s.recordAt w).progress = some q) (h5 : q.stage = 5)
    (h : Advanced s target w now q s' x) :
    (s.caps.state.teardownStep (s.processRef w)
      (UInt64.ofNat (cursorOf (s.recordAt w) (s.recordAt w).stage))).map (fun x =>
        some (match x.2 with
          | .next n => Progress.table n
          | .complete => .asid false)) = .ok (s'.recordAt w).progress := by
  have hw : w < s.processes.length := Nat.lt_of_lt_of_eq (occupied_lt ho) hs.1.1.1.symm
  cases h with
  | @table n _ h1 =>
    obtain ⟨_, v, d, R, rfl⟩ := table_run hs ho h1
    rw [record_written (Kept.trans (u := torn s _) ⟨rfl, rfl, rfl⟩ (kept_inner R.inner)) hw,
      show cursorOf (s.recordAt w) (s.recordAt w).stage = n.toNat by
        simp only [cursorOf, hq, ↓reduceIte], UInt64.ofNat_toNat, R.step]
    cases v <;> rfl
  | _ => exact absurd h5 (by simp [Progress.stage])

end Krepi.Proofs.Lifecycle.ReclaimStepLemmas
