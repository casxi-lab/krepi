module

public import Krepi.Statements.Waits.WaitSets
public import Krepi.Proofs.Waits.Refinement.LookupsLemmas
public import Krepi.Proofs.Waits.Refinement.BlocksLemmas
import Krepi.Proofs.Waits.Refinement.AppendLemmas
import Krepi.Proofs.Waits.Refinement.ShowsWritesLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Waits: a wait on the wait set of a thread

`check_sources` marks the ready and the removed positions of the wait set of a caller: its loop
from any position and over any marks (`check_sources_loop_eq`), its report `checkedIn` on every
path (`check_sources_eq`), and that report as the one of `State.checkSources` (`checkedIn_eq`).
`clear_removed` frees the removed positions under the key of the caller, or writes nothing.
`wait_set_wait` has an equation of its code on every path (`wait_set_wait_code_eq`) and its
refinement, in the form of its statement.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Waits
open Krepi.Spec.Objects (WriteSet)
open Krepi.Spec.Waits
open Krepi.Statements Krepi.Statements.Waits
open Krepi.Statements.Waits.Objects (refOf tableOf)
open Krepi.Proofs.Objects.Refinement (spec_iff word64_toNat)
open Krepi.Proofs.Waits.WaitStateLemmas Krepi.Proofs.Waits.WaitQueueLemmas
open Krepi.Proofs.Waits.WaitBeginLemmas
open Krepi.Proofs.Waits.Refinement.CapsLemmas Krepi.Proofs.Waits.Refinement.CodeLemmas
open Krepi.Proofs.Waits.Refinement.CopiesLemmas Krepi.Proofs.Waits.Refinement.NoticesLemmas
open Krepi.Proofs.Waits.Refinement.ObjectsLemmas Krepi.Proofs.Waits.Refinement.ShowsLemmas
open Krepi.Proofs.Waits.Refinement.SpecLemmas Krepi.Proofs.Waits.Refinement.ViewLemmas

namespace Krepi.Proofs.Waits.Refinement.EntryLemmas

variable {w : waits.Waits} {wc : waits.WaitCopies} {T : capabilities.Tables}
  {t : objects.ObjectTable} {ws : objects.WriteSet} {B : WriteSet} {s : State}

/-! ## The report of the wait set -/

/-- Whether position `p` of the wait set of the caller `c` is removed. -/
def goneAt (V : View) (s : State) (c : waits.Party) (p : Nat) : Bool :=
  goneIn s (partyOf c) (V.held c.thread p)

/-- Whether it is ready, with `q` the positions on whose endpoint a call is queued. -/
def readyIn (V : View) (s : State) (c : waits.Party) (q : Std.Array Bool 4#usize) (p : Nat) :
    Bool :=
  V.readyAt (V.held c.thread p) ((sourceIn (V.held c.thread p) .Endpoint).isSome && marked q p)
    (goneAt V s c p)

/-- The report of the wait set of `c`. -/
def checkedIn (V : View) (s : State) (c : waits.Party) (q : Std.Array Bool 4#usize) :
    waits.Report :=
  ⟨Std.Array.make 4#usize [readyIn V s c q 0, readyIn V s c q 1, readyIn V s c q 2,
      readyIn V s c q 3],
    Std.Array.make 4#usize [goneAt V s c 0, goneAt V s c 1, goneAt V s c 2, goneAt V s c 3]⟩

section Check

variable (hU : Usize64) (h : WaitsShaped wc) (hC : Caps.Stored T t s.caps) (c : waits.Party)
  (q : Std.Array Bool 4#usize)
include hU h hC

/-- The loop of `check_sources` marks the positions from `i` on. -/
theorem check_sources_loop_eq (back) (a a₁ : Std.Array Bool 4#usize) (i : Usize) :
    waits.check_sources_loop back w wc T t c q a a₁ i = ok (t.capacities, t.first, t.processes,
      t.threads, t.endpoints, t.notifications, t.device_grants, t.capability_tables, t.directory,
      t.counts, t.kernel, fill a i.val (readyIn (viewOf w wc) s c q),
      fill a₁ i.val (goneAt (viewOf w wc) s c),
      fun s s₁ s₂ s₃ s₄ s₅ => back { t with
        processes := s, threads := s₁, endpoints := s₂, notifications := s₃,
        device_grants := s₄, capability_tables := s₅ }) := by
  let ready := readyIn (viewOf w wc) s c q
  let gone := goneAt (viewOf w wc) s c
  rw [waits.check_sources_loop]
  refine (loop_lent (n := 4) (by decide) t
    (fun b (a : Std.Array Bool 4#usize × Std.Array Bool 4#usize) i => (b, t, a.1, a.2, i))
    (fun a k => (a.1.set (scalarOf .Usize k) (ready k), a.2.set (scalarOf .Usize k) (gone k)))
    (fun b a => (t.capacities, t.first, t.processes, t.threads, t.endpoints, t.notifications,
      t.device_grants, t.capability_tables, t.directory, t.counts, t.kernel, a.1, a.2,
      fun s s₁ s₂ s₃ s₄ s₅ => b { t with
        processes := s, threads := s₁, endpoints := s₂, notifications := s₃,
        device_grants := s₄, capability_tables := s₅ }))
    (fun b a i hi => ?_) (fun b a i hi => ?_) (fun _ _ => rfl) back (a, a₁) i).trans ?_
  · have hl : i < 4#usize := hi
    have hm : Array.index_usize q i = ok (marked q i.val) := read_getD q hl false
    simp only [waits.check_sources_loop.body, waits_sources_eq, hl, held_at_eq h, hm, is_called_eq,
      is_gone_eq hU hC (refOf c.thread), is_ready_eq h, update_eq _ hl,
      next_eq (show i.val < 256 by omega), bind_ok, uncurry_apply_pair, ↓reduceIte]
    rw [← eq_scalarOf (x := i) rfl]
    rfl
  · have hl : ¬i < 4#usize := Nat.not_lt.2 hi
    simp only [waits.check_sources_loop.body, waits_sources_eq, hl, ↓reduceIte]
  · rw [foldl_pair (List.range' i.val (4 - i.val))
      (fun (a : Std.Array Bool 4#usize) k => a.set (scalarOf .Usize k) (ready k))
      (fun (a : Std.Array Bool 4#usize) k => a.set (scalarOf .Usize k) (gone k)) a a₁]
    rfl

theorem check_sources_eq :
    waits.check_sources w wc T t c q = ok (checkedIn (viewOf w wc) s c q, t, putBack t) := by
  rw [waits.check_sources, check_sources_loop_eq hU h hC, bind_ok, checkedIn,
    ← fill_zero waits.NO_POSITION (readyIn _ s c q), ← fill_zero waits.NO_POSITION (goneAt _ s c)]
  rfl

end Check

theorem anyMark_eq (a : Std.Array Bool 4#usize) : anyMark a = !(positionsOf a).isEmpty := by
  change _ = !([0, 1, 2, 3].filter (marked a)).isEmpty
  unfold anyMark
  generalize marked a = m
  simp only [List.filter]
  cases m 0 <;> cases m 1 <;> cases m 2 <;> cases m 3 <;> rfl

theorem positionsOf_make (f : Nat → Bool) :
    positionsOf (Std.Array.make 4#usize [f 0, f 1, f 2, f 3]) = positions.filter f :=
  List.filter_congr fun p hp => match p, List.mem_range.1 hp with
    | 0, _ | 1, _ | 2, _ | 3, _ => rfl

/-- The report of the code is that of the specification: a position is read as ready only if its
source is not removed, and then a notification is live. -/
theorem checkedIn_eq {a : Krepi.Spec.Objects.ObjectTable} {V₀ V : View} (h : Shows a V₀ V s)
    (hw : s.WellFormed) (hg : s.RegistrationsLinked) {c : waits.Party}
    (hp : s.PartyRuns (partyOf c)) (q : Std.Array Bool 4#usize) :
    positionsOf (checkedIn V s c q).ready = (s.checkSources (partyOf c) q.val).ready ∧
      positionsOf (checkedIn V s c q).removed = (s.checkSources (partyOf c) q.val).removed := by
  have hr : Present a .thread c.thread.slot.val c.thread := h.table ▸ present_of_runs hp
  have hi : (partyOf c).thread.slot.toNat = c.thread.slot.val := refOf_slot_toNat c.thread
  have hG (p : Nat) : goneAt V s c p = (s.registrationAt c.thread.slot.val p).any
      fun r => s.sourceRemoved (partyOf c) r.source := by
    rw [← h.held hr, goneAt]; cases V.held c.thread p <;> rfl
  refine ⟨?_, (positionsOf_make _).trans (by
    rw [← hi] at hG; exact List.filter_congr fun p _ => hG p)⟩
  unfold State.checkSources
  dsimp only
  refine (positionsOf_make _).trans (List.filter_congr fun p hm => ?_)
  have hl (e : goneAt V s c p = false) (x) (hx : s.registrationAt c.thread.slot.val p = some x)
      (hk : x.source.kind = .notification) :
      isOk (s.table.resolve x.source.object .notification) = true :=
    isOk_of_resolved (source_live hw hg hp (List.mem_range.1 hm) (hi.symm ▸ hx) hk (by
      rw [hG, hx] at e; exact e))
  rw [readyIn, h.readyAt hr p _ _ hl, hG, hi, ← h.held hr]
  cases V.held c.thread p with
  | none => rfl
  | some y =>
    obtain ⟨⟨k, o, e⟩, l⟩ := y
    cases k with
    | Notification => rfl
    | Endpoint =>
      change (_ && (marked q p || false)) = _
      rw [Bool.or_false]
      rfl

/-! ## The removed positions -/

/-- `clear_removed` on every path, also where the buffer is full. -/
theorem clear_removed_eq (hU : Usize64) (h : WaitsShaped wc) (r : objects.ObjectRef)
    (a : Std.Array Bool 4#usize) : waits.clear_removed w wc t ws r a = ok (if anyMark a = true then
      (clear (copies w) wc r a (List.range 4), t, putBack t, stageOne t ws (.Slot .Thread r.slot))
    else (wc, t, putBack t, ws)) := by
  rw [waits.clear_removed, holds_any_eq, bind_ok]
  cases anyMark a with
  | false => rfl
  | true =>
    obtain ⟨y, hy⟩ := stage_one hU t ws (.Slot .Thread r.slot)
    simp only [↓reduceIte, slot_key_eq, bind_ok, hy, uncurry_apply_pair, clear_eq h]
    rfl

/-- `clear_removed` refines `State.clearPositions`, for a present thread. -/
theorem clear_removed_spec (hU : Usize64) (h : StateRepr w wc t ws B s) {r : objects.ObjectRef}
    (hr : Present s.table .thread r.slot.val r) {a : Std.Array Bool 4#usize} {gone : List Nat}
    (hg : positionsOf a = gone) {ks : List Krepi.Spec.Objects.Key}
    (hK : ks = (if gone.isEmpty = true then [] else [Key.thread r.slot.val]).map itemKey)
    (hR : Room B ks 0) :
    waits.clear_removed w wc t ws r a ⦃ wc' t' back ws' => t' = t ∧ back = putBack t ∧
      Wrote w wc wc' t ws ws' s (s.clearPositions r.slot.val gone) ks ∧
      wc'.completion = wc.completion ∧
      (ks = [] → s.clearPositions r.slot.val gone = s ∧ Same wc wc' ws ws') ⦄ := by
  subst hK
  rw [clear_removed_eq hU h.shaped, anyMark_eq, hg]
  refine (spec_ok _).2 ?_
  cases gone with
  | nil => exact ⟨rfl, rfl, Wrote.refl h, rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
  | cons p l =>
    have hs := staged_all (t := t) hU [.Slot .Thread r.slot] h.buffer_eq
    have hb := (beside_staged h hs).clear a (staged_held hR _ List.mem_cons_self) (List.range 4)
    exact ⟨rfl, rfl, wrote_of_shows h ((shows_of_repr h).clear hr fun p => by rw [hg]) hs hb hR
      fun _ => Iff.rfl, (congrArg View.completion hb.view).trans
        (Stable.clear (P := fun U : View => U.completion = wc.completion)
          (fun _ => ⟨fun _ _ _ h => h, fun _ _ _ h => h, fun _ _ _ h => h, fun _ _ _ _ h => h⟩)
          rfl r a _), nofun⟩

/-! ## The wait -/

/-- The steps of a wait that blocks have no error, whatever the buffer holds, when the thread has a
next generation, and `join_source` gives the table back. -/
theorem blocked_steps (hU : Usize64) (h : WaitsShaped wc) (t : objects.ObjectTable)
    (ws : objects.WriteSet) (r : objects.ObjectRef) (d : U64)
    (hg : ((viewOf w wc).waitOf r).generation.val ≠ 2 ^ 64 - 1) :
    ∃ c₁ b₁ c₂ b₂ c₃ b₃ c₄ b₄ c₅ b₅, waits.start_wait w wc t ws r .WaitSet none
        (Std.Array.make 2#usize [none, none]) d = ok (c₁, b₁) ∧
      waits.join_source w c₁ t b₁ r 0#usize = ok (c₂, t, putBack t, b₂) ∧
      waits.join_source w c₂ t b₂ r 1#usize = ok (c₃, t, putBack t, b₃) ∧
      waits.join_source w c₃ t b₃ r 2#usize = ok (c₄, t, putBack t, b₄) ∧
      waits.join_source w c₄ t b₄ r 3#usize = ok (c₅, t, putBack t, b₅) := by
  have join {c : waits.WaitCopies} (h : WaitsShaped c) (b : objects.WriteSet) {p : Usize}
      (hp : p < 4#usize) :
      ∃ c' b', waits.join_source w c t b r p = ok (c', t, putBack t, b') ∧ WaitsShaped c' := by
    rw [join_source_eq hU h, ite_eq_left (.inl hp)]
    cases (viewOf w c).queueAt r p.val with
    | none => exact ⟨_, _, rfl, h⟩
    | some q => exact ⟨_, _, rfl, (shaped_stable w q).join h _ _⟩
  obtain ⟨g, hs, -⟩ := spec_iff.1 (U64.add_spec
    (x := ((viewOf w wc).waitOf r).generation) (y := 1#u64) (by scalar_tac))
  have h₁ := (shaped_stable w .Deadlines).start h (begunOf r .WaitSet none
    (Std.Array.make 2#usize [none, none]) g d) ((viewOf w wc).placeFor d)
  obtain ⟨c₂, b₂, e₂, h₂⟩ := join h₁ (((tableKeys ((viewOf w wc).placeFor d) r.slot).val).foldl
    (stageOne t) ws) (p := 0#usize) (by decide)
  obtain ⟨c₃, b₃, e₃, h₃⟩ := join h₂ b₂ (p := 1#usize) (by decide)
  obtain ⟨c₄, b₄, e₄, h₄⟩ := join h₃ b₃ (p := 2#usize) (by decide)
  obtain ⟨c₅, b₅, e₅, -⟩ := join h₄ b₄ (p := 3#usize) (by decide)
  exact ⟨_, _, c₂, b₂, c₃, b₃, c₄, b₄, c₅, b₅, (start_wait_eq hU h ..).trans
    ((congrArg (Aeneas.Std.bind · _) hs).trans (bind_ok _ _)), e₂, e₃, e₄, e₅⟩

/-- `wait_set_wait` on every path: a wait set without a registration, a deadline that has passed
and the last generation write nothing; a report that is not empty frees the removed positions; and
otherwise the wait begins and the thread joins the queues of the four positions. -/
theorem wait_set_wait_code_eq (hU : Usize64) (h : WaitsShaped wc) (hC : Caps.Stored T t s.caps)
    (c : waits.Party) (d : U64) (q : Std.Array Bool 4#usize) (n : U64) :
    let found := checkedIn (viewOf w wc) s c q
    waits.wait_set_wait w wc T t ws c d q n = (do
      if ((List.range 4).any fun j => ((viewOf w wc).held c.thread j).isSome) = false then
        ok (.Err .EmptyWaitSet, wc, t, putBack t, ws)
      else if passed (word64 d) (word64 n) = true then
        ok (.Ok (.Results .Timeout), wc, t, putBack t, ws)
      else if (!anyMark found.ready && !anyMark found.removed) = false then
        let (wc', _, _, ws') ← waits.clear_removed w wc t ws c.thread found.removed
        ok (.Ok (.Results (.Success (valuesOf found))), wc', t, putBack t, ws')
      else if (word64 ((viewOf w wc).waitOf c.thread).generation).toNat = GENERATION_LIMIT then
        ok (.Err .GenerationExhausted, wc, t, putBack t, ws)
      else
        let (c₁, b₁) ← waits.start_wait w wc t ws c.thread .WaitSet none
          (Std.Array.make 2#usize [none, none]) d
        let (c₂, _, _, b₂) ← waits.join_source w c₁ t b₁ c.thread 0#usize
        let (c₃, _, _, b₃) ← waits.join_source w c₂ t b₂ c.thread 1#usize
        let (c₄, _, _, b₄) ← waits.join_source w c₃ t b₃ c.thread 2#usize
        let (c₅, _, _, b₅) ← waits.join_source w c₄ t b₄ c.thread 3#usize
        ok (.Ok .Blocked, c₅, t, putBack t, b₅)) := by
  intro found
  have hd : passedIn d n = passed (word64 d) (word64 n) := by
    simp only [passedIn, passed, bne, word64_beq_zero, word64_toNat, ne_eq, decide_not]
    rfl
  rw [waits.wait_set_wait, check_any_eq h, bind_ok]
  cases (List.range 4).any fun j => ((viewOf w wc).held c.thread j).isSome with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, branch_err, from_residual_err, bind_ok]
    rfl
  | true =>
  simp only [↓reduceIte, branch_ok, bind_ok, passed_eq, hd, Bool.true_eq_false]
  cases passed (word64 d) (word64 n) with
  | true => rfl
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte, check_sources_eq hU h hC, bind_ok, uncurry_apply_pair,
    is_empty_eq, show checkedIn (viewOf w wc) s c q = found from rfl]
  cases !anyMark found.ready && !anyMark found.removed with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, clear_removed_eq hU h, bind_ok, values_of_eq]
    cases anyMark found.removed <;> rfl
  | true =>
  simp only [↓reduceIte, wait_of_eq h, bind_ok, check_generation_eq, word64_toNat,
    Bool.true_eq_false]
  by_cases hg : ((viewOf w wc).waitOf c.thread).generation.val = 2 ^ 64 - 1
  · rw [ite_eq_left hg, ite_eq_left (show _ = GENERATION_LIMIT from hg)]
    simp only [branch_err, from_residual_err, bind_ok]
    rfl
  rw [ite_eq_right hg, ite_eq_right (show ¬_ = GENERATION_LIMIT from hg)]
  obtain ⟨c₁, b₁, c₂, b₂, c₃, b₃, c₄, b₄, c₅, b₅, e₁, e₂, e₃, e₄, e₅⟩ :=
    blocked_steps hU h t ws c.thread d hg
  simp only [branch_ok, bind_ok, e₁, uncurry_apply_pair, e₂, e₃, e₄, e₅]
  rfl

theorem wait_set_wait_refines : WaitSetWait := by
  intro hU w wc T t ws B s c d q n p keys h hC hp hw hs hN hR
  have hr := present_of_runs hp
  have hS := shows_of_repr h
  have hi : p.thread.slot.toNat = c.thread.slot.val := refOf_slot_toNat c.thread
  have hh : (fun j => (s.registrationAt p.thread.slot.toNat j).isSome) =
      fun j => ((viewOf w wc).held c.thread j).isSome := funext fun j => by
    rw [hi, ← hS.held hr, Option.isSome_map]
  have hg : word64 ((viewOf w wc).waitOf c.thread).generation =
    (s.waitAt c.thread.slot.val).generation := congrArg WaitRecord.generation (hS.waitOf hr)
  obtain ⟨f₁, f₂⟩ := checkedIn_eq hS hw hs.2.2.2.1 hp q
  have he : (s.checkSources p q.val).isEmpty = (!anyMark (checkedIn (viewOf w wc) s c q).ready &&
      !anyMark (checkedIn (viewOf w wc) s c q).removed) := by
    rw [Report.isEmpty, anyMark_eq, anyMark_eq, Bool.not_not, Bool.not_not, f₁, f₂]
  have hE : s.waitSetWait p (word64 d) q.val (word64 n) = _ := waitSetWait_eq
  rw [hh, he, hi, ← hg] at hE
  rw [wait_set_wait_code_eq hU h.shaped hC]
  by_cases h1 : ((List.range 4).any fun j => ((viewOf w wc).held c.thread j).isSome) = false
  · simp only [h1, ↓reduceIte] at hE ⊢
    rw [hE]; exact (spec_ok _).2 ⟨tableKept_refl t, rfl, rfl, rfl⟩
  by_cases h2 : passed (word64 d) (word64 n) = true
  · simp only [h1, h2, Bool.true_eq_false, ↓reduceIte] at hE ⊢
    have hK : keys = [] := congrArg (List.map itemKey)
      (show s.waitSetWaitKeys p (word64 d) q.val (word64 n) = [] by
        rw [State.waitSetWaitKeys, hE]; rfl)
    clear_value keys
    subst hK
    rw [hE]
    exact (spec_ok _).2 ⟨tableKept_refl t, rfl, Wrote.refl h, rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
  by_cases h3 : (!anyMark (checkedIn (viewOf w wc) s c q).ready &&
      !anyMark (checkedIn (viewOf w wc) s c q).removed) = false
  · simp only [h1, h2, h3, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte] at hE ⊢
    have hK : keys = (if (s.checkSources p q.val).removed.isEmpty = true then []
        else [Key.thread c.thread.slot.val]).map itemKey := congrArg (List.map itemKey)
      (show s.waitSetWaitKeys p (word64 d) q.val (word64 n) = _ by
        rw [State.waitSetWaitKeys, hE, ← hi])
    obtain ⟨⟨wc', t', back, ws'⟩, hx, rfl, rfl, hW, hc, hk⟩ :=
      spec_iff.1 (clear_removed_spec hU h hr f₂ hK hR)
    rw [hE, hx, bind_ok]
    refine (spec_ok _).2 ⟨tableKept_refl _, ⟨rfl, ?_⟩, hW, hc, hk⟩
    show [word64 (maskWord _), word64 (maskWord _), 0, 0, 0] = [maskOf _, maskOf _, 0, 0, 0]
    rw [word64_maskWord, word64_maskWord, f₁, f₂]
  by_cases h4 : (word64 ((viewOf w wc).waitOf c.thread).generation).toNat = GENERATION_LIMIT
  · simp only [h1, h2, h3, h4, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte] at hE ⊢
    rw [hE]; exact (spec_ok _).2 ⟨tableKept_refl t, rfl, rfl, rfl⟩
  simp only [h1, h2, h3, h4, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte] at hE ⊢
  have hK : keys = (s.startKeys c.thread.slot.val (word64 d)).map itemKey ++
      ((List.range 4).flatMap (joinKeysAt s c.thread.slot.val)).map itemKey := by
    rw [← List.map_append, ← blockSourcesKeys_eq, ← hi]
    exact congrArg (List.map itemKey) (show s.waitSetWaitKeys p (word64 d) q.val (word64 n) = _ by
      rw [State.waitSetWaitKeys, hE])
  clear_value keys
  subst hK
  obtain ⟨g, hn, hq⟩ := joined_sources (d := word64 d) hw hs hN hp
    (he.trans (Bool.eq_true_of_ne_false h3))
  rw [hi] at g hn hq
  obtain ⟨⟨c₁, b₁⟩, e₁, w₁, n₁⟩ := spec_iff.1 (start_wait_spec hU h hw (holds_iff.1 hs).1 hr
    (hi ▸ hp.2.1) (hg ▸ h4) (k := .WaitSet) rfl nofun (src := none)
    (es := Std.Array.make 2#usize [none, none]) (l := []) rfl (fun _ => rfl) (d := d)
    (Room.mono hR (fun k hk => .inr (List.mem_append_left _ hk)) (Nat.le_refl 0)))
  obtain ⟨B₁, h₁, R₁, x₁⟩ := Wrote.room w₁ h hR fun k hk => hk
  obtain ⟨c₂, b₂, c₃, b₃, c₄, b₄, c₅, b₅, e₂, e₃, e₄, e₅, w₅, n₅⟩ := join_sources_spec hU rfl hr hn
    (fun i hi => (hq i hi).2) h₁ g ((x₁ _).2 (.inr List.mem_cons_self)) R₁
  simp only [e₁, bind_ok, uncurry_apply_pair, e₂, e₃, e₄, e₅]
  rw [hE]
  exact (spec_ok _).2
    ⟨tableKept_refl t, Wrote.trans w₁ w₅ (startWait_core ..).table, n₅.trans n₁⟩

end Krepi.Proofs.Waits.Refinement.EntryLemmas
