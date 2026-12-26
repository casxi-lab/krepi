module

public import Krepi.Proofs.Waits.Refinement.QueuesLemmas
public import Krepi.Proofs.Waits.Refinement.EndingLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Waits: the wait records, how a wait begins and how it ends

Each function of the code on the wait records as one equation `f a = ok v`: the tests and the
values without a premise, and those that read or write the records over the view `viewOf w wc` and
the store `copies w`, for copies of the right shape, whether or not a write finds a place among
the copies. A position is below 4, and a wait begins at a generation that is not the last. The two
loops have equations from any position on (`first_within_loop_eq`, `leave_sources_loop_eq`). The
write of a completion into a context is not here, and `refused` and `found` are beside `source_of`,
which uses them.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open KrepiGen.Waits
open Krepi.Spec.Capabilities (EntryRef)
open Krepi.Statements.Waits
open Krepi.Statements.Waits.Caps (entryRefOf)
open Krepi.Proofs.Objects.Refinement (spec_iff word32_inj word64_inj)
open Krepi.Proofs.Waits.Refinement.ObjectsLemmas
open Krepi.Proofs.Waits.Refinement.CopiesLemmas
open Krepi.Proofs.Waits.Refinement.ViewLemmas

namespace Krepi.Proofs.Waits.Refinement.CodeLemmas

/-! ## Constants -/

theorem add_usize {i j k : Usize} (h : i.val + j.val = k.val) : i + j = ok k := by
  obtain ⟨m, hm, hv⟩ := spec_iff.1 (Usize.add_spec (x := i) (y := j) (by scalar_tac))
  exact hm.trans (congrArg ok (UScalar.eq_of_val_eq (hv.trans h)))

theorem waits_entries_eq : waits.ENTRIES = 2#usize := by unfold waits.ENTRIES; rfl

theorem waits_scanned_eq : waits.SCANNED = ok 6#usize := by
  unfold waits.SCANNED
  rw [waits_entries_eq, waits_sources_eq]
  exact add_usize rfl

/-! ## Values -/

/-- Whether a kind is that of a wait. -/
def isWait : waits.WaitKind → Bool
  | .None => false
  | .Notification | .Call | .Receive | .WaitSet | .Sleep => true

/-- Whether the deadline `d` has passed at the time `n`; 0 is no deadline. -/
def passedIn (d n : U64) : Bool := decide (d ≠ 0#u64) && decide (d ≤ n)

/-- The error of the waits for a reference that does not resolve. -/
def refusal : objects.ObjectError → waits.WaitsError
  | .WrongPool => .WrongPool
  | _ => .StaleReference

/-- Whether a lookup is refused for the type of the object. -/
def wrongType : core.result.Result capabilities.Found capabilities.CapabilityError → Bool
  | .Err .WrongType => true
  | _ => false

/-- The first of the six entries `es` with a mark, none also where its place is free. -/
def firstWithin (es : Std.Array (Option capabilities.EntryRef) 6#usize)
    (ws : Std.Array Bool 6#usize) : Option capabilities.EntryRef :=
  ((List.range 6).find? (marked ws)).bind fun p => es.val.getD p none

/-- Why a thread with the wait `x` cannot begin a wait with the deadline `d` at the time `n`. -/
def startError (x : waits.Wait) (d n : U64) : Option waits.WaitsError :=
  if isWait x.kind || x.pause.isSome || passedIn d n then some .InvalidState
  else if x.generation.val = 2 ^ 64 - 1 then some .GenerationExhausted
  else none

/-- A check that passes or gives its error. -/
def okUnless : Option waits.WaitsError → core.result.Result Unit waits.WaitsError
  | none => .Ok ()
  | some e => .Err e

/-- The wait of the thread `r` that begins at the generation `g` with the deadline `d`: the form of
six registers, no pause and no links. -/
def begunOf (r : objects.ObjectRef) (k : waits.WaitKind) (s : Option objects.ObjectRef)
    (es : Std.Array (Option capabilities.EntryRef) 2#usize) (g d : U64) : waits.Wait :=
  ⟨r, k, s, es, g, d, .Six, none, UNLINKED, UNLINKED⟩

section Values

theorem is_wait_eq (k : waits.WaitKind) : waits.records.is_wait k = ok (isWait k) := by
  cases k <;> rfl

theorem kind_of_eq (k : waits.IpcWait) : waits.records.kind_of k = ok (ipcKindOf k) := by
  cases k <;> rfl

theorem is_paused_eq (p : Option capabilities.EntryRef) :
    waits.records.is_paused p = ok p.isSome := by cases p <;> rfl

theorem passed_eq (d n : U64) : waits.records.passed d n = ok (passedIn d n) := by
  by_cases hd : d = 0#u64 <;>
    simp only [waits.records.passed, passedIn, hd, bne_iff_ne, ne_eq, not_true_eq_false,
      not_false_eq_true, ↓reduceIte, decide_true, decide_false, Bool.true_and, Bool.false_and]

/-- `resolution`: what a refused reference means for the caller. -/
theorem resolution_eq (y : core.result.Result objects.Slot objects.ObjectError) :
    waits.records.resolution y = ok (mapResult (fun _ => ()) refusal y) := by
  cases y with
  | Ok _ => rfl
  | Err e => cases e <;> rfl

theorem is_wrong_type_eq
    (y : core.result.Result capabilities.Found capabilities.CapabilityError) :
    waits.records.is_wrong_type y = ok (wrongType y) := by
  cases y with
  | Ok _ => rfl
  | Err e => cases e <;> rfl

theorem same_entry_eq (a b : capabilities.EntryRef) :
    waits.records.same_entry a b = ok (decide (entryRefOf a = entryRefOf b)) := by
  simp only [waits.records.same_entry, ite_ok_false, entryRefOf, EntryRef.mk.injEq, word32_inj,
    word64_inj, word16_inj, Bool.decide_and]

theorem is_paused_by_eq (p : Option capabilities.EntryRef) (e : capabilities.EntryRef) :
    waits.records.is_paused_by p e =
      ok (p.any fun p' => decide (entryRefOf p' = entryRefOf e)) := by
  cases p with
  | none => rfl
  | some p => exact same_entry_eq p e

variable (x : waits.Wait)

theorem check_call_eq : waits.records.check_call x =
    ok (match x.kind with | .Call => .Ok () | _ => .Err .InvalidState) := by
  unfold waits.records.check_call
  cases x.kind <;> rfl

theorem check_generation_eq : waits.records.check_generation x =
    ok (if x.generation.val = 2 ^ 64 - 1 then .Err .GenerationExhausted else .Ok ()) := by
  have hm : x.generation = core.num.U64.MAX ↔ x.generation.val = 2 ^ 64 - 1 :=
    ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq h⟩
  rw [waits.records.check_generation]
  by_cases hg : x.generation = core.num.U64.MAX
  · rw [ite_eq_left hg, ite_eq_left (hm.1 hg)]
  · rw [ite_eq_right hg, ite_eq_right fun h => hg (hm.2 h)]

/-- `check_start`: a thread that waits, one that is paused and a deadline that has passed are
refused before the generation is. -/
theorem check_start_eq (d n : U64) :
    waits.records.check_start x d n = ok (okUnless (startError x d n)) := by
  rw [waits.records.check_start, is_wait_eq, bind_ok, is_paused_eq, bind_ok, passed_eq, bind_ok,
    check_generation_eq, startError]
  cases isWait x.kind <;> cases x.pause.isSome <;> cases passedIn d n <;>
    first
    | rfl
    | exact congrArg ok
        (apply_ite okUnless (x.generation.val = 2 ^ 64 - 1) (some .GenerationExhausted) none).symm

theorem is_pending_eq (g : U64) :
    waits.records.is_pending x g = ok (isWait x.kind && decide (x.generation = g)) := by
  rw [waits.records.is_pending, is_wait_eq, bind_ok]
  cases isWait x.kind <;> rfl

theorem completion_of_eq (e : waits.Ending) :
    waits.records.completion_of x e = ok (doneOf x e) := by
  unfold waits.records.completion_of doneOf
  cases e.outcome <;> rfl

theorem woken_eq (r : objects.ObjectRef) (e : waits.Ending) :
    waits.records.woken r e = ok (wokenIn r e) := by
  obtain ⟨o, p, _⟩ := e
  cases o <;> cases p <;> rfl

end Values

/-! ## The entries of a wait within a revocation -/

section Within

variable (es : Std.Array (Option capabilities.EntryRef) 6#usize) (ws : Std.Array Bool 6#usize)

/-- The search of `first_within` from the entry `i` on. -/
theorem first_within_loop_eq (i : Usize) : waits.records.first_within_loop es ws i =
    ok (((List.range' i.val (6 - i.val)).find? (marked ws)).bind fun p => es.val.getD p none) := by
  rw [waits.records.first_within_loop, ← findSome_bind]
  refine loop_first (n := 6) (by decide) _ _ (fun j => ?_) i
  unfold waits.records.first_within_loop.body
  rw [waits_scanned_eq, bind_ok]
  by_cases hj : j.val < 6
  · have hl : j < 6#usize := hj
    have hm : Array.index_usize ws j = ok (marked ws j.val) := read_getD ws hl false
    simp only [hl, hj, ↓reduceIte, hm, read_getD es hl none, bind_ok,
      next_eq (show j.val < 256 by omega)]
    cases marked ws j.val <;> rfl
  · have hl : ¬j < 6#usize := hj
    simp only [hl, hj, ↓reduceIte]

theorem first_within_eq : waits.records.first_within es ws = ok (firstWithin es ws) :=
  first_within_loop_eq es ws 0#usize

/-- `revocation`: the first entry within it, and the marks of the four positions. -/
theorem revocation_eq (x : waits.Wait) : waits.records.revocation x es ws =
    ok ((firstWithin es ws).map fun e => ⟨x.generation, e,
      Std.Array.make 4#usize [marked ws 2, marked ws 3, marked ws 4, marked ws 5]⟩) := by
  rw [waits.records.revocation, first_within_eq, bind_ok]
  cases firstWithin es ws with
  | none => rfl
  | some e =>
    simp only [waits_entries_eq, add_usize (i := 2#usize) (j := 1#usize) (k := 3#usize) rfl,
      add_usize (i := 2#usize) (j := 2#usize) (k := 4#usize) rfl,
      add_usize (i := 2#usize) (j := 3#usize) (k := 5#usize) rfl, bind_ok,
      read_at ws (i := 2#usize) rfl (by decide) false,
      read_at ws (i := 3#usize) rfl (by decide) false,
      read_at ws (i := 4#usize) rfl (by decide) false,
      read_at ws (i := 5#usize) rfl (by decide) false]
    rfl

end Within

/-! ## The beginning of a wait, and what its record says of its end -/

section Reads

variable {w : waits.Waits} {wc : waits.WaitCopies} (h : WaitsShaped wc)
include h

/-- `begun`, for a generation below the last one: that of the last is refused before. -/
theorem begun_eq (r : objects.ObjectRef) (k : waits.WaitKind) (s : Option objects.ObjectRef)
    (es : Std.Array (Option capabilities.EntryRef) 2#usize) (d : U64)
    (hg : ((viewOf w wc).waitOf r).generation.val < 2 ^ 64 - 1) :
    waits.records.begun w wc r k s es d = ok (begunOf r k s es
      (scalarOf .U64 (((viewOf w wc).waitOf r).generation.val + 1)) d) := by
  rw [waits.records.begun, wait_of_eq h, bind_ok, waits_unlinked_eq]
  generalize ((viewOf w wc).waitOf r).generation = g at hg
  obtain ⟨m, hm, hv⟩ := spec_iff.1 (U64.add_spec (x := g) (y := 1#u64) (by scalar_tac))
  rw [hm, bind_ok, eq_scalarOf (show m.val = g.val + 1 from hv)]
  rfl

theorem reported_eq (r : objects.ObjectRef) (ready removed : Std.Array Bool 4#usize) :
    waits.records.reported w wc r ready removed =
      ok (reportedEnd (viewOf w wc) r ready removed) := by
  rw [waits.records.reported, report_of_eq h, bind_ok, values_of_eq, bind_ok]
  rfl

theorem ending_eq (x : waits.Wait) (o : waits.Outcome) :
    waits.records.ending w wc x o = ok (endingOf (viewOf w wc) x o) := by
  unfold waits.records.ending endingOf
  rw [waits_no_position_eq]
  cases o with
  | Success | Timeout | PeerClosed | Refused | Cancelled => rfl
  | Revoked e p =>
    cases x.kind with
    | None | Notification | Call | Receive | Sleep => rfl
    | WaitSet => simp only [reported_eq h, bind_ok]; rfl

/-- `released`: the end of a wait whose source has gone, at a position of its wait set or not. -/
theorem released_eq (x : waits.Wait) (n : Option Usize) (hn : ∀ p, n = some p → p < 4#usize) :
    waits.records.released w wc x n = ok (match (generalizing := false) n with
      | none => endingOf (viewOf w wc) x .PeerClosed
      | some p => reportedEnd (viewOf w wc) x.thread noMarks (oneMark p.val)) := by
  cases n with
  | none =>
    rw [waits.records.released]
    exact ending_eq h x .PeerClosed
  | some p =>
    rw [waits.records.released, single_eq (hn p rfl), bind_ok, waits_no_position_eq]
    exact reported_eq h _ _ _

/-! ### Keys -/

theorem source_keys_eq (r : objects.ObjectRef) {p : Usize} (hp : p < 4#usize) :
    waits.records.source_keys w wc r p =
      ok ((viewOf w wc).cellKeys r.slot ((viewOf w wc).queueAt r p.val)) := by
  rw [waits.records.source_keys, slot_key_eq, bind_ok, queue_at_eq h r hp, bind_ok]
  cases (viewOf w wc).queueAt r p.val with
  | none => rfl
  | some q => exact leave_keys_eq h q r.slot

/-- `end_keys`: the eleven keys of the end of a wait. -/
theorem end_keys_eq (x : waits.Wait) :
    waits.records.end_keys w wc x = ok ((viewOf w wc).endKeyArray x) := by
  obtain ⟨own, ho⟩ : ∃ k, k = objects.WriteKey.Slot .Thread x.thread.slot := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = tableKeys (if x.deadline = 0#u64 then none else some x.deadlines)
      x.thread.slot := ⟨_, rfl⟩
  have h0 : ∀ a : Std.Array objects.WriteKey 2#usize,
      Array.index_usize a 0#usize = ok (a.val.getD 0 own) := fun a => read_at a rfl (by decide) _
  have h1 : ∀ a : Std.Array objects.WriteKey 2#usize,
      Array.index_usize a 1#usize = ok (a.val.getD 1 own) := fun a => read_at a rfl (by decide) _
  have h2 : ∀ a : Std.Array objects.WriteKey 2#usize, ∃ y z, a.val = [y, z] := fun a =>
    match a.val, a.property with | [y, z], _ => ⟨y, z, rfl⟩
  have hl : ∀ j : Usize, j.val < 4 → j < 4#usize := fun _ h => h
  -- the array of the code for the four places of the queues
  have hc : ∀ c0 c1 c2 c3, (viewOf w wc).sourceCells x = [c0, c1, c2, c3] →
      let k := (viewOf w wc).cellKeys x.thread.slot
      ok (Std.Array.make 11#usize [own, (k c0).val.getD 0 own, (k c0).val.getD 1 own,
        (k c1).val.getD 0 own, (k c1).val.getD 1 own, (k c2).val.getD 0 own,
        (k c2).val.getD 1 own, (k c3).val.getD 0 own, (k c3).val.getD 1 own,
        t.val.getD 1 own, t.val.getD 2 own]) = ok ((viewOf w wc).endKeyArray x) := by
    intro c0 c1 c2 c3 hs k
    refine congrArg ok ((Array.eq_iff _ _).2 ?_)
    rw [View.endKeyArray, Std.Array.make_val, Std.Array.make_val, View.endKeys, hs, ho, ht]
    obtain ⟨_, _, e0⟩ := h2 (k c0)
    obtain ⟨_, _, e1⟩ := h2 (k c1)
    obtain ⟨_, _, e2⟩ := h2 (k c2)
    obtain ⟨_, _, e3⟩ := h2 (k c3)
    simp only [List.flatMap_cons, List.flatMap_nil, k, e0, e1, e2, e3]
    split <;> rfl
  simp only [waits.records.end_keys, slot_key_eq, place_in_eq, keys_eq, bind_ok, ← ho, ← ht,
    read_at t (i := 1#usize) rfl (by decide) own, read_at t (i := 2#usize) rfl (by decide) own]
  cases hk : x.kind with
  | None | Call | Receive | Sleep =>
    exact ho ▸ hc none none none none (by simp only [View.sourceCells, hk])
  | WaitSet =>
    simp only [source_keys_eq h _ (hl 0#usize (by decide)),
      source_keys_eq h _ (hl 1#usize (by decide)), source_keys_eq h _ (hl 2#usize (by decide)),
      source_keys_eq h _ (hl 3#usize (by decide)), h0, h1, bind_ok]
    exact hc _ _ _ _ (by simp only [View.sourceCells, hk]; rfl)
  | Notification =>
    cases hs : x.source with
    | none => exact ho ▸ hc none none none none (by simp only [View.sourceCells, hk, hs])
    | some o =>
      simp only [leave_keys_eq h, h0, h1, bind_ok]
      exact ho ▸ hc _ _ none none (by simp only [View.sourceCells, hk, hs])

end Reads

/-! ## Writes -/

section Writes

variable {w : waits.Waits} {wc : waits.WaitCopies} (h : WaitsShaped wc) (x : waits.Wait)
include h

theorem clear_pause_eq : waits.records.clear_pause w wc x =
    ok ((copies w).put wc x.thread.slot
      { (viewOf w wc).wait x.thread.slot.val with wait := { x with pause := none } }) :=
  set_wait_eq h _ _

/-- `drop_transfer`: of the two entries of a call the first stays. -/
theorem drop_transfer_eq : waits.records.drop_transfer w wc x =
    ok ((copies w).put wc x.thread.slot { (viewOf w wc).wait x.thread.slot.val with wait :=
      { x with entries := Std.Array.make 2#usize [x.entries.val.getD 0 none, none] } }) := by
  rw [waits.records.drop_transfer, read_at x.entries (i := 0#usize) rfl (by decide) none, bind_ok]
  exact set_wait_eq h _ _

theorem start_eq (place : Option waits.Links) :
    waits.records.start w wc x place = ok (start (copies w) wc x place) := by
  have hs := shaped_stable w .Deadlines
  rw [waits.records.start, set_wait_eq h, bind_ok, set_queue_eq (hs.put _ _ _ h), bind_ok,
    waits_unlinked_eq]
  cases place with
  | none => rfl
  | some l => exact join_eq (hs.put _ _ _ (hs.put _ _ _ h)) .Deadlines l x.thread.slot

theorem leave_source_eq (r : objects.ObjectRef) {p : Usize} (hp : p < 4#usize) :
    waits.records.leave_source w wc r p = ok (leaveAt (copies w) wc r p.val) := by
  rw [waits.records.leave_source, queue_at_eq h r hp, bind_ok, leaveAt, copies_view]
  cases (viewOf w wc).queueAt r p.val with
  | none => rfl
  | some q => exact leave_eq h q r.slot

/-- The loop of `leave_sources` leaves the queues of the positions from `p` on. -/
theorem leave_sources_loop_eq (r : objects.ObjectRef) (p : Usize) :
    waits.records.leave_sources_loop w wc r p =
      ok (leaveSources (copies w) wc r (List.range' p.val (4 - p.val))) := by
  rw [waits.records.leave_sources_loop, leaveSources]
  refine (loop_each (n := 4) (by decide) (fun (c : waits.WaitCopies) i => (c, i)) WaitsShaped _
    (fun c => c) (fun c i hc hi => ?_) (fun c i _ hi => ?_) h p).1
  · have hl : i < 4#usize := hi
    simp only [waits.records.leave_sources_loop.body, waits_sources_eq, hl, ↓reduceIte,
      leave_source_eq hc r hl, bind_ok, next_eq (show i.val < 256 by omega), true_and]
    exact Stable.leaveAt (shaped_stable w) hc _ _
  · have hl : ¬i < 4#usize := Nat.not_lt.2 hi
    simp only [waits.records.leave_sources_loop.body, waits_sources_eq, hl, ↓reduceIte]

theorem leave_sources_eq (r : objects.ObjectRef) : waits.records.leave_sources w wc r =
    ok (leaveSources (copies w) wc r (List.range 4)) :=
  leave_sources_loop_eq h r 0#usize

/-- `leave_queues`: the queues of the source, then the deadline table. -/
theorem leave_queues_eq :
    waits.records.leave_queues w wc x = ok (leaveQueues (copies w) wc x) := by
  have hd : (if x.deadline != 0#u64 then
      waits.queues.leave w (leaveCells (copies w) wc x) .Deadlines x.thread.slot
      else ok (leaveCells (copies w) wc x)) = ok (leaveQueues (copies w) wc x) := by
    rw [leave_eq (Stable.leaveCells (shaped_stable w) h x), leaveQueues]
    by_cases hz : x.deadline = 0#u64 <;>
      simp only [hz, bne_iff_ne, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte]
  rw [waits.records.leave_queues, ← hd]
  cases hk : x.kind with
  | None | Call | Receive | Sleep =>
    rw [bind_ok, show leaveCells (copies w) wc x = wc by simp only [leaveCells, hk]]
  | WaitSet =>
    rw [leave_sources_eq h, bind_ok, show leaveCells (copies w) wc x =
      leaveSources (copies w) wc x.thread (List.range 4) by simp only [leaveCells, hk]]
  | Notification =>
    cases hs : x.source with
    | none => rw [bind_ok, show leaveCells (copies w) wc x = wc by simp only [leaveCells, hk, hs]]
    | some o =>
      have h1 := (shaped_stable w (.Waiters o)).leave h x.thread.slot
      dsimp only
      rw [leave_eq h, bind_ok, leave_eq h1, bind_ok, show leaveCells (copies w) wc x =
        leave (copies w) (leave (copies w) wc (.Waiters o) x.thread.slot) (.Direct o)
          x.thread.slot by simp only [leaveCells, hk, hs]]

/-- `finish`: the end of a wait, and the thread that it makes ready. -/
theorem finish_eq (e : waits.Ending) :
    waits.records.finish w wc x e = ok (wokenIn x.thread e, finish (copies w) wc x e) := by
  have h1 := Stable.leaveQueues (shaped_stable w) h x
  have h2 := Stable.clear (shaped_stable w) h1 x.thread e.removed (List.range 4)
  rw [waits.records.finish, leave_queues_eq h, bind_ok, clear_eq h1, bind_ok, wait_at_eq h2,
    bind_ok, set_wait_eq h2, bind_ok, completion_of_eq, bind_ok, woken_eq, bind_ok]
  rfl

end Writes

end Krepi.Proofs.Waits.Refinement.CodeLemmas
