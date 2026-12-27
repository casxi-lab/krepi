module

public import Krepi.Proofs.Waits.Refinement.RecordsLemmas
public import Krepi.Proofs.Waits.Refinement.ShowsEndsLemmas
public import Krepi.Proofs.Waits.Refinement.WroteLemmas
import Krepi.Proofs.Waits.Refinement.ShowsWaitsLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Waits: the end and the beginning of a wait with their keys

`end_wait` and `start_wait` stage the keys of the records that they write and then write them. Each
has three theorems. An equation on every path, the full buffer included (`end_wait_eq`,
`start_wait_eq`). A form for the code alone, for copies beside a buffer with room for the keys
(`end_wait_code`, `start_wait_code`): the keys staged are those of the specification, and the
copies read the view on which the wait has ended or begun. And the refinement, for a represented
state (`end_wait_spec`, `start_wait_spec`): `State.endWait` and `State.startWait`.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Waits
open Krepi.Spec.Objects (WriteSet)
open Krepi.Spec.Waits
open Krepi.Statements Krepi.Statements.Waits
open Krepi.Statements.Waits.Objects (refOf keyOf tableOf WriteSetRepr)
open Krepi.Statements.Waits.Caps (entryRefOf)
open Krepi.Proofs.Objects.Refinement (spec_iff spec_of_eq word64_toNat)
open Krepi.Proofs.Waits.WaitQueueLemmas
open Krepi.Proofs.Waits.Refinement.CodeLemmas Krepi.Proofs.Waits.Refinement.CopiesLemmas
open Krepi.Proofs.Waits.Refinement.ObjectsLemmas Krepi.Proofs.Waits.Refinement.ShowsLemmas
open Krepi.Proofs.Waits.Refinement.ViewLemmas

namespace Krepi.Proofs.Waits.Refinement.EntryLemmas

variable {w : waits.Waits} {wc : waits.WaitCopies} {t : objects.ObjectTable}
  {ws : objects.WriteSet} {B : WriteSet} {s : State} {r : objects.ObjectRef} {x : waits.Wait}

/-! ## Stagings whose results are not read -/

/-- The buffer after the staging of `k`: as it was when it holds the key or is full. -/
def stageOne (t : objects.ObjectTable) (ws : objects.WriteSet) (k : objects.WriteKey) :
    objects.WriteSet :=
  if keyOf k ∈ keysOf ws ∨ 64 ≤ ws.len.val then ws else pushItem t ws k

theorem stage_one (hU : Usize64) (t : objects.ObjectTable) (ws : objects.WriteSet)
    (k : objects.WriteKey) :
    ∃ y, objects.write_set.WriteSet.stage ws t k = ok (y, stageOne t ws k) := by
  rw [stage_eq ws t k hU, stageOne]
  by_cases h₁ : keyOf k ∈ keysOf ws
  · exact ⟨.Ok (), by simp only [h₁, true_or, ↓reduceIte]⟩
  by_cases h₂ : 64 ≤ ws.len.val
  · exact ⟨.Err .WriteSetFull, by simp only [h₁, h₂, or_true, ↓reduceIte]⟩
  · exact ⟨.Ok (), by simp only [h₁, h₂, or_self, ↓reduceIte]⟩

/-- A staging before the rest of the code. -/
theorem stage_bind (hU : Usize64) {α : Type} (f : objects.WriteSet → Result α)
    (ws : objects.WriteSet) (k : objects.WriteKey) :
    (do let (_, ws') ← objects.write_set.WriteSet.stage ws t k; f ws') = f (stageOne t ws k) := by
  obtain ⟨y, hy⟩ := stage_one hU t ws k
  rw [hy, bind_ok, uncurry_apply_pair]

/-- Stagings one after the other are those of the specification. -/
theorem staged_all (hU : Usize64) (ks : List objects.WriteKey) : ∀ {ws : objects.WriteSet}
    {B : WriteSet}, WriteSetRepr ws B →
    Staged ws (ks.foldl (stageOne t) ws) B (tableOf t) (ks.map keyOf) := by
  induction ks with
  | nil => exact staged_refl
  | cons k ks ih =>
    intro ws B hB
    obtain ⟨y, hy⟩ := stage_one hU t ws k
    have h := stage_staged_spec hB (t := t) rfl (key := k) rfl hU
    rw [hy] at h
    have h := (spec_ok _).1 h
    exact staged_trans hB h (ih h.1)

/-! ## The end of a wait -/

/-- `end_wait` on every path: the eleven keys are each staged where the buffer has room, a full
buffer stays as it is, and the wait ends on the copies. -/
theorem end_wait_eq (hU : Usize64) (h : WaitsShaped wc) (x : waits.Wait) (e : waits.Ending) :
    waits.end_wait w wc t ws x e = ok (wokenIn x.thread e, finish (copies w) wc x e,
      ((viewOf w wc).endKeys x).foldl (stageOne t) ws) := by
  have hk := read11 ((viewOf w wc).endKeyArray x) (.Other 0#u64)
  rw [show ((viewOf w wc).endKeyArray x).val = (viewOf w wc).endKeys x from
    Std.Array.make_val ..] at hk
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hk
  rw [waits.end_wait, end_keys_eq h, bind_ok]
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, bind_ok, stage_bind hU, finish_eq h,
    uncurry_apply_pair]
  conv_rhs => rw [← list11 ((viewOf w wc).endKeys_length x) (.Other 0#u64)]
  simp only [List.foldl_cons, List.foldl_nil]

/-- Without a mark no position is freed. -/
private theorem clear_noMarks {σ : Type} (S : Store σ) (c : σ) (r : objects.ObjectRef)
    (ps : List Nat) : clear S c r noMarks ps = c := by
  have hm : ∀ p, marked noMarks p = false
    | 0 | 1 | 2 | 3 | _ + 4 => rfl
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [clear, List.foldl_cons, hm p, ite_eq_right Bool.false_ne_true]
    exact ih

/-- `end_wait` for copies that hold nothing without its key, with room for the keys of a wait that
can leave its queues: the wait set copies and the notification copies change only for a wait on
one of them or an end that removes a position. -/
theorem end_wait_code (hU : Usize64) (h : WaitsShaped wc) (hs : WaitsStaged wc B)
    (hB : WriteSetRepr ws B) (hl : Leaves (viewOf w wc) x)
    (hR : Room B ((viewOf w wc).leaveKeys x) 0) (e : waits.Ending) :
    waits.end_wait w wc t ws x e ⦃ y wc' ws' => y = wokenIn x.thread e ∧
      Staged ws ws' B (tableOf t) ((viewOf w wc).leaveKeys x) ∧
      Beside w (stageEach B (tableOf t) ((viewOf w wc).leaveKeys x)) (wc.changed = true) wc'
        (finish views (viewOf w wc) x e) ∧
      (x.kind ≠ .WaitSet → x.kind ≠ .Notification → e.removed = noMarks →
        wc'.sets = wc.sets ∧ wc'.notifications = wc.notifications) ⦄ := by
  have hw := staged_congr (stageEach_leaveKeys hl.own)
    (staged_all (t := t) hU ((viewOf w wc).endKeys x) hB)
  refine spec_of_eq (end_wait_eq hU h x e) ⟨rfl, hw,
    Beside.finish ⟨.of_staged h hs hB hw, rfl⟩ e hl (staged_held hR), fun hk hn he => ?_⟩
  refine (parts_stable w wc).finish (fun _ _ h => h) ?_ fun c h => ?_
  · rw [(cells_other (V := viewOf w wc) hk fun h => absurd h hn).2]
    exact ⟨rfl, rfl⟩
  · rw [he, clear_noMarks]
    exact h

/-- `end_wait` refines `State.endWait`, for an ending that stands for the results `o`, the pause `p`
and the removed positions `gone`. -/
theorem end_wait_spec (hU : Usize64) (h : StateRepr w wc t ws B s) (hw : s.WellFormed)
    (hs : Settled s) (hn : NoticesCurrent s) {i : Nat} (hk : (s.waitAt i).kind ≠ .none)
    (hx : x = ((viewOf w wc).wait i).wait) {e : waits.Ending} {o : Option Results}
    {p : Option Krepi.Spec.Capabilities.EntryRef} {gone : List Nat} (he : EndsAs e o p gone)
    (hR : Room B ((s.endKeys i).map itemKey) 0) :
    waits.end_wait w wc t ws x e ⦃ y wc' ws' => y = wokenIn x.thread e ∧
      Wrote w wc wc' t ws ws' s (s.endWait i o p gone) ((s.endKeys i).map itemKey) ∧
      OptionRel (Handed s i) wc'.completion o ⦄ := by
  have hS := shows_of_repr h
  have hl := hS.leaves_of hw hs hn hk
  rw [← hS.leaveKeys hw hs hn hk] at hR ⊢
  rw [← hx] at hl hR ⊢
  refine spec_mono (end_wait_code hU h.shaped h.staged h.buffer_eq hl hR e)
    fun ⟨y, wc', ws'⟩ ⟨hy, hw', hb, _⟩ => ⟨hy, ?_, ?_⟩
  · exact wrote_of_shows h (hS.finish hw hs hn hk hx he) hw' hb hR fun _ => Iff.rfl
  · rw [show wc'.completion = doneOf x e from congrArg View.completion hb.view]
    exact hS.handed hk hx he

/-! ## The beginning of a wait -/

/-- `start_wait` on every path: three keys are each staged where the buffer has room, a full buffer
stays as it is, and the wait begins on the copies at the place found before; without a next
generation the sum fails. -/
theorem start_wait_eq (hU : Usize64) (h : WaitsShaped wc) (r : objects.ObjectRef)
    (k : waits.WaitKind) (src : Option objects.ObjectRef)
    (es : Std.Array (Option capabilities.EntryRef) 2#usize) (d : U64) :
    waits.start_wait w wc t ws r k src es d = (do
      let g ← ((viewOf w wc).waitOf r).generation + 1#u64
      ok (start (copies w) wc (begunOf r k src es g d) ((viewOf w wc).placeFor d),
        (tableKeys ((viewOf w wc).placeFor d) r.slot).val.foldl (stageOne t) ws)) := by
  rw [waits.start_wait, place_of_eq h, bind_ok, keys_eq, bind_ok]
  cases (viewOf w wc).placeFor d <;>
    simp only [tableKeys, make_read0, make_read1, make_read2, bind_ok, stage_bind hU,
      waits.records.begun, wait_of_eq h, waits_unlinked_eq, start_eq h, Aeneas.Std.bind_assoc,
      begunOf, Std.Array.make_val, List.foldl_cons, List.foldl_nil]

/-- `start_wait` for copies that hold nothing without its key, with room for the keys and a next
generation: the wait set copies and the notification copies stay. -/
theorem start_wait_code (hU : Usize64) (h : WaitsShaped wc) (hs : WaitsStaged wc B)
    (hB : WriteSetRepr ws B) {d : U64}
    (hg : ((viewOf w wc).waitOf r).generation.val < 2 ^ 64 - 1)
    (hR : Room B ((viewOf w wc).startKeys r.slot d) 0) (k : waits.WaitKind)
    (src : Option objects.ObjectRef) (es : Std.Array (Option capabilities.EntryRef) 2#usize) :
    waits.start_wait w wc t ws r k src es d ⦃ wc' ws' => ∃ g : U64,
      g.val = ((viewOf w wc).waitOf r).generation.val + 1 ∧
      Staged ws ws' B (tableOf t) ((viewOf w wc).startKeys r.slot d) ∧
      Beside w (stageEach B (tableOf t) ((viewOf w wc).startKeys r.slot d)) (wc.changed = true)
        wc' (start views (viewOf w wc) (begunOf r k src es g d) ((viewOf w wc).placeFor d)) ∧
      wc'.sets = wc.sets ∧ wc'.notifications = wc.notifications ⦄ := by
  have hw := staged_congr (stageEach_startKeys (viewOf w wc) r.slot d) (staged_all (t := t) hU _ hB)
  obtain ⟨g, hs', hv⟩ := spec_iff.1 (U64.add_spec
    (x := ((viewOf w wc).waitOf r).generation) (y := 1#u64) (by scalar_tac))
  refine spec_of_eq ((start_wait_eq hU h r k src es d).trans (by rw [hs', bind_ok]))
    ⟨g, hv, hw, ?_, (parts_stable w wc).start ⟨rfl, rfl⟩ _ _⟩
  exact Beside.start (x := begunOf r k src es g d) ⟨.of_staged h hs hB hw, rfl⟩ d (staged_held hR)

/-- `start_wait` refines `State.startWait`, for a present thread that does not wait and whose
generation is not the last. -/
theorem start_wait_spec (hU : Usize64) (h : StateRepr w wc t ws B s) (hw : s.WellFormed)
    (hs : Settled s) {i : Nat} (hr : Present s.table .thread i r)
    (hk : (s.waitAt i).kind = .none) (hg : (s.waitAt i).generation.toNat ≠ GENERATION_LIMIT)
    {k : waits.WaitKind} {k' : WaitKind} (hK : waitKindOf k = k') (hn : k ≠ .None)
    {src : Option objects.ObjectRef} {es : Std.Array (Option capabilities.EntryRef) 2#usize}
    {l : List Krepi.Spec.Capabilities.EntryRef}
    (he : es.val.filterMap (·.map entryRefOf) = l)
    (hp : es.val.getD 0 none = none → es.val.getD 1 none = none) {d : U64}
    (hR : Room B ((s.startKeys i (word64 d)).map itemKey) 0) :
    waits.start_wait w wc t ws r k src es d ⦃ wc' ws' =>
      Wrote w wc wc' t ws ws' s (s.startWait i k' (src.map refOf) l (word64 d))
        ((s.startKeys i (word64 d)).map itemKey) ∧ wc'.completion = wc.completion ⦄ := by
  subst hK he
  obtain rfl := (present_slot hr).symm
  have hS := shows_of_repr h
  have hc := chained_of_settled hw hs
  have hg' : ((viewOf w wc).waitOf r).generation.val < 2 ^ 64 - 1 := by
    have e : word64 ((viewOf w wc).waitOf r).generation = (s.waitAt r.slot.val).generation :=
      congrArg WaitRecord.generation (hS.waitOf hr)
    rw [← e, word64_toNat, GENERATION_LIMIT] at hg
    scalar_tac
  rw [← hS.startKeys hc] at hR ⊢
  refine spec_mono (start_wait_code hU h.shaped h.staged h.buffer_eq hg' hR k src es)
    fun ⟨wc', ws'⟩ ⟨g, hv, hw', hb, _⟩ => ⟨?_, ?_⟩
  · exact wrote_of_shows h (hS.start (x := begunOf r k src es g d) hc hk hr
      (by cases k <;> first | exact absurd rfl hn | nofun) (hS.begun hr hv hn) hp)
      hw' hb hR fun _ => Iff.rfl
  · exact (congrArg View.completion hb.view).trans start_rest.2.2

end Krepi.Proofs.Waits.Refinement.EntryLemmas
