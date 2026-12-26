module

public import Krepi.Proofs.Waits.Refinement.ShowsEndsLemmas
public import Krepi.Proofs.Waits.Refinement.ShowsWritesLemmas
import Krepi.Proofs.Waits.Refinement.NoticesLemmas
import Krepi.Proofs.Waits.WaitEndLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Waits: the end and the beginning of a wait on the view

A wait that ends leaves its queues one after the other as in the specification: the threads of a
queue follow it (`Shows.follows`), and so do the neighbours that the code writes (`Shows.leaves`).
With the freed positions and the last write of the record this is `State.endWait`
(`Shows.finish`), and the completion is that of the thread (`Shows.handed`), when the ending of
the code stands for the results, the pause and the removed positions (`EndsAs`).

A wait that begins has the record of `Shows.begun`. The code looks for its place in the deadline
table before it writes the record, the specification after it; the place is the same, so the
beginning is `State.startWait` (`Shows.start`).
-/

@[expose] public section

open Aeneas Aeneas.Std
open KrepiGen.Waits
open Krepi.Spec.Objects (ObjectTable)
open Krepi.Spec.Capabilities (EntryRef)
open Krepi.Spec.Waits
open Krepi.Statements Krepi.Statements.Waits
open Krepi.Statements.Waits.Objects (refOf)
open Krepi.Statements.Waits.Caps (entryRefOf)
open Krepi.Proofs.Waits.WaitStateLemmas Krepi.Proofs.Waits.WaitCoreLemmas
open Krepi.Proofs.Waits.WaitQueueLemmas Krepi.Proofs.Waits.WaitBeginLemmas
open Krepi.Proofs.Waits.WaitEndLemmas (leaveQueues_effect)
open Krepi.Proofs.Waits.Refinement.SpecLemmas Krepi.Proofs.Waits.Refinement.ViewLemmas

namespace Krepi.Proofs.Waits.Refinement.ShowsLemmas

namespace Shows

variable {a : ObjectTable} {V₀ V : View} {s : State} {t i : Nat} {r : objects.ObjectRef}
  {q : waits.Queue} {x : waits.Wait}

/-! ## The threads of a queue -/

/-- The threads of a queue follow it. -/
theorem follows (h : Shows a V₀ V s) (hc : Chained s) {q : Queue}
    (hn : q ≠ .deadlines → NoticesCurrent s) (ht : i ∈ s.queue q) : Follows a s q i :=
  h.table ▸ follows_of_queue hc hn (hc.member q i ht)

/-! ## The end of a wait -/

/-- A thread leaves queues that it is in, one after the other. -/
theorem leaves {t : U32} : ∀ (qs : List waits.Queue) {V : View} {s : State}, Shows a V₀ V s →
    Chained s → NoticesCurrent s → (qs.map queueOf).Nodup →
    (∀ q ∈ qs, Known a q ∧ t.val ∈ s.queue (queueOf q)) →
    Shows a V₀ (qs.foldl (fun V q => leave views V q t) V)
      ((qs.map queueOf).foldl (fun s q => s.unlink q t.val) s)
  | [], _, _, h, _, _, _, _ => h
  | q :: qs, V, s, h, hc, hn, hd, hm => by
    obtain ⟨hq, ht⟩ := hm q List.mem_cons_self
    have step := (hc.unlink ht).1
    have hd' := List.nodup_cons.1 hd
    have hf := h.follows hc (fun _ => hn) ht
    refine leaves qs (h.leave hq hf fun j hj => h.follows hc (fun _ => hn) (mem_of_link hc ht ?_))
      step.chained (NoticesLemmas.noticesCurrent_core step.core hn) hd'.2 fun q' hq' => ?_
    · rw [← h.links hq hf]
      exact hj.imp (congrArg fun n : Option U32 => n.map (·.val))
        (congrArg fun n : Option U32 => n.map (·.val))
    obtain ⟨h₁, h₂⟩ := hm q' (List.mem_cons_of_mem _ hq')
    refine ⟨h₁, ?_⟩
    rw [step.others _ fun e => hd'.1 (e ▸ List.mem_map_of_mem hq')]
    exact h₂

section End

variable {e : waits.Ending} {o : Option Results} {p : Option EntryRef} {gone : List Nat}

/-- The end of a wait on the view is that of the state. -/
protected theorem finish (h : Shows a V₀ V s) (hw : s.WellFormed) (hs : Settled s)
    (hn : NoticesCurrent s) (hk : (s.waitAt t).kind ≠ .none) (hx : x = (V.wait t).wait)
    (he : EndsAs e o p gone) : Shows a V₀ (finish views V x e) (s.endWait t o p gone) := by
  obtain ⟨hq, hK⟩ := h.queuesOf hs hn hk
  have hp := (h.waiting hk).1
  rw [← hx] at hq hK hp
  obtain rfl := (present_slot hp).symm
  have h₁ : Shows a V₀ (leaveQueues views V x) (s.leaveQueues x.thread.slot.val) := by
    rw [leaveQueues_views, State.leaveQueues, ← hq]
    exact h.leaves _ (chained_of_settled hw hs) hn (hq ▸ nodup_of_settled hw hs _) fun q hm =>
      ⟨hK q hm, mem_queue_of_settled hw hs (hq ▸ List.mem_map_of_mem hm)⟩
  have h₂ := h₁.clear hp he.removed
  have hw₂ := ((clearPositions_reads (t := x.thread.slot.val) gone
    (s.leaveQueues x.thread.slot.val) rfl).2 x.thread.slot.val).2.1
  have hk₂ := (leaveQueues_effect (t := x.thread.slot.val) hw hs).1.kind x.thread.slot.val
  obtain ⟨hx', hv, hp'⟩ := h₂.waiting (t := x.thread.slot.val) (by rw [hw₂, hk₂]; exact hk)
  have h₃ := h₂.putThread (t := x.thread.slot) (f := fun y => { y with
    wait := { y.wait with kind := .none, pause := p }
    results := s.writeResults x.thread.slot.val o })
    (x := let y := (clear views (leaveQueues views V x) x.thread e.removed
        (List.range 4)).wait x.thread.slot.val
      { y with wait := { y.wait with kind := .None, pause := e.pause } })
    hx' ((congrArg (fun w : WaitRecord => { w with
      kind := .none, pause := e.pause.map entryRefOf }) hv).trans (by rw [he.pause]; rfl)) rfl hp'
  exact { h₃ with }

/-- The completion that the end of a wait leaves is that of its thread. -/
theorem handed (h : Shows a V₀ V s) (hk : (s.waitAt t).kind ≠ .none) (hx : x = (V.wait t).wait)
    (he : EndsAs e o p gone) : OptionRel (Handed s t) (doneOf x e) o := by
  obtain ⟨hp, hv, -⟩ := h.waiting hk
  rw [← hx] at hp
  have hr : refOf x.thread = s.threadRef t := by rw [hp.1, ← h.table]; rfl
  have hf : formOf x.form = (s.waitAt t).form := hx ▸ congrArg WaitRecord.form hv
  have ho := he.outcome
  unfold doneOf
  cases h₁ : e.outcome <;> cases o <;> rw [h₁] at ho
  · trivial
  · exact ho
  · exact ho
  · exact ⟨hr, hf, ho⟩

end End

/-! ## The beginning of a wait -/

/-- The record of a new wait is that of the specification, over the wait that the code reads. -/
theorem begun (h : Shows a V₀ V s) (hr : Present a .thread t r) {k : waits.WaitKind}
    {src : Option objects.ObjectRef} {es : Std.Array (Option capabilities.EntryRef) 2#usize}
    {g d : U64} (hg : g.val = (V.waitOf r).generation.val + 1) (hk : k ≠ .None) :
    waitVal ⟨⟨r, k, src, es, g, d, .Six, none, UNLINKED, UNLINKED⟩, UNLINKED⟩ =
      started (s.waitAt t) (waitKindOf k) (src.map refOf)
        (es.val.filterMap (·.map entryRefOf)) (word64 d) := by
  have e : word64 g = (s.waitAt t).generation + 1 := by
    rw [← show word64 (V.waitOf r).generation = (s.waitAt t).generation from
      congrArg WaitRecord.generation (h.waitOf hr), word64, hg, UInt64.ofNat_add]
    rfl
  have hf : formOf .Six = (waitKindOf k).form := by
    cases k <;> first | rfl | exact absurd rfl hk
  exact congrArg₂ (fun g f => WaitRecord.mk (waitKindOf k) (src.map refOf)
    (es.val.filterMap (·.map entryRefOf)) g (word64 d) f none .none .none .none) e hf

/-- The beginning of a wait on the view, at the place found before its record is written, is that
of the state. -/
protected theorem start (h : Shows a V₀ V s) (hc : Chained s) (hi : (s.waitAt t).kind = .none)
    (hx : Present a .thread t x.thread) {k : WaitKind} {src : Option Krepi.Spec.Objects.ObjectRef}
    {es : List EntryRef} (hk : k ≠ .none)
    (hv : waitVal ⟨x, UNLINKED⟩ = started (s.waitAt t) k src es (word64 x.deadline))
    (hp : Packed x) :
    Shows a V₀ (start views V x (V.placeFor x.deadline))
      (s.startWait t k src es (word64 x.deadline)) := by
  obtain rfl := (present_slot hx).symm
  have hU : Shows a V₀ _ (opened s x.thread.slot.val k src es (word64 x.deadline)) :=
    h.putRecord (x := ⟨x, UNLINKED⟩) hx hv hp
  have hl := h.placeFor hc x.deadline
  rw [start_views]
  show Shows a V₀ _ ((opened s _ k src es (word64 x.deadline)).joinDeadlines _ _)
  cases he : V.placeFor x.deadline with
  | none =>
    rw [he] at hl
    have hd : word64 x.deadline = 0 := Decidable.byContradiction fun hd => by
      rw [ite_eq_right hd] at hl; exact nomatch hl
    rw [State.joinDeadlines, ite_eq_left (beq_iff_eq.2 hd)]
    exact hU
  | some l =>
    rw [he] at hl
    have hd : word64 x.deadline ≠ 0 := fun hd => by
      rw [ite_eq_left hd] at hl; exact nomatch hl
    rw [ite_eq_right hd] at hl
    have hl := Option.some.inj hl
    obtain ⟨e₁, e₂⟩ := table_opened (k := k) (src := src) (es := es) (d := word64 x.deadline) hc hi
      (word64 x.deadline)
    rw [State.joinDeadlines, ite_eq_right fun e => hd (beq_iff_eq.1 e), e₁]
    rw [← e₂] at hl
    refine hU.join (q := .Deadlines) trivial hl ⟨?_, nofun⟩ fun j hj => ⟨?_, nofun⟩
    · rw [waitAt_opened_self (h.threads_len ▸ present_lt hx)]; exact hk
    · have hm : ∀ {y}, s.placeOf (word64 x.deadline) = some y → y ∈ s.queue .deadlines :=
        fun hy => (List.mem_filter.1 (List.mem_of_getLast? hy)).1
      have hj' : j.val ∈ s.queue .deadlines := by
        have hv {n : Option U32} (hj : n = some j) : n.map (·.val) = some j.val := by rw [hj]; rfl
        rcases hj with hj | hj
        · exact hm ((congrArg Links.prev hl).symm.trans (hv hj))
        · exact mem_of_follower hc (fun _ => hm)
            (e₂.symm.trans ((congrArg Links.next hl).symm.trans (hv hj)))
      have hkj := (h.follows hc (fun e => absurd rfl e) hj').1
      rw [waitAt_opened_ne fun e : j.val = x.thread.slot.val => hkj (e ▸ hi)]
      exact hkj

end Shows

end Krepi.Proofs.Waits.Refinement.ShowsLemmas
