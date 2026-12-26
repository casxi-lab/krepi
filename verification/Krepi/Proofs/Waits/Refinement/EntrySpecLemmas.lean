module

public import Krepi.Spec.Waits.Deadline
public import Krepi.Spec.Waits.Release
import Krepi.Proofs.Waits.WaitStateLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Waits: the entries of the specification at a resolved slot

For a thread reference that resolves to slot `i`, each entry of the specification that takes one
as an equation: `begin_eq`, `deliver_eq`, `complete_at`, `sourceReady_eq`, `unpause_eq`,
`cancel_eq`, with the checks as the conditions of an `if`, and `sleep_eq`, which resolves
nothing. A reference that does not resolve gives its error (`begin_refused` and the like). The
keys of the write set of a call that writes are those of slot `i` (`beginKeys_of` and the like).
-/

@[expose] public section

open Krepi.Spec.Objects (ObjectRef)
open Krepi.Spec.Capabilities (EntryRef)
open Krepi.Spec.Waits
open Krepi.Proofs.Waits.WaitStateLemmas (resolveThread_ok)

namespace Krepi.Proofs.Waits.Refinement.SpecLemmas

variable {s s' : State} {t ep : ObjectRef} {i : Nat} {y : WaitsError} {k : IpcWait}
  {e : EntryRef} {x : Option EntryRef} {d now g : UInt64} {o : Outcome} {p : Party}

/-! ## A reference that does not resolve -/

section Refused

variable (hr : s.resolveThread t = .error y)
include hr

theorem begin_refused : s.begin t k ep e x d now = .error y := by unfold State.begin; rw [hr]; rfl

theorem deliver_refused : s.deliver t = .error y := by unfold State.deliver; rw [hr]; rfl

theorem complete_refused : s.complete t g o = .error y := by unfold State.complete; rw [hr]; rfl

theorem sourceReady_refused : s.sourceReady ep t = .error y := by
  unfold State.sourceReady; rw [hr]; rfl

theorem unpause_refused : s.unpause t e = .error y := by unfold State.unpause; rw [hr]; rfl

theorem cancel_refused : s.cancel t = .error y := by unfold State.cancel; rw [hr]; rfl

end Refused

/-! ## A reference that resolves -/

section Resolved

variable (hr : s.resolveThread t = .ok i)
include hr

theorem begin_eq : s.begin t k ep e x d now =
    if (s.waitAt i).kind != .none || (s.waitAt i).pause.isSome || passed d now then
      .error .invalidState
    else if (s.waitAt i).generation.toNat = GENERATION_LIMIT then .error .generationExhausted
    else .ok (s.startWait i k.kind (some ep) (e :: x.toList) d) := by
  unfold State.begin
  rw [hr]
  change (if _ then _ else _) = _
  split
  · rfl
  · by_cases hg : (s.waitAt i).generation.toNat = GENERATION_LIMIT
    · rw [ite_eq_left hg]
      change (if _ then _ else _) = _
      rw [ite_eq_left (beq_iff_eq.2 hg)]; rfl
    · rw [ite_eq_right hg]
      change (if _ then _ else _) = _
      rw [ite_eq_right (mt beq_iff_eq.1 hg)]; rfl

theorem deliver_eq : s.deliver t =
    if (s.waitAt i).kind = .call then
      .ok (s.modifyWait i fun w => { w with entries := w.entries.take 1 })
    else .error .invalidState := by
  unfold State.deliver
  rw [hr]
  change (if _ then _ else _) = _
  by_cases hk : (s.waitAt i).kind = .call
  · rw [ite_eq_left hk, ite_eq_right (by rw [hk]; decide)]; rfl
  · rw [ite_eq_right hk, ite_eq_left (bne_iff_ne.2 hk)]; rfl

/-- `complete_eq` of `WaitResultLemmas` with the number of the slot. -/
theorem complete_at : s.complete t g o = .ok (if s.pending i g = true then
    (s.endWait i (s.resultsOf i o) o.pause (s.removedOf i o), if o.wakes then some t else none)
    else (s, none)) := by
  unfold State.complete
  rw [hr]
  change (if s.pending i g = true then _ else _) = _
  split <;> rfl

theorem sourceReady_eq : s.sourceReady ep t = .ok (match s.waitsOnEndpoint i ep with
    | some p => (s.endWait i (some ⟨.success, .report (s.reportOf i [p] [])⟩) none [], some t)
    | none => (s, none)) := by
  unfold State.sourceReady
  rw [hr]
  dsimp only [bind, Except.bind]
  cases s.waitsOnEndpoint i ep <;> rfl

theorem unpause_eq : s.unpause t e = .ok (if (s.waitAt i).pause = some e then
    (s.modifyWait i ({ · with pause := none }), some t) else (s, none)) := by
  unfold State.unpause
  rw [hr]
  change (if _ then _ else _) = _
  by_cases hp : (s.waitAt i).pause = some e
  · rw [ite_eq_left hp, ite_eq_left (beq_iff_eq.2 hp)]; rfl
  · rw [ite_eq_right hp, ite_eq_right (mt beq_iff_eq.1 hp)]; rfl

theorem cancel_eq : s.cancel t = .ok (match (s.waitAt i).kind with
    | .call | .receive => s
    | .none => if (s.waitAt i).pause.isSome then s.modifyWait i ({ · with pause := none }) else s
    | _ => s.endWait i none none []) := by
  unfold State.cancel
  rw [hr]
  dsimp only [bind, Except.bind]
  cases (s.waitAt i).kind <;> rfl

theorem beginKeys_of (h : s.begin t k ep e x d now = .ok s') :
    s.beginKeys t k ep e x d now = s.startKeys i d := by
  obtain rfl := (resolveThread_ok hr).1
  simp only [State.beginKeys, h]

theorem deliverKeys_of (hk : (s.waitAt i).kind = .call) : s.deliverKeys t = [.thread i] := by
  obtain rfl := (resolveThread_ok hr).1
  simp only [State.deliverKeys, deliver_eq hr, hk, ↓reduceIte]

theorem completeKeys_of (hp : s.pending i g = true) : s.completeKeys t g = s.endKeys i := by
  simp only [State.completeKeys, hr, hp, ↓reduceIte]

theorem sourceReadyKeys_of {p : Nat} (hp : s.waitsOnEndpoint i ep = some p) :
    s.sourceReadyKeys ep t = s.endKeys i := by
  simp only [State.sourceReadyKeys, hr, hp, Option.isSome_some, ↓reduceIte]

theorem unpauseKeys_of (hp : (s.waitAt i).pause = some e) : s.unpauseKeys t e = [.thread i] := by
  obtain rfl := (resolveThread_ok hr).1
  simp only [State.unpauseKeys, unpause_eq hr, hp, ↓reduceIte]

theorem cancelKeys_eq : s.cancelKeys t = match (s.waitAt i).kind with
    | .call | .receive => []
    | .none => if (s.waitAt i).pause.isSome then [.thread i] else []
    | _ => s.endKeys i := by
  simp only [State.cancelKeys, hr]
  cases (s.waitAt i).kind <;> rfl

end Resolved

/-! ## A sleep -/

theorem sleep_eq : s.sleep p d now =
    if d.toNat ≤ now.toNat then .ok (s, .results (.only .success))
    else if (s.waitAt p.thread.slot.toNat).generation.toNat = GENERATION_LIMIT then
      .error .generationExhausted
    else .ok (s.startWait p.thread.slot.toNat .sleep none [] d, .blocked) := by
  unfold State.sleep
  split
  · rfl
  · by_cases hg : (s.waitAt p.thread.slot.toNat).generation.toNat = GENERATION_LIMIT
    · rw [ite_eq_left hg]
      change (if _ then _ else _) = _
      rw [ite_eq_left (beq_iff_eq.2 hg)]; rfl
    · rw [ite_eq_right hg]
      change (if _ then _ else _) = _
      rw [ite_eq_right (mt beq_iff_eq.1 hg)]; rfl

theorem sleepKeys_of (h : s.sleep p d now = .ok (s', .blocked)) :
    s.sleepKeys p d now = s.startKeys p.thread.slot.toNat d := by
  simp only [State.sleepKeys, h]

end Krepi.Proofs.Waits.Refinement.SpecLemmas
