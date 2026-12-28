module

public import Krepi.Proofs.Ipc.HomesLemmas
public import Krepi.Proofs.Ipc.CapsKeptLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Capabilities.CapFrameLemmas
import Krepi.Proofs.Ipc.PropStepLemmas
import Krepi.Proofs.Ipc.Refinement.CapsDeliverySpecLemmas

/-!
# IPC: the waits in flight after a step

`Advance own s s' gone` is what a step from `s` to `s'` does to the waits in flight and
to the capabilities: it deletes the entries that `gone` names and no other, no wait in
flight after it has one of them, and each thread slot is idle, holds the wait and the
call that it held, holds the call that a receive took from the queue, or has begun a wait
through capabilities that a lookup found (`Slot`). From it follow the three conjuncts of
`State.Sound` on the waits in flight (`Advance.sound`), and that no thread waits through
the subtree of a marked entry that did not before (`Advance.through`). `Quiet` is the case
of a step that begins no wait and takes no call.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Ipc.InFlightLemmas

open Krepi.Spec.Ipc
open Krepi.Spec.Capabilities (EntryRef)
open Krepi.Spec.Objects (ObjectRef ObjectTable Kind)
open Krepi.Proofs.Capabilities.CapFrameLemmas (resolves resolves_sameSlots)
open Krepi.Proofs.Ipc.CapsKeptLemmas Krepi.Proofs.Ipc.HomesLemmas
open Krepi.Proofs.Ipc.IpcDeliverLemmas (reads_of_threadsKept)

variable {own : Homes} {s t s' : State} {a b : Krepi.Spec.Capabilities.State}
  {gone : EntryRef → Prop} {r e : EntryRef} {x : Nat}

/-! ## One wait -/

/-- The condition of `State.InFlightHeld` on the wait `w` of a thread of the process `o`. -/
def Stands (a : Krepi.Spec.Capabilities.State) (o : Option ObjectRef) (w : WaitRecord) : Prop :=
  isOk (a.objects.resolve w.source .endpoint) = true ∧
    (∀ e ∈ w.entries, a.live e = true ∧
      o.any (fun o => o.slot == e.process && o.generation == e.epoch) = true) ∧
    w.entries.head?.any (fun e => (a.deref? e).any fun y =>
      y.kind == .endpoint && y.object == w.source) = true

theorem isOk_resolves (o : ObjectTable) (r : ObjectRef) (k : Kind) :
    isOk (o.resolve r k) = resolves o r k := by
  unfold isOk resolves; cases o.resolve r k <;> rfl

/-- A wait none of whose entries is deleted still stands on live capabilities. -/
theorem Stands.kept {o : Option ObjectRef} {w : WaitRecord} (h : Stands a o w)
    (hK : CapsKept a b gone) (hn : ∀ e ∈ w.entries, ¬ gone e) : Stands b o w := by
  obtain ⟨h1, h2, h3⟩ := h
  have hL : ∀ e ∈ w.entries, b.live e = true := fun e he => hK.live e (h2 e he).1 (hn e he)
  refine ⟨by rw [isOk_resolves, resolves_sameSlots hK.same, ← isOk_resolves]; exact h1,
    fun e he => ⟨hL e he, (h2 e he).2⟩, ?_⟩
  cases hh : w.entries.head? with
  | none => rw [hh] at h3; cases h3
  | some e =>
    have he := List.mem_of_head? hh
    rw [hh, Option.any_some, any_deref (h2 e he).1] at h3
    obtain ⟨f1, f2, -⟩ := hK.fields e (h2 e he).1 (hL e he)
    rw [Option.any_some, any_deref (hL e he), f1, f2]; exact h3

/-- A wait with an entry in the table of the process of thread slot `g` is that of `g`. -/
theorem wait_unique {w : WaitRecord} {g : Nat} (hd : s.HomesDistinct own)
    (hw : Stands a (own x) w) (he : e ∈ w.entries) (hx : x < s.threadCapacity)
    (hg : g < s.threadCapacity) (ho : (own g).any (·.slot == e.process) = true) : x = g := by
  have h := (hw.2.1 e he).2
  cases h1 : own x with
  | none => rw [h1] at h; cases h
  | some p =>
    cases h2 : own g with
    | none => rw [h2] at ho; cases ho
    | some q =>
      simp only [h1, h2, Option.any_some, Bool.and_eq_true, beq_iff_eq] at h ho
      exact hd x hx g hg (by rw [h1]; simp) (by rw [h1, h2, Option.map_some, Option.map_some,
        h.1, ho])

/-- The descent of a live entry from `r`, read from its path. -/
theorem below_iff : s.Below r e ↔ s.caps.live e = true ∧ r ∈ (s.caps.entryOf e).path :=
  and_congr_right fun h => by rw [any_deref h]; exact List.contains_iff_mem

/-! ## What a step does to a thread slot -/

/-- Thread slot `x` has no wait and no call. -/
def Idle (s : State) (x : Nat) : Prop := (s.waitAt x).kind = .none ∧ (s.replyAt x).call = .none

/-- Thread slot `x` holds in `s'` the wait and the call that it holds in `s`. -/
def Same (s s' : State) (x : Nat) : Prop :=
  (s'.waitAt x).kind = (s.waitAt x).kind ∧ (s'.waitAt x).source = (s.waitAt x).source ∧
    (s'.waitAt x).entries = (s.waitAt x).entries ∧ (s'.replyAt x).call = (s.replyAt x).call ∧
    (s'.replyAt x).transfer = (s.replyAt x).transfer

theorem Same.trans (h : Same s t x) (h' : Same t s' x) : Same s s' x :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, h'.2.2.2.1.trans h.2.2.2.1,
    h'.2.2.2.2.trans h.2.2.2.2⟩

/-- The condition of `State.TransfersListed` on thread slot `x`. -/
def Listed (s : State) (x : Nat) : Prop :=
  (s.replyAt x).transfer.all (fun y => (s.waitAt x).entries.contains y.source &&
    (y.mode != .move || (s.waitAt x).entries.head? != some y.source)) = true

/-- The bound thread of the endpoint of the wait of thread slot `x` is live. -/
def ServerLive (s : State) (x : Nat) : Prop :=
  s.liveThread (s.endpointAt (s.waitAt x).source.slot.toNat).bound = true

/-- What a step leaves in thread slot `x`: nothing in flight; what was there; the queued
call that a receive took, without the source of its transfer; or a new wait, on live
entries that the lookups found below no marked entry. -/
inductive Slot (own : Homes) (s s' : State) (x : Nat) : Prop
  | idle (h : Idle s' x)
  | same (h : Same s s' x)
  | taken (hk : (s.waitAt x).kind = .call) (hs : (s'.waitAt x).source = (s.waitAt x).source)
      (he : (s'.waitAt x).entries = (s.waitAt x).entries.take 1)
      (hd : (s'.replyAt x).call = .delivered) (hv : ServerLive s' x)
  | begun (hs : Stands s.caps (own x) (s'.waitAt x))
      (hu : ∀ e ∈ (s'.waitAt x).entries,
        s.caps.markedAncestor (s.caps.entryOf e).path = false)
      (hl : (s'.replyAt x).call = .queued → Listed s' x)
      (hv : (s'.replyAt x).call = .delivered → ServerLive s' x)

/-- What was in flight and still is, is so in `s` through the same or more entries, unless
the wait is new. -/
theorem Slot.old (h : Slot own s s' x) (hf : s'.InFlight x) :
    (s.InFlight x ∧ (s'.waitAt x).source = (s.waitAt x).source ∧
      (s'.waitAt x).entries.head? = (s.waitAt x).entries.head? ∧
      ∀ e ∈ (s'.waitAt x).entries, e ∈ (s.waitAt x).entries) ∨
    Stands s.caps (own x) (s'.waitAt x) ∧ ∀ e ∈ (s'.waitAt x).entries,
      s.caps.markedAncestor (s.caps.entryOf e).path = false := by
  cases h with
  | idle h => rcases hf with hf | hf <;> rw [h.1] at hf <;> cases hf
  | same h =>
    obtain ⟨h1, h2, h3, -⟩ := h
    rw [State.InFlight, h1] at hf
    rw [h2, h3]; exact .inl ⟨hf, rfl, rfl, fun _ => id⟩
  | taken hk hs he =>
    rw [hs, he]
    exact .inl ⟨.inl hk, rfl, by cases (s.waitAt x).entries <;> rfl, fun _ => List.mem_of_mem_take⟩
  | begun hs hu => exact .inr ⟨hs, hu⟩

/-- Every wait in flight after the step stands on capabilities live before it. -/
theorem Slot.stands (h : Slot own s s' x) (hI : s.InFlightHeld own) (hx : x < s.threadCapacity)
    (hf : s'.InFlight x) : Stands s.caps (own x) (s'.waitAt x) := by
  rcases h.old hf with ⟨h1, h2, h3, h4⟩ | h
  · obtain ⟨i1, i2, i3⟩ := hI x hx h1
    exact ⟨by rw [h2]; exact i1, fun e he => i2 e (h4 e he), by rw [h2, h3]; exact i3⟩
  · exact h.1

/-! ## A step -/

/-- What a step does to the waits in flight and to the capabilities, of which it deletes
those that `gone` names. -/
structure Advance (own : Homes) (s s' : State) (gone : EntryRef → Prop) : Prop where
  good : Good s'.caps
  kept : CapsKept s.caps s'.caps gone
  slots : ∀ x < s.threadCapacity, Slot own s s' x
  free : ∀ x < s.threadCapacity, s'.InFlight x → ∀ e ∈ (s'.waitAt x).entries, ¬ gone e

theorem good_of_sound (hs : s.Sound own) : Good s.caps := ⟨hs.1.2.1, hs.2.1.1, hs.1.2.2.1⟩

/-- A step that deletes only in the table of the thread in slot `g`: the waits of the other
threads have no entry there. -/
theorem Advance.of {g : Nat} (hs : s.Sound own) (hG : Good s'.caps)
    (hK : CapsKept s.caps s'.caps gone) (hS : ∀ x < s.threadCapacity, Slot own s s' x)
    (hg : g < s.threadCapacity) (ho : ∀ e, gone e → (own g).any (·.slot == e.process) = true)
    (hn : s'.InFlight g → ∀ e ∈ (s'.waitAt g).entries, ¬ gone e) : Advance own s s' gone :=
  ⟨hG, hK, hS, fun x hx hf e he hy => by
    obtain rfl := wait_unique hs.2.2.1.1 ((hS x hx).stands hs.2.2.2.1 hx hf) he hx hg (ho e hy)
    exact hn hf e he hy⟩

/-- A step that does not write the capabilities. -/
theorem Advance.of_caps (hs : s.Sound own) (hc : s'.caps = s.caps)
    (hS : ∀ x < s.threadCapacity, Slot own s s' x) : Advance own s s' fun _ => False :=
  ⟨hc ▸ good_of_sound hs, hc ▸ capsKept_refl _, hS, fun _ _ _ _ _ => id⟩

/-- The state after a step is sound, given what the other lemmas say of it. -/
theorem Advance.sound (h : Advance own s s' gone) (hs : s.Sound own)
    (hb : ∀ x < s.threadCapacity, (s.replyAt x).call ≠ .none →
      (s'.endpointAt (s.waitAt x).source.slot.toNat).bound =
        (s.endpointAt (s.waitAt x).source.slot.toNat).bound)
    (hh : s'.WellFormed ∧ HoldsFor own s') (hr : ReceiversLive s')
    (hl : s'.ledger.WellFormed ∧ s'.ledger.Holds ∧ s'.ThreadPoolsAgree) : s'.Sound own := by
  obtain ⟨hcap, -, -, hlive, -⟩ := reads_of_threadsKept (s := s) (s' := s') h.kept.threads
  obtain ⟨hw, h0, h1, h2, h3, h4⟩ := hh
  refine ⟨⟨hw, h.good.1, h.good.2.2, hl.1⟩, ⟨h.good.2.1, hl.2.1, hl.2.2, h0⟩,
    ⟨h1, h2, receiversWaitIn_iff.2 ⟨h3, hr⟩, h4⟩, fun x hx hf => ?_, fun x hx hq => ?_,
    fun x hx hd => ?_⟩ <;> rw [hcap] at hx
  · exact ((h.slots x hx).stands hs.2.2.2.1 hx hf).kept h.kept (h.free x hx hf)
  · cases h.slots x hx with
    | idle h => rw [h.2] at hq; cases hq
    | same h =>
      obtain ⟨-, -, e3, e4, e5⟩ := h
      rw [e4] at hq; rw [e3, e5]; exact hs.2.2.2.2.1 x hx hq
    | taken _ _ _ hd => rw [hd] at hq; cases hq
    | begun _ _ hl => exact hl hq
  · cases h.slots x hx with
    | idle h => rw [h.2] at hd; cases hd
    | same h =>
      obtain ⟨-, e2, -, e4, -⟩ := h
      rw [e4] at hd; rw [hlive, e2, hb x hx (by rw [hd]; simp)]; exact hs.2.2.2.2.2 x hx hd
    | taken _ _ _ _ hv => exact hv
    | begun _ _ _ hv => exact hv hd

/-- No step makes a thread wait through the subtree of a marked entry. -/
theorem Advance.through (h : Advance own s s' gone) (hs : s.Sound own) (hw : s'.WellFormed)
    (hm : s.Marked r) (ht : s'.Through r x) : s.Through r x := by
  obtain ⟨hf, e, he, hy⟩ := ht
  have hx : x < s.threadCapacity := by
    rw [← (reads_of_threadsKept (s := s) (s' := s') h.kept.threads).1, ← hw.2.2.1]
    exact PropStepLemmas.lt_length (.inr (by rcases hf with hf | hf <;> rw [hf] <;> simp))
  have hl := (((h.slots x hx).stands hs.2.2.2.1 hx hf).2.1 e he).1
  obtain ⟨hy, hp⟩ := below_iff.1 hy
  rw [(h.kept.fields e hl hy).2.2] at hp
  rcases (h.slots x hx).old hf with ⟨h1, -, -, h4⟩ | ⟨-, hu⟩
  · exact ⟨h1, e, h4 e he, below_iff.2 ⟨hl, hp⟩⟩
  · have := Refinement.CapsLemmas.unmarked_iff.1 (hu e he) r hp hm.1
    have h := hm.2
    rw [any_deref hm.1, this] at h; cases h

/-! ## A step that begins no wait -/

/-- Every thread slot is idle or holds what it held. -/
def Quiet (s s' : State) : Prop := ∀ x, Idle s' x ∨ Same s s' x

theorem Quiet.slot (h : Quiet s s') (x : Nat) : Slot own s s' x := (h x).elim .idle .same

theorem Quiet.advance (h : Quiet s s') (hs : s.Sound own) (hc : s'.caps = s.caps) :
    Advance own s s' fun _ => False := .of_caps hs hc fun x _ => h.slot x

/-- A quiet step on the same capabilities before another step. -/
theorem Quiet.before (h : Quiet s t) (hc : t.caps = s.caps) (h' : Advance own t s' gone) :
    Advance own s s' gone := by
  have hcap : t.threadCapacity = s.threadCapacity := by
    unfold State.threadCapacity State.table; rw [hc]
  obtain ⟨hG, hK, hS, hF⟩ := h'
  rw [hcap] at hS hF; rw [hc] at hK
  refine ⟨hG, hK, fun x hx => ?_, hF⟩
  cases hS x hx with
  | idle h => exact .idle h
  | same h' =>
    rcases h x with ⟨b1, b2⟩ | h
    · exact .idle ⟨h'.1.trans b1, h'.2.2.2.1.trans b2⟩
    · exact .same (h.trans h')
  | taken hk hs he hd hv =>
    rcases h x with ⟨b1, -⟩ | ⟨b1, b2, b3, -⟩
    · rw [b1] at hk; cases hk
    · exact .taken (b1 ▸ hk) (hs.trans b2) (by rw [he, b3]) hd hv
  | begun hs hu hl hv => rw [hc] at hs hu; exact .begun hs hu hl hv

theorem Quiet.through (h : Quiet s s') (hc : s'.caps = s.caps) (ht : s'.Through r x) :
    s.Through r x := by
  obtain ⟨hf, e, he, hy⟩ := ht
  rw [State.Below, hc] at hy
  rcases h x with ⟨h1, -⟩ | ⟨h1, -, h3, -⟩
  · rcases hf with hf | hf <;> rw [h1] at hf <;> cases hf
  · rw [State.InFlight, h1] at hf
    exact ⟨hf, e, h3 ▸ he, hy⟩

end Krepi.Proofs.Ipc.InFlightLemmas
