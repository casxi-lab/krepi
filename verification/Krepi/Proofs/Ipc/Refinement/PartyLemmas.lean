module

public import Krepi.Proofs.Ipc.Refinement.StandsLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Ipc.IpcStateLemmas

/-!
# IPC: the receiver that a reply record names

The moves of `PartyRepr` and of `PartiesStand`, beside those of the rest of the
relation. Only this module and `stateRepr_iff` read the clause: an entry shows
it at a slot that it writes by `none` (no slots are named), `receives` (a receive
begins) or a lemma named after the move of the slot, and at every slot by
`PartiesStand.of_slots` or `PartiesStand.thread`.
-/

@[expose] public section

open KrepiGen.Ipc
open Krepi.Spec.Ipc
open Krepi.Spec.Objects (ObjectRef)
open Krepi.Spec.Capabilities (EntryRef)
open Krepi.Statements (word32 word64)
open Krepi.Statements.Ipc.Objects (refOf)
open Krepi.Proofs.Ipc.IpcStateLemmas (threadAt_modifyThread threadAt_of_le)

namespace Krepi.Proofs.Ipc.Refinement.RelationLemmas

variable {own : ObjectRef} {x x' : ipc.Reply} {u : ThreadSlot} {s s' : State} {V : View}
  {R R' : Nat → ipc.Reply}

/-! ## One slot -/

namespace PartyRepr

/-- A reply record that names no slots. -/
theorem none (h : u.reply.slots = .none) : PartyRepr own x u := fun v hs => by
  rw [h] at hs; cases hs

/-- A receive that begins, through the entry `e` of the process of the receiver. -/
theorem receives {v : ipc.Receiver} {e : EntryRef} (hx : x.receive = some v)
    (ht : refOf v.party.thread = own) (he : u.wait.entries.head? = some e)
    (h1 : word32 v.party.process.slot = e.process)
    (h2 : word64 v.party.process.generation = e.epoch) : PartyRepr own x u := fun v' _ hv => by
  obtain rfl := Option.some.inj (hx.symm.trans hv)
  exact ⟨ht, e, he, h1, h2⟩

/-- The write of a reply record that keeps the receiver and the slots. -/
theorem setReply (h : PartyRepr own x u) {r : ReplyRecord} (hx : x'.receive = x.receive)
    (hs : r.slots = u.reply.slots) : PartyRepr own x' { u with reply := r } := fun v h1 h2 =>
  h v (hs ▸ h1) (hx ▸ h2)

/-- The end of a wait. -/
theorem ended (h : PartyRepr own x u) (p : Option EntryRef) (a : RunState) (b : Option Results) :
    PartyRepr own x
      { u with
        wait := { u.wait with kind := .none, pause := p, prev := .none, next := .none }
        run := a
        results := b } := h

/-- The delivery of a queued call keeps the first entry. -/
theorem delivered (h : PartyRepr own x u) :
    PartyRepr own x { u with wait := { u.wait with entries := u.wait.entries.take 1 } } :=
  fun v h1 h2 => by
    obtain ⟨ht, e, he, hp⟩ := h v h1 h2
    exact ⟨ht, e, by simpa only [List.head?_take, Nat.one_ne_zero, ↓reduceIte] using he, hp⟩

end PartyRepr

/-! ## Every slot -/

/-- The clause after any writes, by the thread slots after them. -/
theorem PartiesStand.of_slots (h : ThreadsStand V s) (hp : PoolsKept s.table s'.table)
    (hn : s'.threads.length = s.threads.length)
    (hs : ∀ i < s.threadCapacity, PartyRepr (s.threadRef i) (R i) (s'.threadAt i)) :
    PartiesStand R s' := fun i => by
  rw [hp.reads.1]
  by_cases hi : i < s.threadCapacity
  · exact hs i hi
  · rw [threadAt_of_le (by rw [hn, h.len]; exact Nat.le_of_not_lt hi)]
    exact PartyRepr.none rfl

/-- The write of one slot, beside `ThreadsStand.thread`. -/
theorem PartiesStand.thread (h : PartiesStand R s) (hT : ThreadsStand V s) (i : Nat)
    (f : ThreadSlot → ThreadSlot)
    (hs : i < s.threadCapacity → PartyRepr (s.threadRef i) x (f (s.threadAt i))) :
    PartiesStand (put R i x) (s.modifyThread i f) :=
  of_slots (s' := s.modifyThread i f) hT (poolsKept_refl _) (List.length_set ..) fun j hj => by
    rw [threadAt_modifyThread]
    by_cases hi : j = i
    · subst hi
      have hl : j < s.threads.length := by rw [hT.len]; exact hj
      simp only [put_self (Nat.lt_of_lt_of_le hj hT.le), hl, and_self, ↓reduceIte]
      exact hs hj
    · simp only [put_ne hi, hi, false_and, ↓reduceIte]
      exact h j

/-- Writes of the links in a queue, and of anything beside the threads. -/
theorem PartiesStand.links (h : PartiesStand R s) (hp : PoolsKept s.table s'.table)
    (hs : ∀ i, ∃ p n, s'.threadAt i =
      { s.threadAt i with wait := { s.waitAt i with prev := p, next := n } }) :
    PartiesStand R s' := fun i => by
  obtain ⟨p, n, hi⟩ := hs i
  rw [hp.reads.1, hi]
  exact h i

end Krepi.Proofs.Ipc.Refinement.RelationLemmas
