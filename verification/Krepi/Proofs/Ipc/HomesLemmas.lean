module

public import Krepi.SpecProperties.Ipc.Composition
import Mathlib.Util.CountHeartbeats

/-!
# IPC: the invariants over the processes of the threads

`State.Holds` reads the owner of a thread slot as the process of its thread;
`State.Sound` takes the processes `own` as a parameter. `HoldsFor own` is
`State.Holds` over `own`, with the same conjuncts in the same order, so the
lemmas of the entries prove it once and give both: at `own := s.ownerOf` it is
`State.Holds` (`holdsFor_ownerOf`, `holds_of_for`), and `State.Sound own` gives it
(`holdsFor_of_sound`). `State.ReceiversWaitIn` also asks that the bound thread of an
endpoint with a receiver is live, here `ReceiversLive` (`receiversWaitIn_iff`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Ipc.HomesLemmas

open Krepi.Spec.Ipc

variable {own : Homes} {s s' : State}

/-- `State.receiverWaits` with the process of the receiver in the place of its owner. -/
def receiverWaitsFor (own : Homes) (s : State) (i : Nat) : Bool :=
  let e := s.endpointAt i
  e.receiver.all fun r =>
    r == e.bound.slot.toNat && (s.waitAt r).kind == .receive && s.waitsOn r i &&
      (s.waitAt r).entries.head?.any (fun x => (own r).any fun o =>
        o.slot == x.process && o.generation == x.epoch) &&
      (s.replyAt r).slots.isSome && (s.replyAt r).serving.isNone && e.first.isNone

/-- `State.ReceiversWait` over `own`. -/
abbrev ReceiversWaitFor (own : Homes) (s : State) : Prop :=
  (∀ i < s.table.capacity .endpoint, receiverWaitsFor own s i = true) ∧
    ∀ r < s.threadCapacity, (s.waitAt r).kind = .receive →
      (s.waitAt r).source.slot.toNat < s.table.capacity .endpoint ∧
        (s.endpointAt (s.waitAt r).source.slot.toNat).receiver = some r

/-- `State.Holds` over `own`. -/
abbrev HoldsFor (own : Homes) (s : State) : Prop :=
  s.RootBooted ∧ s.HomesDistinct own ∧ s.QueuesLinked ∧ ReceiversWaitFor own s ∧ s.CallsWait ∧
    s.WaitsBlock ∧ s.ServingMatches ∧ s.LoansFollowCalls ∧ s.Acyclic ∧ s.RepliesHeldIn own

/-- The bound thread of every endpoint with a receiver is live. -/
abbrev ReceiversLive (s : State) : Prop :=
  ∀ i < s.table.capacity .endpoint, (s.endpointAt i).receiver ≠ none →
    s.liveThread (s.endpointAt i).bound = true

/-- Over the owners of the thread slots, `HoldsFor` is `State.Holds`. -/
theorem holdsFor_ownerOf : HoldsFor s.ownerOf s ↔ s.Holds := Iff.rfl

/-- `State.Holds` after a step that keeps the owners. -/
theorem holds_of_for (h : s'.ownerOf = s.ownerOf) (hh : HoldsFor s.ownerOf s') : s'.Holds := by
  rw [← h] at hh; exact hh

theorem receiversWaitIn_iff :
    s.ReceiversWaitIn own ↔ ReceiversWaitFor own s ∧ ReceiversLive s := by
  have h : ∀ i, s.receiverWaitsIn own i = true ↔ receiverWaitsFor own s i = true ∧
      ((s.endpointAt i).receiver ≠ none → s.liveThread (s.endpointAt i).bound = true) := fun i => by
    unfold State.receiverWaitsIn receiverWaitsFor
    dsimp only
    cases (s.endpointAt i).receiver with
    | none => simp
    | some r =>
      simp only [Option.all_some, Bool.and_eq_true, ne_eq, reduceCtorEq, not_false_eq_true,
        forall_const]
      exact ⟨fun ⟨⟨⟨⟨⟨⟨⟨a, l⟩, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩ => ⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩, l⟩,
        fun ⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩, l⟩ => ⟨⟨⟨⟨⟨⟨⟨a, l⟩, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩⟩
  exact ⟨fun hr => ⟨⟨fun i hi => ((h i).1 (hr.1 i hi)).1, hr.2⟩,
      fun i hi => ((h i).1 (hr.1 i hi)).2⟩,
    fun hr => ⟨fun i hi => (h i).2 ⟨hr.1.1 i hi, hr.2 i hi⟩, hr.1.2⟩⟩

theorem holdsFor_of_sound (h : s.Sound own) : HoldsFor own s :=
  ⟨h.2.1.2.2.2, h.2.2.1.1, h.2.2.1.2.1, (receiversWaitIn_iff.1 h.2.2.1.2.2.1).1, h.2.2.1.2.2.2⟩

theorem receiversLive_of_sound (h : s.Sound own) : ReceiversLive s :=
  (receiversWaitIn_iff.1 h.2.2.1.2.2.1).2

end Krepi.Proofs.Ipc.HomesLemmas
