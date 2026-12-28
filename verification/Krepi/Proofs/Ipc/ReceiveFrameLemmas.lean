module

public import Krepi.SpecProperties.Ipc.Invariants
import Mathlib.Util.CountHeartbeats
public import Krepi.Proofs.Ipc.IpcDeliverLemmas
import Krepi.Proofs.Ipc.IpcStateLemmas
import Krepi.Proofs.Ipc.QueueLemmas
import Krepi.Proofs.Ipc.IpcWalkLemmas
import Krepi.Proofs.Ipc.EndQueuedLemmas
import Krepi.Proofs.Ipc.CallFrameLemmas
import Krepi.Proofs.BudgetLedger.StateLemmas
import Krepi.Proofs.Capabilities.CapTableLemmas
import Krepi.Proofs.Capabilities.CloseLemmas
import Krepi.Proofs.Objects.TableLemmas

/-!
# IPC: what a receive keeps

The facts of a receive whose checks pass (`receiveChecks_ok`,
`lookup_facts`) and what it needs of a state while it takes calls
(`Ready`); and lemmas that carry the invariants to a state that keeps or
changes one thread slot (`waits_keep`, `served_keep`), the edges of the call
graph (`edges_keep`), the queues (`queues_of`) or the receivers
(`receivers_of`) of another state.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Ipc.ReceiveFrameLemmas

open Krepi.Spec.Ipc
open Krepi.Spec.Capabilities (Found)
open Krepi.Proofs.BudgetLedger (exc_bind_ok exc_pure_ok exc_mapError_ok exc_throw_bind_ne)
open Krepi.Proofs.Ipc.IpcStateLemmas Krepi.Proofs.Ipc.HomesLemmas
open Krepi.Proofs.Ipc.IpcDeliverLemmas (ThreadsKept reads_of_threadsKept)
open Krepi.Proofs.Ipc.QueueLemmas

variable {own : Homes}

/-! ## The checks of a receive -/

/-- The checks of a receive that pass: the lookup of the endpoint, the
receiver its bound thread, serving no call. -/
theorem receiveChecks_ok {s : State} {p : Party} {hd rs ts : UInt64} {f : Found}
    (h : s.receiveChecks p hd rs ts = .ok f) :
    s.caps.lookupFor p.process hd .receive = .ok f ∧
      (s.endpointAt f.object.slot.toNat).bound = p.thread ∧
      (s.replyAt p.thread.slot.toNat).serving = none := by
  unfold State.receiveChecks at h
  dsimp only at h
  split at h
  · exact absurd h (exc_throw_bind_ne _ _ _)
  split at h
  · exact absurd h (exc_throw_bind_ne _ _ _)
  obtain ⟨f', hf', h⟩ := exc_bind_ok.1 h
  rw [exc_mapError_ok] at hf'
  split at h
  · exact absurd h (exc_throw_bind_ne _ _ _)
  rename_i hb
  split at h
  · exact absurd h (exc_throw_bind_ne _ _ _)
  rename_i hsv
  obtain ⟨_, -, h⟩ := exc_bind_ok.1 h
  obtain ⟨_, -, h⟩ := exc_bind_ok.1 h
  rw [exc_pure_ok] at h
  subst h
  exact ⟨hf', by simpa using hb, by simpa using hsv⟩

/-- The lookup of an endpoint for a receive: an endpoint slot of the pool,
through an entry of the caller's own table at its generation. -/
theorem lookup_facts {s : State} {p : Party} {hd : UInt64} {f : Found}
    (h : s.caps.lookupFor p.process hd .receive = .ok f) :
    f.object.slot.toNat < s.table.capacity .endpoint ∧ f.entry.process = p.process.slot ∧
      f.entry.epoch = p.process.generation := by
  unfold Krepi.Spec.Capabilities.State.lookupFor Krepi.Spec.Capabilities.State.lookup at h
  obtain ⟨⟨j, e⟩, h1, h2⟩ := Krepi.Proofs.Capabilities.CapTableLemmas.cap_bind_ok.1 h
  rw [Krepi.Proofs.Capabilities.CapTableLemmas.cap_pure_ok] at h2
  subst h2
  refine ⟨?_, rfl, rfl⟩
  have hk := CallFrameLemmas.resolveHandle_kind h1 (k := .endpoint) rfl
  obtain ⟨sl, hsl⟩ :=
    (Krepi.Proofs.Capabilities.CloseLemmas.resolveHandle_ok h1).2.2.2.2.2.2.2.2.1 rfl
  rw [hk] at hsl
  obtain ⟨q, hq, -, hs, -⟩ := Krepi.Proofs.Objects.resolve_ok hsl
  simp only [Krepi.Spec.Capabilities.objectKind, Krepi.Spec.Objects.Kind.pool?,
    Option.some.injEq] at hq
  subst hq
  exact (Krepi.Proofs.Objects.slot?_eq_some_iff.1 hs).1

/-- What the receive of `p` on endpoint slot `i` needs of a state while it
takes calls: `p` runs, is the bound thread of the endpoint and serves no
call, and the endpoint is of the pool. -/
structure Ready (own : Homes) (s : State) (p : Party) (i : Nat) : Prop where
  runs : s.PartyRunsIn own p
  bound : (s.endpointAt i).bound = p.thread
  serving : (s.replyAt p.thread.slot.toNat).serving = none
  lt : i < s.table.capacity .endpoint

/-! ## Invariants carried to a state that changes one thread slot -/

/-- A state that keeps the call, generation, wait kind and run of every
thread but `a`, where `a` keeps the rules, keeps `CallsWait` and
`WaitsBlock`. -/
theorem waits_keep {s s' : State} {a : Nat} (hcap : s'.threadCapacity = s.threadCapacity)
    (hC : s.CallsWait) (hW : s.WaitsBlock)
    (hx : ∀ x, x ≠ a → (s'.replyAt x).call = (s.replyAt x).call ∧
      (s'.replyAt x).generation = (s.replyAt x).generation ∧
      (s'.waitAt x).kind = (s.waitAt x).kind ∧ (s'.threadAt x).run = (s.threadAt x).run)
    (ha : ((s'.replyAt a).call ≠ .none ↔ (s'.waitAt a).kind = .call) ∧
      ((s'.replyAt a).call ≠ .none → (s'.replyAt a).generation.toNat < GENERATION_LIMIT) ∧
      (s'.threadAt a).run = .blocked) :
    s'.CallsWait ∧ s'.WaitsBlock := by
  refine ⟨fun x hx' => ?_, fun x hx' hk => ?_⟩
  · by_cases hxa : x = a
    · subst hxa; exact ⟨ha.1, ha.2.1⟩
    · obtain ⟨e1, e2, e3, -⟩ := hx x hxa
      rw [e1, e2, e3]; exact hC x (hcap ▸ hx')
  · by_cases hxa : x = a
    · subst hxa; exact ha.2.2
    · obtain ⟨-, -, e3, e4⟩ := hx x hxa
      rw [e4]; rw [e3] at hk; exact hW x (hcap ▸ hx') hk

/-- A state with the tables of `s`, its servings, calls, generations and
loans, whose delivered calls keep their servers, keeps `ServingMatches`,
`LoansFollowCalls` and `RepliesHeldIn`. -/
theorem served_keep {s s' : State} (hcaps : s'.caps = s.caps)
    (hr : ∀ x, (s'.replyAt x).serving = (s.replyAt x).serving ∧
      (s'.replyAt x).call = (s.replyAt x).call ∧
      (s'.replyAt x).generation = (s.replyAt x).generation)
    (hsrv : ∀ x, (s.replyAt x).call = .delivered → s'.serverOf x = s.serverOf x)
    (hl : ∀ x, s'.ledger.lentAt x = s.ledger.lentAt x)
    (hS : s.ServingMatches) (hL : s.LoansFollowCalls) (hRH : s.RepliesHeldIn own) :
    s'.ServingMatches ∧ s'.LoansFollowCalls ∧ s'.RepliesHeldIn own := by
  have htab : s'.table = s.table := by simp [State.table, hcaps]
  have hcap : s'.threadCapacity = s.threadCapacity := by simp [State.threadCapacity, htab]
  refine ⟨fun c hc => ⟨?_, fun h => ?_⟩, fun c hc => ?_, fun p hp e he => ?_⟩
  · have := (hS c (hcap ▸ hc)).1
    rw [(hr c).1]
    cases hv : (s.replyAt c).serving with
    | none => rfl
    | some d =>
      rw [hv] at this
      simp only [Option.all_some, Bool.and_eq_true, beq_iff_eq] at this ⊢
      rw [(hr d).2.1, hsrv d this.1]; exact this
  · rw [(hr c).2.1] at h
    rw [hsrv c h, (hr _).1]; exact (hS c (hcap ▸ hc)).2 h
  · have := hL c (hcap ▸ hc)
    rw [hl]
    cases hv : s.ledger.lentAt c with
    | none => rfl
    | some d =>
      rw [hv] at this
      simp only [Option.all_some, Bool.and_eq_true, beq_iff_eq] at this ⊢
      rw [(hr c).2.1, hsrv c this.1]; exact this
  · rw [hcaps] at hp he
    exact IpcDeliverLemmas.replyHeld_mono (hRH p hp e he) (threadRef_of_table htab)
      (hr _).2.2 fun hd => ⟨by rw [(hr _).2.1]; exact hd, hsrv _ hd⟩

/-- A state with the thread pool and the bound threads of `s`, whose calls
are live where those of `s` are, with the same sources, keeps
`State.Acyclic`. -/
theorem edges_keep {s s' : State} (hK : ThreadsKept s.table s'.table)
    (hbd : ∀ j, (s'.endpointAt j).bound = (s.endpointAt j).bound)
    (hx : ∀ x, ((s'.replyAt x).call = .none ↔ (s.replyAt x).call = .none) ∧
      ((s.replyAt x).call ≠ .none → (s'.waitAt x).source = (s.waitAt x).source))
    (hA : s.Acyclic) : s'.Acyclic := by
  obtain ⟨hcap, href, -, hlive, -⟩ := reads_of_threadsKept hK
  refine IpcWalkLemmas.acyclic_mono hcap href (fun u => Or.inr ?_) hA
  unfold State.walkStep State.edge? State.callEndpoint?
  rw [hlive]
  obtain ⟨h1, h2⟩ := hx u.slot.toNat
  by_cases hn : (s.replyAt u.slot.toNat).call = .none
  · simp [hn, h1.2 hn]
  · have hn' : (s'.replyAt u.slot.toNat).call ≠ .none := fun h => hn (h1.1 h)
    simp [hn, hn', h2 hn, hbd]

/-- A well-formed state whose endpoints have the first and last of those of
`e`, and whose every thread but `a`, which has no queued call in either, has
the wait and call that it has in `e`, has the queues of `e`. -/
theorem queues_of {e s' : State} {a : Nat} (hw' : s'.WellFormed) (hQ : e.QueuesLinked)
    (hcap : s'.threadCapacity = e.threadCapacity)
    (hcape : s'.table.capacity .endpoint = e.table.capacity .endpoint)
    (hE : ∀ j, (s'.endpointAt j).first = (e.endpointAt j).first ∧
      (s'.endpointAt j).last = (e.endpointAt j).last)
    (hx : ∀ x, x ≠ a → s'.waitAt x = e.waitAt x ∧ (s'.replyAt x).call = (e.replyAt x).call)
    (ha : (s'.replyAt a).call ≠ .queued) (hae : (e.replyAt a).call ≠ .queued) :
    s'.QueuesLinked := by
  refine ⟨fun j hj => ?_, fun x hx' hq => ?_⟩
  · have h0 := queueOk_of_linked (hQ.1 j (hcape ▸ hj))
    refine queueLinked_of_ok hw' (EndQueuedLemmas.queueOk_congr h0 hcap (hE j).1 (hE j).2
      (fun x hm => hx x fun h => hae (h ▸ (h0.queued x hm).1)) fun x _ hq hwo => ?_)
    obtain ⟨e1, e2⟩ := hx x fun h => ha (h ▸ hq)
    rw [e2] at hq
    simp only [State.waitsOn, e1] at hwo ⊢
    exact ⟨hq, hwo⟩
  · obtain ⟨e1, e2⟩ := hx x fun h => ha (h ▸ hq)
    rw [e2] at hq
    rw [e1, hcape]
    exact hQ.2 x (hcap ▸ hx') hq

/-- A state whose endpoints are those of `e`, and whose every thread that
waits in a receive in either has the wait and reply record that it has in
`e`, has the receivers of `e`. -/
theorem receivers_of {e s' : State} (hRW : ReceiversWaitFor own e)
    (hcap : s'.threadCapacity = e.threadCapacity)
    (hcape : s'.table.capacity .endpoint = e.table.capacity .endpoint)
    (hE : ∀ j, s'.endpointAt j = e.endpointAt j)
    (hx : ∀ x, ((e.waitAt x).kind = .receive ∨ (s'.waitAt x).kind = .receive) →
      s'.waitAt x = e.waitAt x ∧ s'.replyAt x = e.replyAt x) :
    ReceiversWaitFor own s' := by
  refine ⟨fun j hj => ?_, fun x hx' hk => ?_⟩
  · have := hRW.1 j (hcape ▸ hj)
    simp only [receiverWaitsFor, hE] at this ⊢
    cases hrv : (e.endpointAt j).receiver with
    | none => rfl
    | some rv =>
      rw [hrv] at this
      simp only [Option.all_some, Bool.and_eq_true, beq_iff_eq, State.waitsOn] at this ⊢
      obtain ⟨e1, e2⟩ := hx rv (Or.inl this.1.1.1.1.1.2)
      rw [e1, e2]; exact this
  · obtain ⟨e1, -⟩ := hx x (Or.inr hk)
    rw [e1] at hk ⊢
    rw [hcape, hE]
    exact hRW.2 x (hcap ▸ hx') hk

end Krepi.Proofs.Ipc.ReceiveFrameLemmas
