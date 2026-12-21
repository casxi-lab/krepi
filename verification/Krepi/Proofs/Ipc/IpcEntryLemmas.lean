module

public import Krepi.SpecProperties.Ipc.Invariants
import Mathlib.Util.CountHeartbeats
public import Krepi.Proofs.Ipc.IpcLedgerLemmas
import Krepi.Proofs.BudgetLedger.StateLemmas

/-!
# IPC: the write entries and their shared steps taken apart

For each write entry that succeeds and each step that several entries
share, the decomposition lemma `<op>_ok` gives the checks that passed and
the state after it as a term of the steps that it makes, so that a proof
about an entry never unfolds its whole `do` block:

- the ends of a wait: `endDelivered_ok` (with `endTail`, the writes after the
  withdrawal); `endQueued` and `endReceive` are terms already;
- the delivery: `deliverCaps_ok`, `deliver_ok`;
- `call`: `call_ok`, `deliverAtOnce_ok`, `queueCall_ok`;
- `receive`: `receive_ok`, `takeCall_ok` (one step of its loop),
  `blockReceive_ok`, `deliverQueued_ok`;
- `reply` (`reply_ok`, with `replyTail`), `settle` (`settle_ok`),
  `reply_deleted` (`replyDeleted_ok`) and `drain_step` (`drainStep_ok`).

The steps of the composed layer of the budget ledger that they make
(`withdrawChain`, `block`, `requeue`) are taken apart in
`Krepi.Proofs.Ipc.IpcLedgerLemmas`.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Ipc.IpcEntryLemmas

open Krepi.Spec.Ipc
open Krepi.Spec.Objects (ObjectRef)
open Krepi.Spec.Capabilities (EntryRef Found Entry)
open Krepi.Spec.BudgetLedger (MAX_LOAN_DEPTH)
open Krepi.Proofs.BudgetLedger (exc_bind_ok exc_pure_ok exc_mapError_ok exc_throw_bind_ne)
open Krepi.Proofs.Ipc.IpcStateLemmas (ipc_map_ok)

/-! ## The end of a delivered call -/

/-- The writes of the end of the delivered call of `c` served by `v`, after
the withdrawal: the generation of `c` raised and no call, the `serving` of
`v` cleared when it is `c`, the wait of `c` completed, and `c` ready when
`wake`. -/
def endTail (s : State) (c v : Nat) (r : Option Results) (p : Option EntryRef) (wake : Bool) :
    State :=
  let s2 := s.modifyReply c fun x => { x with generation := x.generation + 1, call := .none }
  let s3 := s2.modifyReply v fun x => if x.serving == some c then { x with serving := none } else x
  let s4 := s3.complete c r p
  if wake then s4.enqueue c else s4

/-- The end of a delivered call that succeeds: the withdrawal from its
server, then `endTail`. -/
theorem endDelivered_ok {s s' : State} {c : Nat} {r : Option Results} {p : Option EntryRef}
    {wake : Bool} {now : UInt64} (h : s.endDelivered c r p wake now = .ok s') :
    ∃ s1, s.withdrawChain (s.serverOf c) now = .ok s1 ∧ s' = endTail s1 c (s.serverOf c) r p wake := by
  unfold State.endDelivered at h
  obtain ⟨s1, h1, h⟩ := exc_bind_ok.1 h
  exact ⟨s1, h1, (exc_pure_ok.1 h).symm⟩

/-! ## The delivery -/

/-- The capability side of a delivery that succeeds: the install of the reply
capability, then for a transfer its reservation and its commit. -/
theorem deliverCaps_ok {caps caps' : Krepi.Spec.Capabilities.State} {procOf : EntryRef → ObjectRef}
    {rp cr : ObjectRef} {slots : UInt64 × UInt64} {g rh th : UInt64} {t : Option QueuedTransfer}
    {ks : List Krepi.Spec.Capabilities.Key}
    (h : deliverCaps caps procOf rp cr slots g t = .ok (caps', rh, th, ks)) :
    ∃ c1, caps.install rp slots.1 .reply cr REPLY_RIGHTS g = .ok (c1, rh) ∧
      (t = none ∧ caps' = c1 ∧ th = 0 ∧
          ks = Krepi.Spec.Capabilities.State.installKeys rp slots.1 .reply cr ∨
        ∃ q c2 res, t = some q ∧
          c1.reserve (procOf q.source) (handleOf q.source) q.rights q.mode rp slots.2 =
            .ok (c2, res) ∧ c2.commit res = .ok (caps', th) ∧
          ks = Krepi.Spec.Capabilities.State.installKeys rp slots.1 .reply cr ++
            c1.reserveKeys (procOf q.source) (handleOf q.source) rp slots.2 ++ c2.commitKeys res) := by
  unfold deliverCaps at h
  obtain ⟨⟨c1, rh'⟩, h1, h⟩ := exc_bind_ok.1 h
  refine ⟨c1, ?_, ?_⟩
  · cases t with
    | none =>
      simp only [exc_pure_ok, Prod.mk.injEq] at h
      rw [h1, h.2.1]
    | some q =>
      simp only at h
      obtain ⟨⟨c2, res⟩, -, h⟩ := exc_bind_ok.1 h
      obtain ⟨⟨c3, th'⟩, -, h⟩ := exc_bind_ok.1 h
      simp only [exc_pure_ok, Prod.mk.injEq] at h
      rw [h1, h.2.1]
  · cases t with
    | none =>
      simp only [exc_pure_ok, Prod.mk.injEq] at h
      obtain ⟨rfl, -, rfl, rfl⟩ := h
      exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
    | some q =>
      simp only at h
      obtain ⟨⟨c2, res⟩, h2, h⟩ := exc_bind_ok.1 h
      obtain ⟨⟨c3, th'⟩, h3, h⟩ := exc_bind_ok.1 h
      simp only [exc_pure_ok, Prod.mk.injEq] at h
      obtain ⟨rfl, -, rfl, rfl⟩ := h
      exact Or.inr ⟨q, c2, res, rfl, h2, h3, rfl⟩

/-- A delivery that succeeds: its capability side, the step `deliver` of the
composed layer, C's call delivered and R's `serving` C, and the receiver's
results. -/
theorem deliver_ok {s s' : State} {c r : Nat} {cr rp : ObjectRef} {slots : UInt64 × UInt64}
    {badge : UInt64} {words : Words} {t : Option QueuedTransfer} {res : Results}
    (h : s.deliver c cr r rp slots badge words t = .ok (s', res)) :
    ∃ caps' rh th ks l,
      deliverCaps s.caps s.processOf rp cr slots (s.replyAt c).generation t = .ok (caps', rh, th, ks) ∧
      s.ledger.deliver cr (s.threadRef r) = .ok l ∧
      s' = ((({ s with caps := caps', ledger := l } : State).modifyReply c fun x =>
        { x with call := .delivered, badge := 0, words := ⟨0, 0⟩, transfer := none }).modifyReply r
          fun x => { x with serving := some c, slots := none }) ∧
      res = .received rh badge words th := by
  unfold State.deliver at h
  obtain ⟨⟨caps', rh, th, ks⟩, h1, h⟩ := exc_bind_ok.1 h
  rw [exc_mapError_ok] at h1
  obtain ⟨s1, h2, h⟩ := exc_bind_ok.1 h
  obtain ⟨l, hl, rfl⟩ := IpcLedgerLemmas.withLedger_ok h2
  simp only [exc_pure_ok, Prod.mk.injEq] at h
  exact ⟨caps', rh, th, ks, l, h1, hl, h.1.symm, h.2.symm⟩

/-! ## `call` -/

/-- The delivery at once that succeeds: the delivery, R's receive ended with
its results and R ready, the caller's wait begun, and the caller blocked. -/
theorem deliverAtOnce_ok {s s' : State} {p : Party} {f : Found} {rv : Nat} {w : Words}
    {t : Option QueuedTransfer} {d now : UInt64} {r : CallReturn}
    (h : s.deliverAtOnce p f rv w t d now = .ok (s', r)) :
    ∃ s1 res, s.deliver p.thread.slot.toNat p.thread rv
        (((s.waitAt rv).entries.head?.map s.processOf).getD default)
        ((s.replyAt rv).slots.getD (0, 0)) f.badge w t = .ok (s1, res) ∧
      ((((s1.modifyEndpoint f.object.slot.toNat fun e => { e with receiver := none }).complete
        rv (some res) none).enqueue rv).begin p.thread.slot.toNat .call f.object [f.entry] d).block
          p.thread.slot.toNat now = .ok s' ∧ r = .blocked := by
  unfold State.deliverAtOnce at h
  obtain ⟨⟨s1, res⟩, h1, h⟩ := exc_bind_ok.1 h
  obtain ⟨s4, h4, h⟩ := exc_bind_ok.1 h
  simp only [exc_pure_ok, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨s1, res, h1, h4, rfl⟩

/-- A call that queues and succeeds: the caller's reply record, its wait
begun, the queue, `source_ready` of the bound thread, and the caller
blocked. -/
theorem queueCall_ok {s s' : State} {p : Party} {f : Found} {w : Words}
    {t : Option QueuedTransfer} {d now : UInt64} {r : CallReturn}
    (h : s.queueCall p f w t d now = .ok (s', r)) :
    ((((s.modifyReply p.thread.slot.toNat fun x =>
        { x with call := .queued, badge := f.badge, words := w, transfer := t }).begin
          p.thread.slot.toNat .call f.object (f.entry :: (t.map (·.source)).toList) d).pushQueue
            f.object.slot.toNat p.thread.slot.toNat).sourceReady f.object
              (s.endpointAt f.object.slot.toNat).bound.slot.toNat).block p.thread.slot.toNat now =
        .ok s' ∧ r = .blocked := by
  unfold State.queueCall at h
  obtain ⟨s4, h4, h⟩ := exc_bind_ok.1 h
  simp only [exc_pure_ok, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨h4, rfl⟩

/-- `call` that succeeds: its checks, then the end at once with `Timeout` or
`PeerClosed` without a write, the delivery at once to the receiver, or the
queue. -/
theorem call_ok {s s' : State} {p : Party} {hd : UInt64} {w : Words} {d : UInt64}
    {x : Option TransferArg} {sv : Bool} {now : UInt64} {r : CallReturn}
    (h : s.call p hd w d x sv now = .ok (s', r)) :
    ∃ f src t, checkTransferForm hd x = .ok () ∧ s.lookupCall p hd x = .ok (f, src) ∧
      (s.replyAt p.thread.slot.toNat).generation.toNat ≠ GENERATION_LIMIT ∧
      s.checkCycle p.thread (s.endpointAt f.object.slot.toNat).bound = .ok () ∧
      s.transferOf p src x = .ok t ∧
      ((passed d now = true ∨ sv = false) ∧ s' = s ∨
        passed d now = false ∧ sv = true ∧
          (s.waitAt p.thread.slot.toNat).generation.toNat ≠ GENERATION_LIMIT ∧
          ((∃ rv, (s.endpointAt f.object.slot.toNat).receiver = some rv ∧
              ¬MAX_LOAN_DEPTH < s.loanDepth p.thread.slot.toNat p.thread ∧
              s.deliverAtOnce p f rv w t d now = .ok (s', r)) ∨
            (s.endpointAt f.object.slot.toNat).receiver = none ∧
              s.queueCall p f w t d now = .ok (s', r))) := by
  unfold State.call at h
  obtain ⟨u, hu, h⟩ := exc_bind_ok.1 h
  obtain ⟨⟨f, src⟩, hl, h⟩ := exc_bind_ok.1 h
  dsimp only at h
  split at h
  · exact absurd h (exc_throw_bind_ne _ _ _)
  rename_i hg
  obtain ⟨u2, hc, h⟩ := exc_bind_ok.1 h
  split at h
  · exact absurd h (exc_throw_bind_ne _ _ _)
  rename_i hwg
  obtain ⟨t, ht, h⟩ := exc_bind_ok.1 h
  refine ⟨f, src, t, hu, hl, by simpa using hg, hc, ht, ?_⟩
  split at h
  · exact absurd h (exc_throw_bind_ne _ _ _)
  rename_i hld
  split at h
  · rename_i hp
    simp only [exc_pure_ok, Prod.mk.injEq] at h
    exact Or.inl ⟨Or.inl hp, h.1.symm⟩
  rename_i hp
  split at h
  · rename_i hs
    simp only [exc_pure_ok, Prod.mk.injEq] at h
    exact Or.inl ⟨Or.inr (by simpa using hs), h.1.symm⟩
  rename_i hs
  have hp' : passed d now = false := by simpa using hp
  have hs' : sv = true := by simpa using hs
  refine Or.inr ⟨hp', hs', by simpa [hp', hs'] using hwg, ?_⟩
  split at h
  · rename_i rv hrv
    refine Or.inl ⟨rv, hrv, ?_, h⟩
    simpa [hp', hs', hrv] using hld
  · rename_i hrv
    exact Or.inr ⟨hrv, h⟩

/-! ## `receive` -/

/-- The block of a receive that succeeds: the receiver of the endpoint, its
two slots, its wait begun, and the receiver blocked. -/
theorem blockReceive_ok {s s' : State} {p : Party} {f : Found} {d now : UInt64}
    {slots : UInt64 × UInt64} {r : ReceiveReturn}
    (h : s.blockReceive p f d slots now = .ok (s', r)) :
    (((s.modifyEndpoint f.object.slot.toNat fun e =>
      { e with receiver := some p.thread.slot.toNat }).modifyReply p.thread.slot.toNat fun x =>
        { x with slots := some slots }).begin p.thread.slot.toNat .receive f.object [f.entry]
          d).block p.thread.slot.toNat now = .ok s' ∧
      r = .blocked := by
  unfold State.blockReceive at h
  obtain ⟨s2, h2, h⟩ := exc_bind_ok.1 h
  simp only [exc_pure_ok, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨h2, rfl⟩

/-- The delivery of the first queued call `c` to a receive that succeeds: out
of the queue, the delivery, the source of its transfer out of its wait, and
the requeue of the receiver. -/
theorem deliverQueued_ok {s s' : State} {p : Party} {f : Found} {c : Nat}
    {slots : UInt64 × UInt64} {now : UInt64} {r : ReceiveReturn}
    (h : s.deliverQueued p f c slots now = .ok (s', r)) :
    ∃ s1 res, (s.unlinkQueue f.object.slot.toNat c).deliver c (s.threadRef c) p.thread.slot.toNat
        p.process slots (s.replyAt c).badge (s.replyAt c).words (s.replyAt c).transfer =
          .ok (s1, res) ∧
      (s1.deliverWait c).requeue p.thread.slot.toNat now = .ok s' ∧ r = .results res := by
  unfold State.deliverQueued at h
  obtain ⟨⟨s1, res⟩, h1, h⟩ := exc_bind_ok.1 h
  obtain ⟨s2, h2, h⟩ := exc_bind_ok.1 h
  simp only [exc_pure_ok, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨s1, res, h1, h2, rfl⟩

/-- One step of the loop of a receive that succeeds: with no fuel or an empty
queue, the block; otherwise the first call `c` delivered, or ended with the
error of its checks and the loop on. -/
theorem takeCall_ok {s s' : State} {p : Party} {f : Found} {d now : UInt64}
    {slots : UInt64 × UInt64} {n : Nat} {r : ReceiveReturn}
    (h : s.takeCall p f d slots now n = .ok (s', r)) :
    (n = 0 ∨ (s.endpointAt f.object.slot.toNat).first = none) ∧
        s.blockReceive p f d slots now = .ok (s', r) ∨
      ∃ m c, n = m + 1 ∧ (s.endpointAt f.object.slot.toNat).first = some c ∧
        (s.deliveryChecks c = .ok () ∧ s.deliverQueued p f c slots now = .ok (s', r) ∨
          ∃ e, s.deliveryChecks c = .error e ∧
            (s.endQueued c (some (.status (.refused e))) none true).takeCall p f d slots now m =
              .ok (s', r)) := by
  cases n with
  | zero => exact Or.inl ⟨Or.inl rfl, h⟩
  | succ m =>
    unfold State.takeCall at h
    split at h
    · rename_i hfst
      exact Or.inl ⟨Or.inr hfst, h⟩
    · rename_i c hfst
      refine Or.inr ⟨m, c, rfl, hfst, ?_⟩
      split at h
      · rename_i hck
        exact Or.inl ⟨hck, h⟩
      · rename_i e hck
        exact Or.inr ⟨e, hck, h⟩

/-- `receive` that succeeds: its checks, then the end at once with `Timeout`
or `PeerClosed` without a write, or the loop over the queue. -/
theorem receive_ok {s s' : State} {p : Party} {hd d rs ts : UInt64} {sv : Bool} {now : UInt64}
    {r : ReceiveReturn} (h : s.receive p hd d rs ts sv now = .ok (s', r)) :
    ∃ f, s.receiveChecks p hd rs ts = .ok f ∧
      ((passed d now = true ∨ sv = false) ∧ s' = s ∨
        passed d now = false ∧ sv = true ∧
          (s.receiveBlocks f.object.slot.toNat = true →
            (s.waitAt p.thread.slot.toNat).generation.toNat ≠ GENERATION_LIMIT) ∧
          s.takeCall p f d (rs, ts) now s.threadCapacity = .ok (s', r)) := by
  unfold State.receive at h
  obtain ⟨f, hf, h⟩ := exc_bind_ok.1 h
  refine ⟨f, hf, ?_⟩
  dsimp only at h
  split at h
  · exact absurd h (exc_throw_bind_ne _ _ _)
  rename_i hwg
  split at h
  · rename_i hp
    simp only [exc_pure_ok, Prod.mk.injEq] at h
    exact Or.inl ⟨Or.inl hp, h.1.symm⟩
  rename_i hp
  split at h
  · rename_i hs
    simp only [exc_pure_ok, Prod.mk.injEq] at h
    exact Or.inl ⟨Or.inr (by simpa using hs), h.1.symm⟩
  rename_i hs
  have hp' : passed d now = false := by simpa using hp
  have hs' : sv = true := by simpa using hs
  exact Or.inr ⟨hp', hs', fun hb => by simpa [hp', hs', hb] using hwg, h⟩

/-! ## `reply`, `settle`, `reply_deleted` and `drain_step` -/

/-- The writes of a reply after the withdrawal: the caller's wait completed
with the words, its generation raised and no call, and the `serving` of the
replier cleared. -/
def replyTail (s : State) (c r : Nat) (w : Words) : State :=
  ((s.complete c (some (.replied w)) none).modifyReply c fun x =>
    { x with generation := x.generation + 1, call := .none }).modifyReply r fun x =>
      { x with serving := none }

/-- `reply` that succeeds: the lookup of the reply capability, the caller's
call delivered at its badge, the withdrawal from the replier, `replyTail`,
the close of the capability and the caller ready. -/
theorem reply_ok {s s' : State} {p : Party} {hd : UInt64} {w : Words} {now : UInt64}
    {res : Results} (h : s.reply p hd w now = .ok (s', res)) :
    ∃ f s1 caps', s.caps.lookupFor p.process hd .reply = .ok f ∧
      (s.replyAt f.object.slot.toNat).call = .delivered ∧
      (s.replyAt f.object.slot.toNat).generation = f.badge ∧
      s.withdrawChain p.thread.slot.toNat now = .ok s1 ∧
      (replyTail s1 f.object.slot.toNat p.thread.slot.toNat w).caps.close p.process hd = .ok caps' ∧
      s' = ({ replyTail s1 f.object.slot.toNat p.thread.slot.toNat w with caps := caps' } :
        State).enqueue f.object.slot.toNat ∧ res = .status .success := by
  unfold State.reply at h
  obtain ⟨f, hf, h⟩ := exc_bind_ok.1 h
  rw [exc_mapError_ok] at hf
  simp only at h
  split at h
  · exact absurd h (exc_throw_bind_ne _ _ _)
  rename_i hc
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨s1, h1, h⟩ := exc_bind_ok.1 h
  obtain ⟨caps', h2, h⟩ := exc_bind_ok.1 h
  rw [exc_mapError_ok] at h2
  simp only [exc_pure_ok, Prod.mk.injEq] at h
  exact ⟨f, s1, caps', hf, hc.1, hc.2, h1, h2, h.1.symm, h.2.symm⟩

/-- `settle` that succeeds: the thread resolves, and its queued call, its
delivered call or its receive ends with the outcome, or nothing is
written. -/
theorem settle_ok {s s' : State} {t : ObjectRef} {o : SettleOutcome} {now : UInt64}
    {r : SettleResult} (h : s.settle t o now = .ok (s', r)) :
    ∃ i, s.resolveThread t = .ok i ∧
      ((s.replyAt i).call = .queued ∧ s' = s.endQueued i o.results o.pause o.wakes ∧ r = .settled ∨
        (s.replyAt i).call = .delivered ∧ s.endDelivered i o.results o.pause o.wakes now = .ok s' ∧
          r = .settled ∨
        (s.replyAt i).call = .none ∧ (s.waitAt i).kind = .receive ∧
          s' = s.endReceive i o.results o.pause o.wakes ∧ r = .settled ∨
        (s.replyAt i).call = .none ∧ (s.waitAt i).kind ≠ .receive ∧ s' = s ∧ r = .none) := by
  unfold State.settle at h
  obtain ⟨i, hi, h⟩ := exc_bind_ok.1 h
  refine ⟨i, hi, ?_⟩
  split at h
  · rename_i hc
    simp only [exc_pure_ok, Prod.mk.injEq] at h
    exact Or.inl ⟨hc, h.1.symm, h.2.symm⟩
  · rename_i hc
    obtain ⟨s2, h2, h⟩ := exc_bind_ok.1 h
    simp only [exc_pure_ok, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact Or.inr (Or.inl ⟨hc, h2, rfl⟩)
  · rename_i hc
    split at h
    · rename_i hk
      simp only [exc_pure_ok, Prod.mk.injEq] at h
      exact Or.inr (Or.inr (Or.inl ⟨hc, by simpa using hk, h.1.symm, h.2.symm⟩))
    · rename_i hk
      simp only [exc_pure_ok, Prod.mk.injEq] at h
      exact Or.inr (Or.inr (Or.inr ⟨hc, by simpa using hk, h.1.symm, h.2.symm⟩))

/-- `reply_deleted` that succeeds: nothing is written, or the delivered call
of the live caller at that generation ends with `PeerClosed`. -/
theorem replyDeleted_ok {s s' : State} {caller : ObjectRef} {g now : UInt64} {r : SettleResult}
    (h : s.replyDeleted caller g now = .ok (s', r)) :
    s' = s ∧ r = .none ∨
      ∃ i, s.resolveThread caller = .ok i ∧ (s.replyAt i).call = .delivered ∧
        (s.replyAt i).generation = g ∧
        s.endDelivered i (some (.status .peerClosed)) none true now = .ok s' ∧ r = .settled := by
  unfold State.replyDeleted at h
  split at h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h
    exact Or.inl ⟨h.1.symm, h.2.symm⟩
  · rename_i i hi
    simp only at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨s2, h2, h⟩ := ipc_map_ok.1 h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Or.inr ⟨i, hi, hc.1, hc.2, h2, rfl⟩
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      exact Or.inl ⟨h.1.symm, h.2.symm⟩

/-- `drain_step` that succeeds: the endpoint resolves, and its receiver, else
its first queued call, else the call that its bound thread serves ends with
`PeerClosed`; or nothing is written and the bound thread is given. -/
theorem drainStep_ok {s s' : State} {ep : ObjectRef} {now : UInt64} {r : DrainResult}
    (h : s.drainStep ep now = .ok (s', r)) :
    ∃ i, s.resolveEndpoint ep = .ok i ∧
      ((∃ rv, (s.endpointAt i).receiver = some rv ∧
          s' = s.endReceive rv (some (.status .peerClosed)) none true ∧ r = .more) ∨
        (∃ c, (s.endpointAt i).receiver = none ∧ (s.endpointAt i).first = some c ∧
          s' = s.endQueued c (some (.status .peerClosed)) none true ∧ r = .more) ∨
        (∃ c, (s.endpointAt i).receiver = none ∧ (s.endpointAt i).first = none ∧
          s.servedCall? ep i = some c ∧
          s.endDelivered c (some (.status .peerClosed)) none true now = .ok s' ∧ r = .more) ∨
        (s.endpointAt i).receiver = none ∧ (s.endpointAt i).first = none ∧
          s.servedCall? ep i = none ∧ s' = s ∧ r = .drained (s.endpointAt i).bound) := by
  unfold State.drainStep at h
  obtain ⟨i, hi, h⟩ := exc_bind_ok.1 h
  refine ⟨i, hi, ?_⟩
  simp only at h
  cases hrv : (s.endpointAt i).receiver with
  | some rv =>
    simp only [hrv, exc_pure_ok, Prod.mk.injEq] at h
    exact Or.inl ⟨rv, rfl, h.1.symm, h.2.symm⟩
  | none =>
    cases hfst : (s.endpointAt i).first with
    | some c =>
      simp only [hrv, hfst, exc_pure_ok, Prod.mk.injEq] at h
      exact Or.inr (Or.inl ⟨c, rfl, rfl, h.1.symm, h.2.symm⟩)
    | none =>
      cases hsc : s.servedCall? ep i with
      | some c =>
        simp only [hrv, hfst, hsc] at h
        obtain ⟨s2, h2, h⟩ := exc_bind_ok.1 h
        simp only [exc_pure_ok, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact Or.inr (Or.inr (Or.inl ⟨c, rfl, rfl, rfl, h2, rfl⟩))
      | none =>
        simp only [hrv, hfst, hsc, exc_pure_ok, Prod.mk.injEq] at h
        exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, h.1.symm, h.2.symm⟩))

end Krepi.Proofs.Ipc.IpcEntryLemmas
