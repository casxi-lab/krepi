module

public import Krepi.Proofs.Ipc.Refinement.LoanSpecLemmas
public import Krepi.SpecProperties.Ipc.Composition
public import Krepi.Statements.Ipc.WriteSets
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Ipc.EndReceiveLemmas
import Krepi.Proofs.Ipc.EndSoundLemmas
import Krepi.Proofs.Ipc.IpcLedgerLemmas
import Krepi.Proofs.Ipc.PropStepLemmas
import Krepi.Proofs.Ipc.StepFrameLemmas
import Krepi.Proofs.Ipc.Refinement.QueueSpecLemmas

/-!
# IPC: the entries that end a wait, slot by slot

`EndsAt` is what the end of the call or of the receive of one thread leaves in its slot
and in every other. The ends of a queued call, of a delivered call and of a receive give
it, and so do the four entries that end a wait and begin none, from a sound state:
`settle_endsAt`, `replyDeleted_endsAt`, `drainStep_endsAt` and `reply_endsAt`. Each entry
that ends no wait leaves the state as it was.
-/

@[expose] public section

open Krepi.Spec.Ipc
open Krepi.Spec.Capabilities (EntryRef Found)
open Krepi.Spec.Objects (ObjectRef)
open Krepi.Statements.Ipc (drained?)
open Krepi.Proofs.Ipc.EndQueuedLemmas Krepi.Proofs.Ipc.IpcStateLemmas
open Krepi.Proofs.Ipc.EndSoundLemmas (first_queued)
open Krepi.Proofs.Ipc.PropStepLemmas (lt_length)
open Krepi.Proofs.Ipc.Refinement.SpecLemmas

namespace Krepi.Proofs.Ipc.Refinement.EndFatesLemmas

variable {own : Homes} {s s₀ s' : State} {c : Nat}

/-- The wait in flight of thread slot `c` has ended, with the results `r`, the pause `p`
and the thread ready when `wake`; every other slot keeps what it held but for links. -/
structure EndsAt (s s' : State) (c : Nat) (r : Option Results) (p : Option EntryRef)
    (wake : Bool) : Prop where
  flight : s.InFlight c
  refs : s'.threadRef = s.threadRef
  kind : (s'.waitAt c).kind = .none
  gen : (s'.waitAt c).generation = (s.waitAt c).generation
  pause : (s'.waitAt c).pause = p
  call : (s'.replyAt c).call = .none
  run : (s'.threadAt c).run = if wake then .ready else (s.threadAt c).run
  results : (s'.threadAt c).results = r.orElse fun _ => (s.threadAt c).results
  other : ∀ x ≠ c, (s'.waitAt x).kind = (s.waitAt x).kind ∧
    (s'.waitAt x).generation = (s.waitAt x).generation ∧
    (s'.waitAt x).entries = (s.waitAt x).entries ∧
    (s'.threadAt x).run = (s.threadAt x).run ∧ (s'.threadAt x).results = (s.threadAt x).results ∧
    (s'.replyAt x).call = (s.replyAt x).call ∧ (s'.replyAt x).generation = (s.replyAt x).generation

/-! ## The three ends -/

/-- Every slot of `s₀` is that of `s` but for its reply record and its links. -/
private def Linked (s s₀ : State) : Prop := ∀ x, ∃ a n q, s₀.threadAt x =
  { s.threadAt x with reply := a, wait := { s.waitAt x with next := n, prev := q } }

private theorem Linked.reply (h : Linked s s₀) (i : Nat) (f : ReplyRecord → ReplyRecord) :
    Linked s (s₀.modifyReply i f) := fun x => by
  obtain ⟨a, n, q, h⟩ := h x
  rw [State.modifyReply, threadAt_modifyThread]
  split
  · rename_i e; rw [← e.1, h]; exact ⟨_, _, _, rfl⟩
  · exact ⟨a, n, q, h⟩

/-- A write of a reply record that keeps the call and the generation. -/
private theorem reply_same (i : Nat) {f : ReplyRecord → ReplyRecord}
    (hf : ∀ y, (f y).call = y.call ∧ (f y).generation = y.generation) (x : Nat) :
    ((s.modifyReply i f).replyAt x).call = (s.replyAt x).call ∧
      ((s.modifyReply i f).replyAt x).generation = (s.replyAt x).generation := by
  rw [replyAt_modifyReply]
  split
  · rename_i e; rw [e.1]; exact hf _
  · exact ⟨rfl, rfl⟩

/-- The last writes of every end, after ones that end the call of `c`. -/
private theorem wakeTail_endsAt (hf : s.InFlight c) (hl : s₀.threads.length = s.threads.length)
    (hc : s₀.caps = s.caps) (hw : Linked s s₀) (h0 : (s₀.replyAt c).call = .none)
    (ho : ∀ x ≠ c, (s₀.replyAt x).call = (s.replyAt x).call ∧
      (s₀.replyAt x).generation = (s.replyAt x).generation) (r p wake) :
    EndsAt s (wakeTail s₀ c r p wake) c r p wake := by
  have hT := wakeTail_threadAt (s := s₀) (c := c) (hl ▸ lt_length (.inr (by
    rcases hf with h | h <;> rw [h] <;> nofun))) r p wake
  have hcT := (hT c).trans (ite_eq_left rfl)
  obtain ⟨a, n, q, h⟩ := hw c
  refine ⟨hf, threadRef_of_table (congrArg (·.objects) ((wakeTail_frame ..).1.trans hc)),
    congrArg (·.wait.kind) hcT, (congrArg (·.wait.generation) hcT).trans
      (congrArg (·.wait.generation) h), congrArg (·.wait.pause) hcT,
    (congrArg (·.reply.call) hcT).trans h0, ?_, ?_, fun x hx => ?_⟩
  · rw [hcT, h]
  · rw [hcT, h]
  · obtain ⟨a, n, q, h⟩ := hw x
    have hx' := (hT x).trans (ite_eq_right hx)
    have hx'' := hx'.trans h
    exact ⟨congrArg (·.wait.kind) hx'', congrArg (·.wait.generation) hx'',
      congrArg (·.wait.entries) hx'', congrArg (·.run) hx'', congrArg (·.results) hx'',
      (congrArg (·.reply.call) hx').trans (ho x hx).1,
      (congrArg (·.reply.generation) hx').trans (ho x hx).2⟩

/-- The end of a queued call. -/
theorem endQueued_endsAt (hf : s.InFlight c) (r p wake) :
    EndsAt s (s.endQueued c r p wake) c r p wake := by
  obtain ⟨h1, -, -, h4, -, h6⟩ :=
    PropStepLemmas.unlinkQueue_frame s (s.waitAt c).source.slot.toNat c
  have hl : c < s.threads.length := lt_length (.inr (by rcases hf with h | h <;> rw [h] <;> nofun))
  rw [endQueued_eq]
  refine wakeTail_endsAt hf (by simp [h4]) (by simp [h1])
    (Linked.reply (fun x => ⟨_, _, _, unlinkQueue_threadAt ..⟩) _ _) ?_ (fun x hx => ?_) r p wake
  · rw [replyAt_modifyReply, ite_eq_left ⟨rfl, h4 ▸ hl⟩]
  · rw [replyAt_modifyReply, ite_eq_right fun h => hx h.1, h6]; exact ⟨rfl, rfl⟩

/-- The end of a receive. -/
theorem endReceive_endsAt (hf : s.InFlight c) (h : (s.replyAt c).call = .none) (r p wake) :
    EndsAt s (s.endReceive c r p wake) c r p wake := by
  have hs := reply_same (s := s.modifyEndpoint (s.waitAt c).source.slot.toNat fun e =>
    if e.receiver == some c then { e with receiver := none } else e) c
      (f := fun y => { y with slots := none }) fun _ => ⟨rfl, rfl⟩
  rw [EndReceiveLemmas.endReceive_eq]
  refine wakeTail_endsAt hf ?_ ?_ (Linked.reply ?_ _ _) ((hs c).1.trans h) (fun x _ => hs x)
    r p wake
  · simp [State.modifyEndpoint]
  · rfl
  · exact fun x => ⟨_, _, _, rfl⟩

/-- The end of a delivered call that `v` serves, after its withdrawal: the generation of
the reply record is the next one, and `v` serves no call. -/
theorem endTailU_endsAt (hf : s.InFlight c) (ht : s₀.threads = s.threads) (hc : s₀.caps = s.caps)
    (v : Nat) (r p wake) : EndsAt s (endTailU s₀ c v r p wake) c r p wake ∧
      ((endTailU s₀ c v r p wake).replyAt c).generation = (s.replyAt c).generation + 1 ∧
      ((endTailU s₀ c v r p wake).replyAt v).serving = none := by
  have hl : c < s₀.threads.length :=
    ht ▸ lt_length (.inr (by rcases hf with h | h <;> rw [h] <;> nofun))
  have hT : ∀ x, s₀.threadAt x = s.threadAt x := fun x => by rw [State.threadAt, ht]; rfl
  have h1 := replyAt_modifyReply s₀ c fun x => { x with generation := x.generation + 1,
                                                         call := .none }
  generalize hu : (s₀.modifyReply c _) = u at h1
  have h2 := fun x => reply_same (s := u) v (f := fun y => { y with serving := none })
    (fun _ => ⟨rfl, rfl⟩) x
  have hc1 := (h1 c).trans (ite_eq_left ⟨rfl, hl⟩)
  have hr := fun x => (wakeTail_reads (s := u.modifyReply v fun y => { y with serving := none })
    (c := c) (by subst hu; simpa using hl) r p wake x).1
  have he : endTailU s₀ c v r p wake = wakeTail (u.modifyReply v fun y =>
    { y with serving := none }) c r p wake := by subst hu; rfl
  rw [he]
  refine ⟨wakeTail_endsAt hf (by subst hu; simp [ht]) (by subst hu; exact hc)
    (Linked.reply (hu ▸ Linked.reply (fun x => ⟨_, _, _, hT x⟩) _ _) _ _) ((h2 c).1.trans
      (congrArg (·.call) hc1)) (fun x hx => ?_) r p wake, ?_, ?_⟩
  · rw [(h2 x).1, (h2 x).2, h1, ite_eq_right fun h => hx h.1, State.replyAt, hT]; exact ⟨rfl, rfl⟩
  · rw [hr, (h2 c).2, hc1, State.replyAt, hT]; rfl
  · rw [hr, replyAt_modifyReply]
    split
    · rfl
    · rename_i h
      rw [State.replyAt, threadAt_of_le (Nat.le_of_not_lt fun h' => h ⟨rfl, h'⟩)]; rfl

/-! ## The entries -/

/-- A thread with a call waits in it. -/
theorem flight_of_call (hs : s.Sound own) (h : (s.replyAt c).call ≠ .none) : s.InFlight c :=
  .inl ((hs.2.2.1.2.2.2.1 c (lt_of_call hs.1.1 h)).1.1 h)

/-- A thread that waits in no call has none. -/
theorem call_of_kind (hs : s.Sound own) (h : (s.waitAt c).kind ≠ .call) :
    (s.replyAt c).call = .none := Decidable.byContradiction fun hc =>
  h ((hs.2.2.1.2.2.2.1 c (lt_of_call hs.1.1 hc)).1.1 hc)

/-- The end of a delivered call, with what it leaves in the reply records of the caller
and of its server. -/
theorem endDelivered_endsAt (hs : s.Sound own) (hd : (s.replyAt c).call = .delivered)
    {r p wake now} (h : s.endDelivered c r p wake now = .ok s') :
    s'.caps = s.caps ∧ EndsAt s s' c r p wake ∧
      (s'.replyAt c).generation = (s.replyAt c).generation + 1 ∧
      (s'.replyAt (s.serverOf c)).serving = none := by
  have hc : (s.replyAt c).call ≠ .none := by rw [hd]; nofun
  obtain ⟨s₁, h1, -⟩ := IpcEntryLemmas.endDelivered_ok h
  obtain ⟨f1, -, f3, -⟩ := IpcLedgerLemmas.withdrawChain_frame h1
  have hm := (hs.2.2.1.2.2.2.2.2.1 c (lt_of_call hs.1.1 hc)).2 hd
  obtain rfl := Except.ok.inj (h.symm.trans (endDelivered_fwd h1 hm r p wake))
  exact ⟨(wakeTail_frame ..).1.trans f1, endTailU_endsAt (flight_of_call hs hc) f3 f1 ..⟩

/-- A settlement ends the call or the receive of its thread, or finds none. -/
theorem settle_endsAt (hs : s.Sound own) {t : ObjectRef} {o : SettleOutcome} {now : UInt64}
    {a : SettleResult} (h : s.settle t o now = .ok (s', a)) :
    a = .none ∧ s' = s ∧ ¬ s.InFlight t.slot.toNat ∨
      a = .settled ∧ s'.caps = s.caps ∧
        EndsAt s s' t.slot.toNat o.results o.pause o.wakes ∧
        ((s.replyAt t.slot.toNat).call = .delivered →
          (s'.replyAt t.slot.toNat).generation = (s.replyAt t.slot.toNat).generation + 1 ∧
            (s'.replyAt (s.serverOf t.slot.toNat)).serving = none) := by
  obtain ⟨i, hi, h⟩ := IpcEntryLemmas.settle_ok h
  obtain ⟨rfl, hl, -⟩ := resolveThread_ok hi
  generalize t.slot.toNat = c at *
  rcases h with ⟨hc, rfl, rfl⟩ | ⟨hc, hE, rfl⟩ | ⟨hc, hk, rfl, rfl⟩ | ⟨hc, hk, rfl, rfl⟩
  · exact .inr ⟨rfl, (PropStepLemmas.endQueued_frame ..).1,
      endQueued_endsAt (flight_of_call hs (by rw [hc]; nofun)) .., fun h => nomatch hc.symm.trans h⟩
  · obtain ⟨h1, h2, h3⟩ := endDelivered_endsAt hs hc hE
    exact .inr ⟨rfl, h1, h2, fun _ => h3⟩
  · exact .inr ⟨rfl, (wakeTail_frame ..).1, endReceive_endsAt (.inr hk) hc ..,
      fun h => nomatch hc.symm.trans h⟩
  · exact .inl ⟨rfl, rfl, fun hf => hf.elim (fun h => (hs.2.2.1.2.2.2.1 c hl).1.2 h hc) hk⟩

/-- The deletion of a reply capability ends the delivered call that it names, or none. -/
theorem replyDeleted_endsAt (hs : s.Sound own) {t : ObjectRef} {g now : UInt64}
    {a : SettleResult} (h : s.replyDeleted t g now = .ok (s', a)) :
    a = .none ∧ s' = s ∨
      a = .settled ∧ EndsAt s s' t.slot.toNat (some (.status .peerClosed)) none true := by
  obtain ⟨rfl, rfl⟩ | ⟨i, hi, hc, -, h, rfl⟩ := IpcEntryLemmas.replyDeleted_ok h
  · exact .inl ⟨rfl, rfl⟩
  · obtain ⟨rfl, -⟩ := resolveThread_ok hi
    exact .inr ⟨rfl, (endDelivered_endsAt hs hc h).2.1⟩

/-- The receiver of an endpoint waits in a receive and has no call. -/
theorem receiver_waits (hs : s.Sound own) {i v : Nat} (h : (s.endpointAt i).receiver = some v) :
    (s.waitAt v).kind = .receive ∧ (s.replyAt v).call = .none := by
  have hi : i < s.table.capacity .endpoint := by
    rw [← hs.1.1.2.1]
    refine Nat.lt_of_not_le fun hle => ?_
    rw [endpointAt_of_le hle] at h; cases h
  have h1 := hs.2.2.1.2.2.1.1 i hi
  simp only [State.receiverWaitsIn, h, Option.all_some, Bool.and_eq_true, beq_iff_eq] at h1
  have hk := h1.1.1.1.1.1.2
  exact ⟨hk, call_of_kind hs (by rw [hk]; nofun)⟩

/-- A step of the drain of an endpoint ends the wait that `drained?` finds, or finds none. -/
theorem drainStep_endsAt (hs : s.Sound own) {ep : ObjectRef} {now : UInt64} {a : DrainResult}
    (h : s.drainStep ep now = .ok (s', a)) :
    (∃ b, a = .drained b) ∧ s' = s ∨
      a = .more ∧ ∃ c, drained? s ep = some c ∧
        EndsAt s s' c (some (.status .peerClosed)) none true := by
  obtain ⟨i, hi, h⟩ := IpcEntryLemmas.drainStep_ok h
  obtain rfl : i = ep.slot.toNat := by
    unfold State.resolveEndpoint at hi; split at hi <;> simp_all
  unfold drained?
  rcases h with ⟨c, hr, rfl, rfl⟩ | ⟨c, hr, hf, rfl, rfl⟩ | ⟨c, hr, hf, hv, hE, rfl⟩ |
    ⟨hr, hf, hv, rfl, rfl⟩
  · obtain ⟨hk, hc⟩ := receiver_waits hs hr
    exact .inr ⟨rfl, c, by simp only [hr], endReceive_endsAt (.inr hk) hc ..⟩
  · exact .inr ⟨rfl, c, by simp only [hr, hf],
      endQueued_endsAt (.inl (first_queued hs hf).2.2.1) ..⟩
  · refine .inr ⟨rfl, c, by simp only [hr, hf, hv], (endDelivered_endsAt hs ?_ hE).2.1⟩
    unfold State.servedCall? at hv
    dsimp only at hv
    split at hv
    · split at hv <;> simp_all
    · cases hv
  · exact .inl ⟨⟨_, rfl⟩, rfl⟩

/-- A reply ends the call that its capability names. -/
theorem reply_endsAt (hs : s.Sound own) {p : Party} {k : UInt64} {w : Words} {now : UInt64}
    {f : Found} {a : Results} (hf : s.caps.lookupFor p.process k .reply = .ok f)
    (h : s.reply p k w now = .ok (s', a)) :
    EndsAt s s' f.object.slot.toNat (some (.replied w)) none true := by
  have hk := (StepFrameLemmas.reply_framed h).1
  obtain ⟨g, s₁, a, hg, hc, -, h1, -, rfl, -⟩ := IpcEntryLemmas.reply_ok h
  obtain rfl := Except.ok.inj (hf.symm.trans hg)
  obtain ⟨f1, -, f3, -⟩ := IpcLedgerLemmas.withdrawChain_frame h1
  have hE := (endTailU_endsAt (flight_of_call hs (by rw [hc]; nofun)) f3 f1 p.thread.slot.toNat
    (some (.replied w)) none true).1
  rw [← replyTail_eq] at hE
  exact ⟨hE.flight, (IpcDeliverLemmas.reads_of_threadsKept hk).2.1, hE.kind, hE.gen, hE.pause,
    hE.call, hE.run, hE.results, hE.other⟩

end Krepi.Proofs.Ipc.Refinement.EndFatesLemmas
