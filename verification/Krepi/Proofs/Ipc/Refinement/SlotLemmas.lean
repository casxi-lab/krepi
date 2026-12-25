module

public import Krepi.Proofs.Ipc.Refinement.RelationLemmas
public import Krepi.Statements.Ipc.Assumptions
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Objects.Refinement.BasicLemmas

/-!
# IPC: one thread slot of the relation

What `SlotRepr` says of the three records of a thread slot, and how it is moved
by the writes of the entries. `slotRepr_iff` ties it to the clauses of the
relation of the statements. A slot that shows a call, a wait or a scheduling
state has its own record, and is live (`calling`, `waiting`, `running`); of a
live thread the code reads the record of the state (`replyFor`, `waitFor`). The
moves are the write of the reply record (`setReply`), the end of a wait
(`ended`), its beginning (`begun`), the delivery of a queued call (`delivered`)
and the links in the queue of an endpoint (`links`).
-/

@[expose] public section

open Aeneas
open Aeneas.Std (U32 U64)
open KrepiGen.Ipc
open Krepi.Spec.Ipc
open Krepi.Spec.Objects (ObjectRef)
open Krepi.Statements (word32 word64)
open Krepi.Statements.Ipc
open Krepi.Statements.Ipc.Objects (refOf)
open Krepi.Statements.Ipc.Caps (entryRefOf)
open Krepi.Proofs.Objects.Refinement (word32_inj word64_inj)

namespace Krepi.Proofs.Ipc.Refinement.RelationLemmas

/-! ## Values -/

theorem refOf_inj {a b : objects.ObjectRef} : refOf a = refOf b ↔ a = b := by
  obtain ⟨p, i, g⟩ := a; obtain ⟨p', i', g'⟩ := b
  simp only [refOf, ObjectRef.mk.injEq, objects.ObjectRef.mk.injEq, word32_inj, word64_inj]

/-- The next generation of the code is that of the specification. -/
theorem word64_succ {a b : U64} (h : a.val = b.val + 1) : word64 a = word64 b + 1 := by
  rw [word64, h, UInt64.ofNat_add]; rfl

theorem clear_call (r : ReplyRecord) : (clear r).call = r.call := by
  unfold clear; split <;> rfl

/-- A reply record of the code stands for `r`, field by field: a call that is not
queued has no badge, no words and no transfer. -/
theorem replyVal_iff {x : ipc.Reply} {r : ReplyRecord} : replyVal x = clear r ↔
    word64 x.generation = r.generation ∧ callOf x.call = r.call ∧
      (x.receive.map fun v => (word64 v.reply, word64 v.transfer)) = r.slots ∧
      x.serving.map (·.val) = r.serving ∧
      (word64 x.badge, wordsOf x.message, x.transfer.map queuedTransferOf) =
        if r.call = .queued then (r.badge, r.words, r.transfer) else (0, ⟨0, 0⟩, none) := by
  obtain ⟨_, k, _, _, _, _, _⟩ := r
  by_cases hc : k = .queued <;>
    simp only [clear, replyVal, hc, ↓reduceIte, ReplyRecord.mk.injEq, Prod.mk.injEq] <;> tauto

/-- `norm` compares the call, the links of a queued call, and the rest. -/
theorem norm_eq {a b : ThreadSlot} : norm a = norm b ↔ clear a.reply = clear b.reply ∧
    dropLinks a.reply.call a.wait = dropLinks b.reply.call b.wait ∧ a.run = b.run := by
  obtain ⟨⟨_, ca, _, _, _, _, _⟩, ⟨_, _, _, _, _, _, _, _⟩, _, _⟩ := a
  obtain ⟨⟨_, cb, _, _, _, _, _⟩, ⟨_, _, _, _, _, _, _, _⟩, _, _⟩ := b
  cases ca <;> cases cb <;>
    simp only [norm, clear, dropLinks, reduceCtorEq, ↓reduceIte, ThreadSlot.mk.injEq,
      ReplyRecord.mk.injEq, WaitRecord.mk.injEq, false_and, and_false, and_true, true_and,
      and_assoc]

/-- The links count less, the fewer calls are queued. -/
theorem dropLinks_mono {c c' : CallState} {a b : WaitRecord} (hc : c' = .queued → c = .queued)
    (h : dropLinks c a = dropLinks c b) : dropLinks c' a = dropLinks c' b := by
  by_cases h' : c' = .queued
  · rwa [h', ← hc h']
  · by_cases hq : c = .queued <;> simp only [dropLinks, h', hq, ↓reduceIte] at h ⊢ <;>
      simp only [h]

variable {I : ipc.Ipc} {c : ipc.IpcCopies} {w : waits.Waits} {wc : waits.WaitCopies}
  {q : scheduler.RunQueues} {s : State} {sets : objects.ObjectRef → List ObjectRef}
  {own : ObjectRef} {live : Bool} {x x' : ipc.Reply} {y : waits.WaitRecord}
  {z : objects.ObjectRef × scheduler.RunState} {u : ThreadSlot} {r : objects.ObjectRef}

/-- `SlotRepr` at the records of the code, by the clauses of the statements. -/
theorem slotRepr_iff {i : Nat} :
    SlotRepr (endpointsOf w wc) (s.threadRef i) (threadLive s i) (rawReply I c i) (waitView w wc i)
      (runView q i) (s.threadAt i) ↔
    norm (readThread I c w wc q s i) = norm (s.threadAt i) ∧
      (let x := (readThread I c w wc q s i).reply;
        x.call ≠ .queued → x.badge = 0 ∧ x.words = ⟨0, 0⟩ ∧ x.transfer = none) ∧
      ((s.waitAt i).kind ≠ .none → refOf (rawState q i).thread = s.threadRef i ∧
        (rawState q i).state = .Blocked ∧ (rawWait w wc i).wait.form = .Six ∧
        (s.waitAt i).pause = none) ∧
      ((s.waitAt i).kind = .call ∨ (s.waitAt i).kind = .receive →
        (rawWait w wc i).wait.source.isSome ∧
          ((rawWait w wc i).wait.entries.val.getD 0 none).isSome) := by
  have hc : ∀ a b : ReplyRecord, a = clear b ↔ clear a = clear b ∧
      (a.call ≠ .queued → a.badge = 0 ∧ a.words = ⟨0, 0⟩ ∧ a.transfer = none) := by
    rintro ⟨_, ca, _, _, _, _, _⟩ ⟨_, cb, _, _, _, _, _⟩
    cases ca <;> cases cb <;> simp [clear] <;> tauto
  rw [norm_eq, readThread_reply, readThread_wait, readThread_run]
  constructor
  · intro h
    have hr := (hc _ _).1 h.reply
    have hq := congrArg ReplyRecord.call h.reply
    rw [clear_call] at hq
    exact ⟨⟨hr.1, hq ▸ h.wait, h.run⟩, hr.2, h.code, h.record⟩
  · rintro ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩
    have hr := (hc _ _).2 ⟨h1, h4⟩
    have hq := congrArg ReplyRecord.call hr
    rw [clear_call] at hq
    exact ⟨hr, hq ▸ h2, h3, h5, h6⟩

/-! ## Reads -/

namespace SlotRepr

/-- A slot with a call is live and has its own reply record. -/
theorem calling (h : SlotRepr sets own live x y z u) (hc : u.reply.call ≠ .none) :
    live = true ∧ refOf x.thread = own ∧ replyVal x = clear u.reply := by
  have hr := h.reply
  unfold readReply at hr
  split at hr
  · rename_i ho; exact ⟨ho.2, ho.1, hr⟩
  · exact absurd (by rw [← clear_call, ← hr]; rfl) hc

/-- A slot with a wait is live and has its own wait record. -/
theorem waiting (h : SlotRepr sets own live x y z u) (hk : u.wait.kind ≠ .none) :
    live = true ∧ refOf y.wait.thread = own ∧
      dropLinks u.reply.call (waitVal sets y) = dropLinks u.reply.call u.wait := by
  have hw := h.wait
  unfold readWait at hw
  split at hw
  · rename_i ho; exact ⟨ho.2, ho.1, hw⟩
  · refine absurd ?_ hk
    have := congrArg WaitRecord.kind hw
    unfold dropLinks at this
    split at this <;> exact this.symm

/-- Of a queued call the two records are those of the state, links and all. -/
theorem queued (h : SlotRepr sets own live x y z u) (hc : u.reply.call = .queued)
    (hk : u.wait.kind ≠ .none) : replyVal x = u.reply ∧ waitVal sets y = u.wait := by
  have h1 := (h.calling (by rw [hc]; nofun)).2.2
  have h2 := (h.waiting hk).2.2
  simp only [clear, dropLinks, hc, ↓reduceIte] at h1 h2
  exact ⟨h1, h2⟩

/-- A thread that is running or ready is live, and does not wait. -/
theorem running (h : SlotRepr sets own live x y z u) (hr : u.run ≠ .blocked) :
    live = true ∧ refOf z.1 = own ∧ runOf z.2 = u.run ∧ u.wait.kind = .none := by
  have hz := h.run
  unfold readRun at hz
  split at hz
  · rename_i ho
    exact ⟨ho.2, ho.1, hz, Decidable.byContradiction fun hk =>
      hr (by rw [← hz, (h.code hk).2.1]; rfl)⟩
  · exact absurd hz.symm hr

/-- The reply record that the code reads for the live thread `r`. -/
theorem replyFor (h : SlotRepr sets (refOf r) true x y z u) :
    let v := if refOf x.thread = refOf r then x else { FRESH with thread := r }
    v.thread = r ∧ replyVal v = clear u.reply := by
  have hr := h.reply
  unfold readReply at hr
  by_cases ho : refOf x.thread = refOf r <;>
    simp only [ho, and_true, ↓reduceIte] at hr ⊢
  · exact ⟨refOf_inj.1 ho, hr⟩
  · exact ⟨trivial, hr⟩

/-- The wait that the code reads for the live thread `r`. -/
theorem waitFor (h : SlotRepr sets (refOf r) true x (waitView w wc r.slot.val) z u) :
    let v := Krepi.Statements.Ipc.waitFor w wc r
    kindVal sets v = u.wait.kind ∧ (v.source.map refOf).getD ⟨0, 0, 0⟩ = u.wait.source ∧
      v.entries.val.filterMap (·.map entryRefOf) = u.wait.entries ∧
      word64 v.generation = u.wait.generation ∧ word64 v.deadline = u.wait.deadline ∧
      v.pause.map entryRefOf = u.wait.pause := by
  have hv : dropLinks .none (waitVal sets ⟨Krepi.Statements.Ipc.waitFor w wc r, UNLINKED⟩) =
      dropLinks .none u.wait := by
    rw [← dropLinks_mono (c' := .none) nofun h.wait]
    unfold readWait Krepi.Statements.Ipc.waitFor
    by_cases ho : refOf (rawWait w wc r.slot.val).wait.thread = refOf r <;>
      simp only [waitView, bare, ho, and_true, ↓reduceIte] <;> rfl
  exact ⟨congrArg WaitRecord.kind hv, congrArg WaitRecord.source hv, congrArg WaitRecord.entries hv,
    congrArg WaitRecord.generation hv, congrArg WaitRecord.deadline hv,
    congrArg WaitRecord.pause hv⟩

/-- A slot that is not live stands for a fresh one, whatever the records hold. -/
theorem fresh : SlotRepr sets own false x y z .fresh := by
  refine ⟨?_, ?_, ?_, nofun, nofun⟩ <;>
    simp only [readReply, readWait, readRun, Bool.false_eq_true, and_false, ↓reduceIte] <;> rfl

/-! ## Moves -/

/-- The write of the reply record, which queues no call. -/
theorem setReply (h : SlotRepr sets own live x y z u) {r' : ReplyRecord} (hl : live = true)
    (hx : refOf x'.thread = own) (hr : replyVal x' = clear r')
    (hq : r'.call = .queued → u.reply.call = .queued) :
    SlotRepr sets own live x' y z { u with reply := r' } :=
  ⟨by simp only [readReply, hx, hl, and_self, ↓reduceIte, hr], dropLinks_mono hq h.wait, h.run,
    h.code, h.record⟩

/-- The end of a wait: a pause `p`, the results `a`, and the thread ready when
`b`. A queued call has left its queue before. -/
theorem ended (h : SlotRepr sets own live x y z u) (hk : u.wait.kind ≠ .none)
    (hc : u.reply.call ≠ .queued) (p : Option capabilities.EntryRef) (b : Bool)
    (a : Option Results) :
    SlotRepr sets own live x { y with wait := { y.wait with kind := .None, pause := p } }
      (if b then (z.1, .Ready) else z)
      { u with
        wait := { u.wait with kind := .none, pause := p.map entryRefOf, prev := none, next := none }
        run := if b then .ready else u.run
        results := a } := by
  obtain ⟨hl, hy, hw⟩ := h.waiting hk
  refine ⟨h.reply, ?_, ?_, fun hn => absurd rfl hn, ?_⟩
  · simp only [dropLinks, hc, ↓reduceIte] at hw
    simp only [dropLinks, hc, ↓reduceIte, readWait, hy, hl, and_self]
    exact congrArg (fun a : WaitRecord =>
      { a with kind := .none, pause := p.map entryRefOf }) hw
  · cases b
    · exact h.run
    · simp only [↓reduceIte, readRun, (h.code hk).1, hl, and_self]; rfl
  · rintro (hn | hn) <;> cases hn

/-- The delivery of a queued call, which drops the source of its transfer. -/
theorem delivered (h : SlotRepr sets own live x y z u) (hk : u.wait.kind = .call) :
    SlotRepr sets own live x
      { y with wait := { y.wait with
        entries := Std.Array.make 2#usize [y.wait.entries.val.getD 0 none, none] } } z
      { u with wait := { u.wait with entries := u.wait.entries.take 1 } } := by
  have hn : u.wait.kind ≠ .none := by rw [hk]; nofun
  obtain ⟨hl, hy, hw⟩ := h.waiting hn
  obtain ⟨hs, he⟩ := h.record (.inl hk)
  have hf := congrArg WaitRecord.entries (dropLinks_mono (c' := .none) nofun hw)
  have hv : [y.wait.entries.val.getD 0 none, none].filterMap (·.map entryRefOf) =
      u.wait.entries.take 1 := by
    rw [show u.wait.entries = _ from hf.symm]
    simp only [dropLinks, reduceCtorEq, ↓reduceIte, waitVal]
    match hm : y.wait.entries.val with
    | [] => rw [hm] at he; cases he
    | none :: _ => rw [hm] at he; cases he
    | some e :: tl => rfl
  refine ⟨h.reply, ?_, h.run, h.code, fun _ => ⟨hs, he⟩⟩
  have hv := congrArg (fun es => { waitVal sets y with entries := es }) hv
  simp only [readWait, hy, hl, and_self, ↓reduceIte]
  refine (congrArg (dropLinks _) hv).trans ?_
  by_cases hc : u.reply.call = .queued <;> simp only [dropLinks, hc, ↓reduceIte] at hw ⊢ <;>
    exact congrArg (fun a : WaitRecord => { a with entries := u.wait.entries.take 1 }) hw

/-- The links in the queue of an endpoint. The relation reads them of a queued
call alone, whose record is then its own: nothing is asked of the slot, which may
be that of a neighbour that is not live. -/
theorem links (h : SlotRepr sets own live x y z u)
    (hq : u.reply.call = .queued → u.wait.kind ≠ .none) (l : waits.Links) {p n : Option Nat}
    (hl : u.reply.call = .queued → y.queue.prev.map (·.val) = u.wait.prev →
      y.queue.next.map (·.val) = u.wait.next → l.prev.map (·.val) = p ∧ l.next.map (·.val) = n) :
    SlotRepr sets own live x { y with queue := l } z
      { u with wait := { u.wait with prev := p, next := n } } := by
  refine ⟨h.reply, ?_, h.run, h.code, h.record⟩
  by_cases hc : u.reply.call = .queued
  · obtain ⟨hv, hy, hw⟩ := h.waiting (hq hc)
    simp only [dropLinks, hc, ↓reduceIte] at hw
    obtain ⟨rfl, rfl⟩ := hl hc (congrArg WaitRecord.prev hw) (congrArg WaitRecord.next hw)
    simp only [dropLinks, hc, ↓reduceIte, readWait, hy, hv, and_self]
    exact congrArg (fun a : WaitRecord => { a with
      prev := l.prev.map fun i : U32 => i.val, next := l.next.map fun i : U32 => i.val }) hw
  · have hw := h.wait
    simp only [dropLinks, hc, ↓reduceIte] at hw ⊢
    rw [← hw]
    unfold readWait
    split <;> rfl

end SlotRepr

/-- The record of a wait that `waits::begin` begins, as `bare` shows it. -/
def begunWait (th : objects.ObjectRef) (kind : waits.IpcWait) (ep : objects.ObjectRef)
    (entry : capabilities.EntryRef) (tr : Option capabilities.EntryRef) (g dl : U64) :
    waits.WaitRecord where
  wait :=
    { thread := th, kind := ipcKindOf kind, source := some ep,
      entries := Std.Array.make 2#usize [some entry, tr], generation := g, deadline := dl,
      form := .Six, pause := none, direct := UNLINKED, deadlines := UNLINKED }
  queue := UNLINKED

/-- A wait that begins and stops its thread, with the links `l` of a call that
joins a queue: the three records at once. -/
theorem SlotRepr.begun {th a ep : objects.ObjectRef} {kind : waits.IpcWait} {k : WaitKind}
    {entry : capabilities.EntryRef} {tr : Option capabilities.EntryRef} {g dl : U64}
    {r' : ReplyRecord} {n : UInt64} (l : waits.Links) (res : Option Results) (hl : live = true)
    (hx : refOf x.thread = own) (hr : replyVal x = clear r') (ho : refOf th = own)
    (hz : refOf a = own) (hk : kind = .Call ∧ k = .call ∨ kind = .Receive ∧ k = .receive)
    (hg : word64 g = n) :
    SlotRepr sets own live x { begunWait th kind ep entry tr g dl with queue := l } (a, .Blocked)
      ⟨r', ⟨k, refOf ep, entryRefOf entry :: (tr.map entryRefOf).toList, n, word64 dl, none,
        l.prev.map (·.val), l.next.map (·.val)⟩, .blocked, res⟩ := by
  refine ⟨?_, ?_, ?_, fun _ => ⟨hz, rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩
  · simp only [readReply, hx, hl, and_self, ↓reduceIte, hr]
  · have hv : waitVal sets { begunWait th kind ep entry tr g dl with queue := l } =
        ⟨k, refOf ep, entryRefOf entry :: (tr.map entryRefOf).toList, n, word64 dl, none,
          l.prev.map (·.val), l.next.map (·.val)⟩ := by
      subst hg
      rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases tr <;> rfl
    simp only [readWait, begunWait, ho, hl, and_self, ↓reduceIte]
    exact congrArg _ hv
  · simp only [readRun, hz, hl, and_self, ↓reduceIte]; rfl

end Krepi.Proofs.Ipc.Refinement.RelationLemmas
