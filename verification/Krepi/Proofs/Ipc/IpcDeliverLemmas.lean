module

public import Krepi.SpecProperties.Ipc.Invariants
import Mathlib.Util.CountHeartbeats
public import Krepi.Proofs.Capabilities.RemoveLemmas
import Krepi.Proofs.Capabilities.CapTableLemmas
import Krepi.Proofs.Capabilities.CapFrameLemmas
import Krepi.Proofs.Capabilities.PlaceLemmas
import Krepi.Proofs.Capabilities.PlaceLinkLemmas
import Krepi.Proofs.Capabilities.InstallLemmas
import Krepi.Proofs.Capabilities.ReserveLemmas
import Krepi.Proofs.Capabilities.CommitLemmas
import Krepi.Proofs.Capabilities.CloseLemmas
import Krepi.Proofs.Objects.TableLemmas
public import Krepi.Proofs.Ipc.IpcStateLemmas
import Krepi.Proofs.Ipc.IpcLedgerLemmas
import Krepi.Proofs.Ipc.EntryLemmas

/-!
# IPC: the delivery of a call

The delivery that `call` and `receive` share (`State.deliver`), by what it
writes, for any caller slot `c` and receiver slot `r` of the pool:

- the reads of a thread slot through the updates of the state
  (`replyAt_modifyThread`, `modifyWait_waitAt`, `setRun_run`, ...);
- the capability side (`deliverCaps`) keeps the thread pool of the object
  table (`ThreadsKept`, `deliverCaps_kept`), and every entry after it is
  unreserved and either an entry before it kept but for its links and
  `moving`, an entry that is not a reply capability, or the new reply
  capability (`deliverCaps_entries`);
- the thread slots of the caller and the receiver (`deliver_threadAt`) and
  the new loan (`deliver_lentAt`);
- in any later state whose fields agree: `RepliesHeld`
  (`deliver_repliesHeld`), `TransfersCommitted`
  (`deliver_transfersCommitted`), `ServingMatches`
  (`deliver_servingMatches`) and `LoansFollowCalls`
  (`deliver_loansFollowCalls`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Ipc.IpcDeliverLemmas

open Krepi.Spec.Ipc
open Krepi.Spec.Objects (ObjectRef ObjectTable Pool Slot QuotaRecord ObjectError Item)
open Krepi.Spec.Capabilities (Entry EntryRef)
open Krepi.Proofs.Capabilities.RemoveLemmas (Keep keep_refl Kept kept_rmState rmState)
open Krepi.Proofs.Capabilities.CapTableLemmas (entry?_setEntry)
open Krepi.Proofs.Ipc.IpcStateLemmas

local notation "CState" => Krepi.Spec.Capabilities.State

/-! ## Reads of a thread slot through an update -/

theorem replyAt_modifyThread (s : State) (i : Nat) (f : ThreadSlot → ThreadSlot) (x : Nat) :
    (s.modifyThread i f).replyAt x =
      if x = i ∧ i < s.threads.length then (f (s.threadAt i)).reply else s.replyAt x := by
  simp only [State.replyAt, threadAt_modifyThread]; split <;> rfl

theorem waitAt_modifyThread (s : State) (i : Nat) (f : ThreadSlot → ThreadSlot) (x : Nat) :
    (s.modifyThread i f).waitAt x =
      if x = i ∧ i < s.threads.length then (f (s.threadAt i)).wait else s.waitAt x := by
  simp only [State.waitAt, threadAt_modifyThread]; split <;> rfl

theorem run_modifyThread (s : State) (i : Nat) (f : ThreadSlot → ThreadSlot) (x : Nat) :
    ((s.modifyThread i f).threadAt x).run =
      if x = i ∧ i < s.threads.length then (f (s.threadAt i)).run else (s.threadAt x).run := by
  simp only [threadAt_modifyThread]; split <;> rfl

@[simp] theorem modifyWait_replyAt (s : State) (i : Nat) (f : WaitRecord → WaitRecord) (x : Nat) :
    (s.modifyWait i f).replyAt x = s.replyAt x := by
  rw [State.modifyWait, replyAt_modifyThread]; split <;> simp_all [State.replyAt]

@[simp] theorem modifyWait_run (s : State) (i : Nat) (f : WaitRecord → WaitRecord) (x : Nat) :
    ((s.modifyWait i f).threadAt x).run = (s.threadAt x).run := by
  rw [State.modifyWait, run_modifyThread]; split <;> simp_all

theorem modifyWait_waitAt (s : State) (i : Nat) (f : WaitRecord → WaitRecord) (x : Nat) :
    (s.modifyWait i f).waitAt x = if x = i ∧ i < s.threads.length then f (s.waitAt i) else s.waitAt x := by
  rw [State.modifyWait, waitAt_modifyThread]; rfl

@[simp] theorem modifyReply_waitAt (s : State) (i : Nat) (f : ReplyRecord → ReplyRecord) (x : Nat) :
    (s.modifyReply i f).waitAt x = s.waitAt x := by
  rw [State.modifyReply, waitAt_modifyThread]; split <;> simp_all [State.waitAt]

@[simp] theorem modifyReply_run (s : State) (i : Nat) (f : ReplyRecord → ReplyRecord) (x : Nat) :
    ((s.modifyReply i f).threadAt x).run = (s.threadAt x).run := by
  rw [State.modifyReply, run_modifyThread]; split <;> simp_all

theorem modifyReply_replyAt (s : State) (i : Nat) (f : ReplyRecord → ReplyRecord) (x : Nat) :
    (s.modifyReply i f).replyAt x = if x = i ∧ i < s.threads.length then f (s.replyAt i) else s.replyAt x := by
  rw [State.modifyReply, replyAt_modifyThread]; rfl

@[simp] theorem setRun_replyAt (s : State) (i : Nat) (r : RunState) (x : Nat) :
    (s.modifyThread i fun t => { t with run := r }).replyAt x = s.replyAt x := by
  rw [replyAt_modifyThread]; split <;> simp_all [State.replyAt]

@[simp] theorem setRun_waitAt (s : State) (i : Nat) (r : RunState) (x : Nat) :
    (s.modifyThread i fun t => { t with run := r }).waitAt x = s.waitAt x := by
  rw [waitAt_modifyThread]; split <;> simp_all [State.waitAt]

theorem setRun_run (s : State) (i : Nat) (r : RunState) (x : Nat) :
    ((s.modifyThread i fun t => { t with run := r }).threadAt x).run =
      if x = i ∧ i < s.threads.length then r else (s.threadAt x).run := by
  rw [run_modifyThread]

@[simp] theorem complete_replyAt (s : State) (i : Nat) (r : Option Results) (p : Option EntryRef)
    (x : Nat) : (s.complete i r p).replyAt x = s.replyAt x := by
  rw [State.complete, replyAt_modifyThread]; split <;> simp_all [State.replyAt]

@[simp] theorem complete_run (s : State) (i : Nat) (r : Option Results) (p : Option EntryRef)
    (x : Nat) : ((s.complete i r p).threadAt x).run = (s.threadAt x).run := by
  rw [State.complete, run_modifyThread]; split <;> simp_all

theorem complete_waitAt (s : State) (i : Nat) (r : Option Results) (p : Option EntryRef) (x : Nat) :
    (s.complete i r p).waitAt x = if x = i ∧ i < s.threads.length then
      { s.waitAt i with kind := .none, pause := p, prev := none, next := none } else s.waitAt x := by
  rw [State.complete, waitAt_modifyThread]; rfl

/-! ## The thread pool of the object table -/

/-- Two object tables with the same capacities, pool numbers and thread pool:
all that the state of this component reads of its table. -/
def ThreadsKept (o o' : ObjectTable) : Prop :=
  o'.caps = o.caps ∧ o'.first = o.first ∧ ∀ j, o'.slot? .thread j = o.slot? .thread j

theorem threadsKept_refl (o : ObjectTable) : ThreadsKept o o := ⟨rfl, rfl, fun _ => rfl⟩

theorem ThreadsKept.trans {o o' o'' : ObjectTable} (h : ThreadsKept o o') (h' : ThreadsKept o' o'') :
    ThreadsKept o o'' :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, fun j => (h'.2.2 j).trans (h.2.2 j)⟩

theorem threadsKept_setSlot (o : ObjectTable) {q : Pool} (hq : q ≠ .thread) (i : Nat) (x : Slot) :
    ThreadsKept o (o.setSlot q i x) :=
  ⟨by simp, by simp, fun _ => Krepi.Proofs.Objects.slot?_setSlot_ne _ (Or.inl (Ne.symm hq))⟩

/-- The reads of the state of this component from a table with the same
thread pool. -/
theorem reads_of_threadsKept {s s' : State} (h : ThreadsKept s.table s'.table) :
    s'.threadCapacity = s.threadCapacity ∧ s'.threadRef = s.threadRef ∧ s'.ownerOf = s.ownerOf ∧
      s'.liveThread = s.liveThread ∧ s'.table.capacity .endpoint = s.table.capacity .endpoint ∧
      s'.caps.slots = s.caps.slots := by
  obtain ⟨hc, hf, hs⟩ := h
  simp only [State.table] at hc hf hs
  refine ⟨by simp [State.threadCapacity, State.table, ObjectTable.capacity, hc], ?_, ?_, ?_,
    by simp [State.table, ObjectTable.capacity, hc],
    by simp [Krepi.Spec.Capabilities.State.slots, hc]⟩
  · funext i
    simp [State.threadRef, State.table, Krepi.Spec.BudgetLedger.threadRef, ObjectTable.number,
      ObjectTable.numberNat, hf, hs]
  · funext i; simp [State.ownerOf, State.table, hs]
  · have hr : ∀ r, s'.caps.objects.resolve r .thread = s.caps.objects.resolve r .thread := by
      intro r
      unfold ObjectTable.resolve
      simp only [Krepi.Spec.Objects.Kind.pool?]
      rw [show s'.caps.objects.numberNat .thread = s.caps.objects.numberNat .thread by
        simp [ObjectTable.numberNat, hf], hs]
    funext r
    simp only [State.liveThread, State.table, hr]

/-- A quota entry on the record of a process slot keeps the thread pool and
the tables. -/
theorem withRecord_kept {s s' : CState} {p : Nat} {f : QuotaRecord → Except ObjectError QuotaRecord}
    (h : s.withRecord p f = .ok s') : ThreadsKept s.objects s'.objects ∧ s'.tables = s.tables := by
  obtain ⟨sl, r', -, -, rfl⟩ := Krepi.Proofs.Capabilities.CapFrameLemmas.withRecord_ok h
  exact ⟨threadsKept_setSlot _ (by decide) _ _, rfl⟩

theorem release_kept {s s' : CState} {q : Pool} {r : ObjectRef} {item : Item} (hq : q ≠ .thread)
    (h : s.release q r item = .ok s') : ThreadsKept s.objects s'.objects ∧ s'.tables = s.tables := by
  unfold Krepi.Spec.Capabilities.State.release at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i sl' c' _
  dsimp only at h
  have h1 : ThreadsKept s.objects ((s.objects.setSlot q r.slot.toNat sl').setCounts q c') :=
    (threadsKept_setSlot _ hq _ _).trans ⟨rfl, rfl, fun _ => by simp⟩
  split at h
  · split at h
    · cases h; exact ⟨h1.trans ⟨rfl, rfl, fun _ => rfl⟩, rfl⟩
    · cases h
  · split at h
    · obtain ⟨hk, ht⟩ := withRecord_kept h
      exact ⟨h1.trans hk, ht⟩
    · cases h
  · cases h

theorem dropCount_kept {s s' : CState} {e : Entry} (h : s.dropCount e = .ok s') :
    ThreadsKept s.objects s'.objects ∧ s'.tables = s.tables := by
  unfold Krepi.Spec.Capabilities.State.dropCount at h
  split at h
  · cases h; exact ⟨threadsKept_refl _, rfl⟩
  · rename_i q hpq _
    split at h
    · split at h
      · rename_i item hi
        dsimp only at h
        split at h
        · have hqt : q ≠ .thread := by
            intro hqt; subst hqt
            cases hk : e.kind <;>
              simp_all [Krepi.Spec.Capabilities.releasedItem?, Krepi.Spec.Objects.Kind.pool?]
          have := release_kept hqt h
          exact this
        · cases h; exact ⟨threadsKept_refl _, rfl⟩
      · cases h; exact ⟨threadsKept_refl _, rfl⟩
    · cases h; exact ⟨threadsKept_refl _, rfl⟩
  · cases h; exact ⟨threadsKept_refl _, rfl⟩

/-! ## The entries of the tables -/

/-- `place` keeps the thread pool; each entry after it is the entry before it
kept, or the new one at its slot with the fields of the capability. -/
theorem place_entries {s s' : CState} {proc : ObjectRef} {i : Nat}
    {c : Krepi.Spec.Capabilities.Capability} {parent R : EntryRef}
    (h : s.place proc i c parent = .ok (s', R)) :
    ThreadsKept s.objects s'.objects ∧ ∀ q j y, s'.entry? q j = some y →
      (¬(q = proc.slot.toNat ∧ j = i) ∧ ∃ x, s.entry? q j = some x ∧ Keep x y) ∨
        (q = proc.slot.toNat ∧ j = i ∧ y.state = c.state ∧ y.epoch = proc.generation ∧
          y.kind = c.kind ∧ y.rights = c.rights ∧ y.object = c.object ∧ y.badge = c.badge) := by
  obtain ⟨-, ht, -, sl, r', -, -, ho⟩ := Krepi.Proofs.Capabilities.PlaceLinkLemmas.place_after h
  refine ⟨ho ▸ threadsKept_setSlot _ (by decide) _ _, fun q j y hy => ?_⟩
  have hk : Kept (s.setEntry proc.slot.toNat i (Krepi.Proofs.Capabilities.PlaceLemmas.placed s proc i c
      (Krepi.Proofs.Capabilities.PlaceLinkLemmas.prevOf s parent)))
      (Krepi.Proofs.Capabilities.PlaceLinkLemmas.linked s proc i c parent) := by
    unfold Krepi.Proofs.Capabilities.PlaceLinkLemmas.linked
    refine Kept.update (Kept.update (Kept.refl _) fun _ => ?_) fun _ => ?_ <;>
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [Krepi.Proofs.Capabilities.CapFrameLemmas.entry?_of_tables ht] at hy
  obtain ⟨x, hx, k, -⟩ := hk.entry' hy
  rw [entry?_setEntry] at hx
  split at hx
  · rename_i hc
    cases hx
    exact Or.inr ⟨hc.1, hc.2.1, k.1, k.2.2.1, k.2.2.2.1, k.2.2.2.2.1, k.2.2.2.2.2.2.1,
      k.2.2.2.2.2.2.2.1⟩
  · rename_i hn
    exact Or.inl ⟨fun hq => hn ⟨hq.1, hq.2, by rw [hq.1, hq.2] at hx; rw [hx]; rfl⟩, x, hx, k⟩

/-- `remove` keeps the thread pool; each entry after it is the entry before it
kept, or a deleted one. -/
theorem remove_entries {s s' : CState} {p i : Nat} (h : s.remove p i = .ok s') :
    ThreadsKept s.objects s'.objects ∧ ∀ q j y, s'.entry? q j = some y →
      (∃ x, s.entry? q j = some x ∧ Keep x y) ∨ (y.kind = .process ∧ y.reserved = false) := by
  rcases Krepi.Proofs.Capabilities.RemoveLemmas.remove_ok h with ⟨e, -, -, s3, h3, h4⟩ | ⟨rfl, -⟩
  · obtain ⟨k3, t3⟩ := withRecord_kept h3
    obtain ⟨k4, t4⟩ := dropCount_kept h4
    have ho : ((rmState s p i e).setEntry p i e.deleted).objects = s.objects :=
      (kept_rmState s p i e).objects
    refine ⟨(ho ▸ k3).trans k4, fun q j y hy => ?_⟩
    rw [Krepi.Proofs.Capabilities.CapFrameLemmas.entry?_of_tables (t4.trans t3), entry?_setEntry] at hy
    split at hy
    · cases hy
      refine Or.inr ⟨?_, ?_⟩ <;>
        simp only [Entry.deleted] <;> split <;> rfl
    · obtain ⟨x, hx, k, -⟩ := (kept_rmState s p i e).entry' hy
      exact Or.inl ⟨x, hx, k⟩
  · exact ⟨threadsKept_refl _, fun q j y hy => Or.inl ⟨y, hy, keep_refl y⟩⟩

/-- `install` of a reply capability: as `place`, with the new entry usable,
a reply capability of the rights, the reference and the record. -/
theorem install_entries {s s' : CState} {proc r : ObjectRef} {slot rights g hd : UInt64}
    (h : s.install proc slot .reply r rights g = .ok (s', hd)) :
    ThreadsKept s.objects s'.objects ∧ ∀ q j y, s'.entry? q j = some y →
      (∃ x, s.entry? q j = some x ∧ Keep x y) ∨
        (q = proc.slot.toNat ∧ y.state = .usable ∧ y.epoch = proc.generation ∧ y.kind = .reply ∧
          y.rights = UInt8.ofNat rights.toNat ∧ y.object = r ∧ y.badge = g) := by
  obtain ⟨-, -, -, -, -, -, R, hp, -⟩ := Krepi.Proofs.Capabilities.InstallLemmas.install_ok h
  obtain ⟨hk, he⟩ := place_entries hp
  exact ⟨hk, fun q j y hy => (he q j y hy).imp (fun h => h.2) fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩

/-- `reserve` into a table of at most $2^{16}$ slots: its source resolves, its
reference names the slot that it reserves, and each entry after it is the
reservation at that slot with the kind of the source, or at another slot the
entry before it kept. -/
theorem reserve_entries {s s' : CState} {sender rp : ObjectRef} {src rights slot : UInt64}
    {mode : Krepi.Spec.Capabilities.TransferMode} {res : EntryRef}
    (h : s.reserve sender src rights mode rp slot = .ok (s', res)) (hS : s.slots ≤ 2 ^ 16) :
    ThreadsKept s.objects s'.objects ∧ res.process.toNat = rp.slot.toNat ∧
      res.slot.toNat = slot.toNat ∧ ∃ si se,
      s.resolveHandle sender src (.source rights.toNat) = .ok (si, se) ∧
      ∀ q j y, s'.entry? q j = some y → (q = rp.slot.toNat ∧ j = slot.toNat ∧ y.kind = se.kind) ∨
        (¬(q = rp.slot.toNat ∧ j = slot.toNat) ∧ ∃ x, s.entry? q j = some x ∧ Keep x y) := by
  obtain ⟨-, hsl, si, se, sr, path, s1, hs, -, -, hp, hm⟩ :=
    Krepi.Proofs.Capabilities.ReserveLemmas.reserve_ok h
  obtain ⟨hk, he⟩ := place_entries hp
  have hR := (Krepi.Proofs.Capabilities.PlaceLinkLemmas.place_after hp).1
  have hres : res.process.toNat = rp.slot.toNat ∧ res.slot.toNat = slot.toNat := by
    subst hR
    exact ⟨rfl, Krepi.Proofs.Capabilities.CapTableLemmas.toNat_ofNat16 (by omega)⟩
  have he' : ∀ q j y, s1.entry? q j = some y →
      (q = rp.slot.toNat ∧ j = slot.toNat ∧ y.kind = se.kind) ∨
        (¬(q = rp.slot.toNat ∧ j = slot.toNat) ∧ ∃ x, s.entry? q j = some x ∧ Keep x y) :=
    fun q j y hy => (he q j y hy).symm.imp (fun ⟨h1, h2, _, _, h3, _⟩ => ⟨h1, h2, h3⟩) id
  have hK : Kept s1 (s1.update sr (Krepi.Proofs.Capabilities.ReserveLemmas.setMoving res)) :=
    Kept.update (Kept.refl _) fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rcases hm with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact ⟨hk, hres.1, hres.2, si, se, hs, he'⟩
  · refine ⟨by rw [hK.objects]; exact hk, hres.1, hres.2, si, se, hs, fun q j y hy => ?_⟩
    obtain ⟨x, hx, k, -⟩ := hK.entry' hy
    rcases he' q j x hx with ⟨h1, h2, h3⟩ | ⟨hn, w, hw, k'⟩
    · exact Or.inl ⟨h1, h2, k.kind.trans h3⟩
    · exact Or.inr ⟨hn, w, hw, k'.trans k⟩

/-- `commit` of the reservation `res`: its entry was reserved; each entry after
it is an entry before it at another slot, kept, the committed one with the
kind of the reservation and unreserved, or a deleted one. -/
theorem commit_entries {s s' : CState} {res : EntryRef} {th : UInt64} (h : s.commit res = .ok (s', th)) :
    ThreadsKept s.objects s'.objects ∧ ∃ e, s.entry? res.process.toNat res.slot.toNat = some e ∧
      e.reserved = true ∧ ∀ q j y, s'.entry? q j = some y →
        (∃ x, s.entry? q j = some x ∧ Keep x y ∧ ¬(q = res.process.toNat ∧ j = res.slot.toNat)) ∨
          (y.kind = e.kind ∧ y.reserved = false) ∨ (y.kind = .process ∧ y.reserved = false) := by
  obtain ⟨e, hc, hm⟩ := Krepi.Proofs.Capabilities.CommitLemmas.commit_ok h
  obtain ⟨hd, hr, -, -⟩ := Krepi.Proofs.Capabilities.CommitLemmas.checkCommit_ok hc
  have hrs : e.reserved = true := by
    obtain ⟨h1, -⟩ := Krepi.Proofs.Capabilities.CommitLemmas.reserved_state hd hr
    rcases h1 with h1 | h1 <;> simp [Entry.reserved, h1]
  have hd' : s.entry? res.process.toNat res.slot.toNat = some e := hd
  -- the entries of the state with the reservation usable
  have hset : ∀ q j y, (Krepi.Proofs.Capabilities.CommitLemmas.commitSet s res e).entry? q j = some y →
      (∃ x, s.entry? q j = some x ∧ Keep x y ∧ ¬(q = res.process.toNat ∧ j = res.slot.toNat)) ∨
        (y.kind = e.kind ∧ y.reserved = false) := by
    intro q j y hy
    unfold Krepi.Proofs.Capabilities.CommitLemmas.commitSet at hy
    rw [entry?_setEntry] at hy
    split at hy
    · cases hy; exact Or.inr ⟨rfl, rfl⟩
    · rename_i hn
      exact Or.inl ⟨y, hy, keep_refl y, fun hq => hn ⟨hq.1, hq.2, by rw [hd']; rfl⟩⟩
  refine ⟨?_, e, hd', hrs, ?_⟩
  · rcases hm with ⟨-, h2⟩ | ⟨-, rfl⟩
    · exact (remove_entries h2).1
    · exact threadsKept_refl _
  · rcases hm with ⟨-, h2⟩ | ⟨-, rfl⟩
    · intro q j y hy
      rcases (remove_entries h2).2 q j y hy with ⟨x, hx, k⟩ | h3
      · rcases hset q j x hx with ⟨w, hw, k', hn⟩ | ⟨h4, h5⟩
        · exact Or.inl ⟨w, hw, k'.trans k, hn⟩
        · exact Or.inr (Or.inl ⟨k.kind.trans h4, k.reserved.trans h5⟩)
      · exact Or.inr (Or.inr h3)
    · exact fun q j y hy => (hset q j y hy).imp_right Or.inl

/-- The new reply capability of a delivery: usable in the table of `rp`, at the
generation of its process, with REPLY alone, the reference `cr` and the
record `g`. -/
def NewReply (rp cr : ObjectRef) (g : UInt64) (p : Nat) (y : Entry) : Prop :=
  p = rp.slot.toNat ∧ y.state = .usable ∧ y.epoch = rp.generation ∧ y.kind = .reply ∧
    y.rights.toNat = 1 ∧ y.object = cr ∧ y.badge = g

/-- An entry of slot `i` of table `p` after a delivery against the tables `a`
before it: kept, not a reply capability, or the new reply capability. -/
def FromDelivery (a : CState) (rp cr : ObjectRef) (g : UInt64) (p i : Nat) (y : Entry) : Prop :=
  (∃ x, a.entry? p i = some x ∧ Keep x y) ∨ y.kind ≠ .reply ∨ NewReply rp cr g p y

theorem FromDelivery.keep {a : CState} {rp cr : ObjectRef} {g : UInt64} {p i : Nat} {x y : Entry}
    (h : FromDelivery a rp cr g p i x) (k : Keep x y) : FromDelivery a rp cr g p i y := by
  rcases h with ⟨w, hw, k'⟩ | h | ⟨h1, h2, h3, h4, h5, h6, h7⟩
  · exact Or.inl ⟨w, hw, k'.trans k⟩
  · exact Or.inr (Or.inl (by rw [k.kind]; exact h))
  · exact Or.inr (Or.inr ⟨h1, k.1.trans h2, k.2.2.1.trans h3, k.kind.trans h4,
      by rw [k.rights]; exact h5, k.object.trans h6, k.badge.trans h7⟩)

/-- A source with GRANT is not a reply capability with REPLY alone. -/
theorem grant_not_reply {m r : Nat} (hm : m ≤ 1)
    (h : Krepi.Spec.Capabilities.Rights.holds m (Krepi.Spec.Capabilities.GRANT ||| r) = true) : False := by
  simp only [Krepi.Spec.Capabilities.Rights.holds, beq_iff_eq] at h
  have h1 := Nat.and_le_right (n := Krepi.Spec.Capabilities.GRANT ||| r) (m := m)
  have h2 := Nat.left_le_or (n := Krepi.Spec.Capabilities.GRANT) (m := r)
  simp only [Krepi.Spec.Capabilities.GRANT] at h h1 h2
  omega

/-- The capability side of a delivery keeps the thread pool of the table. -/
theorem deliverCaps_kept {caps caps' : CState} {procOf : EntryRef → ObjectRef} {rp cr : ObjectRef}
    {slots : UInt64 × UInt64} {g rh th : UInt64} {t : Option QueuedTransfer}
    {ks : List Krepi.Spec.Capabilities.Key}
    (h : deliverCaps caps procOf rp cr slots g t = .ok (caps', rh, th, ks)) :
    ThreadsKept caps.objects caps'.objects := by
  obtain ⟨c1, hi, ht⟩ := EntryLemmas.deliverCaps_ok h
  rcases ht with ⟨-, rfl, -, -⟩ | ⟨q, c2, res, -, hres, hcom, -⟩
  · exact (install_entries hi).1
  · obtain ⟨-, -, si, se, sr, path, s1, -, -, -, hp, hm⟩ :=
      Krepi.Proofs.Capabilities.ReserveLemmas.reserve_ok hres
    have h2 : ThreadsKept c1.objects c2.objects := by
      rcases hm with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact (place_entries hp).1
      · have hK : Kept s1 (s1.update sr (Krepi.Proofs.Capabilities.ReserveLemmas.setMoving res)) :=
          Kept.update (Kept.refl _) fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        rw [hK.objects]; exact (place_entries hp).1
    exact (install_entries hi).1.trans (h2.trans (commit_entries hcom).1)

/-- The tables after the capability side of a delivery, from tables of at
most $2^{16}$ slots whose usable reply capabilities hold REPLY alone: every
entry kept, not a reply capability, or the new reply capability, and every
reserved entry one kept from before. -/
theorem deliverCaps_entries {caps caps' : CState} {procOf : EntryRef → ObjectRef} {rp cr : ObjectRef}
    {slots : UInt64 × UInt64} {g rh th : UInt64} {t : Option QueuedTransfer}
    {ks : List Krepi.Spec.Capabilities.Key}
    (h : deliverCaps caps procOf rp cr slots g t = .ok (caps', rh, th, ks))
    (hS : caps.slots ≤ 2 ^ 16)
    (hR : ∀ p i x, caps.entry? p i = some x → x.kind = .reply → x.state = .usable →
      x.rights.toNat ≤ 1) :
    ∀ p i y, caps'.entry? p i = some y → FromDelivery caps rp cr g p i y ∧
      (y.reserved = true → ∃ x, caps.entry? p i = some x ∧ Keep x y) := by
  obtain ⟨c1, hi, ht⟩ := EntryLemmas.deliverCaps_ok h
  obtain ⟨k1, e1⟩ := install_entries hi
  have P1 : ∀ p i y, c1.entry? p i = some y → FromDelivery caps rp cr g p i y ∧
      (y.reserved = true → ∃ x, caps.entry? p i = some x ∧ Keep x y) ∧
      (y.kind = .reply → y.state = .usable → y.rights.toNat ≤ 1) := by
    intro p i y hy
    rcases e1 p i y hy with ⟨x, hx, k⟩ | ⟨h1, h2, h3, h4, h5, h6, h7⟩
    · refine ⟨Or.inl ⟨x, hx, k⟩, fun _ => ⟨x, hx, k⟩, fun hk hs => ?_⟩
      rw [k.rights]; exact hR p i x hx (k.kind ▸ hk) (k.1 ▸ hs)
    · have hr : y.rights.toNat = 1 := by rw [h5]; rfl
      exact ⟨Or.inr (Or.inr ⟨h1, h2, h3, h4, hr, h6, h7⟩),
        fun hy' => by simp [Entry.reserved, h2] at hy', fun _ _ => by omega⟩
  rcases ht with ⟨-, rfl, -, -⟩ | ⟨q, c2, res, -, hres, hcom, -⟩
  · exact fun p i y hy => ⟨(P1 p i y hy).1, (P1 p i y hy).2.1⟩
  have hS1 : c1.slots ≤ 2 ^ 16 := by
    simp only [Krepi.Spec.Capabilities.State.slots, k1.1]; exact hS
  obtain ⟨-, hrp, hrs, si, se, hs, e2⟩ := reserve_entries hres hS1
  have hse : se.kind ≠ .reply := by
    intro hk
    obtain ⟨-, -, he, -, hu, -, hgr, -⟩ := Krepi.Proofs.Capabilities.CloseLemmas.resolveHandle_ok hs
    exact grant_not_reply ((P1 _ _ _ he).2.2 hk hu) hgr
  obtain ⟨-, e, he, -, e3⟩ := commit_entries hcom
  have hek : e.kind ≠ .reply := by
    rw [hrp, hrs] at he
    rcases e2 _ _ _ he with ⟨-, -, hk⟩ | ⟨hn, -⟩
    · rw [hk]; exact hse
    · exact absurd ⟨rfl, rfl⟩ hn
  intro p i y hy
  rcases e3 p i y hy with ⟨x, hx, k, hn⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [hrp, hrs] at hn
    rcases e2 p i x hx with ⟨h1, h2, -⟩ | ⟨-, w, hw, k'⟩
    · exact absurd ⟨h1, h2⟩ hn
    · obtain ⟨hf, hr, -⟩ := P1 p i w hw
      refine ⟨(hf.keep k').keep k, fun hy' => ?_⟩
      obtain ⟨z, hz, kz⟩ := hr (by rw [← k'.reserved, ← k.reserved]; exact hy')
      exact ⟨z, hz, kz.trans (k'.trans k)⟩
  · exact ⟨Or.inr (Or.inl (h1 ▸ hek)), fun hy' => by rw [h2] at hy'; cases hy'⟩
  · exact ⟨Or.inr (Or.inl (by rw [h1]; decide)), fun hy' => by rw [h2] at hy'; cases hy'⟩

/-! ## The state of the component after a delivery -/

/-- The thread slots after a delivery from slot `c` to slot `r`, two distinct
slots of the list: `c`'s call delivered and cleared, `r` serving `c` without
its slots. -/
theorem deliver_threadAt {s s1 : State} {c r : Nat} {cr rp : ObjectRef} {slots : UInt64 × UInt64}
    {badge : UInt64} {words : Words} {t : Option QueuedTransfer} {res : Results}
    (h : s.deliver c cr r rp slots badge words t = .ok (s1, res))
    (hc : c < s.threads.length) (hr : r < s.threads.length) (hrc : r ≠ c) (x : Nat) :
    s1.threadAt x =
      if x = c then
        { s.threadAt c with
          reply := { s.replyAt c with call := .delivered, badge := 0, words := ⟨0, 0⟩,
                                      transfer := none } }
      else if x = r then
        { s.threadAt r with reply := { s.replyAt r with serving := some c, slots := none } }
      else s.threadAt x := by
  obtain ⟨caps', rh, th, ks, l, -, -, rfl, -⟩ := EntryLemmas.deliver_ok h
  simp only [State.modifyReply, threadAt_modifyThread, modifyThread_length]
  by_cases hxc : x = c
  · subst hxc; simp [hrc.symm, hc, State.replyAt, State.threadAt]
  · by_cases hxr : x = r
    · subst hxr; simp [hxc, hr, State.replyAt, State.threadAt]
    · simp [hxc, hxr, State.threadAt]

/-- A delivery writes the capability state, the ledger and the thread slots
alone. -/
theorem deliver_frame {s s1 : State} {c r : Nat} {cr rp : ObjectRef} {slots : UInt64 × UInt64}
    {badge : UInt64} {words : Words} {t : Option QueuedTransfer} {res : Results}
    (h : s.deliver c cr r rp slots badge words t = .ok (s1, res)) :
    s1.endpoints = s.endpoints ∧ s1.dispatch = s.dispatch ∧ s1.threads.length = s.threads.length ∧
      ThreadsKept s.table s1.table := by
  obtain ⟨caps', rh, th, ks, l, hd, -, rfl, -⟩ := EntryLemmas.deliver_ok h
  exact ⟨rfl, rfl, by simp [State.modifyReply], deliverCaps_kept hd⟩

/-- The loans after a delivery from slot `c`, with its reference, to slot `r`,
both of the pool: `c` lent to `r`. -/
theorem deliver_lentAt {s s1 : State} {c r : Nat} {cr rp : ObjectRef} {slots : UInt64 × UInt64}
    {badge : UInt64} {words : Words} {t : Option QueuedTransfer} {res : Results}
    (h : s.deliver c cr r rp slots badge words t = .ok (s1, res))
    (hc : c < s.threadCapacity) (hr : r < s.threadCapacity) (hcr : cr = s.threadRef c)
    (hl : s.ledger.lentTo.length = s.threadCapacity) (x : Nat) :
    s1.ledger.lentAt x = if x = c then some r else s.ledger.lentAt x := by
  obtain ⟨caps', rh, th, ks, l, -, hl', rfl, -⟩ := EntryLemmas.deliver_ok h
  obtain ⟨st, -, -, -, rfl⟩ := IpcLedgerLemmas.ledgerDeliver_ok hl'
  simp only [State.modifyReply, modifyThread_ledger, Krepi.Spec.BudgetLedger.Composed.lentAt, hcr,
    threadRef_slot hc, threadRef_slot hr, getD_set]
  by_cases hx : x = c
  · simp [hx, hl, hc]
  · simp [hx]

/-! ## Invariants after a delivery -/

/-- `replyHeld` reads only the fields that `Keep` keeps. -/
theorem replyHeld_keep (s : State) (p : Nat) {x y : Entry} (k : Keep x y) :
    s.replyHeld p y = s.replyHeld p x := by
  simp only [State.replyHeld, k.kind, k.filled, k.rights, k.1, k.object, k.badge, k.2.2.1]

/-- An entry keeps the rule of replies in a state with the same references and
owners, whose reply record of its object keeps its generation and its
delivered call with its server. -/
theorem replyHeld_mono {s s' : State} {p : Nat} {e : Entry} (h : s.replyHeld p e = true)
    (href : s'.threadRef = s.threadRef) (hown : s'.ownerOf = s.ownerOf)
    (hg : (s'.replyAt e.object.slot.toNat).generation = (s.replyAt e.object.slot.toNat).generation)
    (hd : (s.replyAt e.object.slot.toNat).call = .delivered →
      (s'.replyAt e.object.slot.toNat).call = .delivered ∧
        s'.serverOf e.object.slot.toNat = s.serverOf e.object.slot.toNat) :
    s'.replyHeld p e = true := by
  simp only [State.replyHeld, href, hown, hg, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    bne_iff_ne, ne_eq, beq_iff_eq] at h ⊢
  refine ⟨h.1, ?_⟩
  rcases h.2 with h2 | ⟨h2, h3 | ⟨h3, h4⟩⟩
  · exact Or.inl h2
  · exact Or.inr ⟨h2, Or.inl h3⟩
  · obtain ⟨h5, h6⟩ := hd h3
    exact Or.inr ⟨h2, Or.inr ⟨h5, by rw [h6]; exact h4⟩⟩

/-- The membership of an entry in a table as a slot of it. -/
theorem entry?_of_mem {a : CState} {p : Nat} {e : Entry} (h : e ∈ a.tables.getD p []) :
    ∃ i, a.entry? p i = some e :=
  List.mem_iff_getElem?.1 h

theorem mem_of_entry? {a : CState} {p i : Nat} {e : Entry} (h : a.entry? p i = some e) :
    p < a.tables.length ∧ e ∈ a.tables.getD p [] := by
  have hm : e ∈ a.tables.getD p [] := List.mem_of_getElem? h
  refine ⟨Nat.lt_of_not_le fun hl => ?_, hm⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hl] at hm
  simp at hm

/-- The usable reply capabilities of a state where replies are held hold REPLY
alone. -/
theorem reply_rights {s : State} (hRH : s.RepliesHeld) {p i : Nat} {x : Entry}
    (hx : s.caps.entry? p i = some x) (hk : x.kind = .reply) (hs : x.state = .usable) :
    x.rights.toNat ≤ 1 := by
  have := hRH p (mem_of_entry? hx).1 x (mem_of_entry? hx).2
  simp only [State.replyHeld, hk, Entry.filled, hs, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_eq_true,
    false_or, Krepi.Spec.Capabilities.Rights.holds, Krepi.Spec.Capabilities.kindRights,
    beq_iff_eq] at this
  have h1 := Nat.and_le_right (n := x.rights.toNat) (m := 1)
  rw [this.1] at h1
  exact h1

/-- The tables after a delivery from the caller `c`, with its reference and its
generation, in any later state `s'` with the capability state of the
delivery, the same references, owners and generations, the call of `c`
delivered to a server whose owner is the process `rp` of the new reply
capability, and every other delivered call kept with its server: replies
held. -/
theorem deliver_repliesHeld {s s' : State} {caps' : CState} {procOf : EntryRef → ObjectRef}
    {rp cr : ObjectRef} {slots : UInt64 × UInt64} {g rh th : UInt64} {t : Option QueuedTransfer}
    {ks : List Krepi.Spec.Capabilities.Key} {c : Nat}
    (h : deliverCaps s.caps procOf rp cr slots g t = .ok (caps', rh, th, ks))
    (hw : s.WellFormed) (hRH : s.RepliesHeld) (hcaps : s'.caps = caps')
    (href : s'.threadRef = s.threadRef) (hown : s'.ownerOf = s.ownerOf)
    (hgen : ∀ x, (s'.replyAt x).generation = (s.replyAt x).generation)
    (hold : ∀ x, x ≠ c → (s.replyAt x).call = .delivered →
      (s'.replyAt x).call = .delivered ∧ s'.serverOf x = s.serverOf x)
    (hc : c < s.threadCapacity) (hcr : cr = s.threadRef c) (hg : g = (s.replyAt c).generation)
    (hnd : (s.replyAt c).call ≠ .delivered) (hd : (s'.replyAt c).call = .delivered)
    (ho : ∃ o, s'.ownerOf (s'.serverOf c) = some o ∧ o.slot.toNat = rp.slot.toNat ∧
      o.generation = rp.generation) :
    s'.RepliesHeld := by
  have he := deliverCaps_entries h hw.1 fun _ _ _ hx hk hs => reply_rights hRH hx hk hs
  subst hcaps
  intro p _ y hy
  obtain ⟨i, hi⟩ := entry?_of_mem hy
  rcases (he p i y hi).1 with ⟨x, hx, k⟩ | hk | ⟨h1, h2, h3, h4, h5, h6, h7⟩
  · rw [replyHeld_keep _ _ k]
    exact replyHeld_mono (hRH p (mem_of_entry? hx).1 x (mem_of_entry? hx).2) href hown (hgen _)
      fun hdx => hold _ (fun hxc => hnd (hxc ▸ hdx)) hdx
  · simp [State.replyHeld, hk]
  · obtain ⟨o, ho1, ho2, ho3⟩ := ho
    subst hcr hg
    have hcs : (s.threadRef c).slot.toNat = c := threadRef_slot hc
    simp only [State.replyHeld, h1, h2, h4, h5, h6, h7, hcs, href, hgen, hd, ho1, Entry.filled,
      Krepi.Spec.Capabilities.Rights.holds, Krepi.Spec.Capabilities.kindRights]
    simp [ho2, ho3, h3]

/-- The tables after a delivery keep every transfer committed. -/
theorem deliver_transfersCommitted {s s' : State} {caps' : CState} {procOf : EntryRef → ObjectRef}
    {rp cr : ObjectRef} {slots : UInt64 × UInt64} {g rh th : UInt64} {t : Option QueuedTransfer}
    {ks : List Krepi.Spec.Capabilities.Key}
    (h : deliverCaps s.caps procOf rp cr slots g t = .ok (caps', rh, th, ks))
    (hw : s.WellFormed) (hRH : s.RepliesHeld) (hTC : s.TransfersCommitted)
    (hcaps : s'.caps = caps') : s'.TransfersCommitted := by
  have he := deliverCaps_entries h hw.1 fun _ _ _ hx hk hs => reply_rights hRH hx hk hs
  subst hcaps
  intro p _ y hy
  obtain ⟨i, hi⟩ := entry?_of_mem hy
  cases hr : y.reserved
  · rfl
  · obtain ⟨x, hx, k⟩ := (he p i y hi).2 hr
    rw [← hr, k.reserved]
    exact hTC p (mem_of_entry? hx).1 x (mem_of_entry? hx).2

/-- `ServingMatches` after a delivery from `c` to `r`, in any later state whose
other servings, calls and servers of delivered calls are those before. -/
theorem deliver_servingMatches {s s' : State} {c r : Nat} (hS : s.ServingMatches)
    (hcap : s'.threadCapacity = s.threadCapacity)
    (hsr : (s'.replyAt r).serving = some c)
    (hsv : ∀ x, x ≠ r → (s'.replyAt x).serving = (s.replyAt x).serving)
    (hr0 : (s.replyAt r).serving = none) (hnd : (s.replyAt c).call ≠ .delivered)
    (hd : (s'.replyAt c).call = .delivered) (hsc : s'.serverOf c = r)
    (hold : ∀ x, x ≠ c → ((s'.replyAt x).call = .delivered ↔ (s.replyAt x).call = .delivered) ∧
      ((s.replyAt x).call = .delivered → s'.serverOf x = s.serverOf x)) :
    s'.ServingMatches := by
  intro x hx
  rw [hcap] at hx
  refine ⟨?_, fun hdx => ?_⟩
  · by_cases hxr : x = r
    · subst hxr; simp [hsr, hd, hsc]
    · rw [hsv x hxr]
      have := (hS x hx).1
      cases hv : (s.replyAt x).serving with
      | none => rfl
      | some y =>
        rw [hv] at this
        simp only [Option.all_some, Bool.and_eq_true, beq_iff_eq] at this ⊢
        have hyc : y ≠ c := fun hyc => hnd (hyc ▸ this.1)
        exact ⟨(hold y hyc).1.2 this.1, ((hold y hyc).2 this.1).trans this.2⟩
  · by_cases hxc : x = c
    · subst hxc; rw [hsc, hsr]
    · have h1 := (hold x hxc).1.1 hdx
      rw [(hold x hxc).2 h1]
      have h2 := (hS x hx).2 h1
      have hvr : s.serverOf x ≠ r := fun hv => by rw [hv, hr0] at h2; cases h2
      rw [hsv _ hvr, h2]

/-- `LoansFollowCalls` after a delivery from `c` to `r`, in any later state with
the new loan and the other delivered calls kept with their servers. -/
theorem deliver_loansFollowCalls {s s' : State} {c r : Nat} (hL : s.LoansFollowCalls)
    (hcap : s'.threadCapacity = s.threadCapacity)
    (hl : ∀ x, s'.ledger.lentAt x = if x = c then some r else s.ledger.lentAt x)
    (hd : (s'.replyAt c).call = .delivered) (hsc : s'.serverOf c = r)
    (hold : ∀ x, x ≠ c → (s.replyAt x).call = .delivered →
      (s'.replyAt x).call = .delivered ∧ s'.serverOf x = s.serverOf x) :
    s'.LoansFollowCalls := by
  intro x hx
  rw [hcap] at hx
  rw [hl x]
  by_cases hxc : x = c
  · subst hxc; simp [hd, hsc]
  · simp only [hxc, ↓reduceIte]
    have := hL x hx
    cases hv : s.ledger.lentAt x with
    | none => rfl
    | some y =>
      rw [hv] at this
      simp only [Option.all_some, Bool.and_eq_true, beq_iff_eq] at this ⊢
      obtain ⟨h1, h2⟩ := hold x hxc this.1
      exact ⟨h1, h2.trans this.2⟩

end Krepi.Proofs.Ipc.IpcDeliverLemmas
