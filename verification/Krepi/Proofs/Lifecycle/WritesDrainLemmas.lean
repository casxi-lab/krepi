module

public import Krepi.Proofs.Lifecycle.DrainLemmas
import Krepi.Proofs.Capabilities.RemoveLemmas
import Krepi.Proofs.Ipc.IpcStateLemmas
import Krepi.Proofs.Ipc.QueueLemmas
import Krepi.Proofs.Vm.OperationLemmas
import Krepi.Proofs.Waits.WaitQueueLemmas
import Krepi.Proofs.Waits.WaitStateLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Lifecycle: what the phases 1 to 4, 6 and 8 of a destruction write

- `queues_released`: the release of endpoints and notifications on which nothing waits keeps the
  components in step, and every queue as it was.
- `waits_of_ends`: the clauses of `stepWithin` about queues and threads, from the ends of waits.
- `drain_within` and `late_within`: a step of the phases 1 to 4, and one of the phases 6 and 8,
  write within `stepWithin`.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Lifecycle.WritesDrainLemmas

open Krepi.Spec
open Krepi.Spec.Lifecycle
open Krepi.SpecProperties.Lifecycle (mayEnd stepWithin threadWithin endsWithin queuesWithin
  ownWithin sameSpace cursorOf)
open Krepi.Proofs.Lifecycle.RelationLemmas Krepi.Proofs.Lifecycle.FrameLemmas
open Krepi.Proofs.Lifecycle.EntryLemmas Krepi.Proofs.Lifecycle.KernelLemmas
open Krepi.Proofs.Lifecycle.AcknowledgeLemmas Krepi.Proofs.Lifecycle.EndsLemmas
open Krepi.Proofs.Lifecycle.DescentLemmas Krepi.Proofs.Lifecycle.TeardownLemmas
open Krepi.Proofs.Lifecycle.DrainLemmas
open Krepi.Proofs.Waits.WaitStateLemmas (waiters_mem_queuesOf direct_mem_queuesOf)

variable {s s' a b : State} {l : List Ending} {i : Nat} {now : UInt64} {p q : Progress}

/-! ## The queues after a release -/

/-- **Releases of endpoints and notifications on which nothing waits** keep the components in step,
and every queue and every receiver as it was. -/
theorem queues_released (S : Synced a) (h : Released a b) (hw : b.table.WellFormed)
    (T : ∀ q j e, b.caps.state.entry? q j = some e →
      ∃ x, a.caps.state.entry? q j = some x ∧ Left x e)
    (he : ∀ k, releasedAt a.table b.table .endpoint k = true →
      ∀ x, a.ipc.InFlight x → (a.ipc.waitAt x).source.slot.toNat ≠ k)
    (hn : ∀ k, releasedAt a.table b.table .notification k = true →
      ∀ x, .waiters k ∉ a.waits.queuesOf x) :
    Synced b ∧ b.waits.queue = a.waits.queue ∧ ∀ k, b.ipc.queue k = a.ipc.queue k ∧
      (b.ipc.endpointAt k).receiver = (a.ipc.endpointAt k).receiver := by
  obtain ⟨c, rfl⟩ : ∃ c, b = a.putCaps c := ⟨_, h.state⟩
  have hn' : ∀ k, releasedAt a.table c.kernel.table .notification k = true →
      ∀ x, .waiters k ∉ a.waits.queuesOf x ∧ .direct k ∉ a.waits.queuesOf x := fun k hk x =>
    ⟨hn k hk x, fun y => hn k hk x (waiters_mem_queuesOf.2 (.inl (direct_mem_queuesOf.1 y)))⟩
  have hcap : ∀ q, (a.putCaps c).table.capacity q = a.table.capacity q := fun q =>
    congrArg (·.capacity q) h.sheds.caps
  refine ⟨synced_putCaps S hw (h.sheds.roles rfl) T he hn',
    Waits.WaitQueueLemmas.queue_congr (hcap .thread) (funext fun q => ?_) rfl, fun k => ?_⟩
  · have hq := Waits.WaitQueueLemmas.chained_of_settled S.waits.1
      (Waits.WaitQueueLemmas.holds_iff.1 S.waits.2).1
    have none : ∀ q, (∀ x, q ∉ a.waits.queuesOf x) → a.waits.ends q = .none := fun q h => by
      have e := (hq.chain q).ends
      rw [List.eq_nil_iff_forall_not_mem.2 fun x hx => h x (hq.member q x hx)] at e
      exact e
    cases q with
    | deadlines => rfl
    | waiters k =>
      refine (congrArg (·.waiters) (putCaps_objects a c k).2).trans ?_
      split
      · rename_i hr; exact (none _ fun x => (hn' k hr x).1).symm
      · rfl
    | direct k =>
      refine (congrArg (·.direct) (putCaps_objects a c k).2).trans ?_
      split
      · rename_i hr; exact (none _ fun x => (hn' k hr x).2).symm
      · rfl
  · have ends : ((a.putCaps c).ipc.endpointAt k).first = (a.ipc.endpointAt k).first ∧
        ((a.putCaps c).ipc.endpointAt k).receiver = (a.ipc.endpointAt k).receiver := by
      rw [(putCaps_objects a c k).1]
      split
      · rename_i hr
        have hk : k < a.table.capacity .endpoint :=
          occupied_lt (q := .endpoint) (Bool.and_eq_true_iff.1 hr).1
        have q := Ipc.QueueLemmas.queueOk_of_linked (S.calls.2.2.2.1.1 k hk)
        have z : a.ipc.queue k = [] := List.eq_nil_iff_forall_not_mem.2 fun x hx =>
          he k hr x (.inl (q.queued x hx).2.1) (beq_iff_eq.1 (q.queued x hx).2.2)
        refine ⟨(q.first.trans (by rw [z]; rfl)).symm, ?_⟩
        cases hv : (a.ipc.endpointAt k).receiver with
        | none => rfl
        | some v =>
          have g := S.calls.2.2.2.2.1.1 k hk
          simp only [Ipc.HomesLemmas.receiverWaitsFor, hv, Option.all_some, Bool.and_eq_true,
            beq_iff_eq] at g
          exact absurd (beq_iff_eq.1 g.1.1.1.1.2) (he k hr v (.inr g.1.1.1.1.1.2))
      · exact ⟨rfl, rfl⟩
    refine ⟨?_, ends.2⟩
    unfold Ipc.State.queue
    rw [ends.1, show (a.putCaps c).ipc.threadCapacity = a.ipc.threadCapacity from hcap .thread]
    exact Ipc.IpcStateLemmas.queueFrom_congr (s := a.ipc) (s' := (a.putCaps c).ipc)
      (fun _ => rfl) _ _

/-! ## The clauses about the waits -/

/-- The clauses of `stepWithin` about the queues and the threads. -/
def WaitsWithin (s s' : State) (i : Nat) : Prop :=
  queuesWithin s s' ∧ (∀ t ∈ s.threadOf (s.processRef i), ownWithin s s' i t) ∧
    ∀ u < s.table.capacity .thread, s.homeAt u ≠ some (s.processRef i) →
      threadWithin s s' u ∧ endsWithin s s' i u

/-- The thread of a process that is dying has no wait and no pause. -/
theorem own_idle (hs : s.Holds) (ho : s.occupied .process i = true)
    (hd : (s.recordAt i).state = .dying) {t : Nat} (ht : s.threadOf (s.processRef i) = some t) :
    (s.waits.waitAt t).kind = .none ∧ (s.waits.waitAt t).pause = none := by
  obtain ⟨-, hh⟩ := threadOf_some ht
  have hr := hs.2.2.2.2.2.1 t (homeAt_lt hs.1 hh) _ (Option.mem_def.2 hh) (by
    simp [State.alive, State.processRef, refAt_slot (occupied_lt ho), hd])
  simp only [State.removed, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hr
  exact ⟨hr.1.1.1.1.1.2, hr.1.1.1.1.2⟩

/-- **Ends of waits that the phase allows**, each with `PeerClosed`, for a process that is dying,
after releases that keep the queues and every capability that a pause of another process names. -/
theorem waits_of_ends (hs : s.Holds) (ho : s.occupied .process i = true)
    (hd : (s.recordAt i).state = .dying) (h0 : (s.recordAt i).stage ≠ 0) (R : Released s b)
    (Sb : Synced b) (hq : b.waits.queue = s.waits.queue)
    (hc : ∀ k, b.ipc.queue k = s.ipc.queue k ∧
      (b.ipc.endpointAt k).receiver = (s.ipc.endpointAt k).receiver)
    (live : ∀ u, s.homeAt u ≠ some (s.processRef i) → ∀ e ∈ (s.waits.waitAt u).pause,
      (s.homeAt u).any (fun p => p.slot == e.process && p.generation == e.epoch) = true →
        s.caps.state.live e = true → b.caps.state.live e = true) (S : Synced a)
    (E : Ends b a l) (h : ∀ e ∈ l, e.woken = true ∧ mayEnd s i e.thread = true ∧
      ((s.waits.waitAt e.thread).kind ≠ .waitSet → e.results = some (.only .peerClosed))) :
    WaitsWithin s a i := by
  obtain ⟨c, rfl⟩ : ∃ c, b = s.putCaps c := ⟨_, R.state⟩
  have hcap : ∀ q, (s.putCaps c).table.capacity q = s.table.capacity q := fun q =>
    congrArg (·.capacity q) R.sheds.caps
  obtain ⟨q1, q2, q3, q4⟩ := Ends.queuesWithin Sb S E
  refine ⟨⟨q1.trans (by rw [hq]; rfl), fun k hk => ?_, fun k hk => ?_, q4⟩, fun t ht => ?_,
    fun u _ hu => ⟨Ends.threadWithin E rfl rfl S.aligned (fun e he _ => (h e he).1)
      fun e he hm g => by rw [(Ends.reads E).1]; exact live u hu e he hm g,
      Ends.endsWithin E rfl rfl (fun e he hx => hx ▸ (h e he).2.1) fun e he hx _ _ hk =>
        (h e he).2.2 (hx ▸ hk)⟩⟩
  · obtain ⟨g1, g2⟩ := q2 k (by rw [hcap]; exact hk)
    exact ⟨g1.trans (by rw [hq]; rfl), g2.trans (by rw [hq]; rfl)⟩
  · obtain ⟨g1, g2⟩ := q3 k (by rw [hcap]; exact hk)
    exact ⟨g1.trans (by rw [(hc k).1]; rfl), g2.trans (by rw [(hc k).2]; rfl)⟩
  have K := (Ends.slot E t).resolve_right fun ⟨_, _, hx, K⟩ =>
    K.pending.1 (hx ▸ (own_idle hs ho hd ht).1)
  unfold ownWithin
  exact ⟨(congrArg (fun r : Waits.WaitRecord => { r with
      kind := (s.waits.waitAt t).kind, pause := (s.waits.waitAt t).pause
      queue := (s.waits.waitAt t).queue, direct := (s.waits.waitAt t).direct
      deadlines := (s.waits.waitAt t).deadlines }) K.record :),
    K.context, K.results, fun j _ => K.sources j, (ite_eq_right h0).mpr K.reply, E.serving t⟩

/-- The same clauses after a release that keeps the queues. -/
theorem WaitsWithin.released (h : WaitsWithin s a i) (R : Released a b)
    (T : b.caps.tables = a.caps.tables) (S : Synced b) (hq : b.waits.queue = a.waits.queue)
    (hc : ∀ k, b.ipc.queue k = a.ipc.queue k ∧
      (b.ipc.endpointAt k).receiver = (a.ipc.endpointAt k).receiver) : WaitsWithin s b i := by
  have hw : b.waiting = a.waiting := (congrArg State.waiting R.state :)
  have ht : b.threads = a.threads := (congrArg State.threads R.state :)
  have e1 : b.waits.threadAt = a.waits.threadAt := funext fun x =>
    congrArg (fun l : List Waits.ThreadSlot => l.getD x .fresh) hw
  have e2 : b.ipc.threadAt = a.ipc.threadAt := funext fun x =>
    congrArg (fun l : List Ipc.ThreadSlot => l.getD x .fresh) ht
  have e3 : b.caps.state.live = a.caps.state.live := funext fun e =>
    (congrArg (fun t => Capabilities.State.live ⟨a.table, t, a.caps.counts⟩ e) T :)
  have e4 : b.waits.ipcKind = a.waits.ipcKind := funext fun x => by
    delta Waits.State.ipcKind Waits.State.positionsWith Waits.State.registrationAt
      Waits.State.waitAt
    rw [e1]
  have W := S.waits.2
  obtain ⟨⟨q1, q2, q3, -⟩, h2, h3⟩ := h
  refine ⟨⟨?_, ?_, ?_, W.1, W.2.1, W.2.2.1, S.calls.2.2.2.1⟩, fun t x => ?_, fun u hu x => ?_⟩
  · simpa only [hq, Waits.State.waitAt, e1] using q1
  · simpa only [hq, Waits.State.waitAt, e1] using q2
  · simpa only [hc, Waits.State.waitAt, e1] using q3
  · have := h2 t x
    simpa only [ownWithin, Waits.State.registrationAt, Ipc.State.replyAt, e1, e2] using this
  · -- the instances of the conditions name the state too, so the views are replaced everywhere
    delta threadWithin endsWithin Waits.State.ipcWait Waits.State.waitAt Waits.State.registrationAt
      Ipc.State.replyAt Ipc.State.waitAt
    rw [e1, e2, e3, e4]
    exact h3 u hu x

/-! ## The write sets -/

/-- `stepWithin` of a step on a process that is dying, from its clauses. -/
theorem within_of (hg : (s.recordAt i).stage ∉ [0, 11])
    (F : { s' with
      caps := s.caps, ledger := s.ledger, endpoints := s.endpoints, threads := s.threads
      dispatch := s.dispatch, notifications := s.notifications, waiting := s.waiting
      deadlines := s.deadlines, processes := s.processes, spaces := s.spaces, asids := s.asids
      addressSpaces := s.addressSpaces } = s)
    (others : ∀ j, j ≠ i → s'.recordAt j = s.recordAt j ∧ s'.spaceAt j = s.spaceAt j ∧
      s'.addressSpaces.getD j none = s.addressSpaces.getD j none)
    (space : ((s.recordAt i).stage ≠ 8 → s'.spaceAt i = s.spaceAt i) ∧
      ((s.recordAt i).stage = 8 → s'.spaceAt i = { s.spaceAt i with
        head := match s.pool.chainAt i with
          | [] => .new
          | f :: _ => { (s.spaceAt i).head with cursor := some (.revoke f.frame 64) } }))
    (asids : (s.recordAt i).stage ≠ 9 → s'.asids = s.asids)
    (tables : (s.recordAt i).stage ≠ 5 → s'.caps.tables = s.caps.tables)
    (five : (s.recordAt i).stage = 5 → (s.caps.state.teardownStep (s.processRef i)
      (UInt64.ofNat (cursorOf (s.recordAt i) 5))).map (·.1.tables) = .ok s'.caps.tables)
    (caps : (s.recordAt i).stage ∉ [2, 4, 5] → s'.caps = s.caps)
    (gone : ∀ k, s.occupied .endpoint k = true → s'.occupied .endpoint k = false →
      s'.ipc.endpointAt k = .cleared)
    (bound : ∀ k, s'.occupied .endpoint k = true →
      (s'.ipc.endpointAt k).bound = (s.ipc.endpointAt k).bound)
    (still : (s.recordAt i).stage = 1 ∨ 6 ≤ (s.recordAt i).stage → s'.threads = s.threads ∧
      s'.waiting = s.waiting ∧ s'.endpoints = s.endpoints ∧
      s'.notifications = s.notifications ∧ s'.deadlines = s.deadlines)
    (waits : WaitsWithin s s' i) : stepWithin s s' i := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hg
  exact ⟨⟨(congrArg State.config F :), (congrArg State.bounds F :)⟩, (ite_eq_right hg.2).mpr
    ⟨fun j hj => ⟨(others j hj).1, (others j hj).2.1,
        (congrArg (fun x : State => x.pool.chainAt j) F :), (others j hj).2.2,
        (congrArg (fun x : State => x.staged.getD j false) F :)⟩,
      (congrArg State.homes F :), (congrArg State.staged F :), (congrArg State.contents F :),
      (congrArg State.pool F :), space.1, space.2, asids, tables,
      fun e => by rw [e]; exact five e, caps, fun k _ => gone k, fun k _ => bound k, waits.1, still,
      waits.2⟩⟩

private theorem stage_bounds (p : Progress) : 1 ≤ p.stage ∧ p.stage ≤ 10 := by
  cases p <;> simp [Progress.stage]

/-- **A step of the phases 1 to 4 writes within `stepWithin`.** -/
theorem drain_within (hs : s.Holds) (hp : s.PartsHold) (ho : s.occupied .process i = true)
    {target : Nat} {x : Step} (hq : (s.recordAt i).progress = some q) (h4 : q.stage ≤ 4)
    (h : Advanced s target i now q s' x) : stepWithin s s' i := by
  have hd := dying_of_progress hs.2.1 ho hq
  have hg := stage_eq hd hq
  have h1 := (stage_bounds q).1
  obtain ⟨a, b, p, rfl, R⟩ := drain_run hs ho hq h4 h
  obtain ⟨l, S, E, hl, he, hn, -⟩ := R.parts hp
  have hc : a.caps = s.caps := (Ends.reads E).1
  have T : b.caps.tables = a.caps.tables := R.tables.trans (congrArg (·.tables) hc).symm
  obtain ⟨Sb, Q, C⟩ := queues_released S R.released R.layers.2.1.1.1 (fun q j e x => ⟨e,
    (congrArg (fun t => (t.getD q [])[j]?) T).symm.trans x,
    .inl ⟨Capabilities.RemoveLemmas.keep_refl e, .inl rfl⟩⟩) he hn
  let view : State → State := fun x => { x with
    caps := s.caps, ledger := s.ledger, endpoints := s.endpoints, threads := s.threads
    dispatch := s.dispatch, notifications := s.notifications, waiting := s.waiting
    deadlines := s.deadlines }
  have F : view b = s := (congrArg view R.released.state :).trans (congrArg view R.inner.frame :)
  have ht : a.table = s.table := (Ends.reads E).2.1
  have slot := fun k => (congrArg (fun x : State => x.ipc.endpointAt k) R.released.state).trans
    (putCaps_objects a b.caps k).1
  have W : WaitsWithin s b i :=
    (waits_of_ends hs ho hd (by omega) (.refl s) (synced_of_holds hs hp) rfl
      (fun _ => ⟨rfl, rfl⟩) (fun _ _ _ _ _ => id) S E hl).released R.released T Sb Q C
  refine within_of (by simp only [hg, List.mem_cons, List.not_mem_nil, or_false]; omega)
    (congrArg (fun x : State => { x with
      processes := s.processes, spaces := s.spaces, asids := s.asids
      addressSpaces := s.addressSpaces }) F :) (fun j hj =>
      ⟨(recordAt_modifyRecord_ne hj _).trans (congrArg (State.recordAt · j) F :),
        (congrArg (State.spaceAt · j) F :),
        (congrArg (fun x : State => x.addressSpaces.getD j none) F :)⟩)
    ⟨fun _ => (congrArg (State.spaceAt · i) F :), fun e => by omega⟩
    (fun _ => (congrArg State.asids F :)) (fun _ => R.tables) (fun e => by omega)
    (fun e => ?_) (fun k o o' => ?_) (fun k o => ?_) (fun e => ?_) W
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at e
    rcases (by omega : (s.recordAt i).stage = 1 ∨ (s.recordAt i).stage = 3) with e | e
    · exact (congrArg State.caps (R.still.1 e) :)
    · exact (congrArg State.caps (R.still.2 e) :).trans hc
  · refine (slot k).trans (ite_eq_left ?_)
    unfold releasedAt
    rw [ht, Bool.and_eq_true]
    exact ⟨o, Option.isSome_eq_false_iff.1 o'⟩
  · refine (congrArg (·.bound) ((slot k).trans (ite_eq_right fun r => ?_))).trans (E.bound k)
    exact absurd ((congrArg Option.isSome (owner_released r)).symm.trans o) (by decide)
  · have e := R.still.1 (by omega)
    exact ⟨(congrArg State.threads e :), (congrArg State.waiting e :),
      (congrArg State.endpoints e :), (congrArg State.notifications e :),
      (congrArg State.deadlines e :)⟩

/-- **A step of the phases 6 and 8**, which writes at most the record of the process, its space in
the VM component, and its address space with the ASID, **writes within `stepWithin`.** -/
theorem late_within (hs : s.Holds) (hp : s.PartsHold) (ho : s.occupied .process i = true)
    {target : Nat} {x : Step} (hq : (s.recordAt i).progress = some q) (h6 : 6 ≤ q.stage)
    (h : Advanced s target i now q s' x) : stepWithin s s' i := by
  have hd := dying_of_progress hs.2.1 ho hq
  have hg := stage_eq hd hq
  have S := synced_of_holds hs hp
  have W : WaitsWithin s s i := waits_of_ends hs ho hd (by omega) (.refl s) S rfl
    (fun _ => ⟨rfl, rfl⟩) (fun _ _ _ _ _ => id) S
    (Ends.refl S.sizes.1 S.calls.2.2.2.2.2.2.2.1) fun _ h => absurd h List.not_mem_nil
  have hi : (s.processRef i).slot.toNat = i := refAt_slot (occupied_lt ho)
  have hl : i < s.spaces.length := Nat.lt_of_lt_of_eq (occupied_lt ho) hs.1.1.2.1.symm
  have same : ∀ {α : Type} {l : List α} {f : α → α} {d : α} {j : Nat}, j ≠ i →
      (l.modify i f).getD j d = l.getD j d := fun hj => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_modify_ne _ _ (Ne.symm hj)]
  have at_ : ∀ f : Vm.Space → Vm.Space, (s.spaces.modify i f).getD i .empty = f (s.spaceAt i) :=
    fun f => by simp [State.spaceAt, List.getD_eq_getElem?_getD, hl]
  have no : ∀ {k}, s.occupied .endpoint k = true → s.occupied .endpoint k = false → False :=
    fun o o' => Bool.false_ne_true (o'.symm.trans o)
  have ne : ∀ {m}, q.stage ≠ m → (s.recordAt i).stage ≠ m := fun h e => h (hg.symm.trans e)
  have out : (s.recordAt i).stage ∉ [0, 11] := by
    have := (stage_bounds q).2
    simp only [hg, List.mem_cons, List.not_mem_nil, or_false]; omega
  have five : ∀ {P : Prop}, (s.recordAt i).stage = 5 → P := fun e => by omega
  -- a step that writes the record of the process alone
  have alone : ∀ f : Record → Record, (s.recordAt i).stage ≠ 8 →
      stepWithin s (s.modifyRecord i f) i := fun f h8 =>
    within_of out rfl (fun j hj => ⟨recordAt_modifyRecord_ne hj f, rfl, rfl⟩)
      ⟨fun _ => rfl, fun e => absurd e h8⟩ (fun _ => rfl) (fun _ => rfl) five (fun _ => rfl)
      (fun _ o o' => (no o o').elim) (fun _ _ => rfl) (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) W
  cases h with
  | asid _ _ => exact alone _ (ne (by simp [Progress.stage]))
  | tables => exact alone _ (ne (by simp [Progress.stage]))
  | dead => exact alone _ (ne (by simp [Progress.stage]))
  | frame e =>
    obtain ⟨-, -, -, ⟨-, -, e⟩ | ⟨g, r, hc, rfl, -⟩⟩ :=
      Vm.OperationLemmas.revokeStep_ok hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 e
    · cases e
    rw [hi] at hc ⊢
    exact within_of out rfl (fun j hj => ⟨rfl, same hj, rfl⟩)
      ⟨fun e => absurd hg e, fun _ => (at_ _).trans (by
        rw [show s.pool.chainAt i = g :: r from hc]; rfl)⟩ (fun _ => rfl) (fun _ => rfl) five
      (fun _ => rfl) (fun _ o o' => (no o o').elim) (fun _ _ => rfl)
      (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) W
  | framesDone e =>
    obtain ⟨-, -, -, ⟨hc, rfl, -⟩ | ⟨_, _, -, -, e⟩⟩ :=
      Vm.OperationLemmas.revokeStep_ok hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 e
    · rw [hi] at hc ⊢
      exact within_of out rfl (fun j hj => ⟨recordAt_modifyRecord_ne hj _, same hj, rfl⟩)
        ⟨fun e => absurd hg e, fun _ => (at_ _).trans (by
          rw [show s.pool.chainAt i = [] from hc])⟩ (fun _ => rfl) (fun _ => rfl) five
        (fun _ => rfl) (fun _ o o' => (no o o').elim) (fun _ _ => rfl)
        (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) W
    · cases e
  | release _ =>
    exact within_of out rfl (fun j hj => ⟨recordAt_modifyRecord_ne hj _, rfl, by
        simp only [State.setProgress, State.modifyRecord, List.getD_eq_getElem?_getD,
          List.getElem?_set_ne (Ne.symm hj)]⟩)
      ⟨fun _ => rfl, fun e => absurd e (ne (by simp [Progress.stage]))⟩ (fun e => absurd hg e)
      (fun _ => rfl) five (fun _ => rfl) (fun _ o o' => (no o o').elim) (fun _ _ => rfl)
      (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) W
  | _ => exact absurd h6 (by simp [Progress.stage])

end Krepi.Proofs.Lifecycle.WritesDrainLemmas
