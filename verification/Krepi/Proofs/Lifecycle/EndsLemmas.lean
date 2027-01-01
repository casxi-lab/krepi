module

public import Krepi.Proofs.Lifecycle.FrameLemmas
import Krepi.Proofs.Ipc.IpcStateLemmas
import Krepi.Proofs.Ipc.QueueLemmas
import Krepi.Proofs.Waits.WaitStateLemmas
import Krepi.Proofs.Waits.WaitQueueLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Lifecycle: ends of waits, one after the other

What follows from the relation `Ends` alone, whichever component ends the waits.

- `Ends.refl`, `Ends.trans`, with `ends_quiet` for a step that ends no wait. In `Ends.trans` no
  thread ends twice: `Ends.later` says that a thread whose wait the second step ends is kept by the
  first.
- `SlotKept` by field, and what reads its fields: the queues of a thread, its registrations and the
  results of a completion.
- `Ends.threadWithin`, `Ends.endsWithin` and `Ends.queuesWithin`: the clauses of `WritesWithin` on
  the threads and the queues. The first two compare with a state `s0` whose threads are those of the
  first one, but whose capability tables may be others.
- `aligned_all`, `kind_of_aligned`, `call_of_queue`, `receive_of_receiver`, `serving_eq`: what the
  two wait records of a thread say of each other, and who is in the queues of an endpoint.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Lifecycle.EndsLemmas

open Krepi.Spec
open Krepi.Spec.Lifecycle
open Krepi.Spec.Objects (ObjectRef)
open Krepi.Proofs.Waits.WaitCoreLemmas (bare)
open Krepi.Proofs.Lifecycle.RelationLemmas

variable {s s' s0 s1 s2 : State} {l m : List Ending} {e : Ending} {x u k : Nat}

/-! ## The two wait records -/

/-- The records of an aligned state agree for every number, those beyond the lists too. -/
theorem aligned_all (h : s.RecordsAligned) (x : Nat) : s.ipc.waitAt x = s.waits.ipcWait x := by
  by_cases hx : x < s.waits.threads.length
  · exact h.2 x hx
  · have hx := Nat.le_of_not_lt hx
    have e1 : s.waits.threadAt x = .fresh := Waits.WaitStateLemmas.threadAt_of_le hx
    have e2 : s.ipc.threadAt x = .fresh :=
      Ipc.IpcStateLemmas.threadAt_of_le (Nat.le_trans (Nat.le_of_eq h.1) hx)
    simp [Ipc.State.waitAt, e2, Waits.State.ipcWait, Waits.State.ipcKind, Waits.State.waitAt, e1,
      Ipc.ThreadSlot.fresh, Ipc.WaitRecord.fresh, Waits.ThreadSlot.fresh, Waits.WaitRecord.fresh,
      Waits.Links.none]

/-- The kinds of the two records of a thread: none, a call and a receive are the same in both. -/
theorem kind_of_aligned (h : s.RecordsAligned) (x : Nat) :
    ((s.ipc.waitAt x).kind = .none ↔ (s.waits.waitAt x).kind = .none) ∧
      ((s.ipc.waitAt x).kind = .call ↔ (s.waits.waitAt x).kind = .call) ∧
      ((s.ipc.waitAt x).kind = .receive ↔ (s.waits.waitAt x).kind = .receive) := by
  rw [aligned_all h x]
  cases hk : (s.waits.waitAt x).kind <;> simp [Waits.State.ipcWait, Waits.State.ipcKind, hk]

/-- A thread in the queue of an endpoint waits in a queued call. -/
theorem call_of_queue (h : Synced s) (hx : x ∈ s.ipc.queue k) :
    (s.ipc.replyAt x).call = .queued ∧ (s.ipc.waitAt x).kind = .call := by
  by_cases hk : k < s.ipc.table.capacity .endpoint
  · have q := (Ipc.QueueLemmas.queueOk_of_linked (h.calls.2.2.2.1.1 k hk)).queued x hx
    exact ⟨q.1, q.2.1⟩
  · have e : s.ipc.endpointAt k = .cleared := Ipc.IpcStateLemmas.endpointAt_of_le
      (Nat.le_trans (Nat.le_of_eq h.calls.1.2.1) (Nat.le_of_not_lt hk))
    rw [Ipc.State.queue, e, show Ipc.Endpoint.cleared.first = none from rfl,
      Ipc.IpcStateLemmas.queueFrom_none] at hx
    exact absurd hx List.not_mem_nil

/-- The receiver of an endpoint waits in a receive. -/
theorem receive_of_receiver (h : Synced s) (hr : (s.ipc.endpointAt k).receiver = some x) :
    (s.ipc.waitAt x).kind = .receive := by
  by_cases hk : k < s.ipc.table.capacity .endpoint
  · have q := h.calls.2.2.2.2.1.1 k hk
    simp only [Ipc.HomesLemmas.receiverWaitsFor, hr, Option.all_some, Bool.and_eq_true,
      beq_iff_eq] at q
    exact q.1.1.1.1.1.2
  · have e : s.ipc.endpointAt k = .cleared := Ipc.IpcStateLemmas.endpointAt_of_le
      (Nat.le_trans (Nat.le_of_eq h.calls.1.2.1) (Nat.le_of_not_lt hk))
    rw [e] at hr
    exact absurd hr (by simp [Ipc.Endpoint.cleared])

/-! ## A thread that waits on -/

/-- Its kind and its pause. -/
theorem SlotKept.kind (h : SlotKept s s' x) :
    (s'.waits.waitAt x).kind = (s.waits.waitAt x).kind ∧
      (s'.waits.waitAt x).pause = (s.waits.waitAt x).pause :=
  ⟨(congrArg Waits.WaitRecord.kind h.record :), (congrArg Waits.WaitRecord.pause h.record :)⟩

/-- Its call and the generation of its replies. -/
theorem SlotKept.call (h : SlotKept s s' x) :
    (s'.ipc.replyAt x).call = (s.ipc.replyAt x).call ∧
      (s'.ipc.replyAt x).generation = (s.ipc.replyAt x).generation :=
  ⟨(congrArg Ipc.ReplyRecord.call h.reply :), (congrArg Ipc.ReplyRecord.generation h.reply :)⟩

/-- Its queues. -/
theorem SlotKept.queuesOf (h : SlotKept s s' x) :
    s'.waits.queuesOf x = s.waits.queuesOf x :=
  Waits.WaitStateLemmas.queuesOf_congr (congrArg Waits.WaitRecord.kind h.record :)
    (congrArg Waits.WaitRecord.source h.record :) (congrArg Waits.WaitRecord.deadline h.record :)
    h.sources

/-- What holds of the source of a registration of it. -/
theorem SlotKept.registered (h : SlotKept s s' x) (f : Waits.Source → Bool) (i : Nat) :
    (s'.waits.registrationAt x i).any (fun r => f r.source) =
      (s.waits.registrationAt x i).any fun r => f r.source := by
  have e : ((s'.waits.registrationAt x i).map (·.source)).any f =
      ((s.waits.registrationAt x i).map (·.source)).any f := congrArg (·.any f) (h.sources i)
  rwa [Option.any_map, Option.any_map] at e

/-- What a completion with results would write. -/
theorem SlotKept.writeResults (h : SlotKept s s' x) (hb : s'.bounds = s.bounds)
    (r : Option Waits.Results) : s'.waits.writeResults x r = s.waits.writeResults x r := by
  have hf : (s'.waits.threadAt x).wait.form = (s.waits.threadAt x).wait.form :=
    (congrArg Waits.WaitRecord.form h.record :)
  have hb : s'.waits.bounds = s.waits.bounds := hb
  cases r with
  | none => exact h.results
  | some r => simp only [Waits.State.writeResults, h.context, h.results, hf, hb]

/-- It waits on after two steps when it does after each. -/
theorem SlotKept.trans (h : SlotKept s s1 x) (h' : SlotKept s1 s2 x) : SlotKept s s2 x where
  record := h'.record.trans h.record
  context := h'.context.trans h.context
  results := h'.results.trans h.results
  sources i := (h'.sources i).trans (h.sources i)
  run := h'.run.trans h.run
  reply := (congrArg (fun r : Ipc.ReplyRecord =>
    { r with serving := (s.ipc.replyAt x).serving }) h'.reply).trans h.reply

/-- After the end of its wait a thread has no wait and no pause. -/
theorem SlotEnded.kind (h : SlotEnded s s' e) :
    (s'.waits.waitAt e.thread).kind = .none ∧ (s'.waits.waitAt e.thread).pause = none :=
  ⟨(congrArg Waits.WaitRecord.kind h.record :),
    (congrArg Waits.WaitRecord.pause h.record :).trans h.pending.2⟩

/-! ## The steps in a row -/

/-- What ends of waits leave of the state that no thread, endpoint or queue holds. -/
theorem Ends.reads (h : Ends s s' l) :
    s'.caps = s.caps ∧ s'.table = s.table ∧ s'.bounds = s.bounds ∧ s'.homeAt = s.homeAt ∧
      s'.threadOf = s.threadOf ∧ s'.recordAt = s.recordAt ∧ s'.schedulable = s.schedulable :=
  ⟨(congrArg State.caps h.frame :), (congrArg State.table h.frame :),
    (congrArg State.bounds h.frame :), (congrArg State.homeAt h.frame :),
    (congrArg State.threadOf h.frame :),
    (congrArg State.recordAt h.frame :), (congrArg State.schedulable h.frame :)⟩

/-- Every thread waits on, or its wait is one of those that end. -/
theorem Ends.slot (h : Ends s s' l) (x : Nat) :
    SlotKept s s' x ∨ ∃ e ∈ l, e.thread = x ∧ SlotEnded s s' e := by
  by_cases hx : x ∈ l.map (·.thread)
  · obtain ⟨e, he, hex⟩ := List.mem_map.1 hx
    exact .inr ⟨e, he, hex, h.ended e he⟩
  · exact .inl (h.kept x hx)

/-- A wait that is gone is one of those that end. -/
theorem Ends.of_ended (h : Ends s s' l) (hk : (s.waits.waitAt x).kind ≠ .none)
    (hk' : (s'.waits.waitAt x).kind = .none) : ∃ e ∈ l, e.thread = x ∧ SlotEnded s s' e :=
  (Ends.slot h x).resolve_left fun K => hk ((SlotKept.kind K).1.symm.trans hk')

private theorem later_notMem (h : Ends s s1 l) (h' : Ends s1 s2 m) (he : e ∈ m) :
    e.thread ∉ l.map (·.thread) := fun hx => by
  obtain ⟨a, ha, hat⟩ := List.mem_map.1 hx
  have hk := (SlotEnded.kind (h.ended a ha)).1
  rw [hat] at hk
  exact (h'.ended e he).pending.1 hk

/-- A thread whose wait ends later waits on until then. -/
theorem Ends.later (h : Ends s s1 l) (h' : Ends s1 s2 m) (he : e ∈ m) :
    SlotKept s s1 e.thread := h.kept _ (later_notMem h h' he)

/-- A call that a thread serves is delivered. -/
theorem serving_eq (hl : s.threads.length = s.table.capacity .thread) (hm : s.ipc.ServingMatches)
    (x : Nat) : (s.ipc.replyAt x).serving =
      (s.ipc.replyAt x).serving.filter fun c => (s.ipc.replyAt c).call == .delivered := by
  cases hx : (s.ipc.replyAt x).serving with
  | none => rfl
  | some d =>
    have hlt : x < s.ipc.threadCapacity := by
      refine Nat.lt_of_not_le fun hle => ?_
      have e : s.ipc.threadAt x = .fresh :=
        Ipc.IpcStateLemmas.threadAt_of_le (Nat.le_trans (Nat.le_of_eq hl) hle)
      rw [Ipc.State.replyAt, e] at hx
      exact absurd hx (by simp [Ipc.ThreadSlot.fresh, Ipc.ReplyRecord.fresh])
    have hd := (hm x hlt).1
    simp only [hx, Option.all_some, Bool.and_eq_true] at hd
    exact (Option.filter_some_pos (p := fun c => (s.ipc.replyAt c).call == .delivered)
      hd.1).symm

/-- No wait ends between two states with the same threads, waits and endpoints, whatever they have
of words, of a ledger and of a dispatch. -/
theorem ends_quiet (hl : s.threads.length = s.table.capacity .thread)
    (hm : s.ipc.ServingMatches)
    (hf : { s' with
      ledger := s.ledger, endpoints := s.endpoints, threads := s.threads, dispatch := s.dispatch
      notifications := s.notifications, waiting := s.waiting, deadlines := s.deadlines } = s)
    (he : s'.endpoints = s.endpoints) (ht : s'.threads = s.threads)
    (hw : s'.waiting = s.waiting) (hq : s'.waits.queue = s.waits.queue) : Ends s s' [] := by
  have e1 : ∀ x, s'.ipc.threadAt x = s.ipc.threadAt x := fun x =>
    congrArg (fun l : List Ipc.ThreadSlot => l.getD x .fresh) ht
  have e2 : ∀ x, s'.waits.threadAt x = s.waits.threadAt x := fun x =>
    congrArg (fun l : List Waits.ThreadSlot => l.getD x .fresh) hw
  have e3 : ∀ k, s'.ipc.endpointAt k = s.ipc.endpointAt k := fun k =>
    congrArg (fun l : List Ipc.Endpoint => l.getD k .cleared) he
  have e4 : ∀ x, s'.ipc.replyAt x = s.ipc.replyAt x := fun x =>
    congrArg Ipc.ThreadSlot.reply (e1 x)
  have e5 : ∀ k, s'.ipc.queue k = s.ipc.queue k := fun k => by
    have hc : s'.ipc.threadCapacity = s.ipc.threadCapacity :=
      (congrArg (fun x : State => x.ipc.threadCapacity) hf :)
    rw [Ipc.State.queue, Ipc.State.queue, hc, e3 k]
    exact Ipc.IpcStateLemmas.queueFrom_congr
      (fun c => congrArg Ipc.ThreadSlot.wait (e1 c)) _ _
  have hz : ∀ x : Nat, (!(([] : List Ending).map (·.thread)).contains x) = true := fun _ => rfl
  refine
    { frame := hf
      bound := fun k => by rw [e3 k]
      once := List.nodup_nil
      kept := fun x _ =>
        { record := congrArg (fun y : Waits.ThreadSlot => bare y.wait) (e2 x)
          context := congrArg Waits.ThreadSlot.context (e2 x)
          results := congrArg Waits.ThreadSlot.results (e2 x)
          sources := fun i => congrArg (fun y : Waits.ThreadSlot =>
            (y.registrations.getD i none).map (·.source)) (e2 x)
          run := congrArg Ipc.ThreadSlot.run (e1 x)
          reply := congrArg (fun y : Ipc.ReplyRecord =>
            { y with serving := (s.ipc.replyAt x).serving }) (e4 x) }
      ended := fun e he => absurd he List.not_mem_nil
      serving := fun x => ?_
      queues := fun q => by rw [hq]; exact (List.filter_eq_self.2 fun x _ => hz x).symm
      calls := fun k => by rw [e5 k]; exact (List.filter_eq_self.2 fun x _ => hz x).symm
      receivers := fun k => ?_ }
  · simp only [e4]
    exact serving_eq hl hm x
  · rw [e3 k]
    cases (s.ipc.endpointAt k).receiver with
    | none => rfl
    | some r => rfl

/-- No wait ends when nothing happens. A call that a thread serves is delivered, so the calls
served are those that the relation keeps. -/
theorem Ends.refl (hl : s.threads.length = s.table.capacity .thread)
    (hm : s.ipc.ServingMatches) : Ends s s [] := ends_quiet hl hm rfl rfl rfl rfl rfl

private theorem not_contains_append (x : Nat) :
    (!(m.map (·.thread)).contains x && !(l.map (·.thread)).contains x) =
      !((l ++ m).map (·.thread)).contains x := by
  rw [List.map_append, List.contains_append, Bool.not_or, Bool.and_comm]

/-- The ends of two steps, one after the other. -/
theorem Ends.trans (h : Ends s s1 l) (h' : Ends s1 s2 m) : Ends s s2 (l ++ m) where
  frame := (congrArg (fun x : State => { x with
    ledger := s.ledger, endpoints := s.endpoints, threads := s.threads, dispatch := s.dispatch
    notifications := s.notifications, waiting := s.waiting, deadlines := s.deadlines })
    h'.frame).trans h.frame
  bound k := (h'.bound k).trans (h.bound k)
  once := by
    rw [List.map_append, List.nodup_append]
    refine ⟨h.once, h'.once, fun a ha b hb hab => ?_⟩
    obtain ⟨e, he, heb⟩ := List.mem_map.1 hb
    exact later_notMem h h' he (by rw [heb, ← hab]; exact ha)
  kept x hx := by
    rw [List.map_append, List.mem_append, not_or] at hx
    exact SlotKept.trans (h.kept x hx.1) (h'.kept x hx.2)
  ended e he := by
    by_cases hm : e ∈ m
    · have K := Ends.later h h' hm
      have E := h'.ended e hm
      exact
        { pending := by rw [← (SlotKept.kind K).1, ← (SlotKept.kind K).2]; exact E.pending
          record := by rw [E.record, K.record]
          context := E.context.trans K.context
          results := E.results.trans (SlotKept.writeResults K (Ends.reads h).2.2.1 _)
          sources := fun i => by rw [E.sources i, K.sources i]
          onSet := fun hg => (SlotKept.kind K).1.symm.trans (E.onSet hg)
          run := by rw [E.run, K.run]
          call := ⟨E.call.1, by rw [E.call.2, (SlotKept.call K).1, (SlotKept.call K).2]⟩ }
    · have hl := (List.mem_append.1 he).resolve_right hm
      have E := h.ended e hl
      have K : SlotKept s1 s2 e.thread := h'.kept _ fun hx => by
        obtain ⟨b, hb, hbe⟩ := List.mem_map.1 hx
        exact later_notMem h h' hb (by rw [hbe]; exact List.mem_map.2 ⟨e, hl, rfl⟩)
      exact
        { pending := E.pending
          record := K.record.trans E.record
          context := K.context.trans E.context
          results := K.results.trans E.results
          sources := fun i => (K.sources i).trans (E.sources i)
          onSet := E.onSet
          run := K.run.trans E.run
          call := ⟨(SlotKept.call K).1.trans E.call.1, (SlotKept.call K).2.trans E.call.2⟩ }
  serving x := by
    have hd : ∀ c, (s2.ipc.replyAt c).call = .delivered → (s1.ipc.replyAt c).call = .delivered :=
      fun c hc => by
        rcases Ends.slot h' c with K | ⟨e, -, rfl, E⟩
        · exact (SlotKept.call K).1.symm.trans hc
        · rw [E.call.1] at hc; cases hc
    rw [h'.serving x, h.serving x, Option.filter_filter]
    refine congrArg (Option.filter · _) (funext fun c => ?_)
    by_cases hc : (s2.ipc.replyAt c).call = .delivered
    · rw [hc, hd c hc]; rfl
    · rw [beq_eq_false_iff_ne.2 hc, Bool.and_false]
  queues q := by
    rw [h'.queues q, h.queues q, List.filter_filter]
    exact List.filter_congr fun x _ => not_contains_append x
  calls k := by
    rw [h'.calls k, h.calls k, List.filter_filter]
    exact List.filter_congr fun x _ => not_contains_append x
  receivers k := by
    rw [h'.receivers k, h.receivers k, Option.filter_filter]
    exact congrArg (Option.filter · _) (funext fun x =>
      (Bool.and_comm _ _).trans (not_contains_append x))

/-! ## The clauses of the write sets -/

/-- A thread after ends of waits that make ready the threads that they end, compared with a state
`s0` of the same threads. When the capability tables are others than in `s0`, a capability that
the pause of the thread names, in the table of its own process, must be live after the step if it
was before: no end of a wait ends a pause. With the tables of `s0` that is `Ends.reads`. -/
theorem Ends.threadWithin (h : Ends s s' l) (ht : s0.threads = s.threads)
    (hw : s0.waiting = s.waiting) (ha : s'.RecordsAligned)
    (hr : ∀ e ∈ l, e.thread = u → e.woken = true)
    (hp : ∀ e ∈ (s.waits.waitAt u).pause,
      (s0.homeAt u).any (fun p => p.slot == e.process && p.generation == e.epoch) = true →
        s0.caps.state.live e = true → s'.caps.state.live e = true) :
    SpecProperties.Lifecycle.threadWithin s0 s' u := by
  have e1 : s0.waits.threadAt u = s.waits.threadAt u :=
    congrArg (fun l : List Waits.ThreadSlot => l.getD u .fresh) hw
  have e2 : s0.ipc.threadAt u = s.ipc.threadAt u :=
    congrArg (fun l : List Ipc.ThreadSlot => l.getD u .fresh) ht
  have e3 : s0.waits.waitAt u = s.waits.waitAt u := congrArg Waits.ThreadSlot.wait e1
  have e4 : s0.ipc.replyAt u = s.ipc.replyAt u := congrArg Ipc.ThreadSlot.reply e2
  have e5 : ∀ i, s0.waits.registrationAt u i = s.waits.registrationAt u i := fun i =>
    congrArg (fun y : Waits.ThreadSlot => y.registrations.getD i none) e1
  have hf : ∀ k : Waits.WaitKind,
      bare (s'.waits.waitAt u) = { bare (s.waits.waitAt u) with kind := k } →
        { s'.waits.waitAt u with
          kind := (s.waits.waitAt u).kind, pause := (s.waits.waitAt u).pause
          queue := (s.waits.waitAt u).queue, direct := (s.waits.waitAt u).direct
          deadlines := (s.waits.waitAt u).deadlines } = s.waits.waitAt u := fun _ hb =>
    congrArg (fun r : Waits.WaitRecord => { r with
      kind := (s.waits.waitAt u).kind, pause := (s.waits.waitAt u).pause
      queue := (s.waits.waitAt u).queue, direct := (s.waits.waitAt u).direct
      deadlines := (s.waits.waitAt u).deadlines }) hb
  unfold SpecProperties.Lifecycle.threadWithin
  simp only [e1, e2, e3, e4, e5]
  rcases Ends.slot h u with K | ⟨e, he, rfl, E⟩
  · obtain ⟨k1, k2⟩ := SlotKept.kind K
    refine ⟨⟨.inr k1, k2.trans, hf _ K.record⟩, aligned_all ha u, ?_, K.context,
      fun i _ => .inl (K.sources i), ?_, h.serving u, fun e he hh => ?_⟩
    · rw [ite_eq_left (And.intro k1 k2)]; exact K.run
    · rw [ite_eq_left k1]; exact ⟨K.results, K.reply⟩
    · rw [ite_eq_right fun hx => Bool.false_ne_true (hx.2.symm.trans (hp e he hh hx.1))]
      exact k2.trans he
  · obtain ⟨k1, k2⟩ := SlotEnded.kind E
    have k3 : (s'.waits.waitAt e.thread).kind ≠ (s.waits.waitAt e.thread).kind := fun hx =>
      E.pending.1 (hx.symm.trans k1)
    refine ⟨⟨.inl k1, fun _ => k2, hf _ E.record⟩, aligned_all ha _, ?_, E.context,
      fun i _ => ?_, ?_, h.serving _, fun a ha' => ?_⟩
    · rw [ite_eq_right fun hx => k3 hx.1]
      exact E.run.trans (ite_eq_left (hr e he rfl))
    · by_cases hg : i ∈ e.gone
      · exact .inr ⟨E.onSet (List.ne_nil_of_mem hg), k1,
          Option.map_eq_none_iff.1 ((E.sources i).trans (ite_eq_left hg))⟩
      · exact .inl ((E.sources i).trans (ite_eq_right hg))
    · rw [ite_eq_right k3]; exact E.call
    · rw [E.pending.2] at ha'; exact absurd ha' (Option.not_mem_none a)

/-- The end of the wait of a thread is one that the step on process slot `w` may make, with
`PeerClosed` in the phases 2 to 5, when each of the ends is. The state `s0` has the threads of the
first one, and may have other capability tables. -/
theorem Ends.endsWithin {w : Nat} (h : Ends s s' l) (hw : s0.waiting = s.waiting)
    (hb : s0.bounds = s.bounds)
    (hm : ∀ e ∈ l, e.thread = u → SpecProperties.Lifecycle.mayEnd s0 w u = true)
    (hr : ∀ e ∈ l, e.thread = u → 2 ≤ (s0.recordAt w).stage → (s0.recordAt w).stage ≤ 5 →
      (s.waits.waitAt u).kind ≠ .waitSet → e.results = some (.only .peerClosed)) :
    SpecProperties.Lifecycle.endsWithin s0 s' w u := by
  have e1 : s0.waits.threadAt u = s.waits.threadAt u :=
    congrArg (fun l : List Waits.ThreadSlot => l.getD u .fresh) hw
  unfold SpecProperties.Lifecycle.endsWithin
  simp only [e1, hb]
  intro hk hk'
  obtain ⟨e, he, hu, E⟩ := Ends.of_ended h (x := u) hk hk'
  refine ⟨hm e he hu, fun h2 h5 hs => ?_⟩
  have R := E.results
  rw [hu, hr e he hu h2 h5 hs] at R
  exact R

/-- Every queue after ends of waits is the one from before without the threads whose wait has
ended, and is linked. -/
theorem Ends.queuesWithin (hs : Synced s) (hs' : Synced s') (h : Ends s s' l) :
    SpecProperties.Lifecycle.queuesWithin s s' := by
  have hf : ∀ x, (s.waits.waitAt x).kind ≠ .none → (!(l.map (·.thread)).contains x) =
      ((s'.waits.waitAt x).kind == (s.waits.waitAt x).kind) := fun x hk => by
    by_cases hx : x ∈ l.map (·.thread)
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
      exact (congrArg (fun b => !b) (List.contains_iff_mem.2 hx)).trans
        (beq_eq_false_iff_ne.2 fun hc =>
          hk (hc.symm.trans (SlotEnded.kind (h.ended e he)).1)).symm
    · exact (congrArg (fun b => !b)
        (Bool.eq_false_iff.2 fun hc => hx (List.contains_iff_mem.1 hc))).trans
        (beq_iff_eq.2 (SlotKept.kind (h.kept x hx)).1).symm
  have hq : ∀ q, s'.waits.queue q = (s.waits.queue q).filter fun x =>
      (s'.waits.waitAt x).kind == (s.waits.waitAt x).kind := fun q => by
    rw [h.queues q]
    exact List.filter_congr fun x hx => hf x (Waits.WaitStateLemmas.kind_of_mem_queuesOf
      ((Waits.WaitQueueLemmas.chained_of_settled hs.waits.1
        (Waits.WaitQueueLemmas.holds_iff.1 hs.waits.2).1).member q x hx))
  have hi : ∀ x, (s.ipc.waitAt x).kind ≠ .none → (s.waits.waitAt x).kind ≠ .none := fun x hk hc =>
    hk ((kind_of_aligned hs.aligned x).1.2 hc)
  refine ⟨hq _, fun k _ => ⟨hq _, hq _⟩, fun k _ => ⟨?_, ?_⟩, hs'.waits.2.1, hs'.waits.2.2.1,
    hs'.waits.2.2.2.1, hs'.calls.2.2.2.1⟩
  · rw [h.calls k]
    exact List.filter_congr fun x hx => hf x (hi x (by rw [(call_of_queue hs hx).2]; decide))
  · rw [h.receivers k]
    cases hv : (s.ipc.endpointAt k).receiver with
    | none => rfl
    | some v =>
      rw [Option.filter_some, Option.filter_some,
        hf v (hi v (by rw [receive_of_receiver hs hv]; decide))]

end Krepi.Proofs.Lifecycle.EndsLemmas
