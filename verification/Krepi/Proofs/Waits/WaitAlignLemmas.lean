module

public import Krepi.SpecProperties.Waits.Align
import Mathlib.Util.CountHeartbeats
public import Krepi.Proofs.Waits.WaitStepLemmas
import Krepi.Proofs.Ipc.IpcStateLemmas

/-!
# Waits: the alignment with the IPC specification

The six statements of `Krepi.SpecProperties.Waits.Align`, each under the name
of its registered theorem. They come from two facts:

- `ipcWait_congr`: the projection of the wait of a thread reads its record but
  for the links in the waiter queue of a notification and in the deadline
  table, and the sources of its registrations. So a step keeps the projection of
  every thread whose wait it neither begins nor ends (`endStep_ipcWait_ne`,
  `beginStep_ipcWait_ne`, `ipcWait_of_keeps`);
- `aligned_modifyThread`: a write of one thread slot of the IPC state keeps two
  aligned states aligned when it changes the wait record there as the step here
  changes the projection.

`beginAligned` and `deliverAligned` hold on every state and use what the two
entries write (`Krepi.Proofs.Waits.WaitBeginLemmas`, `opened`). The other
statements use the end of a wait as a step (`EndStep`): `endStep_ipcWait` is
the projection of the thread whose wait has ended. `sourceReady_ipc` says when
`State.sourceReady` of the IPC specification ends a wait, in the words of this
component (`WaitsAt`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Waits.WaitAlignLemmas

open Krepi.Spec Krepi.Spec.Waits
open Krepi.Spec.Objects (ObjectRef)
open Krepi.Spec.Capabilities (EntryRef)
open Krepi.SpecProperties.Waits
open Krepi.Proofs.Waits.WaitStateLemmas Krepi.Proofs.Waits.WaitCoreLemmas
open Krepi.Proofs.Waits.WaitQueueLemmas Krepi.Proofs.Waits.WaitEntryLemmas
open Krepi.Proofs.Waits.WaitBeginLemmas Krepi.Proofs.Waits.WaitEndLemmas
open Krepi.Proofs.Waits.WaitStepLemmas

variable {s s' : State} {e : WriteEntry} {t x : Nat} {r : Option Results}
  {p : Option EntryRef} {gone : List Nat} {k : WaitKind} {src : Option ObjectRef}
  {es : List EntryRef} {d : UInt64} {ws ds : List Nat} {ep : ObjectRef} {i : Ipc.State}

/-! ## When the projection of a wait is equal in two states -/

/-- The projection of the wait of a thread is equal in two states when its
record is equal but for its links, the sources of its registrations are equal
and, unless it waits on a notification, the `queue` links of its record are. -/
theorem ipcWait_congr (h : bare (s'.waitAt x) = bare (s.waitAt x))
    (hr : ∀ j, (s'.registrationAt x j).map (·.source) = (s.registrationAt x j).map (·.source))
    (hq : (s.waitAt x).kind ≠ .notification → (s'.waitAt x).queue = (s.waitAt x).queue) :
    s'.ipcWait x = s.ipcWait x := by
  obtain ⟨e1, e2, e3, e4, e5, -, e7⟩ := bare_fields h
  have hs : ∀ j, (s'.registrationAt x j).map (·.source.object) =
      (s.registrationAt x j).map (·.source.object) := fun j => by
    simpa [Option.map_map, Function.comp_def] using congrArg (Option.map Source.object) (hr j)
  simp only [State.ipcWait, State.ipcKind, positionsWith_congr hr, hs, e1, e2, e3, e4, e5, e7]
  by_cases hn : (s.waitAt x).kind = .notification
  · simp [hn]
  · simp [hn, hq hn]

/-- A wait that is kept with its entries and its `queue` links has the same
projection. -/
theorem ipcWait_of_keeps (h : Keeps s s' x) (he : (s'.waitAt x).entries = (s.waitAt x).entries)
    (hq : (s.waitAt x).kind ≠ .notification → (s'.waitAt x).queue = (s.waitAt x).queue) :
    s'.ipcWait x = s.ipcWait x := by
  obtain ⟨e1, e2, e4, e5, e6, e7, hr, -⟩ := h
  exact ipcWait_congr (by simp only [bare, e1, e2, he, e4, e5, e6, e7]) hr hq

/-- The end of a wait keeps the projection of every other thread. -/
theorem endStep_ipcWait_ne (h : EndStep s s' t r p gone) (hx : x ≠ t) :
    s'.ipcWait x = s.ipcWait x :=
  ipcWait_congr (h.record x hx) (h.sources x hx) (h.queueLinks x hx)

/-- The beginning of a wait keeps the projection of every other thread. -/
theorem beginStep_ipcWait_ne (h : BeginStep s s' t k src es d ws ds) (hx : x ≠ t) :
    s'.ipcWait x = s.ipcWait x :=
  ipcWait_congr (h.other hx) (h.sources x) fun hn => by
    have := (h.record_links x (by rwa [h.kind_ne hx])).1
    rwa [ite_eq_right hx] at this

/-- The projection of the thread whose wait has ended: that before the end with
the kind none, the pause of the end and no links, when a call had left the queue
of its endpoint. -/
theorem endStep_ipcWait (hs : Settled s) (h : EndStep s s' t r p gone)
    (ht : t < s.threadCapacity) (hc : (s.waitAt t).kind = .call → (s.waitAt t).queue = .none) :
    s'.ipcWait t =
      { s.ipcWait t with kind := .none, pause := p, prev := none, next := none } := by
  obtain ⟨f1, f2, f3, f4, -⟩ := h.fields t
  simp only [State.ipcWait, State.ipcKind, h.kind_self, h.pause_self, f1, f2, f3, f4,
    endStep_queue_none hs h ht hc]
  rfl

/-! ## Writes of an aligned IPC state -/

/-- A write of thread slot `t` of an aligned IPC state gives a state aligned
with the one after a step here, when it changes the wait record as the step
changes the projection of `t`, and the step keeps that of every other thread. -/
theorem aligned_modifyThread (ha : s.Aligned i) (hl : s'.threads.length = s.threads.length)
    (f : Ipc.ThreadSlot → Ipc.ThreadSlot) (g : Ipc.WaitRecord → Ipc.WaitRecord)
    (hf : ∀ u, (f u).wait = g u.wait)
    (ht : t < s.threads.length → s'.ipcWait t = g (s.ipcWait t))
    (ho : ∀ x, x ≠ t → s'.ipcWait x = s.ipcWait x) : s'.Aligned (i.modifyThread t f) := by
  refine ⟨(Krepi.Proofs.Ipc.IpcStateLemmas.modifyThread_length i t f).trans
    (ha.1.trans hl.symm), fun x hx => ?_⟩
  rw [hl] at hx
  change ((i.modifyThread t f).threadAt x).wait = _
  rw [Krepi.Proofs.Ipc.IpcStateLemmas.threadAt_modifyThread, ha.1]
  by_cases hxt : x = t
  · subst hxt
    rw [ite_eq_left ⟨rfl, hx⟩, hf, ht hx]
    exact congrArg g (ha.2 x hx)
  · rw [ite_eq_right fun h => hxt h.1, ho x hxt]
    exact ha.2 x hx

/-- The readiness of a thread is not in the projection. -/
theorem aligned_enqueue (ha : s.Aligned i) : s.Aligned (i.enqueue t) :=
  aligned_modifyThread ha rfl _ id (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl

/-- The endpoints of the projection of a wait on a wait set are those at which
the thread waits. -/
theorem mem_endpoints (hw : s.WellFormed) (hk : (s.waitAt t).kind = .waitSet) :
    ep ∈ ((s.positionsWith t (·.kind == .endpoint)).filterMap fun j =>
      (s.registrationAt t j).map (·.source.object)) ↔ ∃ j, WaitsAt s t ep j := by
  rw [List.mem_filterMap]
  refine exists_congr fun j => ?_
  rw [mem_positionsWith]
  unfold WaitsAt
  cases hy : s.registrationAt t j with
  | none => simp
  | some y =>
    have hj : j < WAIT_SET_SOURCES :=
      (thread_shape hw t).2.2.2.2.1 ▸ (lt_of_registration hy).2
    simp [hj, hk]

/-- `State.sourceReady` of the IPC specification, where the kind of the wait of
`t` is that of the projection: it ends the wait and makes the thread ready when
the thread waits at the endpoint here, and changes nothing otherwise. -/
theorem sourceReady_ipc (hw : s.WellFormed) (hk : (i.waitAt t).kind = s.ipcKind t) :
    ((∃ j, WaitsAt s t ep j) → i.sourceReady ep t = (i.modifyWait t fun w =>
        { w with kind := .none, prev := none, next := none }).enqueue t) ∧
      ((¬ ∃ j, WaitsAt s t ep j) → i.sourceReady ep t = i) := by
  unfold Ipc.State.sourceReady
  rw [hk]
  by_cases h : (s.waitAt t).kind = .waitSet
  · have hc := mem_endpoints (ep := ep) hw h
    rw [← List.contains_iff_mem] at hc
    unfold State.ipcKind
    rw [h, ← hc]
    exact ⟨fun h1 => ite_eq_left h1, fun h1 => ite_eq_right h1⟩
  · refine ⟨fun ⟨_, h1, _⟩ => absurd h1 h, fun _ => ?_⟩
    split
    · rename_i l h1
      exfalso
      unfold State.ipcKind at h1
      cases h2 : (s.waitAt t).kind <;> simp_all
    · rfl

/-! ## The statements -/

/-- `begin` for a thread is, on the projection, the beginning of the wait in the
IPC specification. -/
theorem beginAligned : BeginAligned := by
  intro s s' i c k ep y z d now ha h
  obtain ⟨-, -, -, -, -, rfl⟩ := begin_ok h
  have hc := startWait_core s c.slot.toNat k.kind (some ep) (y :: z.toList) d
  have hq := startWait_links s c.slot.toNat k.kind (some ep) (y :: z.toList) d
  refine aligned_modifyThread ha (hc.threads.trans (modifyWait_frame s _ _).2.2.2.2) _
    (fun w => ⟨ipcKindOf k, ep, y :: z.toList, w.generation + 1, d, none, none, none⟩)
    (fun _ => rfl) (fun hx => ?_) fun x hx => ?_
  · have hb := hc.record c.slot.toNat
    have h1 := (hq c.slot.toNat).1
    rw [waitAt_opened_self hx] at hb h1
    obtain ⟨e1, e2, e3, e4, e5, -, e7⟩ := bare_fields hb
    simp only [State.ipcWait, State.ipcKind, e1, e2, e3, e4, e5, e7, h1]
    cases k <;> rfl
  · have hb := hc.record x
    obtain ⟨h1, -, h3⟩ := hq x
    rw [waitAt_opened_ne hx] at hb h1
    exact ipcWait_congr hb (fun j => by rw [h3 j]) fun _ => h1

/-- `deliver` of a call is, on the projection, `State.deliverWait` of the IPC
specification. -/
theorem deliverAligned : DeliverAligned := by
  intro s s' i c ha h
  obtain ⟨-, hk, rfl⟩ := deliver_ok h
  refine aligned_modifyThread ha (modifyWait_frame s _ _).2.2.2.2 _
    (fun w => { w with entries := w.entries.take 1 }) (fun _ => rfl) (fun hx => ?_)
    fun x hx => ?_
  · simp [State.ipcWait, State.ipcKind, waitAt_modifyWait, hx, hk]
  · have hr := waitAt_modifyWait s c.slot.toNat
      (fun w => { w with entries := w.entries.take 1 }) x
    rw [ite_eq_right fun h => hx h.1] at hr
    exact ipcWait_congr (congrArg bare hr)
      (fun j => by rw [(modifyWait_reads s _ _ x).2.2.2 j]) fun _ => congrArg WaitRecord.queue hr

/-- `complete` of a pending call or receive is, on the projection,
`State.complete` of the IPC specification. -/
theorem completeAligned : CompleteAligned := by
  intro s s' i c g o r res hw hh ha hp _ hq h
  obtain ⟨hl, ⟨-, -, he⟩ | ⟨hp', -, -⟩⟩ := complete_step hw hh h
  · exact aligned_modifyThread ha he.threads _
      (fun w => { w with kind := .none, pause := o.pause, prev := none, next := none })
      (fun _ => rfl)
      (fun _ => endStep_ipcWait (holds_iff.1 hh).1 he (resolveThread_ok hl).2.1 hq)
      fun _ => endStep_ipcWait_ne he
  · cases hp.symm.trans hp'

/-- `source_ready` is, on the projection, `State.sourceReady` of the IPC
specification. -/
theorem sourceReadyAligned : SourceReadyAligned := by
  intro s s' i ep b r hw hh ha h
  have hs := (holds_iff.1 hh).1
  obtain ⟨hl, hc⟩ := sourceReady_step hw hh h
  have ht := (resolveThread_ok hl).2.1
  obtain ⟨h1, h2⟩ := sourceReady_ipc (ep := ep) hw
    (congrArg Ipc.WaitRecord.kind (ha.2 b.slot.toNat (hw.2.2.1 ▸ ht)))
  rcases hc with ⟨j, hj, -, -, he⟩ | ⟨hn, rfl, -⟩
  · rw [h1 ⟨j, hj⟩]
    refine aligned_enqueue (aligned_modifyThread ha he.threads _
      (fun w => { w with kind := .none, prev := none, next := none }) (fun _ => rfl)
      (fun _ => ?_) fun _ => endStep_ipcWait_ne he)
    refine (endStep_ipcWait hs he ht fun h3 => ?_).trans
      (congrArg (fun q => ({ s.ipcWait b.slot.toNat with
        kind := .none, pause := q, prev := none, next := none } : Ipc.WaitRecord))
        (ends_of_endStep hw hs he).unpaused.symm)
    rw [hj.1] at h3; cases h3
  · rwa [h2 hn]

/-- Both specifications decide alike whether a deadline has passed. -/
theorem deadlinesAligned : DeadlinesAligned := fun _ _ => rfl

/-- An entry but `begin`, `deliver` and `complete` keeps the projection of every
wait of the IPC component. -/
theorem ownEntry_ipcWait (he : e ∉ [WriteEntry.begin, .deliver, .complete])
    (hw : s.WellFormed) (hs : s.Holds) (h : State.Step e s s')
    (hx : waitsInIpc s x ∨ waitsInIpc s' x) : s'.ipcWait x = s.ipcWait x := by
  rcases step_cases hw hs h with q | ⟨u, r, p, gone, q⟩ | ⟨u, k, src, es, d, ws, ds, q⟩
  · have hk : (s.waitAt x).kind ≠ .none := by
      simp only [waitsInIpc, (q.fields x).1, or_self] at hx
      rcases hx with hx | hx <;> rw [hx] <;> decide
    exact ipcWait_of_keeps (quiet_keeps q hk)
      ((q.entries x).resolve_right fun h1 => he (by rw [h1.1]; decide))
      fun _ => (q.fields x).2.2.2.2.2
  · have hu : x ≠ u := by
      rintro rfl
      have := q.own fun h1 => he (by rw [h1]; decide)
      simp only [waitsInIpc, q.kind, reduceCtorEq, or_self, or_false] at hx
      exact hx.elim this.1 this.2
    exact ipcWait_of_keeps (q.keeps x hu) (q.fields x).2.1 (q.links x hu)
  · refine beginStep_ipcWait_ne q.toBeginStep ?_
    rintro rfl
    have := q.own fun h1 => he (by rw [h1]; decide)
    simp only [waitsInIpc, q.idle, q.toBeginStep.kind, reduceCtorEq, or_self, false_or] at hx
    exact hx.elim this.1 this.2

/-- The entries of this component keep the waits of the IPC component. -/
theorem ownEntriesAligned : OwnEntriesAligned := by
  refine ⟨fun _ _ _ he hw hs h _ => ownEntry_ipcWait he hw hs h,
    fun s s' c g o r hw hs h x hx _ => ?_⟩
  obtain ⟨-, ⟨-, -, he⟩ | ⟨-, rfl, -⟩⟩ := complete_step hw hs h
  · exact endStep_ipcWait_ne he hx
  · rfl

end Krepi.Proofs.Waits.WaitAlignLemmas
