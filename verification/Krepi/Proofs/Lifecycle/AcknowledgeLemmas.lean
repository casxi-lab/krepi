module

public import Krepi.Proofs.Lifecycle.ActsLemmas
public import Krepi.Proofs.Lifecycle.EntryLemmas
public import Krepi.Proofs.Lifecycle.LayerLemmas
public import Krepi.Proofs.Vm.ReturnLemmas
import Krepi.Proofs.Ipc.IpcStateLemmas
import Krepi.Proofs.Objects.TableLemmas
import Krepi.Proofs.Vm.AcknowledgeLemmas
import Krepi.Proofs.Vm.OtherLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Lifecycle: the invariants after a step, and after an acknowledgement

**Any step on one process slot.** `Acts s s' i` and `Fades s s'` say what a step leaves. From them:

- `Acts.trans`, `acts_of_sheds` and `fades_of_sheds` give the two relations for a step of several
  writes and for one that writes no thread, no wait, no ledger and no dispatch;
- `Acts.nine` gives the nine invariants that read no wait, from what the step does to slot `i`; two
  of them, `SpacesMatch` and `LayersHold`, it takes as they are after the step;
- `Acts.wellFormed`, `Acts.threadsRemoved` and `Acts.swept` give the other three. `Fades.sweptAt`
  is the last for one process: what a scan newly passes is `scanGone`, and everything else fades.

**A step from sub-step 6a on.** `holds_of_late` gives the twelve together for a step of a dying
process whose scans are over and that writes its progress, its address space and its pages alone.
`holds_of_progress` and `holds_of_space` are two cases of it.

**The acknowledgement.** `acknowledge_ok` lists its successes, `frame_ok` is the state after the
return of a frame, and `acknowledge_holds` gives the twelve invariants.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Lifecycle.AcknowledgeLemmas

open Krepi.Spec
open Krepi.Spec.Lifecycle
open Krepi.Spec.Objects (Item ObjectRef ObjectTable Pool)
open Krepi.Proofs.Objects (except_bind_ok except_pure_ok)
open Krepi.Proofs.Lifecycle.RelationLemmas Krepi.Proofs.Lifecycle.FrameLemmas
open Krepi.Proofs.Lifecycle.ActsLemmas Krepi.Proofs.Lifecycle.DescentLemmas
open Krepi.Proofs.Lifecycle.KernelLemmas Krepi.Proofs.Lifecycle.LayerLemmas
open Krepi.Proofs.Vm.FitsLemmas (withCursor)
open Krepi.Proofs.Vm.ReturnLemmas (returned revokeNext stepOf)

variable {s s' : State} {i j : Nat}

/-! ## The two relations of a step -/

/-- Two steps on one slot are a step on it. -/
theorem Acts.trans {s'' : State} (h : Acts s s' i) (h' : Acts s' s'' i) : Acts s s'' i where
  roles := SameRoles.trans h.roles h'.roles
  records j hj := (h'.records j hj).trans (h.records j hj)
  length := h'.length.trans h.length
  links := ⟨h'.links.1.trans h.links.1, h'.links.2.1.trans h.links.2.1,
    h'.links.2.2.1.trans h.links.2.2.1, h'.links.2.2.2.trans h.links.2.2.2⟩
  creator := h'.creator.trans h.creator
  ledgerTable := h'.ledgerTable.trans h.ledgerTable
  staged := h'.staged.trans h.staged
  rises k := Nat.le_trans (h.rises k) (h'.rises k)

/-- A table sheds nothing against itself. -/
theorem Sheds.refl (t : ObjectTable) : Sheds t t := ⟨rfl, rfl, fun _ _ => .inl rfl⟩

/-- Where every slot keeps its state and its generation, nothing is released. -/
theorem released_of_marks {t t' : ObjectTable} (h : ∀ q k,
    (t'.slot? q k).map (fun x => (x.state, x.generation)) =
      (t.slot? q k).map (fun x => (x.state, x.generation))) (q : Pool) (k : Nat) :
    releasedAt t t' q k = false := by
  unfold releasedAt
  rw [(reads_of_mark (h q k)).1]
  cases (t.slot? q k).bind (·.owner?) <;> rfl

/-- A step that keeps the records, the homes, the staging and the relations of the ledger, and that
occupies no slot of the object table, is one on any record. -/
theorem acts_of_sheds (h : Sheds s.table s'.table) (hh : s'.homes = s.homes)
    (hp : s'.processes = s.processes) (hc : s'.ledger.creator = s.ledger.creator)
    (hl : s'.ledger.state.table = s.ledger.state.table) (hs : s'.staged = s.staged) (i : Nat) :
    Acts s s' i := by
  have hr : s'.recordAt = s.recordAt := by funext j; simp only [State.recordAt, hp]
  exact
    { roles := Sheds.roles h hh
      records := fun j _ => by rw [hr]
      length := by rw [hp]
      links := by rw [hr]; exact ⟨rfl, rfl, rfl, rfl⟩
      creator := hc
      ledgerTable := hl
      staged := hs
      rises := Sheds.rises h .notification }

/-- When a step makes no record alive, a process that is alive after it was alive before it. -/
theorem alive_of (hl : s'.live = s.live)
    (h : ∀ j, (s'.recordAt j).state = .alive → (s.recordAt j).state = .alive) {p : ObjectRef}
    (ha : s'.alive p = true) : s.alive p = true := by
  simp only [State.alive, hl, Bool.and_eq_true, beq_iff_eq] at ha ⊢
  exact ⟨ha.1, h _ ha.2⟩

/-- **A step that writes no thread, no wait, no ledger and no dispatch fades**, when it makes no
process alive, occupies no slot and clears the endpoints that it releases. -/
theorem fades_of_sheds (h : Acts s s' i) (ht : Sheds s.table s'.table)
    (hw : s'.ledger = s.ledger ∧ s'.threads = s.threads ∧ s'.waiting = s.waiting ∧
      s'.dispatch = s.dispatch)
    (hn : s'.endpoints.length = s.endpoints.length ∧
      s'.notifications.length = s.notifications.length)
    (he : ∀ k, s'.ipc.endpointAt k = s.ipc.endpointAt k ∨
      s'.ipc.endpointAt k = .cleared ∧ s'.occupied .endpoint k = false)
    (hi : (s'.recordAt i).state = .alive → (s.recordAt i).state = .alive) : Fades s s' := by
  obtain ⟨hl, hth, hwt, hd⟩ := hw
  have e1 : s'.ipc.threadAt = s.ipc.threadAt := by
    funext t; simp only [State.ipc, Ipc.State.threadAt, hth]
  have e2 : s'.waits.waitAt = s.waits.waitAt := by
    funext t; simp only [State.waits, Waits.State.waitAt, Waits.State.threadAt, hwt]
  have e3 : s'.ipc.replyAt = s.ipc.replyAt := by funext t; simp only [Ipc.State.replyAt, e1]
  have e4 : s'.ipc.waitAt = s.ipc.waitAt := by funext t; simp only [Ipc.State.waitAt, e1]
  have hq : ∀ k, s'.ipc.queue k = s.ipc.queue k ∨ s'.ipc.queue k = [] := fun k => by
    unfold Ipc.State.queue
    rcases he k with e | ⟨e, -⟩
    · left
      have hc : s'.ipc.threadCapacity = s.ipc.threadCapacity :=
        congrFun (SameRoles.reads h.roles).1 .thread
      rw [e, hc]
      exact Ipc.IpcStateLemmas.queueFrom_congr (fun c => congrFun e4 c) _ _
    · right
      rw [e]
      cases s'.ipc.threadCapacity <;> rfl
  have ho : ∀ q k o, s'.ownerAt q k = some o → s.ownerAt q k = some o := fun q k o h => by
    rw [← (Sheds.occupied ht (occupied_iff.2 ⟨o, h⟩)).2.1]
    exact h
  exact
    { roles := h.roles
      alive := fun p => alive_of (SameRoles.reads h.roles).2.2.2.1 fun j => by
        by_cases e : j = i
        · subst e; exact hi
        · rw [h.records j e]; exact id
      lengths := ⟨congrArg List.length hth, congrArg List.length hwt, hn.1, hn.2⟩
      run := fun t => .inl (by rw [e1])
      current := fun t h => by unfold State.isCurrent at h ⊢; rwa [hd] at h
      waits := fun t => by rw [e2]; exact ⟨id, id⟩
      ipcWaits := fun t => by rw [e4]; exact ⟨id, id⟩
      calls := fun t => .inl (by rw [e3])
      through := fun t _ => by rw [e4]; exact ⟨rfl, rfl⟩
      serving := fun t => by rw [e3]; exact id
      source := fun t => by rw [hl]; exact id
      lent := fun t => by rw [hl]; exact id
      receiver := fun k t h => by
        rcases he k with e | ⟨e, -⟩
        · rwa [e] at h
        · rw [e] at h; exact absurd h (by simp [Ipc.Endpoint.cleared])
      first := fun k h => by
        rcases he k with e | ⟨e, -⟩
        · rwa [e]
        · rw [e]; rfl
      queue := fun k t h => by
        rcases hq k with e | e
        · rwa [e] at h
        · rw [e] at h; exact absurd h (by simp)
      bound := fun k h => by
        obtain ⟨h1, -, h2, -⟩ := Sheds.occupied ht h
        rcases he k with e | ⟨-, e⟩
        · exact ⟨h1, h2, by rw [e]⟩
        · exact absurd (h.symm.trans e) (by simp)
      owners := ho }

/-! ## The nine invariants that read no wait -/

/-- **The nine invariants that read no wait**, from what the step does to slot `i`: its record
matches its state; its registrations, if they change, are distinct and of no later generation; the
root stays alive; and the plans of its address space are settled. The address spaces and the layers
below are given as they are after the step. -/
theorem Acts.nine (h : Acts s s' i) (hs : s.Holds)
    (matched : s.occupied .process i = true → (s'.recordAt i).matched = true)
    (watches : (s'.recordAt i).watches ≠ (s.recordAt i).watches →
      ((s'.recordAt i).watches.filterMap (·.map (·.notification))).Nodup ∧
        ∀ w ∈ (s'.recordAt i).watches.filterMap id, w.notification.generation.toNat ≤
          (s'.generationAt .notification w.notification.slot.toNat).toNat)
    (root : s.ownerAt .process i = some .kernel → (s'.recordAt i).state = .alive)
    (spaces : s'.SpacesMatch) (others : ∀ j, j ≠ i → s'.spaceAt j = s.spaceAt j)
    (plans : s.occupied .process i = true →
      (s'.spaceAt i).reset = decide (8 ≤ (s'.recordAt i).stage) ∧
        ((s'.recordAt i).state ≠ .alive → (s'.spaceAt i).untaken = 0 ∧
          ((s'.spaceAt i).head.inFlight = true → (s'.recordAt i).progress = some .frames)))
    (layers : s'.LayersHold) :
    s'.ReasonMatches ∧ s'.WatchesDistinct ∧ s'.ChildrenLinked ∧ s'.OwnersAcyclic ∧ s'.RootAlive ∧
      s'.SpacesMatch ∧ s'.PlansSettled ∧ s'.ThreadsPaired ∧ s'.LayersHold := by
  obtain ⟨-, k2, k3, k4, k5, -, -, k8, -, k10, k11, k12⟩ := hs
  exact ⟨Acts.reasonMatches h k2 matched, Acts.watchesDistinct h k3 watches,
    Acts.childrenLinked h k4, SameRoles.ownersAcyclic h.roles k5, Acts.rootAlive h k8 root, spaces,
    Acts.plansSettled h k10 others plans,
    Acts.threadsPaired h k11 fun t _ =>
      SameRoles.threadSlots h.roles k12.2.1.1.1 layers.2.1.1.1 t, layers⟩

/-! ## The lists and the records -/

/-- The records of the list are those of its slots. -/
theorem mem_records {r : Record} :
    r ∈ s.processes ↔ ∃ j < s.processes.length, s.recordAt j = r := by
  have e : ∀ j (hj : j < s.processes.length), s.recordAt j = s.processes[j] := fun j hj => by
    simp only [State.recordAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
      Option.getD_some]
  constructor
  · intro h
    obtain ⟨j, hj, h⟩ := List.getElem_of_mem h
    exact ⟨j, hj, (e j hj).trans h⟩
  · rintro ⟨j, hj, rfl⟩
    rw [e j hj]
    exact List.getElem_mem hj

/-- The shape of a record reads the capacities and the pool numbers alone. -/
theorem SameRoles.recordShaped (h : SameRoles s s') : s'.recordShaped = s.recordShaped := by
  have hc := (SameRoles.reads h).1
  have hs : s'.caps.state.slots = s.caps.state.slots :=
    congrArg (fun c : Objects.Capacities => c.record.capabilitySlots.toNat) h.caps
  have hn : ∀ q, s'.table.number q = s.table.number q := fun q => by
    simp only [ObjectTable.number, ObjectTable.numberNat, h.first]
  have hg : s'.registrationShaped = s.registrationShaped := by
    funext w; simp only [State.registrationShaped, hc, hn]
  have hw : s'.cursorWithin = s.cursorWithin := by
    funext p; cases p <;> simp only [State.cursorWithin, hc, hs]
  funext r
  simp only [State.recordShaped, hg, hw, hc]

/-- **The state is still well-formed** when the record of slot `i` has not changed, or is that of a
process and still shaped, and when the notification slots without an object read as cleared. -/
theorem Acts.wellFormed (h : Acts s s' i) (hf : Fades s s') (hw : s.WellFormed)
    (lengths : s'.spaces.length = s.spaces.length ∧ s'.asids.length = s.asids.length ∧
      s'.addressSpaces.length = s.addressSpaces.length)
    (shaped : s'.recordAt i = s.recordAt i ∨
      s.occupied .process i = true ∧ s.recordShaped (s'.recordAt i) = true)
    (cleared : ∀ k < s.table.capacity .notification, s'.occupied .notification k = false →
      s'.waits.notificationAt k = .cleared) : s'.WellFormed := by
  obtain ⟨hc, -, -, -, -, -, -, -, -, -, hv, -⟩ := SameRoles.reads h.roles
  have c : ∀ q, s'.table.capacity q = s.table.capacity q := congrFun hc
  obtain ⟨⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10⟩, w2, w3, -, w5⟩ := hw
  refine ⟨⟨(h.length.trans l1).trans (c _).symm, (lengths.1.trans l2).trans (c _).symm,
    (lengths.2.1.trans l3).trans (c _).symm, (lengths.2.2.trans l4).trans (c _).symm,
    ((congrArg List.length h.staged).trans l5).trans (c _).symm,
    ((congrArg List.length h.roles.homes).trans l6).trans (c _).symm,
    (hf.lengths.1.trans l7).trans (c _).symm, (hf.lengths.2.1.trans l8).trans (c _).symm,
    (hf.lengths.2.2.1.trans l9).trans (c _).symm, (hf.lengths.2.2.2.trans l10).trans (c _).symm⟩,
    fun r hr => ?_, fun j hj ho => ?_, fun k hk ho => ?_, fun k hk ho => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := mem_records.1 hr
    have hj' := w2 _ (mem_records.2 ⟨j, Nat.lt_of_lt_of_eq hj h.length, rfl⟩)
    rw [SameRoles.recordShaped h.roles]
    by_cases e : j = i
    · subst e
      rcases shaped with hi | ⟨-, hi⟩
      · rw [hi]; exact hj'
      · exact hi
    · rw [h.records j e]; exact hj'
  · rw [hc] at hj
    rw [hv] at ho
    rw [h.staged]
    refine ⟨?_, (w3 j hj ho).2⟩
    by_cases e : j = i
    · subst e
      rcases shaped with hi | ⟨hi, -⟩
      · rw [hi]; exact (w3 _ hj ho).1
      · exact absurd (hi.symm.trans ho) (by simp)
    · rw [h.records j e]; exact (w3 j hj ho).1
  · rw [hc] at hk
    exact cleared k hk ho
  · obtain ⟨h1, -, h2⟩ := hf.bound k ho
    rw [hc] at hk
    rw [h2]
    refine (w5 k hk h1).trans ?_
    simp only [ObjectTable.number, ObjectTable.numberNat, h.roles.first]

/-! ## The removed threads -/

/-- A thread that the scheduler has removed stays removed. -/
theorem Fades.removed (h : Fades s s') (hl : s.endpoints.length = s.table.capacity .endpoint)
    {t : Nat} (hs : s.schedulable t = false) (hr : s.removed t = true) : s'.removed t = true := by
  have hc := (SameRoles.reads h.roles).1
  simp only [State.removed, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', bne_iff_ne, ne_eq,
    Option.isNone_iff_eq_none, List.all_eq_true, List.mem_range] at hr ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := hr
  refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, (h.waits t).1 h3⟩, (h.waits t).2 h4⟩, (h.ipcWaits t).1 h5⟩,
    (h.ipcWaits t).2 h6⟩, ?_⟩, fun k hk => ⟨fun e => ?_, ?_⟩⟩
  · rcases h.run t with e | e | e | e | ⟨k, e⟩
    · exact e.trans h1
    · exact e
    · exact absurd (hs.symm.trans e) (by simp)
    · exact absurd h7 e
    · by_cases hk : k < s.table.capacity .endpoint
      · exact absurd e (h8 k hk).1
      · rw [Ipc.IpcStateLemmas.endpointAt_of_le (s := s.ipc) (j := k)
          (Nat.le_trans (Nat.le_of_eq hl) (Nat.le_of_not_lt hk))] at e
        exact absurd e (by simp [Ipc.Endpoint.cleared])
  · exact Bool.eq_false_iff.2 fun e => absurd (h2.symm.trans (h.current t e)) (by simp)
  · rcases h.calls t with e | e
    · exact e.trans h7
    · exact e
  · rw [hc] at hk
    exact (h8 k hk).1 (h.receiver k t e)
  · rw [hc] at hk
    refine Bool.eq_false_iff.2 fun e => ?_
    have hm := List.contains_iff_mem.2 (h.queue k t (List.contains_iff_mem.1 e))
    exact absurd ((h8 k hk).2.symm.trans hm) (by simp)

/-- **The threads of the processes that are not alive are still removed**, when that of the process
of slot `i` is, if the step ends the process. -/
theorem Acts.threadsRemoved (h : Acts s s' i) (hf : Fades s s') (hw : s.WellFormed)
    (hr : s.ThreadsRemoved)
    (ended : (s.recordAt i).state = .alive → (s'.recordAt i).state ≠ .alive →
      ∀ t, s.homeAt t = some (s.processRef i) → s'.removed t = true) : s'.ThreadsRemoved := by
  obtain ⟨hc, hh, -, hv, -⟩ := SameRoles.reads h.roles
  intro t ht p hp ha
  rw [hc] at ht
  rw [hh] at hp
  cases hq : s.alive p with
  | true =>
    simp only [State.alive, Bool.and_eq_true, beq_iff_eq] at hq
    simp only [State.alive, hv, hq.1, Bool.true_and, beq_eq_false_iff_ne] at ha
    by_cases e : p.slot.toNat = i
    · subst e
      exact ended hq.2 ha t (by rw [(processRef_of_live hq.1).1]; exact hp)
    · rw [h.records _ e] at ha
      exact absurd hq.2 ha
  | false =>
    exact Fades.removed hf hw.1.2.2.2.2.2.2.2.2.1
      (by simp only [State.schedulable, Option.mem_def.1 hp, Option.any_some, hq])
      (hr t ht p hp hq)

/-! ## What a destruction has passed -/

/-- What `State.scansSwept` asks of the slot `k` of what phase `n` scans, for the process of slot
`i`, once its destruction has passed the slot. -/
def scanGone (s : State) (i : Nat) : Nat → Nat → Prop
  | 2, k => k < s.table.capacity .endpoint → s.owns (s.processRef i) .endpoint k = false
  | 3, k => k < s.table.capacity .endpoint → s.occupied .endpoint k = true →
      ∀ t ∈ s.threadOf (s.processRef i), (s.ipc.endpointAt k).bound = s.threadRef t →
        s.drainedAt k = true
  | 4, k => k < s.table.capacity .notification → s.owns (s.processRef i) .notification k = false
  | 5, k => k < s.caps.state.slots → (s.caps.state.view (s.processRef i) k).filled = false
  | _, _ => True

/-- `State.scansSwept` as one statement for the four phases that scan. -/
theorem scansSwept_iff : s.scansSwept i ↔
    ∀ n k, n ≤ 5 → (s.recordAt i).passed n k = true → scanGone s i n k := by
  constructor
  · rintro ⟨h2, h3, h4, h5⟩ n k hn h
    match n, hn with
    | 0, _ | 1, _ => exact trivial
    | 2, _ => exact fun hk => h2 k hk h
    | 3, _ => exact fun hk => h3 k hk h
    | 4, _ => exact fun hk => h4 k hk h
    | 5, _ => exact fun hk => h5 k hk h
  · intro h
    exact ⟨fun k hk e => h 2 k (by decide) e hk, fun k hk e => h 3 k (by decide) e hk,
      fun k hk e => h 4 k (by decide) e hk, fun k hk e => h 5 k (by decide) e hk⟩

/-- An endpoint that is still there stays drained. -/
theorem Fades.drained (h : Fades s s') {k : Nat} (ho : s'.occupied .endpoint k = true)
    (hd : s.drainedAt k = true) : s'.drainedAt k = true := by
  have hc := (SameRoles.reads h.roles).1
  simp only [State.drainedAt, Bool.and_eq_true, Option.isNone_iff_eq_none, List.all_eq_true,
    List.mem_range, Bool.not_eq_true'] at hd ⊢
  obtain ⟨⟨h1, h2⟩, h3⟩ := hd
  refine ⟨⟨?_, h.first k h2⟩, fun t ht => Bool.eq_false_iff.2 fun e => ?_⟩
  · cases hr : (s'.ipc.endpointAt k).receiver with
    | none => rfl
    | some t => exact absurd (h1.symm.trans (h.receiver k t hr)) (by simp)
  · rw [hc] at ht
    simp only [Bool.and_eq_true, beq_iff_eq] at e
    obtain ⟨⟨e1, e2⟩, e3⟩ := e
    obtain ⟨g1, g2⟩ := h.through t (by rw [e1]; rfl)
    have g3 : (s.ipc.replyAt t).call = .delivered :=
      (h.calls t).elim (fun g => g.symm.trans e2) fun g => absurd (g.symm.trans e2) (by simp)
    have h4 := h3 t ht
    rw [← g1, e1, g3, ← g2, e3, (h.bound k ho).2.1] at h4
    simp at h4

/-- What a phase has passed stays gone. -/
theorem Fades.gone (h : Fades s s')
    (views : ∀ p k, (s.caps.state.view p k).filled = false →
      (s'.caps.state.view p k).filled = false) {n k : Nat} (hg : scanGone s i n k) :
    scanGone s' i n k := by
  obtain ⟨hc, -, ht, -, hp, hr, -⟩ := SameRoles.reads h.roles
  have e : s'.processRef i = s.processRef i := congrFun hp i
  have owns : ∀ p q, s.owns p q k = false → s'.owns p q k = false := fun p q e => by
    refine Bool.eq_false_iff.2 fun e' => ?_
    simp only [State.owns, beq_iff_eq] at e'
    simp only [State.owns, h.owners q k _ e', beq_self_eq_true, Bool.true_eq_false] at e
  match n, hg with
  | 0, _ | 1, _ | _ + 6, _ => exact trivial
  | 2, hg | 4, hg => exact fun hk => by rw [e]; exact owns _ _ (hg (by rwa [hc] at hk))
  | 3, hg =>
    intro hk ho t hm hb
    rw [hc] at hk
    rw [e, ht] at hm
    obtain ⟨h1, -, h2⟩ := h.bound k ho
    rw [h2, hr] at hb
    exact Fades.drained h ho (hg hk h1 t hm hb)
  | 5, hg =>
    intro hk
    rw [e]
    exact views _ _ (hg (Nat.lt_of_lt_of_eq hk
      (congrArg (fun c : Objects.Capacities => c.record.capabilitySlots.toNat) h.roles.caps)))

/-- A phase that is over has passed every slot. -/
theorem passed_of_lt {r : Record} {n k : Nat} (h : n < r.stage) : r.passed n k = true := by
  simp only [Record.passed, h, decide_true, Bool.true_or]

/-- A process without a first child owns no process. -/
theorem childless (hl : s.ChildrenLinked) (ho : s.occupied .process i = true)
    (hf : (s.recordAt i).firstChild = none) :
    ∀ k < s.table.capacity .process, s.owns (s.processRef i) .process k = false := by
  intro k hk
  have hc : s.childrenAt i = [] := by
    unfold State.childrenAt
    rw [hf]
    cases s.table.capacity .process <;> rfl
  have h := hl i (occupied_lt ho) ho
  simp only [State.linked, hc, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    beq_iff_eq] at h
  exact (h.1.1.1.1.2 k hk).symm

/-- **What a destruction has passed is still gone, for the process of one slot.** The step gives
what its scan newly passes, and what the stages from 6a, from 6d and of a dead process ask for once
they are reached; the usages of a dead process follow from the layers after the step. That the root
is alive, the children are linked, the plans are settled and the layers hold after it is given. -/
theorem Fades.sweptAt (h : Fades s s') (hs : s.scansSwept i)
    (ho : s.occupied .process i = true) (root : s'.RootAlive) (linked : s'.ChildrenLinked)
    (plans : s'.PlansSettled) (layers : s'.LayersHold)
    (views : ∀ p k, (s.caps.state.view p k).filled = false →
      (s'.caps.state.view p k).filled = false)
    (scans : ∀ n k, n ≤ 5 → (s'.recordAt i).passed n k = true →
      (s.recordAt i).passed n k = true ∨ scanGone s' i n k)
    (six : 6 ≤ (s'.recordAt i).stage → ∀ t ∈ s.threadOf (s.processRef i),
      (s'.ipc.replyAt t).serving = none ∧ (s'.ledger.state.recordAt t).source = none)
    (nine : 9 ≤ (s'.recordAt i).stage → s'.pool.chainAt i = [] ∧ (s'.spaceAt i).head = .new)
    (dead : (s'.recordAt i).stage = 11 → (s'.recordAt i).firstChild = none ∧
      ∀ t ∈ s.threadOf (s.processRef i), s'.ledger.lentAt t = none ∧
        ∀ u < s.table.capacity .thread, s'.ledger.creatorAt u ≠ some t) :
    s'.scansSwept i ∧ s'.stagesSwept i := by
  obtain ⟨hc, -, ht, -, hp, -, -, -, -, -, hv, -⟩ := SameRoles.reads h.roles
  have e : s'.threadOf (s'.processRef i) = s.threadOf (s.processRef i) := by rw [ht, hp]
  have g : s'.scansSwept i := scansSwept_iff.2 fun n k hn hk =>
    (scans n k hn hk).elim (fun hk => Fades.gone h views (scansSwept_iff.1 hs n k hn hk)) id
  refine ⟨g, fun h6 t hm => six h6 t (by rwa [e] at hm), nine, fun h11 => ?_⟩
  obtain ⟨d1, d2⟩ := dead h11
  have ho' : s'.occupied .process i = true := by rw [hv]; exact ho
  have hna : (s'.recordAt i).state ≠ .alive := fun ha => by simp [Record.stage, ha] at h11
  have late : ∀ n k, n ≤ 5 → (s'.recordAt i).passed n k = true := fun n k hn =>
    passed_of_lt (by omega)
  refine ⟨d1, ?_, fun t hm => ?_⟩
  · exact usages_zero layers ho' (fun hk => hna (root i (occupied_lt ho') hk))
      (childless linked ho' d1) (fun k hk => g.1 k hk (late 2 k (by decide)))
      (fun k hk => g.2.2.1 k hk (late 4 k (by decide)))
      (fun k hk => g.2.2.2 k hk (late 5 k (by decide))) (nine (by omega)).1
      ((plans i (occupied_lt ho') ho').2 hna).1
  · rw [e] at hm
    rw [hc]
    exact d2 t hm

/-- **What every destruction has passed is still gone** when it is for slot `i`, and when the step
leaves the address spaces and the chains of the others. The invariants after the step that
`Fades.sweptAt` takes are given here too. -/
theorem Acts.swept (h : Acts s s' i) (hf : Fades s s') (hs : s.Swept) (root : s'.RootAlive)
    (linked : s'.ChildrenLinked) (plans : s'.PlansSettled) (layers : s'.LayersHold)
    (views : ∀ p k, (s.caps.state.view p k).filled = false →
      (s'.caps.state.view p k).filled = false)
    (others : ∀ j, j ≠ i → s'.spaceAt j = s.spaceAt j ∧ s'.pool.chainAt j = s.pool.chainAt j)
    (own : s.occupied .process i = true → s'.scansSwept i ∧ s'.stagesSwept i) : s'.Swept := by
  obtain ⟨hc, -, -, -, -, -, -, -, -, -, hv, -⟩ := SameRoles.reads h.roles
  intro j hj ho
  rw [hc] at hj
  rw [hv] at ho
  by_cases e : j = i
  · subst e; exact own ho
  · obtain ⟨g, g6, g9, g11⟩ := hs j hj ho
    have er := h.records j e
    refine Fades.sweptAt hf g ho root linked plans layers views (fun n k _ hk => .inl (er ▸ hk))
      (fun h6 t ht => ?_) (fun h9 => ?_) fun h11 => ?_
    · rw [er] at h6
      exact ⟨hf.serving t (g6 h6 t ht).1, hf.source t (g6 h6 t ht).2⟩
    · rw [er] at h9
      rw [(others j e).1, (others j e).2]
      exact g9 h9
    · rw [er] at h11
      obtain ⟨d1, -, d3⟩ := g11 h11
      have hca : s'.ledger.creatorAt = s.ledger.creatorAt := by
        funext u; simp only [BudgetLedger.Composed.creatorAt, h.creator]
      rw [er, hca]
      exact ⟨d1, fun t ht => ⟨hf.lent t (d3 t ht).1, (d3 t ht).2⟩⟩

/-! ## A step from sub-step 6a on -/

/-- The stage of a dying process is that of its progress. -/
theorem stage_eq {p : Progress} (hd : (s.recordAt i).state = .dying)
    (hp : (s.recordAt i).progress = some p) : (s.recordAt i).stage = p.stage := by
  simp only [Record.stage, hd, hp, Option.map_some, Option.getD_some]

/-- The plans of a dying process, by its progress. -/
theorem plansAt (hs : s.PlansSettled) (ho : s.occupied .process i = true)
    (hd : (s.recordAt i).state = .dying) {p : Progress}
    (hp : (s.recordAt i).progress = some p) :
    (s.spaceAt i).reset = decide (8 ≤ p.stage) ∧ (s.spaceAt i).untaken = 0 ∧
      ((s.spaceAt i).head.inFlight = true → p = .frames) := by
  obtain ⟨h1, h2⟩ := hs i (occupied_lt ho) ho
  obtain ⟨h2, h3⟩ := h2 (by rw [hd]; decide)
  rw [stage_eq hd hp] at h1
  exact ⟨h1, h2, fun h => Option.some.inj (hp.symm.trans (h3 h))⟩

/-- **The twelve invariants after a step from sub-step 6a on** of the dying process of slot `i`,
which writes the address spaces, the pages and the counts of pages, in `u`, and then the progress
`p` after `q`, and which releases nothing. That the layers below hold of `u` is given (`layers`),
and so is the match of the address spaces when the step changes an ASID or an address space
(`spaces`). -/
theorem holds_of_late {u : State} {q p : Progress} (hs : s.Holds)
    (ho : s.occupied .process i = true) (hq : (s.recordAt i).progress = some q)
    (hq6 : 6 ≤ q.stage) (hp6 : 6 ≤ p.stage)
    (hu : u = { s with
      caps := ⟨u.caps.kernel, s.caps.tables, u.caps.counts⟩, pool := u.pool, contents := u.contents
      spaces := u.spaces, asids := u.asids, addressSpaces := u.addressSpaces })
    (ht : Sheds s.table u.table) (hr : ∀ r k, releasedAt s.table u.table r k = false)
    (lengths : u.spaces.length = s.spaces.length ∧ u.asids.length = s.asids.length ∧
      u.addressSpaces.length = s.addressSpaces.length)
    (others : ∀ j, j ≠ i → u.spaceAt j = s.spaceAt j ∧ u.pool.chainAt j = s.pool.chainAt j)
    (spaces : q.stage < 10 ∧ p.stage < 10 ∧ u.asids = s.asids ∧
      u.addressSpaces = s.addressSpaces ∨
      (Acts s (u.setProgress i p) i → ((u.setProgress i p).recordAt i).stage = p.stage →
        (u.setProgress i p).SpacesMatch))
    (plans : (u.spaceAt i).reset = decide (8 ≤ p.stage) ∧ (u.spaceAt i).untaken = 0 ∧
      ((u.spaceAt i).head.inFlight = true → p = .frames))
    (nine : 9 ≤ p.stage → u.pool.chainAt i = [] ∧ (u.spaceAt i).head = .new)
    (layers : u.LayersHold) : (u.setProgress i p).Holds := by
  obtain ⟨k1, k2, -, -, -, k6, k7, k8, k9, -⟩ := id hs
  have hi := occupied_lt ho
  have hd := dying_of_progress k2 ho hq
  have hl : i < s.processes.length := Nat.lt_of_lt_of_eq hi k1.1.1.symm
  have ep : u.processes = s.processes := (congrArg State.processes hu :)
  have h : Acts s (u.setProgress i p) i := Acts.trans (s' := u)
    (acts_of_sheds ht (congrArg State.homes hu :) ep
      (congrArg (fun x : State => x.ledger.creator) hu :)
      (congrArg (fun x : State => x.ledger.state.table) hu :) (congrArg State.staged hu :) i)
    (acts_setProgress u i p)
  have hp : (u.setProgress i p).recordAt i = { s.recordAt i with progress := some p } := by
    rw [recordAt_setProgress (by rw [ep]; exact hl), ite_eq_left rfl]
    simp only [State.recordAt, ep]
  have hst : ((u.setProgress i p).recordAt i).state = .dying := (congrArg Record.state hp).trans hd
  have hsp : ((u.setProgress i p).recordAt i).progress = some p := congrArg Record.progress hp
  have g := stage_eq hd hq
  have g' := stage_eq hst hsp
  have matched : ((u.setProgress i p).recordAt i).matched = true := by
    have hm := k2 i hi ho
    rw [hp]
    simp only [Record.matched, Bool.and_eq_true] at hm ⊢
    exact ⟨⟨⟨⟨hm.1.1.1.1, by simp [hd]⟩, hm.1.1.2⟩, hm.1.2⟩, hm.2⟩
  have shaped : s.recordShaped ((u.setProgress i p).recordAt i) = true := by
    have hm := k1.2.1 _ (mem_records.2 ⟨i, hl, rfl⟩)
    rw [hp]
    simp only [State.recordShaped, Bool.and_eq_true] at hm ⊢
    refine ⟨⟨hm.1.1, ?_⟩, hm.2⟩
    cases p <;> first | rfl | exact absurd hp6 (by simp [Progress.stage])
  have spaces' : (u.setProgress i p).SpacesMatch := spaces.elim (fun e =>
    Acts.spacesMatch h k9 e.2.2.1 e.2.2.2 fun _ =>
      iff_of_true (by rw [g']; exact e.2.1) (by rw [g]; exact e.1)) fun e => e h g'
  obtain ⟨n2, n3, n4, n5, n8, n9, n10, n11, n12⟩ := Acts.nine h hs (fun _ => matched)
    (fun e => absurd (congrArg Record.watches hp) e)
    (fun e => absurd (hd.symm.trans (k8 i hi e)) (by simp)) spaces' (fun j hj => (others j hj).1)
    (fun _ => ⟨by rw [g']; exact plans.1,
      fun _ => ⟨plans.2.1, fun e => hsp.trans (congrArg some (plans.2.2 e))⟩⟩) layers
  have hf : Fades s (u.setProgress i p) := fades_of_sheds h ht
    ⟨(congrArg State.ledger hu :), (congrArg State.threads hu :), (congrArg State.waiting hu :),
      (congrArg State.dispatch hu :)⟩
    ⟨(congrArg (fun x : State => x.endpoints.length) hu :),
      (congrArg (fun x : State => x.notifications.length) hu :)⟩
    (fun k => .inl (congrArg (fun x : State => x.ipc.endpointAt k) hu :))
    fun e => absurd (hst.symm.trans e) (by simp)
  have views : ∀ r k, (s.caps.state.view r k).filled = false →
      ((u.setProgress i p).caps.state.view r k).filled = false := fun r k e =>
    (congrArg (fun x : State => (x.caps.state.view r k).filled) hu :).trans e
  refine ⟨Acts.wellFormed h hf k1 lengths (.inr ⟨ho, shaped⟩) fun k hk e => ?_, n2, n3, n4, n5,
    Acts.threadsRemoved h hf k1 k6 fun e => absurd (hd.symm.trans e) (by simp),
    Acts.swept h hf k7 n8 n4 n10 n12 views others fun _ => ?_, n8, n9, n10, n11, n12⟩
  · exact (congrArg (fun x : State => x.waits.notificationAt k) hu :).trans (k1.2.2.2.1 k hk
      ((congrArg Option.isSome (Sheds.same ht (hr .notification k)).1).symm.trans e))
  · obtain ⟨g1, g6, -⟩ := k7 i hi ho
    have h6 : 6 ≤ (s.recordAt i).stage := by rw [g]; exact hq6
    refine Fades.sweptAt hf g1 ho n8 n4 n10 n12 views
      (fun n k hn _ => .inl (passed_of_lt (by omega)))
      (fun _ t hm => ⟨hf.serving t (g6 h6 t hm).1, hf.source t (g6 h6 t hm).2⟩)
      (fun h9 => nine (by rw [← g']; exact h9)) fun h11 => ?_
    rw [g'] at h11
    cases p <;> simp [Progress.stage] at h11

/-- `holds_of_late` for the progress alone, in a sub-step without a plan of the VM component. -/
theorem holds_of_progress {q p : Progress} (hs : s.Holds) (ho : s.occupied .process i = true)
    (hq : (s.recordAt i).progress = some q) (hq6 : 6 ≤ q.stage ∧ q.stage < 9)
    (hp6 : 6 ≤ p.stage ∧ p.stage < 9) (hf : q ≠ .frames)
    (same : decide (8 ≤ q.stage) = decide (8 ≤ p.stage)) : (s.setProgress i p).Holds := by
  obtain ⟨-, k2, -, -, -, -, -, -, -, k10, -, k12⟩ := id hs
  obtain ⟨p1, p2, p3⟩ := plansAt k10 ho (dying_of_progress k2 ho hq) hq
  exact holds_of_late hs ho hq hq6.1 hp6.1 rfl (Sheds.refl _) (released_of_marks fun _ _ => rfl)
    ⟨rfl, rfl, rfl⟩ (fun _ _ => ⟨rfl, rfl⟩) (.inl ⟨by omega, by omega, rfl, rfl⟩)
    ⟨p1.trans same, p2, fun e => absurd (p3 e) hf⟩ (fun e => by omega) k12

/-- `holds_of_late` for a change `f` of the space of slot `i`, before the progress. -/
theorem holds_of_space {f : Vm.Space → Vm.Space} {q p : Progress} (hs : s.Holds)
    (ho : s.occupied .process i = true) (hq : (s.recordAt i).progress = some q)
    (hq6 : 6 ≤ q.stage ∧ q.stage < 10) (hp6 : 6 ≤ p.stage ∧ p.stage < 10)
    (plans : (f (s.spaceAt i)).reset = decide (8 ≤ p.stage) ∧ (f (s.spaceAt i)).untaken = 0 ∧
      ((f (s.spaceAt i)).head.inFlight = true → p = .frames))
    (nine : 9 ≤ p.stage → s.pool.chainAt i = [] ∧ (f (s.spaceAt i)).head = .new)
    (layers : (s.putVm (s.vm.changeSpace i f)).LayersHold) :
    ((s.putVm (s.vm.changeSpace i f)).setProgress i p).Holds := by
  have sp : (s.putVm (s.vm.changeSpace i f)).spaceAt i = f (s.spaceAt i) :=
    Vm.OperationLemmas.spaceAt_self (s := s.vm)
      (Nat.lt_of_lt_of_eq (occupied_lt ho) hs.1.1.2.1.symm) _
  exact holds_of_late (u := s.putVm _) hs ho hq hq6.1 hp6.1 rfl (Sheds.refl _)
    (released_of_marks fun _ _ => rfl) ⟨List.length_modify .., rfl, rfl⟩
    (fun j hj => ⟨(Vm.SlotLemmas.spaceAt_changeSpace s.vm i _ j).trans
      (ite_eq_right fun e => hj e.1), rfl⟩)
    (.inl ⟨hq6.2, hp6.2, rfl, rfl⟩) (by rw [sp]; exact plans) (by rw [sp]; exact nine) layers

/-- The write of the progress that a record holds changes nothing. -/
theorem setProgress_self {p : Progress} (hi : i < s.processes.length)
    (hp : (s.recordAt i).progress = some p) : s.setProgress i p = s := by
  have e : s.processes.modify i ({ · with progress := some p }) = s.processes := by
    refine List.ext_getElem? fun j => ?_
    rw [List.getElem?_modify]
    by_cases ej : i = j
    · subst ej
      simp only [State.recordAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
        Option.getD_some] at hp
      simp [List.getElem?_eq_getElem hi, ← hp]
    · simp [ej]
  exact congrArg (fun l => { s with processes := l }) e

/-! ## The acknowledgement -/

/-- The successes of an acknowledgement for the process of slot `i`: of the release plan of 6a, of
the reset plan of 6b, and of a zero plan of 6c. -/
inductive Acknowledged (s : State) (i : Nat) : State → Step → Prop
  | asid {b : Bool} : (s.recordAt i).progress = some (.asid b) →
      Acknowledged s i (s.setProgress i (.tables false)) .again
  | tables {b : Bool} {v : Vm.State} : (s.recordAt i).progress = some (.tables b) →
      s.vm.other (.reset (s.processRef i)) = some v →
      Acknowledged s i ((s.putVm v).setProgress i .frames) .again
  | frame {v : Vm.State} {y : Vm.Step} {x : Step} : (s.recordAt i).progress = some .frames →
      s.vm.acknowledge (s.processRef i) = .ok (v, y) →
      (y = .again ∧ x = .again ∨ ∃ f, y = .plan (.zero f) ∧ x = .plan (.zero f)) →
      Acknowledged s i (s.putVm v) x

/-- **What an acknowledgement has run**: one of the three, for the worker of its target. -/
theorem acknowledge_ok (hs : s.Holds) {target : ObjectRef} {x : Step}
    (h : s.acknowledge target = .ok (s', x)) :
    s.occupied .process (s.workerOf target) = true ∧
      Acknowledged s (s.workerOf target) s' x := by
  unfold State.acknowledge at h
  obtain ⟨t, ht, h⟩ := except_bind_ok.1 h
  obtain ⟨r, hr, h⟩ := except_bind_ok.1 h
  obtain ⟨hr, hw, -⟩ := (dying_descend hs ht).2 r hr
  rw [← hw]
  refine ⟨hr.occupied, ?_⟩
  cases hf : s.inFlight r.process with
  | false => simp [hf, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  | true =>
    simp only [hf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · next hp =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (except_pure_ok.1 h)
      exact .asid hp
    · next hp =>
      split at h
      · next hv =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (except_pure_ok.1 h)
        exact .tables hp hv
      · exact absurd h (by simp [throw, throwThe, MonadExceptOf.throw])
    · next hp =>
      unfold State.acknowledgeFrame at h
      split at h
      · next hv =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
        exact .frame hp hv (.inr ⟨_, rfl, rfl⟩)
      · next hv =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
        exact .frame hp hv (.inl ⟨rfl, rfl⟩)
      all_goals exact absurd h (by simp)
    all_goals exact absurd h (by simp [throw, throwThe, MonadExceptOf.throw])

/-- **The state after the return of a frame** in sub-step 6c: the first frame of the chain is that
of the cursor, its page is credited to its item, it is free and zero, and the cursor is at the next
frame of the chain, or there is none. -/
theorem frame_ok (hs : s.Holds) (ho : s.occupied .process i = true)
    (hp : (s.recordAt i).progress = some .frames) {v : Vm.State} {y : Vm.Step}
    (e : s.vm.acknowledge (s.processRef i) = .ok (v, y)) :
    ∃ f k rest left, s.pool.chainAt i = ⟨f, k⟩ :: rest ∧
      (s.spaceAt i).head.cursor = some (.revoke f left) ∧
      s.caps.kernel.count (s.processRef i) k.item 1 .credit false = .ok v.kernel ∧
      y = stepOf .again (revokeNext rest left) ∧
      v = (returned s.vm i f v.kernel).changeSpace i (withCursor · (revokeNext rest left)) ∧
      v.pool.chainAt i = rest ∧ v.spaceAt i = withCursor (s.spaceAt i) (revokeNext rest left) ∧
      ∀ j, j ≠ i → v.spaceAt j = s.spaceAt j ∧ v.pool.chainAt j = s.pool.chainAt j := by
  obtain ⟨-, k2, -, -, -, -, -, -, -, k10, -, k12⟩ := hs
  have hv := k12.2.2.2.1
  obtain ⟨n, cu, hn, hc⟩ := Vm.AcknowledgeLemmas.acknowledge_cursor e
  obtain ⟨rfl, hvo, hl⟩ := Vm.SlotLemmas.resolve_ok hv hn
  have hi : (s.processRef i).slot.toNat = i := refAt_slot (occupied_lt ho)
  rw [hi] at hn hc hvo hl
  have fits := Vm.SlotLemmas.fits_of_holds hv hl hvo
  have hset := fits.settled
  have hrs : (s.vm.spaceAt i).reset = true := (plansAt k10 ho (dying_of_progress k2 ho hp) hp).1
  obtain ⟨f, left, rfl⟩ : ∃ f left, cu = .revoke f left := by
    cases cu with
    | revoke f left => exact ⟨f, left, rfl⟩
    | _ => simp [Vm.SlotLemmas.Settled, hc, hrs] at hset
  obtain ⟨k, rest, hch, kernel, hk, ha⟩ := Vm.AcknowledgeLemmas.acknowledge_revoke hv hn hc
  obtain ⟨rfl, h2⟩ := Prod.mk.inj (Except.ok.inj (e.symm.trans ha))
  have hnd := fits.shape.chain
  rw [hch] at hnd
  refine ⟨f, k, rest, left, hch, hc, hk, h2, rfl, ?_,
    Vm.OperationLemmas.spaceAt_self (s := returned s.vm i f kernel) hl _, fun j hj =>
      ⟨(Vm.SlotLemmas.spaceAt_changeSpace (returned s.vm i f kernel) i _ j).trans
        (ite_eq_right fun e => hj e.1),
        (Vm.PoolLemmas.chainAt_giveBack s.pool i f j).trans (ite_eq_right hj)⟩⟩
  refine (Vm.ReturnLemmas.chainAt_returned s.vm i f kernel).trans ?_
  rw [hch]
  exact Vm.PoolLemmas.filter_frame (a := []) hnd

/-- The twelve invariants after one of the three acknowledgements. -/
theorem Acknowledged.holds (hs : s.Holds) (ho : s.occupied .process i = true) {x : Step}
    (h : Acknowledged s i s' x) : s'.Holds := by
  have hi := occupied_lt ho
  have hn : (s.processRef i).slot.toNat = i := refAt_slot hi
  obtain ⟨k1, k2, -, -, -, -, -, -, -, k10, -, k12⟩ := id hs
  cases h with
  | asid hp =>
    exact holds_of_progress hs ho hp (by simp [Progress.stage]) (by decide) (by simp) rfl
  | tables hp e =>
    obtain ⟨-, p2, -⟩ := plansAt k10 ho (dying_of_progress k2 ho hp) hp
    obtain ⟨hy, -⟩ := layers_reset k12 e
    obtain ⟨-, rfl⟩ := Vm.OtherLemmas.other_reset e
    rw [hn] at hy ⊢
    exact holds_of_space hs ho hp (by simp [Progress.stage]) (by decide)
      ⟨rfl, p2, fun _ => rfl⟩ (fun e => absurd e (by decide)) hy
  | @frame v _ _ hp e _ =>
    obtain ⟨p1, p2, -⟩ := plansAt k10 ho (dying_of_progress k2 ho hp) hp
    obtain ⟨_, _, hr, -⟩ := Vm.AcknowledgeLemmas.acknowledge_cursor e
    obtain ⟨hy, -⟩ := layers_acknowledge k12 ⟨by rw [hr]; rfl, by rw [hn]; exact p1⟩ e
    obtain ⟨_, _, _, _, -, -, hk, -, hv, -, sp, others⟩ := frame_ok hs ho hp e
    rw [← setProgress_self (s := s.putVm v) (Nat.lt_of_lt_of_eq hi k1.1.1.symm) hp]
    exact holds_of_late hs ho hp (by decide) (by decide) rfl (count_sheds hk)
      (released_of_marks (count_slots hk).2.2.1)
      ⟨(congrArg (fun w : Vm.State => w.spaces.length) hv).trans (List.length_modify ..), rfl, rfl⟩
      others (.inl ⟨by decide, by decide, rfl, rfl⟩)
      ⟨(congrArg Vm.Space.reset sp).trans p1, (congrArg Vm.Space.untaken sp).trans p2,
        fun _ => rfl⟩ (fun e => absurd e (by decide)) hy

/-- **A call of `acknowledge` keeps the twelve invariants.** -/
theorem acknowledge_holds (hs : s.Holds) (h : State.StepBy .acknowledge s s') : s'.Holds := by
  obtain ⟨c, hc, -, h⟩ := h
  cases c with
  | acknowledge p =>
    change (s.acknowledge p).map (·.1) = .ok s' at h
    cases e : s.acknowledge p with
    | error x => rw [e] at h; exact absurd h (by simp [Except.map])
    | ok y =>
      rw [e] at h
      obtain rfl : y.1 = s' := Except.ok.inj h
      obtain ⟨ho, ha⟩ := acknowledge_ok (x := y.2) hs e
      exact Acknowledged.holds hs ho ha
  | _ => exact absurd hc (by simp [Call.entry])

end Krepi.Proofs.Lifecycle.AcknowledgeLemmas
