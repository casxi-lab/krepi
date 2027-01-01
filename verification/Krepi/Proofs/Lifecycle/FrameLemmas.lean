module

public import Krepi.Proofs.Lifecycle.RelationLemmas
import Krepi.Proofs.Objects.TableLemmas
import Krepi.Proofs.Waits.WaitStateLemmas
import Krepi.Proofs.Waits.WaitQueueLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Lifecycle: views, references and frames

What a write of the state leaves, and what a reference, a thread and its process have to do with
each other. Every other lemma module of the component reads these.

- **Writes.** `putIpc_reads` and the lemmas like it list, as equations between functions, what a
  write does not change, for `simp only` and `rw`. `ipc_putIpc`, `waits_putWaits` and `vm_putVm`
  give the view after the write, and `recordAt_modifyRecord` the record.
- **Tables.** `reads_of_table`: what reads the object table alone.
- **References.** `named_eq` relates the resolution of a reference to `named`, and the lemmas after
  it a live reference to `State.refAt` of an occupied slot.
- **Threads.** `home_unique` and `running_thread`: the thread of a process and that of a caller.
- **Relations.** `SameRoles.refl`, `SameRoles.trans` and `SameRoles.reads`, what two states of the
  same roles read alike; `Acts` after a write of one record, and the children under it.
- **Bundles.** `ipc_sound` and `synced_of_holds`: the premises of the components below from the
  invariants and `State.PartsHold`.

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Lifecycle.FrameLemmas

open Krepi.Spec
open Krepi.Spec.Lifecycle
open Krepi.Spec.Objects (Kind ObjectRef ObjectTable Owner Pool Slot)
open Krepi.SpecProperties.Lifecycle (named isTheRoot planGiven)
open Krepi.Proofs.Objects (slot?_eq_some_iff toNat_ofNat_of_lt_capacity wf_number_toNat)
open Krepi.Proofs.Lifecycle.RelationLemmas

variable {s s' : State} {q : Pool} {i : Nat}

/-! ## What reads the object table alone -/

/-- States with one object table agree on all that reads it alone. -/
theorem reads_of_table (h : s'.table = s.table) :
    s'.refAt = s.refAt ∧ s'.processRef = s.processRef ∧ s'.threadRef = s.threadRef ∧
      s'.ownerAt = s.ownerAt ∧ s'.occupied = s.occupied ∧ s'.live = s.live ∧
      s'.generationAt = s.generationAt := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> funext <;>
    simp only [State.refAt, State.processRef, State.threadRef, State.ownerAt, State.occupied,
      State.live, State.generationAt, h]

/-! ## What a write leaves -/

/-- A write of the IPC component changes none of these. -/
theorem putIpc_reads (s : State) (i : Ipc.State) :
    (s.putIpc i).table = s.table ∧ (s.putIpc i).waits = s.waits ∧ (s.putIpc i).vm = s.vm ∧
      (s.putIpc i).recordAt = s.recordAt ∧ (s.putIpc i).homeAt = s.homeAt ∧
      (s.putIpc i).spaceAt = s.spaceAt ∧ (s.putIpc i).ownerAt = s.ownerAt ∧
      (s.putIpc i).refAt = s.refAt ∧ (s.putIpc i).processRef = s.processRef ∧
      (s.putIpc i).threadRef = s.threadRef ∧ (s.putIpc i).threadOf = s.threadOf ∧
      (s.putIpc i).live = s.live ∧ (s.putIpc i).alive = s.alive ∧
      (s.putIpc i).schedulable = s.schedulable :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A write of the waits component changes none of these. -/
theorem putWaits_reads (s : State) (w : Waits.State) :
    (s.putWaits w).table = s.table ∧ (s.putWaits w).ipc = s.ipc ∧ (s.putWaits w).vm = s.vm ∧
      (s.putWaits w).recordAt = s.recordAt ∧ (s.putWaits w).homeAt = s.homeAt ∧
      (s.putWaits w).spaceAt = s.spaceAt ∧ (s.putWaits w).ownerAt = s.ownerAt ∧
      (s.putWaits w).refAt = s.refAt ∧ (s.putWaits w).processRef = s.processRef ∧
      (s.putWaits w).threadRef = s.threadRef ∧ (s.putWaits w).threadOf = s.threadOf ∧
      (s.putWaits w).live = s.live ∧ (s.putWaits w).alive = s.alive ∧
      (s.putWaits w).schedulable = s.schedulable :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A write of the VM component changes none of these, and puts its table and its spaces. -/
theorem putVm_reads (s : State) (v : Vm.State) :
    (s.putVm v).table = v.kernel.table ∧ (s.putVm v).spaceAt = v.spaceAt ∧
      (s.putVm v).caps.tables = s.caps.tables ∧ (s.putVm v).caps.counts = s.caps.counts ∧
      (s.putVm v).ledger = s.ledger ∧ (s.putVm v).recordAt = s.recordAt ∧
      (s.putVm v).homeAt = s.homeAt ∧ (s.putVm v).threadOf = s.threadOf ∧
      (s.putVm v).isCurrent = s.isCurrent ∧ (s.putVm v).ipc.threadAt = s.ipc.threadAt ∧
      (s.putVm v).ipc.endpointAt = s.ipc.endpointAt ∧
      (s.putVm v).waits.threadAt = s.waits.threadAt ∧
      (s.putVm v).waits.notificationAt = s.waits.notificationAt :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A write of the capabilities component changes none of these, and puts its table. -/
theorem putCaps_reads (s : State) (c : Capabilities.Composed) :
    (s.putCaps c).table = c.kernel.table ∧ (s.putCaps c).caps = c ∧
      (s.putCaps c).ledger = s.ledger ∧ (s.putCaps c).recordAt = s.recordAt ∧
      (s.putCaps c).homeAt = s.homeAt ∧ (s.putCaps c).threadOf = s.threadOf ∧
      (s.putCaps c).spaceAt = s.spaceAt ∧ (s.putCaps c).isCurrent = s.isCurrent ∧
      (s.putCaps c).ipc.threadAt = s.ipc.threadAt ∧
      (s.putCaps c).waits.threadAt = s.waits.threadAt ∧
      (s.putCaps c).vm = { s.vm with kernel := c.kernel } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A write of a record changes none of these. -/
theorem modifyRecord_reads (s : State) (i : Nat) (f : Record → Record) :
    (s.modifyRecord i f).table = s.table ∧ (s.modifyRecord i f).ipc = s.ipc ∧
      (s.modifyRecord i f).waits = s.waits ∧ (s.modifyRecord i f).vm = s.vm ∧
      (s.modifyRecord i f).homeAt = s.homeAt ∧ (s.modifyRecord i f).spaceAt = s.spaceAt ∧
      (s.modifyRecord i f).ownerAt = s.ownerAt ∧ (s.modifyRecord i f).refAt = s.refAt ∧
      (s.modifyRecord i f).processRef = s.processRef ∧
      (s.modifyRecord i f).threadRef = s.threadRef ∧
      (s.modifyRecord i f).threadOf = s.threadOf ∧ (s.modifyRecord i f).live = s.live :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The write of a progress is that of a record: `modifyRecord_reads` says what it leaves. -/
theorem setProgress_eq (s : State) (i : Nat) (p : Progress) :
    s.setProgress i p = s.modifyRecord i ({ · with progress := some p }) := rfl

/-- The IPC view after the write of a state with the same capabilities is that state. -/
theorem ipc_putIpc {i : Ipc.State} (h : i.caps = s.ipc.caps) : (s.putIpc i).ipc = i := by
  obtain ⟨c, l, e, t, d⟩ := i
  change c = s.caps.state at h
  subst h
  rfl

/-- The waits view after the write of a state with the same capabilities and bounds is that
state. -/
theorem waits_putWaits {w : Waits.State} (h : w.caps = s.waits.caps)
    (hb : w.bounds = s.waits.bounds) : (s.putWaits w).waits = w := by
  obtain ⟨c, n, t, d, b⟩ := w
  change c = s.caps.state at h
  change b = s.bounds at hb
  subst h hb
  rfl

/-- The VM view after the write of a state with the same configuration is that state. -/
theorem vm_putVm {v : Vm.State} (h : v.config = s.vm.config) : (s.putVm v).vm = v := by
  obtain ⟨k, c, p, n, x⟩ := v
  change c = s.config at h
  subst h
  rfl

/-! ## The records -/

/-- The records after the write of one. -/
theorem recordAt_modifyRecord (h : i < s.processes.length) (f : Record → Record) (x : Nat) :
    (s.modifyRecord i f).recordAt x = if x = i then f (s.recordAt i) else s.recordAt x := by
  simp only [State.recordAt, State.modifyRecord, List.getD_eq_getElem?_getD,
    List.getElem?_modify]
  by_cases hx : x = i
  · rw [hx, List.getElem?_eq_getElem h]
    simp
  · have hx' : ¬ i = x := fun e => hx e.symm
    cases s.processes[x]? <;> simp [hx, hx']

/-- The write of a record changes no other, whether its slot exists or not. -/
theorem recordAt_modifyRecord_ne {x : Nat} (h : x ≠ i) (f : Record → Record) :
    (s.modifyRecord i f).recordAt x = s.recordAt x := by
  simp only [State.recordAt, State.modifyRecord, List.getD_eq_getElem?_getD,
    List.getElem?_modify_ne f s.processes (Ne.symm h)]

/-- The records after the write of a progress. -/
theorem recordAt_setProgress (h : i < s.processes.length) (p : Progress) (x : Nat) :
    (s.setProgress i p).recordAt x =
      if x = i then { s.recordAt i with progress := some p } else s.recordAt x :=
  recordAt_modifyRecord h _ x

private theorem recordAt_modifyRecord_of_le (h : ¬ i < s.processes.length)
    (f : Record → Record) (x : Nat) : (s.modifyRecord i f).recordAt x = s.recordAt x := by
  by_cases hx : x = i
  · have e : s.processes[i]? = none := List.getElem?_eq_none (Nat.le_of_not_lt h)
    simp [State.recordAt, State.modifyRecord, hx, e]
  · exact recordAt_modifyRecord_ne hx f

/-! ## References -/

/-- The object of a slot with an owner. -/
theorem ownerAt_some {o : Owner} (h : s.ownerAt q i = some o) :
    ∃ x, s.table.slot? q i = some x ∧ x.owner? = some o ∧ i < s.table.capacity q := by
  obtain ⟨x, hx, ho⟩ := Option.bind_eq_some_iff.1 h
  exact ⟨x, hx, ho, (slot?_eq_some_iff.1 hx).1⟩

/-- A slot is occupied when it has an owner. -/
theorem occupied_iff : s.occupied q i = true ↔ ∃ o, s.ownerAt q i = some o :=
  Option.isSome_iff_exists

/-- An occupied slot is below the capacity of its pool. -/
theorem occupied_lt (h : s.occupied q i = true) : i < s.table.capacity q := by
  obtain ⟨o, ho⟩ := occupied_iff.1 h
  obtain ⟨_, _, _, hi⟩ := ownerAt_some ho
  exact hi

/-- The slot of the reference of a slot. -/
theorem refAt_slot (h : i < s.table.capacity q) : (s.refAt q i).slot.toNat = i :=
  toNat_ofNat_of_lt_capacity h

/-- A reference is `named` exactly when it resolves as one of a kind of its pool. -/
theorem named_eq {k : Kind} (hk : k.pool? = some q) (r : ObjectRef) :
    named s q r = Waits.isOk (s.table.resolve r k) := by
  simp only [named, ObjectTable.resolve, hk]
  by_cases hn : s.table.numberNat q = r.pool.toNat
  · simp only [hn, beq_self_eq_true, Bool.true_and, ne_eq, not_true_eq_false, ↓reduceIte]
    cases s.table.slot? q r.slot.toNat with
    | none => rfl
    | some x =>
      simp only [Option.any_some]
      change x.liveAt r.generation = _
      cases x.liveAt r.generation <;> rfl
  · have hn' : (r.pool.toNat == s.table.numberNat q) = false :=
      beq_false_of_ne fun e => hn e.symm
    simp only [hn, hn', Bool.false_and, ne_eq, not_false_eq_true, ↓reduceIte, Waits.isOk]

/-- A `named` reference is that of its slot, which is occupied. -/
theorem refAt_of_named {r : ObjectRef} (h : named s q r = true) :
    s.refAt q r.slot.toNat = r ∧ r.slot.toNat < s.table.capacity q ∧
      s.occupied q r.slot.toNat = true := by
  simp only [named, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hn, h⟩ := h
  obtain ⟨x, hx, h⟩ := (Option.any_eq_true _ _).1 h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨?_, (slot?_eq_some_iff.1 hx).1, ?_⟩
  · simp only [State.refAt, hx, Option.map_some, Option.getD_some, h.2, ObjectTable.number, ← hn,
      UInt64.ofNat_toNat, UInt32.ofNat_toNat]
  · simp only [State.occupied, State.ownerAt, hx, Option.bind_some, h.1]

/-- The reference of an occupied slot is `named`. -/
theorem named_refAt (hw : s.table.WellFormed) (h : s.occupied q i = true) :
    named s q (s.refAt q i) = true := by
  obtain ⟨o, ho⟩ := occupied_iff.1 h
  obtain ⟨x, hx, ho, hl⟩ := ownerAt_some ho
  have hg : x.generation = (s.refAt q i).generation := by
    simp only [State.refAt, hx, Option.map_some, Option.getD_some]
  have hn : (s.refAt q i).pool.toNat = s.table.numberNat q := wf_number_toNat hw q
  simp only [named, refAt_slot hl, hx, Option.any_some, ho, Option.isSome_some, Bool.true_and, hn,
    ← hg, beq_self_eq_true]

/-- The live references of processes are the `named` ones of their pool. -/
theorem live_eq_named (p : ObjectRef) : s.live p = named s .process p :=
  (named_eq (k := .process) rfl p).symm

/-- The live references of notifications are the `named` ones of their pool. -/
theorem liveNotification_eq_named (n : ObjectRef) :
    s.liveNotification n = named s .notification n :=
  (named_eq (k := .notification) rfl n).symm

/-- The root as the statements about the errors write it. -/
theorem isTheRoot_eq (p : ObjectRef) : isTheRoot s p = s.isRoot p := by
  rw [isTheRoot, State.isRoot, live_eq_named]

/-- A live reference of a process is that of its slot, which is occupied. -/
theorem processRef_of_live {p : ObjectRef} (h : s.live p = true) :
    s.processRef p.slot.toNat = p ∧ p.slot.toNat < s.table.capacity .process ∧
      s.occupied .process p.slot.toNat = true := by
  rw [live_eq_named] at h
  exact refAt_of_named h

/-- The reference of an occupied process slot is live. -/
theorem live_processRef (hw : s.table.WellFormed) (h : s.occupied .process i = true) :
    s.live (s.processRef i) = true := by
  rw [live_eq_named]
  exact named_refAt hw h

/-- The process of an occupied slot is alive when its record says so. -/
theorem alive_processRef (hw : s.table.WellFormed) (h : s.occupied .process i = true) :
    s.alive (s.processRef i) = ((s.recordAt i).state == .alive) := by
  have hi : (s.processRef i).slot.toNat = i := refAt_slot (occupied_lt h)
  simp only [State.alive, live_processRef hw h, hi, Bool.true_and]

/-- The flight of a plan as the statements about the errors write it. -/
theorem inFlight_eq (i : Nat) : s.inFlight i = planGiven s i := by
  unfold State.inFlight planGiven Vm.Regions.inFlight
  cases (s.recordAt i).progress with
  | none => cases (s.spaceAt i).head.cursor <;> rfl
  | some p =>
    cases p with
    | asid b => cases b <;> cases (s.spaceAt i).head.cursor <;> rfl
    | tables b => cases b <;> cases (s.spaceAt i).head.cursor <;> rfl
    | _ => cases (s.spaceAt i).head.cursor <;> rfl

/-! ## The thread of a process -/

/-- The thread of a process as the entries look for it. -/
theorem thread_ok {p : ObjectRef} {t : Nat} : s.thread p = .ok t ↔ s.threadOf p = some t := by
  unfold State.thread
  cases s.threadOf p <;> simp

/-- The thread of a process is one whose process it is. -/
theorem threadOf_some {p : ObjectRef} {t : Nat} (h : s.threadOf p = some t) :
    t < s.homes.length ∧ s.homeAt t = some p := by
  obtain ⟨ht, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.1 h
  have hp : s.homes[t] = some p := by simpa using hp
  refine ⟨ht, ?_⟩
  simp only [State.homeAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht,
    Option.getD_some, hp]

/-- A slot whose thread has a process is below the capacity of the thread pool. -/
theorem homeAt_lt (hw : s.WellFormed) {u : Nat} {p : ObjectRef} (hu : s.homeAt u = some p) :
    u < s.table.capacity .thread := by
  refine Nat.lt_of_not_le fun hle => ?_
  have hle : s.homes.length ≤ u := Nat.le_trans (Nat.le_of_eq hw.1.2.2.2.2.2.1) hle
  simp [State.homeAt, List.getD_eq_getElem?_getD, List.getElem?_eq_none hle] at hu

/-- The process of a thread: live, with that thread alone, and with one owner for the two. -/
theorem home_unique (hw : s.WellFormed) (hp : s.ThreadsPaired) {u : Nat} {p : ObjectRef}
    (hu : s.homeAt u = some p) :
    u < s.table.capacity .thread ∧ s.processRef p.slot.toNat = p ∧ s.threadOf p = some u ∧
      s.live p = true ∧ s.occupied .thread u = true ∧
      s.ownerAt .thread u = s.ownerAt .process p.slot.toNat := by
  have hl := homeAt_lt hw hu
  have h := hp.1 u hl
  simp only [State.paired, hu, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ho, hv⟩, hq⟩, ht⟩, -⟩ := h
  exact ⟨hl, (processRef_of_live hv).1, ht, hv, ho, hq⟩

/-- The process of an occupied slot has a thread, whose process it is. -/
theorem thread_of_process (hw : s.WellFormed) (hp : s.ThreadsPaired)
    (h : s.occupied .process i = true) :
    ∃ t, s.threadOf (s.processRef i) = some t ∧ s.thread (s.processRef i) = .ok t ∧
      s.homeAt t = some (s.processRef i) ∧ t < s.table.capacity .thread := by
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 (hp.2.1 i (occupied_lt h) h)
  have hh := (threadOf_some ht).2
  exact ⟨t, ht, thread_ok.2 ht, hh, (home_unique hw hp hh).1⟩

/-- The caller that runs: its thread is the current thread and that of its process, alive. -/
theorem running_thread (hw : s.WellFormed) (hp : s.ThreadsPaired) {c : Ipc.Party}
    (hr : s.Running c) :
    ∃ d, s.dispatch = some d ∧ d.thread < s.table.capacity .thread ∧
      c.thread = s.threadRef d.thread ∧ c.thread.slot.toNat = d.thread ∧
      s.homeAt d.thread = some c.process ∧ s.threadOf c.process = some d.thread ∧
      (s.ipc.threadAt d.thread).run = .running ∧ s.live c.process = true ∧
      (s.recordAt c.process.slot.toNat).state = .alive := by
  obtain ⟨ha, hr⟩ := hr
  obtain ⟨d, hd, h⟩ := (Option.any_eq_true _ _).1 hr
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨ht, hh⟩, hrun⟩ := h
  obtain ⟨hl, -, hu, hv, -, -⟩ := home_unique hw hp hh
  have hs : (s.threadRef d.thread).slot.toNat = d.thread := refAt_slot (q := .thread) hl
  simp only [State.alive, Bool.and_eq_true, beq_iff_eq] at ha
  exact ⟨d, hd, hl, ht, by rw [ht, hs], hh, hu, hrun, hv, ha.2⟩

/-! ## The same roles -/

/-- States with one table and one list of homes have the same roles. -/
theorem sameRoles_of_table (h : s'.table = s.table) (hh : s'.homes = s.homes) :
    SameRoles s s' :=
  ⟨by rw [h], by rw [h], fun _ _ _ => by rw [h], hh⟩

/-- A state has its own roles. -/
theorem SameRoles.refl (s : State) : SameRoles s s := sameRoles_of_table rfl rfl

/-- The same roles after two steps. -/
theorem SameRoles.trans {s'' : State} (h : SameRoles s s') (h' : SameRoles s' s'') :
    SameRoles s s'' :=
  ⟨h'.caps.trans h.caps, h'.first.trans h.first,
    fun q hq i => (h'.slot q hq i).trans (h.slot q hq i), h'.homes.trans h.homes⟩

private theorem slot_reads {x y : Option Slot}
    (h : x.map (fun x => (x.state, x.generation)) = y.map (fun x => (x.state, x.generation))) :
    x.map (·.generation) = y.map (·.generation) ∧ x.bind (·.owner?) = y.bind (·.owner?) ∧
      ∀ g, (x.any fun x => x.owner?.isSome && x.generation == g) =
        y.any fun x => x.owner?.isSome && x.generation == g := by
  cases x with
  | none => cases y with
    | none => exact ⟨rfl, rfl, fun _ => rfl⟩
    | some y => simp at h
  | some x => cases y with
    | none => simp at h
    | some y =>
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      have ho : x.owner? = y.owner? := by unfold Slot.owner?; rw [h.1]
      exact ⟨congrArg some h.2, ho, fun g => by simp only [Option.any_some, ho, h.2]⟩

/-- What two states of the same roles read alike. -/
theorem SameRoles.reads (h : SameRoles s s') :
    s'.table.capacity = s.table.capacity ∧ s'.homeAt = s.homeAt ∧ s'.threadOf = s.threadOf ∧
      s'.live = s.live ∧ s'.processRef = s.processRef ∧ s'.threadRef = s.threadRef ∧
      s'.refAt .process = s.refAt .process ∧ s'.refAt .thread = s.refAt .thread ∧
      s'.ownerAt .process = s.ownerAt .process ∧ s'.ownerAt .thread = s.ownerAt .thread ∧
      s'.occupied .process = s.occupied .process ∧ s'.occupied .thread = s.occupied .thread := by
  have hr : ∀ q, q = .process ∨ q = .thread → s'.refAt q = s.refAt q := fun q hq => by
    funext i
    simp only [State.refAt, ObjectTable.number, ObjectTable.numberNat, h.first,
      (slot_reads (h.slot q hq i)).1]
  have ho : ∀ q, q = .process ∨ q = .thread → s'.ownerAt q = s.ownerAt q := fun q hq => by
    funext i
    exact (slot_reads (h.slot q hq i)).2.1
  have hv : ∀ q, q = .process ∨ q = .thread → s'.occupied q = s.occupied q := fun q hq => by
    funext i
    simp only [State.occupied, ho q hq]
  refine ⟨?_, ?_, ?_, ?_, hr .process (.inl rfl), hr .thread (.inr rfl), hr _ (.inl rfl),
    hr _ (.inr rfl), ho _ (.inl rfl), ho _ (.inr rfl), hv _ (.inl rfl), hv _ (.inr rfl)⟩
  · funext q; simp only [ObjectTable.capacity, h.caps]
  · funext t; simp only [State.homeAt, h.homes]
  · funext p; simp only [State.threadOf, h.homes]
  · funext p
    rw [live_eq_named, live_eq_named]
    simp only [named, ObjectTable.numberNat, h.first,
      (slot_reads (h.slot .process (.inl rfl) p.slot.toNat)).2.2]

/-- The pairing of a thread with its process reads the roles and the creators alone. -/
theorem SameRoles.paired (h : SameRoles s s') (hc : s'.ledger.creator = s.ledger.creator)
    (t : Nat) : s'.paired t = s.paired t := by
  have hca : s'.ledger.creatorAt = s.ledger.creatorAt := by
    funext u; simp only [BudgetLedger.Composed.creatorAt, hc]
  obtain ⟨-, hh, ht, hl, -, -, -, -, ho, ho', -, hv⟩ := SameRoles.reads h
  unfold State.paired
  rw [hh, ht, hl, ho, ho', hv, hca]

/-- The walk along the owners reads the roles alone. -/
theorem SameRoles.reachesKernel (h : SameRoles s s') :
    ∀ n i : Nat, s'.reachesKernel n i = s.reachesKernel n i
  | 0, _ => rfl
  | n + 1, i => by
    obtain ⟨-, -, -, hl, -, -, -, -, ho, -⟩ := SameRoles.reads h
    have e : ∀ x : State, x.reachesKernel (n + 1) i = match x.ownerAt .process i with
        | some .kernel => true
        | some (.process o) => x.live o && x.reachesKernel n o.slot.toNat
        | none => false := fun _ => rfl
    rw [e, e, ho]
    cases s.ownerAt .process i with
    | none => rfl
    | some o => cases o with
      | kernel => rfl
      | process p =>
        change (s'.live p && s'.reachesKernel n p.slot.toNat) =
          (s.live p && s.reachesKernel n p.slot.toNat)
        rw [hl, SameRoles.reachesKernel h n]

/-- A step that keeps the roles keeps the owners leading to the kernel domain. -/
theorem SameRoles.ownersAcyclic (h : SameRoles s s') (ho : s.OwnersAcyclic) :
    s'.OwnersAcyclic := by
  obtain ⟨hc, -, -, -, -, -, -, -, hw, -, hv, -⟩ := SameRoles.reads h
  unfold State.OwnersAcyclic
  rw [hc, hv, hw]
  exact ⟨fun i hi hv => (SameRoles.reachesKernel h _ i).trans (ho.1 i hi hv), ho.2⟩

/-! ## The children under a step on one record -/

/-- The chain of the children reads the capacity and the links alone. -/
theorem childrenAt_congr (hc : s'.table.caps = s.table.caps)
    (h : ∀ j, (s'.recordAt j).firstChild = (s.recordAt j).firstChild ∧
      (s'.recordAt j).nextSibling = (s.recordAt j).nextSibling) :
    s'.childrenAt = s.childrenAt := by
  have hs : ∀ (n : Nat) (a : Option Nat), s'.siblingsFrom a n = s.siblingsFrom a n := by
    intro n
    induction n with
    | zero => intro a; cases a <;> rfl
    | succ n ih =>
      intro a
      cases a with
      | none => rfl
      | some j =>
        change j :: s'.siblingsFrom (s'.recordAt j).nextSibling n =
          j :: s.siblingsFrom (s.recordAt j).nextSibling n
        rw [(h j).2, ih]
  funext i
  simp only [State.childrenAt, (h i).1, hs, ObjectTable.capacity, hc]

/-- The links of every record under a step on the record of slot `i`. -/
theorem Acts.linksAt (h : Acts s s' i) (j : Nat) :
    (s'.recordAt j).firstChild = (s.recordAt j).firstChild ∧
      (s'.recordAt j).lastChild = (s.recordAt j).lastChild ∧
      (s'.recordAt j).previousSibling = (s.recordAt j).previousSibling ∧
      (s'.recordAt j).nextSibling = (s.recordAt j).nextSibling := by
  by_cases hj : j = i
  · subst hj; exact h.links
  · rw [h.records j hj]; exact ⟨rfl, rfl, rfl, rfl⟩

/-- A step on one record that keeps the links keeps the children linked. -/
theorem Acts.childrenLinked (h : Acts s s' i) (hl : s.ChildrenLinked) : s'.ChildrenLinked := by
  obtain ⟨hc, -, -, -, hp, -, -, -, ho, -, hv, -⟩ := SameRoles.reads h.roles
  have h1 := childrenAt_congr h.roles.caps fun j =>
    ⟨(Acts.linksAt h j).1, (Acts.linksAt h j).2.2.2⟩
  have h2 := fun j => (Acts.linksAt h j).2.1
  have h3 := fun j => (Acts.linksAt h j).2.2.1
  have h4 := fun j => (Acts.linksAt h j).2.2.2
  intro j hj hj'
  rw [hc] at hj
  rw [hv] at hj'
  have hx := hl j hj hj'
  simp only [State.linked, State.owns, Bool.and_eq_true, decide_eq_true_eq, h1, h2, h3, h4, hc,
    hp, ho] at hx ⊢
  exact hx

/-- A step that keeps the records, the roles, the staging and the relations of the ledger is one on
any record. -/
theorem acts_of_processes (ht : s'.table = s.table) (hh : s'.homes = s.homes)
    (hp : s'.processes = s.processes) (hc : s'.ledger.creator = s.ledger.creator)
    (hl : s'.ledger.state.table = s.ledger.state.table) (hs : s'.staged = s.staged) (i : Nat) :
    Acts s s' i := by
  have hr : s'.recordAt = s.recordAt := by funext j; simp only [State.recordAt, hp]
  exact
    { roles := sameRoles_of_table ht hh
      records := fun j _ => by rw [hr]
      length := by rw [hp]
      links := by rw [hr]; exact ⟨rfl, rfl, rfl, rfl⟩
      creator := hc
      ledgerTable := hl
      staged := hs
      rises := fun k => Nat.le_of_eq (by rw [(reads_of_table ht).2.2.2.2.2.2]) }

/-- The write of a record that keeps its links is a step on that record. -/
theorem acts_modifyRecord (s : State) (i : Nat) {f : Record → Record}
    (hf : ∀ r : Record, (f r).firstChild = r.firstChild ∧ (f r).lastChild = r.lastChild ∧
      (f r).previousSibling = r.previousSibling ∧ (f r).nextSibling = r.nextSibling) :
    Acts s (s.modifyRecord i f) i where
  roles := sameRoles_of_table rfl rfl
  records _ hj := recordAt_modifyRecord_ne hj f
  length := List.length_modify f s.processes i
  links := by
    by_cases h : i < s.processes.length
    · simp only [recordAt_modifyRecord h, ↓reduceIte]; exact hf _
    · rw [recordAt_modifyRecord_of_le h]; exact ⟨rfl, rfl, rfl, rfl⟩
  creator := rfl
  ledgerTable := rfl
  staged := rfl
  rises _ := Nat.le_refl _

/-- The write of a progress is a step on its record. -/
theorem acts_setProgress (s : State) (i : Nat) (p : Progress) : Acts s (s.setProgress i p) i :=
  acts_modifyRecord s i fun _ => ⟨rfl, rfl, rfl, rfl⟩

/-! ## The premises of the components below -/

/-- The agreement of the thread pools in the form of the IPC component, for every slot. -/
theorem threadPoolsAgree (h : s.PoolsAgree) : s.ipc.ThreadPoolsAgree := by
  unfold Ipc.State.ThreadPoolsAgree
  refine ⟨h.1, h.2.1, fun i => ?_⟩
  by_cases hi : i < s.table.capacity .thread
  · exact h.2.2 i hi
  · have e : ∀ t : ObjectTable, ¬ i < t.capacity .thread → t.slot? .thread i = none :=
      fun t ht => by unfold ObjectTable.slot?; exact ite_eq_right ht
    exact (e s.ledger.state.table (by rw [h.2.1]; exact hi)).trans (e s.table hi).symm

/-- The invariant of the IPC component, over the processes of the threads. -/
theorem ipc_sound (hs : s.Holds) (hc : s.CallsHold) : s.ipc.Sound s.homeAt := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hp, hl⟩ := hs
  obtain ⟨⟨⟨hcw, hch⟩, -⟩, ⟨hkw, -⟩, ⟨hlw, hlh⟩, -, -, hr, -⟩ := hl
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩ := hc
  exact ⟨⟨c0, hcw.1, hkw.1, hlw⟩, ⟨hch.1, hlh, threadPoolsAgree hp.2.2, hr⟩,
    ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩, c10, c11, c12⟩

/-- A thread with a pending wait holds a thread. -/
private theorem occupied_of_pending (hv : s.WaitsHold) {t : Nat}
    (hk : (s.waits.waitAt t).kind ≠ .none) :
    t < s.table.capacity .thread ∧ s.occupied .thread t = true := by
  have hl : t < s.table.capacity .thread :=
    Nat.lt_of_lt_of_eq (Waits.WaitStateLemmas.lt_of_kind hk) hv.1.2.2.1
  have hr := (Waits.WaitQueueLemmas.resolve_of_pending hv.1
    (Waits.WaitQueueLemmas.holds_iff.1 hv.2).1 hk).1
  have e : Waits.isOk (s.table.resolve (s.refAt .thread t) .thread) = true := by
    unfold Waits.State.resolveThread at hr
    split at hr
    · rename_i x hx
      have hx' : s.table.resolve (s.refAt .thread t) .thread = .ok x := hx
      simp only [hx', Waits.isOk]
    · exact absurd hr (by simp)
  have ho := (refAt_of_named ((named_eq (k := .thread) rfl _).trans e)).2.2
  rw [refAt_slot hl] at ho
  exact ⟨hl, ho⟩

/-- What the functions of the IPC and waits components need, from the invariants and the premise on
the two components. -/
theorem synced_of_holds (hs : s.Holds) (hp : s.PartsHold) : Synced s := by
  have h := ipc_sound hs hp.1
  obtain ⟨hw, -, -, -, -, hr, -, -, -, -, hq, hl⟩ := hs
  obtain ⟨hc, hv, ha, -, -, hd⟩ := hp
  refine
    { table := hl.2.1.1.1
      sizes := ⟨hw.1.2.2.2.2.2.2.1, hw.1.2.2.2.2.2.2.2.1, hw.1.2.2.2.2.2.2.2.2.1,
        hw.1.2.2.2.2.2.2.2.2.2⟩
      calls := ⟨hc.1, Ipc.HomesLemmas.holdsFor_of_sound h⟩
      live := ⟨Ipc.HomesLemmas.receiversLive_of_sound h, h.2.2.2.2.2⟩
      waits := hv
      aligned := ha
      owned := hd
      pools := hq.2.2
      ledger := hl.2.2.1
      alive := fun t hk => ?_ }
  obtain ⟨ht, ho⟩ := occupied_of_pending hv hk
  have hpt := hq.1 t ht
  cases hh : s.homeAt t with
  | none => simp [State.paired, hh, ho] at hpt
  | some p =>
    by_cases hap : s.alive p = true
    · simp only [State.schedulable, hh, Option.any_some, hap]
    · have hrm := hr t ht p (Option.mem_def.2 hh) (by simpa using hap)
      simp only [State.removed, Bool.and_eq_true, beq_iff_eq] at hrm
      exact absurd hrm.1.1.1.1.1.2 hk

end Krepi.Proofs.Lifecycle.FrameLemmas
