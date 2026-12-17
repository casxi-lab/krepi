module

public import Krepi.Spec.Capabilities.Tokens
public import Krepi.Spec.Objects.Kernel

/-!
# Capabilities: the composed layer and the steps of the objects component

The write entries of this component as the transactions of the kernel that
compose them, on the state of the composed layer of the objects component
(`Krepi.Spec.Objects.Kernel`), so that the invariants of the derivation
links, the counts and the capability slots can be stated on the states that
they reach, without a premise, and so that each transaction can be aligned
with the steps of that layer (`docs/domains/objects-capabilities/capabilities/contract.md`,
`Capability counts`; `docs/domains/objects-capabilities/objects/contract.md`,
`Metadata quotas`).

The state holds the state of the composed layer of the objects component,
whose object table is the one on which the entries act, with the capability
tables and the counts of this component. Its transitions:

- a transaction of a write entry, `install`, `derive`, `copy`, `close`,
  `revoke`, `reserve`, `commit`, `abort` or a step of a teardown, with the
  check of the composing operation that each process that it names is live:
  the object table, the tables and the counts that the entry leaves; the audit
  counters of the executing CPU increased for the slots that it releases; and
  the abstract count of capability slots of each process, `Held`, changed by
  the filled entries of its table that it adds or deletes;
- a step of the composed layer of the objects component that is not the
  projection of such a transaction: the boot of the root, the creations, the
  release of an endpoint or a notification in a step of the destruction of
  its owner, the steps of the other counted items, and the reap of a process
  whose table holds no filled entry, since the destruction of a process
  closes its table first (`Teardown of a table`). A release clears the count
  of its slot with its other fields (`Capability counts`, Counts).

**Projection and alignment.** The projection of a state is its state of the
composed layer of the objects component. Each transaction of a write entry is
to project to a finite sequence of steps of that layer, none for a
transaction that changes none of its items, from the projection of the state
before the transaction to that of the state after its write-back
(`ObjectSteps`): the filling of an entry is a step `count` of one capability
slot charged to the process of the table; the deletion of an entry other than
the last capability of an endpoint or a notification is a step `count` of one
capability slot credited; the deletion of the last capability of an endpoint
or a notification is a step `releaseObject` with the process of the table as
the holder, which releases the object, credits its owner and credits the
holder one capability slot. A step of a teardown or of a revocation deletes
up to four entries and so is several steps, and a pending transition, a
completion at once, the commit of a copy and an abort that finds the
reservation gone are none. The statements of the alignment and of the
invariants on the reachable states are in
`Krepi.SpecProperties.Capabilities.Invariants`.

The layer is wider than the kernel: it takes the process, the slot and the
rights of each entry as arguments, and admits sequences that the composing
operations never make. The boot of the root, a creation and a spawn charge
capability slots for the first capabilities of their objects without filling
an entry here: the specification of the creation component aligns its
transactions, which compose those steps with `install`, `reserve` and
`commit`. So on the reachable states the abstract count of capability slots
of a process is at least the filled entries of its table. Rights, the states
of the lifetime of a process, waits, IPC and the drains of device grants are
not modelled. The transitions are not entries of the formal target of the
component, and no code refines them here.

A state is reachable when a successful `ObjectTable::new` builds its table and
a successful `Tables::new` its tables, and a sequence of enabled transitions
with any arguments reaches it from there (`Composed.Reachable`). The
transactions of the write entries are enabled once the root has booted. A
transition that fails changes nothing, so it adds no state.
-/

@[expose] public section

namespace Krepi.Spec.Capabilities

open Krepi.Spec.Objects (Kind ObjectRef ObjectTable Pool PerPool Capacities Storage Kernel Audit)

/-! ## The state of the composed layer -/

/-- The state of the composed layer: the state of the composed layer of the
objects component, the capability table of each process slot and the counts
of capabilities. -/
structure Composed where
  kernel : Kernel
  tables : List (List Entry)
  counts : PerPool (List Nat)
  deriving DecidableEq, Repr, Inhabited

/-- The state of this component in a composed state. -/
def Composed.state (c : Composed) : State := ⟨c.kernel.table, c.tables, c.counts⟩

/-- The state after `ObjectTable::new` and `Tables::new`. -/
def Composed.init (t : ObjectTable) (tables : List (List Entry)) : Composed :=
  ⟨Kernel.init t, tables, zeroCounts t⟩

/-- The filled entries of the table of process slot `p`. -/
def State.filledIn (s : State) (p : Nat) : Nat := ((s.tables.getD p []).filter Entry.filled).length

/-- The filled entries of all tables. -/
def State.filledCount (s : State) : Nat :=
  (s.tables.map fun t => (t.filter Entry.filled).length).sum

/-- The audit counters with one more released slot of a pool for each slot of
it that is allocated in `t` and not in `t'`. -/
def releasedSince (a : Audit) (t t' : ObjectTable) : Audit :=
  Pool.all.foldl (fun a q =>
    let n := (((t.pools.get q).slots.zip (t'.pools.get q).slots).filter fun (x, y) =>
      x.owner?.isSome && y.owner?.isNone).length
    let c := a.get q
    a.set q { c with released := c.released + UInt64.ofNat n }) a

/-- The composed state after a transaction of a write entry from `c` that
leaves the state `s'` of this component. -/
def Composed.after (c : Composed) (s' : State) : Composed :=
  let k := c.kernel
  ⟨{ k with
      table := s'.objects
      audit := releasedSince k.audit k.table s'.objects
      held := k.held.mapIdx fun p h =>
        { h with capabilitySlots := h.capabilitySlots + s'.filledIn p - c.state.filledIn p } },
    s'.tables, s'.counts⟩

/-- The counts with that of every slot that is not allocated cleared. -/
def State.clearReleased (s : State) : PerPool (List Nat) :=
  Pool.all.foldl (fun cs q =>
    cs.set q ((cs.get q).mapIdx fun i n =>
      if ((s.objects.slot? q i).bind (·.owner?)).isSome then n else 0)) s.counts

/-! ## The transitions -/

/-- Whether a step of the composed layer of the objects component is enabled
here: not a step of capability slots, nor the release of an endpoint or a
notification with a holder, which are the projections of the transactions of
this component; and a reap only of a process whose table holds no filled
entry. -/
def Composed.admits (c : Composed) : Objects.Action → Bool
  | .count _ .capabilitySlots _ _ _ => false
  | .releaseObject _ _ _ (some _) _ => false
  | .reap target _ _ _ => c.state.filledIn target.slot.toNat == 0
  | _ => true

/-- A transition of the composed layer with its arguments: a step of the
composed layer of the objects component, or a transaction of a write entry. -/
inductive Action where
  | kernel (a : Objects.Action)
  | install (process : ObjectRef) (slot : UInt64) (k : Kind) (r : ObjectRef)
      (rights record : UInt64)
  | derive (caller : ObjectRef) (source rights slot badge : UInt64)
  | copy (caller : ObjectRef) (source slot : UInt64)
  | close (caller : ObjectRef) (h : UInt64)
  | revoke (caller : ObjectRef) (h : UInt64)
  | reserve (sender : ObjectRef) (source rights : UInt64) (mode : TransferMode)
      (receiver : ObjectRef) (slot : UInt64)
  | commit (r : EntryRef)
  | abort (r : EntryRef)
  | teardownStep (process : ObjectRef) (next : UInt64)
  deriving DecidableEq, Repr

/-- A transaction of a write entry: the check of the composing operation that
each process in `procs` is live (`WrongPool`, `StaleReference`), then the entry
on the state of this component. -/
def Composed.run (c : Composed) (procs : List ObjectRef)
    (f : State → Except CapabilityError State) : Except CapabilityError Composed := do
  procs.forM fun p =>
    match c.kernel.table.resolve p .process with
    | .ok _ => pure ()
    | .error e => throw (.ofObject e)
  let s' ← f c.state
  pure (c.after s')

/-- The transaction of a write entry. -/
def Composed.entry (c : Composed) : Action → Except CapabilityError Composed
  | .kernel _ => .ok c
  | .install p sl k r rt rc => c.run [p] fun s => (s.install p sl k r rt rc).map (·.1)
  | .derive a src rt sl b => c.run [a] fun s => (s.derive a src rt sl b).map (·.1)
  | .copy a src sl => c.run [a] fun s => (s.copy a src sl).map (·.1)
  | .close a h => c.run [a] fun s => s.close a h
  | .revoke a h => c.run [a] fun s => (s.revoke a h).map (·.1)
  | .reserve a src rt m b sl => c.run [a, b] fun s => (s.reserve a src rt m b sl).map (·.1)
  | .commit r => c.run [] fun s => (s.commit r).map (·.1)
  | .abort r => c.run [] fun s => (s.abort r).map (·.1)
  | .teardownStep p n => c.run [p] fun s => (s.teardownStep p n).map (·.1)

/-- A transition of the state, none when it is not enabled: a step of the
composed layer of the objects component as that layer enables it, when this
layer admits it; a transaction of a write entry once the root has booted. -/
def Composed.apply (c : Composed) : Action → Option (Except CapabilityError Composed)
  | .kernel a =>
    if !c.admits a then none
    else (c.kernel.apply a).map fun
      | .ok k => .ok ⟨k, c.tables, State.clearReleased ⟨k.table, c.tables, c.counts⟩⟩
      | .error e => .error (.ofObject e)
  | a => if c.kernel.booted then some (c.entry a) else none

/-- A successful transition from `c` to `c'`, with any arguments. -/
def Composed.Step (c c' : Composed) : Prop := ∃ a, c.apply a = some (.ok c')

/-- The reachable states: the state after a successful `ObjectTable::new` and a
successful `Tables::new`, for any capacities, first pool number and storage,
and every state that a successful transition reaches from a reachable one. -/
inductive Composed.Reachable : Composed → Prop
  | init {caps : Capacities} {first : UInt64} {st : Storage} {t : ObjectTable} {n : Nat}
      {tables : List (List Entry)} :
      ObjectTable.new caps first st = .ok t → Tables.new caps n = .ok tables →
      Composed.Reachable (Composed.init t tables)
  | step {c c' : Composed} : Composed.Reachable c → Composed.Step c c' → Composed.Reachable c'

/-! ## Projection -/

/-- A step of the composed layer of the objects component that the transaction
of a write entry projects to: `count` of one capability slot of a process,
charged or credited, or `releaseObject` of an endpoint or a notification with
the credit of its owner in the ordinary class and a holder. -/
def ObjectStep (k k' : Kernel) : Prop :=
  (∃ d dir, k.apply (.count d .capabilitySlots 1 dir false) = some (.ok k')) ∨
    ∃ r sk h, k.apply (.releaseObject r sk .ordinary (some h) false) = some (.ok k')

/-- A finite sequence of such steps, none included. -/
inductive ObjectSteps : Kernel → Kernel → Prop
  | refl (k : Kernel) : ObjectSteps k k
  | step {k k' k'' : Kernel} : ObjectSteps k k' → ObjectStep k' k'' → ObjectSteps k k''

/-- The projection of a state: its state of the composed layer of the objects
component. -/
def Composed.project (c : Composed) : Kernel := c.kernel

/-- The projection of a transition from `c` to `c'` is a finite sequence of
steps `count` and `releaseObject`, none included. -/
def Composed.Projects (c c' : Composed) : Prop := ObjectSteps c.project c'.project

end Krepi.Spec.Capabilities

/-! ## Witnesses

Theorems that witness that the transitions of the composed layer are not
vacuous: for each kind of transaction, a state on which it succeeds, with the
fields that it changes, and transitions that fail or are not enabled. The
table is that of a record with `processes=3 threads=3 endpoints=1
notifications=1 device_grants=1 capability_slots=8 vm_regions=1
reserved_processes=1 reserved_threads=1`, one table pool of 1 page and one
CPU, built with the first pool number 1, so that the pools have the numbers 1
to 6 in the order of `Pool`. The states `s0` to `s11` are the states after
`ObjectTable::new` and `Tables::new` and after each step of one sequence: the
boot of the root, in the reserved tails; the creations of A and B by the root,
in process slots 0 and 1; the creation of the endpoint E by the root; the
installation of E with all rights into A[0]; a derivation from it into A[1]
with SEND and GRANT and the badge 7; the reservation of a move of A[1] into
B[0] with SEND and its commit; the pending transition of the revocation of
A[0] and its one step; and the close of A[0], the last capability of E. Every
expected value is a literal worked out from the contracts, never computed by
the specification. Each witness is proved by `decide +kernel`;
`reachableClosed` shows that the last state is reachable, and the two
projection witnesses that a transaction projects to the steps of the objects
component that the module states. -/

namespace Krepi.Spec.Capabilities.ComposedWitnesses

open Krepi.Spec.Capabilities
open Krepi.Spec.Objects (ObjectRef ObjectTable Record Capacities ItemQuota Pool)

/-- Equality of two `Except` values, decided by their constructors and
payloads; Lean core has no such instance. -/
local instance instDecidableEqExcept {ε α : Type} [DecidableEq ε] [DecidableEq α] :
    DecidableEq (Except ε α)
  | .ok a, .ok b => if h : a = b then isTrue (h ▸ rfl) else isFalse fun e => h (Except.ok.inj e)
  | .error a, .error b =>
    if h : a = b then isTrue (h ▸ rfl) else isFalse fun e => h (Except.error.inj e)
  | .ok _, .error _ => isFalse nofun
  | .error _, .ok _ => isFalse nofun

/-- The object part of the capacity record of the witnesses. -/
def RECORD : Record := ⟨3, 3, 1, 1, 1, 8, 1, 1, 1, 0, 0, 0⟩

/-- The capacities of `RECORD`, with one table pool of 1 page and one CPU. -/
def CAPS : Capacities := ⟨RECORD, 1, 1⟩

/-- The table that `ObjectTable::new` builds for `CAPS` with the first pool
number 1, or the default table if it refused. -/
def table0 : ObjectTable :=
  match ObjectTable.new CAPS 1 ⟨3, 3, 1, 1, 1⟩ with
  | .ok t => t
  | .error _ => default

/-- The tables that `Tables::new` builds for `CAPS`, 3 tables of 8 entries. -/
def tables0 : List (List Entry) :=
  match Tables.new CAPS 24 with
  | .ok t => t
  | .error _ => []

/-- The state after a transition that succeeds, or the state before it. -/
def after (c : Composed) (a : Action) : Composed :=
  match c.apply a with
  | some (.ok c') => c'
  | _ => c

/-- Whether a transition succeeds with a state that satisfies `p`. -/
def okHolds (r : Option (Except CapabilityError Composed)) (p : Composed → Bool) : Bool :=
  match r with
  | some (.ok c) => p c
  | _ => false

/-- The error of a transition that fails, none for one that succeeds or is not
enabled. -/
def errorOf (r : Option (Except CapabilityError Composed)) : Option CapabilityError :=
  match r with
  | some (.error e) => some e
  | _ => none

/-- The root's process, in slot 2 of the process pool, the reserved tail. -/
def ROOT : ObjectRef := ⟨1, 2, 1⟩

/-- The process A, in slot 0 of the process pool. -/
def A : ObjectRef := ⟨1, 0, 1⟩

/-- The process B, in slot 1 of the process pool. -/
def B : ObjectRef := ⟨1, 1, 1⟩

/-- The endpoint E, owned by the root, in slot 0 of the endpoint pool. -/
def E : ObjectRef := ⟨3, 0, 1⟩

/-- The entry references of A[0], A[1] and B[0] at generation 1. -/
def A0 : EntryRef := ⟨0, 1, 0, 1⟩
@[inherit_doc A0] def A1 : EntryRef := ⟨0, 1, 1, 1⟩
@[inherit_doc A0] def B0 : EntryRef := ⟨1, 1, 0, 1⟩

/-- The handles `0@1` and `1@1`. -/
def H0 : UInt64 := 65536
@[inherit_doc H0] def H1 : UInt64 := 65537

/-- The steps of the sequence. -/
def BOOT : Action := .kernel (.bootRoot 0 0 0 0 false)
@[inherit_doc BOOT] def SPAWN_A : Action := .kernel (.spawn ROOT ⟨0, 0, 0, 0, 0⟩ 0 0 false)
@[inherit_doc BOOT] def SPAWN_B : Action := SPAWN_A
@[inherit_doc BOOT] def CREATE : Action := .kernel (.create ROOT .endpoint .ordinary false)
@[inherit_doc BOOT] def INSTALL : Action := .install A 0 .endpoint E 15 0
@[inherit_doc BOOT] def DERIVE : Action := .derive A H0 5 1 7
@[inherit_doc BOOT] def RESERVE : Action := .reserve A H1 1 .move B 0
@[inherit_doc BOOT] def COMMIT : Action := .commit B0
@[inherit_doc BOOT] def REVOKE : Action := .revoke A H0
@[inherit_doc BOOT] def CLOSE : Action := .close A H0

/-- The states of the sequence. -/
def s0 : Composed := Composed.init table0 tables0
@[inherit_doc s0] def s1 : Composed := after s0 BOOT
@[inherit_doc s0] def s2 : Composed := after s1 SPAWN_A
@[inherit_doc s0] def s3 : Composed := after s2 SPAWN_B
@[inherit_doc s0] def s4 : Composed := after s3 CREATE
@[inherit_doc s0] def s5 : Composed := after s4 INSTALL
@[inherit_doc s0] def s6 : Composed := after s5 DERIVE
@[inherit_doc s0] def s7 : Composed := after s6 RESERVE
@[inherit_doc s0] def s8 : Composed := after s7 COMMIT
@[inherit_doc s0] def s9 : Composed := after s8 REVOKE
@[inherit_doc s0] def s10 : Composed := after s9 REVOKE
@[inherit_doc s0] def s11 : Composed := after s10 CLOSE

/-- The state, generation, rights, badge and mark of the entry of slot `i` of
the table of process slot `p`. -/
def fields (c : Composed) (p i : Nat) :
    Option (EntryState × UInt64 × UInt8 × UInt64 × RevocationMark) :=
  (c.state.entry? p i).map fun e => (e.state, e.generation, e.rights, e.badge, e.revocation)

/-- The ends of the chain of children of the entry of slot `i` of the table of
process slot `p`. -/
def children (c : Composed) (p i : Nat) : Option (EntryRef × EntryRef) :=
  (c.state.entry? p i).map fun e => (e.firstChild, e.lastChild)

/-- The capability slots of the record of process slot `i` and its abstract
count. -/
def slotsOf (c : Composed) (i : Nat) : Option ItemQuota × Nat :=
  ((c.kernel.table.slot? .process i).map (·.record.get .capabilitySlots),
    (c.kernel.heldAt i).capabilitySlots)

/-- The count of capabilities of E. -/
def countE (c : Composed) : Nat := c.state.countAt .endpoint 0

/-! ### Installation and derivation -/

/-- The installation of E into A[0]: usable at generation 1 with all rights and
no badge, the count of E 1, and one capability slot of A in its record and its
abstract count. -/
theorem installOk :
    okHolds (s4.apply INSTALL) (fun c =>
      fields c 0 0 == some (.usable, 1, 15, 0, .clear) && countE c == 1 &&
        slotsOf c 0 == (some ⟨8, 1, 0⟩, 1)) = true := by
  decide +kernel

/-- The installation: before the boot of the root it is not enabled; into the
filled A[0], `SlotOccupied`; for a stale reference of A, the check of the
composing operation, `StaleReference`. -/
theorem installRejected :
    s0.apply INSTALL = none ∧ errorOf (s5.apply INSTALL) = some .slotOccupied ∧
      errorOf (s4.apply (.install ⟨1, 0, 2⟩ 0 .endpoint E 15 0)) = some .staleReference := by
  decide +kernel

/-- The derivation into A[1]: SEND and GRANT with the badge 7, the only child of
A[0], the count of E 2 and two capability slots of A. -/
theorem deriveOk :
    okHolds (s5.apply DERIVE) (fun c =>
      fields c 0 1 == some (.usable, 1, 5, 7, .clear) && children c 0 0 == some (A1, A1) &&
        countE c == 2 && slotsOf c 0 == (some ⟨8, 2, 0⟩, 2)) = true := by
  decide +kernel

/-! ### Transfer -/

/-- The reservation of a move of A[1] into B[0], recorded in the `moving` of
A[1], the count of E 3 and one capability slot of B; then its commit: B[0]
usable in the place of A[1], which is empty at generation 2, the count of E 2
and one capability slot of A. -/
theorem transferOk :
    okHolds (s6.apply RESERVE) (fun c =>
        fields c 1 0 == some (.reservedMove, 1, 1, 7, .clear) &&
          (c.state.entry? 0 1).map (·.moving) == some B0 && countE c == 3 &&
          slotsOf c 1 == (some ⟨8, 1, 0⟩, 1)) = true ∧
      okHolds (s7.apply COMMIT) (fun c =>
        fields c 1 0 == some (.usable, 1, 1, 7, .clear) &&
          fields c 0 1 == some (.empty, 2, 0, 0, .clear) && children c 0 0 == some (B0, B0) &&
          countE c == 2 && slotsOf c 0 == (some ⟨8, 1, 0⟩, 1)) = true := by
  decide +kernel

/-- The abort of the reservation instead of its commit: B[0] empty at
generation 2, the `moving` of A[1] cleared, the count of E 2 and no capability
slot of B. -/
theorem abortOk :
    okHolds (s7.apply (.abort B0)) (fun c =>
      fields c 1 0 == some (.empty, 2, 0, 0, .clear) &&
        (c.state.entry? 0 1).map (·.moving) == some .none && countE c == 2 &&
        slotsOf c 1 == (some ⟨8, 0, 0⟩, 0)) = true := by
  decide +kernel

/-! ### Revocation, close and teardown -/

/-- The revocation of A[0]: the pending transition sets its mark; the one step
removes B[0], clears the mark and leaves A[0] without children, the count of E
1 and no capability slot of B. -/
theorem revokeOk :
    okHolds (s8.apply REVOKE) (fun c => fields c 0 0 == some (.usable, 1, 15, 0, .removing)) =
        true ∧
      okHolds (s9.apply REVOKE) (fun c =>
        fields c 0 0 == some (.usable, 1, 15, 0, .clear) &&
          fields c 1 0 == some (.empty, 2, 0, 0, .clear) &&
          children c 0 0 == some (.none, .none) && countE c == 1 &&
          slotsOf c 1 == (some ⟨8, 0, 0⟩, 0)) = true := by
  decide +kernel

/-- The close of A[0], the last capability of E: E free at generation 2, the
root's endpoint credited, no capability slot of A, the count of E 0, and one
released endpoint slot in the audit counters. -/
theorem closeOk :
    okHolds (s10.apply CLOSE) (fun c =>
      (c.kernel.table.slot? .endpoint 0).map (fun x => (x.isFree, x.generation)) ==
          some (true, 2) &&
        (c.kernel.table.slot? .process 2).map (·.record.get .endpoints) == some ⟨1, 0, 0⟩ &&
        slotsOf c 0 == (some ⟨8, 0, 0⟩, 0) && countE c == 0 &&
        c.kernel.audit.get .endpoint == ⟨1, 1⟩) = true := by
  decide +kernel

/-- A step of the teardown of A's table from progress 0 after the commit: A[0]
deleted, B[0], its child, left with its capability, the count of E 1 and no
capability slot of A; and from progress 8, beyond the table, `InvalidSlot`. -/
theorem teardownOk :
    okHolds (s8.apply (.teardownStep A 0)) (fun c =>
        fields c 0 0 == some (.empty, 2, 0, 0, .clear) &&
          fields c 1 0 == some (.usable, 1, 1, 7, .clear) && countE c == 1 &&
          slotsOf c 0 == (some ⟨8, 0, 0⟩, 0)) = true ∧
      errorOf (s8.apply (.teardownStep A 8)) = some .invalidSlot := by
  decide +kernel

/-! ### Steps of the objects component -/

/-- The release of E in a step of the destruction of its owner clears its
count while A's capabilities stay; a step of capability slots is not enabled
as a step of the objects component alone, nor the reap of A, with its thread
in slot 0 of the thread pool, while its table holds a filled entry. -/
theorem kernelStep :
    okHolds (s6.apply (.kernel (.releaseObject E .endpoint .ordinary none false))) (fun c =>
        countE c == 0 && fields c 0 0 == some (.usable, 1, 15, 0, .clear)) = true ∧
      s6.apply (.kernel (.count A .capabilitySlots 1 .credit false)) = none ∧
      s5.apply (.kernel (.reap A ⟨2, 0, 1⟩ .ordinary false)) = none := by
  decide +kernel

/-! ### Projection and reachability -/

/-- The installation projects to one step `count` that charges A one
capability slot. -/
theorem installProjects : Composed.Projects s4 s5 :=
  .step (.refl _) (.inl ⟨A, .charge, by decide +kernel⟩)

/-- The close of the last capability of E projects to one step
`releaseObject` with A as the holder. -/
theorem closeProjects : Composed.Projects s10 s11 :=
  .step (.refl _) (.inr ⟨E, .endpoint, A, by decide +kernel⟩)

/-- The state after the close of A[0] is reachable: each state of the sequence
is that of a successful transition from the one before. -/
theorem reachableClosed : Composed.Reachable s11 :=
  have ht : ObjectTable.new CAPS 1 ⟨3, 3, 1, 1, 1⟩ = .ok table0 := by decide +kernel
  have hc : Tables.new CAPS 24 = .ok tables0 := by decide +kernel
  have h1 : s0.apply BOOT = some (.ok s1) := by decide +kernel
  have h2 : s1.apply SPAWN_A = some (.ok s2) := by decide +kernel
  have h3 : s2.apply SPAWN_B = some (.ok s3) := by decide +kernel
  have h4 : s3.apply CREATE = some (.ok s4) := by decide +kernel
  have h5 : s4.apply INSTALL = some (.ok s5) := by decide +kernel
  have h6 : s5.apply DERIVE = some (.ok s6) := by decide +kernel
  have h7 : s6.apply RESERVE = some (.ok s7) := by decide +kernel
  have h8 : s7.apply COMMIT = some (.ok s8) := by decide +kernel
  have h9 : s8.apply REVOKE = some (.ok s9) := by decide +kernel
  have h10 : s9.apply REVOKE = some (.ok s10) := by decide +kernel
  have h11 : s10.apply CLOSE = some (.ok s11) := by decide +kernel
  .step (.step (.step (.step (.step (.step (.step (.step (.step (.step (.step
    (.init ht hc) ⟨_, h1⟩) ⟨_, h2⟩) ⟨_, h3⟩) ⟨_, h4⟩) ⟨_, h5⟩) ⟨_, h6⟩) ⟨_, h7⟩) ⟨_, h8⟩)
    ⟨_, h9⟩) ⟨_, h10⟩) ⟨_, h11⟩

end Krepi.Spec.Capabilities.ComposedWitnesses
