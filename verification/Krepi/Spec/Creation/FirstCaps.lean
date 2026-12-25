module

public import Krepi.Spec.Capabilities.Composed
public import Krepi.Spec.Creation.Basic

/-!
# Creation: the first capabilities as entries of the tables

The part of the four transactions of this component that create objects, the
boot of the root, `create_endpoint`, `create_notification` and
`spawn_commit`, that lies on the object table, the quota records, the
capability tables and the counts
(`docs/domains/objects-capabilities/creation/contract.md`, `Quotas and
admission`, `Capabilities of new objects`, `Initial capabilities`, `The boot
of the root`).

The state is that of the composed layer of the capabilities component
(`Krepi.Spec.Capabilities.Composed`). That layer takes the creations as steps
of the composed layer of the objects component, which charge the capability
slots of the first capabilities without filling an entry, so on its reachable
states the usage of a process is at least the filled entries of its table.
Here each creation fills those entries. A transaction is, in one step:

- the occupation of the slots of the new objects and the charges and splits of
  every item but the capability slots, as one write set of the objects
  component (`occupyObject`, `occupyPair`, `occupyRoot`);
- the installation of each first capability by `Tables::install`, and of each
  initial capability of a child by `Tables::reserve` and `Tables::commit` of a
  copy, each of which fills one entry and charges its capability slot.

So a capability slot is charged once, where its entry is filled. The steps
`Kernel.create`, `Kernel.spawn` and `Kernel.bootRoot` of the objects component
are not composed with an installation, which would charge the entry a second
time; each transaction projects to exactly one of them with the number of the
entries that it fills, which statements of the alignment of this component
state. The transitions of the layer are these four and every other transition
of the composed layer of the capabilities component: the transactions of its
nine write entries, the release of an endpoint or a notification in a step of
the destruction of its owner, the reap of a process whose table is empty, and
the steps of the counted items other than the capability slots.

The transactions take what the checks of the entries have fixed: the caller,
the slots, the masks, the shares, the private pages and the grants. Their
checks and the order of their errors are those of the entries above this
layer (`Krepi.Spec.Creation.Create`); an error here is one that a write entry
gives on a state or an argument that those checks exclude. The layer is not an
entry of the formal target of the component, and no code refines it here.
-/

@[expose] public section

namespace Krepi.Spec.Creation.FirstCaps

open Krepi.Spec.Objects (ObjectRef ObjectTable ObjectError Kernel SimpleKind Limits SplitItem
  WriteSet Capacities Storage)
open Krepi.Spec.Capabilities (Entry Composed CapabilityError kindRights)

/-! ## The occupations -/

/-- The occupation of the lowest free slot of the ordinary range of the pool of
endpoints or of notifications for `caller`, with the ordinary charge of one
object to its item: the state and the reference of the new object
(`Endpoints`, Write; `Notifications`, Write). -/
def occupyObject (k : Kernel) (caller : ObjectRef) (kind : SimpleKind) :
    Except ObjectError (Kernel × ObjectRef) := do
  let t := k.table
  let _ ← t.resolve caller .process
  let i ← t.choose (t.number kind.pool) .ordinary
  let ck := Objects.Key.slot .process caller.slot.toNat
  let ws ← WriteSet.empty.stageAll t [ck, .slot kind.pool i.toNat, .counts kind.pool]
  let (ws, r) ← t.occupy ws (t.number kind.pool) i (.process caller)
  let ws ← ws.withRecord ck (·.charge kind.item 1 .ordinary)
  let k' ← k.commitWith ws false
  pure (k', r)

/-- The occupation of the lowest free process slot and thread slot of the
ordinary ranges for `creator`; the split of the five shares from the creator to
the child; and the ordinary charges of one child process to the creator and of
the private pages to the child: the state and the references of the child and of
its thread (`Child processes`, Write). -/
def occupyPair (k : Kernel) (creator : ObjectRef) (shares : Limits) (pages : UInt64) :
    Except ObjectError (Kernel × ObjectRef × ObjectRef) := do
  let t := k.table
  let _ ← t.resolve creator .process
  let pi ← t.choose (t.number .process) .ordinary
  let ti ← t.choose (t.number .thread) .ordinary
  let ck := Objects.Key.slot .process creator.slot.toNat
  let child := Objects.Key.slot .process pi.toNat
  let ws ← WriteSet.empty.stageAll t
    [ck, child, .counts .process, .slot .thread ti.toNat, .counts .thread]
  let (ws, p) ← t.occupy ws (t.number .process) pi (.process creator)
  let (ws, th) ← t.occupy ws (t.number .thread) ti (.process creator)
  let ws ← SplitItem.all.foldlM
    (fun ws i => ws.withRecords ck child fun a b => a.split b i (shares.get i)) ws
  let ws ← ws.withRecord ck (·.charge .childProcesses 1 .ordinary)
  let ws ← ws.withRecord child (·.charge .loadedPages pages .ordinary)
  let k' ← k.commitWith ws false
  pure (k'.changeHeld pi.toNat (·.add .loadedPages pages.toNat), p, th)

/-- The occupation of the process slot and the thread slot of the root in the
control class for the kernel domain, with the charge of the pair to the control
usage of its child processes; the starting limits of the root, with its limits
of committed VM pages and of private pages of loaded images; and the ordinary
charge of its private pages: the state, booted, and the references of the root
and of its thread (`The boot of the root`, Write). -/
def occupyRoot (k : Kernel) (committed loaded pages : UInt64) :
    Except ObjectError (Kernel × ObjectRef × ObjectRef) := do
  let t := k.table
  let pi ← t.choose (t.number .process) .control
  let ti ← t.choose (t.number .thread) .control
  let limits := t.caps.rootLimits committed loaded
  let rk := Objects.Key.slot .process pi.toNat
  let ws ← WriteSet.empty.stageAll t
    [rk, .counts .process, .slot .thread ti.toNat, .counts .thread, .kernel]
  let (ws, p) ← t.occupy ws (t.number .process) pi .kernel
  let (ws, th) ← t.occupy ws (t.number .thread) ti .kernel
  let ws ← ws.withRecord .kernel (·.charge .childProcesses 1 .control)
  let ws ← ws.withRecord rk (·.startRoot limits)
  let ws ← ws.withRecord rk (·.charge .loadedPages pages .ordinary)
  let k' ← k.commitWith ws false
  pure ({ k' with booted := true, rootStart := limits }.changeHeld pi.toNat
    (·.add .loadedPages pages.toNat), p, th)

/-! ## The four transactions -/

/-- The transaction of `create_endpoint` and of `create_notification`: the
occupation, and the installation of the first capability of the new object into
slot `slot` of the caller's table, with every right of its kind. It gives the
state, the reference of the object and the handle of the capability. -/
def createObject (c : Composed) (caller : ObjectRef) (kind : SimpleKind) (slot : UInt64) :
    Except CapabilityError (Composed × ObjectRef × UInt64) := do
  let (k, r) ← (occupyObject c.kernel caller kind).mapError .ofObject
  let c1 := { c with kernel := k }
  let (s, h) ← c1.state.install caller slot kind.kind r (UInt64.ofNat (kindRights kind.kind)) 0
  pure (c1.after s, r, h)

/-- What a commit takes from its staging: the slots of the creator's table for
the first capabilities of the child and of its thread, the masks of the fixed
slots, the shares, the private pages of the image and the grants. -/
structure Spawn where
  processSlot : UInt64
  threadSlot : UInt64
  processMask : UInt64
  threadMask : UInt64
  shares : Limits
  pages : UInt64
  grants : List Grant
  deriving DecidableEq, Repr, Inhabited

/-- What the transaction of a commit gives: the references of the child and of
its thread, and the handles of the two new capabilities of the creator's
table. -/
structure Spawned where
  child : ObjectRef
  thread : ObjectRef
  process : UInt64
  threadHandle : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- The initial capabilities of the child, in the order in which the commit
makes them: the fixed slots whose mask is not 0, the slot of the process first,
from the handles of the two new capabilities of the creator's table, and then
the grants in the order in which they were staged (`Initial capabilities`). -/
def Spawn.initial (a : Spawn) (process thread : UInt64) : List Grant :=
  [⟨process, a.processMask, PROCESS_SLOT⟩, ⟨thread, a.threadMask, THREAD_SLOT⟩].filter
    (·.rights != 0) ++ a.grants

/-- One initial capability of `child`: the reservation of a copy of the source in
the table of `creator` with the rights of the grant, and its commit
(`Initial capabilities`). -/
def give (s : Capabilities.State) (creator child : ObjectRef) (g : Grant) :
    Except CapabilityError Capabilities.State := do
  let (s1, r) ← s.reserve creator g.source g.rights .copy child g.slot
  let (s2, _) ← s1.commit r
  pure s2

/-- The transaction of `spawn_commit`: the occupation; the installation of the
first capabilities of the child and of its thread into the two slots of the
creator's table, each with every right of its kind; and the initial
capabilities of the child. -/
def spawnCommit (c : Composed) (creator : ObjectRef) (a : Spawn) :
    Except CapabilityError (Composed × Spawned) := do
  let (k, child, thread) ← (occupyPair c.kernel creator a.shares a.pages).mapError .ofObject
  let c1 := { c with kernel := k }
  let (s1, hp) ← c1.state.install creator a.processSlot .process child
    (UInt64.ofNat (kindRights .process)) 0
  let (s2, ht) ← s1.install creator a.threadSlot .thread thread
    (UInt64.ofNat (kindRights .thread)) 0
  let s3 ← (a.initial hp ht).foldlM (fun s g => give s creator child g) s2
  pure (c1.after s3, ⟨child, thread, hp, ht⟩)

/-- The transaction of the boot of the root: the occupation, and the
installation of the root's capabilities to itself and to its thread into its
fixed slots, each with every right of its kind. It gives the state and the
references of the root and of its thread. -/
def bootRoot (c : Composed) (committed loaded pages : UInt64) :
    Except CapabilityError (Composed × ObjectRef × ObjectRef) := do
  let (k, root, thread) ← (occupyRoot c.kernel committed loaded pages).mapError .ofObject
  let c1 := { c with kernel := k }
  let (s1, _) ← c1.state.install root PROCESS_SLOT .process root
    (UInt64.ofNat (kindRights .process)) 0
  let (s2, _) ← s1.install root THREAD_SLOT .thread thread
    (UInt64.ofNat (kindRights .thread)) 0
  pure (c1.after s2, root, thread)

/-! ## The transitions and the reachable states -/

/-- The five kinds of transitions of the layer: the four transactions, and the
other transitions of the composed layer of the capabilities component. -/
inductive Transition where
  | bootRoot
  | createEndpoint
  | createNotification
  | spawnCommit
  | other
  deriving DecidableEq, Repr, Inhabited

/-- A transition with its arguments. -/
inductive Action where
  | bootRoot (committed loaded pages : UInt64)
  | createEndpoint (caller : ObjectRef) (slot : UInt64)
  | createNotification (caller : ObjectRef) (slot : UInt64)
  | spawnCommit (creator : ObjectRef) (a : Spawn)
  | other (a : Capabilities.Action)
  deriving DecidableEq, Repr

/-- The kind of a transition. -/
def Action.transition : Action → Transition
  | .bootRoot .. => .bootRoot
  | .createEndpoint .. => .createEndpoint
  | .createNotification .. => .createNotification
  | .spawnCommit .. => .spawnCommit
  | .other _ => .other

/-- Whether a transition of the composed layer of the capabilities component is
one that this layer replaces: the boot of the root, a creation or a spawn as a
step of the objects component alone. -/
def creates : Capabilities.Action → Bool
  | .kernel (.bootRoot ..) | .kernel (.create ..) | .kernel (.spawn ..) => true
  | _ => false

/-- A transition of the state, none when it is not enabled: the boot of the root
once, before every other transition; the creations after it; and the other
transitions as the composed layer of the capabilities component enables
them. -/
def apply (c : Composed) : Action → Option (Except CapabilityError Composed)
  | .bootRoot m l p => if c.kernel.booted then none else some ((bootRoot c m l p).map (·.1))
  | .createEndpoint r i =>
    if c.kernel.booted then some ((createObject c r .endpoint i).map (·.1)) else none
  | .createNotification r i =>
    if c.kernel.booted then some ((createObject c r .notification i).map (·.1)) else none
  | .spawnCommit r a => if c.kernel.booted then some ((spawnCommit c r a).map (·.1)) else none
  | .other a => if creates a then none else c.apply a

/-- A successful transition of the kind `tr` from `c` to `c'`, with any
arguments. -/
def StepBy (tr : Transition) (c c' : Composed) : Prop :=
  ∃ a : Action, a.transition = tr ∧ apply c a = some (.ok c')

/-- The reachable states: the state after a successful `ObjectTable::new` and a
successful `Tables::new`, for any capacities, first pool number and storage, and
every state that a successful transition reaches from a reachable one. -/
inductive Reachable : Composed → Prop
  | init {caps : Capacities} {first : UInt64} {st : Storage} {t : ObjectTable} {n : Nat}
      {tables : List (List Entry)} :
      ObjectTable.new caps first st = .ok t → Capabilities.Tables.new caps n = .ok tables →
      Reachable (Composed.init t tables)
  | step {c c' : Composed} {tr : Transition} : Reachable c → StepBy tr c c' → Reachable c'

end Krepi.Spec.Creation.FirstCaps

/-! ## Witnesses

Theorems that witness that the transitions of the layer are not vacuous, on one
sequence of states: that after `ObjectTable::new` and `Tables::new` for the
record `processes=2 threads=2 endpoints=1 notifications=1 device_grants=1
capability_slots=5 vm_regions=1 reserved_processes=1 reserved_threads=1`, one
table pool of 1 page and one CPU, with the first pool number 1; the boot of the
root R in process slot 1 with the limits 8 and 4 and 2 private pages; an
endpoint E of R into R[4]; the commit of a child P, in process slot 0, into R[2]
and R[3], with the masks 31 and 15, no share but 1 private page, which it takes,
and a grant of SEND on E into P[2]; the close of P[1] by P; and the two calls
of the revocation of R[4] by R. After each step the ordinary usage of the
capability slots of each process is the number of the filled entries of its
table. Every expected value is a literal worked out from the contracts. -/

namespace Krepi.Spec.Creation.FirstCapsWitnesses

open Krepi.Spec.Creation
open Krepi.Spec.Creation.FirstCaps
open Krepi.Spec.Objects (ObjectRef ObjectTable Capacities)
open Krepi.Spec.Capabilities (Composed Entry CapabilityError)

/-- Equality of two `Except` values, decided by their constructors and
payloads; Lean core has no such instance. -/
local instance instDecidableEqExcept {ε α : Type} [DecidableEq ε] [DecidableEq α] :
    DecidableEq (Except ε α)
  | .ok a, .ok b => if h : a = b then isTrue (h ▸ rfl) else isFalse fun e => h (Except.ok.inj e)
  | .error a, .error b =>
    if h : a = b then isTrue (h ▸ rfl) else isFalse fun e => h (Except.error.inj e)
  | .ok _, .error _ => isFalse nofun
  | .error _, .ok _ => isFalse nofun

/-- The capacities of the witnesses. -/
def CAPS : Capacities := ⟨⟨2, 2, 1, 1, 1, 5, 1, 1, 1, 0, 0, 0⟩, 1, 1⟩

/-- The table that `ObjectTable::new` builds, or the default table if it
refused. -/
def table0 : ObjectTable :=
  match ObjectTable.new CAPS 1 ⟨2, 2, 1, 1, 1⟩ with
  | .ok t => t
  | .error _ => default

/-- The tables that `Tables::new` builds, 2 tables of 5 entries. -/
def tables0 : List (List Entry) :=
  match Capabilities.Tables.new CAPS 10 with
  | .ok t => t
  | .error _ => []

/-- The state after a transition that succeeds, or the state before it. -/
def after (c : Composed) (a : Action) : Composed :=
  match apply c a with
  | some (.ok c') => c'
  | _ => c

/-- The processes of R and P. -/
def R : ObjectRef := ⟨1, 1, 1⟩
@[inherit_doc R] def P : ObjectRef := ⟨1, 0, 1⟩

/-- The steps of the sequence; the handles are `4@1` and `1@1`. -/
def BOOT : Action := .bootRoot 8 4 2
@[inherit_doc BOOT] def CREATE : Action := .createEndpoint R 4
@[inherit_doc BOOT] def SPAWN : Action :=
  .spawnCommit R ⟨2, 3, 31, 15, ⟨0, 0, 0, 0, 1⟩, 1, [⟨65540, 1, 2⟩]⟩
@[inherit_doc BOOT] def CLOSE : Action := .other (.close P 65537)
@[inherit_doc BOOT] def REVOKE : Action := .other (.revoke R 65540)

/-- The states of the sequence. -/
def s0 : Composed := Composed.init table0 tables0
@[inherit_doc s0] def s1 : Composed := after s0 BOOT
@[inherit_doc s0] def s2 : Composed := after s1 CREATE
@[inherit_doc s0] def s3 : Composed := after s2 SPAWN
@[inherit_doc s0] def s4 : Composed := after s3 CLOSE
@[inherit_doc s0] def s5 : Composed := after s4 REVOKE
@[inherit_doc s0] def s6 : Composed := after s5 REVOKE

/-- The ordinary usage of the capability slots of the record of process slot `p`,
its abstract count and the filled entries of its table. -/
def slotsOf (c : Composed) (p : Nat) : Option (UInt64 × Nat × Nat) :=
  (c.kernel.table.slot? .process p).map fun sl =>
    ((sl.record.get .capabilitySlots).ordinary, (c.kernel.heldAt p).capabilitySlots,
      c.state.filledIn p)

/-- After every step each capability slot that a process uses is a filled entry
of its table: R has 2 after its boot, 3 with E and 5 with the child, and P 3
from its commit, 2 after its close and 1 after the revocation. -/
theorem slotsExact :
    slotsOf s1 1 = some (2, 2, 2) ∧ slotsOf s2 1 = some (3, 3, 3) ∧
      slotsOf s3 1 = some (5, 5, 5) ∧ slotsOf s3 0 = some (3, 3, 3) ∧
      slotsOf s4 0 = some (2, 2, 2) ∧ slotsOf s5 0 = some (2, 2, 2) ∧
      slotsOf s6 0 = some (1, 1, 1) ∧ slotsOf s6 1 = some (5, 5, 5) := by
  decide +kernel

/-- Each creation changes the object table, the audit counters and the abstract
counts as one step of the composed layer of the objects component does, with the
number of the entries that it fills in the new process, 2 for the root and 3
for the child. -/
theorem createsProject :
    s0.kernel.apply (.bootRoot 8 4 2 2 false) = some (.ok s1.kernel) ∧
      s1.kernel.apply (.create R .endpoint .ordinary false) = some (.ok s2.kernel) ∧
      s2.kernel.apply (.spawn R ⟨0, 0, 0, 0, 1⟩ 1 3 false) = some (.ok s3.kernel) := by
  decide +kernel

/-- A fixed slot whose mask is 0 stays empty and charges nothing: a child with the
masks 0 and 1 starts with its capability to its thread alone. -/
theorem maskZeroEmpty :
    slotsOf (after s2 (.spawnCommit R ⟨2, 3, 0, 1, ⟨0, 0, 0, 0, 0⟩, 0, []⟩)) 0 =
      some (1, 1, 1) := by
  decide +kernel

/-- The boot of the root is enabled once and the creations after it, and a
creation as a step of the objects component alone never; a creation into a
filled slot fails with the error of the installation, and one without a free
slot of its pool with that of the choice. -/
theorem creationsRefused :
    apply s1 BOOT = none ∧ apply s0 CREATE = none ∧
      apply s1 (.other (.kernel (.create R .endpoint .ordinary false))) = none ∧
      apply s1 (.createNotification R 0) = some (.error .slotOccupied) ∧
      apply s2 (.createEndpoint R 2) = some (.error (.object .poolExhausted)) := by
  decide +kernel

/-- The state after the revocation is reachable: each state of the sequence is
that of a successful transition from the one before. -/
theorem reachableRevoked : Reachable s6 :=
  have ht : ObjectTable.new CAPS 1 ⟨2, 2, 1, 1, 1⟩ = .ok table0 := by decide +kernel
  have hc : Capabilities.Tables.new CAPS 10 = .ok tables0 := by decide +kernel
  have h1 : apply s0 BOOT = some (.ok s1) := by decide +kernel
  have h2 : apply s1 CREATE = some (.ok s2) := by decide +kernel
  have h3 : apply s2 SPAWN = some (.ok s3) := by decide +kernel
  have h4 : apply s3 CLOSE = some (.ok s4) := by decide +kernel
  have h5 : apply s4 REVOKE = some (.ok s5) := by decide +kernel
  have h6 : apply s5 REVOKE = some (.ok s6) := by decide +kernel
  .step (.step (.step (.step (.step (.step (.init ht hc) ⟨_, rfl, h1⟩) ⟨_, rfl, h2⟩)
    ⟨_, rfl, h3⟩) ⟨_, rfl, h4⟩) ⟨_, rfl, h5⟩) ⟨_, rfl, h6⟩

end Krepi.Spec.Creation.FirstCapsWitnesses
