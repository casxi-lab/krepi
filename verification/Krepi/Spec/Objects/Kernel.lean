module

public import Krepi.Spec.Objects.Tokens

/-!
# Objects: the composed layer

The entries of the kernel that `Metadata quotas` names, Conservation
(`docs/domains/objects-capabilities/objects/contract.md`): `ObjectTable::new`,
the boot of the root and the operations that compose the entries of this
component. This module states their effect on the object table, the quota
records and the audit counters, so that the conservation of usages and
limits can be stated on the states that they reach, without a premise.
Each transition is one write set: its checks with `resolve`, `choose` and
`check`, then `stage` of its keys, the write entries on the copies, and
`commit`; an error of any of them gives the error, the buffer discarded and
the state as it was.

- `bootRoot`, the boot of the root (`Metadata quotas`, The root; the boot of
  the root of the creation component): the root's process and thread, a
  control allocation of the kernel domain, charged to the control usage of
  its child processes; `start_root` of the limits that `root_limits` gives;
  and the charges of the root's private pages and of its initial
  capabilities to the root.
- `create`, the creation of an endpoint or a notification: the object owned
  by the caller, charged to the caller's item and, for its capability, to
  the caller's capability slots.
- `spawn`, the creation of a process and its thread: the pair owned by the
  creator, one child process and two capability slots charged to the
  creator, the five shares split from the creator to the child, and the
  child's private pages and initial capabilities charged to the child.
- `releaseObject`, the release of an endpoint or a notification with the
  credit of its owner: when its last capability is deleted, with the credit
  of the capability slot of the deleted capability to the process of its
  table, or in a step of the destruction of its owner.
- `reap`, the reap of a dead process: `merge` of its limits into its owner,
  the release of its process and of its thread, and the credit of one child
  process to the owner.
- `count`, a step that changes only an item that another component counts:
  the filling and the deletion of a capability entry, the commitment and the
  return of VM pages, and the charge and the return of private pages of
  loaded images.

The three items that other components count, capability slots, committed VM
pages and private pages of loaded images, are represented by an abstract
count for each slot of the process pool (`Held`), which a transition
changes in the step that charges or credits the item. On these items the
first two statements of Conservation hold for the abstract counts by
construction; that the counts are what the capabilities and VM components
count, the creation component charging the private pages, is what the
specifications of the composing components, when they are written, are to
align with these transitions: the projection of each of their transactions
on the state of this component is a finite sequence of these transitions,
none for a transaction that changes no item of this component, from the
projection of the state before the transaction to that of the state after
its write-back. The page-table pages are the starting state of each process
record, which `occupy` writes, and no transition charges them.

The layer states only the shape of these write sets on the state of this
component. Rights, the states of the lifetime of a process, waits, address
spaces, ASIDs, tables and frames are not modelled; the decisions of the
composing components enter as arguments: the caller, the class, the shares,
the pages, the thread of a process, the holder of a deleted capability. The
order of the errors of a transition is the order of its checks as written
here, and a write entry on the copies may refuse after them, where a
composing component checks first; the composing components fix the orders
of their own operations. The layer admits steps that the composing
components never make, such as the reap of the root or a reap with the
thread of another process of the same owner, so once the alignment holds
its reachable states include those that the kernel reaches. The transitions
are not entries of the formal target of the component, and no code refines
them here.

The state holds the object table, the audit counters of the executing CPU,
the abstract counts, whether the root has booted, and the root's starting
limits, 0 until the boot of the root. The boot of the root is enabled once,
before every other transition, and the others only after it
(`Kernel.apply`). A state is reachable when a successful `ObjectTable::new`
builds its table and a sequence of enabled transitions with any arguments
reaches it from there (`Kernel.Reachable`). A transition that fails changes
nothing, so it adds no state.
-/

@[expose] public section

namespace Krepi.Spec.Objects

/-! ## The state of the composed layer -/

/-- The kinds that `create` and `releaseObject` take: endpoints and
notifications. -/
inductive SimpleKind where
  | endpoint
  | notification
  deriving DecidableEq, Repr, Inhabited

/-- The kind of a simple kind. -/
def SimpleKind.kind : SimpleKind → Kind
  | .endpoint => .endpoint
  | .notification => .notification

/-- The pool of a simple kind. -/
def SimpleKind.pool : SimpleKind → Pool
  | .endpoint => .endpoint
  | .notification => .notification

/-- The quota item that counts a simple kind. -/
def SimpleKind.item : SimpleKind → Item
  | .endpoint => .endpoints
  | .notification => .notifications

/-- The three items that other components count: capability slots, which the
capabilities component counts, and committed VM pages and private pages of
loaded images, which the VM component counts, the creation component
charging the private pages. -/
inductive CountedItem where
  | capabilitySlots
  | committedPages
  | loadedPages
  deriving DecidableEq, Repr, Inhabited

/-- The quota item of a counted item. -/
def CountedItem.item : CountedItem → Item
  | .capabilitySlots => .capabilitySlots
  | .committedPages => .committedPages
  | .loadedPages => .loadedPages

/-- The abstract counts of the three counted items of one process: the
filled entries of its capability table, its committed VM pages and its
private pages of loaded images. -/
structure Held where
  capabilitySlots : Nat
  committedPages : Nat
  loadedPages : Nat
  deriving DecidableEq, Repr, Inhabited

/-- The counts of 0. -/
def Held.zero : Held := ⟨0, 0, 0⟩

/-- The count of a counted item. -/
def Held.get (h : Held) : CountedItem → Nat
  | .capabilitySlots => h.capabilitySlots
  | .committedPages => h.committedPages
  | .loadedPages => h.loadedPages

/-- The counts with `n` added to the count of item `i`. -/
def Held.add (h : Held) (i : CountedItem) (n : Nat) : Held :=
  match i with
  | .capabilitySlots => { h with capabilitySlots := h.capabilitySlots + n }
  | .committedPages => { h with committedPages := h.committedPages + n }
  | .loadedPages => { h with loadedPages := h.loadedPages + n }

/-- The counts with `n` taken from the count of item `i`. -/
def Held.sub (h : Held) (i : CountedItem) (n : Nat) : Held :=
  match i with
  | .capabilitySlots => { h with capabilitySlots := h.capabilitySlots - n }
  | .committedPages => { h with committedPages := h.committedPages - n }
  | .loadedPages => { h with loadedPages := h.loadedPages - n }

/-- The state of the composed layer: the object table; the audit counters of
the executing CPU; the abstract counts of the counted items, one for each
slot of the process pool; whether the root has booted; and the root's
starting limits, 0 until the boot of the root. -/
structure Kernel where
  table : ObjectTable
  audit : Audit
  held : List Held
  booted : Bool
  rootStart : Limits
  deriving DecidableEq, Repr, Inhabited

/-- The state after `ObjectTable::new`: the table, the audit counters and the
abstract counts at 0, and the root not booted. -/
def Kernel.init (t : ObjectTable) : Kernel :=
  ⟨t, Audit.zero, List.replicate (t.capacity .process) Held.zero, false, Limits.zero⟩

/-- The abstract counts of slot `i` of the process pool. -/
def Kernel.heldAt (s : Kernel) (i : Nat) : Held := s.held.getD i Held.zero

/-- The state with the abstract counts of slot `i` of the process pool
changed by `f`. -/
def Kernel.changeHeld (s : Kernel) (i : Nat) (f : Held → Held) : Kernel :=
  { s with held := s.held.set i (f (s.heldAt i)) }

/-- The key of the quota record of an owner: the record of the kernel
domain, or the process slot of a live process (`resolve`). -/
def ObjectTable.recordKey (t : ObjectTable) : Owner → Except ObjectError Key
  | .kernel => .ok .kernel
  | .process r => do
    let _ ← t.resolve r .process
    pure (.slot .process r.slot.toNat)

/-- The end of a transition: `commit` of the buffer, with the table and the
audit counters of the state. -/
def Kernel.commitWith (s : Kernel) (ws : WriteSet) (armed : Bool) : Except ObjectError Kernel := do
  let (t, a) ← ws.commit s.table s.audit armed
  pure { s with table := t, audit := a }

/-! ## The transitions -/

/-- The boot of the root, with the root's limits of committed VM pages and of
private pages of loaded images from the VM and loading part of the record,
its private pages and the number of its initial capabilities: in one write
set, `occupy` of the root's process and thread slots in the control class,
owned by the kernel domain; `charge` of the pair to the control usage of the
kernel domain's child processes; `start_root` of the limits that
`root_limits` gives; and the ordinary charges of the private pages and of
the capability slots of the initial capabilities to the root. -/
def Kernel.bootRoot (s : Kernel) (committed loaded pages caps : UInt64) (armed : Bool) :
    Except ObjectError Kernel := do
  let t := s.table
  let pi ← t.choose (t.number .process) .control
  let ti ← t.choose (t.number .thread) .control
  let limits := t.caps.rootLimits committed loaded
  let rk := Key.slot .process pi.toNat
  let ws ← WriteSet.empty.stageAll t
    [rk, .counts .process, .slot .thread ti.toNat, .counts .thread, .kernel]
  let (ws, _) ← t.occupy ws (t.number .process) pi .kernel
  let (ws, _) ← t.occupy ws (t.number .thread) ti .kernel
  let ws ← ws.withRecord .kernel (·.charge .childProcesses 1 .control)
  let ws ← ws.withRecord rk (·.startRoot limits)
  let ws ← ws.withRecord rk (·.charge .loadedPages pages .ordinary)
  let ws ← ws.withRecord rk (·.charge .capabilitySlots caps .ordinary)
  let s' ← s.commitWith ws armed
  pure (({ s' with booted := true, rootStart := limits }.changeHeld pi.toNat
    (·.add .capabilitySlots caps.toNat)).changeHeld pi.toNat (·.add .loadedPages pages.toNat))

/-- The creation of an endpoint or a notification by the process `caller` in
the class `cls`: the caller live; for the ordinary class, `check` of one
object of the item; `check` of one capability slot; `choose`; then, in one
write set, `occupy` of the slot owned by the caller and the charges of the
object to its item and of the capability to the caller's capability slots,
ordinary. -/
def Kernel.create (s : Kernel) (caller : ObjectRef) (k : SimpleKind) (cls : AllocClass)
    (armed : Bool) : Except ObjectError Kernel := do
  let t := s.table
  let cs ← t.resolve caller .process
  if cls = .ordinary then cs.record.check k.item 1
  cs.record.check .capabilitySlots 1
  let i ← t.choose (t.number k.pool) cls
  let ck := Key.slot .process caller.slot.toNat
  let ws ← WriteSet.empty.stageAll t [ck, .slot k.pool i.toNat, .counts k.pool]
  let (ws, _) ← t.occupy ws (t.number k.pool) i (.process caller)
  let ws ← ws.withRecord ck (·.charge k.item 1 cls)
  let ws ← ws.withRecord ck (·.charge .capabilitySlots 1 .ordinary)
  let s' ← s.commitWith ws armed
  pure (s'.changeHeld caller.slot.toNat (·.add .capabilitySlots 1))

/-- The check of a share of the creator's record: the share, with one more
for child processes, within the limit less the ordinary usage; a share of
child processes of $2^{64} - 1$, whose sum does not fit 64 bits, exceeds
every limit. -/
def QuotaRecord.checkShare (r : QuotaRecord) (shares : Limits) (i : SplitItem) :
    Except ObjectError Unit :=
  let n := (shares.get i).toNat + (if i = .childProcesses then 1 else 0)
  if n < 2 ^ 64 then r.check i.item (UInt64.ofNat n) else .error .quotaExceeded

/-- The creation of a process and its thread by the process `creator`, with
the five shares, the child's private pages and the number of its initial
capabilities: the creator live; `check` of the five shares, the share of
child processes with one more, and of two capability slots; `choose` of a
process and a thread slot in the ordinary class; then, in one write set,
`occupy` of both slots owned by the creator, the charges of one child
process and two capability slots to the creator, `split` of the five shares
from the creator to the child, and the charges of the private pages and of
the capability slots of the initial capabilities to the child, all
ordinary. -/
def Kernel.spawn (s : Kernel) (creator : ObjectRef) (shares : Limits) (pages caps : UInt64)
    (armed : Bool) : Except ObjectError Kernel := do
  let t := s.table
  let cs ← t.resolve creator .process
  SplitItem.all.forM (cs.record.checkShare shares)
  cs.record.check .capabilitySlots 2
  let pi ← t.choose (t.number .process) .ordinary
  let ti ← t.choose (t.number .thread) .ordinary
  let ck := Key.slot .process creator.slot.toNat
  let child := Key.slot .process pi.toNat
  let ws ← WriteSet.empty.stageAll t
    [ck, child, .counts .process, .slot .thread ti.toNat, .counts .thread]
  let (ws, _) ← t.occupy ws (t.number .process) pi (.process creator)
  let (ws, _) ← t.occupy ws (t.number .thread) ti (.process creator)
  let ws ← ws.withRecord ck (·.charge .childProcesses 1 .ordinary)
  let ws ← ws.withRecord ck (·.charge .capabilitySlots 2 .ordinary)
  let ws ← SplitItem.all.foldlM
    (fun ws i => ws.withRecords ck child fun p c => p.split c i (shares.get i)) ws
  let ws ← ws.withRecord child (·.charge .loadedPages pages .ordinary)
  let ws ← ws.withRecord child (·.charge .capabilitySlots caps .ordinary)
  let s' ← s.commitWith ws armed
  pure (((s'.changeHeld creator.slot.toNat (·.add .capabilitySlots 2)).changeHeld pi.toNat
    (·.add .capabilitySlots caps.toNat)).changeHeld pi.toNat (·.add .loadedPages pages.toNat))

/-- The release of the endpoint or notification `r` with the credit of its
owner in the class `cls`, and, when its last capability is deleted, the
credit of the capability slot of that capability to the process `holder` of
its table: the reference live, its owner live, the holder live; then, in one
write set, `release` of the slot, `credit` of one object to the owner's
item and of one capability slot to the holder, ordinary. -/
def Kernel.releaseObject (s : Kernel) (r : ObjectRef) (k : SimpleKind) (cls : AllocClass)
    (holder : Option ObjectRef) (armed : Bool) : Except ObjectError Kernel := do
  let t := s.table
  let slot ← t.resolve r k.kind
  let owner ← match slot.owner? with
    | some o => pure o
    | none => throw .staleReference
  let ok ← t.recordKey owner
  let hk ← match holder with
    | none => pure none
    | some h => do
      let _ ← t.resolve h .process
      pure (some (Key.slot .process h.slot.toNat))
  let ws ← WriteSet.empty.stageAll t
    ([.slot k.pool r.slot.toNat, .counts k.pool, ok] ++ hk.toList)
  let ws ← t.release ws r k.kind
  let ws ← ws.withRecord ok (·.credit k.item 1 cls)
  let ws ← match hk with
    | none => pure ws
    | some h => ws.withRecord h (·.credit .capabilitySlots 1 .ordinary)
  let s' ← s.commitWith ws armed
  pure (match holder with
    | none => s'
    | some h => s'.changeHeld h.slot.toNat (·.sub .capabilitySlots 1))

/-- The reap of the process `target` with its thread `thread`, the credit to
its owner in the class `cls`: both live, the thread owned by the owner of the
process (`InvalidState` otherwise), the owner live; then, in one write set,
`merge` of the target's limits into its owner's record, before `release`
clears the target's record; `release` of the process slot and of the thread
slot; and `credit` of one child process to the owner. -/
def Kernel.reap (s : Kernel) (target thread : ObjectRef) (cls : AllocClass) (armed : Bool) :
    Except ObjectError Kernel := do
  let t := s.table
  let ps ← t.resolve target .process
  let ts ← t.resolve thread .thread
  let owner ← match ps.owner? with
    | some o => pure o
    | none => throw .staleReference
  if ts.owner? ≠ some owner then throw .invalidState
  let ok ← t.recordKey owner
  let tk := Key.slot .process target.slot.toNat
  let ws ← WriteSet.empty.stageAll t
    [tk, .counts .process, .slot .thread thread.slot.toNat, .counts .thread, ok]
  let ws ← ws.withRecords ok tk QuotaRecord.merge
  let ws ← t.release ws target .process
  let ws ← t.release ws thread .thread
  let ws ← ws.withRecord ok (·.credit .childProcesses 1 cls)
  s.commitWith ws armed

/-- The direction of a change of a counted item: a charge or a credit. -/
inductive Direction where
  | charge
  | credit
  deriving DecidableEq, Repr, Inhabited

/-- A step that changes only a counted item of the live process `d` by `n`,
ordinary: one write set of its record, the `charge` or the `credit`. -/
def Kernel.count (s : Kernel) (d : ObjectRef) (i : CountedItem) (n : UInt64) (dir : Direction)
    (armed : Bool) : Except ObjectError Kernel := do
  let t := s.table
  let _ ← t.resolve d .process
  let k := Key.slot .process d.slot.toNat
  let ws ← WriteSet.empty.stageAll t [k]
  let ws ← ws.withRecord k fun r =>
    match dir with
    | .charge => r.charge i.item n .ordinary
    | .credit => r.credit i.item n .ordinary
  let s' ← s.commitWith ws armed
  pure (match dir with
    | .charge => s'.changeHeld d.slot.toNat (·.add i n.toNat)
    | .credit => s'.changeHeld d.slot.toNat (·.sub i n.toNat))

/-! ## Reachable states -/

/-- A transition of the composed layer with its arguments. -/
inductive Action where
  | bootRoot (committed loaded pages caps : UInt64) (armed : Bool)
  | create (caller : ObjectRef) (k : SimpleKind) (cls : AllocClass) (armed : Bool)
  | spawn (creator : ObjectRef) (shares : Limits) (pages caps : UInt64) (armed : Bool)
  | releaseObject (r : ObjectRef) (k : SimpleKind) (cls : AllocClass)
      (holder : Option ObjectRef) (armed : Bool)
  | reap (target thread : ObjectRef) (cls : AllocClass) (armed : Bool)
  | count (d : ObjectRef) (i : CountedItem) (n : UInt64) (dir : Direction) (armed : Bool)
  deriving DecidableEq, Repr

/-- A transition of the state, none when it is not enabled: the boot of the
root once, before every other transition, and the others after it. -/
def Kernel.apply (s : Kernel) : Action → Option (Except ObjectError Kernel)
  | .bootRoot c l p n a => if s.booted then none else some (s.bootRoot c l p n a)
  | .create r k c a => if s.booted then some (s.create r k c a) else none
  | .spawn r sh p n a => if s.booted then some (s.spawn r sh p n a) else none
  | .releaseObject r k c h a => if s.booted then some (s.releaseObject r k c h a) else none
  | .reap r th c a => if s.booted then some (s.reap r th c a) else none
  | .count d i n dir a => if s.booted then some (s.count d i n dir a) else none

/-- A successful transition from `s` to `s'`, with any arguments. -/
def Kernel.Step (s s' : Kernel) : Prop := ∃ a, s.apply a = some (.ok s')

/-- The reachable states: the state after a successful `ObjectTable::new`,
for any capacities, first pool number and storage, and every state that a
successful transition reaches from a reachable one. -/
inductive Kernel.Reachable : Kernel → Prop
  | init {c : Capacities} {first : UInt64} {st : Storage} {t : ObjectTable} :
      ObjectTable.new c first st = .ok t → Kernel.Reachable (Kernel.init t)
  | step {s s' : Kernel} : Kernel.Reachable s → Kernel.Step s s' → Kernel.Reachable s'

end Krepi.Spec.Objects

/-! ## Witnesses

Theorems that witness that the transitions of the composed layer are not
vacuous: for each, a state on which it succeeds, with the fields that it
changes, and states on which it fails. The table is that of a record with
`processes=2 threads=2 endpoints=1 notifications=1 device_grants=1
capability_slots=8 vm_regions=1 reserved_processes=1 reserved_threads=1`,
one table pool of 32 pages and one CPU, built with the first pool number 1,
so that the pools have the numbers 1 to 6 in the order of `Pool`. The states
`s0` to `s7` are the states after `ObjectTable::new` and after each step of
one sequence: the boot of the root with the limits 8 and 4, 2 private pages
and 2 initial capabilities; the creation of an endpoint by the root; the
creation of a child with the shares 0, 0, 0, 2 and 1, one private page and
one initial capability; the release of the endpoint at the deletion of its
last capability, held by the root; the credits of the child's private page
and capability slot; and the reap of the child. Every expected value is a
literal worked out from the contract, never computed by the specification.
Each witness is proved by `decide +kernel`; `reachableReaped` shows that the
last state is reachable. -/

namespace Krepi.Spec.Objects.KernelWitnesses

open Krepi.Spec.Objects

/-- Equality of two `Except` values, decided by their constructors and
payloads; Lean core has no such instance. -/
local instance instDecidableEqExcept {ε α : Type} [DecidableEq ε] [DecidableEq α] :
    DecidableEq (Except ε α)
  | .ok a, .ok b => if h : a = b then isTrue (h ▸ rfl) else isFalse fun e => h (Except.ok.inj e)
  | .error a, .error b =>
    if h : a = b then isTrue (h ▸ rfl) else isFalse fun e => h (Except.error.inj e)
  | .ok _, .error _ => isFalse nofun
  | .error _, .ok _ => isFalse nofun

/-- The object part of the record of the witnesses. -/
def RECORD : Record := ⟨2, 2, 1, 1, 1, 8, 1, 1, 1, 0, 0, 0⟩

/-- The capacities of `RECORD`, with one table pool of 32 pages and one CPU. -/
def CAPS : Capacities := ⟨RECORD, 32, 1⟩

/-- The table that `ObjectTable::new` builds for `CAPS` with the first pool
number 1, or the default table if it refused. -/
def table0 : ObjectTable :=
  match ObjectTable.new CAPS 1 ⟨2, 2, 1, 1, 1⟩ with
  | .ok t => t
  | .error _ => default

/-- The state after a transition that succeeds, or the state before it. -/
def after (s : Kernel) (a : Action) : Kernel :=
  match s.apply a with
  | some (.ok s') => s'
  | _ => s

/-- Whether a transition succeeds with a state that satisfies `p`. -/
def okHolds (r : Option (Except ObjectError Kernel)) (p : Kernel → Bool) : Bool :=
  match r with
  | some (.ok s) => p s
  | _ => false

/-- The error of a transition that fails, none for one that succeeds or is not
enabled. -/
def errorOf (r : Option (Except ObjectError Kernel)) : Option ObjectError :=
  match r with
  | some (.error e) => some e
  | _ => none

/-- The root's process, in slot 1 of the process pool, the reserved tail. -/
def ROOT : ObjectRef := ⟨1, 1, 1⟩

/-- The child's process, in slot 0 of the process pool. -/
def CHILD : ObjectRef := ⟨1, 0, 1⟩

/-- The child's thread, in slot 0 of the thread pool. -/
def CHILD_THREAD : ObjectRef := ⟨2, 0, 1⟩

/-- The root's endpoint, in slot 0 of the endpoint pool. -/
def ENDPOINT : ObjectRef := ⟨3, 0, 1⟩

/-- The boot of the root of the sequence. -/
def BOOT : Action := .bootRoot 8 4 2 2 false

/-- The creation of the endpoint by the root. -/
def CREATE : Action := .create ROOT .endpoint .ordinary false

/-- The creation of the child by the root. -/
def SPAWN : Action := .spawn ROOT ⟨0, 0, 0, 2, 1⟩ 1 1 false

/-- The release of the endpoint at the deletion of its last capability. -/
def RELEASE : Action := .releaseObject ENDPOINT .endpoint .ordinary (some ROOT) false

/-- The credit of the child's private page. -/
def CREDIT_PAGE : Action := .count CHILD .loadedPages 1 .credit false

/-- The credit of the child's capability slot. -/
def CREDIT_SLOT : Action := .count CHILD .capabilitySlots 1 .credit false

/-- The reap of the child. -/
def REAP : Action := .reap CHILD CHILD_THREAD .ordinary false

/-- The state after `ObjectTable::new`. -/
def s0 : Kernel := Kernel.init table0

/-- The state after the boot of the root. -/
def s1 : Kernel := after s0 BOOT

/-- The state after the creation of the endpoint. -/
def s2 : Kernel := after s1 CREATE

/-- The state after the creation of the child. -/
def s3 : Kernel := after s2 SPAWN

/-- The state after the release of the endpoint. -/
def s4 : Kernel := after s3 RELEASE

/-- The state after the credit of the child's private page. -/
def s5 : Kernel := after s4 CREDIT_PAGE

/-- The state after the credit of the child's capability slot. -/
def s6 : Kernel := after s5 CREDIT_SLOT

/-- The state after the reap of the child. -/
def s7 : Kernel := after s6 REAP

/-- The record of the process in slot `i` of the process pool. -/
def recordAt (s : Kernel) (i : Nat) : Option QuotaRecord :=
  (s.table.slot? .process i).map (·.record)

/-- The limit and the two usages of item `item` of the record of the process
in slot `i` of the process pool. -/
def usageAt (s : Kernel) (i : Nat) (item : Item) : Option ItemQuota :=
  (recordAt s i).map (·.get item)

/-! ### The boot of the root -/

/-- The boot of the root: the pair in the reserved tails, slot 1 of each pool;
the control usage of 1 child process of the kernel domain; the root's
starting limits 1, 1, 1, 8 and 4 with its 2 private pages and 2 capability
slots; and the abstract counts of the root. -/
theorem bootRootOk :
    okHolds (s0.apply BOOT) (fun s =>
      s.table.counts .process == ⟨1, 1, 0⟩ && s.table.counts .thread == ⟨1, 1, 0⟩ &&
        (s.table.slot? .process 1).map (·.owner?) == some (some .kernel) &&
        s.table.kernel.get .childProcesses == ⟨0, 0, 1⟩ &&
        recordAt s 1 == some ⟨⟨⟨1, 0, 0⟩, ⟨1, 0, 0⟩, ⟨1, 0, 0⟩, ⟨8, 2, 0⟩, ⟨8, 0, 0⟩, ⟨4, 2, 0⟩,
          ⟨32, 32, 0⟩⟩⟩ &&
        s.held == [⟨0, 0, 0⟩, ⟨2, 0, 2⟩] && s.booted && s.rootStart == ⟨1, 1, 1, 8, 4⟩) =
      true := by
  decide +kernel

/-- The boot of the root: 9 initial capabilities exceed the 8 capability
slots of the root, `QuotaExceeded`; and an armed fault-injection point,
`InjectedFault`. -/
theorem bootRootRejected :
    errorOf (s0.apply (.bootRoot 8 4 2 9 false)) = some .quotaExceeded ∧
      errorOf (s0.apply (.bootRoot 8 4 2 2 true)) = some .injectedFault := by
  decide +kernel

/-- The boot of the root is enabled once, before every other transition: not
again after it, and no creation before it. -/
theorem bootRootOnce : s1.apply BOOT = none ∧ s0.apply CREATE = none := by
  decide +kernel

/-! ### Creations -/

/-- The creation of an endpoint by the root: endpoint slot 0 allocated, 1
endpoint and 3 capability slots of the root, and its abstract count of 3. -/
theorem createOk :
    okHolds (s1.apply CREATE) (fun s =>
      s.table.counts .endpoint == ⟨0, 1, 0⟩ &&
        (s.table.slot? .endpoint 0).map (·.owner?) == some (some (.process ROOT)) &&
        usageAt s 1 .endpoints == some ⟨1, 1, 0⟩ &&
        usageAt s 1 .capabilitySlots == some ⟨8, 3, 0⟩ &&
        s.heldAt 1 == ⟨3, 0, 2⟩) =
      true := by
  decide +kernel

/-- The creation of an endpoint: a second ordinary one beyond the root's limit
of 1, `QuotaExceeded`; a control one with the pool full, `PoolExhausted`; a
caller of a stale generation, `StaleReference`; and a caller in the thread
pool, `WrongPool`. -/
theorem createRejected :
    errorOf (s2.apply CREATE) = some .quotaExceeded ∧
      errorOf (s2.apply (.create ROOT .endpoint .control false)) = some .poolExhausted ∧
      errorOf (s1.apply (.create ⟨1, 1, 2⟩ .endpoint .ordinary false)) = some .staleReference ∧
      errorOf (s1.apply (.create ⟨2, 1, 1⟩ .endpoint .ordinary false)) = some .wrongPool := by
  decide +kernel

/-- The creation of the child by the root: process and thread slot 0 owned by
the root, the root's child process and 5 capability slots, its limits of
pages lowered by the shares to 6 and 3, and the child's limits 2 and 1 with
its private page and capability slot, and the abstract counts of both. -/
theorem spawnOk :
    okHolds (s2.apply SPAWN) (fun s =>
      s.table.counts .process == ⟨0, 2, 0⟩ && s.table.counts .thread == ⟨0, 2, 0⟩ &&
        (s.table.slot? .process 0).map (·.owner?) == some (some (.process ROOT)) &&
        (s.table.slot? .thread 0).map (·.owner?) == some (some (.process ROOT)) &&
        recordAt s 0 == some ⟨⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨8, 1, 0⟩, ⟨2, 0, 0⟩, ⟨1, 1, 0⟩,
          ⟨32, 32, 0⟩⟩⟩ &&
        recordAt s 1 == some ⟨⟨⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 0, 0⟩, ⟨8, 5, 0⟩, ⟨6, 0, 0⟩, ⟨3, 2, 0⟩,
          ⟨32, 32, 0⟩⟩⟩ &&
        s.held == [⟨1, 0, 1⟩, ⟨5, 0, 2⟩]) =
      true := by
  decide +kernel

/-- The creation of a child: a share of child processes of 1, which with the
child itself exceeds the root's limit of 1, `QuotaExceeded`; and a creator
whose slot is free, `StaleReference`. -/
theorem spawnRejected :
    errorOf (s2.apply (.spawn ROOT ⟨1, 0, 0, 0, 0⟩ 0 0 false)) = some .quotaExceeded ∧
      errorOf (s2.apply (.spawn CHILD ⟨0, 0, 0, 0, 0⟩ 0 0 false)) = some .staleReference := by
  decide +kernel

/-! ### Releases and reaps -/

/-- The release of the endpoint at the deletion of its last capability: the
slot free at generation 2, the root's endpoint and capability slot credited,
its abstract count of 4, and one released endpoint slot counted. -/
theorem releaseObjectOk :
    okHolds (s3.apply RELEASE) (fun s =>
      s.table.counts .endpoint == ⟨1, 0, 0⟩ &&
        (s.table.slot? .endpoint 0).map (fun x => (x.isFree, x.generation)) == some (true, 2) &&
        usageAt s 1 .endpoints == some ⟨1, 0, 0⟩ &&
        usageAt s 1 .capabilitySlots == some ⟨8, 4, 0⟩ &&
        s.heldAt 1 == ⟨4, 0, 2⟩ && s.audit.endpoint == ⟨1, 1⟩) =
      true := by
  decide +kernel

/-- The release of an endpoint: the endpoint once released, `StaleReference`;
and a credit of the control class, which counts no endpoint of the root,
`InvalidState`. -/
theorem releaseObjectRejected :
    errorOf (s4.apply RELEASE) = some .staleReference ∧
      errorOf (s3.apply (.releaseObject ENDPOINT .endpoint .control none false)) =
        some .invalidState := by
  decide +kernel

/-- The reap of the child: its slots free at generation 2, the root's child
process credited and its limits of pages back at 8 and 4, and the audit
counts of the process pool, 2 occupied and 1 released. -/
theorem reapOk :
    okHolds (s6.apply REAP) (fun s =>
      s.table.counts .process == ⟨1, 1, 0⟩ && s.table.counts .thread == ⟨1, 1, 0⟩ &&
        (s.table.slot? .process 0).map (fun x => (x.isFree, x.generation)) == some (true, 2) &&
        (s.table.slot? .thread 0).map (fun x => (x.isFree, x.generation)) == some (true, 2) &&
        recordAt s 1 == some ⟨⟨⟨1, 0, 0⟩, ⟨1, 0, 0⟩, ⟨1, 0, 0⟩, ⟨8, 4, 0⟩, ⟨8, 0, 0⟩, ⟨4, 2, 0⟩,
          ⟨32, 32, 0⟩⟩⟩ &&
        s.audit.process == ⟨2, 1⟩) =
      true := by
  decide +kernel

/-- The reap of the child: while it counts a private page, `merge` refuses,
`InvalidState`; with the root's thread as its thread, owned by the kernel
domain, `InvalidState`; and an armed fault-injection point,
`InjectedFault`. -/
theorem reapRejected :
    errorOf (s4.apply REAP) = some .invalidState ∧
      errorOf (s6.apply (.reap CHILD ⟨2, 1, 1⟩ .ordinary false)) = some .invalidState ∧
      errorOf (s6.apply (.reap CHILD CHILD_THREAD .ordinary true)) = some .injectedFault := by
  decide +kernel

/-! ### Counted items -/

/-- The credit of the child's private page, and a charge of 2 committed VM
pages within its limit of 2: its record and abstract counts. -/
theorem countOk :
    okHolds (s4.apply CREDIT_PAGE) (fun s =>
      usageAt s 0 .loadedPages == some ⟨1, 0, 0⟩ && s.heldAt 0 == ⟨1, 0, 0⟩) = true ∧
      okHolds (s6.apply (.count CHILD .committedPages 2 .charge false)) (fun s =>
        usageAt s 0 .committedPages == some ⟨2, 2, 0⟩ && s.heldAt 0 == ⟨0, 2, 0⟩) = true := by
  decide +kernel

/-- A counted item: a charge of 3 committed VM pages beyond the child's limit
of 2, `QuotaExceeded`; and a credit of a committed page that it does not
count, `InvalidState`. -/
theorem countRejected :
    errorOf (s6.apply (.count CHILD .committedPages 3 .charge false)) = some .quotaExceeded ∧
      errorOf (s6.apply (.count CHILD .committedPages 1 .credit false)) =
        some .invalidState := by
  decide +kernel

/-! ### Reachability -/

/-- The state after the reap of the child is reachable: each state of the
sequence is that of a successful transition from the one before. -/
theorem reachableReaped : Kernel.Reachable s7 :=
  have h0 : ObjectTable.new CAPS 1 ⟨2, 2, 1, 1, 1⟩ = .ok table0 := by decide +kernel
  have h1 : s0.apply BOOT = some (.ok s1) := by decide +kernel
  have h2 : s1.apply CREATE = some (.ok s2) := by decide +kernel
  have h3 : s2.apply SPAWN = some (.ok s3) := by decide +kernel
  have h4 : s3.apply RELEASE = some (.ok s4) := by decide +kernel
  have h5 : s4.apply CREDIT_PAGE = some (.ok s5) := by decide +kernel
  have h6 : s5.apply CREDIT_SLOT = some (.ok s6) := by decide +kernel
  have h7 : s6.apply REAP = some (.ok s7) := by decide +kernel
  .step (.step (.step (.step (.step (.step (.step (.init h0) ⟨_, h1⟩) ⟨_, h2⟩) ⟨_, h3⟩)
    ⟨_, h4⟩) ⟨_, h5⟩) ⟨_, h6⟩) ⟨_, h7⟩

end Krepi.Spec.Objects.KernelWitnesses
