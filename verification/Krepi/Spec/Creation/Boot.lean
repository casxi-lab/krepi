module

public import Krepi.Spec.Creation.Commit

/-!
# Creation: the boot of the root, and the reachable states

`boot_root`, which the boot wiring calls once, before the first entry from EL0
(`docs/domains/objects-capabilities/creation/contract.md`, `The boot of the
root`), and the states that the nine entries of the component reach.

The boot makes two checks, in this order: the table of the root holds its fixed
slots (`RootSlots`), and the root flag of the ledger is clear (`AdmissionRejected`
of the budget-ledger component), so that a second boot is refused before it chooses
a slot. Its other checks hold at the boot of a kernel, whose pools are empty and
whose first ASID is free. Then one transaction makes the root's process and thread
in the control class for the kernel domain, with their charges, the starting limits
of the root and its two first capabilities (`Krepi.Spec.Creation.FirstCaps`); the
admission of the root, one step of the composed layer of the budget-ledger
component; and the state of the new process, without a creator and so in no chain
of children. The record of the root holds the cursor of the boot with the plan of
the root, and nothing staged.

The root's limit of committed VM pages, `root_vm_pages` of the VM part of the
capacity record, and the plan of the root are arguments; its limit of private pages
of loaded images is that of the loading part, among the inputs of the state. The
capability to the device directory, a fixed slot more for the root, belongs to the
device-authority rules (planned) and is not here.
-/

@[expose] public section

namespace Krepi.Spec.Creation

open Krepi.Spec.Objects (ObjectRef)

/-! ## `boot_root` -/

/-- The checks of `boot_root` in their order (`The boot of the root`, Check). -/
def State.bootRootChecks (s : State) : Except Error Unit := do
  if s.core.caps.state.slots < 2 then throw .rootSlots
  if s.core.ledger.state.ledger.rootAdmitted then throw .amountRejected

/-- The transaction of the boot, with the root's limits of committed VM pages and
of private pages of loaded images and with its private pages: the state and the
reference of the root. More private pages than the limit are refused before their
number becomes a machine word, with the error that a charge beyond the limit has;
the step `Limits` of `loader::validate` excludes them before the boot. -/
def Core.makeRoot (c : Core) (committed loaded : UInt64) (pages : Nat) (now : UInt64) :
    Except Error (Core × ObjectRef) := do
  let asid ← c.chooseAsid
  if loaded.toNat < pages then throw (.capability (.object .quotaExceeded))
  let (caps, root, thread) ←
    (FirstCaps.bootRoot c.caps committed loaded (UInt64.ofNat pages)).mapError .capability
  let ledger ← (c.ledger.bootRoot thread.slot now).mapError .ofLedger
  pure (({ c with caps, ledger, links := c.links.set root.slot.toNat .none }).start root thread
    asid, root)

/-- `creation::boot_root` at the time `now`: the root, and the first plan of its
boot. The record of the root holds the cursor of the boot. -/
def State.bootRoot (s : State) (committed : UInt64) (plan : RootPlan) (now : UInt64)
    (armed : Bool) : Except Error (State × Step) := do
  s.bootRootChecks
  let (core, root) ← s.core.makeRoot committed s.limits.rootPrivatePages.toUInt64 plan.privatePages
    now
  if armed then throw .injectedFault
  pure ({ s with core }.setRecord root ⟨none, some ⟨root, plan.entry, 0, some plan⟩⟩,
    .plan .cloneKernel)

/-- The items of the write set of the boot of the root (`The write set of the boot
of the root`), none when a check fails: 10. -/
def State.bootKeys (s : State) : List Key :=
  let t := s.core.table
  match s.bootRootChecks, t.choose (t.number .process) .control,
      t.choose (t.number .thread) .control with
  | .ok _, .ok p, .ok i =>
    let pi := p.toNat
    [.slot .process pi, .slot .thread i.toNat, .counts .process, .counts .thread, .kernel,
      .entry pi PROCESS_SLOT.toNat, .entry pi THREAD_SLOT.toNat, .unallocated, .scheduler,
      .vmHead pi]
  | _, _, _ => []

/-! ## The entries as transitions -/

/-- The nine entries of the component. -/
inductive EntryPoint where
  | createEndpoint
  | createNotification
  | spawnBegin
  | spawnSegment
  | spawnGrant
  | spawnCommit
  | spawnAbort
  | acknowledge
  | bootRoot
  deriving DecidableEq, Repr, Inhabited

/-- A call of an entry with its arguments, without a fault-injection point. The
caller of an operation is the process that the dispatch gives. -/
inductive Call where
  | createEndpoint (caller : ObjectRef) (create thread slot : UInt64)
  | createNotification (caller : ObjectRef) (create slot : UInt64)
  | spawnBegin (caller : ObjectRef) (create slotsAndMasks pageShares objectShares image : UInt64)
  | spawnSegment (caller : ObjectRef) (segment : Loader.Segment)
  | spawnGrant (caller : ObjectRef) (source rights slot : UInt64)
  | spawnCommit (decode : ClassDecoding) (creator thread : ObjectRef) (a : CommitArguments)
      (now : UInt64)
  | spawnAbort (caller : ObjectRef)
  | acknowledge (process : ObjectRef)
  | bootRoot (committed : UInt64) (plan : RootPlan) (now : UInt64)

/-- The entry of a call. -/
def Call.entry : Call → EntryPoint
  | .createEndpoint .. => .createEndpoint
  | .createNotification .. => .createNotification
  | .spawnBegin .. => .spawnBegin
  | .spawnSegment .. => .spawnSegment
  | .spawnGrant .. => .spawnGrant
  | .spawnCommit .. => .spawnCommit
  | .spawnAbort .. => .spawnAbort
  | .acknowledge .. => .acknowledge
  | .bootRoot .. => .bootRoot

/-- The state after a call, without its result, or its error. -/
def State.apply (s : State) : Call → Except Error State
  | .createEndpoint p c t i => (s.createEndpoint p c t i false).map (·.1)
  | .createNotification p c i => (s.createNotification p c i false).map (·.1)
  | .spawnBegin p c r1 r2 r3 i => s.spawnBegin p c r1 r2 r3 i false
  | .spawnSegment p t => s.spawnSegment p t false
  | .spawnGrant p g r i => s.spawnGrant p g r i false
  | .spawnCommit d p t a now => (s.spawnCommit d p t a now false).map (·.1)
  | .spawnAbort p => s.spawnAbort p false
  | .acknowledge p => (s.acknowledge p).map (·.1)
  | .bootRoot m p now => (s.bootRoot m p now false).map (·.1)

/-- A successful call of the entry `e` from `s` to `s'`, with any arguments. -/
def StepBy (e : EntryPoint) (s s' : State) : Prop := ∃ c : Call, c.entry = e ∧ s.apply c = .ok s'

/-! ## The reachable states -/

/-- The state before the boot of the root: `Core.init`, an empty record for every
process slot, and the inputs. -/
def State.init (caps : Capabilities.Composed) (ledger : BudgetLedger.Composed) (frames : Nat)
    (directory : List DirectoryEntry) (limits : Loader.Limits) : State where
  core := Core.init caps ledger frames
  records := List.replicate (caps.kernel.table.capacity .process) .empty
  directory := directory
  limits := limits

/-- The states before the boot of the root: that of `State.init`, for an object table,
capability tables and a ledger as their entries of the boot build them, any number
of free frames, any directory, and any limits that the step `Limits` of
`loader::validate` accepts for the number of the entries of that directory. -/
inductive Initial : State → Prop
  | new {caps : Objects.Capacities} {first : UInt64} {st : Objects.Storage}
      {t : Objects.ObjectTable} {n : Nat} {tables : List (List Capabilities.Entry)}
      {p : BudgetLedger.Parameters} {f now : UInt64} {l : BudgetLedger.Ledger} {frames : Nat}
      {directory : List DirectoryEntry} {b : Loader.Boot} {limits : Loader.Limits} :
      Objects.ObjectTable.new caps first st = .ok t →
      Capabilities.Tables.new caps n = .ok tables → BudgetLedger.Ledger.new p f now = .ok l →
      b.bundleEntries.toNat = directory.length → Loader.limitsStep b limits = .ok limits →
      Initial (State.init (Capabilities.Composed.init t tables)
        (BudgetLedger.Composed.init t l) frames directory limits)

/-- The reachable states: the states before the boot of the root, and every state that a
successful call of an entry reaches from a reachable one. The transitions are the
entries of this component alone: the steps of the other components on the fields
that they share with it are not among them. -/
inductive Reachable : State → Prop
  | init {s : State} : Initial s → Reachable s
  | step {s s' : State} {e : EntryPoint} : Reachable s → StepBy e s s' → Reachable s'

end Krepi.Spec.Creation
