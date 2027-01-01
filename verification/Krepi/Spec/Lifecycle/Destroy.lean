module

public import Krepi.Spec.Lifecycle.Leave
public import Krepi.Spec.Lifecycle.Reap
public import Krepi.Spec.Capabilities.Teardown
public import Krepi.Spec.Vm.Acknowledge

/-!
# Lifecycle: the steps of a destruction

The entries `destroy_step` and `kill`
(`docs/domains/objects-capabilities/lifecycle/contract.md`, `Kill`, `Destruction` and
`Children`). A step finds its working process by the descent from the target and advances
the progress of that process by one step of its phase, or, in phase 7, makes a child leave
Alive or reaps a dead one. `kill` makes phase 0 of an alive target and one `destroy_step`
of a dying one.

**The scan.** A step of phase 2, 3 or 4 examines at most `SCAN_BATCH` slots from its
cursor and stops at the first object of the phase (`Destruction`, The scan). What it does
to that object ends the step: the cursor stays at an object that is not drained and moves
past one that is. A step that finds none moves the cursor past the slots that it has
examined, or begins the next phase when they reach the end of the pool.

**The table.** The teardown of the capabilities component gives its new state and its
progress, and not which entries it removed. The step needs them: for a reply capability
that it deletes, `ipc::reply_deleted`, and for each capability that a pending revocation
removes, the end of the pause that names it. So the reply capabilities are read from the
slots of the step before it, and the entries that a revocation removed are those of the
table before the step that the table after it does not hold.

**The address space.** The steps of 6a and 6b give a plan and write only that it has been
given. What the reset plan does shows in the state at its acknowledgement
(`Krepi.Spec.Lifecycle.Acknowledge`), as the step `reset` of the VM specification has it.
The ASID and its token are the local abstraction of `Krepi.Spec.Lifecycle.State`; the step
of 6a refuses an address space that the executing CPU holds, that of the process of the
current thread.

**The injected fault.** It takes the place of a step that would succeed, but for three:
the release of an endpoint in phase 2 and of a notification in phase 4, which follow the
settlements of their drains, and the step of 6c, which follows plans that have been
executed (`Check and execute`).
-/

@[expose] public section

namespace Krepi.Spec.Lifecycle

open Krepi.Spec.Objects (ObjectRef Pool)
open Krepi.Spec.Capabilities (EntryRef)

/-! ## The scan of a pool -/

/-- The first slot from `cursor` on that satisfies `p`, of the `SCAN_BATCH` slots that a
step examines at most, within a pool of `capacity` slots. -/
def scan (capacity cursor : Nat) (p : Nat → Bool) : Option Nat :=
  (List.range' cursor (min SCAN_BATCH (capacity - cursor))).find? p

/-- The progress after a step that finds no object of its phase: the cursor past the slots
that it has examined, in the phase of `here`, or `next`, the start of the next phase, when
they reach the end of the pool. -/
def scanned (capacity cursor : Nat) (here : Nat → Progress) (next : Progress) : Progress :=
  if cursor + SCAN_BATCH < capacity then here (cursor + SCAN_BATCH) else next

/-- Whether the process `p` owns the object of slot `i` of pool `q`. -/
def State.ownedBy (s : State) (p : ObjectRef) (q : Pool) (i : Nat) : Bool :=
  s.ownerAt q i == some (.process p)

/-- Whether slot `i` holds an endpoint that another process than `p` owns and whose bound
thread is `thread`. -/
def State.boundElsewhere (s : State) (p thread : ObjectRef) (i : Nat) : Bool :=
  (s.ownerAt .endpoint i).isSome && !s.ownedBy p .endpoint i &&
    (s.ipc.endpointAt i).bound == thread

/-! ## Phases 2 to 4 -/

/-- The step of phase 2 for the working process of slot `i` at its endpoint of slot `e`:
one `ipc::drain_step`, with the cursor at the endpoint while it gives `more`; and once it
gives `drained`, `waits::drain` with the endpoint and its bound thread until it gives
none, and the release of the endpoint, with the cursor past it. -/
def State.drainEndpoint (s : State) (i e : Nat) (now : UInt64) (armed : Bool) :
    Except Error State := do
  let ep := s.refAt .endpoint e
  match ← s.drainStep ep now with
  | (s1, .more) => do
    inject armed
    pure (s1.setProgress i (.endpoints e))
  | (s1, .drained bound) => do
    let s2 ← s1.drain (.endpoint ep bound)
    let s3 ← s2.objectStep (.releaseObject ep .endpoint .ordinary none false)
    pure (s3.setProgress i (.endpoints (e + 1)))

/-- A step of phase 2: the endpoints that the working process of slot `i` owns, from
`cursor`. -/
def State.stepEndpoints (s : State) (i cursor : Nat) (now : UInt64) (armed : Bool) :
    Except Error State :=
  let n := s.table.capacity .endpoint
  match scan n cursor (s.ownedBy (s.processRef i) .endpoint) with
  | some e => s.drainEndpoint i e now armed
  | none => injected armed (.ok (s.setProgress i (scanned n cursor .endpoints (.bindings 0))))

/-- A step of phase 3: the endpoints that others own and whose bound thread is that of the
working process of slot `i`, from `cursor`. At the first, one `ipc::drain_step`, with the
cursor at the endpoint while it gives `more` and past it once it gives `drained`. -/
def State.stepBindings (s : State) (i cursor : Nat) (now : UInt64) (armed : Bool) :
    Except Error State := injected armed do
  let n := s.table.capacity .endpoint
  let p := s.processRef i
  let t ← s.thread p
  match scan n cursor (s.boundElsewhere p (s.threadRef t)) with
  | some e =>
    match ← s.drainStep (s.refAt .endpoint e) now with
    | (s1, .more) => pure (s1.setProgress i (.bindings e))
    | (s1, .drained _) => pure (s1.setProgress i (.bindings (e + 1)))
  | none => pure (s.setProgress i (scanned n cursor .bindings (.notifications 0)))

/-- A step of phase 4: the notifications that the working process of slot `i` owns, from
`cursor`. At the first, `waits::drain` until it gives none, and the release of the
notification, with the cursor past it. -/
def State.stepNotifications (s : State) (i cursor : Nat) (armed : Bool) : Except Error State :=
  let n := s.table.capacity .notification
  match scan n cursor (s.ownedBy (s.processRef i) .notification) with
  | some k => do
    let r := s.refAt .notification k
    let s1 ← s.drain (.notification r)
    let s2 ← s1.objectStep (.releaseObject r .notification .ordinary none false)
    pure (s2.setProgress i (.notifications (k + 1)))
  | none => injected armed (.ok (s.setProgress i (scanned n cursor .notifications (.table 0))))

/-! ## Phase 5 -/

/-- The reply capabilities in the slots that a step of the teardown of the table of `p`
takes from `next` on: the object and the badge of each, the caller and the generation of
its reply. -/
def State.replies (s : State) (p : ObjectRef) (next : UInt64) : List (ObjectRef × UInt64) :=
  (s.caps.state.batch next.toNat).filterMap fun j =>
    let e := s.caps.state.view p j
    if e.filled && e.kind == .reply then some (e.object, e.badge) else none

/-- The entries that the capability tables of `c` hold and those of `c'` do not, table by
table. -/
def removedEntries (c c' : Capabilities.State) : List EntryRef :=
  (List.range c.tables.length).flatMap fun p =>
    (List.range c.slots).filterMap fun j => do
      let e ← c.entry? p j
      let r : EntryRef := ⟨UInt32.ofNat p, e.epoch, UInt16.ofNat j, e.generation⟩
      if e.filled && !c'.live r then some r else none

/-- The end of the pause that names the removed entry `e`, which is one of the thread of
the process whose table held it. -/
def State.unpauseHolder (s : State) (e : EntryRef) : Except Error State := do
  let t ← s.thread (s.processRef e.process.toNat)
  s.unpause t e

/-- A step of phase 5 for the working process of slot `i`: one `Tables::teardown_step` of
its table from `next`, with `ipc::reply_deleted` for each reply capability that it
deletes; or, at the target of a pending revocation, one step of that revocation, with the
ends of the pauses that name a capability that it removes. The last step of the teardown
begins 6a. -/
def State.stepTable (s : State) (i : Nat) (next now : UInt64) : Except Error State := do
  let p := s.processRef i
  let c := s.caps.state
  let (c', r) ← (c.teardownStep p next).mapError fun _ => .broken .capabilities
  let s1 := s.putCaps (s.caps.after c')
  let s2 ← match c.pendingTarget? p next.toNat with
    | some _ => (removedEntries c c').foldlM (·.unpauseHolder ·) s1
    | none => (s.replies p next).foldlM (fun s e => s.replyDeleted e.1 e.2 now) s1
  pure (s2.setProgress i (match r with
    | .next n => .table n
    | .complete => .asid false))

/-! ## Phase 6 -/

/-- The address space of the process of slot `i` with its ASID, while the slot of the ASID
holds it at the generation of its token, as `Asids::release_plan` finds it. -/
def State.heldSpace (s : State) (i : Nat) : Except Error AddressSpace :=
  match s.addressSpaces.getD i none with
  | some x =>
    if s.asids[x.asid - 1]? == some ⟨true, x.generation⟩ then .ok x
    else .error (.broken .addressSpace)
  | none => .error (.broken .addressSpace)

/-- Whether the executing CPU holds the address space of the process `p`: that of the
process of the current thread (`Destruction`, Loaded on no CPU). -/
def State.loaded (s : State) (p : ObjectRef) : Bool :=
  s.dispatch.any fun d => s.homeAt d.thread == some p

/-- The step of 6a: the release plan of the ASID of the process of slot `i`, whose address
space is loaded on no CPU. -/
def State.stepAsid (s : State) (i : Nat) : Except Error (State × Step) := do
  let x ← s.heldSpace i
  if s.loaded (s.processRef i) then throw (.broken .addressSpace)
  pure (s.setProgress i (.asid true), .plan (.release x.asid))

/-- The step of 6b: the write plan of the reset of the lower tables of the process of slot
`i`. -/
def State.stepTables (s : State) (i : Nat) : State × Step :=
  (s.setProgress i (.tables true), .plan (.reset (s.spaceAt i).tables))

/-- The step of 6c: one `vm::revoke_step` of the process of slot `i`, which gives the
first zero plan of a batch, or finds its committed chain empty and begins 6d. -/
def State.stepFrames (s : State) (i : Nat) : Except Error (State × Step) :=
  match s.vm.revokeStep (s.processRef i) with
  | .ok (v, .plan (.zero frame)) => .ok (s.putVm v, .plan (.zero frame))
  | .ok (v, .done) => .ok ((s.putVm v).setProgress i .release, .again)
  | .ok (_, .plan (.unmap _)) | .ok (_, .plan (.map _ _ _)) | .ok (_, .again) | .error _ =>
    .error (.broken .vm)

/-- The step of 6d: the ASID of the process of slot `i` free, at its generation, and the
record of its address space cleared. Phase 7 begins. -/
def State.stepRelease (s : State) (i : Nat) : Except Error State := do
  let x ← s.heldSpace i
  let s1 := { s with
    asids := s.asids.modify (x.asid - 1) ({ · with held := false })
    addressSpaces := s.addressSpaces.set i none }
  pure (s1.setProgress i .children)

/-! ## `destroy_step` -/

/-- The step of phase 8: the process of slot `i`, whose chain of children is empty, is
dead, and its progress empty. -/
def State.stepDead (s : State) (i : Nat) : State :=
  s.modifyRecord i ({ · with state := .dead, progress := none })

/-- One step of the destruction of the working process of slot `i`, which is dying, by its
progress; a kill whose target is in slot `target` ends with the step that makes the target
dead, and with `Again` or a plan at every other step. A process of release 0.1 uses no
device grant, so phase 1 takes one step. -/
def State.advance (s : State) (target i : Nat) (now : UInt64) (armed : Bool) :
    Except Error (State × Step) :=
  match (s.recordAt i).progress with
  | some .devices => injected armed (.ok (s.setProgress i (.endpoints 0), .again))
  | some (.endpoints cursor) => (s.stepEndpoints i cursor now armed).map (·, .again)
  | some (.bindings cursor) => (s.stepBindings i cursor now armed).map (·, .again)
  | some (.notifications cursor) => (s.stepNotifications i cursor armed).map (·, .again)
  | some (.table next) => injected armed ((s.stepTable i next now).map (·, .again))
  | some (.asid _) => injected armed (s.stepAsid i)
  | some (.tables _) => injected armed (.ok (s.stepTables i))
  | some .frames => s.stepFrames i
  | some .release => injected armed ((s.stepRelease i).map (·, .again))
  | some .children => injected armed (.ok (s.stepDead i, if i = target then .done else .again))
  | none => .error (.broken .lifecycle)

/-- `lifecycle::destroy_step(target, now)`: it checks the target (`WrongPool`,
`StaleReference`), that it is dying, and, after the descent to the working process, that
no plan of that process is in flight (`InvalidState`); then it makes one step (`Children`,
Phase 7): phase 0 of an alive child, with the reason Killed; the reap of a dead child by
its owner, the process before it on the path; or the next step of a dying process, the
target among them. -/
def State.destroyStep (s : State) (target : ObjectRef) (now : UInt64) (armed : Bool) :
    Except Error (State × Step) := do
  let t ← s.dying target
  let r ← s.descend t
  if s.inFlight r.process then throw .invalidState
  match (s.recordAt r.process).state, r.above with
  | .dying, _ => s.advance t r.process now armed
  | .alive, some _ => s.killed r.process now armed
  | .dead, some owner => injected armed ((s.release r.process owner now).map (·, .again))
  | .alive, none | .dead, none => throw (.broken .lifecycle)

/-! ## `kill` -/

/-- `lifecycle::kill(caller, process, now)`: it looks up `process` for the kind process
with CONTROL (the errors of the lookup) and goes by the state of the target (`Kill`, The
call): the halt for the root; phase 0 with the reason Killed for an alive process; one
step of the destruction of a dying one; and the result for a dead one, without a write. -/
def State.kill (s : State) (caller : Ipc.Party) (process now : UInt64) (armed : Bool) :
    Except Error (State × Step) := do
  let target ← s.lookup caller.process process .kill
  if s.isRoot target then return (s, .halt)
  match (s.recordAt target.slot.toNat).state with
  | .alive => s.killed target.slot.toNat now armed
  | .dying => s.destroyStep target now armed
  | .dead => pure (s, .done)

end Krepi.Spec.Lifecycle
