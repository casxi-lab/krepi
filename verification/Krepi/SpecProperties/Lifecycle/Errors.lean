module

public import Krepi.SpecProperties.Lifecycle.Invariants

/-!
# Lifecycle: the order of errors

For each entry that can refuse a call, one table of its checks in their order, each row a condition
under which the check fails, stated on the state and the arguments, and the error that it gives;
what `query` gives; the four cases of the halt; and the property `ErrorsAsListed`, that an entry
gives an error exactly when it is that of the first row whose condition holds
(`docs/domains/objects-capabilities/lifecycle/contract.md`, `Errors`, with the checks of `Exit`,
`Kill`, `Destruction`, `Reaping`, `Queries and CPU time` and `Death notifications`, and `The root`).
`init` and `is_alive` have no error by their types, and `fault` none but that of its fault-injection
point.

The rows are written from the contract, with its numbers, and use none of the checks of the
specification of this component; `stepHasPoint` alone runs the step, to see whether it releases an
object. A handle `h` names slot `h mod 65536` at generation `h / 65536`;
OBSERVE of a process and SIGNAL of a notification are the bit 0, CONTROL of a process the bit 1.

A row holds whatever the rows before it are, so a condition that reads an entry or a target is
stated for handles that an earlier row refuses as well; no such value matters. An armed
fault-injection point of a test build is the last row, since it takes the place of a call that would
succeed. A call that writes nothing has none, and nor has a write set that follows committed drains
or executed plans (`Check and execute`).

**The failure that the contract excludes.** `Error.broken` stands for the refusal of another
component after the checks have passed. It is in no table, so each statement here says that the
entry never gives it. For `exit`, `fault`, `kill`, `destroy_step` and `watch`, which end waits and
drain objects, that rests on `State.PartsHold`; for the others the invariants of this component are
enough.
-/

@[expose] public section

namespace Krepi.SpecProperties.Lifecycle

open Krepi.Spec
open Krepi.Spec.Lifecycle
open Krepi.Spec.Capabilities (Entry)
open Krepi.Spec.Objects (Kind ObjectRef Pool)

/-! ## The rows -/

/-- The error of the first row of a table whose condition holds, none when none does. -/
def firstBroken (table : List (Bool × Error)) : Option Error := (table.find? (·.1)).map (·.2)

/-- The error that a call gives, none for one that succeeds. -/
def errorOf {α : Type} : Except Error α → Option Error
  | .ok _ => none
  | .error e => some e

/-- Whether the reference `r` names the object that its slot of pool `q` holds now. -/
def named (s : State) (q : Pool) (r : ObjectRef) : Bool :=
  r.pool.toNat == s.table.numberNat q &&
    (s.table.slot? q r.slot.toNat).any fun slot =>
      slot.owner?.isSome && slot.generation == r.generation

/-- The rows of the reference of a process that a composer passes: one of another pool; and one
whose slot does not hold a process at its generation. -/
def referenceRows (s : State) (p : ObjectRef) : List (Bool × Error) :=
  [(p.pool.toNat != s.table.numberNat .process, .wrongPool), (!named s .process p, .staleReference)]

/-- The entry that the handle `h` names in the table of the process `p`, none when the entry is that
of another process of the slot. -/
def entryOf (s : State) (p : ObjectRef) (h : UInt64) : Option Entry :=
  (s.caps.state.entry? p.slot.toNat (h.toNat % 65536)).filter (·.epoch == p.generation)

/-- The object of the capability that the handle `h` names in the table of the process `p`. -/
def objectOf (s : State) (p : ObjectRef) (h : UInt64) : ObjectRef :=
  ((entryOf s p h).map (·.object)).getD ⟨0, 0, 0⟩

/-- The rows of the resolution of a handle for the kind `kind`, whose objects are in pool `q`: its
slot is beyond the table; no usable entry; another generation; another kind; and an object that is
gone. -/
def resolutionRows (s : State) (p : ObjectRef) (h : UInt64) (kind : Kind) (q : Pool) :
    List (Bool × Error) :=
  let e := entryOf s p h
  [(s.caps.state.slots ≤ h.toNat % 65536, .invalidHandle),
    (!e.any (·.state == .usable), .noCapability),
    (e.any (·.generation.toNat != h.toNat / 65536), .staleHandle),
    (e.any (·.kind != kind), .wrongType), (!named s q (objectOf s p h), .staleReference)]

/-- The row of the right with the value `right`, which the entry does not hold. -/
def rightsRows (s : State) (p : ObjectRef) (h : UInt64) (right : Nat) : List (Bool × Error) :=
  [((entryOf s p h).any (·.rights.toNat / right % 2 == 0), .permissionDenied)]

/-- The rows of the state of the entry: it or a live ancestor of it is marked for revocation; and it
is the source of a pending move, which its generation 0 alone rules out. -/
def pendingRows (s : State) (p : ObjectRef) (h : UInt64) : List (Bool × Error) :=
  let e := entryOf s p h
  [(e.any fun e => e.revocation == .removing || s.caps.state.markedAncestor e.path,
      .revocationPending),
    (e.any (·.moving.generation != 0), .transferPending)]

/-- The rows of the lookup of a process with one right. -/
def processRows (s : State) (p : ObjectRef) (h : UInt64) (right : Nat) : List (Bool × Error) :=
  resolutionRows s p h .process .process ++ rightsRows s p h right ++ pendingRows s p h

/-- Whether the process that `p` names is the root, that of the kernel domain. -/
def isTheRoot (s : State) (p : ObjectRef) : Bool :=
  named s .process p && s.ownerAt .process p.slot.toNat == some .kernel

/-! ## The steps of a destruction -/

/-- Whether a plan of the process of slot `i` is in flight: that of 6a or of 6b, by its progress, or
one that the cursor of its VM head stands for. -/
def planGiven (s : State) (i : Nat) : Bool :=
  (s.recordAt i).progress == some (.asid true) || (s.recordAt i).progress == some (.tables true) ||
    (s.spaceAt i).head.cursor != none

/-- Whether the step for the target `p` has a fault-injection point: every step but the release of
an endpoint in phase 2 and of a notification in phase 4, each after its drain, and the step of 6c.
-/
def stepHasPoint (s : State) (p : ObjectRef) (now : UInt64) : Bool :=
  let releases (q : Pool) := (s.destroyStep p now false).toOption.any fun after =>
    (List.range (s.table.capacity q)).any fun k => s.occupied q k && !after.1.occupied q k
  match (s.recordAt (s.workerOf p)).stage with
  | 2 => !releases .endpoint
  | 4 => !releases .notification
  | 8 => false
  | _ => true

/-! ## The tables -/

/-- `exit` (`Exit`). -/
def exitTable (s : State) (caller : ObjectRef) (code : UInt64) (armed : Bool) :
    List (Bool × Error) :=
  [(0x100000000 ≤ code.toNat, .invalidExitCode),
    (armed && !isTheRoot s caller, .injectedFault)]

/-- `kill` (`Kill`, The call), with no plan in flight. For an alive target phase 0 has a
fault-injection point, and for a dying one its step may have one; the halt and the kill of a dead
process have none. -/
def killTable (s : State) (caller : ObjectRef) (process now : UInt64) (armed : Bool) :
    List (Bool × Error) :=
  let p := objectOf s caller process
  processRows s caller process 2 ++
    [(armed && match (s.recordAt p.slot.toNat).state with
      | .alive => !isTheRoot s p
      | .dying => stepHasPoint s p now
      | .dead => false, .injectedFault)]

/-- `destroy_step` (`Destruction`). -/
def destroyStepTable (s : State) (target : ObjectRef) (now : UInt64) (armed : Bool) :
    List (Bool × Error) :=
  referenceRows s target ++
    [((s.recordAt target.slot.toNat).state != .dying, .invalidState),
      (planGiven s (s.workerOf target), .invalidState),
      (armed && stepHasPoint s target now, .injectedFault)]

/-- `acknowledge` (`Destruction`, Acknowledgement). The plan in flight is one of 6a, 6b or 6c of the
process that the descent reaches, so that process is dying: a plan of an operation of an alive child
on its own pages, which only a state between two steps of a transition holds, is none of them. -/
def acknowledgeTable (s : State) (target : ObjectRef) : List (Bool × Error) :=
  referenceRows s target ++
    [((s.recordAt target.slot.toNat).state != .dying, .invalidState),
      (!planGiven s (s.workerOf target), .invalidState),
      ((s.recordAt (s.workerOf target)).state != .dying, .invalidState)]

/-- `reap` (`Reaping`, The call). -/
def reapTable (s : State) (caller : ObjectRef) (process : UInt64) (armed : Bool) :
    List (Bool × Error) :=
  let p := objectOf s caller process
  processRows s caller process 2 ++
    [(s.ownerAt .process p.slot.toNat != some (.process caller), .notOwner),
      ((s.recordAt p.slot.toNat).state != .dead, .invalidState), (armed, .injectedFault)]

/-- `query` (`Queries and CPU time`, The call). -/
def queryTable (s : State) (caller : ObjectRef) (process selector : UInt64) :
    List (Bool × Error) :=
  (2 ≤ selector.toNat, .invalidSelector) :: processRows s caller process 1

/-- Whether position `j` of the registrations of a record is free: without a registration, or with
one whose notification is gone. -/
def positionFree (s : State) (r : Record) (j : Nat) : Bool :=
  ((r.watches[j]?).join).all fun w => !named s .notification w.notification

/-- `watch` (`Death notifications`, The call). The rows of the two lookups come place by place, at
each place those of the process first. An alive target has no room for the notification when none of
its registrations holds it and no position is free for the caller: the positions 1 to 3, and 0 for
the owner of the target. -/
def watchTable (s : State) (caller : ObjectRef) (process notification bits : UInt64)
    (armed : Bool) : List (Bool × Error) :=
  let p := objectOf s caller process
  let r := s.recordAt p.slot.toNat
  let byOwner := s.ownerAt .process p.slot.toNat == some (.process caller)
  let held := r.watches.any (·.any (·.notification == objectOf s caller notification))
  List.flatten [[(bits == 0, .invalidBits)],
    resolutionRows s caller process .process .process,
    resolutionRows s caller notification .notification .notification,
    rightsRows s caller process 1, rightsRows s caller notification 1,
    pendingRows s caller process, pendingRows s caller notification,
    [(r.state == .alive && !held && !(byOwner && positionFree s r 0) &&
        !([1, 2, 3].any (positionFree s r)), .watchCapacity),
      (armed, .injectedFault)]]

/-! ## The values of `query` -/

/-- The four results of the selector 1 for a fault record: the value of its cause class; the flags,
the bit 0 for the bits of `EC` and the bit 1 for an address; the bits of `EC`; and the address. -/
def faultValues : Option FaultRecord → Status
  | none => .fault 0 0 0 0
  | some (.dataTranslation address) => .fault 1 3 0x24 address
  | some (.dataPermission address) => .fault 2 3 0x24 address
  | some (.instructionTranslation address) => .fault 3 3 0x20 address
  | some (.instructionPermission address) => .fault 4 3 0x20 address
  | some (.dataAlignment address) => .fault 5 3 0x24 address
  | some (.pcAlignment address) => .fault 5 3 0x22 address
  | some .spAlignment => .fault 5 1 0x26 0
  | some .undefined => .fault 6 1 0 0
  | some (.trappedAccess ec) => .fault 7 1 ec.toUInt64 0
  | some .breakpoint => .fault 8 1 0x3c 0
  | some (.other ec) => .fault 9 1 ec.toUInt64 0
  | some .refusedContext => .fault 9 0 0 0

/-- The four results of the selector 0 for a record whose thread has run for `cpu` ticks. -/
def stateValues (r : Record) (cpu : UInt64) : Status :=
  .state (match r.state with | .alive => 0 | .dying => 1 | .dead => 2)
    (match r.reason with | none => 0 | some .exited => 1 | some .killed => 2 | some .faulted => 3)
    r.code.toUInt64 cpu

/-! ## The property -/

/-- Whether a call from `s` that gives `r` halts exactly when `halts` holds: the halt leaves the
state as it was, and no other call gives it. -/
def HaltsWhen (s : State) (r : Except Error (State × Step)) (halts : Bool) : Prop :=
  if halts then r = .ok (s, .halt) else ∀ s', r ≠ .ok (s', .halt)

/-- **The first check that fails decides** (`Errors`; `The root`; `Queries and CPU time`). On every
state that keeps the invariants, and for `exit`, `fault`, `kill`, `destroy_step` and `watch` one
that satisfies `State.PartsHold`, with the premises that the dispatch guarantees:

- each entry gives an error exactly when it is that of the first row of its table whose condition
  holds, with its fault-injection point armed or not; so it never gives `Error.broken`. `fault`
  gives only the error of that point. `destroy_step` and `acknowledge` answer every state, with a
  plan in flight or without;
- `query`, for any caller, gives the values of the record of its target: the state, the reason, the
  code and the CPU time that the budget ledger holds for the thread of that process, or the fault
  record;
- the system halts in four cases, once the checks before have passed: the root exits; its thread
  faults; its own thread kills it; and another process that holds CONTROL on it kills it. The halt
  changes nothing, and `destroy_step` never gives it. -/
def ErrorsAsListed : Prop :=
  ∀ s : State, s.Holds →
    (s.PartsHold →
      (∀ (c : Ipc.Party) (code now : UInt64) (armed : Bool), s.Permits (.exit c code now) →
        let r := s.exit c code now armed
        errorOf r = firstBroken (exitTable s c.process code armed) ∧
          HaltsWhen s r (code.toNat < 0x100000000 && isTheRoot s c.process)) ∧
      (∀ (p : ObjectRef) (record : FaultRecord) (now : UInt64) (armed : Bool),
        s.Permits (.fault p record now) →
          let r := s.fault p record now armed
          errorOf r = firstBroken [(armed && !isTheRoot s p, .injectedFault)] ∧
            HaltsWhen s r (isTheRoot s p)) ∧
      (∀ (c : Ipc.Party) (process now : UInt64) (armed : Bool), s.Permits (.kill c process now) →
        let r := s.kill c process now armed
        errorOf r = firstBroken (killTable s c.process process now armed) ∧
          HaltsWhen s r ((firstBroken (processRows s c.process process 2)).isNone &&
            isTheRoot s (objectOf s c.process process))) ∧
      (∀ (target : ObjectRef) (now : UInt64) (armed : Bool),
        let r := s.destroyStep target now armed
        errorOf r = firstBroken (destroyStepTable s target now armed) ∧ HaltsWhen s r false) ∧
      ∀ (c : Ipc.Party) (process notification bits : UInt64) (armed : Bool),
        s.Permits (.watch c process notification bits) →
          errorOf (s.watch c process notification bits armed) =
            firstBroken (watchTable s c.process process notification bits armed)) ∧
    (∀ target : ObjectRef,
      errorOf (s.acknowledge target) = firstBroken (acknowledgeTable s target)) ∧
    (∀ (c : Ipc.Party) (process now : UInt64) (armed : Bool), s.Permits (.reap c process now) →
      errorOf (s.reap c process now armed) = firstBroken (reapTable s c.process process armed)) ∧
    ∀ (c : Ipc.Party) (process selector : UInt64),
      errorOf (s.query c process selector) = firstBroken (queryTable s c.process process selector) ∧
        ∀ status, s.query c process selector = .ok status →
          let p := objectOf s c.process process
          let r := s.recordAt p.slot.toNat
          (selector = 0 → ∃ t < s.table.capacity .thread, s.homeAt t = some p ∧
            status = stateValues r (s.ledger.state.recordAt t).cpu) ∧
            (selector = 1 → status = faultValues r.fault)

end Krepi.SpecProperties.Lifecycle
