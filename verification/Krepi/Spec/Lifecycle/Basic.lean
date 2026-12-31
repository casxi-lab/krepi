module

public import Krepi.Spec.Capabilities.Basic
public import Krepi.Spec.Waits.Basic

/-!
# Lifecycle: constants, reasons, fault records, errors and steps

The values that every part of the specification of the `lifecycle` component shares, as
its contract (`docs/domains/objects-capabilities/lifecycle/contract.md`) states them:

- the constants (`Entry points`; `Work bounds`);
- the three states of a process, its exit reasons, and the cause with which a process
  leaves Alive (`States and exit reasons`);
- the fault record, one constructor for each kind of user fault, so that whether a record
  has the bits of `EC` and an address follows from its kind (`Faults`; the user faults of
  the address-space contract);
- the results of `query` by their registers (`Queries and CPU time`);
- the errors of the error table (`Errors`), the place of each in the order of errors of
  the security model (`docs/security.md`, `Internal choices`), and which of two errors
  decides (`Death notifications`);
- the plans and the steps that the entries give the dispatch (`Terms`, Step and Plan).

Machine widths are explicit where a value crosses an entry: a handle, a register, the bits
of a registration and an address are `UInt64`, and an exit code that `exit` has accepted
is `UInt32`. Inside a definition arithmetic is on `Nat`, which does not wrap.
-/

@[expose] public section

namespace Krepi.Spec.Lifecycle

open Krepi.Spec.Objects (ObjectError)
open Krepi.Spec.Capabilities (CapabilityError)

/-! ## Constants -/

/-- `lifecycle::WATCH_SLOTS` = 4: the registrations of a process, and the death
notifications of a transition at most (`Death notifications`). -/
def WATCH_SLOTS : Nat := 4

/-- `lifecycle::SCAN_BATCH` = 64: the slots of a pool that a step of phase 2, 3 or 4
examines at most (`Destruction`; `Work bounds`). -/
def SCAN_BATCH : Nat := 64

/-- The largest exit code, $2^{32} - 1$ (`Exit`, The call). -/
def EXIT_CODE_MAX : Nat := 2 ^ 32 - 1

/-! ## States and exit reasons -/

/-- The state of a process (`States and exit reasons`). Reaped is no state: the reap ends
the identity of the process. -/
inductive ProcessState where
  | alive
  | dying
  | dead
  deriving DecidableEq, Repr, Inhabited

/-- The exit reason of a process that has left Alive. -/
inductive Reason where
  | exited
  | killed
  | faulted
  deriving DecidableEq, Repr, Inhabited

/-- `lifecycle::FaultRecord`: the record of a user fault. The four translation and
permission faults hold the user virtual address of `FAR_EL1`, and so do two of the three
alignment faults, those of a data access and of the program counter. A trapped access and
a fault of the class `Other` arise from more than one exception class, so they hold the
bits of `EC` of theirs. A saved context that `validate` refuses at a return has
neither. -/
inductive FaultRecord where
  | dataTranslation (address : UInt64)
  | dataPermission (address : UInt64)
  | instructionTranslation (address : UInt64)
  | instructionPermission (address : UInt64)
  | dataAlignment (address : UInt64)
  | pcAlignment (address : UInt64)
  | spAlignment
  | undefined
  | trappedAccess (ec : UInt8)
  | breakpoint
  | other (ec : UInt8)
  | refusedContext
  deriving DecidableEq, Repr, Inhabited

/-- The value of the cause class of a record, 1 to 9 (the user faults of the address-space
contract). -/
def FaultRecord.cause : FaultRecord → UInt64
  | .dataTranslation _ => 1
  | .dataPermission _ => 2
  | .instructionTranslation _ => 3
  | .instructionPermission _ => 4
  | .dataAlignment _ | .pcAlignment _ | .spAlignment => 5
  | .undefined => 6
  | .trappedAccess _ => 7
  | .breakpoint => 8
  | .other _ | .refusedContext => 9

/-- The bits of `EC` of `ESR_EL1` of a record, none for a refused context, for which EL0
took no exception. -/
def FaultRecord.ec : FaultRecord → Option UInt8
  | .dataTranslation _ | .dataPermission _ | .dataAlignment _ => some 0x24
  | .instructionTranslation _ | .instructionPermission _ => some 0x20
  | .pcAlignment _ => some 0x22
  | .spAlignment => some 0x26
  | .undefined => some 0x00
  | .breakpoint => some 0x3c
  | .trappedAccess ec | .other ec => some ec
  | .refusedContext => none

/-- The user virtual address of a record, none for the kinds that have none. -/
def FaultRecord.address : FaultRecord → Option UInt64
  | .dataTranslation a | .dataPermission a | .instructionTranslation a
  | .instructionPermission a | .dataAlignment a | .pcAlignment a => some a
  | .spAlignment | .undefined | .trappedAccess _ | .breakpoint | .other _
  | .refusedContext => none

/-- What makes a process leave Alive: its exit with an exit code, a kill or the
destruction of its owner, or a user fault with its record. -/
inductive Cause where
  | exit (code : UInt32)
  | kill
  | fault (record : FaultRecord)
  deriving DecidableEq, Repr, Inhabited

/-- The exit reason of a cause. -/
def Cause.reason : Cause → Reason
  | .exit _ => .exited
  | .kill => .killed
  | .fault _ => .faulted

/-- The exit code of a cause, 0 for a process that did not exit. -/
def Cause.code : Cause → UInt32
  | .exit code => code
  | .kill | .fault _ => 0

/-- The fault record of a cause, none for a process that did not fault. -/
def Cause.record : Cause → Option FaultRecord
  | .fault record => some record
  | .exit _ | .kill => none

/-! ## The results of a query -/

/-- `lifecycle::Status`: the four results of `query`, by the values of their registers,
for the selector 0 and for the selector 1. -/
inductive Status where
  | state (state reason code cpu : UInt64)
  | fault (cause flags ec address : UInt64)
  deriving DecidableEq, Repr, Inhabited

/-- The value of a state in the result `state`. -/
def ProcessState.value : ProcessState → UInt64
  | .alive => 0
  | .dying => 1
  | .dead => 2

/-- The value of an exit reason in the result `reason`, 0 for a process without one. -/
def Reason.value : Option Reason → UInt64
  | none => 0
  | some .exited => 1
  | some .killed => 2
  | some .faulted => 3

/-- The results of the selector 1 for a fault record, the fixed empty record without one:
bit 0 of `flags` says that the record holds the bits of `EC`, and bit 1 that it holds an
address. -/
def Status.ofRecord : Option FaultRecord → Status
  | none => .fault 0 0 0 0
  | some r =>
    .fault r.cause ((if r.ec.isSome then 1 else 0) + if r.address.isSome then 2 else 0)
      ((r.ec.map (·.toUInt64)).getD 0) (r.address.getD 0)

/-! ## Errors -/

/-- The components whose states this specification puts together, and this component. -/
inductive Component where
  | objects
  | capabilities
  | budgetLedger
  | scheduler
  | ipc
  | waits
  | vm
  | addressSpace
  | lifecycle
  deriving DecidableEq, Repr, Inhabited

/-- `lifecycle::LifecycleError`: the errors of the error table of `Errors`, in its order,
with those of the waits, capabilities and objects components that the entries return as
they are; `injectedFault`, of a fault-injection point of a test build (`Check and
execute`); and `broken`, a carrier. It is what an entry gives where the contract has every
step succeed and the state does not let it: an entry of the component that it names
refuses after the checks of this page have passed, or, for `lifecycle`, a process has no
thread, or its chain of children does not end. The contract has that never happen
(`Errors`, Totality), so it is no error of the table; it takes the place of a change that
no rule describes. -/
inductive Error where
  | invalidExitCode
  | invalidSelector
  /-- `InvalidBits` of the waits component. -/
  | invalidBits
  | invalidHandle
  | noCapability
  | staleHandle
  | wrongType
  | staleReference
  | wrongPool
  | permissionDenied
  | revocationPending
  | transferPending
  | notOwner
  | invalidState
  | watchCapacity
  | injectedFault
  | broken (component : Component)
  deriving DecidableEq, Repr, Inhabited

/-- The name of an error as the contracts write it. -/
def Error.name : Error → String
  | .invalidExitCode => "InvalidExitCode"
  | .invalidSelector => "InvalidSelector"
  | .invalidBits => "InvalidBits"
  | .invalidHandle => "InvalidHandle"
  | .noCapability => "NoCapability"
  | .staleHandle => "StaleHandle"
  | .wrongType => "WrongType"
  | .staleReference => "StaleReference"
  | .wrongPool => "WrongPool"
  | .permissionDenied => "PermissionDenied"
  | .revocationPending => "RevocationPending"
  | .transferPending => "TransferPending"
  | .notOwner => "NotOwner"
  | .invalidState => "InvalidState"
  | .watchCapacity => "WatchCapacity"
  | .injectedFault => "InjectedFault"
  | .broken _ => "Broken"

/-- The place of an error in the order of errors of the security model, as the last column
of the error table gives it: 2 the form of the register arguments, 3 handle resolution, 4
rights, 6 object state, 8 shared capacity. The operation number, 1, is a check of the
dispatch, no entry of this page reads a user buffer, 5, and no error of this page is one
of the caller's quota, 7. A fault and the carrier come after every place. -/
def Error.place : Error → Nat
  | .invalidExitCode | .invalidSelector | .invalidBits => 2
  | .invalidHandle | .noCapability | .staleHandle | .wrongType | .staleReference
  | .wrongPool => 3
  | .permissionDenied => 4
  | .revocationPending | .transferPending | .notOwner | .invalidState => 6
  | .watchCapacity => 8
  | .injectedFault | .broken _ => 9

/-- Of two errors, the one of the earlier place, and at the same place the first. -/
def Error.first (a b : Error) : Error := if b.place < a.place then b else a

/-- The values of two checks that both pass, or the error that decides: that of the one
that fails and, when both fail, that of the earlier place, and at the same place that of
the first (`Death notifications`, The call). -/
def both : Except Error α → Except Error β → Except Error (α × β)
  | .ok a, .ok b => .ok (a, b)
  | .error e, .error f => .error (e.first f)
  | .error e, .ok _ => .error e
  | .ok _, .error f => .error f

/-- An error of the resolution of a reference by the objects component: `WrongPool` and
`StaleReference` as themselves. A resolution gives no other. -/
def Error.ofResolve : ObjectError → Error
  | .wrongPool => .wrongPool
  | .staleReference => .staleReference
  | .invalidConfiguration | .insufficientMemory | .quotaExceeded | .poolExhausted
  | .invalidState | .writeSetFull | .injectedFault => .broken .objects

/-- An error of a lookup of the capabilities component: the eight that the checks of a
lookup give, as themselves. A lookup gives no other. -/
def Error.ofLookup : CapabilityError → Error
  | .invalidHandle => .invalidHandle
  | .noCapability => .noCapability
  | .staleHandle => .staleHandle
  | .wrongType => .wrongType
  | .staleReference => .staleReference
  | .permissionDenied => .permissionDenied
  | .revocationPending => .revocationPending
  | .transferPending => .transferPending
  | .invalidConfiguration | .invalidRights | .invalidSlot | .wrongPool | .transferGone
  | .invalidBadge | .slotOccupied | .generationExhausted | .depthExceeded
  | .object _ => .broken .capabilities

/-! ## Plans and steps -/

/-- A plan that a step of a destruction gives (`Terms`, Plan), as what it does: the
release plan of an ASID, which invalidates its TLB entries; the write plan of the reset of
the lower tables of a process, by the number of its tables in use, each of which it
zeroes; and the zero plan of a frame of the page pool. -/
inductive Plan where
  | release (asid : Nat)
  | reset (tables : Nat)
  | zero (frame : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- `lifecycle::Step`, what an entry gives the dispatch of the core (`Terms`, Step): a
plan to execute; `Again`, the end of a step of a long operation, whose progress is stored
and which has no result yet; the end of the operation, whose result carries no value; that
the calling thread does not return, so that there is no result; or `Halt`, the halt of the
system. -/
inductive Step where
  | plan (p : Plan)
  | again
  | done
  | noReturn
  | halt
  deriving DecidableEq, Repr, Inhabited

/-- The fault-injection point of an entry in a test build: `InjectedFault` when it is
armed, where the call would otherwise succeed (`Check and execute`). -/
def inject (armed : Bool) : Except Error Unit := if armed then .error .injectedFault else .ok ()

/-- What an entry with a fault-injection point gives, `r` being what it gives without
one. -/
def injected (armed : Bool) (r : Except Error α) : Except Error α := do
  let a ← r
  inject armed
  pure a

end Krepi.Spec.Lifecycle
