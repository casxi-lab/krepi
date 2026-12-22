module

public import Krepi.Spec.Capabilities.Basic

/-!
# Waits: errors, kinds, outcomes, results and reports

The values that every part of the specification of the `waits` component
shares, as its contract (`docs/domains/ipc-waits/waits/contract.md`) states
them:

- the errors of the error table, in its order (`Errors`), those of the
  lookups of the capabilities component and of the references of the objects
  component among them, which the entries return as they are;
- the kinds of a wait and the forms of its result registers (`Wait
  records`);
- the outcomes that a completion takes and the status, the values and the
  form of the results that it writes (`Terms`, Outcome; `Wait records`,
  Completion and The result registers), with the report of a wait set
  (`Wait sets`);
- the kind of a source and what the check of a source gives (`Wait sets`,
  Registrations and Add);
- the results of the entries, and the caller and the targets that they take
  (`Entry points`);
- `passed`, whether a deadline has passed at `now` (`Terms`, Deadline), and
  `WAIT_SET_SOURCES` = 4.

The object references are those of the objects component
(`Krepi.Spec.Objects`), the handles and the entry references those of the
capabilities component (`Krepi.Spec.Capabilities`).

Machine widths are explicit where a value crosses an entry: handles, bits,
positions, deadlines, times and generations are `UInt64`. Inside a
definition arithmetic is on `Nat`, which does not wrap, and every rule that
compares with a power of two compares the exact value. The numeric values
of the statuses and the registers of the values belong to the ABI inventory:
a result is here a status with its values, and the two sets of a report are
lists of positions in ascending order.
-/

@[expose] public section

namespace Krepi.Spec.Waits

open Krepi.Spec.Objects (ObjectRef ObjectError)
open Krepi.Spec.Capabilities (CapabilityError EntryRef)

/-! ## Constants -/

/-- `waits::WAIT_SET_SOURCES` = 4: the positions of the wait set of a thread,
0 to 3 (`Wait sets`, Registrations). -/
def WAIT_SET_SOURCES : Nat := 4

/-- The positions of a wait set in ascending order. -/
def positions : List Nat := List.range WAIT_SET_SOURCES

/-- The largest wait generation, $2^{64} - 1$: a wait that would block at it is
refused (`Wait records`, Beginning). -/
def GENERATION_LIMIT : Nat := 2 ^ 64 - 1

/-! ## Errors -/

/-- `waits::WaitsError`: the errors of the error table of `Errors`, in its
order, with the errors of a lookup and of a reference in the places that the
capabilities and objects contracts give them. `NotReceiver` is an error of
the IPC component, which the composed operation `wait_set_add` returns and
no entry of this component does. `capability` carries every other error of
the capabilities and objects components: a lookup and the resolution of a
reference, the only entries of those components that this one calls, give
none of them, so no entry gives it. -/
inductive WaitsError where
  | invalidBits
  | invalidPosition
  | invalidHandle
  | noCapability
  | staleHandle
  | wrongType
  | wrongPool
  | staleReference
  | permissionDenied
  | revocationPending
  | transferPending
  | duplicateSource
  | positionOccupied
  | positionEmpty
  | emptyWaitSet
  | generationExhausted
  | invalidState
  | capability (e : CapabilityError)
  deriving DecidableEq, Repr, Inhabited

/-- The name of an error as the contracts write it. -/
def WaitsError.name : WaitsError → String
  | .invalidBits => "InvalidBits"
  | .invalidPosition => "InvalidPosition"
  | .invalidHandle => "InvalidHandle"
  | .noCapability => "NoCapability"
  | .staleHandle => "StaleHandle"
  | .wrongType => "WrongType"
  | .wrongPool => "WrongPool"
  | .staleReference => "StaleReference"
  | .permissionDenied => "PermissionDenied"
  | .revocationPending => "RevocationPending"
  | .transferPending => "TransferPending"
  | .duplicateSource => "DuplicateSource"
  | .positionOccupied => "PositionOccupied"
  | .positionEmpty => "PositionEmpty"
  | .emptyWaitSet => "EmptyWaitSet"
  | .generationExhausted => "GenerationExhausted"
  | .invalidState => "InvalidState"
  | .capability e => e.name

/-- An error of a lookup of the capabilities component as the entries return
it: the errors of the error table as themselves, every other one carried. -/
def WaitsError.ofCapability : CapabilityError → WaitsError
  | .invalidHandle => .invalidHandle
  | .noCapability => .noCapability
  | .staleHandle => .staleHandle
  | .wrongType => .wrongType
  | .wrongPool => .wrongPool
  | .staleReference => .staleReference
  | .permissionDenied => .permissionDenied
  | .revocationPending => .revocationPending
  | .transferPending => .transferPending
  | e => .capability e

/-- An error of the resolution of a reference by the objects component as the
entries return it: `WrongPool` and `StaleReference` as themselves. -/
def WaitsError.ofObject (e : ObjectError) : WaitsError := .ofCapability (.ofObject e)

/-- Whether a result of an entry is not an error. -/
def isOk : Except ε α → Bool
  | .ok _ => true
  | .error _ => false

/-! ## Waits -/

/-- The kind of a wait (`Wait records`): none; a wait of this page, on a
notification, on the wait set of the thread or a sleep; or a wait of the IPC
component, a call or a receive. -/
inductive WaitKind where
  | none
  | notification
  | call
  | receive
  | waitSet
  | sleep
  deriving DecidableEq, Repr, Inhabited

/-- The kind of a wait of the IPC component, which `begin` takes. -/
inductive IpcWait where
  | call
  | receive
  deriving DecidableEq, Repr, Inhabited

/-- The kind of the record of a wait of the IPC component. -/
def IpcWait.kind : IpcWait → WaitKind
  | .call => .call
  | .receive => .receive

/-- The form of the result registers that a completion writes (`Wait records`,
`form`): two, `x0` and `x1`, or six, `x0` to `x5`. -/
inductive Form where
  | two
  | six
  deriving DecidableEq, Repr, Inhabited

/-- The form of the operation that begins a wait of the kind, which the ABI
inventory gives: a wait on a notification and a sleep give an outcome with at
most one value, so theirs is two; a wait on a wait set gives an outcome with
two sets, and a call and a receive up to five values, so theirs is six. This
definition alone fixes the form of each operation here. -/
def WaitKind.form : WaitKind → Form
  | .call | .receive | .waitSet => .six
  | .none | .notification | .sleep => .two

/-- Whether a deadline has passed at `now`: it is not 0 and not later than
`now` (`Terms`, Deadline). -/
def passed (deadline now : UInt64) : Bool := deadline != 0 && deadline.toNat ≤ now.toNat

/-! ## Results -/

/-- The report of a wait set (`Terms`, Report): its ready set and its removed
set, each the positions in ascending order. -/
structure Report where
  ready : List Nat
  removed : List Nat
  deriving DecidableEq, Repr, Inhabited

/-- The error of a refused delivery, with which the IPC component completes a
queued call (the IPC contract, Results): the object of the source of its
transfer has been released, or the depth of its loan would exceed the
limit. -/
inductive DeliveryError where
  | staleReference
  | loanDepth
  deriving DecidableEq, Repr, Inhabited

/-- The status of a result in `x0`: success, the outcomes `Timeout`,
`PeerClosed` and `Revoked`, or the error of a refused delivery. `Cancelled`
writes no result. -/
inductive Status where
  | success
  | timeout
  | peerClosed
  | revoked
  | refused (e : DeliveryError)
  deriving DecidableEq, Repr, Inhabited

/-- The values of a result after its status: none, every register 0; the bits
of a wait on a notification; the report of a wait set; or the five values
that the IPC component gives for a call or a receive. The registers that a
value does not use are 0. -/
inductive Values where
  | none
  | bits (b : UInt64)
  | report (r : Report)
  | registers (x1 x2 x3 x4 x5 : UInt64)
  deriving DecidableEq, Repr, Inhabited

/-- The results of a wait: its status and its values. -/
structure Results where
  status : Status
  values : Values
  deriving DecidableEq, Repr, Inhabited

/-- The results of a status without values. -/
def Results.only (st : Status) : Results := ⟨st, .none⟩

/-- The outcome that a composer passes to `complete` (`Wait records`,
Completion): success with its values, which for a sleep are none; `Timeout`;
`PeerClosed`; the error of a refused delivery of the IPC component;
`Revoked`, with the entry and the positions that `revoked` gives; and
`Cancelled`, the kill of a thread that waits in a call or a receive. -/
inductive Outcome where
  | success (v : Values)
  | timeout
  | peerClosed
  | refused (e : DeliveryError)
  | revoked (entry : EntryRef) (removed : List Nat)
  | cancelled
  deriving DecidableEq, Repr, Inhabited

/-- The entry that a completion records as the pause of its thread: that of
`Revoked`, none for the other outcomes. -/
def Outcome.pause : Outcome → Option EntryRef
  | .revoked e _ => some e
  | _ => none

/-- Whether a completion gives its thread to the composer to make ready: not
for `Revoked`, whose thread is paused, nor for `Cancelled`, whose thread never
runs again. -/
def Outcome.wakes : Outcome → Bool
  | .revoked _ _ | .cancelled => false
  | _ => true

/-! ## Sources -/

/-- The kind of a source of a wait set (`Wait sets`, Registrations). -/
inductive SourceKind where
  | notification
  | endpoint
  deriving DecidableEq, Repr, Inhabited

/-- What `check_source` gives and a registration records: the kind of the
source, the reference of its object and the entry reference of the
capability through which it is registered. -/
structure Source where
  kind : SourceKind
  object : ObjectRef
  entry : EntryRef
  deriving DecidableEq, Repr, Inhabited

/-! ## Callers, targets and what the entries give -/

/-- The running thread that calls an operation: the reference of the thread
and the reference of its process, whose capability table holds its handles.
The composer passes both: the caller of a system call is the current thread,
and its process is the process of the table that the dispatch names. -/
structure Party where
  thread : ObjectRef
  process : ObjectRef
  deriving DecidableEq, Repr, Inhabited

/-- The target of a signal (`Notifications`, Signal): a handle of the caller,
or for the signals of the kernel the reference of a notification. -/
inductive SignalTarget where
  | handle (p : Party) (h : UInt64)
  | reference (r : ObjectRef)
  deriving DecidableEq, Repr, Inhabited

/-- The object that `drain` drains (`Revocation and release`, Release by the
destruction of the owner): a notification, or an endpoint with the thread
that it is bound to. -/
inductive DrainTarget where
  | notification (r : ObjectRef)
  | endpoint (r : ObjectRef) (bound : ObjectRef)
  deriving DecidableEq, Repr, Inhabited

/-- What `wait`, `sleep` and `wait_set_wait` give: the results of a call that
returns at once, or the block of the caller, whose results its completion
writes. -/
inductive WaitReturn where
  | results (r : Results)
  | blocked
  deriving DecidableEq, Repr, Inhabited

/-- What `first_deadline` gives for the first wait of the deadline table: its
thread, its generation, its deadline and its kind (`Deadlines and sleep`, The
deadline table). -/
structure Expiry where
  thread : ObjectRef
  generation : UInt64
  deadline : UInt64
  kind : WaitKind
  deriving DecidableEq, Repr, Inhabited

/-- What `revoked` gives for a wait that goes through the subtree of a
revocation: the generation of the wait, the first entry of the wait that lies
in the subtree, and for a wait set the positions whose entries lie in it
(`Revocation and release`, The scan). -/
structure Revocation where
  generation : UInt64
  entry : EntryRef
  positions : List Nat
  deriving DecidableEq, Repr, Inhabited

end Krepi.Spec.Waits
