module

public import Krepi.Spec.Capabilities.Basic
public import Krepi.Spec.BudgetLedger.Composed

/-!
# IPC: errors, outcomes, messages, results and widths

The values that every part of the specification of the `ipc` component
shares, as its contract (`docs/domains/ipc-waits/ipc/contract.md`) states
them:

- the errors of the error table, in its order (`Errors`): those of this
  component and those of the objects, capabilities, waits and budget-ledger
  components that its entries return as they are, with the two errors
  `GenerationExhausted` apart, that of a retired slot of a table and that of
  an exhausted wait generation; and the place of each in the order of errors
  of the security model, which decides between two failed lookups of a call;
- the errors that an entry of another component meets in the write phase of
  an entry of this one, which the contract has never happen (`Check and
  execute`, Reads that decide the effect) and which are carried as they are;
- the outcomes of a call and of a receive (`Terms`, Outcome) and the status
  of a result (`Results`);
- the message of two words (`Terms`, Message) and the six result registers
  `x0` to `x5` (`Results`);
- the transfer that a call names and the transfer that a queued call keeps
  (`Capability transfer`);
- the state of the call of a thread (`Replies`) and the results of the
  entries;
- the thread and the process of the running thread, which a composer passes.

The kinds, object references and owners are those of the objects component
(`Krepi.Spec.Objects`), the handles, entry references, rights and modes
those of the capabilities component (`Krepi.Spec.Capabilities`), and the
contexts, loans and their depth those of the budget-ledger component
(`Krepi.Spec.BudgetLedger`).

Machine widths are explicit where a value crosses an entry: words,
deadlines, times, badges, handles, rights masks, slots and reply
generations are `UInt64`, as are the wait generations of the waits
component. Inside a definition arithmetic is on `Nat`, which does not wrap,
and every rule that compares with a power of two compares the exact value.
The numeric values of the statuses and the positions of the values in the
result registers belong to the ABI inventory; the status of `x0` is a value
of `IpcStatus` here, and the values take `x1` to `x5` in the order in which
the results table lists them.
-/

@[expose] public section

namespace Krepi.Spec.Ipc

open Krepi.Spec.Objects (ObjectRef ObjectError)
open Krepi.Spec.Capabilities (CapabilityError EntryRef TransferMode)

/-! ## Constants -/

/-- `ipc::MESSAGE_WORDS` = 2: the words of 64 bits that a call carries to its
receiver and a reply back to its caller (`Terms`, Message). -/
def MESSAGE_WORDS : Nat := 2

/-- The largest reply generation and the largest wait generation,
$2^{64} - 1$: a call at it is refused (`Replies`, Exhaustion; the waits
contract, Wait records). -/
def GENERATION_LIMIT : Nat := 2 ^ 64 - 1

/-- The rights of a reply capability, REPLY alone (`Terms`, Reply
capability). -/
def REPLY_RIGHTS : UInt64 := 1

/-! ## Errors -/

/-- `ipc::IpcError`: the errors of the error table of `Errors`, in its order,
with the two errors `GenerationExhausted` apart, and three carriers. The
carriers hold an error of an entry of the objects component, the
capabilities component or the composed layer of the budget-ledger component
that an entry meets in its write phase, which the contract has never happen
(`Check and execute`). On the states that the kernel reaches, the
invariants of the composition exclude them; this specification does not
state those invariants, and a state where the invariants of this component
hold may still give one. -/
inductive IpcError where
  | invalidRights
  | selfTransfer
  | invalidSlot
  | sameSlot
  | invalidHandle
  | noCapability
  | staleHandle
  | wrongType
  | wrongPool
  | staleReference
  | permissionDenied
  | revocationPending
  | transferPending
  | notReceiver
  | replyPending
  | slotOccupied
  /-- `GenerationExhausted` of the capabilities component: a slot of a table
  that has retired. -/
  | slotGenerationExhausted
  | replyExhausted
  | selfCall
  | cycle
  /-- `GenerationExhausted` of the waits component: a wait generation at
  $2^{64} - 1$. -/
  | waitGenerationExhausted
  | replyGone
  | depthExceeded
  | loanDepth
  | object (e : ObjectError)
  | capability (e : CapabilityError)
  | ledger (e : BudgetLedger.StepError)
  deriving DecidableEq, Repr, Inhabited

/-- The name of an error as the contracts write it. -/
def IpcError.name : IpcError → String
  | .invalidRights => "InvalidRights"
  | .selfTransfer => "SelfTransfer"
  | .invalidSlot => "InvalidSlot"
  | .sameSlot => "SameSlot"
  | .invalidHandle => "InvalidHandle"
  | .noCapability => "NoCapability"
  | .staleHandle => "StaleHandle"
  | .wrongType => "WrongType"
  | .wrongPool => "WrongPool"
  | .staleReference => "StaleReference"
  | .permissionDenied => "PermissionDenied"
  | .revocationPending => "RevocationPending"
  | .transferPending => "TransferPending"
  | .notReceiver => "NotReceiver"
  | .replyPending => "ReplyPending"
  | .slotOccupied => "SlotOccupied"
  | .slotGenerationExhausted => "GenerationExhausted"
  | .replyExhausted => "ReplyExhausted"
  | .selfCall => "SelfCall"
  | .cycle => "Cycle"
  | .waitGenerationExhausted => "GenerationExhausted"
  | .replyGone => "ReplyGone"
  | .depthExceeded => "DepthExceeded"
  | .loanDepth => "LoanDepth"
  | .object e => e.name
  | .capability e => e.name
  | .ledger _ => "Ledger"

/-- The place of an error in the order of errors of the security model, as
the last column of the error table gives it: 2 the form of the register
arguments, 3 handle resolution, 4 rights, 6 object state, 8 shared capacity;
the carriers come after every place. When the two lookups of a call fail,
the error of the earlier place decides (`Calls and receives`, check 2). -/
def IpcError.place : IpcError → Nat
  | .invalidRights | .selfTransfer | .invalidSlot | .sameSlot => 2
  | .invalidHandle | .noCapability | .staleHandle | .wrongType | .wrongPool
  | .staleReference => 3
  | .permissionDenied => 4
  | .revocationPending | .transferPending | .notReceiver | .replyPending | .slotOccupied
  | .slotGenerationExhausted | .replyExhausted | .selfCall | .cycle
  | .waitGenerationExhausted | .replyGone => 6
  | .depthExceeded | .loanDepth => 8
  | .object _ | .capability _ | .ledger _ => 9

/-- An error of the objects component as the entries return it: `WrongPool`
and `StaleReference` as themselves, every other one carried. -/
def IpcError.ofObject : ObjectError → IpcError
  | .wrongPool => .wrongPool
  | .staleReference => .staleReference
  | e => .object e

/-- An error of a check of the capabilities component as the entries return
it: the errors of the IPC error table as themselves, every other one
carried. -/
def IpcError.ofCapability : CapabilityError → IpcError
  | .invalidRights => .invalidRights
  | .invalidSlot => .invalidSlot
  | .invalidHandle => .invalidHandle
  | .noCapability => .noCapability
  | .staleHandle => .staleHandle
  | .wrongType => .wrongType
  | .wrongPool => .wrongPool
  | .staleReference => .staleReference
  | .permissionDenied => .permissionDenied
  | .revocationPending => .revocationPending
  | .transferPending => .transferPending
  | .slotOccupied => .slotOccupied
  | .generationExhausted => .slotGenerationExhausted
  | .depthExceeded => .depthExceeded
  | e => .capability e

/-- Of two errors, the one of the earlier place, and at the same place the
first. -/
def IpcError.first (a b : IpcError) : IpcError := if b.place < a.place then b else a

/-! ## Messages, outcomes and results -/

/-- The message of two words, `MESSAGE_WORDS` = 2 (`Terms`, Message). -/
structure Words where
  w0 : UInt64
  w1 : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- The outcome that `settle` takes (`Settlement of a call`): `Timeout`,
`Cancelled`, or `Revoked` with the entry that `waits::revoked` names. -/
inductive SettleOutcome where
  | timeout
  | cancelled
  | revoked (entry : EntryRef)
  deriving DecidableEq, Repr, Inhabited

/-- The status of a result in `x0` (`Results`): success, the outcomes
`Timeout`, `Revoked` and `PeerClosed`, and the error of a refused delivery,
`StaleReference` or `LoanDepth`, as the outcome of a queued call. `Cancelled`
writes no result. Their numeric values belong to the ABI inventory. -/
inductive IpcStatus where
  | success
  | timeout
  | revoked
  | peerClosed
  | refused (e : IpcError)
  deriving DecidableEq, Repr, Inhabited

/-- The six result registers, `x0` to `x5` (`Results`): the status and five
values, every register that a result does not use 0. -/
structure Results where
  x0 : IpcStatus
  x1 : UInt64
  x2 : UInt64
  x3 : UInt64
  x4 : UInt64
  x5 : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- The results of a status without values: an outcome or a reply. -/
def Results.status (st : IpcStatus) : Results := ⟨st, 0, 0, 0, 0, 0⟩

/-- The results of a call ended by its reply: success and the two words of
the reply. -/
def Results.replied (w : Words) : Results := ⟨.success, w.w0, w.w1, 0, 0, 0⟩

/-- The results of a receive ended by a delivery: success, the handle of the
reply capability, the badge, the two words of the call and the handle of the
transferred capability, 0 without one. -/
def Results.received (reply badge : UInt64) (w : Words) (transfer : UInt64) : Results :=
  ⟨.success, reply, badge, w.w0, w.w1, transfer⟩

/-- The results that a settlement with an outcome writes, none for
`Cancelled`, which writes none. -/
def SettleOutcome.results : SettleOutcome → Option Results
  | .timeout => some (.status .timeout)
  | .cancelled => none
  | .revoked _ => some (.status .revoked)

/-- The entry that a settlement with `Revoked` records as the pause, none for
the other outcomes. -/
def SettleOutcome.pause : SettleOutcome → Option EntryRef
  | .revoked e => some e
  | _ => none

/-- Whether a settlement with the outcome makes its thread ready: not for
`Cancelled`, whose thread is removed, nor for `Revoked`, whose thread is
paused. -/
def SettleOutcome.wakes : SettleOutcome → Bool
  | .timeout => true
  | _ => false

/-! ## Transfers -/

/-- The transfer that a call names (`Calls and receives`, The call): the
handle of a source in the caller's table, the requested rights and the mode.
-/
structure TransferArg where
  source : UInt64
  rights : UInt64
  mode : TransferMode
  deriving DecidableEq, Repr, Inhabited

/-- The transfer that a queued call keeps in its reply record (`Replies`): the
entry reference of its source, the requested rights and the mode. -/
structure QueuedTransfer where
  source : EntryRef
  rights : UInt64
  mode : TransferMode
  deriving DecidableEq, Repr, Inhabited

/-! ## Calls and the results of the entries -/

/-- `ipc::CallState`: the state of the call of a thread in its reply record,
none, queued or delivered (`Replies`). -/
inductive CallState where
  | none
  | queued
  | delivered
  deriving DecidableEq, Repr, Inhabited

/-- What `call` gives: the caller's results at once, for a call that ends at
once with `Timeout` or `PeerClosed`, or the block of the caller, whose
results the end of its wait writes. -/
inductive CallReturn where
  | ended (r : Results)
  | blocked
  deriving DecidableEq, Repr, Inhabited

/-- What `receive` gives: the results of its return, for a receive that ends
at once or takes a call, or the block of the receiver. -/
inductive ReceiveReturn where
  | results (r : Results)
  | blocked
  deriving DecidableEq, Repr, Inhabited

/-- What `settle` and `reply_deleted` give: `settled`, or `none` without a
write. -/
inductive SettleResult where
  | settled
  | none
  deriving DecidableEq, Repr, Inhabited

/-- What `drain_step` gives: `more` after a settlement, or `drained` with the
reference of the bound thread, without a write (`Release and peer closure`).
-/
inductive DrainResult where
  | more
  | drained (bound : ObjectRef)
  deriving DecidableEq, Repr, Inhabited

/-- The running thread that makes a call, a receive or a reply: the reference
of the thread and the reference of its process, whose capability table holds
its handles. The composer passes both: the caller of a system call is the
current thread, and its process is the process of the table that the
dispatch component names (`Terms`, Caller and receiver). -/
structure Party where
  thread : ObjectRef
  process : ObjectRef
  deriving DecidableEq, Repr, Inhabited

/-- Whether a deadline has passed at `now`: it is not 0 and not later than
`now` (`Calls and receives`; `Determinism`, Expiry first). -/
def passed (deadline now : UInt64) : Bool := deadline != 0 && deadline.toNat ≤ now.toNat

end Krepi.Spec.Ipc
