module

public import Krepi.Spec.Ipc.Composed

/-!
# IPC: witnesses

Theorems that witness that the specification of the `ipc` component is not
vacuous: for each of the nine functions of the entry table of its contract
(`docs/domains/ipc-waits/ipc/contract.md`, `Entry points`), one input on
which it succeeds, with the values that it gives; and for each error that
the contract gives a function, one input on which it fails with that error.
Every expected value is a literal worked out from the contract, never
computed by the specification; a refused call gives its error and no
state, so the state before it is the state after it.

For each pair of consecutive checks of `call` and `receive` whose errors
differ, and within a check where the contract orders two errors, one more
witness gives an input that breaks both and states the error of the
earlier; so do `reply`, whose lookup comes before its check of the
generation, and `check_receiver`, whose resolution comes before its check of
the binding. Every such pair can hold together on one input: within check 5
of `receive`, `SlotOccupied` and the `GenerationExhausted` of a retired slot
cannot hold for one slot, since a filled slot is not retired, and the
witness takes them on the two slots. Within check 4 of `call` the contract
decides `SelfCall` first and walks only from another bound thread, so
`SelfCall` and `Cycle` are two cases of one check that never hold together
on one input; `callSelfCall` and `callCycle` give one each. The two
variants of the specification that reject every input or accept every
input are refuted by `notAlwaysRejecting` and `notAlwaysSucceeding`. Each
witness is proved by `decide +kernel`.

The inputs are the states of the composed witnesses
(`Krepi.Spec.Ipc.ComposedWitnesses`): the root's thread R and the threads A,
B and C in thread slots 0 to 3, their processes in process slots 1 to 3, and
the endpoints E0, E1 and E2 in endpoint slots 0 to 2, bound to B, C and A;
A's table holds E0 at slot 0 and E2 at slot 1, B's E0 at slot 0 and E1 at
slot 1, and C's E1 at slot 0, each with every right; `base` with no thread
running, `aRuns` with A running from 3, `aRunsBWaits` with B waiting in a
receive on E0, `aQueued` with A's call queued on E0, `bServes` with B serving
A's call delivered by its receive at 6, with the reply capability `2@1` in
B's table. Other inputs change one of them in the way that its docstring
says, some into states that no sequence of entries makes but that the
entries take: a reply or wait generation of $2^{64} - 1$, a source whose path
holds sixteen references, a loan at depth 8, a capability marked for
revocation or the source of a pending move, and a reply capability without
REPLY. Handles are written `<slot>@<g>` in the docstrings.
-/

@[expose] public section

namespace Krepi.Spec.Ipc.Witnesses

open Krepi.Spec.Ipc
open Krepi.Spec.Ipc.ComposedWitnesses (R A B C PA PB PC E0 E1 E2 pA pB pC H0 H1 caps0 ledgerBuilt
  base run after aRuns aRunsBWaits aDelivered aQueued bRunsAQueued bServes)
open Krepi.Spec.Objects (ObjectRef)
open Krepi.Spec.Capabilities (Entry EntryRef)

/-- Equality of two `Except` values, decided by their constructors and
payloads; Lean core has no such instance. -/
local instance instDecidableEqExcept {ε α : Type} [DecidableEq ε] [DecidableEq α] :
    DecidableEq (Except ε α)
  | .ok a, .ok b => if h : a = b then isTrue (h ▸ rfl) else isFalse fun e => h (Except.ok.inj e)
  | .error a, .error b =>
    if h : a = b then isTrue (h ▸ rfl) else isFalse fun e => h (Except.error.inj e)
  | .ok _, .error _ => isFalse nofun
  | .error _, .ok _ => isFalse nofun

/-! ## Inputs -/

/-- The error of a call that fails, none for one that succeeds. -/
def errOf : Except IpcError α → Option IpcError
  | .ok _ => none
  | .error e => some e

/-- Whether a call succeeds with a value that satisfies `p`. -/
def okWith (r : Except IpcError α) (p : α → Bool) : Bool :=
  match r with
  | .ok v => p v
  | .error _ => false

/-- A call that succeeds with a value that satisfies a predicate succeeds. -/
private theorem exists_of_okWith {r : Except IpcError α} {p : α → Bool}
    (h : okWith r p = true) : ∃ v, r = .ok v := by
  cases r with
  | ok v => exact ⟨v, rfl⟩
  | error e => simp [okWith] at h

/-- A call that fails with an error fails. -/
private theorem exists_of_errOf {r : Except IpcError α} {e : IpcError}
    (h : errOf r = some e) : r = .error e := by
  cases r with
  | ok v => simp [errOf] at h
  | error e' => simp only [errOf, Option.some.injEq] at h; subst h; rfl

/-- The words of the calls. -/
def W : Words := ⟨7, 8⟩

/-- The handles `2@1`, an empty slot of A and B before a delivery; `3@1`;
`4@1`, beyond the four slots of a table; `0@2`, of another generation; and
`2@2`. -/
def H2 : UInt64 := 65538
@[inherit_doc H2] def H3 : UInt64 := 65539
@[inherit_doc H2] def OUT : UInt64 := 65540
@[inherit_doc H2] def OLD : UInt64 := 131072
@[inherit_doc H2] def OLD2 : UInt64 := 131074

/-- A reference of no pool of the table, and stale references of E0 and A. -/
def FOREIGN : ObjectRef := ⟨9, 1, 1⟩
@[inherit_doc FOREIGN] def STALE_E0 : ObjectRef := ⟨3, 0, 2⟩
@[inherit_doc FOREIGN] def STALE_A : ObjectRef := ⟨2, 1, 2⟩

/-- The largest reply or wait generation, $2^{64} - 1$, and the largest
generation of a slot of a capability table, $2^{48} - 1$. -/
def GMAX : UInt64 := 18446744073709551615
@[inherit_doc GMAX] def SLOT_GMAX : UInt64 := 281474976710655

/-- B running from 1 with the endpoints initialized. -/
def bRuns : State := run base 2 1

/-- The state with the reply generation of thread slot `i` set to `g`. -/
def replyGen (s : State) (i : Nat) (g : UInt64) : State :=
  s.modifyReply i fun x => { x with generation := g }

/-- The state with the wait generation of thread slot `i` set to `g`. -/
def waitGen (s : State) (i : Nat) (g : UInt64) : State :=
  s.modifyWait i fun w => { w with generation := g }

/-- The state with the entry of slot `i` of the table of process slot `p`
changed by `f`. -/
def withEntry (s : State) (p i : Nat) (f : Entry → Entry) : State :=
  match s.caps.entry? p i with
  | some e => { s with caps := s.caps.setEntry p i (f e) }
  | none => s

/-- The state with the capabilities state changed by an entry of the
capabilities component that succeeds, or as it was. -/
def withCaps (s : State)
    (f : Capabilities.State → Except Capabilities.CapabilityError (Capabilities.State × UInt64)) :
    State :=
  match f s.caps with
  | .ok (c, _) => { s with caps := c }
  | .error _ => s

/-- The state with endpoint slot `i` released, as the destruction of its
owner releases it. -/
def releaseEndpoint (s : State) (i : Nat) : State :=
  let t := s.caps.objects
  match t.slot? .endpoint i with
  | some sl =>
    match Objects.ObjectTable.releaseCopy .endpoint ⟨3, UInt32.ofNat i, sl.generation⟩ sl
        (t.counts .endpoint) with
    | .ok (sl', c') =>
      let t' := (t.setSlot .endpoint i sl').setCounts .endpoint c'
      { s with caps := { s.caps with objects := t' } }
    | .error _ => s
  | none => s

/-- The state with the thread slot of `r` released in both object tables, as
the reap of its process releases it. -/
def reap (s : State) (r : ObjectRef) : State :=
  match BudgetLedger.releaseThread s.caps.objects r,
      BudgetLedger.releaseThread s.ledger.state.table r with
  | .ok t, .ok t' =>
    { s with caps := { s.caps with objects := t },
             ledger := { s.ledger with state := { s.ledger.state with table := t' } } }
  | _, _ => s

/-- The state with the budget record of thread slot `i` on a context that
the root lent at depth `d`. -/
def lentAtDepth (s : State) (i d : Nat) : State :=
  let st := s.ledger.state
  let st' := st.setRecord i { st.recordAt i with source := some ⟨R, d⟩ }
  { s with ledger := { s.ledger with state := st' } }

/-- A[0], the entry of E0 in A's table, by its reference. -/
def A0 : EntryRef := ⟨1, 1, 0, 1⟩

/-- `aRuns` with A[1], the capability to E2, holding a path of sixteen
references. -/
def deepA : State := withEntry aRuns 1 1 fun e => { e with path := List.replicate 16 A0 }

/-- `aRunsBWaits` with the path of sixteen references at A[1] and A on a
context lent at depth 8. -/
def deepLentA : State :=
  lentAtDepth (withEntry aRunsBWaits 1 1 fun e => { e with path := List.replicate 16 A0 }) 1 8

/-- `aRuns` with A[2] derived from `0@1` with RECEIVE alone. -/
def aReceiveOnly : State := withCaps aRuns fun c => c.derive PA H0 2 2 0

/-- `bRuns` with B[2] derived from `0@1` with SEND alone. -/
def bSendOnly : State := withCaps bRuns fun c => c.derive PB H0 1 2 0

/-- The state with the entry of slot `i` of the table of process slot `p`
marked for revocation. -/
def marked (s : State) (p i : Nat) : State :=
  withEntry s p i fun e => { e with revocation := .removing }

/-- The state with the entry of slot `i` of the table of process slot `p`
the source of a pending move into C[3]. -/
def moving (s : State) (p i : Nat) : State :=
  withEntry s p i fun e => { e with moving := ⟨3, 1, 3, 1⟩ }

/-- `bRuns` with B[2] retired at $2^{48} - 1$. -/
def retiredB2 : State :=
  { bRuns with caps := bRuns.caps.setEntry 2 2 (.cleared .retired SLOT_GMAX 1) }

/-- B running from 5 with A's call queued on E0, and B holding E2, bound to
A, at slot 3 with every right: a call of B to E2 closes the cycle A, B. -/
def cycleB : State := withCaps bRunsAQueued fun c => c.install PB 3 .endpoint E2 15 0

/-- `bServes` after the timeout of A's delivered call at 7. -/
def servedEnded : State := after (bServes.settle A .timeout 7)

/-! ## Successes -/

/-- `init_endpoint` of E0 with B on the initial state: E0 bound to B, with an
empty queue and no receiver. -/
theorem initEndpointOk :
    okWith ((State.init caps0 ledgerBuilt).initEndpoint E0 B)
      (fun s => s.endpointAt 0 == ⟨B, none, none, none⟩) = true := by
  decide +kernel

/-- `call` of A through `0@1` with a copy of `1@1` with SEND while B waits:
delivered at once; B is ready with the reply capability `2@1`, the badge 0,
the words and the received capability `3@1`, and A's call is delivered. -/
theorem callOk :
    okWith (aRunsBWaits.call pA H0 W 0 (some ⟨H1, 1, .copy⟩) true 4) (fun (s, r) =>
      r == .blocked && (s.threadAt 2).results == some ⟨.success, 65538, 0, 7, 8, 65539⟩ &&
        (s.threadAt 2).run == .ready && (s.replyAt 1).call == .delivered) = true := by
  decide +kernel

/-- `receive` of B through `0@1` at 6 with A's call queued: the results of
its return, the reply capability `2@1`, the badge 0 and the words, and B
serves A. -/
theorem receiveOk :
    okWith (bRunsAQueued.receive pB H0 0 2 3 true 6) (fun (s, r) =>
      r == .results ⟨.success, 65538, 0, 7, 8, 0⟩ && (s.replyAt 2).serving == some 1 &&
        (s.endpointAt 0).first == none) = true := by
  decide +kernel

/-- `reply` of B through `2@1` with the words 5 and 6 at 7: success; A is
ready with the words, its reply generation is 2, and B's slot 2 is empty. -/
theorem replyOk :
    okWith (bServes.reply pB H2 ⟨5, 6⟩ 7) (fun (s, r) =>
      r == .status .success && (s.threadAt 1).results == some ⟨.success, 5, 6, 0, 0, 0⟩ &&
        (s.threadAt 1).run == .ready && (s.replyAt 1).generation == 2 &&
        (s.caps.view PB 2).state == .empty) = true := by
  decide +kernel

/-- `settle` of A's queued call with `Timeout` at 5: `settled`; A is ready
with `Timeout`, and E0's queue is empty. -/
theorem settleOk :
    okWith (aQueued.settle A .timeout 5) (fun (s, r) =>
      r == .settled && (s.threadAt 1).results == some (.status .timeout) &&
        (s.threadAt 1).run == .ready && (s.endpointAt 0).first == none) = true := by
  decide +kernel

/-- `reply_deleted` of A with the generation 1 of its delivered call at 5:
`settled`; A is ready with `PeerClosed` and its reply generation is 2. -/
theorem replyDeletedOk :
    okWith (aDelivered.replyDeleted A 1 5) (fun (s, r) =>
      r == .settled && (s.threadAt 1).results == some (.status .peerClosed) &&
        (s.replyAt 1).generation == 2) = true := by
  decide +kernel

/-- `drain_step` of E0 at 5 with A's call queued: `more`, A is ready with
`PeerClosed`; a second step gives `drained` with B. -/
theorem drainStepOk :
    okWith (aQueued.drainStep E0 5) (fun (s, r) =>
      r == .more && (s.threadAt 1).results == some (.status .peerClosed) &&
        okWith (s.drainStep E0 5) (·.2 == .drained B)) = true := by
  decide +kernel

/-- `check_receiver` of E0 with B, its bound thread: accepted. -/
theorem checkReceiverOk : base.checkReceiver E0 B = .ok () := by
  decide +kernel

/-- `has_call` of E0 with A's call queued: true; and of E1: false. -/
theorem hasCallOk : aQueued.hasCall E0 = .ok true ∧ aQueued.hasCall E1 = .ok false := by
  decide +kernel

/-! ## Rejections -/

/-- `init_endpoint` with a thread of no pool of the table. -/
theorem initEndpointWrongPool :
    errOf ((State.init caps0 ledgerBuilt).initEndpoint E0 FOREIGN) = some .wrongPool := by
  decide +kernel

/-- `init_endpoint` with A at generation 2. -/
theorem initEndpointStaleReference :
    errOf ((State.init caps0 ledgerBuilt).initEndpoint E0 STALE_A) = some .staleReference := by
  decide +kernel

/-- `call` with a transfer of the rights mask 0. -/
theorem callInvalidRights :
    errOf (aRuns.call pA H0 W 0 (some ⟨H1, 0, .copy⟩) true 4) = some .invalidRights := by
  decide +kernel

/-- `call` through `0@1` that moves `0@1`. -/
theorem callSelfTransfer :
    errOf (aRuns.call pA H0 W 0 (some ⟨H0, 1, .move⟩) true 4) = some .selfTransfer := by
  decide +kernel

/-- `call` through `4@1`, beyond the table. -/
theorem callInvalidHandle : errOf (aRuns.call pA OUT W 0 none true 4) = some .invalidHandle := by
  decide +kernel

/-- `call` through `2@1`, an empty slot. -/
theorem callNoCapability : errOf (aRuns.call pA H2 W 0 none true 4) = some .noCapability := by
  decide +kernel

/-- `call` through `0@2`, slot 0 holding a capability of generation 1. -/
theorem callStaleHandle : errOf (aRuns.call pA OLD W 0 none true 4) = some .staleHandle := by
  decide +kernel

/-- `call` of B through `2@1`, its reply capability. -/
theorem callWrongType : errOf (bServes.call pB H2 W 0 none true 7) = some .wrongType := by
  decide +kernel

/-- `call` through `1@1` after the release of E2. -/
theorem callStaleReference :
    errOf ((releaseEndpoint aRuns 2).call pA H1 W 0 none true 4) = some .staleReference := by
  decide +kernel

/-- `call` through `2@1`, derived with RECEIVE alone. -/
theorem callPermissionDenied :
    errOf (aReceiveOnly.call pA H2 W 0 none true 4) = some .permissionDenied := by
  decide +kernel

/-- `call` through `0@1` marked for revocation. -/
theorem callRevocationPending :
    errOf ((marked aRuns 1 0).call pA H0 W 0 none true 4) = some .revocationPending := by
  decide +kernel

/-- `call` through `0@1`, the source of a pending move. -/
theorem callTransferPending :
    errOf ((moving aRuns 1 0).call pA H0 W 0 none true 4) = some .transferPending := by
  decide +kernel

/-- `call` of A with its reply generation at $2^{64} - 1$. -/
theorem callReplyExhausted :
    errOf ((replyGen aRuns 1 GMAX).call pA H0 W 0 none true 4) = some .replyExhausted := by
  decide +kernel

/-- `call` of A through `1@1` to E2, bound to A. -/
theorem callSelfCall : errOf (aRuns.call pA H1 W 0 none true 4) = some .selfCall := by
  decide +kernel

/-- `call` of B to E2, bound to A, whose call to E0, bound to B, is queued. -/
theorem callCycle : errOf (cycleB.call pB H3 W 0 none true 6) = some .cycle := by
  decide +kernel

/-- `call` that would block A, with its wait generation at $2^{64} - 1$. -/
theorem callWaitGenerationExhausted :
    errOf ((waitGen aRuns 1 GMAX).call pA H0 W 0 none true 4) = some .waitGenerationExhausted := by
  decide +kernel

/-- `call` with a copy of `1@1`, whose path holds sixteen references. -/
theorem callDepthExceeded :
    errOf (deepA.call pA H0 W 0 (some ⟨H1, 1, .copy⟩) true 4) = some .depthExceeded := by
  decide +kernel

/-- `call` delivered at once to the waiting B by A on a context lent at depth
8. -/
theorem callLoanDepth :
    errOf ((lentAtDepth aRunsBWaits 1 8).call pA H0 W 0 none true 4) = some .loanDepth := by
  decide +kernel

/-- `receive` into the reply slot 4, beyond the table. -/
theorem receiveInvalidSlot : errOf (bRuns.receive pB H0 0 4 3 true 2) = some .invalidSlot := by
  decide +kernel

/-- `receive` into slot 2 for both. -/
theorem receiveSameSlot : errOf (bRuns.receive pB H0 0 2 2 true 2) = some .sameSlot := by
  decide +kernel

/-- `receive` through `4@1`, beyond the table. -/
theorem receiveInvalidHandle :
    errOf (bRuns.receive pB OUT 0 2 3 true 2) = some .invalidHandle := by
  decide +kernel

/-- `receive` through `2@1`, an empty slot. -/
theorem receiveNoCapability : errOf (bRuns.receive pB H2 0 2 3 true 2) = some .noCapability := by
  decide +kernel

/-- `receive` through `0@2`. -/
theorem receiveStaleHandle : errOf (bRuns.receive pB OLD 0 2 3 true 2) = some .staleHandle := by
  decide +kernel

/-- `receive` of B through `2@1`, its reply capability. -/
theorem receiveWrongType : errOf (bServes.receive pB H2 0 2 3 true 7) = some .wrongType := by
  decide +kernel

/-- `receive` through `0@1` after the release of E0. -/
theorem receiveStaleReference :
    errOf ((releaseEndpoint bRuns 0).receive pB H0 0 2 3 true 2) = some .staleReference := by
  decide +kernel

/-- `receive` through `2@1`, derived with SEND alone. -/
theorem receivePermissionDenied :
    errOf (bSendOnly.receive pB H2 0 1 3 true 2) = some .permissionDenied := by
  decide +kernel

/-- `receive` through `0@1` marked for revocation. -/
theorem receiveRevocationPending :
    errOf ((marked bRuns 2 0).receive pB H0 0 2 3 true 2) = some .revocationPending := by
  decide +kernel

/-- `receive` through `0@1`, the source of a pending move. -/
theorem receiveTransferPending :
    errOf ((moving bRuns 2 0).receive pB H0 0 2 3 true 2) = some .transferPending := by
  decide +kernel

/-- `receive` of A on E0, bound to B. -/
theorem receiveNotReceiver : errOf (aRuns.receive pA H0 0 2 3 true 4) = some .notReceiver := by
  decide +kernel

/-- `receive` of B while it serves A's call. -/
theorem receiveReplyPending :
    errOf (bServes.receive pB H0 0 2 3 true 7) = some .replyPending := by
  decide +kernel

/-- `receive` into the reply slot 1, which holds E1. -/
theorem receiveSlotOccupied : errOf (bRuns.receive pB H0 0 1 2 true 2) = some .slotOccupied := by
  decide +kernel

/-- `receive` into the reply slot 2, retired. -/
theorem receiveSlotGenerationExhausted :
    errOf (retiredB2.receive pB H0 0 2 3 true 2) = some .slotGenerationExhausted := by
  decide +kernel

/-- `receive` that would block B, with its wait generation at $2^{64} - 1$. -/
theorem receiveWaitGenerationExhausted :
    errOf ((waitGen bRuns 2 GMAX).receive pB H0 0 2 3 true 2) = some .waitGenerationExhausted := by
  decide +kernel

/-- `reply` through `4@1`. -/
theorem replyInvalidHandle : errOf (bServes.reply pB OUT W 7) = some .invalidHandle := by
  decide +kernel

/-- `reply` through `3@1`, an empty slot. -/
theorem replyNoCapability : errOf (bServes.reply pB H3 W 7) = some .noCapability := by
  decide +kernel

/-- `reply` through `2@2`. -/
theorem replyStaleHandle : errOf (bServes.reply pB OLD2 W 7) = some .staleHandle := by
  decide +kernel

/-- `reply` through `0@1`, an endpoint capability. -/
theorem replyWrongType : errOf (bServes.reply pB H0 W 7) = some .wrongType := by
  decide +kernel

/-- `reply` after the reap of A, its caller. -/
theorem replyStaleReference : errOf ((reap bServes A).reply pB H2 W 7) = some .staleReference := by
  decide +kernel

/-- `reply` through `2@1` without REPLY. -/
theorem replyPermissionDenied :
    errOf ((withEntry bServes 2 2 fun e => { e with rights := 0 }).reply pB H2 W 7) =
      some .permissionDenied := by
  decide +kernel

/-- `reply` through `2@1` marked for revocation. -/
theorem replyRevocationPending :
    errOf ((marked bServes 2 2).reply pB H2 W 7) = some .revocationPending := by
  decide +kernel

/-- `reply` through `2@1`, the source of a pending move. -/
theorem replyTransferPending :
    errOf ((moving bServes 2 2).reply pB H2 W 7) = some .transferPending := by
  decide +kernel

/-- `reply` after the timeout of A's call. -/
theorem replyReplyGone : errOf (servedEnded.reply pB H2 W 8) = some .replyGone := by
  decide +kernel

/-- `settle` of a thread of no pool of the table. -/
theorem settleWrongPool : errOf (aQueued.settle FOREIGN .timeout 5) = some .wrongPool := by
  decide +kernel

/-- `settle` of A at generation 2. -/
theorem settleStaleReference :
    errOf (aQueued.settle STALE_A .timeout 5) = some .staleReference := by
  decide +kernel

/-- `drain_step` of an endpoint of no pool of the table. -/
theorem drainStepWrongPool : errOf (aQueued.drainStep FOREIGN 5) = some .wrongPool := by
  decide +kernel

/-- `drain_step` of E0 at generation 2. -/
theorem drainStepStaleReference :
    errOf (aQueued.drainStep STALE_E0 5) = some .staleReference := by
  decide +kernel

/-- `check_receiver` of an endpoint of no pool of the table. -/
theorem checkReceiverWrongPool : errOf (base.checkReceiver FOREIGN B) = some .wrongPool := by
  decide +kernel

/-- `check_receiver` of E0 at generation 2. -/
theorem checkReceiverStaleReference :
    errOf (base.checkReceiver STALE_E0 B) = some .staleReference := by
  decide +kernel

/-- `check_receiver` of E0 with A. -/
theorem checkReceiverNotReceiver : errOf (base.checkReceiver E0 A) = some .notReceiver := by
  decide +kernel

/-- `has_call` of an endpoint of no pool of the table. -/
theorem hasCallWrongPool : errOf (aQueued.hasCall FOREIGN) = some .wrongPool := by
  decide +kernel

/-- `has_call` of E0 at generation 2. -/
theorem hasCallStaleReference : errOf (aQueued.hasCall STALE_E0) = some .staleReference := by
  decide +kernel

/-! ## The order of errors -/

/-- Check 1 of `call`: a move of `0@1` through `0@1` with the rights mask 0
gives `InvalidRights`. -/
theorem callInvalidRightsBeforeSelfTransfer :
    errOf (aRuns.call pA H0 W 0 (some ⟨H0, 0, .move⟩) true 4) = some .invalidRights := by
  decide +kernel

/-- Check 1 before check 2: the mask 0 through `4@1` gives `InvalidRights`. -/
theorem callTransferFormBeforeLookup :
    errOf (aRuns.call pA OUT W 0 (some ⟨H1, 0, .copy⟩) true 4) = some .invalidRights := by
  decide +kernel

/-- Within check 2: through the empty `3@1` with the source `4@1`, both at
the place of handle resolution, `NoCapability` of the endpoint; and through
`2@1`, with RECEIVE alone, with the source `3@1`, the `NoCapability` of the
source, of an earlier place than `PermissionDenied`. -/
theorem callEndpointBeforeSource :
    errOf (aReceiveOnly.call pA H3 W 0 (some ⟨OUT, 1, .copy⟩) true 4) = some .noCapability ∧
      errOf (aReceiveOnly.call pA H2 W 0 (some ⟨H3, 1, .copy⟩) true 4) = some .noCapability := by
  decide +kernel

/-- Check 2 before check 3: the reply generation at $2^{64} - 1$ through
`2@1` gives `NoCapability`. -/
theorem callLookupBeforeReplyExhausted :
    errOf ((replyGen aRuns 1 GMAX).call pA H2 W 0 none true 4) = some .noCapability := by
  decide +kernel

/-- Check 3 before check 4: the reply generation at $2^{64} - 1$ in a call
to E2, bound to A, gives `ReplyExhausted`. -/
theorem callReplyExhaustedBeforeSelfCall :
    errOf ((replyGen aRuns 1 GMAX).call pA H1 W 0 none true 4) = some .replyExhausted := by
  decide +kernel

/-- Check 4 before check 5: the call of B that closes the cycle, with B's
wait generation at $2^{64} - 1$, gives `Cycle`. -/
theorem callCycleBeforeWaitGeneration :
    errOf ((waitGen cycleB 2 GMAX).call pB H3 W 0 none true 6) = some .cycle := by
  decide +kernel

/-- Check 5 before check 6: A's wait generation at $2^{64} - 1$ with the
source of sixteen references gives `GenerationExhausted` of the waits
component. -/
theorem callWaitGenerationBeforeDepth :
    errOf ((waitGen deepA 1 GMAX).call pA H0 W 0 (some ⟨H1, 1, .copy⟩) true 4) =
      some .waitGenerationExhausted := by
  decide +kernel

/-- Within check 6: the source of sixteen references and the loan at depth 8
of a delivery at once give `DepthExceeded`. -/
theorem callDepthBeforeLoanDepth :
    errOf (deepLentA.call pA H0 W 0 (some ⟨H1, 1, .copy⟩) true 4) = some .depthExceeded := by
  decide +kernel

/-- Within check 1 of `receive`: slot 4 for both gives `InvalidSlot`. -/
theorem receiveInvalidSlotBeforeSameSlot :
    errOf (bRuns.receive pB H0 0 4 4 true 2) = some .invalidSlot := by
  decide +kernel

/-- Check 1 before check 2: slot 2 for both through `4@1` gives `SameSlot`. -/
theorem receiveSlotFormBeforeLookup :
    errOf (bRuns.receive pB OUT 0 2 2 true 2) = some .sameSlot := by
  decide +kernel

/-- Check 2 before check 3: A through `2@1`, an empty slot, gives
`NoCapability`. -/
theorem receiveLookupBeforeNotReceiver :
    errOf (aRuns.receive pA H2 0 2 3 true 4) = some .noCapability := by
  decide +kernel

/-- Check 3 before check 4: B, which serves A's call, on E1, bound to C,
gives `NotReceiver`. -/
theorem receiveNotReceiverBeforeReplyPending :
    errOf (bServes.receive pB H1 0 2 3 true 7) = some .notReceiver := by
  decide +kernel

/-- Check 4 before check 5: B, which serves A's call, into slots 1 and 2,
both filled, gives `ReplyPending`. -/
theorem receiveReplyPendingBeforeSlotOccupied :
    errOf (bServes.receive pB H0 0 1 2 true 7) = some .replyPending := by
  decide +kernel

/-- Within check 5: the reply slot 1, filled, with the retired transfer slot
2 gives `SlotOccupied`; the retired reply slot 2 with the filled transfer
slot 1 gives `GenerationExhausted` of the capabilities component. -/
theorem receiveReplySlotBeforeTransferSlot :
    errOf (retiredB2.receive pB H0 0 1 2 true 2) = some .slotOccupied ∧
      errOf (retiredB2.receive pB H0 0 2 1 true 2) = some .slotGenerationExhausted := by
  decide +kernel

/-- Check 5 before check 6: the filled reply slot 1 of a receive that would
block, with B's wait generation at $2^{64} - 1$, gives `SlotOccupied`. -/
theorem receiveSlotBeforeWaitGeneration :
    errOf ((waitGen bRuns 2 GMAX).receive pB H0 0 1 3 true 2) = some .slotOccupied := by
  decide +kernel

/-- The lookup of `reply` before its check of the generation: after the
timeout of A's call and the reap of A, `StaleReference`. -/
theorem replyStaleReferenceBeforeReplyGone :
    errOf ((reap servedEnded A).reply pB H2 W 8) = some .staleReference := by
  decide +kernel

/-- The resolution of `check_receiver` before its check of the binding: E0
at generation 2 with A gives `StaleReference`. -/
theorem checkReceiverStaleReferenceBeforeNotReceiver :
    errOf (base.checkReceiver STALE_E0 A) = some .staleReference := by
  decide +kernel

/-! ## The two variants -/

/-- **The variant that rejects every input is refuted.** Each function
succeeds on an input, by the success witnesses above. -/
theorem notAlwaysRejecting :
    (∃ s : State, ∃ e t v, s.initEndpoint e t = .ok v) ∧
    (∃ s : State, ∃ p h w d t sv n v, s.call p h w d t sv n = .ok v) ∧
    (∃ s : State, ∃ p h d rs ts sv n v, s.receive p h d rs ts sv n = .ok v) ∧
    (∃ s : State, ∃ p h w n v, s.reply p h w n = .ok v) ∧
    (∃ s : State, ∃ t o n v, s.settle t o n = .ok v) ∧
    (∃ s : State, ∃ c g n v, s.replyDeleted c g n = .ok v) ∧
    (∃ s : State, ∃ e n v, s.drainStep e n = .ok v) ∧
    (∃ s : State, ∃ e t v, s.checkReceiver e t = .ok v) ∧
    (∃ s : State, ∃ e b, s.hasCall e = .ok b) :=
  ⟨⟨_, _, _, exists_of_okWith initEndpointOk⟩,
    ⟨_, _, _, _, _, _, _, _, exists_of_okWith callOk⟩,
    ⟨_, _, _, _, _, _, _, _, exists_of_okWith receiveOk⟩,
    ⟨_, _, _, _, _, exists_of_okWith replyOk⟩, ⟨_, _, _, _, exists_of_okWith settleOk⟩,
    ⟨_, _, _, _, exists_of_okWith replyDeletedOk⟩, ⟨_, _, _, exists_of_okWith drainStepOk⟩,
    ⟨_, _, _, _, checkReceiverOk⟩, ⟨_, _, _, hasCallOk.1⟩⟩

/-- **The variant that accepts every input is refuted.** Each function fails
on an input, by the rejection witnesses above; `reply_deleted` has no error,
and its `none` changes nothing. -/
theorem notAlwaysSucceeding :
    (∃ s : State, ∃ e t er, s.initEndpoint e t = .error er) ∧
    (∃ s : State, ∃ p h w d t sv n er, s.call p h w d t sv n = .error er) ∧
    (∃ s : State, ∃ p h d rs ts sv n er, s.receive p h d rs ts sv n = .error er) ∧
    (∃ s : State, ∃ p h w n er, s.reply p h w n = .error er) ∧
    (∃ s : State, ∃ t o n er, s.settle t o n = .error er) ∧
    (∃ s : State, ∃ c g n, s.replyDeleted c g n = .ok (s, .none)) ∧
    (∃ s : State, ∃ e n er, s.drainStep e n = .error er) ∧
    (∃ s : State, ∃ e t er, s.checkReceiver e t = .error er) ∧
    (∃ s : State, ∃ e er, s.hasCall e = .error er) :=
  ⟨⟨_, _, _, _, exists_of_errOf initEndpointWrongPool⟩,
    ⟨_, _, _, _, _, _, _, _, _, exists_of_errOf callInvalidRights⟩,
    ⟨_, _, _, _, _, _, _, _, _, exists_of_errOf receiveInvalidSlot⟩,
    ⟨_, _, _, _, _, _, exists_of_errOf replyInvalidHandle⟩,
    ⟨_, _, _, _, _, exists_of_errOf settleWrongPool⟩,
    ⟨base, A, 1, 5, by decide +kernel⟩,
    ⟨_, _, _, _, exists_of_errOf drainStepWrongPool⟩,
    ⟨_, _, _, _, exists_of_errOf checkReceiverWrongPool⟩,
    ⟨_, _, _, exists_of_errOf hasCallWrongPool⟩⟩

end Krepi.Spec.Ipc.Witnesses
