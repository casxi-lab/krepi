module

public import Krepi.SpecTests.Ipc.Builder

/-!
# IPC: specification tests

The specification tests of the `ipc` component: for each requirement of
`docs/domains/ipc-waits/ipc/requirements.md`, IPC-R01 to IPC-R11, one input
that the specification must accept, with the result that it must give, and
one that it must reject, with the error or the outcome that it must give.
Each test is a proposition on concrete states and cases, and a theorem below
`Krepi.Proofs.Ipc.Stp` proves it. Each instantiates the criterion of its
requirement, the sentence of the requirement that begins "The criterion:",
and its docstring quotes the words of that sentence that it instantiates.

The expected results are literals written from the requirements and the
contract: results, handles, badges, sources of contexts, states of calls,
threads and slots, and the errors of `Errors`. None is computed by the
specification. A case runs its steps on a fixture of the builder: `F`, the
fixture of `src/ipc/tests/` (`ipcFixture`), with the threads A, B, S, D and O
in thread and process slots 1 to 5 at generation 1 and O's endpoint E in
endpoint slot 0, bound to S; or `F10`, of ten threads with nine endpoint
slots and tables of 4 slots, for a chain of nested calls (`lendChain`). An
entry by a thread first makes it the current thread. A refused entry gives
an error and no state, so the state before it is the state after it, and a
case whose step fails gives the error of that step.

The criteria of IPC-R08 and IPC-R10 name events of one transition: an
expiry in the same transition as another event is the settlement with
`Timeout` that the composer makes first, a step of its own; and the end of a
pause by revocation is the waits component's, so the test of IPC-R10 shows
the pause that the settlement records and the removal of the capability.
-/

@[expose] public section

namespace Krepi.SpecTests.Ipc

open Krepi.Spec
open Krepi.Spec.Objects (ObjectRef)
open Krepi.Spec.Ipc

/-! ## Cases -/

/-- The fixture of `src/ipc/tests/`. -/
def F : State := ipcFixture.toOption.getD default

/-- The fixture of ten threads for a chain of nested calls. -/
def F10 : State := fixture 10 9 4

/-- The thread slots of A, B, S, D and O. -/
def A : Nat := 1
@[inherit_doc A] def B : Nat := 2
@[inherit_doc A] def S : Nat := 3
@[inherit_doc A] def D : Nat := 4
@[inherit_doc A] def O : Nat := 5

/-- The threads A, B, S and D. -/
def TA : ObjectRef := ⟨2, 1, 1⟩
@[inherit_doc TA] def TB : ObjectRef := ⟨2, 2, 1⟩
@[inherit_doc TA] def TS : ObjectRef := ⟨2, 3, 1⟩
@[inherit_doc TA] def TD : ObjectRef := ⟨2, 4, 1⟩

/-- The endpoint E. -/
def E : ObjectRef := ⟨3, 0, 1⟩

/-- A step of a case. -/
abbrev Step := State → Except IpcError State

/-- `call` by `i` through `hd` with the words `w0` and `w1`, the deadline `d`
and the transfer `x`, at `t`, with `served` as `sv` gives it. -/
def cs (i : Nat) (hd : UInt64) (w0 w1 d t : UInt64) (x : Option TransferArg := none)
    (sv : Option Bool := none) : Step :=
  fun s => (callBy s i hd ⟨w0, w1⟩ d t x sv).map (·.1)

/-- `receive` by `i` through `hd` with the deadline `d` into the reply slot 1
and the transfer slot 2, at `t`. -/
def rs (i : Nat) (hd : UInt64) (d t : UInt64) : Step :=
  fun s => (receiveBy s i hd d 1 2 t).map (·.1)

/-- `reply` by `i` through `hd` with the words `w0` and `w1`, at `t`. -/
def ps (i : Nat) (hd : UInt64) (w0 w1 t : UInt64) : Step :=
  fun s => (replyBy s i hd ⟨w0, w1⟩ t).map (·.1)

/-- `settle` of the thread `r` with the outcome `o`, at `t`. -/
def ss (r : ObjectRef) (o : SettleOutcome) (t : UInt64) : Step :=
  fun s => (s.settle r o t).map (·.1)

/-- One step `drain_step` of the endpoint `ep`, at `t`. -/
def ds (ep : ObjectRef) (t : UInt64) : Step := fun s => (s.drainStep ep t).map (·.1)

/-- The steps `drain_step` of the endpoint `ep` until `drained`, at `t`. -/
def dd (ep : ObjectRef) (t : UInt64) : Step :=
  fun s => (drainAll s ep t (s.threadCapacity + 2)).map (·.1)

/-- `install` of a capability to the endpoint `r` with `rt` into slot `i` of
the table of `p`. -/
def ins (p i : Nat) (r : ObjectRef) (rt : Nat) : Step :=
  fun s => (install s p i .endpoint r rt).map (·.1)

/-- `derive` by `p` from `src` with `rt` into slot `i`, with the badge `b`. -/
def der (p : Nat) (src : UInt64) (rt i : Nat) (b : UInt64 := 0) : Step :=
  fun s => (derive s p src (UInt64.ofNat rt) (UInt64.ofNat i) b).map (·.1)

/-- A send capability with the badge `b` that `p` derives from its `0@1` into
slot `i`. -/
def mn (p i : Nat) (b : UInt64) : Step := der p (h 0 1) 1 i b

/-- An endpoint of `o` with the thread of `b` bound, a capability with
RECEIVE to it in slot 3 of the table of `b` and one with SEND and GRANT in
slot 4 of the table of each of `callers`. -/
def es (o b : Nat) (callers : List Nat) : Step := fun s => do
  let (s, r) ← addEndpoint s o b
  let (s, _) ← install s b 3 .endpoint r 2
  callers.foldlM (fun s c => (install s c 4 .endpoint r 5).map (·.1)) s

/-- The reap of `i` and its process, at `t`. -/
def rap (i : Nat) (t : UInt64) : Step := fun s => reap s i t

/-- The calls of `revoke` of `hd` by `p` until completion. -/
def rvk (p : Nat) (hd : UInt64) : Step := fun s => revokeAll s p hd (fuel s)

/-- A step whose error the case ignores, as a caller keeps its state when an
entry is refused. -/
def tryStep (f : Step) : Step := fun s =>
  match f s with
  | .ok s' => .ok s'
  | .error _ => .ok s

/-- What `f` gives after the steps of a case on the fixture `s`, or the error
of the first step that fails. -/
def obs (s : State) (steps : List Step) (f : State → Except IpcError α) : Except IpcError α := do
  f (← steps.foldlM (fun s g => g s) s)

/-- A read of the state as a result. -/
def get (f : State → α) : State → Except IpcError α := fun s => .ok (f s)

/-- The result registers of the saved context of `i`. -/
def res (i : Nat) (s : State) : Option Results := (s.threadAt i).results

/-- The source of the context on which `i` runs. -/
def src (i : Nat) (s : State) : Option BudgetLedger.Source := (s.ledger.state.recordAt i).source

/-- The state of slot `j` of the table of `i`. -/
def slotOf (i j : Nat) (s : State) : Capabilities.EntryState :=
  (s.caps.view (processRef s i) j).state

/-- A's call through E with the deadline 10 at 1, which S takes at 2 with the
reply capability 1@1. -/
def DELIVERED : List Step := [cs A (h 0 1) 1 2 10 1, rs S (h 0 1) 0 2]

/-! ## IPC-R01: endpoints and their receive thread -/

/-- **IPC-R01, accepted.** Criterion: "a receive by a thread of another
process with RECEIVE is refused": the receive of the bound thread S, which
`check_receiver` accepts, blocks, and A's call is delivered to it at once
with the reply capability 1@1, the badge 0 and A's words.
Feature: `krepi.kernel.ipc`. -/
def EndpointsAccepted : Prop :=
  F.checkReceiver E TS = .ok () ∧
    obs F [rs S (h 0 1) 0 1] (fun s => (callBy s A (h 0 1) ⟨1, 2⟩ 0 2).map fun (s', r) =>
      (r, (s'.replyAt A).call, res S s')) =
      .ok (.blocked, .delivered, some (.received (h 1 1) 0 ⟨1, 2⟩ 0))

/-- **IPC-R01, rejected.** Criterion: "a receive by a thread of another
process with RECEIVE is refused, and a call to an endpoint whose bound
thread has been destroyed queues nothing": A's receive through a capability
with RECEIVE gives `NotReceiver`, and so does `check_receiver` of A; after
the reap of S, A's call ends at once with `PeerClosed`, the queue empty and
A without a call.
Feature: `krepi.kernel.ipc`. -/
def EndpointsRejected : Prop :=
  obs F [ins A 3 E 2] (fun s => (receiveBy s A (h 3 1) 0 1 2 1).map (·.2)) =
      .error .notReceiver ∧
    F.checkReceiver E TA = .error .notReceiver ∧
    obs F [rap S 1] (fun s => (callBy s A (h 0 1) ⟨1, 2⟩ 0 2).map fun (s', r) =>
      (r, (s'.endpointAt 0).first, (s'.replyAt A).call)) =
      .ok (.ended (.status .peerClosed), none, .none)

/-! ## IPC-R02: calls and receives -/

/-- The calls of the order test: A's with the badge 10 and B's with the badge
20, queued; S's receive of A's; S's reply; and A's next call, with the badge
30. -/
def ORDER : List Step :=
  [mn A 5 10, mn B 5 20, mn A 6 30, cs A (h 5 1) 1 2 0 1, cs B (h 5 1) 3 4 0 2,
    rs S (h 0 1) 0 3, ps S (h 1 1) 5 6 4, cs A (h 6 1) 7 8 0 5]

/-- **IPC-R02, accepted.** Criterion: "three calls of two callers are
received in the order of the calls with their badges and words, also after
earlier calls have ended, and a receive before the call and one after it
give the same results": after A's first call has ended with its reply, S
takes B's call and then A's second, each with its badge and words; and a
receive before A's call and one after it give S the same results.
Feature: `krepi.kernel.ipc`. -/
def CallsAccepted : Prop :=
  obs F ORDER (get (res A)) = .ok (some (.replied ⟨5, 6⟩)) ∧
    obs F ORDER (fun s => (receiveBy s S (h 0 1) 0 1 2 6).map (·.2)) =
      .ok (.results (.received (h 1 2) 20 ⟨3, 4⟩ 0)) ∧
    obs F (ORDER ++ [rs S (h 0 1) 0 6, ps S (h 1 2) 9 10 7])
        (fun s => (receiveBy s S (h 0 1) 0 1 2 8).map (·.2)) =
      .ok (.results (.received (h 1 3) 30 ⟨7, 8⟩ 0)) ∧
    obs F [mn A 5 10, rs S (h 0 1) 0 1, cs A (h 5 1) 1 2 0 2] (get (res S)) =
      .ok (some (.received (h 1 1) 10 ⟨1, 2⟩ 0)) ∧
    obs F [mn A 5 10, cs A (h 5 1) 1 2 0 1] (fun s => (receiveBy s S (h 0 1) 0 1 2 2).map (·.2)) =
      .ok (.results (.received (h 1 1) 10 ⟨1, 2⟩ 0))

/-- **IPC-R02, rejected.** Criterion: "three calls of two callers are
received": a call through S's capability, which lacks SEND, and a receive
through A's, which lacks RECEIVE, give `PermissionDenied`; a call through a
capability to a thread gives `WrongType`.
Feature: `krepi.kernel.ipc`. -/
def CallsRejected : Prop :=
  (callBy F S (h 0 1) ⟨1, 2⟩ 0 1).map (·.2) = .error .permissionDenied ∧
    (receiveBy F A (h 0 1) 0 1 2 1).map (·.2) = .error .permissionDenied ∧
    obs F [fun s => (install s A 3 .thread TS 15).map (·.1)]
        (fun s => (callBy s A (h 3 1) ⟨1, 2⟩ 0 1).map (·.2)) = .error .wrongType

/-! ## IPC-R03: calls to oneself and cycles -/

/-- The cycle test: E1 of O bound to B, with A's send capability, and E2 of
O bound to A, with S's; A's call to E1 with the deadline 5 and B's call to E,
queued. -/
def CYCLE : List Step :=
  [es O B [A], es O A [S], cs A (h 4 1) 0 0 5 1, cs B (h 0 1) 0 0 0 2]

/-- **IPC-R03, accepted.** Criterion: "the same calls are accepted once one
of them has timed out, and after every write-back no thread has more than
one outgoing call and the calls form no cycle": after A's call has ended
with `Timeout` at its deadline, S's call to E2 queues, and the walk from
every thread ends within the thread capacity steps.
Feature: `krepi.kernel.ipc`. -/
def CyclesAccepted : Prop :=
  obs F (CYCLE ++ [ss TA .timeout 5]) (fun s => (callBy s S (h 4 1) ⟨0, 0⟩ 0 5).map fun (s', r) =>
      (r, (s'.replyAt S).call,
        (List.range 6).all fun i => s'.walkEnds s'.threadCapacity (s'.threadRef i))) =
    .ok (.blocked, .queued, true)

/-- **IPC-R03, rejected.** Criterion: "a cycle of three threads through
queued calls is refused": S's call to E2 closes the cycle S, A, B and gives
`Cycle`; and S's call to E, whose bound thread it is, `SelfCall`.
Feature: `krepi.kernel.ipc`. -/
def CyclesRejected : Prop :=
  obs F CYCLE (fun s => (callBy s S (h 4 1) ⟨0, 0⟩ 0 3).map (·.2)) = .error .cycle ∧
    obs F [ins S 3 E 1] (fun s => (callBy s S (h 3 1) ⟨0, 0⟩ 0 1).map (·.2)) = .error .selfCall

/-! ## IPC-R04: one-shot replies -/

/-- **IPC-R04, accepted.** Criterion: "a second reply finds no capability":
S's reply ends A's call with its words, deletes the reply capability, whose
slot is empty, and raises A's reply generation to 2.
Feature: `krepi.kernel.ipc`. -/
def RepliesAccepted : Prop :=
  obs F DELIVERED (fun s => (replyBy s S (h 1 1) ⟨3, 4⟩ 3).map fun (s', r) =>
      (r, res A s', slotOf S 1 s', (s'.replyAt A).generation)) =
    .ok (.status .success, some (.replied ⟨3, 4⟩), .empty, 2)

/-- **IPC-R04, rejected.** Criterion: "a reply after a timeout, a kill, a
revocation or a peer closure is `ReplyGone`, a second reply finds no
capability, and an old reply capability never completes a later call of the
same caller": the reply after each of the four gives `ReplyGone`; a second
reply `NoCapability`; and the old 1@1 after A's next call, delivered with
the reply capability 3@1, `ReplyGone`.
Feature: `krepi.kernel.ipc`. -/
def RepliesRejected : Prop :=
  obs F (DELIVERED ++ [ss TA .timeout 10]) (fun s => (replyBy s S (h 1 1) ⟨5, 6⟩ 10).map (·.2)) =
      .error .replyGone ∧
    obs F (DELIVERED ++ [ss TA .cancelled 3])
        (fun s => (replyBy s S (h 1 1) ⟨5, 6⟩ 3).map (·.2)) = .error .replyGone ∧
    obs F (DELIVERED ++ [ss TA (.revoked ⟨1, 1, 0, 1⟩) 3])
        (fun s => (replyBy s S (h 1 1) ⟨5, 6⟩ 3).map (·.2)) = .error .replyGone ∧
    obs F (DELIVERED ++ [dd E 3]) (fun s => (replyBy s S (h 1 1) ⟨5, 6⟩ 3).map (·.2)) =
      .error .replyGone ∧
    obs F (DELIVERED ++ [ps S (h 1 1) 3 4 3])
        (fun s => (replyBy s S (h 1 1) ⟨5, 6⟩ 4).map (·.2)) = .error .noCapability ∧
    obs F (DELIVERED ++ [ss TA .timeout 10, cs A (h 0 1) 5 6 0 11,
        fun s => (receiveBy s S (h 0 1) 0 3 2 12).map (·.1)])
      (fun s => (replyBy s S (h 1 1) ⟨7, 8⟩ 13).map fun (s', _) => (s'.replyAt A).call) =
      .error .replyGone

/-! ## IPC-R05: badges and sender identity -/

/-- **IPC-R05, accepted.** Criterion: "a call whose words hold the badge of
another client's capability is delivered with the badge of the caller's own
capability and its words unchanged": B's call through its capability with
the badge 20, whose words hold A's badge 10, reaches S with the badge 20 and
the words 10 and 10.
Feature: `krepi.kernel.ipc`. -/
def BadgesAccepted : Prop :=
  obs F [mn A 5 10, mn B 5 20, cs B (h 5 1) 10 10 0 1]
      (fun s => (receiveBy s S (h 0 1) 0 1 2 2).map (·.2)) =
    .ok (.results (.received (h 1 1) 20 ⟨10, 10⟩ 0))

/-- **IPC-R05, rejected.** Criterion: "a call whose words hold the badge of
another client's capability": the badge in the words is not delivered as
the caller's: B's call through its capability without a badge reaches S
with the badge 0; and, the counterexample of the contract, B's call through
its capability with the badge 5 in its slot 5, whose words are A's badge 9
and the value of A's handle 6@1, reaches S with the badge 5 and those words
unchanged.
Feature: `krepi.kernel.ipc`. -/
def BadgesRejected : Prop :=
  obs F [mn A 5 10, cs B (h 0 1) 10 10 0 1]
      (fun s => (receiveBy s S (h 0 1) 0 1 2 2).map (·.2)) =
    .ok (.results (.received (h 1 1) 0 ⟨10, 10⟩ 0)) ∧
  obs F [mn A 6 9, mn B 5 5, cs B (h 5 1) 9 (h 6 1) 0 1]
      (fun s => (receiveBy s S (h 0 1) 0 1 2 2).map (·.2)) =
    .ok (.results (.received (h 1 1) 5 ⟨9, h 6 1⟩ 0))

/-! ## IPC-R06: capability transfer -/

/-- A's call that carries a copy of its `0@1` with SEND, queued. -/
def COPY : List Step := [cs A (h 0 1) 1 2 0 1 (some ⟨h 0 1, 1, .copy⟩)]

/-- **IPC-R06, accepted.** Criterion: "before its delivery the receiver has
no part of the message or of the capability, and afterwards all of them,
for a copy and a move, delivered at once and by a receive": before the
receive, S has no results and its slot 2 is empty; the receive gives the
words and the copy in slot 2, and A keeps its source; a move of A's 1@1,
delivered at once to S's waiting receive, fills S's slot 2 and empties A's
slot 1.
Feature: `krepi.kernel.ipc`. -/
def TransferAccepted : Prop :=
  obs F COPY (get fun s => (res S s, slotOf S 2 s)) = .ok (none, .empty) ∧
    obs F COPY (fun s => (receiveBy s S (h 0 1) 0 1 2 2).map fun (s', r) =>
        (r, slotOf S 2 s', slotOf A 0 s')) =
      .ok (.results (.received (h 1 1) 0 ⟨1, 2⟩ (h 2 1)), .usable, .usable) ∧
    obs F [der A (h 0 1) 5 1, rs S (h 0 1) 0 1]
        (fun s => (callBy s A (h 0 1) ⟨1, 2⟩ 0 2 (some ⟨h 1 1, 1, .move⟩)).map fun (s', _) =>
          (res S s', slotOf S 2 s', slotOf A 1 s')) =
      .ok (some (.received (h 1 1) 0 ⟨1, 2⟩ (h 2 1)), .usable, .empty)

/-- **IPC-R06, rejected.** Criterion: "for a copy and a move": a move of the
capability of the call gives `SelfTransfer`, a source without GRANT
`PermissionDenied`, and the rights 0 `InvalidRights`.
Feature: `krepi.kernel.ipc`. -/
def TransferRejected : Prop :=
  (callBy F A (h 0 1) ⟨1, 2⟩ 0 1 (some ⟨h 0 1, 1, .move⟩)).map (·.2) = .error .selfTransfer ∧
    obs F [der A (h 0 1) 1 1] (fun s =>
      (callBy s A (h 0 1) ⟨1, 2⟩ 0 1 (some ⟨h 1 1, 1, .copy⟩)).map (·.2)) =
      .error .permissionDenied ∧
    (callBy F A (h 0 1) ⟨1, 2⟩ 0 1 (some ⟨h 0 1, 0, .copy⟩)).map (·.2) = .error .invalidRights

/-! ## IPC-R07: budget lending -/

/-- The nested calls of the lending test: E1 of O bound to A, with B's send
capability, and E2 of O bound to D, with S's; B's call to A with the
deadline 10 and A's call to S with the deadline 20, delivered, so that S
runs on B's context at the depth 2; B's call ended with `Timeout`; and S's
call to D, delivered. -/
def NESTED : List Step :=
  [es O A [B], es O D [S], rs A (h 3 1) 0 1, cs B (h 4 1) 0 0 10 2, rs S (h 0 1) 0 3,
    cs A (h 0 1) 0 0 20 4, ss TB .timeout 10, rs D (h 3 1) 0 11, cs S (h 4 1) 0 0 0 12]

/-- **IPC-R07, accepted.** Criterion: "after the end of each kind of call,
no thread holds the context that the call lent and the caller is ready, a
context that such a thread lent later stays with its borrower": S runs on
A's context at the depth 1 while it serves A's call; after its reply, A's
`Timeout` or the drain of E, S runs on its own and A is ready; and after
A's `Timeout` in the nested calls, D keeps S's context, which S lent after
it lost B's.
Feature: `krepi.kernel.ipc`. -/
def LendingAccepted : Prop :=
  obs F DELIVERED (get (src S)) = .ok (some ⟨TA, 1⟩) ∧
    obs F (DELIVERED ++ [ps S (h 1 1) 3 4 3]) (get fun s => (src S s, (s.threadAt A).run)) =
      .ok (none, .ready) ∧
    obs F (DELIVERED ++ [ss TA .timeout 10]) (get fun s => (src S s, (s.threadAt A).run)) =
      .ok (none, .ready) ∧
    obs F (DELIVERED ++ [dd E 3]) (get fun s => (src S s, (s.threadAt A).run)) =
      .ok (none, .ready) ∧
    obs F NESTED (get fun s => (src S s, src D s)) = .ok (none, some ⟨TS, 1⟩) ∧
    obs F (NESTED ++ [ss TA .timeout 20])
        (get fun s => (src S s, src D s, (s.threadAt A).run)) =
      .ok (none, some ⟨TS, 1⟩, .ready)

/-- **IPC-R07, rejected.** Criterion: "a ninth nested delivery is refused
with `LoanDepth`": after eight nested deliveries from the thread of slot 1,
the ninth gives `LoanDepth`; and S, which serves A's call, does not receive
again (`ReplyPending`).
Feature: `krepi.kernel.ipc`. -/
def LendingRejected : Prop :=
  obs F10 [(lendChain · 8), (link · 9), rs 10 (h 0 1) 0 18]
      (fun s => (callBy s 9 (h 1 1) ⟨0, 0⟩ 0 19).map (·.2)) = .error .loanDepth ∧
    obs F DELIVERED (fun s => (receiveBy s S (h 0 1) 0 3 4 3).map (·.2)) = .error .replyPending

/-! ## IPC-R08: deadlines and the order of outcomes -/

/-- A's delivered call, ended with `Timeout` at its deadline 10, the expiry
first. -/
def EXPIRED : List Step := DELIVERED ++ [ss TA .timeout 10]

/-- **IPC-R08, accepted.** Criterion: "a reply, a kill and a drain at the
time of the deadline of the call each leave `Timeout`, and a later event
leaves an earlier outcome as it was": after the expiry first, the reply at
10 gives `ReplyGone`, the kill and the drain at 10 leave A's `Timeout`, and
the later reply leaves it too.
Feature: `krepi.kernel.ipc`. -/
def DeadlinesAccepted : Prop :=
  obs F EXPIRED (fun s => (replyBy s S (h 1 1) ⟨3, 4⟩ 10).map (·.2)) = .error .replyGone ∧
    obs F (EXPIRED ++ [tryStep (ps S (h 1 1) 3 4 10)]) (get (res A)) =
      .ok (some (.status .timeout)) ∧
    obs F (EXPIRED ++ [ss TA .cancelled 10]) (get (res A)) = .ok (some (.status .timeout)) ∧
    obs F (EXPIRED ++ [dd E 10]) (get (res A)) = .ok (some (.status .timeout)) ∧
    obs F (EXPIRED ++ [tryStep (ps S (h 1 1) 3 4 11)]) (get (res A)) =
      .ok (some (.status .timeout))

/-- **IPC-R08, rejected.** Criterion: "at the time of the deadline": a call
and a receive whose deadline 10 has passed at 10 end at once with `Timeout`,
the call changing no state but the dispatch of A; and a settlement of A
after its `Timeout` gives `none`.
Feature: `krepi.kernel.ipc`. -/
def DeadlinesRejected : Prop :=
  callBy F A (h 0 1) ⟨1, 2⟩ 10 10 = .ok (runAt F A 10, .ended (.status .timeout)) ∧
    (receiveBy F S (h 0 1) 10 1 2 10).map (·.2) = .ok (.results (.status .timeout)) ∧
    obs F EXPIRED (fun s => (s.settle TA .timeout 11).map (·.2)) = .ok .none

/-! ## IPC-R09: peer closure and release -/

/-- A's call delivered to S, and B's queued. -/
def SERVED : List Step := [cs A (h 0 1) 1 2 0 1, rs S (h 0 1) 0 2, cs B (h 0 1) 3 4 0 3]

/-- **IPC-R09, accepted.** Criterion: "the queued calls, the waiting
receiver and the served call of an endpoint each end with `PeerClosed` in
the steps of the destruction, also with calls made between the steps": D's
call made after the first step, through E, which the composer passes as not
served, ends at once with `PeerClosed`, joins no queue and adds no wait; the
steps end B's queued call and A's served call with `PeerClosed`, and then
give `drained` with S; and the step ends S's waiting receive with
`PeerClosed`.
Feature: `krepi.kernel.ipc`. -/
def ClosureAccepted : Prop :=
  obs F (SERVED ++ [ds E 4]) (fun s =>
      (callBy s D (h 0 1) ⟨5, 6⟩ 0 5 none (some false)).map fun (s', r) =>
        (r, (s'.endpointAt 0).first, (s'.replyAt D).call)) =
      .ok (.ended (.status .peerClosed), none, .none) ∧
    obs F (SERVED ++ [ds E 4, cs D (h 0 1) 5 6 0 5 none (some false), ds E 6])
      (fun s => (s.drainStep E 7).map fun (s', r) => (r, res A s', res B s', res D s')) =
    .ok (.drained TS, some (.status .peerClosed), some (.status .peerClosed), none) ∧
    obs F [rs S (h 0 1) 0 1, ds E 2] (get (res S)) = .ok (some (.status .peerClosed))

/-- **IPC-R09, rejected.** Criterion: "in the steps of the destruction":
after the drain of E and the reap of S, D's call ends at once with
`PeerClosed`; a step of the drain of a reference of another pool gives
`WrongPool`, and of a stale endpoint `StaleReference`.
Feature: `krepi.kernel.ipc`. -/
def ClosureRejected : Prop :=
  obs F [dd E 1, rap S 1] (fun s => (callBy s D (h 0 1) ⟨1, 2⟩ 0 2).map (·.2)) =
      .ok (.ended (.status .peerClosed)) ∧
    (F.drainStep ⟨9, 0, 1⟩ 1).map (·.2) = .error .wrongPool ∧
    (F.drainStep ⟨3, 0, 2⟩ 1).map (·.2) = .error .staleReference

/-! ## IPC-R10: revocation of a waiting call -/

/-- A's call through 1@1, a send capability that A derived from its 3@1, a
capability to E with SEND, GRANT and REVOKE; the call ended with `Revoked`
by the pending revocation of 3@1, which reaches 1@1. -/
def REVOKED : List Step :=
  [ins A 3 E 13, der A (h 3 1) 1 1, cs A (h 1 1) 1 2 0 1, ss TA (.revoked ⟨1, 1, 1, 1⟩) 2]

/-- **IPC-R10, accepted.** Criterion: "a call through a derived send
capability whose ancestor is revoked ends with `Revoked` and its caller runs
only after the removal of the capability": A's call ends with `Revoked`, A
stays blocked with the pause on 1@1, and has no call.
Feature: `krepi.kernel.ipc`. -/
def RevocationAccepted : Prop :=
  obs F REVOKED (get fun s => (res A s, (s.threadAt A).run, (s.waitAt A).pause,
      (s.replyAt A).call)) =
    .ok (some (.status .revoked), .blocked, some ⟨1, 1, 1, 1⟩, .none)

/-- **IPC-R10, rejected.** Criterion: "after the removal of the capability":
once the revocation has removed 1@1, A's call through it gives
`NoCapability`; and a settlement with `Revoked` of a thread that has no
call and no receive gives `none`.
Feature: `krepi.kernel.ipc`. -/
def RevocationRejected : Prop :=
  obs F (REVOKED ++ [rvk A (h 3 1)]) (fun s => (callBy s A (h 1 1) ⟨1, 2⟩ 0 3).map (·.2)) =
      .error .noCapability ∧
    (F.settle TB (.revoked ⟨2, 1, 0, 1⟩) 1).map (·.2) = .ok .none

/-! ## IPC-R11: no change on failure -/

/-- **IPC-R11, accepted.** Criterion: "a call that gives it leaves every
field compared before and after unchanged": a refused call, receive and
reply leave the state of the fixture as it was, and S then takes A's call
as without them.
Feature: `krepi.kernel.ipc`. -/
def NoChangeAccepted : Prop :=
  obs F [tryStep (cs A (h 9 1) 1 2 0 1), tryStep (rs A (h 0 1) 0 1),
      tryStep (ps S (h 1 1) 0 0 1)] (get fun s => decide (s = F)) = .ok true ∧
    obs F [tryStep (cs A (h 9 1) 1 2 0 1), tryStep (rs A (h 0 1) 0 1),
        tryStep (ps S (h 1 1) 0 0 1), cs A (h 0 1) 1 2 0 1]
      (fun s => (receiveBy s S (h 0 1) 0 1 2 2).map (·.2)) =
    .ok (.results (.received (h 1 1) 0 ⟨1, 2⟩ 0))

/-- **IPC-R11, rejected.** Criterion: "for each error of the contract, a
call that gives it": each refused entry gives its error and no state:
`InvalidHandle`, `StaleHandle` and `NoCapability` of a call; `InvalidSlot`,
`SameSlot` and `SlotOccupied` of a receive; `WrongPool` and
`StaleReference` of a settlement and `WrongPool` of `init_endpoint`.
Feature: `krepi.kernel.ipc`. -/
def NoChangeRejected : Prop :=
  (callBy F A (h 65535 281474976710655) ⟨1, 2⟩ 0 1).map (·.2) = .error .invalidHandle ∧
    (callBy F A (h 0 0) ⟨1, 2⟩ 0 1).map (·.2) = .error .staleHandle ∧
    (callBy F A (h 9 1) ⟨1, 2⟩ 0 1).map (·.2) = .error .noCapability ∧
    (receiveBy F S (h 0 1) 0 12 2 1).map (·.2) = .error .invalidSlot ∧
    (receiveBy F S (h 0 1) 0 1 1 1).map (·.2) = .error .sameSlot ∧
    (receiveBy F S (h 0 1) 0 0 2 1).map (·.2) = .error .slotOccupied ∧
    (F.settle ⟨9, 1, 1⟩ .cancelled 1).map (·.2) = .error .wrongPool ∧
    (F.settle ⟨2, 1, 2⟩ .cancelled 1).map (·.2) = .error .staleReference ∧
    (F.initEndpoint E ⟨9, 1, 1⟩).map (fun _ => ()) = .error .wrongPool

end Krepi.SpecTests.Ipc
