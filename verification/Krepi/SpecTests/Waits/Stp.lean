module

public import Krepi.SpecTests.Waits.Builder

/-!
# Waits: specification tests

The specification tests of the `waits` component: for each requirement of
`docs/domains/ipc-waits/waits/requirements.md`, WAIT-R01 to WAIT-R13, one
input that the specification must accept, with the result that it must give,
and one that it must reject, with the error or the outcome that it must give.
Each test is a proposition on concrete states and cases, and a theorem below
`Krepi.Proofs.Waits.Stp` proves it. Each instantiates the criterion of its
requirement, the sentence of the requirement that begins "The criterion:",
and its docstring quotes the words of that sentence, or of the requirement,
that it instantiates.

The expected results are literals written from the requirements and the
contract: outcomes, bits, reports, records, orders of threads and the errors
of `Errors`. None is computed by the specification. A case runs its steps on a
fixture of the builder, on the joint state of this component and the IPC
component: `F`, the notification fixture (`pairFixture`), with the threads T
and U in thread slots 1 and 2 and the notifications N and N2 and the endpoint
E, bound to U, of the process of U; or `F4`, the waits fixture
(`waitsFixture`), with the threads T0 to T3 in thread slots 1 to 4 and for each
its notification and its endpoint. An entry by a thread first makes it the
current thread. A refused entry gives an error and no state, so the state
before it is the state after it, and a case whose step fails gives the error
of that step.

The criteria of WAIT-R08 and WAIT-R12 name a property test and the host: the
tests here instantiate their rules on one queue and on one deadline. That one
step of a revocation ends at most four pauses is the bound of the capabilities
that a step removes, which the tests of that component hold. The parts of the
criteria that name vectors are the replay of the vector file.
-/

@[expose] public section

namespace Krepi.SpecTests.Waits

open Krepi.Spec
open Krepi.Spec.Objects (ObjectRef)
open Krepi.Spec.Waits
open Krepi.Spec.Capabilities (EntryRef)

/-! ## Cases -/

/-- The notification fixture: T and U with N, N2 and E. -/
def F : Joint := pairFixture.toOption.getD default

/-- The waits fixture: T0 to T3, each with its notification and its
endpoint. -/
def F4 : Joint := waitsFixture.toOption.getD default

/-- The thread slots of T and U, and of T0 to T3. -/
def T : Nat := 1
@[inherit_doc T] def U : Nat := 2
@[inherit_doc T] def T0 : Nat := 1
@[inherit_doc T] def T1 : Nat := 2
@[inherit_doc T] def T2 : Nat := 3
@[inherit_doc T] def T3 : Nat := 4

/-- The thread of thread slot `i`, and the notification and the endpoint of slot
`i` of their pools: N, N2 and E of `F`, N0 to N3 and E0 to E3 of `F4`. -/
def TR (i : Nat) : ObjectRef := ⟨2, UInt32.ofNat i, 1⟩
@[inherit_doc TR] def NR (i : Nat) : ObjectRef := ⟨4, UInt32.ofNat i, 1⟩
@[inherit_doc TR] def ER (i : Nat) : ObjectRef := ⟨3, UInt32.ofNat i, 1⟩

/-- The entry reference of the capability `<j>@1` of the thread of slot `i`. -/
def cap (i j : Nat) : EntryRef := ⟨UInt32.ofNat i, 1, UInt16.ofNat j, 1⟩

/-- A step of a case. -/
abbrev Step := Joint → Except StepError Joint

/-- `wait` by `i` through `<j>@1` with the deadline `d`, at `t`. -/
def wt (i j : Nat) (d t : UInt64) : Step := fun s => (waitBy s i (h j 1) d t).map (·.1)

/-- `sleep` by `i` until `d`, at `t`. -/
def sl (i : Nat) (d t : UInt64) : Step := fun s => (sleepBy s i d t).map (·.1)

/-- `signal` by `i` through `<j>@1` with the bits `b`, at `t`. -/
def sg (i j : Nat) (b t : UInt64) : Step := fun s => (signalBy s i (h j 1) b t).map (·.1)

/-- `signal` by the kernel of the notification of slot `n` with the bits `b`. -/
def ks (n : Nat) (b : UInt64) : Step := fun s => (kernelSignal s (NR n) b).map (·.1)

/-- The operation `wait_set_add` by `i` of the source of `<j>@1` at the position
`p`. -/
def ad (i : Nat) (p : UInt64) (j : Nat) : Step := fun s => (addSourceBy s i p (h j 1)).map (·.1)

/-- The operation `wait_set_wait` by `i` with the deadline `d`, at `t`. -/
def sw (i : Nat) (d t : UInt64) : Step := fun s => (waitSetWaitBy s i d t).map (·.1)

/-- `call` by `i` through `2@1`, the endpoint of the next thread, with the words
1 and 2, the deadline `d` and the transfer `x`, at `t`. -/
def cs (i : Nat) (d t : UInt64) (x : Option Ipc.TransferArg := none) : Step :=
  fun s => (callBy s i (h 2 1) 1 2 d t x).map (·.1)

/-- `receive` by `i` through `1@1`, its endpoint, with the deadline `d`, at
`t`. -/
def rs (i : Nat) (d t : UInt64) : Step := fun s => (receiveBy s i (h 1 1) d t).map (·.1)

/-- The expiry at `t`. -/
def ex (t : UInt64) : Step := fun s => (expire s t).map (·.1)

/-- The kill of `i`, at `t`. -/
def kl (i : Nat) (t : UInt64) : Step := fun s => (kill s i t).map (·.1)

/-- The release of the notification of slot `n`. -/
def rl (n : Nat) : Step := fun s => (releaseNotification s (NR n)).map (·.1)

/-- The release of the endpoint of slot `n`, at `t`. -/
def re (n : Nat) (t : UInt64) : Step := fun s => (releaseEndpoint s (ER n) t).map (·.1)

/-- A capability to the notification of slot `n` with `rt` in slot `j` of the
table of `i`. -/
def ins (i j n rt : Nat) : Step := fun s => (install s i j .notification (NR n) rt).map (·.1)

/-- A copy of `8@1` of `i` with `rt` in slot 8 of the table of `k`. -/
def sd (i : Nat) (rt : UInt64) (k : Nat) : Step := fun s => (send s i (h 8 1) rt k 8).map (·.1)

/-- The close of `8@1` by `i`. -/
def cl (i : Nat) : Step := fun s =>
  ((s.waits.caps.close (Ipc.processRef s.ipc i) (h 8 1)).map s.setCaps).mapError fun e =>
    .waits (.ofCapability e)

/-- One call of `revoke` of `8@1` by `i`, at `t`. -/
def rv (i : Nat) (t : UInt64) : Step := fun s => (revokeBy s i (h 8 1) t).map (·.1)

/-- The wait generation of `i` set to `g`. -/
def gen (i : Nat) (g : UInt64) : Step := fun s => .ok (setGeneration s i g)

/-- A step whose error the case ignores, as a caller keeps its state when an
entry is refused. -/
def tryStep (f : Step) : Step := fun s =>
  match f s with
  | .ok s' => .ok s'
  | .error _ => .ok s

/-- What `f` gives after the steps of a case on the fixture `s`, or the error of
the first step that fails. -/
def obs (s : Joint) (steps : List Step) (f : Joint → Except StepError α) :
    Except StepError α := do
  f (← steps.foldlM (fun s g => g s) s)

/-- A read of the state as a result. -/
def get (f : Joint → α) : Joint → Except StepError α := fun s => .ok (f s)

/-- What a step gives beside its state. -/
def ret (r : Except StepError (Joint × α)) : Except StepError α := r.map (·.2)

/-- What an entry of this component gives beside its state, with whether it
leaves the state as it was. -/
def kept (f : State → Except WaitsError (State × α)) : Joint → Except StepError (Bool × α) :=
  fun s => ((f s.waits).map fun (w, r) => (decide (w = s.waits), r)).mapError .waits

/-- The result registers that a completion wrote into the saved context of
`i`. -/
def res (i : Nat) (s : Joint) : Option Written := (s.waits.threadAt i).results

/-- The kind and the generation of the wait record of `i`. -/
def rec (i : Nat) (s : Joint) : WaitKind × UInt64 :=
  ((s.waits.waitAt i).kind, (s.waits.waitAt i).generation)

/-- Whether `i` runs, is ready or is blocked. -/
def run (i : Nat) (s : Joint) : Ipc.RunState := (s.ipc.threadAt i).run

/-- The word of the notification of slot `n`. -/
def word (n : Nat) (s : Joint) : UInt64 := (s.waits.notificationAt n).word

/-- The sources that `i` registers, by position. -/
def regs (i : Nat) (s : Joint) : List (Option ObjectRef) :=
  positions.map fun p => (s.waits.registrationAt i p).map (·.source.object)

/-- Whether a queue of this component or the queue of calls of an endpoint names
`i`. -/
def named (i : Nat) (s : Joint) : Bool :=
  (s.waits.queue .deadlines).contains i || (List.range 4).any fun n =>
    (s.waits.queue (.waiters n)).contains i || (s.waits.queue (.direct n)).contains i ||
      (s.ipc.queue n).contains i

/-- The six result registers with the status `st` and no value, with the bits `b`
of a wait on a notification, and with the report of a wait set. -/
def only (st : Status) : Option Written := some ⟨.six, .only st⟩
@[inherit_doc only] def bits (b : UInt64) : Option Written := some ⟨.six, .success, .bits b⟩
@[inherit_doc only] def report (ready removed : List Nat) : Option Written :=
  some ⟨.six, .success, .report ⟨ready, removed⟩⟩

/-- T0 with a wait set of N0 at position 0, E0 at position 1 and N3, which the
process of T3 owns, at position 3, the last through `8@1`. -/
def SET : List Step := [ins T0 8 3 2, ad T0 0 0, ad T0 1 1, ad T0 3 8]

/-! ## WAIT-R01: one wait and one result -/

/-- T's wait on N with the deadline 10, at 1, and its four ends: a signal of 1,
the expiry at 10, the release of N and the kill of T. -/
def WAIT : Step := wt T 0 10 1
@[inherit_doc WAIT] def ENDS : List Step := [ks 0 1, ex 10, rl 0, kl T 2]

/-- **WAIT-R01, accepted.** Criterion: "for each completion of a wait, by a
signal, a timeout, a peer closure and a kill": each ends T's wait once, with
the bits, `Timeout`, `PeerClosed` and no result, and makes T ready but for the
kill. A call whose delivery is refused, since the object of its transfer has
been released, completes with that error.
Feature: `krepi.kernel.waits`. -/
def CompletionsAccepted : Prop :=
  ENDS.map (fun e => obs F [WAIT, e] (get fun s => (rec T s, res T s, run T s))) =
      [.ok ((.none, 1), bits 1, .ready), .ok ((.none, 1), only .timeout, .ready),
        .ok ((.none, 1), only .peerClosed, .ready), .ok ((.none, 1), none, .blocked)] ∧
    obs F4 [ins T0 8 3 6, cs T0 0 1 (some ⟨h 8 1, 2, .copy⟩), rl 3, rs T1 0 2]
        (get fun s => (rec T0 s, res T0 s, run T0 s, rec T1 s)) =
      .ok ((.none, 1), only (.refused .staleReference), .ready, .receive, 1)

/-- **WAIT-R01, rejected.** Criterion: "a second completion and a completion of
the previous generation change nothing": after each of the four ends of T's
wait, and while T's next wait is pending, a completion of the first generation
with the bits 4 gives no thread and leaves the state as it was.
Feature: `krepi.kernel.waits`. -/
def CompletionsRejected : Prop :=
  ENDS.map (fun e => obs F [WAIT, e] (kept (·.complete (TR T) 1 (.success (.bits 4))))) =
      List.replicate 4 (.ok (true, none)) ∧
    obs F [WAIT, ks 0 1, wt T 0 0 3] (kept (·.complete (TR T) 1 (.success (.bits 4)))) =
      .ok (true, none)

/-! ## WAIT-R02: wait generations -/

/-- T's wait on N with the generation $2^{64} - 1$, at 1, ended by a signal of
1. -/
def LAST : List Step := [gen T 18446744073709551614, wt T 0 0 1, ks 0 1]

/-- **WAIT-R02, accepted.** Criterion: "a wait blocks with the generation
$2^{64} - 1$ and completes," and "one that a pending word satisfies at once
succeeds": T's wait does, and after it a wait on the word 2 returns at once with
the bits 2 and takes no generation. A sleep, a wait on a wait set and a call block
with that last generation as well. The wait, the sleep and the wait on a wait
set that block take the generation 1, with their source, their entries, their
deadline and the form of their results, alone in every queue.
Feature: `krepi.kernel.waits`. -/
def GenerationsAccepted : Prop :=
  obs F (LAST.take 2) (get (rec T)) = .ok (.notification, 18446744073709551615) ∧
    obs F LAST (get (res T)) = .ok (bits 1) ∧
    obs F (LAST ++ [ks 0 2]) (fun s => (waitBy s T (h 0 1) 0 4).map fun (s', r) => (r, rec T s')) =
      .ok (.results ⟨.success, .bits 2⟩, .none, 18446744073709551615) ∧
    [[sl T 7 1], [ad T 0 0, sw T 0 1], [fun s => (callBy s T (h 1 1) 1 2 0 1).map (·.1)]].map
        (fun l => obs F (gen T 18446744073709551614 :: l) (get (rec T))) =
      [.ok (.sleep, 18446744073709551615), .ok (.waitSet, 18446744073709551615),
        .ok (.call, 18446744073709551615)] ∧
    obs F [WAIT] (get (·.waits.waitAt T)) = .ok { WaitRecord.fresh with
      kind := .notification, source := some (NR 0), entries := [cap T 0], generation := 1,
      deadline := 10, form := .six } ∧
    obs F [sl T 7 1] (get (·.waits.waitAt T)) =
      .ok { WaitRecord.fresh with kind := .sleep, generation := 1, deadline := 7, form := .six } ∧
    obs F [ad T 2 0, sw T 9 1] (get (·.waits.waitAt T)) =
      .ok { WaitRecord.fresh with kind := .waitSet, generation := 1, deadline := 9, form := .six }

/-- **WAIT-R02, rejected.** Criterion: "the next wait that would block is
refused": after the generation $2^{64} - 1$, T's wait on N, its sleep, its wait
on a wait set and the beginning of a call are `GenerationExhausted`.
Feature: `krepi.kernel.waits`. -/
def GenerationsRejected : Prop :=
  obs F LAST (fun s => ret (waitBy s T (h 0 1) 0 3)) = .error (.waits .generationExhausted) ∧
    obs F LAST (fun s => ret (sleepBy s T 4 3)) = .error (.waits .generationExhausted) ∧
    obs F (LAST ++ [ad T 0 0]) (fun s => ret (waitSetWaitBy s T 0 3)) =
      .error (.waits .generationExhausted) ∧
    obs F LAST (fun s => (s.waits.begin (TR T) .call (ER 0) (cap T 1) none 0 3).mapError .waits
      |>.map fun _ => ()) = .error (.waits .generationExhausted)

/-! ## WAIT-R03: signal and consumption -/

/-- **WAIT-R03, accepted.** Criterion: "the signals 1, 1, 4 and $2^{63}$ before a
wait give it $2^{63} + 5$; a signal after a wait that blocked completes it; a
signal after a completed wait is taken by the next wait": the first wait clears
the word, and the result of a completed wait stays.
Feature: `krepi.kernel.waits`. -/
def SignalsAccepted : Prop :=
  obs F [sg T 0 1 1, sg T 0 1 1, ks 0 4, ks 0 9223372036854775808]
      (fun s => (waitBy s T (h 0 1) 0 2).map fun (s', r) => (r, word 0 s')) =
      .ok (.results ⟨.success, .bits 9223372036854775813⟩, 0) ∧
    obs F [wt T 0 0 1, sg U 2 2 2] (get fun s => (res T s, word 0 s)) = .ok (bits 2, 0) ∧
    obs F [wt T 0 0 1, ks 0 1, ks 0 8]
        (fun s => (waitBy s T (h 0 1) 0 4).map fun (s', r) => (r, res T s')) =
      .ok (.results ⟨.success, .bits 8⟩, bits 1)

/-- **WAIT-R03, rejected.** "A signal of a nonzero set of bits, through a
capability with SIGNAL", and "A wait through a capability with WAIT": the bits 0
are `InvalidBits`, a signal through a capability with WAIT alone and a wait
through one with SIGNAL alone are `PermissionDenied`, and the word stays 1.
Feature: `krepi.kernel.waits`. -/
def SignalsRejected : Prop :=
  obs F [ks 0 1] (fun s => ret (signalBy s T (h 0 1) 0 2)) = .error (.waits .invalidBits) ∧
    obs F [ks 0 1, ins T 8 0 2] (fun s => ret (signalBy s T (h 8 1) 2 2)) =
      .error (.waits .permissionDenied) ∧
    obs F [ks 0 1, ins T 9 0 1] (fun s => ret (waitBy s T (h 9 1) 0 2)) =
      .error (.waits .permissionDenied) ∧
    obs F [ks 0 1, ins T 8 0 2, ins T 9 0 1, tryStep (sg T 0 0 2), tryStep (sg T 8 2 2),
      tryStep (wt T 9 0 2)] (get (word 0)) = .ok 1

/-! ## WAIT-R04: deadlines and timeouts -/

/-- **WAIT-R04, accepted.** Criterion: "a signal at the deadline of a wait
leaves its bits for the next wait", "a kill at the deadline finds the wait timed
out; and three waits whose deadlines pass together time out in the order of the
rule": the kill at 10 ends nothing; and of the waits of T2 until 8, T1 until 5,
T0 until 8 and T3 until 9, begun in this order, the expiry at 8 settles T1, T2
and T0, and T3 keeps waiting.
Feature: `krepi.kernel.waits`. -/
def DeadlinesAccepted : Prop :=
  obs F [WAIT, ex 10, ks 0 4]
      (fun s => (waitBy s T (h 0 1) 0 10).map fun (s', r) => (r, res T s')) =
      .ok (.results ⟨.success, .bits 4⟩, only .timeout) ∧
    obs F [WAIT, ex 10] (fun s => (kill s T 10).map fun (s', b) => (b, res T s')) =
      .ok (false, only .timeout) ∧
    obs F4 [wt T2 0 8 1, wt T1 0 5 2, wt T0 0 8 3, wt T3 0 9 4]
        (fun s => (expire s 8).map fun (s', ts) => (ts, rec T3 s')) =
      .ok ([T1, T2, T0], .notification, 1)

/-- **WAIT-R04, rejected.** Criterion: "a wait with the deadline 6 at 6 times out
with the word 1 kept": it returns at once with `Timeout`, consumes nothing and
begins no wait.
Feature: `krepi.kernel.waits`. -/
def DeadlinesRejected : Prop :=
  obs F [ks 0 1] (fun s => (waitBy s T (h 0 1) 6 6).map fun (s', r) => (r, word 0 s', rec T s')) =
    .ok (.results (.only .timeout), 1, .none, 0)

/-! ## WAIT-R05: sleep -/

/-- **WAIT-R05, accepted.** Criterion: "sleeps until 0, until the time of the
call and until one tick later behave as the rule states": T's sleep until 6 at 5
blocks, still at 5, and the expiry at 6 ends it with success and makes T
ready.
Feature: `krepi.kernel.waits`. -/
def SleepsAccepted : Prop :=
  (sleepBy F T 6 5).map (·.2) = .ok .blocked ∧
    obs F [sl T 6 5, ex 5] (get fun s => (rec T s, run T s)) = .ok ((.sleep, 1), .blocked) ∧
    obs F [sl T 6 5, ex 6] (get fun s => (rec T s, res T s, run T s)) =
      .ok ((.none, 1), only .success, .ready)

/-- **WAIT-R05, rejected.** "A sleep until a time not later than the time of its
call, 0 among them, returns at once without blocking": sleeps until 0, 4 and 5
at 5 give success and begin no wait.
Feature: `krepi.kernel.waits`. -/
def SleepsRejected : Prop :=
  [0, 4, 5].map (fun d => (sleepBy F T d 5).map fun (s, r) => (r, rec T s)) =
    List.replicate 3 (.ok (.results (.only .success), .none, 0))

/-! ## WAIT-R06: registrations of a wait set -/

/-- **WAIT-R06, accepted.** Criterion: "a registration of each kind at each
position": U registers N2 through `0@1` and E, whose bound thread it is, through
`1@1`, each at each position. "A registration stays across waits until it is
removed": after a wait on the wait set that a signal ends, both registrations
stay, and the removal of one leaves the other; and a removal at each position.
Feature: `krepi.kernel.waits`. -/
def RegistrationsAccepted : Prop :=
  [0, 1, 2, 3].map (fun p => obs F [ad U p 0] (get (regs U))) =
      [.ok [some (NR 1), none, none, none], .ok [none, some (NR 1), none, none],
        .ok [none, none, some (NR 1), none], .ok [none, none, none, some (NR 1)]] ∧
    [0, 1, 2, 3].map (fun p => obs F [ad U p 1] (get (regs U))) =
      [.ok [some (ER 0), none, none, none], .ok [none, some (ER 0), none, none],
        .ok [none, none, some (ER 0), none], .ok [none, none, none, some (ER 0)]] ∧
    obs F [ad U 0 0, ad U 2 1, sw U 0 1, ks 1 1] (get (regs U)) =
      .ok [some (NR 1), none, some (ER 0), none] ∧
    obs F [ad U 0 0, ad U 2 1] (fun s => (removeSourceBy s U 0).map fun (s', _) => regs U s') =
      .ok [none, none, some (ER 0), none] ∧
    [0, 1, 2, 3].map (fun p => obs F [ad U p 0]
        (fun s => (removeSourceBy s U p).map fun (s', _) => regs U s')) =
      List.replicate 4 (.ok (List.replicate 4 none))

/-- **WAIT-R06, rejected.** Criterion: "each of these refusals": the position 4
of an addition and of a removal is `InvalidPosition`; N2 at a second position,
through another capability, `DuplicateSource`; an occupied position
`PositionOccupied`, for E and for N2 itself, which no other position registers;
the removal of a free one `PositionEmpty`; T's registration of E, bound to U,
through a capability with RECEIVE `NotReceiver`; and U's of E through one with SEND
alone and of N2 through one with SIGNAL alone, where the requirement says "a
notification through a capability with WAIT, or an endpoint through a capability with
RECEIVE", `PermissionDenied`.
Feature: `krepi.kernel.waits`. -/
def RegistrationsRejected : Prop :=
  (addSourceBy F U 4 (h 0 1)).map (·.2) = .error (.waits .invalidPosition) ∧
    (removeSourceBy F U 4).map (·.2) = .error (.waits .invalidPosition) ∧
    obs F [ins U 8 1 2, ad U 0 0] (fun s => ret (addSourceBy s U 1 (h 8 1))) =
      .error (.waits .duplicateSource) ∧
    [0, 1].map (fun j => obs F [ad U 0 0] (fun s => ret (addSourceBy s U 0 (h j 1)))) =
      List.replicate 2 (.error (.waits .positionOccupied)) ∧
    obs F [ad U 0 0] (fun s => ret (removeSourceBy s U 1)) = .error (.waits .positionEmpty) ∧
    obs F [fun s => (install s T 8 .endpoint (ER 0) 2).map (·.1)]
        (fun s => ret (addSourceBy s T 0 (h 8 1))) = .error (.ipc .notReceiver) ∧
    [fun s => (install s U 8 .endpoint (ER 0) 1).map (·.1), ins U 8 1 1].map (fun f =>
        obs F [f] (fun s => ret (addSourceBy s U 0 (h 8 1)))) =
      List.replicate 2 (.error (.waits .permissionDenied))

/-! ## WAIT-R07: waiting on a wait set -/

/-- **WAIT-R07, accepted.** Criterion: "the reports of the tests hold, among them
a source removed while the thread does not wait and while it waits, and a report
after which a wait takes the word": with N3 released and N0 signalled before it,
T0's wait on `SET` reports position 0 ready and 3 removed, clears 3 alone, and
the next one reports 0 alone; a call that T3 has queued on E0 makes position 1
ready; N3 released during the wait is reported removed; and after the report of
a signal of 4 a wait takes the bits 4. E0 released before the wait is none of the
endpoints of `sources`, and position 1 is reported removed and cleared; and so is
N1 at position 1, registered through a copy of a capability of T1 whose revocation
is pending, and through a capability of its own that T0 has closed.
Feature: `krepi.kernel.waits`. -/
def ReportsAccepted : Prop :=
  obs F4 (SET ++ [rl 3, ks 0 1])
      (fun s => (waitSetWaitBy s T0 0 2).map fun (s', r) => (r, regs T0 s', word 0 s')) =
      .ok (.results ⟨.success, .report ⟨[0], [3]⟩⟩, [some (NR 0), some (ER 0), none, none], 1) ∧
    obs F4 (SET ++ [rl 3, ks 0 1, sw T0 0 2]) (fun s => ret (waitSetWaitBy s T0 0 3)) =
      .ok (.results ⟨.success, .report ⟨[0], []⟩⟩) ∧
    obs F4 (SET ++ [cs T3 0 1]) (fun s => ret (waitSetWaitBy s T0 0 2)) =
      .ok (.results ⟨.success, .report ⟨[1], []⟩⟩) ∧
    obs F4 (SET ++ [sw T0 0 1, rl 3]) (get fun s => (res T0 s, regs T0 s, run T0 s)) =
      .ok (report [] [3], [some (NR 0), some (ER 0), none, none], .ready) ∧
    obs F4 (SET ++ [sw T0 0 1, ks 0 4])
        (fun s => (waitBy s T0 (h 0 1) 0 3).map fun (s', r) => (res T0 s', r)) =
      .ok (report [0] [], .results ⟨.success, .bits 4⟩) ∧
    obs F4 (SET ++ [re 0 1]) (fun s => (waitSetWaitBy s T0 0 2).map fun (s', r) =>
        (s.waits.sources (party s T0), r, regs T0 s')) =
      .ok (List.replicate 4 none, .results ⟨.success, .report ⟨[], [1]⟩⟩,
        [some (NR 0), none, none, some (NR 3)]) ∧
    [[ins T1 8 1 15, sd T1 2 T0, ad T0 0 0, ad T0 1 8, rv T1 1],
        [ins T0 8 1 2, ad T0 0 0, ad T0 1 8, cl T0]].map
        (fun l => obs F4 l (fun s => ret (waitSetWaitBy s T0 0 2))) =
      List.replicate 2 (.ok (.results ⟨.success, .report ⟨[], [1]⟩⟩))

/-- **WAIT-R07, rejected.** "A wait set without a registration is refused", with
`EmptyWaitSet`; and a wait whose deadline has passed, when it is made or while
it blocks, ends with `Timeout` and no report, the registrations as they
were.
Feature: `krepi.kernel.waits`. -/
def ReportsRejected : Prop :=
  (waitSetWaitBy F4 T0 0 1).map (·.2) = .error (.waits .emptyWaitSet) ∧
    obs F4 (SET ++ [rl 3, ks 0 1])
        (fun s => (waitSetWaitBy s T0 5 5).map fun (s', r) => (r, regs T0 s')) =
      .ok (.results (.only .timeout), [some (NR 0), some (ER 0), none, some (NR 3)]) ∧
    obs F4 (SET ++ [sw T0 5 1, ex 5]) (get fun s => (res T0 s, regs T0 s)) =
      .ok (only .timeout, [some (NR 0), some (ER 0), none, some (NR 3)])

/-! ## WAIT-R08: single winner -/

/-- Three waiters of N3 in the order of their waits: T0 on `SET` at 1, T2
directly at 2 and T1 directly at 3, the two through `8@1`. -/
def QUEUE : List Step :=
  SET ++ [ins T1 8 3 2, ins T2 8 3 2, sw T0 0 1, wt T2 8 0 2, wt T1 8 0 3]

/-- **WAIT-R08, accepted.** Each event completes "of the waiters of a
notification, the first that began to wait directly, and only when no thread
waits on it directly the first of its wait-set waiters; of a call queued on an
endpoint, its bound thread when that waits on its wait set": three signals of
N3 complete T2, T1 and T0, the last with a report that keeps the word; and T3's
call to E0 completes T0.
Feature: `krepi.kernel.waits`. -/
def WinnersAccepted : Prop :=
  obs F4 QUEUE (fun s => ret (kernelSignal s (NR 3) 1)) = .ok (some (TR T2)) ∧
    obs F4 (QUEUE ++ [ks 3 1]) (fun s => ret (kernelSignal s (NR 3) 2)) = .ok (some (TR T1)) ∧
    obs F4 (QUEUE ++ [ks 3 1, ks 3 2]) (fun s => ret (kernelSignal s (NR 3) 4)) =
      .ok (some (TR T0)) ∧
    obs F4 (QUEUE ++ [ks 3 1, ks 3 2, ks 3 4])
        (get fun s => (res T2 s, res T1 s, res T0 s, word 3 s)) =
      .ok (bits 1, bits 2, report [3] [], 4) ∧
    obs F4 (SET ++ [sw T0 0 1, cs T3 0 2])
        (get fun s => (res T0 s, run T0 s, (s.ipc.replyAt T3).call)) =
      .ok (report [1] [], .ready, .queued)

/-- **WAIT-R08, rejected.** "Each event completes at most one waiter", and "The
other waiters keep waiting": after the first signal, T0 and T1 wait on N3 as
before, in their order, with no result, and the word is 0; and a call to E0
does not end a wait of T0 on N0.
Feature: `krepi.kernel.waits`. -/
def WinnersRejected : Prop :=
  obs F4 (QUEUE ++ [ks 3 1]) (get fun s => (rec T0 s, res T0 s, word 3 s)) =
      .ok ((.waitSet, 1), none, 0) ∧
    obs F4 (QUEUE ++ [ks 3 1])
        (get fun s => (rec T1 s, res T1 s, s.waits.queue (.waiters 3))) =
      .ok ((.notification, 1), none, [T0, T1]) ∧
    obs F4 [wt T0 0 0 1, cs T3 0 2] (get fun s => (rec T0 s, res T0 s, run T0 s)) =
      .ok ((.notification, 1), none, .blocked)

/-! ## WAIT-R09: cancellation -/

/-- T0 blocked with the deadline 10 in each kind of wait: on N0, on `SET`, in a
sleep, in a call and in a receive. -/
def BLOCKED : List (List Step) :=
  [[wt T0 0 10 1], SET ++ [sw T0 10 1], [sl T0 10 1], [cs T0 10 1], [rs T0 10 1]]

/-- **WAIT-R09, accepted.** Criterion: "the kill of a thread blocked in each kind
of wait leaves no queue naming it": the kill at 2 ends the wait, writes no
result and leaves T0 blocked and in no queue of this component or of an
endpoint.
Feature: `krepi.kernel.waits`. -/
def CancellationsAccepted : Prop :=
  BLOCKED.map (fun l => obs F4 (l ++ [kl T0 2])
      (get fun s => (rec T0 s, res T0 s, run T0 s, named T0 s))) =
    List.replicate 5 (.ok ((.none, 1), none, .blocked, false))

/-- **WAIT-R09, rejected.** "A timeout whose deadline passes in the transition of
the kill wins against the kill", which then has no effect, in each kind of wait,
a sleep with success; and `cancel` of a thread without a wait changes nothing,
and the kill of a paused thread clears its pause and keeps its outcome.
Feature: `krepi.kernel.waits`. -/
def CancellationsRejected : Prop :=
  BLOCKED.map (fun l => obs F4 (l ++ [ex 10]) (fun s => (kill s T0 10).map fun (s', b) =>
      (b, (res T0 s').map (·.results.status), rec T0 s'))) =
      [.ok (false, some .timeout, .none, 1), .ok (false, some .timeout, .none, 1),
        .ok (false, some .success, .none, 1), .ok (false, some .timeout, .none, 1),
        .ok (false, some .timeout, .none, 1)] ∧
    (F4.waits.cancel (TR T0)).map (fun w => decide (w = F4.waits)) = .ok true ∧
    obs F4 [ins T1 8 1 15, sd T1 2 T0, wt T0 8 0 1, rv T1 2, kl T0 3]
        (get fun s => (res T0 s, (s.waits.waitAt T0).pause, run T0 s)) =
      .ok (only .revoked, none, .blocked)

/-! ## WAIT-R10: revocation -/

/-- Waits through `8@1` of T1, a capability to N1 with every right: T0 on N1
through a copy, at 1; T2 on a wait set of N2 at position 0 and N1 through a copy
at position 1, at 1; and T3 on N1 through a capability of its own, at 1. T1
then revokes `8@1`, at 2, once. -/
def REVOKED : List Step :=
  [ins T1 8 1 15, sd T1 2 T0, sd T1 2 T2, ins T3 9 1 2, ad T2 0 0, ad T2 1 8, wt T0 8 0 1,
    sw T2 0 1, wt T3 9 0 1, rv T1 2]

/-- The end of a wait by a revocation: the result of the thread, its pause and
whether it is ready. -/
structure Paused where
  result : Option Written
  pause : Option EntryRef
  run : Ipc.RunState
  deriving DecidableEq, Repr

/-- The end of the wait of `i`. -/
def paused (i : Nat) (s : Joint) : Paused := ⟨res i s, (s.waits.waitAt i).pause, run i s⟩

/-- **WAIT-R10, accepted.** Criterion: "for each kind of wait, the settlement,
the pause and its end at its step hold": the pending transition ends T0's wait
as revoked and T2's with position 1 reported removed, each paused; the step
that removes the two copies makes both ready with their results; a call through
a copy of a capability to E1 ends and pauses in the same way; and so does T0's
receive on E0 through a copy, which the next step makes ready.
Feature: `krepi.kernel.waits`. -/
def RevocationsAccepted : Prop :=
  [T0, T2].map (fun i => obs F4 REVOKED (get (paused i))) =
      [.ok ⟨only .revoked, some (cap T0 8), .blocked⟩,
        .ok ⟨report [] [1], some (cap T2 8), .blocked⟩] ∧
    obs F4 REVOKED (get (regs T2)) = .ok [some (NR 2), none, none, none] ∧
    [T0, T2].map (fun i => obs F4 (REVOKED ++ [rv T1 3]) (get (paused i))) =
      [.ok ⟨only .revoked, none, .ready⟩, .ok ⟨report [] [1], none, .ready⟩] ∧
    obs F4 [fun s => (install s T1 8 .endpoint (ER 1) 13).map (·.1), sd T1 1 T0,
        fun s => (callBy s T0 (h 8 1) 1 2 0 1).map (·.1), rv T1 2] (get (paused T0)) =
      .ok ⟨only .revoked, some (cap T0 8), .blocked⟩ ∧
    [[rv T1 2], [rv T1 2, rv T1 3]].map (fun l => obs F4 ([
        fun s => (install s T1 8 .endpoint (ER 0) 15).map (·.1), sd T1 2 T0,
        fun s => (receiveBy s T0 (h 8 1) 0 1).map (·.1)] ++ l) (get (paused T0))) =
      [.ok ⟨only .revoked, some (cap T0 8), .blocked⟩, .ok ⟨only .revoked, none, .ready⟩]

/-- **WAIT-R10, rejected.** Only "every wait through a capability of its subtree
settles": T3's wait on N1, through a capability outside the subtree, stays
pending; and T0's pause ends only with the capability that it names: `unpause`
with another one gives no thread and changes nothing.
Feature: `krepi.kernel.waits`. -/
def RevocationsRejected : Prop :=
  obs F4 REVOKED (get fun s => (rec T3 s, s.waits.queue (.waiters 1))) =
      .ok ((.notification, 1), [T3]) ∧
    obs F4 REVOKED (get (paused T3)) = .ok ⟨none, none, .blocked⟩ ∧
    obs F4 REVOKED (kept (·.unpause (TR T0) (cap T0 0))) = .ok (true, none)

/-! ## WAIT-R11: release of a source -/

/-- **WAIT-R11, accepted.** Criterion: "the drain of a notification with direct
and wait-set waiters in mixed order completes them in the order of
registration": the release of N3 with the waiters of `QUEUE` ends the waits of
T0, T2 and T1 in this order, T0's with position 3 reported removed and the
direct ones with `PeerClosed`. The release of E0 ends the wait of T0, its bound
thread, on `SET`: position 1 is reported removed and alone cleared, and T0 is
ready.
Feature: `krepi.kernel.waits`. -/
def ReleasesAccepted : Prop :=
  obs F4 QUEUE (fun s => ret (releaseNotification s (NR 3))) = .ok [T0, T2, T1] ∧
    obs F4 (QUEUE ++ [rl 3]) (get fun s => (res T0 s, res T2 s, res T1 s)) =
      .ok (report [] [3], only .peerClosed, only .peerClosed) ∧
    obs F4 (SET ++ [sw T0 0 1]) (fun s => (releaseEndpoint s (ER 0) 2).map fun (s', ts) =>
        (ts, res T0 s', regs T0 s', run T0 s')) =
      .ok ([T0], report [] [1], [some (NR 0), none, none, some (NR 3)], .ready)

/-- **WAIT-R11, rejected.** A drain of N without a waiter, and one of E whose
bound thread U waits on a wait set without it, give none and change nothing;
and "after its release a capability to it fails its lookup, and its word
is cleared": after the release of N with the word 1, a signal and a wait through
T's capability and a signal by the reference are `StaleReference`, and the word
is 0.
Feature: `krepi.kernel.waits`. -/
def ReleasesRejected : Prop :=
  obs F [ks 0 1] (kept (·.drain (.notification (NR 0)))) = .ok (true, none) ∧
    obs F [ad U 0 0, sw U 0 1] (kept (·.drain (.endpoint (ER 0) (TR U)))) = .ok (true, none) ∧
    obs F [ks 0 1, rl 0] (fun s => ret (signalBy s T (h 0 1) 1 2)) =
      .error (.waits .staleReference) ∧
    obs F [ks 0 1, rl 0] (fun s => ret (waitBy s T (h 0 1) 0 2)) =
      .error (.waits .staleReference) ∧
    obs F [ks 0 1, rl 0] (fun s => ret (kernelSignal s (NR 0) 1)) =
      .error (.waits .staleReference) ∧
    obs F [ks 0 1, rl 0] (get (word 0)) = .ok 0

/-! ## WAIT-R12: time as an argument -/

/-- **WAIT-R12, accepted.** Criterion: "the same calls with the same times give
the same results": T's wait with the deadline 10 at 9 leaves the same state of
this component after calls at 1 and at 8 that begin no wait, so only its own
time counts; and the deadline $2^{64} - 1$ blocks at the last time, $2^{63} -
1$, whose expiry does not reach it.
Feature: `krepi.kernel.waits`. -/
def TimesAccepted : Prop :=
  obs F [sl T 0 1, wt T 0 10 9] (get (·.waits)) = obs F [sl T 0 8, wt T 0 10 9] (get (·.waits)) ∧
    obs F [sl T 0 1, wt T 0 10 9] (get (rec T)) = .ok (.notification, 1) ∧
    obs F [wt T 0 18446744073709551615 9223372036854775807, ex 9223372036854775807]
        (get (rec T)) = .ok (.notification, 1)

/-- **WAIT-R12, rejected.** "Every entry that depends on time takes the time of
its transition as an argument": with the deadline 10, a wait, a sleep and a wait
on a wait set block at 9 and return at once at 10, with `Timeout` but for the
sleep, and the beginning of a call is refused at 10.
Feature: `krepi.kernel.waits`. -/
def TimesRejected : Prop :=
  [9, 10].map (fun t => (waitBy F T (h 0 1) 10 t).map (·.2)) =
      [.ok .blocked, .ok (.results (.only .timeout))] ∧
    [9, 10].map (fun t => (sleepBy F T 10 t).map (·.2)) =
      [.ok .blocked, .ok (.results (.only .success))] ∧
    [9, 10].map (fun t => obs F [ad T 0 0] (fun s => ret (waitSetWaitBy s T 10 t))) =
      [.ok .blocked, .ok (.results (.only .timeout))] ∧
    [9, 10].map (fun t => (F.waits.begin (TR T) .call (ER 0) (cap T 1) none 10 t).map fun _ => ()) =
      [.ok (), .error .invalidState]

/-! ## WAIT-R13: no change on failure -/

/-- Refused calls of `i`: a signal of no bits, a wait through an empty slot, a
wait on an empty wait set, a removal of a free position and a registration at the
position 4. -/
def refused (i : Nat) : List Step :=
  [tryStep (sg i 0 0 1), tryStep (wt i 9 0 1), tryStep (sw i 0 1),
    tryStep fun s => (removeSourceBy s i 0).map (·.1), tryStep (ad i 4 0)]

/-- **WAIT-R13, accepted.** Criterion: "a call that gives it leaves every field
compared before and after unchanged": the refused calls of T and of U leave the
fixture as it was, and T's wait after those of T and its completion after those
of U are as without them.
Feature: `krepi.kernel.waits`. -/
def NoChangeAccepted : Prop :=
  obs F (refused T ++ refused U) (get fun s => decide (s = F)) = .ok true ∧
    obs F (refused T ++ [WAIT] ++ refused U ++ [ks 0 1])
        (get fun s => (rec T s, res T s, word 0 s)) = .ok ((.none, 1), bits 1, 0)

/-- **WAIT-R13, rejected.** Criterion: "for each error of the contract, a call
that gives it": each gives its error and no state, in the order of the error
table; those of WAIT-R02, WAIT-R06 and WAIT-R07 are in their tests. The
capability `8@1` of T0 descends from one of T1 whose revocation is pending, and
that of T is the source of a pending move.
Feature: `krepi.kernel.waits`. -/
def NoChangeRejected : Prop :=
  (signalBy F T (h 0 1) 0 1).map (·.2) = .error (.waits .invalidBits) ∧
    (waitBy F T (h 12 1) 0 1).map (·.2) = .error (.waits .invalidHandle) ∧
    (waitBy F T (h 9 1) 0 1).map (·.2) = .error (.waits .noCapability) ∧
    (waitBy F T (h 0 2) 0 1).map (·.2) = .error (.waits .staleHandle) ∧
    (waitBy F T (h 1 1) 0 1).map (·.2) = .error (.waits .wrongType) ∧
    (F.waits.complete ⟨9, 1, 1⟩ 1 .timeout).map (·.2) = .error .wrongPool ∧
    (F.waits.complete ⟨2, 1, 2⟩ 1 .timeout).map (·.2) = .error .staleReference ∧
    obs F [ins T 8 0 2] (fun s => ret (signalBy s T (h 8 1) 1 1)) =
      .error (.waits .permissionDenied) ∧
    obs F4 [ins T1 8 1 15, sd T1 2 T0, rv T1 1] (fun s => ret (waitBy s T0 (h 8 1) 0 2)) =
      .error (.waits .revocationPending) ∧
    obs F [ins T 8 0 7] (fun s =>
      match s.waits.caps.reserve (Ipc.processRef s.ipc T) (h 8 1) 2 .move
        (Ipc.processRef s.ipc U) 8 with
      | .ok (c, _) => ret (waitBy (s.setCaps c) T (h 8 1) 0 1)
      | .error _ => .ok .blocked) = .error (.waits .transferPending) ∧
    obs F [WAIT] (fun s => (s.waits.begin (TR T) .call (ER 0) (cap T 1) none 0 2).mapError .waits
      |>.map fun _ => ()) = .error (.waits .invalidState)

end Krepi.SpecTests.Waits
