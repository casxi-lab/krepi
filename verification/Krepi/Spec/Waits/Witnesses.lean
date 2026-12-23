module

public import Krepi.Spec.Waits.Tokens
public import Krepi.Spec.Capabilities.Transfer

/-!
# Waits: witnesses

Theorems that witness that the specification of the `waits` component is not
vacuous: for each of the seventeen functions of the entry table of its
contract (`docs/domains/ipc-waits/waits/contract.md`, `Entry points`), one
input on which it succeeds, with the values that it gives; and for each error
that the contract gives a function, one input on which it fails with that
error, for `signal` and for `drain` with each form of its target, for
`check_source` with a capability of each kind of source where the error depends
on it, and for the `InvalidState` of `begin` with each of its three reasons. Every
expected value is a literal worked out from the contract, never computed by the
specification; a refused call gives its error and no state, so the state before it
is the state after it.

For each pair of consecutive checks whose results differ, a witness gives an
input that meets both and states the result of the earlier: of `signal`,
`check_source` and `wait_set_add`, whose checks give errors; and of `wait`,
`sleep`, `wait_set_wait` and `begin`, where a deadline that has passed, a word
that is not 0, a report or `InvalidState` ends the call before the check of the
generation. Three rejections are such witnesses themselves: that of
`wait_set_remove` at position 4, which holds no registration either, and those
of `begin` and of `deliver` with a stale reference, whose thread slots are in a
state that `InvalidState` refuses. Every such pair can hold together on one
input. The two variants of the specification that reject every input or accept
every input are refuted by `notAlwaysRejecting` and `notAlwaysSucceeding`. The
last group witnesses the forms of the effects that the contract tells apart:
the winner of a signal and what it does to the word, the two sets of a report,
the sources that a call finds removed and those that a completion reports ready
beside its event, the order of the expiry and of a drain, the drain of an
endpoint, and the completions that write no result or give no thread. A bound
thread that is not live is among them and not among the rejections, since
`drain` gives none for it. Each witness is proved
by `decide +kernel`.

The inputs start from `base`: the threads A, B, C and D in thread slots 0 to
3, their processes in process slots 0 to 3, the notifications N0 and N1 in
notification slots 0 and 1, and the endpoint E in endpoint slot 0, whose bound
thread the composers take to be A; no thread waits, and every saved context
passes `validate`. A's table holds N0 at slot 0 and N1 at slot 1, each with
every right, E at slot 2 with RECEIVE and B's process at slot 3 with OBSERVE;
B's table holds copies of A's `0@1` and `1@1` with SIGNAL and WAIT at slots 0
and 1, C's copies with WAIT alone there, and D's a copy of `0@1` with SIGNAL
alone at slot 0. Every thread calls with its own process, as the dispatch of
its system calls passes it. Other inputs come from `base` by entries of this
component that succeed, or change one of them in the way that its docstring
says, some into states that no sequence of entries makes but that the entries
take: a generation of $2^{64} - 1$, a saved context that `validate` refuses, a
capability marked for revocation, the source of a pending move, of generation 2 or
with SEND alone, a thread slot of generation 2, a released notification or
endpoint, a wait set with one endpoint at two positions, a call whose two entries
are copies of one capability, and the record of a call with another kind. Handles
are written `<slot>@<g>` in the docstrings.
-/

@[expose] public section

namespace Krepi.Spec.Waits.Witnesses

open Krepi.Spec.Waits
open Krepi.Spec.Objects (ObjectRef ObjectTable Capacities Pool)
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

/-! ## Results of calls -/

/-- The value of a call that succeeds, or the default value. -/
def valueOf [Inhabited α] (r : Except ε α) : α := r.toOption.getD default

/-- The state after a call that succeeds and gives a value beside it, or the
default state. -/
def after [Inhabited α] (r : Except WaitsError (State × α)) : State := (valueOf r).1

/-- The error of a call that fails, none for one that succeeds. -/
def errOf : Except WaitsError α → Option WaitsError
  | .ok _ => none
  | .error e => some e

/-- Whether a call succeeds with a value that satisfies `p`. -/
def okWith (r : Except WaitsError α) (p : α → Bool) : Bool :=
  match r with
  | .ok v => p v
  | .error _ => false

/-- A call that succeeds with a value that satisfies a predicate succeeds. -/
private theorem exists_of_okWith {r : Except WaitsError α} {p : α → Bool}
    (h : okWith r p = true) : ∃ v, r = .ok v := by
  cases r with
  | ok v => exact ⟨v, rfl⟩
  | error e => simp [okWith] at h

/-- A call that fails with an error fails. -/
private theorem exists_of_errOf {r : Except WaitsError α} {e : WaitsError}
    (h : errOf r = some e) : r = .error e := by
  cases r with
  | ok v => simp [errOf] at h
  | error e' => simp only [errOf, Option.some.injEq] at h; subst h; rfl

/-! ## Objects, handles and capabilities -/

/-- The threads A, B, C and D, in thread slots 0 to 3. -/
def A : ObjectRef := ⟨2, 0, 1⟩
@[inherit_doc A] def B : ObjectRef := ⟨2, 1, 1⟩
@[inherit_doc A] def C : ObjectRef := ⟨2, 2, 1⟩
@[inherit_doc A] def D : ObjectRef := ⟨2, 3, 1⟩

/-- The processes of A, B, C and D, in process slots 0 to 3. -/
def PA : ObjectRef := ⟨1, 0, 1⟩
@[inherit_doc PA] def PB : ObjectRef := ⟨1, 1, 1⟩
@[inherit_doc PA] def PC : ObjectRef := ⟨1, 2, 1⟩
@[inherit_doc PA] def PD : ObjectRef := ⟨1, 3, 1⟩

/-- The threads with their processes. -/
def pA : Party := ⟨A, PA⟩
@[inherit_doc pA] def pB : Party := ⟨B, PB⟩
@[inherit_doc pA] def pC : Party := ⟨C, PC⟩
@[inherit_doc pA] def pD : Party := ⟨D, PD⟩

/-- The endpoint E and the notifications N0 and N1. -/
def E : ObjectRef := ⟨3, 0, 1⟩
@[inherit_doc E] def N0 : ObjectRef := ⟨4, 0, 1⟩
@[inherit_doc E] def N1 : ObjectRef := ⟨4, 1, 1⟩

/-- A reference of no pool of the table, and stale references of A and of
N0. -/
def FOREIGN : ObjectRef := ⟨9, 0, 1⟩
@[inherit_doc FOREIGN] def STALE_A : ObjectRef := ⟨2, 0, 2⟩
@[inherit_doc FOREIGN] def STALE_N0 : ObjectRef := ⟨4, 0, 2⟩

/-- The handles `0@1` to `3@1`; `4@1`, beyond the four slots of a table; and
`0@2`, of another generation. -/
def H0 : UInt64 := 65536
@[inherit_doc H0] def H1 : UInt64 := 65537
@[inherit_doc H0] def H2 : UInt64 := 65538
@[inherit_doc H0] def H3 : UInt64 := 65539
@[inherit_doc H0] def OUT : UInt64 := 65540
@[inherit_doc H0] def OLD : UInt64 := 131072

/-- The entry reference of slot `i` of the table of process slot `p`, each at
generation 1: `ref 0 0` is that of the capability of A to N0. -/
def ref (p : UInt32) (i : UInt16) : EntryRef := ⟨p, 1, i, 1⟩

/-- The largest generation of a wait, $2^{64} - 1$. -/
def GMAX : UInt64 := 18446744073709551615

/-- The capacities: four processes and threads, one endpoint, two
notifications and four slots in each capability table. -/
def CAPS : Capacities := ⟨⟨4, 4, 1, 2, 1, 4, 1, 0, 0, 0, 0, 0⟩, 1, 1⟩

/-- Slot `i` of pool `p` occupied for the kernel domain, or the table as it
was. -/
def occupy (t : ObjectTable) (p : Pool) (i : Nat) : ObjectTable :=
  match (t.slot? p i).map fun x => t.occupyCopy p i .kernel x (t.counts p) with
  | some (.ok (x, c, _)) => (t.setSlot p i x).setCounts p c
  | _ => t

/-- The capabilities state with the capabilities of the four processes
installed and copied. -/
def caps0 : Capabilities.State :=
  let t := (List.range 4).foldl (fun t i => occupy (occupy t .process i) .thread i)
    (valueOf (ObjectTable.new CAPS 1 ⟨4, 4, 1, 2, 1⟩))
  let t := occupy (occupy (occupy t .endpoint 0) .notification 0) .notification 1
  let c := Capabilities.State.init t (valueOf (Capabilities.Tables.new CAPS 16))
  let inst (c : Capabilities.State) (i : UInt64) (k : Objects.Kind) (r : ObjectRef)
      (rights : UInt64) : Capabilities.State := (valueOf (c.install PA i k r rights 0)).1
  let c := inst (inst (inst (inst c 0 .notification N0 15) 1 .notification N1 15) 2 .endpoint E 2)
    3 .process PB 1
  let copy (c : Capabilities.State) (h rights : UInt64) (p : ObjectRef) (i : UInt64) :
      Capabilities.State :=
    let (c, r) := valueOf (c.reserve PA h rights .copy p i)
    (valueOf (c.commit r)).1
  copy (copy (copy (copy (copy c H0 3 PB 0) H1 3 PB 1) H0 2 PC 0) H1 2 PC 1) H0 1 PD 0

/-! ## Inputs -/

/-- No thread waits; every saved context has its entry and its stack in the EL0
window. -/
def base : State :=
  let s := State.init caps0 ⟨0x4000000000, 0x4000000000, 0x4000000000, 0x4000000000⟩
  (List.range 4).foldl (fun s i =>
    s.modifyThread i fun x => { x with context := .new 0x4000001000 0x4000200000 }) s

/-- The state after the operation `wait_set_add` of a notification or of an
endpoint whose bound thread is the caller. -/
def add (s : State) (p : Party) (position h : UInt64) : State :=
  valueOf do
    let x ← s.checkSource p position h
    s.waitSetAdd p position x

/-- The state with the wait generation of thread slot `t` set to `g`. -/
def waitGen (s : State) (t : Nat) (g : UInt64) : State :=
  s.modifyWait t fun w => { w with generation := g }

/-- The state with the entry of slot `i` of the table of process slot `p`
changed by `f`. -/
def withEntry (s : State) (p i : Nat) (f : Entry → Entry) : State :=
  match s.caps.entry? p i with
  | some e => { s with caps := s.caps.setEntry p i (f e) }
  | none => s

/-- The state with the entry of slot `i` of the table of process slot `p`
marked for revocation. -/
def marked (s : State) (p i : Nat) : State :=
  withEntry s p i fun e => { e with revocation := .removing }

/-- The state with the entry of slot `i` of the table of process slot `p` the
source of a pending move into D[3]. -/
def moving (s : State) (p i : Nat) : State :=
  withEntry s p i fun e => { e with moving := ref 3 3 }

/-- The state with the object `r` of slot 0 of the pool `p` released, N0 by
default, as the destruction of its owner releases it: the capabilities to it
stay until they are deleted. -/
def released (s : State) (p : Pool := .notification) (r : ObjectRef := N0) : State :=
  let t := s.caps.objects
  match (t.slot? p 0).map fun x => ObjectTable.releaseCopy p r x (t.counts p) with
  | some (.ok (x, c)) =>
    { s with caps := { s.caps with objects := (t.setSlot p 0 x).setCounts p c } }
  | _ => s

/-- The state with thread slot 0 at generation 2, as the release of its thread and
a new thread in the slot leave it: A is then the reference `STALE_A`. -/
def reused (s : State) : State :=
  let t := s.caps.objects
  match t.slot? .thread 0 with
  | some x => { s with caps := { s.caps with
      objects := t.setSlot .thread 0 { x with generation := 2 } } }
  | none => s

/-- `base` after a signal of N0 with the bits 5. -/
def word5 : State := after (base.signal (.reference N0) 5)

/-- A waits on N0 from 1, without a deadline. -/
def aWaits : State := after (base.wait pA H0 0 1)

/-- A with N0 registered at position 1 and E at position 2. -/
def aSources : State := add (add base pA 1 H0) pA 2 H2

/-- A waits on that wait set from 1, without a deadline. -/
def aSet : State := after (aSources.waitSetWait pA 0 [] 1)

/-- B waits on N0 from 1, without a deadline. -/
def bWaits : State := after (base.wait pB H0 0 1)

/-- B's wait on N0 settled by a revocation of `0@1` of A: B is paused until the
step that removes its capability to N0. -/
def bPaused : State := after (bWaits.complete B 1 (.revoked (ref 1 0) []))

/-- A waits in a call to E from 1 with the deadline 9, with a transfer of its
`0@1`. -/
def aCalls : State := valueOf (base.begin A .call E (ref 0 2) (some (ref 0 0)) 9 1)

/-- B waits on N0 from 1 with the deadline 7, C sleeps from 2 until 5, and A
waits on N1 from 3 with the deadline 7. -/
def threeDeadlines : State :=
  after ((after ((after (base.wait pB H0 7 1)).sleep pC 5 2)).wait pA H1 7 3)

/-- C waits on its wait set with N0 at position 0 from 1; then B waits on N0
from 2; then A waits on its wait set of `aSources` from 3. -/
def mixedQueue : State :=
  let s := after ((add aSources pC 0 H0).waitSetWait pC 0 [] 1)
  after ((after (s.wait pB H0 0 2)).waitSetWait pA 0 [] 3)

/-- C waits on its wait set with N1 at position 0 from 1, and then A on that of
`aSources` with N1 at position 0; a signal of N1 with the bits 4 has completed C
and left the word, and A keeps waiting. -/
def besideWord : State :=
  let s := after ((add (add aSources pA 0 H1) pC 0 H1).waitSetWait pC 0 [] 1)
  after ((after (s.waitSetWait pA 0 [] 2)).signal (.reference N1) 4)

/-! ## Successes -/

/-- `signal` of D through `0@1` with the bits 4 while A waits on N0: it gives A,
whose result is success with the bits, in six registers, and N0 has the word 0
and no waiter. And with a thread of generation 2 in the slot of A: its reference. -/
theorem signalOk :
    okWith (aWaits.signal (.handle pD H0) 4) (fun (s, r) =>
      r == some A && (s.threadAt 0).results == some ⟨.six, ⟨.success, .bits 4⟩⟩ &&
        (s.waitAt 0).kind == .none && s.notificationAt 0 == .cleared) = true ∧
      okWith ((reused aWaits).signal (.reference N0) 4) (·.2 == some STALE_A) = true := by
  decide +kernel

/-- `wait` of A on N0 at 1 with the deadline 9: it blocks at the generation 1
through its capability, in both queues of N0 and in the deadline table. And
through `0@2`, the capability of slot 0 at generation 2: through that one. -/
theorem waitOk :
    okWith (base.wait pA H0 9 1) (fun (s, r) =>
      r == .blocked && (s.waitAt 0).kind == .notification && (s.waitAt 0).source == some N0 &&
        (s.waitAt 0).entries == [ref 0 0] && (s.waitAt 0).generation == 1 &&
        s.queue (.waiters 0) == [0] && s.queue (.direct 0) == [0] &&
        s.queue .deadlines == [0]) = true ∧
      okWith ((withEntry base 0 0 ({ · with generation := 2 })).wait pA OLD 0 1) (fun (s, r) =>
        r == .blocked && (s.waitAt 0).entries == [⟨0, 1, 0, 2⟩]) = true := by
  decide +kernel

/-- `sleep` of A at 1 until 9: it blocks at the generation 1 on no object, in
the deadline table. -/
theorem sleepOk :
    okWith (base.sleep pA 9 1) (fun (s, r) =>
      r == .blocked && (s.waitAt 0).kind == .sleep && (s.waitAt 0).source == none &&
        (s.waitAt 0).generation == 1 && s.queue .deadlines == [0]) = true := by
  decide +kernel

/-- `check_source` of A at position 3: `0@1` is the notification N0, and `2@1`
the endpoint E, each with its entry. -/
theorem checkSourceOk :
    base.checkSource pA 3 H0 = .ok ⟨.notification, N0, ref 0 0⟩ ∧
      base.checkSource pA 3 H2 = .ok ⟨.endpoint, E, ref 0 2⟩ := by
  decide +kernel

/-- `wait_set_add` of A of N0 at position 3: registered there, in no queue. And,
while position 1 registers N0, of a later notification of its slot at position 0:
another object, so no duplicate. -/
theorem waitSetAddOk :
    okWith (base.waitSetAdd pA 3 ⟨.notification, N0, ref 0 0⟩) (fun s =>
      s.registrationAt 0 3 == some ⟨⟨.notification, N0, ref 0 0⟩, .none⟩ &&
        s.queue (.waiters 0) == []) = true ∧
      okWith (aSources.waitSetAdd pA 0 ⟨.notification, STALE_N0, ref 0 0⟩) (fun s =>
        (s.registrationAt 0 0).isSome && (s.registrationAt 0 1).isSome) = true := by
  decide +kernel

/-- `wait_set_remove` of A at position 1: N0 removed, E kept. -/
theorem waitSetRemoveOk :
    okWith (aSources.waitSetRemove pA 1) (fun s =>
      s.registrationAt 0 1 == none && (s.registrationAt 0 2).isSome) = true := by
  decide +kernel

/-- `sources` of A: E, at position 2; also while the capability through which A
registered it, marked for revocation, fails its lookup, since E is live. And with
an endpoint, E again, set at position 0 as well: at both positions. -/
theorem sourcesOk :
    aSources.sources pA = [none, none, some E, none] ∧
      (marked aSources 0 2).sources pA = [none, none, some E, none] ∧
      (aSources.setRegistration 0 0 (some ⟨⟨.endpoint, E, ref 0 2⟩, .none⟩)).sources pA =
        [some E, none, some E, none] := by
  decide +kernel

/-- `wait_set_wait` of A at 1 with the deadline 9, with N0 and E registered and
nothing ready: it blocks, in the waiter queue of N0, not in its direct queue,
and in the deadline table. And with N0 registered through `0@2`, the capability
of slot 0 at generation 2: its lookup finds it again, so it blocks. And with E
alone registered and the deadline 9: a wait of the same kind. -/
theorem waitSetWaitOk :
    okWith (aSources.waitSetWait pA 9 [false, false, false, false] 1) (fun (s, r) =>
      r == .blocked && (s.waitAt 0).kind == .waitSet && (s.waitAt 0).generation == 1 &&
        s.queue (.waiters 0) == [0] && s.queue (.direct 0) == [] &&
        s.queue .deadlines == [0]) = true ∧
      okWith ((add (withEntry base 0 0 ({ · with generation := 2 })) pA 1 OLD).waitSetWait pA 0
        [] 1) (fun (s, r) => r == .blocked && s.queue (.waiters 0) == [0]) = true ∧
      okWith ((add base pA 2 H2).waitSetWait pA 9 [] 1) (fun (s, r) =>
        r == .blocked && (s.waitAt 0).kind == .waitSet) = true := by
  decide +kernel

/-- `begin` of a call of A to E at 1 with the deadline 9 and a transfer: its
record at the generation 1, with both entries and the form of six registers, in
the deadline table. -/
theorem beginOk :
    okWith (base.begin A .call E (ref 0 2) (some (ref 0 0)) 9 1) (fun s =>
      s.waitAt 0 == { WaitRecord.fresh with
        kind := .call, source := some E, entries := [ref 0 2, ref 0 0], generation := 1,
        deadline := 9, form := .six } && s.queue .deadlines == [0]) = true := by
  decide +kernel

/-- `deliver` of A's queued call: its wait no longer goes through the source of
its transfer. -/
theorem deliverOk :
    okWith (aCalls.deliver A) (fun s =>
      (s.waitAt 0).entries == [ref 0 2] && (s.waitAt 0).kind == .call) = true := by
  decide +kernel

/-- `complete` of A's wait on N0 at the generation 1 with `Timeout`: it gives A,
whose result is `Timeout`, out of the queues of N0. And of A's call with success:
its result has the five values that the composer passes; with the error of a
refused delivery, which gives A as well, with that error; and with `Cancelled`,
which gives no thread and writes no result. -/
theorem completeOk :
    okWith (aWaits.complete A 1 .timeout) (fun (s, r) =>
      r == some A && (s.threadAt 0).results == some ⟨.six, ⟨.timeout, .none⟩⟩ &&
        (s.waitAt 0).kind == .none && s.notificationAt 0 == .cleared) = true ∧
      okWith (aCalls.complete A 1 (.success (.registers 1 2 3 4 5))) (fun (s, r) =>
        r == some A && (s.threadAt 0).results ==
          some ⟨.six, ⟨.success, .registers 1 2 3 4 5⟩⟩) = true ∧
      okWith (aCalls.complete A 1 (.refused .loanDepth)) (fun (s, r) =>
        r == some A && (s.waitAt 0).kind == .none &&
          (s.threadAt 0).results == some ⟨.six, ⟨.refused .loanDepth, .none⟩⟩) = true ∧
      okWith (aCalls.complete A 1 .cancelled) (fun (s, r) =>
        r == none && (s.waitAt 0).kind == .none && (s.waitAt 0).pause == none &&
          (s.threadAt 0).results == none) = true := by
  decide +kernel

/-- `first_deadline` with the deadlines 7, 5 and 7: C's sleep until 5, with its
generation. And A's call with the deadline 9, as it is and with each other kind set
in its record: that kind. -/
theorem firstDeadlineOk :
    threeDeadlines.firstDeadline = some ⟨C, 1, 5, .sleep⟩ ∧
      [WaitKind.call, .receive, .notification, .waitSet].map (fun k =>
          (aCalls.modifyWait 0 ({ · with kind := k })).firstDeadline) =
        [some ⟨A, 1, 9, .call⟩, some ⟨A, 1, 9, .receive⟩, some ⟨A, 1, 9, .notification⟩,
          some ⟨A, 1, 9, .waitSet⟩] := by
  decide +kernel

/-- `source_ready` of E with A, which waits on its wait set: it gives A, whose
report has the position of E ready, and A keeps its registrations. -/
theorem sourceReadyOk :
    okWith (aSet.sourceReady E A) (fun (s, r) =>
      r == some A &&
        (s.threadAt 0).results == some ⟨.six, ⟨.success, .report ⟨[2], []⟩⟩⟩ &&
        s.queue (.waiters 0) == [] && (s.registrationAt 0 2).isSome) = true := by
  decide +kernel

/-- `drain` of N0 with A's wait on it: it gives A, with `PeerClosed`; a second
call gives none. And of N1, on which A waits directly with N0 and E registered:
A keeps both registrations. And with a thread of generation 2 in the slot of A, of
a direct waiter and of a wait-set waiter: its reference. -/
theorem drainOk :
    okWith (aWaits.drain (.notification N0)) (fun (s, r) =>
      r == some A && (s.threadAt 0).results == some ⟨.six, ⟨.peerClosed, .none⟩⟩ &&
        okWith (s.drain (.notification N0)) (·.2 == none)) = true ∧
      okWith ((after (aSources.wait pA H1 0 1)).drain (.notification N1)) (fun (s, r) =>
        r == some A && (s.threadAt 0).results == some ⟨.six, ⟨.peerClosed, .none⟩⟩ &&
          (s.registrationAt 0 1).isSome && (s.registrationAt 0 2).isSome) = true ∧
      [aWaits, aSet].map (fun s => okWith ((reused s).drain (.notification N0))
        (·.2 == some STALE_A)) = [true, true] := by
  decide +kernel

/-- `revoked` of B, which waits on N0, for a revocation of `0@1` of A, of which
B's capability is a copy: its generation and its entry, without a position. And
of A in a call whose two entries, set to C's copy and B's copy of that
capability, both lie in the subtree: the first. And of B for a revocation of `1@1`
of A, and of A, which does not wait: none, without an error. -/
theorem revokedOk :
    bWaits.revoked B (ref 0 0) = .ok (some ⟨1, ref 1 0, []⟩) ∧
      (aCalls.modifyWait 0 ({ · with entries := [ref 2 0, ref 1 0] })).revoked A (ref 0 0) =
        .ok (some ⟨1, ref 2 0, []⟩) ∧
      bWaits.revoked B (ref 0 1) = .ok none ∧ bWaits.revoked A (ref 0 0) = .ok none := by
  decide +kernel

/-- `unpause` of B with the entry that its pause names: it gives B, without a
pause. -/
theorem unpauseOk :
    okWith (bPaused.unpause B (ref 1 0)) (fun (s, r) =>
      r == some B && (s.waitAt 1).pause == none) = true := by
  decide +kernel

/-- `cancel` of A, which waits on N0: its wait ended without a result, out of
the queues of N0. -/
theorem cancelOk :
    okWith (aWaits.cancel A) (fun s =>
      (s.waitAt 0).kind == .none && (s.threadAt 0).results == none &&
        s.notificationAt 0 == .cleared) = true := by
  decide +kernel

/-! ## Rejections -/

/-- `signal` with the bits 0. -/
theorem signalInvalidBits : errOf (base.signal (.handle pA H0) 0) = some .invalidBits := by
  decide +kernel

/-- `signal` through `4@1`, beyond the table. -/
theorem signalInvalidHandle :
    errOf (base.signal (.handle pA OUT) 1) = some .invalidHandle := by
  decide +kernel

/-- `signal` of B through `2@1`, an empty slot. -/
theorem signalNoCapability : errOf (base.signal (.handle pB H2) 1) = some .noCapability := by
  decide +kernel

/-- `signal` through `0@2`, slot 0 holding a capability of generation 1. -/
theorem signalStaleHandle : errOf (base.signal (.handle pA OLD) 1) = some .staleHandle := by
  decide +kernel

/-- `signal` of A through `2@1`, an endpoint capability. -/
theorem signalWrongType : errOf (base.signal (.handle pA H2) 1) = some .wrongType := by
  decide +kernel

/-- `signal` through `0@1` after the release of N0. -/
theorem signalStaleReference :
    errOf ((released base).signal (.handle pA H0) 1) = some .staleReference := by
  decide +kernel

/-- `signal` of C through `0@1`, with WAIT alone. -/
theorem signalPermissionDenied :
    errOf (base.signal (.handle pC H0) 1) = some .permissionDenied := by
  decide +kernel

/-- `signal` through `0@1` marked for revocation. -/
theorem signalRevocationPending :
    errOf ((marked base 0 0).signal (.handle pA H0) 1) = some .revocationPending := by
  decide +kernel

/-- `signal` through `0@1`, the source of a pending move. -/
theorem signalTransferPending :
    errOf ((moving base 0 0).signal (.handle pA H0) 1) = some .transferPending := by
  decide +kernel

/-- `signal` of a reference of no pool of the table. -/
theorem signalReferenceWrongPool :
    errOf (base.signal (.reference FOREIGN) 1) = some .wrongPool := by
  decide +kernel

/-- `signal` of N0 at generation 2. -/
theorem signalReferenceStaleReference :
    errOf (base.signal (.reference STALE_N0) 1) = some .staleReference := by
  decide +kernel

/-- `wait` through `4@1`. -/
theorem waitInvalidHandle : errOf (base.wait pA OUT 0 1) = some .invalidHandle := by
  decide +kernel

/-- `wait` of B through `2@1`, an empty slot. -/
theorem waitNoCapability : errOf (base.wait pB H2 0 1) = some .noCapability := by
  decide +kernel

/-- `wait` through `0@2`. -/
theorem waitStaleHandle : errOf (base.wait pA OLD 0 1) = some .staleHandle := by
  decide +kernel

/-- `wait` of A through `2@1`, an endpoint capability. -/
theorem waitWrongType : errOf (base.wait pA H2 0 1) = some .wrongType := by
  decide +kernel

/-- `wait` through `0@1` after the release of N0. -/
theorem waitStaleReference :
    errOf ((released base).wait pA H0 0 1) = some .staleReference := by
  decide +kernel

/-- `wait` of D through `0@1`, with SIGNAL alone. -/
theorem waitPermissionDenied : errOf (base.wait pD H0 0 1) = some .permissionDenied := by
  decide +kernel

/-- `wait` of B through `0@1`, a copy of A's `0@1`, which is marked for
revocation. -/
theorem waitRevocationPending :
    errOf ((marked base 0 0).wait pB H0 0 1) = some .revocationPending := by
  decide +kernel

/-- `wait` through `0@1`, the source of a pending move. -/
theorem waitTransferPending :
    errOf ((moving base 0 0).wait pA H0 0 1) = some .transferPending := by
  decide +kernel

/-- `wait` that would block A, with its generation at $2^{64} - 1$. -/
theorem waitGenerationExhausted :
    errOf ((waitGen base 0 GMAX).wait pA H0 0 1) = some .generationExhausted := by
  decide +kernel

/-- `sleep` that would block A, with its generation at $2^{64} - 1$. -/
theorem sleepGenerationExhausted :
    errOf ((waitGen base 0 GMAX).sleep pA 9 1) = some .generationExhausted := by
  decide +kernel

/-- `check_source` at position 4. -/
theorem checkSourceInvalidPosition :
    errOf (base.checkSource pA 4 H0) = some .invalidPosition := by
  decide +kernel

/-- `check_source` through `4@1`. -/
theorem checkSourceInvalidHandle :
    errOf (base.checkSource pA 0 OUT) = some .invalidHandle := by
  decide +kernel

/-- `check_source` of B through `2@1`, an empty slot. -/
theorem checkSourceNoCapability :
    errOf (base.checkSource pB 0 H2) = some .noCapability := by
  decide +kernel

/-- `check_source` through `0@2`, slot 0 holding a notification capability of
generation 1, and through `2@2`, slot 2 an endpoint capability of generation 1. -/
theorem checkSourceStaleHandle :
    errOf (base.checkSource pA 0 OLD) = some .staleHandle ∧
      errOf (base.checkSource pA 0 131074) = some .staleHandle := by
  decide +kernel

/-- `check_source` of A through `3@1`, a process capability. -/
theorem checkSourceWrongType : errOf (base.checkSource pA 0 H3) = some .wrongType := by
  decide +kernel

/-- `check_source` through `0@1` after the release of N0, and through `2@1` after
that of E. -/
theorem checkSourceStaleReference :
    errOf ((released base).checkSource pA 0 H0) = some .staleReference ∧
      errOf ((released base .endpoint E).checkSource pA 0 H2) = some .staleReference := by
  decide +kernel

/-- `check_source` of D through `0@1`, a notification with SIGNAL alone, and of A
through `2@1`, an endpoint with SEND alone. -/
theorem checkSourcePermissionDenied :
    errOf (base.checkSource pD 0 H0) = some .permissionDenied ∧
      errOf ((withEntry base 0 2 ({ · with rights := 1 })).checkSource pA 0 H2) =
        some .permissionDenied := by
  decide +kernel

/-- `check_source` through `2@1`, an endpoint capability marked for revocation,
and through `0@1`, a notification capability marked. -/
theorem checkSourceRevocationPending :
    errOf ((marked base 0 2).checkSource pA 0 H2) = some .revocationPending ∧
      errOf ((marked base 0 0).checkSource pA 0 H0) = some .revocationPending := by
  decide +kernel

/-- `check_source` through `0@1`, a notification capability that is the source of a
pending move, and through `2@1`, an endpoint capability that is one. -/
theorem checkSourceTransferPending :
    errOf ((moving base 0 0).checkSource pA 0 H0) = some .transferPending ∧
      errOf ((moving base 0 2).checkSource pA 0 H2) = some .transferPending := by
  decide +kernel

/-- `wait_set_add` at position 4. -/
theorem waitSetAddInvalidPosition :
    errOf (base.waitSetAdd pA 4 ⟨.notification, N0, ref 0 0⟩) = some .invalidPosition := by
  decide +kernel

/-- `wait_set_add` at position 0 of N0, which position 1 registers. -/
theorem waitSetAddDuplicateSource :
    errOf (aSources.waitSetAdd pA 0 ⟨.notification, N0, ref 0 0⟩) = some .duplicateSource := by
  decide +kernel

/-- `wait_set_add` at position 1, which registers N0, of N1 and of N0 itself,
which no other position registers. -/
theorem waitSetAddPositionOccupied :
    errOf (aSources.waitSetAdd pA 1 ⟨.notification, N1, ref 0 1⟩) = some .positionOccupied ∧
      errOf (aSources.waitSetAdd pA 1 ⟨.notification, N0, ref 0 0⟩) = some .positionOccupied := by
  decide +kernel

/-- `wait_set_remove` at position 4, which holds no registration either. -/
theorem waitSetRemoveInvalidPosition :
    errOf (aSources.waitSetRemove pA 4) = some .invalidPosition := by
  decide +kernel

/-- `wait_set_remove` at position 0, free. -/
theorem waitSetRemovePositionEmpty :
    errOf (aSources.waitSetRemove pA 0) = some .positionEmpty := by
  decide +kernel

/-- `wait_set_wait` of A without a registration. -/
theorem waitSetWaitEmptyWaitSet :
    errOf (base.waitSetWait pA 0 [] 1) = some .emptyWaitSet := by
  decide +kernel

/-- `wait_set_wait` that would block A, with its generation at $2^{64} - 1$. -/
theorem waitSetWaitGenerationExhausted :
    errOf ((waitGen aSources 0 GMAX).waitSetWait pA 0 [] 1) = some .generationExhausted := by
  decide +kernel

/-- `begin` of a thread of no pool of the table. -/
theorem beginWrongPool :
    errOf (base.begin FOREIGN .receive E (ref 0 2) none 0 1) = some .wrongPool := by
  decide +kernel

/-- `begin` of A at generation 2, whose slot has a pending wait. -/
theorem beginStaleReference :
    errOf (aWaits.begin STALE_A .receive E (ref 0 2) none 0 1) = some .staleReference := by
  decide +kernel

/-- `begin` of A, whose wait on N0 is pending. -/
theorem beginPendingWait :
    errOf (aWaits.begin A .receive E (ref 0 2) none 0 1) = some .invalidState := by
  decide +kernel

/-- `begin` of B, which is paused. -/
theorem beginPaused :
    errOf (bPaused.begin B .call E (ref 1 2) none 0 1) = some .invalidState := by
  decide +kernel

/-- `begin` of A at 6 with the deadline 6. -/
theorem beginDeadlinePassed :
    errOf (base.begin A .receive E (ref 0 2) none 6 6) = some .invalidState := by
  decide +kernel

/-- `begin` of A, with its generation at $2^{64} - 1$. -/
theorem beginGenerationExhausted :
    errOf ((waitGen base 0 GMAX).begin A .receive E (ref 0 2) none 0 1) =
      some .generationExhausted := by
  decide +kernel

/-- `deliver` of a thread of no pool of the table. -/
theorem deliverWrongPool : errOf (aCalls.deliver FOREIGN) = some .wrongPool := by
  decide +kernel

/-- `deliver` of A at generation 2, whose slot waits in no call. -/
theorem deliverStaleReference : errOf (aWaits.deliver STALE_A) = some .staleReference := by
  decide +kernel

/-- `deliver` of B, which does not wait, and of A, which waits on N0, in a
receive, in a sleep and on its wait set: none of them waits in a call. -/
theorem deliverInvalidState :
    errOf (aCalls.deliver B) = some .invalidState ∧
      errOf (aWaits.deliver A) = some .invalidState ∧
      errOf ((valueOf (base.begin A .receive E (ref 0 2) none 0 1)).deliver A) =
        some .invalidState ∧
      errOf ((after (base.sleep pA 9 1)).deliver A) = some .invalidState ∧
      errOf (aSet.deliver A) = some .invalidState := by
  decide +kernel

/-- `complete` of a thread of no pool of the table. -/
theorem completeWrongPool : errOf (aWaits.complete FOREIGN 1 .timeout) = some .wrongPool := by
  decide +kernel

/-- `complete` of A at generation 2. -/
theorem completeStaleReference :
    errOf (aWaits.complete STALE_A 1 .timeout) = some .staleReference := by
  decide +kernel

/-- `source_ready` with a thread of no pool of the table. -/
theorem sourceReadyWrongPool : errOf (aSet.sourceReady E FOREIGN) = some .wrongPool := by
  decide +kernel

/-- `source_ready` with A at generation 2. -/
theorem sourceReadyStaleReference :
    errOf (aSet.sourceReady E STALE_A) = some .staleReference := by
  decide +kernel

/-- `drain` of a notification of no pool of the table. -/
theorem drainNotificationWrongPool :
    errOf (aWaits.drain (.notification FOREIGN)) = some .wrongPool := by
  decide +kernel

/-- `drain` of N0 at generation 2. -/
theorem drainNotificationStaleReference :
    errOf (aWaits.drain (.notification STALE_N0)) = some .staleReference := by
  decide +kernel

/-- `drain` of E with a bound thread of no pool of the table. -/
theorem drainThreadWrongPool :
    errOf (aSet.drain (.endpoint E FOREIGN)) = some .wrongPool := by
  decide +kernel

/-- `revoked` of a thread of no pool of the table. -/
theorem revokedWrongPool : errOf (bWaits.revoked FOREIGN (ref 0 0)) = some .wrongPool := by
  decide +kernel

/-- `revoked` of A at generation 2. -/
theorem revokedStaleReference :
    errOf (bWaits.revoked STALE_A (ref 0 0)) = some .staleReference := by
  decide +kernel

/-- `unpause` of a thread of no pool of the table. -/
theorem unpauseWrongPool : errOf (bPaused.unpause FOREIGN (ref 1 0)) = some .wrongPool := by
  decide +kernel

/-- `unpause` of A at generation 2. -/
theorem unpauseStaleReference :
    errOf (bPaused.unpause STALE_A (ref 1 0)) = some .staleReference := by
  decide +kernel

/-- `cancel` of a thread of no pool of the table. -/
theorem cancelWrongPool : errOf (aWaits.cancel FOREIGN) = some .wrongPool := by
  decide +kernel

/-- `cancel` of A at generation 2. -/
theorem cancelStaleReference : errOf (aWaits.cancel STALE_A) = some .staleReference := by
  decide +kernel

/-! ## The order of the checks -/

/-- `signal` with the bits 0 through `4@1`, and of N0 at generation 2: the bits
before the lookup and before the resolution. -/
theorem signalInvalidBitsBeforeLookup :
    errOf (base.signal (.handle pA OUT) 0) = some .invalidBits ∧
      errOf (base.signal (.reference STALE_N0) 0) = some .invalidBits := by
  decide +kernel

/-- `wait` of B at 6 through `2@1`, an empty slot, with the deadline 6: the
lookup before `Timeout`. -/
theorem waitLookupBeforeTimeout : errOf (base.wait pB H2 6 6) = some .noCapability := by
  decide +kernel

/-- `wait` of A at 6 on N0, whose word is 5, with the deadline 6: `Timeout`
before the word, which stays, and nothing changes. -/
theorem waitTimeoutBeforeWord :
    word5.wait pA H0 6 6 = .ok (word5, .results ⟨.timeout, .none⟩) ∧
      (word5.notificationAt 0).word = 5 := by
  decide +kernel

/-- `wait` of A on N0, whose word is 5, with its generation at $2^{64} - 1$: the
word before the generation, which stays. -/
theorem waitWordBeforeGeneration :
    okWith ((waitGen word5 0 GMAX).wait pA H0 0 6) (fun (s, r) =>
      r == .results ⟨.success, .bits 5⟩ && (s.notificationAt 0).word == 0 &&
        (s.waitAt 0).generation == GMAX) = true := by
  decide +kernel

/-- `sleep` of A at 6 until 6 and until 0, with its generation at $2^{64} - 1$:
success at once before the generation, and nothing changes. -/
theorem sleepPastBeforeGeneration :
    (waitGen base 0 GMAX).sleep pA 6 6 =
        .ok (waitGen base 0 GMAX, .results ⟨.success, .none⟩) ∧
      (waitGen base 0 GMAX).sleep pA 0 6 =
        .ok (waitGen base 0 GMAX, .results ⟨.success, .none⟩) := by
  decide +kernel

/-- `check_source` at position 4 through `4@1`: the position before the
lookup. -/
theorem checkSourcePositionBeforeLookup :
    errOf (base.checkSource pA 4 OUT) = some .invalidPosition := by
  decide +kernel

/-- `wait_set_add` at position 4 of N0, which position 1 registers: the
position before `DuplicateSource`. -/
theorem waitSetAddPositionBeforeDuplicate :
    errOf (aSources.waitSetAdd pA 4 ⟨.notification, N0, ref 0 0⟩) = some .invalidPosition := by
  decide +kernel

/-- `wait_set_add` at position 2, which registers E, of N0, which position 1
registers: `DuplicateSource` before `PositionOccupied`. -/
theorem waitSetAddDuplicateBeforeOccupied :
    errOf (aSources.waitSetAdd pA 2 ⟨.notification, N0, ref 0 0⟩) = some .duplicateSource := by
  decide +kernel

/-- `wait_set_wait` of A at 6 without a registration and with the deadline 6:
`EmptyWaitSet` before `Timeout`. -/
theorem waitSetWaitEmptyBeforeTimeout :
    errOf (base.waitSetWait pA 6 [] 6) = some .emptyWaitSet := by
  decide +kernel

/-- `wait_set_wait` of A at 6 with the deadline 6 after the release of N0:
`Timeout` before the lookups, and the registrations stay. -/
theorem waitSetWaitTimeoutBeforeRemoval :
    (released aSources).waitSetWait pA 6 [] 6 =
      .ok (released aSources, .results ⟨.timeout, .none⟩) := by
  decide +kernel

/-- `wait_set_wait` of A with a call queued on E and its generation at
$2^{64} - 1$: the report before the generation, and nothing changes. -/
theorem waitSetWaitReportBeforeGeneration :
    (waitGen aSources 0 GMAX).waitSetWait pA 0 [false, false, true, false] 1 =
      .ok (waitGen aSources 0 GMAX, .results ⟨.success, .report ⟨[2], []⟩⟩) := by
  decide +kernel

/-- `begin` of A at 6 with the deadline 6 and its generation at $2^{64} - 1$:
`InvalidState` before `GenerationExhausted`. -/
theorem beginInvalidStateBeforeGeneration :
    errOf ((waitGen base 0 GMAX).begin A .receive E (ref 0 2) none 6 6) =
      some .invalidState := by
  decide +kernel

/-! ## The two variants -/

/-- **The variant that rejects every input is refuted.** Each function
succeeds on an input, by the success witnesses above; `sources` and
`first_deadline`, which have no error, give a source and a wait. -/
theorem notAlwaysRejecting :
    (∃ s : State, ∃ t b v, s.signal t b = .ok v) ∧
    (∃ s : State, ∃ p h d n v, s.wait p h d n = .ok v) ∧
    (∃ s : State, ∃ p d n v, s.sleep p d n = .ok v) ∧
    (∃ s : State, ∃ p i h x, s.checkSource p i h = .ok x) ∧
    (∃ s : State, ∃ p i x v, s.waitSetAdd p i x = .ok v) ∧
    (∃ s : State, ∃ p i v, s.waitSetRemove p i = .ok v) ∧
    (∃ s : State, ∃ p r, some r ∈ s.sources p) ∧
    (∃ s : State, ∃ p d q n v, s.waitSetWait p d q n = .ok v) ∧
    (∃ s : State, ∃ t k ep e x d n v, s.begin t k ep e x d n = .ok v) ∧
    (∃ s : State, ∃ t v, s.deliver t = .ok v) ∧
    (∃ s : State, ∃ t g o v, s.complete t g o = .ok v) ∧
    (∃ s : State, ∃ e, s.firstDeadline = some e) ∧
    (∃ s : State, ∃ ep t v, s.sourceReady ep t = .ok v) ∧
    (∃ s : State, ∃ t v, s.drain t = .ok v) ∧
    (∃ s : State, ∃ t e v, s.revoked t e = .ok v) ∧
    (∃ s : State, ∃ t e v, s.unpause t e = .ok v) ∧
    (∃ s : State, ∃ t v, s.cancel t = .ok v) :=
  ⟨⟨_, _, _, exists_of_okWith signalOk.1⟩, ⟨_, _, _, _, _, exists_of_okWith waitOk.1⟩,
    ⟨_, _, _, _, exists_of_okWith sleepOk⟩, ⟨_, _, _, _, _, checkSourceOk.1⟩,
    ⟨_, _, _, _, exists_of_okWith waitSetAddOk.1⟩, ⟨_, _, _, exists_of_okWith waitSetRemoveOk⟩,
    ⟨aSources, pA, E, by rw [sourcesOk.1]; decide⟩,
    ⟨_, _, _, _, _, exists_of_okWith waitSetWaitOk.1⟩,
    ⟨_, _, _, _, _, _, _, _, exists_of_okWith beginOk⟩, ⟨_, _, exists_of_okWith deliverOk⟩,
    ⟨_, _, _, _, exists_of_okWith completeOk.1⟩, ⟨_, _, firstDeadlineOk.1⟩,
    ⟨_, _, _, exists_of_okWith sourceReadyOk⟩, ⟨_, _, exists_of_okWith drainOk.1⟩,
    ⟨_, _, _, _, revokedOk.1⟩, ⟨_, _, _, exists_of_okWith unpauseOk⟩,
    ⟨_, _, exists_of_okWith cancelOk⟩⟩

/-- **The variant that accepts every input is refuted.** Each of the fifteen
functions that have an error fails on an input, by the rejection witnesses
above. -/
theorem notAlwaysSucceeding :
    (∃ s : State, ∃ t b e, s.signal t b = .error e) ∧
    (∃ s : State, ∃ p h d n e, s.wait p h d n = .error e) ∧
    (∃ s : State, ∃ p d n e, s.sleep p d n = .error e) ∧
    (∃ s : State, ∃ p i h e, s.checkSource p i h = .error e) ∧
    (∃ s : State, ∃ p i x e, s.waitSetAdd p i x = .error e) ∧
    (∃ s : State, ∃ p i e, s.waitSetRemove p i = .error e) ∧
    (∃ s : State, ∃ p d q n e, s.waitSetWait p d q n = .error e) ∧
    (∃ s : State, ∃ t k ep r x d n e, s.begin t k ep r x d n = .error e) ∧
    (∃ s : State, ∃ t e, s.deliver t = .error e) ∧
    (∃ s : State, ∃ t g o e, s.complete t g o = .error e) ∧
    (∃ s : State, ∃ ep t e, s.sourceReady ep t = .error e) ∧
    (∃ s : State, ∃ t e, s.drain t = .error e) ∧
    (∃ s : State, ∃ t r e, s.revoked t r = .error e) ∧
    (∃ s : State, ∃ t r e, s.unpause t r = .error e) ∧
    (∃ s : State, ∃ t e, s.cancel t = .error e) :=
  ⟨⟨_, _, _, _, exists_of_errOf signalInvalidBits⟩,
    ⟨_, _, _, _, _, _, exists_of_errOf waitInvalidHandle⟩,
    ⟨_, _, _, _, _, exists_of_errOf sleepGenerationExhausted⟩,
    ⟨_, _, _, _, _, exists_of_errOf checkSourceInvalidPosition⟩,
    ⟨_, _, _, _, _, exists_of_errOf waitSetAddInvalidPosition⟩,
    ⟨_, _, _, _, exists_of_errOf waitSetRemoveInvalidPosition⟩,
    ⟨_, _, _, _, _, _, exists_of_errOf waitSetWaitEmptyWaitSet⟩,
    ⟨_, _, _, _, _, _, _, _, _, exists_of_errOf beginWrongPool⟩,
    ⟨_, _, _, exists_of_errOf deliverWrongPool⟩, ⟨_, _, _, _, _, exists_of_errOf completeWrongPool⟩,
    ⟨_, _, _, _, exists_of_errOf sourceReadyWrongPool⟩,
    ⟨_, _, _, exists_of_errOf drainNotificationWrongPool⟩,
    ⟨_, _, _, _, exists_of_errOf revokedWrongPool⟩,
    ⟨_, _, _, _, exists_of_errOf unpauseWrongPool⟩, ⟨_, _, _, exists_of_errOf cancelWrongPool⟩⟩

/-! ## The forms of the effects -/

/-- A signal of N0 with the bits 1 while C waits on its wait set from 1, B on N0
from 2 and A on its wait set from 3: B, the direct waiter, wins although C
began first; it takes the bits, the word is 0, and C and A keep waiting. -/
theorem signalDirectBeforeWaitSet :
    okWith (mixedQueue.signal (.reference N0) 1) (fun (s, r) =>
      r == some B && (s.threadAt 1).results == some ⟨.six, ⟨.success, .bits 1⟩⟩ &&
        (s.notificationAt 0).word == 0 && s.queue (.waiters 0) == [2, 0] &&
        (s.waitAt 2).kind == .waitSet && (s.waitAt 0).kind == .waitSet) = true := by
  decide +kernel

/-- A second signal, with the bits 2: C, the first wait-set waiter, gets a report
with its position ready, the word stays, and A keeps waiting. -/
theorem signalWaitSetKeepsWord :
    okWith ((after (mixedQueue.signal (.reference N0) 1)).signal (.reference N0) 2) (fun (s, r) =>
      r == some C && (s.threadAt 2).results == some ⟨.six, ⟨.success, .report ⟨[0], []⟩⟩⟩ &&
        (s.notificationAt 0).word == 2 && s.queue (.waiters 0) == [0] &&
        (s.waitAt 0).kind == .waitSet && (s.threadAt 0).results == none) = true := by
  decide +kernel

/-- Without a waiter, the signals of N0 with the bits 4, 1 and $2^{63}$ after
that of `word5` give no thread, and the word is $2^{63} + 5$. -/
theorem signalNoWaiterCoalesces :
    let s := after ((after (word5.signal (.handle pA H0) 4)).signal (.handle pB H0) 1)
    okWith (s.signal (.handle pD H0) 0x8000000000000000) (fun (s, r) =>
      r == none && (s.notificationAt 0).word == 0x8000000000000005 &&
        s.queue (.waiters 0) == []) = true := by
  decide +kernel

/-- `wait_set_wait` of A with N1 at position 0, whose word is 2, N0, released,
at position 1 and E at position 2 with a call queued: success at once with the
positions 0 and 2 ready and 1 removed, whose registration is cleared; the word
stays. -/
theorem waitSetWaitReportsBoth :
    let s := after ((released (add aSources pA 0 H1)).signal (.reference N1) 2)
    okWith (s.waitSetWait pA 0 [false, false, true, false] 1) (fun (s, r) =>
      r == .results ⟨.success, .report ⟨[0, 2], [1]⟩⟩ && s.registrationAt 0 1 == none &&
        (s.registrationAt 0 0).isSome && (s.registrationAt 0 2).isSome &&
        (s.notificationAt 1).word == 2) = true := by
  decide +kernel

/-- The expiry at 7 of the waits with the deadlines 7, 5 and 7: C's sleep first,
with success, then B and then A with `Timeout`, in the order in which they
joined; at 6, C's alone. -/
theorem expireInTableOrder :
    (threeDeadlines.expire 7).2 = [C, B, A] ∧ (threeDeadlines.expire 6).2 = [C] ∧
      [0, 1, 2].map (fun t => ((threeDeadlines.expire 7).1.threadAt t).results) =
        [some ⟨.six, ⟨.timeout, .none⟩⟩, some ⟨.six, ⟨.timeout, .none⟩⟩,
          some ⟨.six, ⟨.success, .none⟩⟩] := by
  decide +kernel

/-- A signal of N0 with the bits 3 at 7, the deadline of B's wait: the expiry
settles the wait with `Timeout` first, the signal gives no thread, and the bits
stay for the next wait. -/
theorem expireBeforeSignal :
    okWith ((threeDeadlines.expire 7).1.signal (.reference N0) 3) (fun (s, r) =>
      r == none && (s.threadAt 1).results == some ⟨.six, ⟨.timeout, .none⟩⟩ &&
        okWith (s.wait pB H0 0 7) (·.2 == .results ⟨.success, .bits 3⟩)) = true := by
  decide +kernel

/-- A completion of A's second wait on N0 with the generation of its first gives
none and changes nothing; so does a completion of a wait that has ended. -/
theorem completeOldGenerationNone :
    let ended := after (aWaits.complete A 1 .timeout)
    let again := after (ended.wait pA H0 0 2)
    again.complete A 1 .peerClosed = .ok (again, none) ∧
      ended.complete A 1 .peerClosed = .ok (ended, none) := by
  decide +kernel

/-- A completion with `Revoked` records its entry as the pause and gives no
thread: of B's wait on N0, with the result `Revoked`; and of A's wait on its
wait set, whose position 1 is reported removed, with success, and cleared. -/
theorem completeRevokedPauses :
    okWith (bWaits.complete B 1 (.revoked (ref 1 0) [])) (fun (s, r) =>
        r == none && (s.waitAt 1).pause == some (ref 1 0) && (s.waitAt 1).kind == .none &&
          (s.threadAt 1).results == some ⟨.six, ⟨.revoked, .none⟩⟩) = true ∧
      okWith (aSet.complete A 1 (.revoked (ref 0 0) [1])) (fun (s, r) =>
        r == none && (s.waitAt 0).pause == some (ref 0 0) &&
          (s.threadAt 0).results == some ⟨.six, ⟨.success, .report ⟨[], [1]⟩⟩⟩ &&
          s.registrationAt 0 1 == none && (s.registrationAt 0 2).isSome) = true := by
  decide +kernel

/-- A completion of A's wait on N0 with a saved context whose `PSTATE.SSBS` is
set, which `validate` refuses: no result is written, the wait ends, and A is
given to be made ready; so too for a signal, which records no pause. -/
theorem completeRefusedContextWritesNothing :
    let s := aWaits.modifyThread 0 fun x =>
      { x with context := { x.context with spsr := 0x1340 } }
    okWith (s.complete A 1 .timeout) (fun (s, r) =>
      r == some A && (s.threadAt 0).results == none && (s.waitAt 0).kind == .none &&
        s.queue (.waiters 0) == []) = true ∧
      okWith (s.signal (.reference N0) 4) (fun (s, r) =>
        r == some A && (s.threadAt 0).results == none && (s.waitAt 0).kind == .none &&
          (s.waitAt 0).pause == none) = true := by
  decide +kernel

/-- The drain of N0 with the waiters of `mixedQueue`: C, B and A in the order in
which their waits began, B with `PeerClosed` and the wait sets with the position
of N0 removed; then none. -/
theorem drainMixedOrder :
    let d (s : State) := valueOf (s.drain (.notification N0))
    let s1 := d mixedQueue
    let s2 := d s1.1
    let s3 := d s2.1
    [s1.2, s2.2, s3.2, (d s3.1).2] = [some C, some B, some A, none] ∧
      [0, 1, 2].map (fun t => (s3.1.threadAt t).results) =
        [some ⟨.six, ⟨.success, .report ⟨[], [1]⟩⟩⟩, some ⟨.six, ⟨.peerClosed, .none⟩⟩,
          some ⟨.six, ⟨.success, .report ⟨[], [0]⟩⟩⟩] ∧
      s3.1.registrationAt 0 1 = none ∧ s3.1.registrationAt 2 0 = none := by
  decide +kernel

/-- `drain` of E with its bound thread A, which waits on its wait set: it gives A,
whose report has the position of E removed and whose registration of E alone is
cleared; a second call gives none. -/
theorem drainEndpointOk :
    okWith (aSet.drain (.endpoint E A)) (fun (s, r) =>
      r == some A && (s.threadAt 0).results == some ⟨.six, ⟨.success, .report ⟨[], [2]⟩⟩⟩ &&
        (s.waitAt 0).kind == .none && s.registrationAt 0 2 == none &&
        (s.registrationAt 0 1).isSome && s.queue (.waiters 0) == [] &&
        s.drain (.endpoint E A) == .ok (s, none)) = true := by
  decide +kernel

/-- After the release of E, `sources` of A gives none at its position, and
`wait_set_wait` reports that position removed, without reading the answer
there, and clears its registration. -/
theorem sourcesReleasedGivesNone :
    let s := released aSources .endpoint E
    s.sources pA = [none, none, none, none] ∧
      okWith (s.waitSetWait pA 0 [false, false, true, false] 1) (fun (s', r) =>
        r == .results ⟨.success, .report ⟨[], [2]⟩⟩ && s'.registrationAt 0 2 == none &&
          (s'.registrationAt 0 1).isSome) = true := by
  decide +kernel

/-- `wait_set_wait` of A with the capability of N0 marked for revocation: that
position is reported removed. -/
theorem waitSetWaitMarkedRemoved :
    okWith ((marked aSources 0 0).waitSetWait pA 0 [] 1) (fun (s, r) =>
      r == .results ⟨.success, .report ⟨[], [1]⟩⟩ && s.registrationAt 0 1 == none) = true := by
  decide +kernel

/-- A waits on its wait set beside the word 4 of N1 (`besideWord`). Each event of
another source that ends its wait reports position 0, that of N1, ready beside
its own: a signal of N0, a call queued on E, the drains of N0 and of E, and a
revocation of the capability of N0. The drain of N1 itself reports position 0
removed and not ready. -/
theorem reportNamesOtherReady :
    (besideWord.waitAt 0).kind = .waitSet ∧
      [besideWord.signal (.reference N0) 1, besideWord.sourceReady E A,
          besideWord.drain (.notification N0), besideWord.drain (.endpoint E A),
          besideWord.complete A 1 (.revoked (ref 0 0) [1]),
          besideWord.drain (.notification N1)].map
        (fun r => ((after r).threadAt 0).results.map (·.results)) =
        [some ⟨.success, .report ⟨[0, 1], []⟩⟩, some ⟨.success, .report ⟨[0, 2], []⟩⟩,
          some ⟨.success, .report ⟨[0], [1]⟩⟩, some ⟨.success, .report ⟨[0], [2]⟩⟩,
          some ⟨.success, .report ⟨[0], [1]⟩⟩, some ⟨.success, .report ⟨[], [0]⟩⟩] := by
  decide +kernel

/-- `drain` of E with A at generation 2, a bound thread that is not live: none,
and nothing changes. -/
theorem drainThreadStaleGivesNone :
    aSet.drain (.endpoint E STALE_A) = .ok (aSet, none) := by
  decide +kernel

end Krepi.Spec.Waits.Witnesses
