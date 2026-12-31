module

public import Krepi.SpecTests.Lifecycle.Builder
public meta import Krepi.SpecTests.Lifecycle.Builder

/-!
# Lifecycle: specification tests

The specification tests of the requirements LIFE-R01 to LIFE-R11 of
`docs/domains/objects-capabilities/lifecycle/requirements.md`, for each what the specification must
accept, with the result that it must give, and what it must reject. Each test is a closed
proposition on concrete values, which a theorem below `Krepi.Proofs.Lifecycle.Stp` is to prove. Each
instantiates the criterion of its requirement, or a rule of the requirement that its docstring
names. The parts of the criteria that need EL0, the serial console, a timer or a random schedule
belong to the host tests and the QEMU tests of the contract.

The expected results are literals written from the requirements and the contract: records, states,
handles, results, words, usages and errors. None is computed by the specification. The states are
those of the witnesses and those that the steps of `Krepi.SpecTests.Lifecycle.Builder` make from the
boot. In `F` the root R runs; its handles `2@1` and `3@1` name its child P and the thread S of P,
`4@1` the notification N, `5@1` and `6@1` its child Q with its thread.

An error carries no state, by the type of the entries. `leaves` says it of every rejected call all
the same, and there it also covers the calls that succeed and may change nothing, such as the fault
of a process that is dying and a halt: every field is as before.

The `#guard`s at the end evaluate, for every step of the runs that `every` lists, the premises of
the step and what has to hold after it (`Machine.sound`). These are the runs of the tests, and some
more, whose states no test above reaches.
-/

@[expose] public section

namespace Krepi.SpecTests.Lifecycle

open Krepi.Spec
open Krepi.Spec.Objects (ObjectRef)
open Krepi.Spec.Lifecycle
open Krepi.Spec.Lifecycle.Witnesses

/-- The run of the steps `l` from the state `s`, with the output of each. -/
def runs (s : State) (l : List Act) : Machine × List Out := (Machine.of s).run l

/-- Whether the call `a` in the state `s`, after the dispatch of its caller, gives `o` and leaves
every field of the state as it was. -/
def leaves (s : State) (a : Act) (o : Out) : Bool :=
  let (m, x) := a (.of s)
  x == o && m.state == m.prior

/-! ## LIFE-R01: states and the first cause -/

/-- Three causes that end P in `F`: `exit(3)` after 10 ticks, a data translation fault after 10
ticks, and a kill by R. -/
def causes : List (List Act) :=
  [[turnTo byP 0, exit byP 3 10], [turnTo byP 0, fault byP (.dataTranslation 0x1000) 10],
    [turnTo byR 0, killOnce byR (handle 2) 10]]

/-- What follows each: a query; another exit, another fault and a kill, which find P dying; both
queries; the kill to its result; and both queries. -/
def later : List Act :=
  [query byR (handle 2) 0, exit byP 9 20, fault byP .breakpoint 20, killOnce byR (handle 2) 20,
    query byR (handle 2) 0, query byR (handle 2) 1, kill byR (handle 2) 30, query byR (handle 2) 0,
    query byR (handle 2) 1]

/-- The destruction of the owner first: R kills P, whose child X the 17th call reaches in phase 7;
then an exit and a fault find X dying, Q, which holds CONTROL on X, kills it to its result, and R
ends the kill of P. -/
def ownerFirst : Machine × List Out :=
  runs (family S)
    [send P (handle 4) 3 Q 3, times 17 (killStep byR (handle 2) 10), query byQ (handle 3) 0,
      exit (inSlot 2) 9 10, fault (inSlot 2) .breakpoint 10, query byQ (handle 3) 0,
      kill byQ (handle 3) 20, query byQ (handle 3) 0, kill byR (handle 2) 30,
      query byQ (handle 3) 0]

/-- The destruction of the owner second: X faults after 5 ticks, and then the kill of P reaches
it. -/
def ownerSecond : Machine × List Out :=
  runs (family S)
    [send P (handle 4) 3 Q 3, turnTo (inSlot 2) 10, fault (inSlot 2) (.dataTranslation 0x1000) 15,
      times 17 (killStep byR (handle 2) 20), query byQ (handle 3) 0, query byQ (handle 3) 1,
      kill byR (handle 2) 30, query byQ (handle 3) 0]

/-- **LIFE-R01, accepted.** Criterion: "for each pair of causes in both orders, the first decides
the reason, and the second changes nothing". The query gives the reason 1 with the code 3, 3 with
the record of the fault, or 2, with the code 0 for both, in Dying and in Dead. A child that the
destruction of its owner has killed keeps the reason 2 under an exit, a fault and a kill of another
holder; and one that has faulted before keeps the reason 3 with its record. -/
def CausesAccepted : Prop :=
  causes.map (fun c => (runs F (c ++ later)).2.drop 2) =
      [[.status (.state 1 1 3 10), .step .noReturn, .step .noReturn, .step .again,
          .status (.state 1 1 3 10), .status (.fault 0 0 0 0), .step .done,
          .status (.state 2 1 3 10), .status (.fault 0 0 0 0)],
        [.status (.state 1 3 0 10), .step .noReturn, .step .noReturn, .step .again,
          .status (.state 1 3 0 10), .status (.fault 1 3 0x24 0x1000), .step .done,
          .status (.state 2 3 0 10), .status (.fault 1 3 0x24 0x1000)],
        [.status (.state 1 2 0 0), .step .noReturn, .step .noReturn, .step .again,
          .status (.state 1 2 0 0), .status (.fault 0 0 0 0), .step .done,
          .status (.state 2 2 0 0), .status (.fault 0 0 0 0)]] ∧
    ownerFirst.2 =
      [.done, .step .again, .status (.state 1 2 0 0), .step .noReturn, .step .noReturn,
        .status (.state 1 2 0 0), .step .done, .status (.state 2 2 0 0), .step .done,
        .refused .staleReference] ∧
    ownerSecond.2 =
      [.done, .done, .step .noReturn, .step .again, .status (.state 1 3 0 5),
        .status (.fault 1 3 0x24 0x1000), .step .done, .refused .staleReference]

/-- **LIFE-R01, rejected.** Criterion: "the second changes nothing; a process never returns to
Alive". A fault of P, dying and dead after its `exit(7)`, leaves every field; and P is not alive
while it is dying, once it is dead, and once it has been reaped. -/
def CausesRejected : Prop :=
  leaves exited (fault byP .breakpoint 30) (.step .noReturn) ∧
    leaves dead (fault byP .breakpoint 30) (.step .noReturn) ∧
    (exited.isAlive P, dead.isAlive P, reaped.isAlive P) = (false, false, false)

/-! ## LIFE-R02: exit -/

/-- `exit` of P in `F` with the code `x`, after 10 ticks. -/
def exits (x : UInt64) : Machine × List Out :=
  runs F [turnTo byP 0, exit byP x 10, query byR (handle 2) 0]

/-- **LIFE-R02, accepted.** Criterion: "the exit codes 0, 1, 2 and 255 are read back unchanged by a
query", and so is the largest one. The thread does not return; the record holds the reason Exited,
the code and the progress at phase 1; and S is blocked. -/
def ExitsAccepted : Prop :=
  ([(0, 0), (1, 1), (2, 2), (255, 255), (4294967295, 4294967295)] :
      List (UInt64 × UInt32)).all (fun (x, c) =>
    (exits x).2 == [.done, .step .noReturn, .status (.state 1 1 x 10)] &&
      (exits x).1.state.recordAt 0 ==
        ⟨.dying, some .exited, c, none, noWatches, some .devices, none, none, none, some 1⟩ &&
      ((exits x).1.state.ipc.threadAt 0).run == .blocked) = true

/-- **LIFE-R02, rejected.** Criterion: "a code beyond 32 bits is refused", here the least one and
the largest one, also of the root, which then does not halt. -/
def ExitsRejected : Prop :=
  leaves (turn F 0) (exit byP 4294967296 0) (.refused .invalidExitCode) ∧
    leaves (turn F 0) (exit byP 18446744073709551615 0) (.refused .invalidExitCode) ∧
    leaves F (exit byR 4294967296 0) (.refused .invalidExitCode)

/-! ## LIFE-R03: user faults -/

/-- The fault `r` of P in `F`, after 10 ticks. -/
def faults (r : FaultRecord) : Machine × List Out :=
  runs F [turnTo byP 0, fault byP r 10, query byR (handle 2) 0, query byR (handle 2) 1]

/-- The records of `FaultsAccepted`, each with the four results of the selector 1. -/
def faultRows : List (FaultRecord × Status) :=
  [(.dataTranslation 0x1000, .fault 1 3 0x24 0x1000),
    (.dataPermission 0x2000, .fault 2 3 0x24 0x2000),
    (.instructionTranslation 0x3000, .fault 3 3 0x20 0x3000),
    (.instructionPermission 0x4000, .fault 4 3 0x20 0x4000),
    (.pcAlignment 0x5002, .fault 5 3 0x22 0x5002), (.undefined, .fault 6 1 0 0),
    (.trappedAccess 0x18, .fault 7 1 0x18 0), (.breakpoint, .fault 8 1 0x3c 0),
    (.other 0x32, .fault 9 1 0x32 0), (.spAlignment, .fault 5 1 0x26 0),
    (.undefined, .fault 6 1 0 0), (.dataAlignment 0x6001, .fault 5 3 0x24 0x6001)]

/-- **LIFE-R03, accepted.** Criterion: "each of the eleven fault cases of the contract ends its
process with the record of its row while [...] another process runs on". The rows give the cause,
the flags, the bits of the exception class and the address, 0 without one; Q stays ready, and its
record is as it was. The last row is no case of the table of the contract: the alignment fault of a
data access, which has the bits 0x24 and an address. -/
def FaultsAccepted : Prop :=
  faultRows.all (fun (r, x) =>
    (faults r).2 == [.done, .step .noReturn, .status (.state 1 3 0 10), .status x] &&
      ((faults r).1.state.ipc.threadAt 1).run == .ready &&
      (faults r).1.state.recordAt 1 ==
        ⟨.alive, none, 0, none, noWatches, none, none, none, some 0, none⟩) = true

/-- **LIFE-R03, rejected.** A process that did not fault has no record, after its exit and after its
kill; a saved context that is refused gives neither the class bits nor an address; and a fault of
the root, whose process does not end, halts and leaves every field. -/
def FaultsRejected : Prop :=
  (runs exited [query byR (handle 2) 1]).2 = [.status (.fault 0 0 0 0)] ∧
    (runs (kills F 1 0) [query byR (handle 2) 1]).2 = [.status (.fault 0 0 0 0)] ∧
    (faults .refusedContext).2.getLast? = some (.status (.fault 9 0 0 0)) ∧
    leaves F (fault byR (.dataTranslation 0x1000) 0) (.step .halt)

/-! ## LIFE-R04: kill -/

/-- Three calls in the queue of an endpoint that R has made for its own thread, by the threads of
the slots `l` in this order: S, QT and the thread of X, the child of P. -/
def lined (l : List Nat) : List Act :=
  [createEndpoint byR (handle 0) (handle 1) 8, send R (handle 8) 1 P 9, send R (handle 8) 1 Q 9,
    send R (handle 8) 1 X 9] ++ l.map fun t => calling (inSlot (.ofNat t)) (handle 9) 0

/-- The states of a target, P, before its kill: ready; in a receive; in a delivered call whose
context the server has lent on; in a wait on a notification and in one on its wait set; in a sleep
with a deadline; and in a queued call, between two others and before them. -/
def targets : List (State × List Act) :=
  [(F, []), (family S, [receiving byP (handle 2) 6 0]), (lentTwice, []),
    (F, [send R (handle 4) 2 P 2, wait byP (handle 2) 0 0]),
    (F, [send R (handle 4) 2 P 2, waitSetAdd byP 0 (handle 2), waitSetWait byP 0 0]),
    (F, [sleep byP 100 0]), (family S, lined [1, 0, 2]), (family S, lined [0, 1, 2])]

/-- P kills itself after 10 ticks. -/
def selfKill : Machine × List Out :=
  runs F [turnTo byP 0, killOnce byP (handle 0) 10, query byR (handle 2) 0]

/-- The first call of the kill of each, by R at the time 5; and whether nothing is left of S, which
is blocked, without a wait and without a result in either record, no deadline and no waiter of N. -/
def struck : List (Machine × List Out) :=
  targets.map fun (s, l) => runs s (l ++ [killOnce byR (handle 2) 5])
@[inherit_doc struck] def gone (s : State) : Bool :=
  (s.ipc.threadAt 0).run == .blocked && (s.ipc.waitAt 0).kind == .none &&
    (s.waits.waitAt 0).kind == .none && (s.ipc.threadAt 0).results == none &&
    (s.waits.threadAt 0).results == none && s.deadlines.first == none &&
    (s.waits.notificationAt 0).waiters.first == none

/-- Whether the queue of the endpoint of slot 1 is the threads of the slots 1 and 2, in this order,
linked to each other in both wait records. -/
def queued (s : State) : Bool :=
  (s.ipc.endpointAt 1).first == some 1 && (s.ipc.endpointAt 1).last == some 2 &&
    (s.ipc.waitAt 1).prev == none && (s.ipc.waitAt 1).next == some 2 &&
    (s.ipc.waitAt 2).prev == some 1 && (s.ipc.waitAt 2).next == none &&
    (s.waits.waitAt 1).queue == ⟨none, some 2⟩ && (s.waits.waitAt 2).queue == ⟨some 1, none⟩

/-- **LIFE-R04, accepted.** Criterion: "for each of the five states of a target [...] the kill [...]
returns the lent context whole and ends the wait", without a result, since no thread observes it.
The lent context has gone from both servers, and the end of the delivered call has raised the
generation of the replies of S. Of three queued calls the two others stay, linked to each other in
both wait records. P that kills itself does not return. And "a second kill of the dead process gives
the same result", and leaves every field. -/
def KillsAccepted : Prop :=
  struck.map (fun r => (gone r.1.state, r.2.getLast?)) =
      List.replicate 8 (true, some (.step .again)) ∧
    ((struck.drop 2).head?.any fun r => [1, 7].all fun t =>
      (r.1.state.ledger.state.recordAt t).source == none) = true ∧
    (lentTwice :: ((struck.drop 2).take 1).map (·.1.state)).map (fun s =>
      ((s.ipc.replyAt 0).call, (s.ipc.replyAt 0).generation)) = [(.delivered, 1), (.none, 2)] ∧
    (struck.drop 6).map (fun r => queued r.1.state) = [true, true] ∧
    selfKill.2 = [.done, .step .noReturn, .status (.state 1 2 0 10)] ∧
    leaves dead (killOnce byR (handle 2) 30) (.step .done)

/-- **LIFE-R04, rejected.** Criterion: "a kill without CONTROL is `PermissionDenied`"; and a handle
of a reaped process, and one of a slot that was never filled. -/
def KillsRejected : Prop :=
  leaves (Witnesses.derived 2 1) (killOnce byR (handle 7) 0) (.refused .permissionDenied) ∧
    leaves reaped (killOnce byR (handle 2) 30) (.refused .staleReference) ∧
    leaves F (killOnce byR (handle 7) 0) (.refused .noCapability)

/-! ## LIFE-R05: destruction in bounded steps -/

/-- With 8 process slots and a page pool of 71 frames: R with its endpoint of S, `10@1`, and its
children P and Q1 to Q3, in the slots 0 to 3. P has 65 frames, two endpoints, of its own thread and
of that of Q1, and a notification: five capabilities. Q1 and Q2 wait in calls on its first
endpoint, and Q3 waits on its notification. -/
def loaded : Machine × List Out :=
  let r := root 8
  (start 8 16 71).run
    [spawn r (child 2 ⟨0, 2, 1, 64, 2⟩ 2 ⟨0, 20, 10⟩), spawn r (newborn 4 0 10 5),
      spawn r (newborn 6 0 5 2), spawn r (newborn 8 0 5 2), send r.process (handle 5) 15 P 5,
      createEndpoint byP (handle 0) (handle 1) 2, createEndpoint byP (handle 0) (handle 5) 3,
      closing byP (handle 5), createNotification byP (handle 0) 4,
      createEndpoint r (handle 0) (handle 3) 10, send P (handle 2) 1 (inSlot 1).process 2,
      send P (handle 2) 1 (inSlot 2).process 2, send P (handle 4) 2 (inSlot 3).process 2,
      pages P 63, calling (inSlot 1) (handle 2) 0, calling (inSlot 2) (handle 2) 0,
      wait (inSlot 3) (handle 2) 0 0, turnTo r 0]

/-- `n` times the step `a`: after each what `read` gives of the state, its output, and the number
of the plans that it has given. -/
def traced (a : Act) (read : State → α) : Nat → Machine → Machine × List (α × Out × Nat)
  | 0, m => (m, [])
  | n + 1, m =>
    let (m1, o) := a m
    let (m2, l) := traced a read n m1
    (m2, (read m1.state, o, m1.visits.length - m.visits.length - 1) :: l)

/-- The first call of the kill of P by R in `loaded`, and the 21 calls after it. -/
def destruction : Machine × List (Option Progress × Out × Nat) :=
  let kill := killStep (root 8) (handle 2) 1
  traced kill (fun s => (s.recordAt 0).progress) 21 (kill (.of loaded.1.state)).1

/-- R has two endpoints for S, the thread of P. S serves the call of Q on the first one, on the
context of Q, and the thread of a third child waits in a call in the queue of the second one. -/
def serving : Machine × List Out :=
  let r := root 4
  (start 4 16).run
    [spawn r (newborn 2 0 20 10), spawn r (newborn 4 0 10 5), spawn r (newborn 6 0 5 2),
      createEndpoint r (handle 0) (handle 3) 8, createEndpoint r (handle 0) (handle 3) 9,
      send R (handle 8) 1 Q 2, send R (handle 8) 2 P 2, send R (handle 9) 1 (inSlot 2).process 2,
      calling byQ (handle 2) 0, receiving byP (handle 2) 3 0, calling (inSlot 2) (handle 2) 0,
      turnTo r 0]

/-- The first nine calls of the kill of P by R in `serving`: after each the progress, the call that
S serves, and the results of the two callers. -/
def unbinding :
    Machine × List ((Option Progress × Option Nat × List (Option Waits.Written)) × Out × Nat) :=
  traced (killStep (root 4) (handle 2) 1) (fun s => ((s.recordAt 0).progress,
    (s.ipc.replyAt 0).serving, [1, 2].map fun t => (s.waits.threadAt t).results)) 9
    (.of serving.1.state)

/-- The results of a call that ends with the closure of its endpoint. -/
def shut : Option Waits.Written := some ⟨.six, .only .peerClosed⟩

/-- **LIFE-R05, accepted.** Criterion: "the steps in the order of the contract". After phase 0 the
destruction takes 21 steps, where the formula of the contract gives 43: phase 1; five for the two
endpoints, one for each queued call, one for each release and one to the end of the pool; two for
the endpoint of R; two for the notification; four for the 16 slots of the table; 6a with the plan of
the release, 6b with that of the reset, 6c with 64 zero plans, with one and without one; 6d; and
phase 8. The two calls and the wait end with `PeerClosed`; P uses nothing but its page tables; its
65 frames are free; and the endpoint of R still names S. In `serving` the call that S serves stays
through phase 0. Phase 3 takes two steps for each endpoint of R, one that ends the call and one that
moves past the endpoint, in the order of the slots; both callers get `PeerClosed` and are ready, the
generation of the replies rises for the delivered call alone, and S gives the context of Q back. -/
def DestructionAccepted : Prop :=
  destruction.2 =
      [(some (.endpoints 0), .step .again, 0), (some (.endpoints 0), .step .again, 0),
        (some (.endpoints 0), .step .again, 0), (some (.endpoints 1), .step .again, 0),
        (some (.endpoints 2), .step .again, 0), (some (.bindings 0), .step .again, 0),
        (some (.bindings 3), .step .again, 0), (some (.notifications 0), .step .again, 0),
        (some (.notifications 1), .step .again, 0), (some (.table 0), .step .again, 0),
        (some (.table 4), .step .again, 0), (some (.table 8), .step .again, 0),
        (some (.table 12), .step .again, 0), (some (.asid false), .step .again, 0),
        (some (.tables false), .step .again, 1), (some .frames, .step .again, 1),
        (some .frames, .step .again, 64), (some .frames, .step .again, 1),
        (some .release, .step .again, 0), (some .children, .step .again, 0),
        (none, .step .done, 0)] ∧
    [1, 2, 3].map (fun t => ((destruction.1.state.ipc.threadAt t).run,
        (destruction.1.state.waits.threadAt t).results)) =
      List.replicate 3 (.ready, some ⟨.six, .only .peerClosed⟩) ∧
    destruction.1.state.table.slot? .process 0 = some (slotOf (root 8).process
      (quota ⟨0, 0, 0⟩ ⟨2, 0, 0⟩ ⟨1, 0, 0⟩ ⟨16, 0, 0⟩ ⟨64, 0, 0⟩ ⟨2, 0, 0⟩)) ∧
    (loaded.1.state.pool.free, destruction.1.state.pool.free) = (0, 65) ∧
    destruction.1.state.endpoints.getD 2 .cleared = ⟨S, none, none, none⟩ ∧
    unbinding.2 =
      [((some .devices, some 1, [none, none]), .step .again, 0),
        ((some (.endpoints 0), some 1, [none, none]), .step .again, 0),
        ((some (.bindings 0), some 1, [none, none]), .step .again, 0),
        ((some (.bindings 0), none, [shut, none]), .step .again, 0),
        ((some (.bindings 1), none, [shut, none]), .step .again, 0),
        ((some (.bindings 1), none, [shut, shut]), .step .again, 0),
        ((some (.bindings 2), none, [shut, shut]), .step .again, 0),
        ((some (.notifications 0), none, [shut, shut]), .step .again, 0),
        ((some (.table 0), none, [shut, shut]), .step .again, 0)] ∧
    [1, 2].map (fun t => ((unbinding.1.state.ipc.threadAt t).run,
        (unbinding.1.state.ipc.replyAt t).generation)) = [(.ready, 2), (.ready, 1)] ∧
    [serving, (unbinding.1, [])].map (fun r =>
      (r.1.state.ledger.state.recordAt 0).source.isSome) = [true, false]

/-- **LIFE-R05, rejected.** Criterion: "no frame back before the reset and the invalidation of its
process": while the plan of 6a and that of 6b are in flight, the four free frames of `F` are the
only ones, and P has its two pages. A step is refused while a plan is in flight, an acknowledgement
without one, and both for P alive and dead; and so is a step for the root. -/
def DestructionRejected : Prop :=
  [inFlight 9, inFlight 10].map (fun s => ((s.recordAt 0).progress, s.pool.stack, loadedOf s)) =
      [(some (.asid true), [4, 5, 6, 7], some 2), (some (.tables true), [4, 5, 6, 7], some 2)] ∧
    [inFlight 9, F, dead].all (leaves · (destroyOnce P 30) (.refused .invalidState)) = true ∧
    [kills F 2 0, F, dead].all (leaves · (acknowledge P) (.refused .invalidState)) = true ∧
    leaves F (destroyOnce R 0) (.refused .invalidState)

/-! ## LIFE-R06: children -/

/-- A tree with 6 process slots. R has the child P, in slot 0, with the children A, in slot 2, and
then B, in slot 1, which another child of R has held before; and A has the child G, in slot 3. B has
left Alive by `exit(7)`. -/
def tree : Machine × List Out :=
  let r := root 6
  (start 6 16).run
    [spawn r (child 2 ⟨3, 0, 0, 48, 8⟩ 2 ⟨0, 20, 10⟩),
      spawn r (child 4 ⟨0, 0, 0, 8, 2⟩ 2 ⟨0, 1, 0⟩),
      spawn byP (child 2 ⟨1, 0, 0, 16, 4⟩ 2 ⟨0, 10, 5⟩), kill r (handle 4) 0, reap r (handle 4) 0,
      spawn byP (child 4 ⟨0, 0, 0, 8, 2⟩ 2 ⟨0, 5, 0⟩),
      spawn (inSlot 2) (child 2 ⟨0, 0, 0, 8, 2⟩ 2 ⟨0, 5, 0⟩), exit (inSlot 1 2) 7 0]
@[inherit_doc tree] def A : ObjectRef := ⟨1, 2, 1⟩
@[inherit_doc tree] def B : ObjectRef := ⟨1, 1, 2⟩
@[inherit_doc tree] def G : ObjectRef := ⟨1, 3, 1⟩

/-- The processes that a run has made dead, in their order, each with its reason and its code; and
those whose slots it has freed. -/
def deaths (m : Machine) : List (ObjectRef × Option Reason × UInt32) :=
  m.visits.reverse.flatMap fun v => (List.range v.after.processes.length).filterMap fun i =>
    let r := v.after.recordAt i
    if (v.before.recordAt i).state == .dying && r.state == .dead && v.after.occupied .process i then
      some (v.after.processRef i, r.reason, r.code)
    else none
@[inherit_doc deaths] def freed (m : Machine) : List ObjectRef :=
  m.visits.reverse.flatMap fun v => (List.range v.after.processes.length).filterMap fun i =>
    if v.before.occupied .process i && !v.after.occupied .process i then
      some (v.before.processRef i)
    else none

/-- The kill of P by R; that of A by P; and that of P by G, which holds CONTROL on it. -/
def felled : List (Machine × List Out) :=
  [runs tree.1.state [kill (root 6) (handle 2) 5], runs tree.1.state [kill byP (handle 2) 5],
    runs tree.1.state [send (root 6).process (handle 2) 2 G 2, kill (inSlot 3) (handle 2) 5]]
@[inherit_doc felled] def fell (i : Nat) : Machine := (felled.getD i default).1

/-- **LIFE-R06, accepted.** Criterion: "trees of depth 3, killed from their root and from a middle
process, are destroyed in that order whatever the order of their slots; a child that exited first
keeps Exited". From P the order is G, A, B, P, though B has the lowest slot of the children; every
dead child is reaped, and P stays for its owner. From A it is G, A; then P is alive, with A dead as
its first child, and B as it was. -/
def ChildrenAccepted : Prop :=
  (felled.take 2).map (fun r => (deaths r.1, freed r.1, r.2)) =
      [([(G, some .killed, 0), (A, some .killed, 0), (B, some .exited, 7), (P, some .killed, 0)],
          [G, A, B], [.step .done]),
        ([(G, some .killed, 0), (A, some .killed, 0)], [G], [.step .done])] ∧
    (fell 1).state.recordAt 0 =
      ⟨.alive, none, 0, none, noWatches, none, some 2, some 1, none, none⟩ ∧
    (fell 1).state.recordAt 1 =
      ⟨.dying, some .exited, 7, none, noWatches, some .devices, none, none, some 2, none⟩

/-- **LIFE-R06, rejected.** Criterion: "a child that kills its owner ends its own call at its phase
0". The kill of P by G reaches G in phase 7 of P and of A; it makes G dying, with the progress at
phase 1 and its ASID still held, and gives no result. P is then dying, not dead, and its owner
cannot reap it. -/
def ChildrenRejected : Prop :=
  ((felled.getD 2 default).2, deaths (fell 2), freed (fell 2)) =
      ([.done, .step .noReturn], [], []) ∧
    [0, 2, 3].map (fun i => (fell 2).state.recordAt i) =
      [⟨.dying, some .killed, 0, none, noWatches, some .children, some 2, some 1, none, none⟩,
        ⟨.dying, some .killed, 0, none, noWatches, some .children, some 3, some 3, none, some 1⟩,
        ⟨.dying, some .killed, 0, none, noWatches, some .devices, none, none, none, none⟩] ∧
    ((fell 2).state.addressSpaces.getD 3 none, (fell 2).state.asids.getD 4 ⟨false, 0⟩) =
      (some ⟨5, 1⟩, ⟨true, 1⟩) ∧
    leaves (fell 2).state (reap (root 6) (handle 2) 6) (.refused .invalidState)

/-! ## LIFE-R07: reaping -/

/-- R reaps P in `dead`, where Q holds a capability to P and, here, one to S, and the endpoint of R
still binds S. R then creates another child, and tries a kill through its capability to P; and Q
tries a query through its own, and an endpoint for S. -/
def reaping : Machine × List Out :=
  runs dead [send R (handle 3) 15 Q 4, reap byR (handle 2) 30, spawn byR (newborn 8 0 10 5),
    killOnce byR (handle 2) 40, query byQ (handle 3) 0, createEndpoint byQ (handle 0) (handle 4) 5]

/-- R reaps P in `dead`, and nothing else. -/
def reapAlone : Machine × List Out := runs dead [reap byR (handle 2) 30]

/-- P closes its capability to its child X, and X exits with the code 5. P cannot reap it, and only
the kill of P reclaims it. -/
def orphan : Machine × List Out :=
  runs (family S) [closing byP (handle 4), exit (inSlot 2) 5 10, reap byP (handle 4) 10,
    kill byR (handle 2) 20]

/-- **LIFE-R07, accepted.** "The reap releases its process and thread, returns its limits and its
holdings to the owner, and leaves every capability to it stale." The limits of R grow by 16
committed and 2 private pages, its usage of child processes falls by 1, and its holdings grow by 0,
20 and 10. The next child has the process slot 0 at the generation 2, and the handles to P and S are
stale. A child without a capability in the table of its owner is reaped with its owner's
destruction. -/
def ReapsAccepted : Prop :=
  [dead, reapAlone.1.state].map (fun s =>
        (s.table.slot? .process 3, (s.ledger.state.recordAt 7).holdings)) =
      [(some (kernelSlot (quota ⟨3, 2, 0⟩ ⟨8, 1, 0⟩ ⟨7, 1, 0⟩ ⟨16, 8, 0⟩ ⟨96, 0, 0⟩ ⟨60, 3, 0⟩)),
          ⟨20, 20, 5⟩),
        (some (kernelSlot (quota ⟨3, 1, 0⟩ ⟨8, 1, 0⟩ ⟨7, 1, 0⟩ ⟨16, 8, 0⟩ ⟨112, 0, 0⟩ ⟨62, 3, 0⟩)),
          ⟨20, 40, 15⟩)] ∧
    reaping.2 = [.done, .done, .handles (handle 8) (handle 9), .refused .staleReference,
      .refused .staleReference, .failed "StaleReference"] ∧
    (reaping.1.state.processRef 0, reaping.1.state.ownerAt .process 0) =
      (⟨1, 0, 2⟩, some (.process R)) ∧
    orphan.2 = [.done, .step .noReturn, .refused .noCapability, .step .done] ∧
    (deaths orphan.1, freed orphan.1) =
      ([(X, some .exited, 5), (P, some .killed, 0)], [X])

/-- **LIFE-R07, rejected.** Criterion: "a reap by a holder without CONTROL is `PermissionDenied`, a
reap by a holder of CONTROL that is not the owner is `NotOwner`, a reap of a process that is alive
or dying is `InvalidState`, each changing nothing". Q is not the owner, while P is alive, dying and
dead; no caller owns the root; and an owner that has closed its capability to the child gets
`NoCapability`. -/
def ReapsRejected : Prop :=
  leaves (derive dead R (handle 2) 1 8) (reap byR (handle 8) 30) (.refused .permissionDenied) ∧
    [give F R (handle 2) 2 Q 3, exited, dead].all
      (leaves · (reap byQ (handle 3) 30) (.refused .notOwner)) = true ∧
    [F, exited].all (leaves · (reap byR (handle 2) 30) (.refused .invalidState)) = true ∧
    leaves F (reap byR (handle 0) 0) (.refused .notOwner) ∧
    leaves closed (reap byR (handle 5) 0) (.refused .noCapability)

/-! ## LIFE-R08: queries and CPU time -/

/-- P runs for 10 ticks and exits with 7; Q runs for 30; and R kills P. -/
def queries : Machine × List Out :=
  runs F [query byR (handle 2) 0, turnTo byP 0, exit byP 7 10, query byR (handle 2) 0,
    turnTo byQ 10, turnTo byR 40, kill byR (handle 2) 40, query byR (handle 2) 0,
    query byR (handle 5) 0]

/-- **LIFE-R08, accepted.** Criterion: "the query gives the values of the contract in each state,
before and after the kill of an exited process; a faulted process gives its record and another the
empty one". The CPU time of P stays 10 while Q runs for 30 ticks. -/
def QueriesAccepted : Prop :=
  queries.2 = [.status (.state 0 0 0 0), .done, .step .noReturn, .status (.state 1 1 7 10), .done,
      .done, .step .done, .status (.state 2 1 7 10), .status (.state 0 0 0 30)] ∧
    (runs (faulted (.dataTranslation 0x1000)) [query byR (handle 2) 1]).2 =
      [.status (.fault 1 3 0x24 0x1000)] ∧
    (runs exited [query byR (handle 2) 1]).2 = [.status (.fault 0 0 0 0)]

/-- **LIFE-R08, rejected.** Criterion: "an invalid selector is refused; a holder of CONTROL alone is
refused"; and a handle of a thread, and one of a reaped process. -/
def QueriesRejected : Prop :=
  leaves F (query byR (handle 2) 2) (.refused .invalidSelector) ∧
    leaves F (query byR (handle 2) 18446744073709551615) (.refused .invalidSelector) ∧
    leaves (Witnesses.derived 2 2) (query byR (handle 7) 0) (.refused .permissionDenied) ∧
    leaves F (query byR (handle 3) 0) (.refused .wrongType) ∧
    leaves reaped (query byR (handle 2) 0) (.refused .staleReference)

/-! ## LIFE-R09: death notifications -/

/-- R has the children P, Q1 and Q2, each with a notification, in slot 2 of its table: NP, N1 and
N2, in the notification slots 3, 1 and 2, beside N of R. R registers N for P with bit 1 and then
with bit 2; Q1 registers N1 with 4, Q2 N2 with 8, and P itself NP with 16. Q1 then closes N1, and
its next notification has the slot of N1. -/
def watching : Machine × List Out :=
  let r := root 4
  (start 4 16).run
    [spawn r (newborn 2 1 20 10), createNotification r (handle 0) 4, spawn r (newborn 5 1 10 5),
      spawn r (newborn 7 1 5 2), createNotification (inSlot 1) (handle 0) 2,
      createNotification (inSlot 2) (handle 0) 2, createNotification byP (handle 0) 2,
      send R (handle 2) 1 (inSlot 1).process 3, send R (handle 2) 1 (inSlot 2).process 3,
      watch r (handle 2) (handle 4) 1 0, watch r (handle 2) (handle 4) 2 0,
      watch (inSlot 1) (handle 3) (handle 2) 4 0, watch (inSlot 2) (handle 3) (handle 2) 8 0,
      watch byP (handle 0) (handle 2) 16 0, closing (inSlot 1) (handle 2),
      createNotification (inSlot 1) (handle 0) 2]

/-- R waits on its wait set, with N at the position 0; P exits with 7; R kills P and reaps it, with
a query before each and after, and a registration of N with bit 4 after the kill. -/
def died : Machine × List Out :=
  let r := root 4
  runs watching.1.state
    [waitSetAdd r 0 (handle 4), waitSetWait r 0 0, exit byP 7 10, query r (handle 2) 0,
      kill r (handle 2) 20, watch r (handle 2) (handle 4) 4 20, query r (handle 2) 0,
      reap r (handle 2) 30, query r (handle 2) 0]

/-- The words of the notification slots 0 to 3 after the first `n` steps of `died` without its
queries: the two of the wait set, the exit, the kill and the late registration. -/
def words (n : Nat) : List UInt64 :=
  let r := root 4
  ((runs watching.1.state ([waitSetAdd r 0 (handle 4), waitSetWait r 0 0, exit byP 7 10,
    kill r (handle 2) 20, watch r (handle 2) (handle 4) 4 20].take n)).1.state.notifications.take
      4).map (·.word)

/-- R registers N for P and waits on it, and P exits. -/
def woken : Machine × List Out :=
  runs F [watch byR (handle 2) (handle 4) 1 0, wait byR (handle 4) 0 0, exit byP 7 10,
    turnTo byR 20]

/-- **LIFE-R09, accepted.** Criterion: "one case for each of the five rules", among them an exit
and a kill in one order, and besides them a notification that is a source of a wait set. The second
registration of N joins its bits to the first one, in the position of the owner, and the others take
the positions 1 to 3. The exit of P gives N the word 3, N2 8 and NP 16, and the notification in the
place of N1 none; and R wakes with its position 0 ready. The kill signals nothing more; a
registration after it signals N at once, whose word goes from 3 to 7, and registers nothing. And a
thread that waits on N gets the bits, once. -/
def WatchesAccepted : Prop :=
  (watching.1.state.recordAt 0).watches =
      [some ⟨N, 3⟩, some ⟨⟨4, 1, 1⟩, 4⟩, some ⟨⟨4, 2, 1⟩, 8⟩, some ⟨⟨4, 3, 1⟩, 16⟩] ∧
    watching.2.drop 9 = [.done, .done, .done, .done, .done, .done, .handle (handle 2 2)] ∧
    [2, 3, 4, 5].map words = [[0, 0, 0, 0], [3, 0, 8, 16], [3, 0, 8, 0], [7, 0, 8, 0]] ∧
    died.2 = [.done, .blocks, .step .noReturn, .status (.state 1 1 7 0), .step .done, .done,
      .status (.state 2 1 7 0), .done, .refused .staleReference] ∧
    (died.1.state.waits.threadAt 7).results = some ⟨.six, ⟨.success, .report ⟨[0], []⟩⟩⟩ ∧
    ((woken.1.state.recordAt 0).watches, (woken.1.state.waits.threadAt 7).results,
        (woken.1.state.waits.notificationAt 0).word) =
      (noWatches, some ⟨.six, ⟨.success, .bits 1⟩⟩, 0)

/-- The registration of the owner of P in `crowded`, where three observers have theirs. -/
def beside : Machine × List Out := runs crowded [watch (root 8) (handle 2) (handle 4) 1 0]

/-- R registers N for P and then kills it to its result. -/
def watchedKill : Machine × List Out :=
  runs F [watch byR (handle 2) (handle 4) 1 0, kill byR (handle 2) 0]

/-- **LIFE-R09, rejected.** "A registration that finds no free slot is refused with an error of
shared capacity", while the owner finds its own: criterion, "a full set of observers beside the
owner's registration". No bit, a notification without SIGNAL and a process without OBSERVE are
refused; and the kill of a dead process signals nothing. -/
def WatchesRejected : Prop :=
  leaves F (watch byR (handle 2) (handle 4) 0 0) (.refused .invalidBits) ∧
    leaves (Witnesses.derived 4 2) (watch byR (handle 2) (handle 7) 1 0)
      (.refused .permissionDenied) ∧
    leaves (Witnesses.derived 2 2) (watch byR (handle 7) (handle 4) 1 0)
      (.refused .permissionDenied) ∧
    leaves crowded (watch (inSlot 4) (handle 3) (handle 2) 1 0) (.refused .watchCapacity) ∧
    (beside.2, (beside.1.state.recordAt 0).watches) =
      ([.done], [some ⟨N, 1⟩, some ⟨⟨4, 1, 1⟩, 1⟩, some ⟨⟨4, 2, 1⟩, 1⟩, some ⟨⟨4, 3, 1⟩, 1⟩]) ∧
    leaves watchedKill.1.state (killOnce byR (handle 2) 0) (.step .done)

/-! ## LIFE-R10: the end of the root -/

/-- `F` where Q has a capability to R with OBSERVE, `3@1`, through which it has registered M, and
one with CONTROL, `4@1`; and R runs. -/
def rooted : Machine × List Out :=
  runs F [send R (handle 0) 1 Q 3, send R (handle 0) 2 Q 4, watch byQ (handle 3) (handle 2) 1 0,
    turnTo byR 0]

/-- **LIFE-R10, accepted.** Criterion: "a root that exits and a root that another process kills
through a derived capability with CONTROL each end in the fatal path", and so do its fault and its
kill of itself. Each gives the halt and leaves every field, so M, registered for the root, has no
bit. -/
def RootAccepted : Prop :=
  [exit byR 0 0, fault byR (.dataTranslation 0x1000) 0, killOnce byR (handle 0) 0,
      killOnce byQ (handle 4) 0].all (leaves rooted.1.state · (.step .halt)) = true ∧
    (rooted.1.state.recordAt 3).watches = [none, some ⟨M, 1⟩, none, none] ∧
    (rooted.1.state.waits.notificationAt 1).word = 0

/-- **LIFE-R10, rejected.** Criterion: "no step of a destruction runs for the root", nor a reap, by
the root or by a holder of CONTROL; and OBSERVE alone gives no kill. The same fault of P ends P. -/
def RootRejected : Prop :=
  leaves rooted.1.state (killOnce byQ (handle 3) 0) (.refused .permissionDenied) ∧
    leaves rooted.1.state (reap byR (handle 0) 0) (.refused .notOwner) ∧
    leaves rooted.1.state (reap byQ (handle 4) 0) (.refused .notOwner) ∧
    leaves rooted.1.state (destroyOnce R 0) (.refused .invalidState) ∧
    ((faults (.dataTranslation 0x1000)).1.state.recordAt 0).state = .dying

/-! ## LIFE-R11: no change on failure -/

/-- The calls of `reap` for P, dying, each of which mends what the one before it was refused for:
the right, the owner and the state; those of `watch`: the bits, the handle of the process, that of
the notification, the right to it, and a position, which the close of a registered notification
frees; and those of `query`: the selector, the handle and the right. -/
def mended : List (Machine × List Out) :=
  [runs F [send R (handle 2) 1 Q 3, send R (handle 2) 2 Q 4, killOnce byR (handle 2) 0,
      reap byQ (handle 3) 0, reap byQ (handle 4) 0, reap byR (handle 2) 0, kill byR (handle 2) 0,
      reap byR (handle 2) 0],
    runs full [derived byR (handle 4) 2 11, watch byR (handle 16) (handle 16) 0 0,
      watch byR (handle 16) (handle 16) 1 0, watch byR (handle 2) (handle 16) 1 0,
      watch byR (handle 2) (handle 11) 1 0, watch byR (handle 2) (handle 10) 1 0,
      closing byR (handle 8), watch byR (handle 2) (handle 10) 1 0],
    runs F [derived byR (handle 2) 2 7, query byR (handle 16) 2, query byR (handle 16) 0,
      query byR (handle 7) 0, query byR (handle 2) 0]]

/-- **LIFE-R11, accepted.** "The errors follow the order of the security model: the form of the
register arguments, handle resolution, rights, object state, shared capacity." Each call gets the
error of the first of its faults that is left, and the last one succeeds. -/
def RefusalsAccepted : Prop :=
  mended.map (·.2) =
    [[.done, .done, .step .again, .refused .permissionDenied, .refused .notOwner,
        .refused .invalidState, .step .done, .done],
      [.handle (handle 11), .refused .invalidBits, .refused .invalidHandle, .refused .invalidHandle,
        .refused .permissionDenied, .refused .watchCapacity, .done, .done],
      [.handle (handle 7), .refused .invalidSelector, .refused .invalidHandle,
        .refused .permissionDenied, .status (.state 0 0 0 0)]]

/-- A state and a call for each row of the table of errors, with its error; and a reaped process
with a notification handle beyond the table, both at the place of the handles, where that of the
process decides. -/
def refusals : List (State × Act × Error) :=
  [(turn F 0, exit byP 4294967296 0, .invalidExitCode),
    (F, query byR (handle 2) 2, .invalidSelector),
    (F, watch byR (handle 2) (handle 4) 0 0, .invalidBits),
    (F, killOnce byR (handle 16) 0, .invalidHandle), (F, killOnce byR (handle 7) 0, .noCapability),
    (refilled 2, killOnce byR (handle 5) 0, .staleHandle),
    (F, reap byR (handle 3) 0, .wrongType), (reaped, query byR (handle 2) 0, .staleReference),
    (exited, destroyOnce S 20, .wrongPool),
    (Witnesses.derived 2 1, killOnce byR (handle 7) 0, .permissionDenied),
    (revoking 2, killOnce byR (handle 2) 0, .revocationPending),
    (moving 2, killOnce byR (handle 2) 0, .transferPending),
    (exited, reap byQ (handle 3) 20, .notOwner), (exited, reap byR (handle 2) 20, .invalidState),
    (full, watch byR (handle 2) (handle 10) 1 0, .watchCapacity),
    (reaped, watch byR (handle 2) (handle 16) 1 30, .staleReference)]

/-- **LIFE-R11, rejected.** Criterion: "for each error of the contract, a call that gives it leaves
every field compared before and after unchanged". At its fault-injection point a reap that would
succeed gives `InjectedFault` instead, without a state; the next call from the same state
succeeds. -/
def RefusalsRejected : Prop :=
  refusals.all (fun (s, a, e) => leaves s a (.refused e)) = true ∧
    dead.reap byR (handle 2) 30 true = .error .injectedFault ∧
    dead.reap byR (handle 2) 30 false = .ok reaped

/-! ## Every step of the runs -/

/-- P in slots that retire after it, since they are at the last generation, calls Q; the kill of P
ends the call, and R reaps P. -/
def retiring : Machine × List Out :=
  let r := root 4
  let s := (start 4 16).state
  let last := freeSlot 18446744073709551615
  let c := inSlot 0 18446744073709551615
  runs { s with
      caps.kernel.table := (s.table.setSlot .process 0 last).setSlot .thread 0 last
      ledger.state.table := s.ledger.state.table.setSlot .thread 0 last }
    [spawn r (newborn 2 0 20 10), spawn r (newborn 5 1 10 5),
      createEndpoint r (handle 0) (handle 6) 8, send R (handle 8) 1 c.process 2,
      send R (handle 8) 2 Q 3, calling c (handle 2) 0, receiving byQ (handle 3) 4 0,
      kill r (handle 2) 5, reap r (handle 2) 6]

/-- P makes a notification, Q registers it in its wait set and waits, and R kills P. -/
def sourceGone : Machine × List Out :=
  let r := root 4
  (start 4 16).run
    [spawn r (child 2 ⟨1, 1, 3, 16, 5⟩ 3 ⟨0, 20, 10⟩), spawn r (newborn 4 0 10 5),
      createNotification byP (handle 0) 3, send P (handle 3) 2 Q 2, waitSetAdd byQ 0 (handle 2),
      waitSetWait byQ 0 0, kill r (handle 2) 0]

/-- Runs whose states no test above reaches: a notification with a waiter between two others of the
same owner, all released by its destruction; a registered notification on which a thread waits when
the kill comes; a notification in a wait set; and the kills of the targets above to their results,
with another kill and the reap. -/
def further : List (Machine × List Out) :=
  let r := root 4
  [(start 4 16).run
      [spawn r (child 2 ⟨1, 1, 3, 16, 5⟩ 3 ⟨0, 20, 10⟩), spawn r (newborn 4 0 10 5),
        createEndpoint byP (handle 0) (handle 1) 2, createNotification byP (handle 0) 3,
        createNotification byP (handle 0) 4, createNotification byP (handle 0) 5,
        spawn byP (child 6 ⟨0, 0, 0, 8, 2⟩ 2 ⟨0, 5, 0⟩), send P (handle 4) 2 Q 2,
        wait byQ (handle 2) 0 0, kill r (handle 2) 0, reap r (handle 2) 0],
    runs F [watch byR (handle 2) (handle 4) 1 0, send R (handle 4) 2 Q 3, wait byQ (handle 3) 0 0,
      kill byR (handle 2) 5], sourceGone] ++
    targets.map fun (s, l) => runs s (l ++ [kill byR (handle 2) 5, killOnce byR (handle 2) 6,
      reap byR (handle 2) 7])

/-- The runs whose every step the guard below evaluates. -/
def every : List Machine :=
  causes.map (fun c => (runs F (c ++ later)).1) ++
    ([0, 1, 2, 255, 4294967295] : List UInt64).map (fun x => (exits x).1) ++
    (FaultRecord.refusedContext :: faultRows.map (·.1)).map (fun r => (faults r).1) ++
    destruction.1 :: unbinding.1 ::
    ([ownerFirst, ownerSecond, selfKill, loaded, serving, tree, reapAlone, reaping, orphan, queries,
      watching, died, woken, beside, watchedKill, rooted, retiring] ++ struck ++ felled ++ mended ++
      further).map (·.1)

#guard every.all (·.sound)
#guard further.map (·.2.getLast?) == [some .done, some (.step .done), some (.step .done)] ++
  List.replicate 8 (some .done)
-- The wait on the wait set ends with a report that the source at the position 0 is removed.
#guard (sourceGone.1.state.waits.threadAt 1).results ==
  some ⟨.six, ⟨.success, .report ⟨[], [0]⟩⟩⟩
-- The two slots retire, and the reply record keeps its generation, so no reply capability of the
-- last thread of the slot names a later call.
#guard retiring.2.getLast? == some .done &&
  (retiring.1.state.table.slot? .process 0).map (·.state) == some .retired &&
  (retiring.1.state.table.slot? .thread 0).map (·.state) == some .retired &&
  (retiring.1.state.ipc.replyAt 0).generation == 2

end Krepi.SpecTests.Lifecycle
