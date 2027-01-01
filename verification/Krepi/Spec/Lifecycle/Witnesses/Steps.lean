module

public import Krepi.Spec.Lifecycle.Tokens
public import Krepi.Spec.Lifecycle.Composed
public import Krepi.Spec.Lifecycle.Witnesses.Operations
public import Krepi.Spec.Lifecycle.Witnesses.Destroy

/-!
# Lifecycle: witnesses of the steps

Of the entries together: that none of the seven with errors refuses every call or accepts
every one; that a transaction does not run without the token of a process slot that it
writes; and where a fault-injection point is and where none is. Of the requirements of a step
of another component and of the premises, for each a step or a state that meets it and one
that does not. Of the steps of the components below, as literal lists: those of the budget
ledger that a process which leaves Alive and a reap make, and those of the object table that a
step of phase 5 makes. And of the states of the witnesses, that they are reached, but for the
built ones, which `pendingMoveBuilt`, `replyBranch`, `premisesDistinguish` and the refused
steps of `otherStepsDistinguish` name.
-/

@[expose] public section

namespace Krepi.Spec.Lifecycle.Witnesses

open Krepi.Spec.Objects (ObjectRef)

/-! ## The two denied variants -/

/-- Each entry with an error succeeds on an input of its witness of success, so none refuses
every call. `init`, `is_alive` and `fault` have no error. -/
theorem notAlwaysRejecting :
    (∃ s c x t r, State.exit s c x t false = .ok r) ∧
      (∃ s c h t r, State.kill s c h t false = .ok r) ∧
      (∃ s p t r, State.destroyStep s p t false = .ok r) ∧
      (∃ s p r, State.acknowledge s p = .ok r) ∧ (∃ s c h t r, State.reap s c h t false = .ok r) ∧
      (∃ s c h x r, State.query s c h x = .ok r) ∧
      ∃ s c h n b r, State.watch s c h n b false = .ok r :=
  ⟨⟨_, _, _, _, _, exitOk.1⟩, ⟨_, _, _, _, _, killOk.1⟩, ⟨_, _, _, _, destroyStepOk.1⟩,
    ⟨_, _, _, acknowledgeOk.1⟩, ⟨_, _, _, _, _, reapOk.2.1⟩, ⟨_, _, _, _, _, queryOk.1⟩,
    ⟨_, _, _, _, _, _, watchOk.2.2.2.2.2.2.2⟩⟩

/-- Each of them refuses an input of a witness of refusal, so none accepts every call. -/
theorem notAlwaysSucceeding :
    (∃ s c x t e, State.exit s c x t false = .error e) ∧
      (∃ s c h t e, State.kill s c h t false = .error e) ∧
      (∃ s p t e, State.destroyStep s p t false = .error e) ∧
      (∃ s p e, State.acknowledge s p = .error e) ∧
      (∃ s c h t e, State.reap s c h t false = .error e) ∧
      (∃ s c h x e, State.query s c h x = .error e) ∧
      ∃ s c h n b e, State.watch s c h n b false = .error e :=
  ⟨⟨_, _, _, _, _, exitInvalidExitCode.1⟩, ⟨_, _, _, _, _, killStaleReference⟩,
    ⟨_, _, _, _, destroyStepStaleReference.1⟩, ⟨_, _, _, acknowledgeStaleReference.1⟩,
    ⟨_, _, _, _, _, reapStaleReference⟩, ⟨_, _, _, _, _, queryStaleReference⟩,
    ⟨_, _, _, _, _, _, watchInvalidBits⟩⟩

/-! ## The tokens -/

/-- The tokens of every process slot but `i`. -/
def without (i : Nat) : Tokens := ⟨(· != i)⟩

/-- `descended` after the kill of the child X and its first phases, and with the release plan
of the ASID of X in flight. -/
def childWorks : State := steps descended 9 0
@[inherit_doc childWorks] def childInFlight : State := got (childWorks.destroyStep P 0 false)

/-- The transactions that write the state, the reason, the code and the fault record. With
every token each is the entry itself. Without that of the slot of the process none of them
runs: the new one of `init`; the caller of `exit`, the one that faults; the target of `kill`,
of `destroy_step` and of `reap`; and, where `kill` and `destroy_step` come to a child, that of
the child. -/
theorem recordTakesToken :
    (∀ s p o, State.initUnder .executing s p o = some (s.init p o)) ∧
      (∀ s c x t a, State.exitUnder .executing s c x t a = some (s.exit c x t a)) ∧
      (∀ s p r t a, State.faultUnder .executing s p r t a = some (s.fault p r t a)) ∧
      (∀ s c h t a, State.killUnder .executing s c h t a = some (s.kill c h t a)) ∧
      (∀ s p t a, State.destroyStepUnder .executing s p t a = some (s.destroyStep p t a)) ∧
      (∀ s c h t a, State.reapUnder .executing s c h t a = some (s.reap c h t a)) ∧
      F.initUnder (without 1) Q (.process R) = none ∧
      watched.exitUnder (without 0) byP 4294967295 20 false = none ∧
      (turn F 0).faultUnder (without 0) P (.dataTranslation 0x1000) 20 false = none ∧
      F.killUnder (without 0) byR (handle 2) 0 false = none ∧
      dying.destroyStepUnder (without 0) P 0 false = none ∧
      dead.reapUnder (without 0) byR (handle 2) 30 false = none ∧
      descended.killUnder (without 2) byR (handle 2) 0 false = none ∧
      descended.destroyStepUnder (without 2) P 0 false = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  iterate 6 · intros; simp [State.initUnder, State.exitUnder, State.faultUnder, State.killUnder,
                State.destroyStepUnder, State.reapUnder, Tokens.hold, Tokens.executing]
  decide +kernel

/-- The transactions that write the registrations of a process, `watch` and those by which it
leaves Alive: that of `watch` is the entry itself with every token, and none of them runs
without that of the slot of the process, which for `kill` and `destroy_step` at an alive child
is the slot of the child. -/
theorem watchesTakeToken :
    (∀ s c h n b a, State.watchUnder .executing s c h n b a = some (s.watch c h n b a)) ∧
      F.watchUnder (without 0) byR (handle 2) (handle 4) 1 false = none ∧
      watched.exitUnder (without 0) byP 4294967295 20 false = none ∧
      watched.faultUnder (without 0) P (.dataTranslation 0x1000) 20 false = none ∧
      F.killUnder (without 0) byR (handle 2) 0 false = none ∧
      (descended.recordAt 2).state = .alive ∧
      descended.killUnder (without 2) byR (handle 2) 0 false = none ∧
      descended.destroyStepUnder (without 2) P 0 false = none := by
  refine ⟨?_, ?_⟩
  · intros; simp [State.watchUnder, Tokens.hold, Tokens.executing]
  decide +kernel

/-- The transactions that advance a destruction. While P is in phase 7 and works on its child
X, the token of P without that of X enables none of the three: `acknowledge` with a plan of X
in flight, and `kill` and `destroy_step` before it. -/
theorem progressTakesToken :
    (∀ s c h t a, State.killUnder .executing s c h t a = some (s.kill c h t a)) ∧
      (∀ s p t a, State.destroyStepUnder .executing s p t a = some (s.destroyStep p t a)) ∧
      (∀ s p, State.acknowledgeUnder .executing s p = some (s.acknowledge p)) ∧
      (childInFlight.recordAt 0).progress = some .children ∧
      (childInFlight.recordAt 2).progress = some (.asid true) ∧
      childInFlight.acknowledgeUnder (without 2) P = none ∧
      childWorks.killUnder (without 2) byR (handle 2) 0 false = none ∧
      childWorks.destroyStepUnder (without 2) P 0 false = none := by
  refine ⟨?_, ?_, ?_, ?_⟩
  iterate 3 · intros; simp [State.killUnder, State.destroyStepUnder, State.acknowledgeUnder,
                Tokens.hold, Tokens.executing]
  decide +kernel

/-! ## The fault-injection points -/

/-- `family` with its endpoint bound to QT, which waits on its wait set with the endpoint
registered at the position 0; and P killed, with the progress at the start of phase 2. -/
def waitedOn : State :=
  let s := turn (family QT) 1
  let q : Waits.Party := ⟨QT, Q⟩
  let s := match s.waits.addSource s.ipc q 0 (handle 2) with
    | .ok w => s.putWaits w
    | .error _ => default
  kills (turn (block s byQ 0 (s.waits.waitSetWait q 0 [false] 0)) 7) 2 0

/-- Calls that succeed when they are not armed: `exit`, `fault`, `kill` and `destroy_step`,
whose step is that of phase 1; and `reap`, and `watch` of an alive process and of one that has
left Alive. -/
def leaving (armed : Bool) : List (Except Error (State × Step)) :=
  [watched.exit byP 4294967295 20 armed, (turn F 0).fault P (.dataTranslation 0x1000) 20 armed,
    F.kill byR (handle 2) 0 armed, exited.destroyStep P 20 armed]
@[inherit_doc leaving] def reaping (armed : Bool) : List (Except Error State) :=
  [dead.reap byR (handle 2) 30 armed, F.watch byR (handle 2) (handle 4) 1 armed,
    exited.watch byR (handle 2) (handle 4) 1 armed]

/-- For each of the six entries with a fault-injection point a call that would succeed, and
gives `InjectedFault` when it is armed, and so changes nothing. A call whose check fails gives
the error of the check. Some calls have no point: the step of phase 2 that releases an
endpoint, which also ends the wait of the thread that has it in its wait set; that of phase 4
that releases a notification; that of 6c, which gives a zero plan; the kill of a dead process,
the halt of the root, and the exit of a process that has left Alive, which write nothing.
`acknowledge` takes no such argument. -/
theorem armedInjects :
    leaving true = List.replicate 4 (.error .injectedFault) ∧
      (leaving false).all Waits.isOk = true ∧
      reaping true = List.replicate 3 (.error .injectedFault) ∧
      (reaping false).all Waits.isOk = true ∧
      (turn dead 1).reap byQ (handle 3) 30 true = .error .notOwner ∧
      (waitedOn.destroyStep P 0 true).map (fun (s, x) =>
          ((s.recordAt 0).progress, x, s.ownerAt .endpoint 0)) =
        .ok (some (.endpoints 1), .again, none) ∧
      (waitedOn.destroyStep P 0 true).map (fun (s, _) =>
          ((s.ipc.threadAt 1).run, (s.waits.threadAt 1).results)) =
        .ok (.ready, some ⟨.six, ⟨.success, .report ⟨[], [0]⟩⟩⟩) ∧
      ((steps dying 5 0).destroyStep P 0 true).map (fun (s, x) =>
          ((s.recordAt 0).progress, x, s.ownerAt .notification 0)) =
        .ok (some (.notifications 1), .again, none) ∧
      ((kills F 11 0).kill byR (handle 2) 0 true).map (·.2) = .ok (.plan (.zero 1)) ∧
      dead.kill byR (handle 2) 30 true = .ok (dead, .done) ∧
      F.exit byR 0 10 true = .ok (F, .halt) ∧
      exited.exit byP 9 30 true = .ok (exited, .noReturn) := by
  decide +kernel

/-! ## The steps of other components -/

/-- The clauses of a proposition, each decided by itself, in the order in which they are
written: those of a conjunction one after the other, each of them for every value of a bounded
quantifier, and that of an implication true where its premise is false. -/
class Clauses (p : Prop) where
  /-- Whether each clause holds. -/
  each : List Bool

open Clauses (each)

/-- The clauses that hold in every list of `l`, one list for each value of a quantifier. -/
def inEvery : List (List Bool) → List Bool
  | [] => []
  | x :: l => l.foldl (List.zipWith and) x

instance (priority := low) [Decidable p] : Clauses p := ⟨[decide p]⟩
instance [Clauses p] [Clauses q] : Clauses (p ∧ q) := ⟨each p ++ each q⟩
instance [Decidable p] [Clauses q] : Clauses (p → q) :=
  ⟨if p then each q else (each q).map fun _ => true⟩
instance {p : Nat → Prop} [∀ i, Clauses (p i)] : Clauses (∀ i < n, p i) :=
  ⟨inEvery ((List.range n).map fun i => each (p i))⟩
instance {l : List α} {p : α → Prop} [∀ a, Clauses (p a)] : Clauses (∀ a ∈ l, p a) :=
  ⟨inEvery (l.map fun a => each (p a))⟩
instance (s s' : State) (i : Nat) : Clauses (s.NothingNew s' i) := inferInstance
instance (s s' : State) (t : Nat) : Clauses (s.StaysOut s' t) := inferInstance

/-- The clauses that the change from `s` to `s'` breaks, each by the number of its requirement
and its own in it, counted from 1. -/
def broken (s s' : State) : List (Nat × Nat) :=
  let all := [each (s.KeepsProcesses s'), each (s.LeftGetNothing s'),
    each (s.UnservedGetNoWait s'), each (s.BindsAlive s'), each (s.RemovedStayOut s'),
    each (s.KeepsNotifications s'), each (s.StaysQuiet s')]
  (all.zipIdx 1).flatMap fun (l, i) => (l.zipIdx 1).filterMap fun (b, j) =>
    if b then none else some (i, j)

/-- Q runs, with a capability to an endpoint that is bound to the thread of R. -/
def asking : State := turn (give (endpoint F R 7 RT) R (handle 7) 1 Q 3) 1

/-- Q, which runs after P has left Alive, with a capability to the endpoint that is bound to
S. -/
def late : State := turn (give exited R (handle 7) 1 Q 4) 1

/-- `exited` with an endpoint of R in the endpoint slot 1, bound to the thread of R. -/
def served : State := endpoint exited R 8 RT

/-- The state with `x` in slot `i` of the pool `q` of the object table. -/
def withSlot (s : State) (q : Objects.Pool) (i : Nat) (x : Objects.Slot) : State :=
  { s with caps.kernel.table := s.table.setSlot q i x }

/-- The records of a thread in a sleep without a deadline. -/
def slept : Waits.ThreadSlot :=
  { Waits.ThreadSlot.fresh with wait := { Waits.WaitRecord.fresh with kind := .sleep } }

/-- Steps that are allowed, each with the states before and after it: the creation of a
notification and of an endpoint, a derivation, a transfer, a close, the first call of a
revocation, a dispatch, a call that queues, its delivery, a wait, and a replenishment, which no
operation asks for; and, with P dying, a creation of R, a transfer between R and Q and the close
of a capability of P. -/
def allowed : List (State × State) :=
  let queued := dispatch (call asking byQ (handle 3) 0) 7 0
  let paid := (exited.ledger.apply (.account (.replenish (.thread S) 120))).bind (·.toOption)
  [(F, notification F R 7), (F, endpoint F R 7 RT), (F, derive F R (handle 2) 1 7),
    (F, give F R (handle 2) 1 Q 3), (F, closed), (F, revoke F R (handle 2)), (F, turn F 1),
    (asking, call asking byQ (handle 3) 0), (queued, receive queued byR (handle 7) 8 0),
    (turn F 1, block (turn F 1) byQ 0 ((turn F 1).waits.wait ⟨QT, Q⟩ (handle 2) 0 0)),
    (exited, { exited with ledger := paid.getD default }), (exited, notification exited R 8),
    (exited, give exited R (handle 4) 1 Q 4), (exited, close exited P (handle 1))]

/-- Changes that no step makes, by the state before them, each with the clauses that it breaks:
of one requirement alone, and but for a call and a dispatch one clause of it. The first: the
record of a process, the process of a thread, an ASID and the creator of a thread changed, a
process slot occupied by no commit, the tables of the alive P reset, and the lists of the spaces
and of the staged creations made longer. The second: an endpoint, a notification, a capability,
a page and a staged creation for the dying P or an empty slot. The third: a call queued at an
endpoint whose bound thread is gone, and the delivery of one there. The fourth: an endpoint
bound to that thread, and one new in a slot that already names it, at the same generation. The
fifth: that thread made ready, chosen, given a wait, the receiver of an endpoint, in its queue,
and lent a context. The sixth: the fields of a free notification slot written, and the
generation of one lowered. The seventh: a page charged and not taken. -/
def refused : List (State × List (State × List (Nat × Nat))) :=
  [(F,
      [({ F with processes := F.processes.set 0 { F.recordAt 0 with code := 1 } }, [(1, 1)]),
        ({ F with homes := F.homes.set 0 none }, [(1, 2)]),
        ({ F with asids := F.asids.set 1 ⟨true, 2⟩ }, [(1, 3)]),
        ({ F with ledger.creator := F.ledger.creator.set 0 none }, [(1, 7)]),
        (withSlot F .process 2 (slotOf R), [(1, 9)]),
        ({ F with spaces := F.spaces.set 0 { space 0 with reset := true } }, [(1, 10)]),
        ({ F with spaces := F.spaces ++ [.empty] }, [(1, 11)]),
        ({ F with staged := F.staged ++ [false] }, [(1, 12)]),
        ({ F with notifications := F.notifications.set 5 ⟨1, .none, .none⟩ }, [(6, 1)]),
        (withSlot F .notification 5 (freeSlot 0), [(6, 2)]),
        ({ F with spaces := F.spaces.set 0 { space 0 with untaken := 1 } }, [(7, 6)])]),
    (exited,
      [(withSlot served .endpoint 1 (slotOf P), [(2, 1)]),
        (withSlot (notification exited R 8) .notification 2 (slotOf P), [(2, 1)]),
        (give exited R (handle 4) 1 P 5, [(2, 3)]),
        ({ exited with pool.chains := exited.pool.chains.set 0 [] }, [(2, 6)]),
        ({ exited with staged := [true, false, true, false] }, [(2, 7)]),
        (endpoint exited R 8 S, [(4, 2)]),
        ({ exited with threads := exited.threads.modify 0 ({ · with run := .ready }) }, [(5, 1)]),
        (turn exited 0, [(5, 1), (5, 2)]),
        ({ exited with waiting := exited.waiting.set 0 slept }, [(5, 3)])]),
    (late, [(call late byQ (handle 4) 20, [(3, 1), (3, 3), (3, 4), (3, 5)])]),
    (dying, [({ dying with
        threads := dying.threads.modify 1 ({ · with reply.call := .delivered }) }, [(3, 6)])]),
    ({ exited with endpoints := exited.endpoints.set 1 ⟨S, none, none, none⟩ },
      [(endpoint exited R 8 S, [(4, 2)])]),
    (served,
      [({ served with endpoints := served.endpoints.set 1 ⟨RT, none, none, some 0⟩ }, [(5, 6)]),
        ({ served with endpoints := served.endpoints.set 1 ⟨RT, some 0, some 0, none⟩ }, [(5, 7)]),
        ({ served with ledger.state.records :=
            served.ledger.state.records.modify 0 ({ · with source := some ⟨RT, 1⟩ }) },
          [(5, 9)])])]

/-- The requirements hold of each of `allowed`; each of `refused` breaks the clauses that it
lists, and no other one. -/
theorem otherStepsDistinguish :
    allowed.all (fun (s, s') => s.otherAllowed s') = true ∧
      refused.all (fun (s, l) => l.all fun (s', e) => broken s s' == e) = true := by
  decide +kernel

/-! ## The premises -/

/-- `Running` of R in `F`; not of P, whose thread is not current; not of P once it has left
Alive; and not of R in a built state in which the current thread is not running. `Quiet` in
`F`; not while the plan of 6a, of 6b or of 6c is in flight; and not in a built state with a
private page of P that is charged and not taken. -/
theorem premisesDistinguish :
    F.Running byR ∧ ¬F.Running byP ∧ ¬exited.Running byP ∧
      ¬{ F with threads := F.threads.set 7 .fresh }.Running byR ∧ F.Quiet ∧ exited.Quiet ∧
      ¬(inFlight 9).Quiet ∧ ¬(inFlight 10).Quiet ∧ ¬(inFlight 11).Quiet ∧
      ¬{ F with spaces := F.spaces.set 0 { space 0 with untaken := 1 } }.Quiet := by
  decide +kernel

/-! ## The states with a pending move -/

/-- The states with a pending move are what a `reserve` of a move gives that no `commit`
follows; the entries make both in one write set, so they do not reach them. The source, the
capability of R to P or that to N, names in its `moving` the reservation in Q[3], its new last
child, which is reserved for a move. A source that is also in the subtree of a pending
revocation is a derived capability that is moved first, since a `reserve` of one in such a
subtree is refused, and a revocation of the source of a move is too. -/
theorem pendingMoveBuilt :
    let entry := fun (s : State) p i => s.caps.state.entry? p i
    entry (moving 2) 3 2 = some
        { cap .process P ⟨0, 1, 0, 1⟩ with moving := ⟨1, 1, 3, 1⟩, lastChild := ⟨1, 1, 3, 1⟩ } ∧
      entry (moving 2) 1 3 = some
        { copy .process P 2 with state := .reservedMove, rights := 7, previous := ⟨0, 1, 0, 1⟩ } ∧
      entry (moving 4) 3 4 = some
        { cap .notification N ⟨1, 1, 3, 1⟩ with moving := ⟨1, 1, 3, 1⟩ } ∧
      entry (moving 4) 1 3 = some
        { copy .notification N 4 with state := .reservedMove, rights := 7 } ∧
      (entry (movingRevoked 2) 3 7).map (fun e => (e.moving, e.path)) =
        some (⟨1, 1, 3, 1⟩, [⟨3, 1, 2, 1⟩]) ∧
      (entry (movingRevoked 2) 3 2).map (·.revocation) = some .removing ∧
      (revoke (derived 2 7) R (handle 2)).caps.state.reserve R (handle 7) 7 .move Q 3 =
        .error .revocationPending ∧
      (moving 2).caps.state.revoke R (handle 2) = .error .transferPending := by
  decide +kernel

/-! ## The steps of the budget ledger -/

/-- Whether `r` succeeds with the ledger that the steps `l` of the composed layer of the budget
ledger give from that of `s`. -/
def ledgerBy (s : State) (l : List BudgetLedger.Action) (r : Except Error State) : Bool :=
  match r, l.foldlM (fun c a => (c.apply a).bind (·.toOption)) s.ledger with
  | .ok s', some c => s'.ledger == c
  | _, _ => false

/-- Q serves a call of P, delivered at the time 0, on the context of P, by an endpoint that R
has created. -/
def lent : State :=
  let s := give (give (endpoint F R 7 QT) R (handle 7) 1 P 2) R (handle 7) 2 Q 3
  receive (dispatch (call (turn s 0) byP (handle 2) 0) 1 0) byQ (handle 3) 4 0

/-- The same with the endpoint bound to the thread of R, which serves the call. -/
def lentToR : State :=
  let s := give (endpoint F R 7 RT) R (handle 7) 1 P 2
  receive (dispatch (call (turn s 0) byP (handle 2) 0) 7 0) byR (handle 7) 8 0

/-- `lent` with a call of Q delivered to R, which so runs on the context of P, lent on by
Q. -/
def lentTwice : State :=
  let s := give (endpoint lent R 8 RT) R (handle 8) 1 Q 7
  receive (dispatch (call s byQ (handle 7) 0) 7 0) byR (handle 8) 9 0

/-- `lentTwice` after the kill of P by R, which has taken the context from Q and from R; the
call of Q to R is still delivered. -/
def withdrawn : State := got (lentTwice.kill byR (handle 2) 20 false)

/-- The steps of the ledger when a process leaves Alive at the time 20. The current thread on
its own context, by `exit`: one charge; on a context lent to it: one charge, to the lender. A
ready thread: none. The caller of a delivered call whose server is not running: one
withdrawal. With the killer as the server, which runs on that context: the withdrawal and the
charge of its dispatch, to the lender; and the same two when the target has lent its context to
a thread that has lent it on to the killer. The caller of a call whose server has already lost
its context, Q after the kill of P there: none. -/
theorem leaveLedgerForms :
    ledgerBy (turn F 0) [.account (.charge S S 0 20)]
        (((turn F 0).exit byP 7 20 false).map (·.1)) = true ∧
      ledgerBy lent [.account (.charge QT S 0 20)] ((lent.exit byQ 7 20 false).map (·.1)) = true ∧
      ledgerBy F [] ((F.kill byR (handle 2) 20 false).map (·.1)) = true ∧
      ledgerBy (turn lent 7) [.finish QT]
        (((turn lent 7).kill byR (handle 2) 20 false).map (·.1)) = true ∧
      ledgerBy lentToR [.finish RT, .account (.charge RT S 0 20)]
        ((lentToR.kill byR (handle 2) 20 false).map (·.1)) = true ∧
      ledgerBy lentTwice [.finish QT, .account (.charge RT S 0 20)]
        ((lentTwice.kill byR (handle 2) 20 false).map (·.1)) = true ∧
      ledgerBy withdrawn [] ((withdrawn.kill byR (handle 5) 30 false).map (·.1)) = true := by
  decide +kernel

/-- `dead` with R serving a call of Q, on the context of Q; and P of `family` in phase 7 with
its child X dead. -/
def deadServed : State :=
  let s := give (endpoint dead R 8 RT) R (handle 8) 1 Q 4
  receive (dispatch (call (turn s 1) byQ (handle 4) 20) 7 20) byR (handle 8) 9 20
@[inherit_doc deadServed] def childDead : State := steps descended 15 0

/-- The steps of the ledger for a reap at the time 30. By R on its own context since the time
20: the charge of its dispatch and then the reap of S. By R on the context of Q, whose call it
serves: the reap alone. The reap of X by P, which is dying, in phase 7: the reap alone. -/
theorem reapLedgerForms :
    ledgerBy dead [.account (.charge RT RT 20 30), .reap S 30]
        (dead.reap byR (handle 2) 30 false) = true ∧
      ledgerBy deadServed [.reap S 30] (deadServed.reap byR (handle 2) 30 false) = true ∧
      ledgerBy childDead [.reap ⟨2, 2, 1⟩ 30] ((childDead.destroyStep P 30 false).map (·.1)) =
        true := by
  decide +kernel

/-! ## The steps of the object table in phase 5 -/

/-- Whether `r` succeeds with the state of the objects component that the steps `l` of its
composed layer give from that of `s`, and with the progress `p` of P. -/
def kernelBy (s : State) (l : List Objects.Action) (p : Progress)
    (r : Except Error (State × Step)) : Bool :=
  match r, l.foldlM (fun k a => (k.apply a).bind (·.toOption)) s.caps.kernel with
  | .ok (s', _), some k => s'.caps.kernel == k && (s'.recordAt 0).progress == some p
  | _, _ => false

/-- P in phase 5, with four capabilities: the last one to an endpoint of R; the only two to
another one of R; and one to M, which Q had given it and which has gone with the destruction
of Q. -/
def lastHolder : State :=
  let s := (run (·.kill byR (handle 5) 0 false) Q (fun _ => ()) (give F Q (handle 2) 1 P 3) 5).1
  let s := endpoint (endpoint (close (close s P (handle 0)) P (handle 1)) R 7 RT) R 8 RT
  let s := give (close (give s R (handle 7) 1 P 0) R (handle 7)) R (handle 8) 1 P 1
  kills (close (give s R (handle 8) 1 P 2) R (handle 8)) 5 0

/-- The steps of the object table that a step of phase 5 makes. For the four capabilities of
`lastHolder`: the release of the first endpoint, the credit of a slot, the release of the
second endpoint and the credit of a slot, all to P. For a batch of empty slots: none, and the
batch is over. For the batch with a pending revocation: the credits for the two leaves, to the
processes whose tables held them, with the progress as it was. The same step ends the pause of
the thread of Q, which names one of the two leaves, and makes it ready; the pause of the thread
of R, which names a capability that the step does not remove, stays. -/
theorem teardownKernelForms :
    kernelBy lastHolder
        [.releaseObject ⟨3, 0, 1⟩ .endpoint .ordinary (some P) false,
          .count P .capabilitySlots 1 .credit false,
          .releaseObject ⟨3, 1, 1⟩ .endpoint .ordinary (some P) false,
          .count P .capabilitySlots 1 .credit false] (.table 4)
        (lastHolder.kill byR (handle 2) 0 false) = true ∧
      kernelBy (kills F 6 0) [] (.table 8) ((kills F 6 0).kill byR (handle 2) 0 false) = true ∧
      kernelBy holdsPending
        [.count Q .capabilitySlots 1 .credit false, .count R .capabilitySlots 1 .credit false]
        (.table 0) (holdsPending.kill byR (handle 2) 0 false) = true ∧
      pausesOf holdsPaused = [(some ⟨1, 1, 3, 1⟩, some ⟨1, 1, 3, 1⟩, .blocked),
        (some ⟨3, 1, 4, 1⟩, some ⟨3, 1, 4, 1⟩, .blocked)] ∧
      (holdsPaused.destroyStep P 0 false).map (fun (s, x) => (pausesOf s, x)) =
        .ok ([(none, none, .ready), (some ⟨3, 1, 4, 1⟩, some ⟨3, 1, 4, 1⟩, .blocked)], .again) := by
  decide +kernel

/-! ## A reply capability in phase 5 -/

/-- P has the live reply capability of a delivered call of Q in the batch that phase 5 takes
next. The entries do not reach this state: phase 2 or 3 ends the calls that a dying process
serves. It is that after the kill of P, which serves the call, with the progress written. -/
def holdsReply : State :=
  let s := give (give (endpoint F R 7 S) R (handle 7) 1 Q 3) R (handle 7) 2 P 2
  let s := receive (dispatch (call (turn s 1) byQ (handle 3) 0) 0 0) byP (handle 2) 4 0
  let s := got ((turn s 7).kill byR (handle 2) 0 false)
  { s with processes := s.processes.modify 0 ({ · with progress := some (.table 4) }) }

/-- The deletion of a live reply capability in phase 5 ends the call of Q with `PeerClosed`,
makes Q ready and withdraws the context from S, by one step of the ledger. -/
theorem replyBranch :
    (holdsReply.caps.state.entry? 0 4).map (fun e => (e.kind, e.object)) = some (.reply, QT) ∧
      (holdsReply.ipc.replyAt 1).call = .delivered ∧ (holdsReply.waits.waitAt 1).kind = .call ∧
      ledgerBy holdsReply [.finish S]
        ((holdsReply.kill byR (handle 2) 20 false).map (·.1)) = true ∧
      (holdsReply.kill byR (handle 2) 20 false).map (fun (s, _) =>
          ((s.ipc.replyAt 1).call, (s.waits.waitAt 1).kind, (s.waits.threadAt 1).results,
            (s.ipc.threadAt 1).run)) =
        .ok (.none, .none, some ⟨.six, .only .peerClosed⟩, .ready) := by
  decide +kernel

/-! ## The states of the witnesses -/

/-- The boot of the root and the creations of `F` from the state before the boot. -/
def created : State :=
  let s := got ((booted CAPS).commit byR (child 2 ⟨0, 0, 0, 16, 2⟩ 2 ⟨0, 20, 10⟩) 0)
  notification
    (got ((notification s R 4).commit byR (child 5 ⟨0, 0, 1, 16, 2⟩ 2 ⟨0, 10, 5⟩) 0)) Q 2

/-- The creations of `family S` after the boot. -/
def related : State :=
  let s1 := got ((booted CAPS).commit byR (child 2 ⟨1, 1, 1, 16, 5⟩ 3 ⟨0, 20, 10⟩) 0)
  let s2 := got (s1.commit byR (child 4 ⟨0, 0, 0, 16, 2⟩ 2 ⟨0, 10, 5⟩) 0)
  let s3 := notification (endpoint (dispatch s2 0 0) P 2 S) P 3
  let s4 := got (s3.commit byP (child 4 ⟨0, 0, 0, 8, 2⟩ 2 ⟨0, 5, 0⟩) 0)
  dispatch (give s4 P (handle 2) 3 Q 2) 7 0

/-- What `exited` has from other components before the exit of P: the endpoint of R, the
capability of Q and the staged creation of P. -/
def beforeExit : State :=
  { give (endpoint F R 7 S) R (handle 2) 3 Q 3 with staged := [true, false, false, false] }

/-- The commit of a child of C, and the creations that give `crowdOf (n + 1)` from
`crowdOf n`. -/
def join (s : State) (slot : UInt64) (shares : Objects.Limits) : State :=
  got (s.commit ⟨RT, C⟩ (child slot shares 1 ⟨0, 5, 1⟩) 0)
@[inherit_doc join] def joined (n : Nat) : State :=
  let q : ObjectRef := ⟨1, .ofNat (n + 1), 1⟩
  give (notification (join (crowdOf n) (.ofNat (5 + 2 * n)) ⟨0, 0, 1, 8, 1⟩) q 2) C (handle 2) 1
    q 3

/-- The literal states are those that the steps give. `F` is that of the boot, a first state,
and of the four creations, by the transactions of the first capabilities, so that each process
uses as many capability slots as its table has entries. `exited`, `dead` and `reaped` are
those of the steps of other components that they name, the `exit(7)` of P, the kill by R of
the process that has left Alive so, whose reason and code stay, by 15 calls, one more than
`killOk` for the endpoint that names S, with their acknowledgements, and the reap. `family S`
is that of its creations, `dying` that after the call of Q and the kill, and `full` that of
its four registrations.
`crowdOf` is that of a boot of its own and the creations of its children, one after the
other. -/
theorem fixtureReached :
    F = created ∧ State.Booted (after ((before CAPS).boot FIRST 0)) ∧
      (List.range 4).map (fun i =>
        (((F.caps.kernel.heldAt i).capabilitySlots, F.caps.state.filledIn i))) =
        [(2, 2), (3, 3), (0, 0), (7, 7)] ∧
      exited = dispatch (got ((turn beforeExit 0).exit byP 7 20 false)) 7 20 ∧
      dead = kills exited 15 20 ∧ reaped = after (dead.reap byR (handle 2) 30 false) ∧
      family S = related ∧
      dying = got ((turn (call (turn (family S) 1) byQ (handle 2) 0) 7).kill byR (handle 2) 0
        false) ∧
      full = [4, 7, 8, 9].foldl
        (fun s x => after (s.watch byR (handle 2) (handle x) 1 false)) wide ∧
      crowdOf 0 = notification
        (join (booted { CAPS with record.processes := 8 }) 2 ⟨0, 0, 0, 8, 1⟩) C 4 ∧
      ∀ n < 4, crowdOf (n + 1) = joined n := by
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  exact .new (capacities := CAPS) (first := 1) (storage := ⟨4, 8, 8, 8, 1⟩) (n := 64)
    (t := after (Objects.ObjectTable.new CAPS 1 ⟨4, 8, 8, 8, 1⟩))
    (tables := after (Capabilities.Tables.new CAPS 64))
    (l := after (BudgetLedger.Ledger.new ⟨100, 20, 50, 20, 10⟩ 1000000 0))
    (p := ⟨100, 20, 50, 20, 10⟩) (f := 1000000) (epoch := 0) (base := 0x40000000)
    (bounds := F.bounds) (a := FIRST) (now := 0)
    (record := List.replicate 48 0 ++ [128, 0, 0, 0, 64, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel : Vm.checkConfig _ _ = .ok F.config)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Krepi.Spec.Lifecycle.Witnesses
