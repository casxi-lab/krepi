module

public import Krepi.Spec.Lifecycle.Destroy
public import Krepi.Spec.Lifecycle.Acknowledge
public import Krepi.Spec.Lifecycle.Reap
public import Krepi.Spec.Lifecycle.Witnesses.Fixture

/-!
# Lifecycle: witnesses of the destruction

For `kill`, `destroy_step`, `acknowledge` and `reap` a witness of their success, those of the
first two as every step of a whole destruction, and for `destroy_step` and `acknowledge` one
for each error of theirs in the table of `Errors`. The errors of `kill` and of `reap` are in
`Krepi.Spec.Lifecycle.Witnesses.Operations`; no composer makes the refused calls here, and
the two entries give one error each, so there is no witness of an order.

An error carries no state, so each refusal below also says that the call changes nothing.
Every expected value is a literal worked out from the contract.
-/

@[expose] public section

namespace Krepi.Spec.Lifecycle.Witnesses

open Krepi.Spec.Objects (ObjectRef PoolState)
open Krepi.Spec.Capabilities (EntryRef)

/-! ## `kill` -/

/-- The kill of P, which has no object, by R from `F`, the plans of each call acknowledged
before the next one: the first call makes P dying with the progress at phase 1; the next
14 make a step each, of the phases 1 to 4, of the four batches of the 16 slots of its table,
of 6a, 6b, 6c twice, 6d and 8, and three of them give a plan, of which that of 6c brings a
second one; the last of the 14 makes P dead and ends the kill. A further call ends too and
changes nothing. The record keeps the reason Killed. -/
theorem killOk :
    F.kill byR (handle 2) 0 false = .ok
      ({ F with
          processes := F.processes.set 0
            ⟨.dying, some .killed, 0, none, [none, none, none, none], some .devices, none, none,
              none, some 1⟩
          threads := F.threads.set 0 { Ipc.ThreadSlot.fresh with run := .blocked } }, .again) ∧
      let all := run (·.kill byR (handle 2) 0 false) P (fun s => (s.recordAt 0).progress) F 15
      all.2 =
          [(some .devices, .again, []), (some (.endpoints 0), .again, []),
            (some (.bindings 0), .again, []), (some (.notifications 0), .again, []),
            (some (.table 0), .again, []), (some (.table 4), .again, []),
            (some (.table 8), .again, []), (some (.table 12), .again, []),
            (some (.asid false), .again, []), (some (.tables false), .again, [.release 2]),
            (some .frames, .again, [.reset 1]), (some .frames, .again, [.zero 1, .zero 0]),
            (some .release, .again, []), (some .children, .again, []), (none, .done, [])] ∧
        all.1.recordAt 0 =
          ⟨.dead, some .killed, 0, none, [none, none, none, none], none, none, none, none,
            some 1⟩ ∧
        all.1.kill byR (handle 2) 0 false = .ok (all.1, .done) := by
  decide +kernel

/-! ## A process with a child -/

/-- The child of P in `family`, in process slot 2, and its thread, in thread slot 2. -/
def X : ObjectRef := ⟨1, 2, 1⟩
@[inherit_doc X] def XT : ObjectRef := ⟨2, 2, 1⟩

/-- R has the children P and Q, in R[2], R[3] and in R[4], R[5]. P has 3 private pages; the
endpoint E in P[2], with the bound thread `bound`; a notification in P[3]; and a child X, in
P[4] and P[5], with 2 private pages. Q has a capability to E with SEND and RECEIVE, `2@1`. R
is the current thread, and every other one is ready. -/
def family (bound : ObjectRef) : State :=
  let threads : PoolState :=
    ⟨[slotOf R, slotOf R, slotOf P, freeSlot, freeSlot, freeSlot, freeSlot, kernelSlot], ⟨4, 4, 0⟩⟩
  { F with
    caps.kernel.table.pools.process :=
      ⟨[slotOf R (quota ⟨1, 1, 0⟩ ⟨1, 1, 0⟩ ⟨1, 1, 0⟩ ⟨16, 6, 0⟩ ⟨8, 0, 0⟩ ⟨3, 3, 0⟩),
        slotOf R (quota ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ ⟨16, 3, 0⟩ ⟨16, 0, 0⟩ ⟨2, 2, 0⟩),
        slotOf P (quota ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ ⟨16, 2, 0⟩ ⟨8, 0, 0⟩ ⟨2, 2, 0⟩),
        kernelSlot (quota ⟨2, 2, 0⟩ ⟨7, 0, 0⟩ ⟨7, 0, 0⟩ ⟨16, 6, 0⟩ ⟨96, 0, 0⟩ ⟨57, 3, 0⟩)],
        ⟨0, 4, 0⟩⟩
    caps.kernel.table.pools.thread := threads
    caps.kernel.table.pools.endpoint := pool8 [slotOf P] 1
    caps.kernel.table.pools.notification := pool8 [slotOf P] 1
    caps.kernel.audit := ⟨⟨4, 0⟩, ⟨4, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩
    caps.kernel.held := [⟨6, 0, 3⟩, ⟨3, 0, 2⟩, ⟨2, 0, 2⟩, ⟨6, 0, 3⟩]
    caps.tables :=
      [table16 [copy .process P 2, copy .thread S 3, cap .endpoint E ⟨1, 1, 2, 1⟩,
          cap .notification N, cap .process X ⟨2, 1, 0, 1⟩, cap .thread XT ⟨2, 1, 1, 1⟩],
        table16 [copy .process Q 4, copy .thread QT 5,
          { cap .endpoint E with rights := 3, path := [⟨0, 1, 2, 1⟩] }],
        table16 [{ cap .process X with path := [⟨0, 1, 4, 1⟩] },
          { cap .thread XT with path := [⟨0, 1, 5, 1⟩] }],
        table16 [cap .process R, cap .thread RT, cap .process P ⟨0, 1, 0, 1⟩,
          cap .thread S ⟨0, 1, 1, 1⟩, cap .process Q ⟨1, 1, 0, 1⟩, cap .thread QT ⟨1, 1, 1, 1⟩]]
    caps.counts :=
      ⟨[2, 2, 2, 1], [2, 2, 2, 0, 0, 0, 0, 1], [2, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0],
        [0], [0]⟩
    ledger.state.records :=
      [interactive 15 10, interactive 10 5, interactive 5 0, .cleared, .cleared, .cleared,
        .cleared, ⟨.control, .control, ⟨20, 20, 5⟩, 0, 0, 0, none, .control, 0⟩]
    ledger.state.table.pools.thread := threads
    ledger.creator := [some 7, some 7, some 0, none, none, none, none, none]
    processes :=
      [⟨.alive, none, 0, none, noWatches, none, some 2, some 2, none, some 1⟩,
        { Record.new with previousSibling := some 0 }, .new,
        { Record.new with firstChild := some 0, lastChild := some 1 }]
    homes := [some P, some Q, some X, none, none, none, none, some R]
    endpoints := F.endpoints.set 0 ⟨bound, none, none, none⟩
    threads := F.threads.set 2 { Ipc.ThreadSlot.fresh with run := .ready }
    waiting := F.waiting.set 2 { Waits.ThreadSlot.fresh with context := CHILD }
    pool := ⟨0x40000000, 8, [7],
      [[⟨2, .loaded⟩, ⟨1, .loaded⟩, ⟨0, .loaded⟩], [⟨4, .loaded⟩, ⟨3, .loaded⟩],
        [⟨6, .loaded⟩, ⟨5, .loaded⟩], []]⟩
    spaces := [space 0, space 0, space 0, space 3]
    asids := [⟨true, 1⟩, ⟨true, 1⟩, ⟨true, 1⟩, ⟨true, 1⟩]
    addressSpaces := [some ⟨2, 1⟩, some ⟨3, 1⟩, some ⟨4, 1⟩, some ⟨1, 1⟩] }

/-- `family` with its endpoint bound to S and a call of Q in its queue, and with P dying by a
kill of R, the progress at phase 1. -/
def dying : State :=
  let s := family S
  { s with
    processes := s.processes.set 0
      ⟨.dying, some .killed, 0, none, noWatches, some .devices, some 2, some 2, none, some 1⟩
    endpoints := s.endpoints.set 0 ⟨S, some 1, some 1, none⟩
    threads := (s.threads.set 0 .fresh).set 1
      { reply := { Ipc.ReplyRecord.fresh with call := .queued, words := ⟨1, 2⟩ }
        wait := ⟨.call, E, [⟨1, 1, 2, 1⟩], 1, 0, none, none, none⟩, run := .blocked
        results := none }
    waiting := s.waiting.set 1
      { Waits.ThreadSlot.fresh with
        context := CHILD
        wait := ⟨.call, some E, [⟨1, 1, 2, 1⟩], 1, 0, .six, none, .none, .none, .none⟩ } }

/-- `dying` at the end of its phase 6, at which the progress of P is phase 7: it has no object,
capability, frame or address space left, and its child X is alive; the call of Q has ended
with `PeerClosed`. -/
def descended : State :=
  let s := dying
  { s with
    caps.kernel.table.pools.process.slots := s.table.pools.process.slots.set 0
      (slotOf R (quota ⟨1, 1, 0⟩ ⟨1, 0, 0⟩ ⟨1, 0, 0⟩ ⟨16, 0, 0⟩ ⟨8, 0, 0⟩ ⟨3, 0, 0⟩))
    caps.kernel.table.pools.endpoint := pool8 [freeSlot 2] 0
    caps.kernel.table.pools.notification := pool8 [freeSlot 2] 0
    caps.kernel.audit := ⟨⟨4, 0⟩, ⟨4, 0⟩, ⟨1, 1⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩
    caps.kernel.held := [⟨0, 0, 0⟩, ⟨3, 0, 2⟩, ⟨2, 0, 2⟩, ⟨6, 0, 3⟩]
    caps.tables := (s.caps.tables.set 0 (table16 (List.replicate 6 CLOSED))).set 3
      (table16 [cap .process R, cap .thread RT, cap .process P, cap .thread S,
        cap .process Q ⟨1, 1, 0, 1⟩, cap .thread QT ⟨1, 1, 1, 1⟩])
    caps.counts :=
      ⟨[1, 2, 1, 1], [1, 2, 1, 0, 0, 0, 0, 1], List.replicate 8 0, List.replicate 8 0, [0], [0]⟩
    processes := s.processes.set 0
      ⟨.dying, some .killed, 0, none, noWatches, some .children, some 2, some 2, none, some 1⟩
    endpoints := F.endpoints
    threads := s.threads.set 1
      { Ipc.ThreadSlot.fresh with
        wait := ⟨.none, E, [⟨1, 1, 2, 1⟩], 1, 0, none, none, none⟩, run := .ready
        results := some (.status .peerClosed) }
    waiting := s.waiting.set 1
      { Waits.ThreadSlot.fresh with
        context := CHILD
        wait := ⟨.none, some E, [⟨1, 1, 2, 1⟩], 1, 0, .six, none, .none, .none, .none⟩
        results := some ⟨.six, .only .peerClosed⟩ }
    pool := { s.pool with
      stack := [0, 1, 2, 7], chains := s.pool.chains.set 0 [] }
    spaces := [⟨⟨[], [], none⟩, [], 1, true, 0, 0⟩, space 0, space 0, space 3]
    asids := [⟨true, 1⟩, ⟨false, 1⟩, ⟨true, 1⟩, ⟨true, 1⟩]
    addressSpaces := [none, some ⟨3, 1⟩, some ⟨4, 1⟩, some ⟨1, 1⟩] }

/-! ## `destroy_step` -/

/-- The destruction of P with an endpoint that holds a queued call, a notification, 3 frames
and a ready child X with 2 frames, by 33 steps, each with the progress of P and of X after
it, its result and the plans that it gives. P takes 16 to the end of its phase 6: the first
ends phase 1 and changes nothing else; the endpoint takes one for the call and one for its
release, and one more finds the end of the pool; phase 3 takes one; the notification one, and
one finds the end; the table four; and 6a, 6b, 6c, 6c and 6d one each. Then X is killed, by
one step, and takes 14 of its own, P reaps it, and the last step finds the chain of P empty.
The 9 plans are the release, the reset and the 3 zeros of P, and the release, the reset and
the 2 zeros of X. The first 16 steps give the literal `descended`, in which the call of Q has
ended with `PeerClosed` and Q is ready; the other 17 are made from it. -/
theorem destroyStepOk :
    dying.destroyStep P 0 false = .ok
      ({ dying with
          processes := dying.processes.set 0
            ⟨.dying, some .killed, 0, none, [none, none, none, none], some (.endpoints 0), some 2,
              some 2, none, some 1⟩ }, .again) ∧
    let read := fun (s : State) => ((s.recordAt 0).progress, (s.recordAt 2).progress)
    let first := run (·.destroyStep P 0 false) P read dying 16
    let second := run (·.destroyStep P 0 false) P read descended 17
    first.2 =
        [((some (.endpoints 0), none), .again, []), ((some (.endpoints 0), none), .again, []),
          ((some (.endpoints 1), none), .again, []), ((some (.bindings 0), none), .again, []),
          ((some (.notifications 0), none), .again, []),
          ((some (.notifications 1), none), .again, []), ((some (.table 0), none), .again, []),
          ((some (.table 4), none), .again, []), ((some (.table 8), none), .again, []),
          ((some (.table 12), none), .again, []), ((some (.asid false), none), .again, []),
          ((some (.tables false), none), .again, [.release 2]),
          ((some .frames, none), .again, [.reset 1]),
          ((some .frames, none), .again, [.zero 2, .zero 1, .zero 0]),
          ((some .release, none), .again, []), ((some .children, none), .again, [])] ∧
      first.1 = descended ∧
      second.2 =
        [((some .children, some .devices), .again, []),
          ((some .children, some (.endpoints 0)), .again, []),
          ((some .children, some (.bindings 0)), .again, []),
          ((some .children, some (.notifications 0)), .again, []),
          ((some .children, some (.table 0)), .again, []),
          ((some .children, some (.table 4)), .again, []),
          ((some .children, some (.table 8)), .again, []),
          ((some .children, some (.table 12)), .again, []),
          ((some .children, some (.asid false)), .again, []),
          ((some .children, some (.tables false)), .again, [.release 4]),
          ((some .children, some .frames), .again, [.reset 1]),
          ((some .children, some .frames), .again, [.zero 6, .zero 5]),
          ((some .children, some .release), .again, []),
          ((some .children, some .children), .again, []), ((some .children, none), .again, []),
          ((some .children, none), .again, []), ((none, none), .done, [])] ∧
      second.1.recordAt 0 =
        ⟨.dead, some .killed, 0, none, [none, none, none, none], none, none, none, none, some 1⟩ ∧
      second.1.homeAt 2 = none ∧ second.1.pool.stack.length = 6 := by
  decide +kernel

/-! ## `acknowledge` -/

/-- The private pages that P uses, by its quota record. -/
def loadedOf (s : State) : Option UInt64 :=
  (s.table.slot? .process 0).map fun x => (x.record.get .loadedPages).ordinary

/-- P of `F` killed until the plan of a step is in flight: of 6a, of 6b and of 6c, the last
with the first of its two zeros. -/
def inFlight (n : Nat) : State := got ((kills F n 0).kill byR (handle 2) 0 false)

/-- The release plan of 6a ends its step, with the progress at 6b and no other change; so does
the reset plan of 6b, with the progress at 6c; and the first zero plan of 6c gives the
second, for the other frame, whose acknowledgement ends the step, with the progress still at
6c. The usage of private pages of P falls from 2 by 1 with each of these two. -/
theorem acknowledgeOk :
    (inFlight 9).acknowledge P = .ok
      ({ inFlight 9 with
          processes := F.processes.set 0
            ⟨.dying, some .killed, 0, none, [none, none, none, none], some (.tables false), none,
              none, none, some 1⟩ }, .again) ∧
    let read := fun (r : Except Error (State × Step)) => r.map fun (s, x) =>
      ((s.recordAt 0).progress, x, loadedOf s)
    ((inFlight 9).recordAt 0).progress = some (.asid true) ∧
      loadedOf (inFlight 9) = some 2 ∧
      ((inFlight 10).recordAt 0).progress = some (.tables true) ∧
      read ((inFlight 10).acknowledge P) = .ok (some .frames, .again, some 2) ∧
      loadedOf (inFlight 11) = some 2 ∧
      read ((inFlight 11).acknowledge P) = .ok (some .frames, .plan (.zero 0), some 1) ∧
      read ((got ((inFlight 11).acknowledge P)).acknowledge P) =
        .ok (some .frames, .again, some 0) := by
  decide +kernel

/-! ## A revocation in phase 5 -/

/-- P in phase 5, with a pending revocation of its capability to itself, of which Q and R hold
a copy each, in Q[3] and in R[7]. -/
def holdsPending : State :=
  let s := give (give F P (handle 0) 1 Q 3) P (handle 0) 1 R 7
  kills (revoke s P (handle 0)) 5 0

/-- The state with the thread of slot `t` paused by the entry `e`, in both wait records, and
not ready. -/
def paused (s : State) (t : Nat) (e : EntryRef) : State :=
  let s' := s.afterWaits (s.waits.modifyWait t ({ · with pause := some e })) t
  { s' with threads := s'.threads.modify t ({ · with run := .blocked }) }

/-- `holdsPending` with no thread running and those of Q and R paused, each in a wait that a
revocation has ended: that of Q by the copy in Q[3], and that of R by its capability to N,
which is not in the subtree of the pending revocation. -/
def holdsPaused : State :=
  paused (paused { holdsPending with dispatch := none } 1 ⟨1, 1, 3, 1⟩) 7 ⟨3, 1, 4, 1⟩

/-- The pauses of the threads of Q and of R in the two wait records, and whether each thread is
ready. -/
def pausesOf (s : State) : List (Option EntryRef × Option EntryRef × Ipc.RunState) :=
  [1, 7].map fun t => ((s.waits.waitAt t).pause, (s.ipc.waitAt t).pause, (s.ipc.threadAt t).run)

/-! ## `reap` -/

/-- R reaps P at the time 30: the state `reaped`, of which this lists what the reap writes. The
process slot 0 and the thread slot 0 are free at the generation 2; R has the limits of P
beside its own, one child less, and the three holdings of S; the chain holds Q alone; and
the fields of the two slots are those of slots without an object: the record, the staged
creation, the process of the thread, its records, its saved context and the VM fields. The
endpoint still names S as its bound thread, and the capabilities of R and of Q to P stay
where they are and give `StaleReference`. -/
theorem reapOk :
    dead.staged = [true, false, false, false] ∧
      dead.reap byR (handle 2) 30 false = .ok reaped ∧
      reaped.table.pools.process.slots =
        [⟨.free, 2, .zero⟩, slotOf R (quotaQ 4), ⟨.free, 1, .zero⟩,
          kernelSlot (quota ⟨3, 1, 0⟩ ⟨8, 1, 0⟩ ⟨7, 1, 0⟩ ⟨16, 8, 0⟩ ⟨112, 0, 0⟩ ⟨62, 3, 0⟩)] ∧
      (reaped.table.slot? .thread 0) = some ⟨.free, 2, .zero⟩ ∧
      ((dead.ledger.state.recordAt 7).holdings, (dead.ledger.state.recordAt 0).holdings,
          (reaped.ledger.state.recordAt 7).holdings) =
        (⟨20, 20, 5⟩, ⟨0, 20, 10⟩, ⟨20, 40, 15⟩) ∧
      reaped.processes = [.cleared, .new, .cleared,
        ⟨.alive, none, 0, none, [none, none, none, none], none, some 1, some 1, none, none⟩] ∧
      reaped.staged = [false, false, false, false] ∧ reaped.homes.head? = some none ∧
      reaped.waiting.head? = some .fresh ∧ reaped.threads.head? = some .fresh ∧
      reaped.spaces.head? = some .empty ∧
      reaped.endpoints.head? = some ⟨S, none, none, none⟩ ∧
      reaped.lookup R (handle 2) .kill = .error .staleReference ∧
      reaped.lookup Q (handle 3) .kill = .error .staleReference := by
  decide +kernel

/-! ## Another process in the slot of P -/

/-- After the reap of P, R has created another child, with its capability in R[10]; its
process and its thread are in the slots of P and of S. It is killed by `n + 1` calls at the
time 31, each with its plans acknowledged but the last. -/
def replaced (n : Nat) : State :=
  let s := got (reaped.commit byR (child 10 ⟨0, 0, 0, 4, 1⟩ 1 ⟨0, 1, 0⟩) 30)
  let kill := fun (s : State) => s.kill byR (handle 10) 31 false
  got (kill (run kill ⟨1, 0, 2⟩ (fun _ => ()) s n).1)

/-- Its reference, the owner of its slot, and its state with its progress. -/
def occupant (s : State) :
    ObjectRef × Option Objects.Owner × ProcessState × Option Progress :=
  (s.processRef 0, s.ownerAt .process 0, (s.recordAt 0).state, (s.recordAt 0).progress)

/-! ## The errors -/

/-- A reference of a thread, and one of an old generation of that slot, which breaks the rule
of the pool and that of the generation. -/
theorem destroyStepWrongPool :
    exited.destroyStep S 20 false = .error .wrongPool ∧
      reaped.destroyStep S 30 false = .error .wrongPool := by
  decide +kernel

/-- P, which has been reaped: its slot is free; and it holds a dying process at the next
generation, which the reference of P does not name. -/
theorem destroyStepStaleReference :
    reaped.destroyStep P 30 false = .error .staleReference ∧
      occupant (replaced 0) = (⟨1, 0, 2⟩, some (.process R), .dying, some .devices) ∧
      (replaced 0).destroyStep P 31 false = .error .staleReference := by
  decide +kernel

/-- P alive and dead, and the root; and P while the plan of 6a, of 6b and of 6c is in
flight. -/
theorem destroyStepInvalidState :
    F.destroyStep P 0 false = .error .invalidState ∧
      dead.destroyStep P 20 false = .error .invalidState ∧
      F.destroyStep R 0 false = .error .invalidState ∧
      (inFlight 9).destroyStep P 0 false = .error .invalidState ∧
      (inFlight 10).destroyStep P 0 false = .error .invalidState ∧
      (inFlight 11).destroyStep P 0 false = .error .invalidState := by
  decide +kernel

/-- The two references of `destroyStepWrongPool`. -/
theorem acknowledgeWrongPool :
    exited.acknowledge S = .error .wrongPool ∧ reaped.acknowledge S = .error .wrongPool := by
  decide +kernel

/-- P, which has been reaped: its slot is free; it holds a dying process at the next
generation; and the plan of 6a of that process is in flight. -/
theorem acknowledgeStaleReference :
    reaped.acknowledge P = .error .staleReference ∧
      occupant (replaced 0) = (⟨1, 0, 2⟩, some (.process R), .dying, some .devices) ∧
      (replaced 0).acknowledge P = .error .staleReference ∧
      occupant (replaced 9) = (⟨1, 0, 2⟩, some (.process R), .dying, some (.asid true)) ∧
      (replaced 9).acknowledge P = .error .staleReference := by
  decide +kernel

/-- P dying in phase 2, with no plan in flight, and after the acknowledgement of the last
zero plan of 6c; and P alive and dead. -/
theorem acknowledgeInvalidState :
    ((kills F 2 0).recordAt 0).progress = some (.endpoints 0) ∧
      (kills F 2 0).acknowledge P = .error .invalidState ∧
      (kills F 12 0).acknowledge P = .error .invalidState ∧
      F.acknowledge P = .error .invalidState ∧ dead.acknowledge P = .error .invalidState := by
  decide +kernel

end Krepi.Spec.Lifecycle.Witnesses
