module

public import Krepi.Spec.Ipc.Composed
public import Krepi.Spec.Capabilities.Teardown

/-!
# IPC: the builder of the specification tests

The inputs of the specification tests and of the replay of the frozen vectors
of the `ipc` component, built as the contract's `Legacy test vectors` section
writes them (`docs/domains/ipc-waits/ipc/contract.md`, Notation and
Fixtures). A fixture of `n` threads is the object table of a record with
`n + 1` process and thread slots, the endpoint slots and the capability
slots that it names, one notification, one device grant and one VM region,
no reserve, one table pool of 1 page and one CPU, built with the first pool
number 1, so that the pools have the numbers 1 to 6 in the order of `Pool`;
the ledger `period=100 caps=20/50/20 margin=10 epoch=0` of the composed
witnesses; the root's thread in thread slot 0, booted at 0; and the threads
of thread slots 1 to `n`, each the thread of the process of the process
slot of the same number, which the root creates at 0, interactive with the
amounts 0/4/0 and the ceiling interactive. The process slots are allocations
of the kernel domain, the capability tables those of `Tables::new`, and the
state that of `State.init`: every endpoint slot cleared and every thread
slot fresh, no thread running. The object table of the composed layer of the
budget ledger is the one that holds the threads, and the object table of
the capabilities state is that table with the process slots occupied, so
the two agree on the thread pool.

The steps of a case that are not entries of this component are writes of
the other components, as the composers make them: `addEndpoint`, the
creation of an endpoint owned by a process in the lowest free endpoint slot,
with `init_endpoint` of its bound thread; `releaseEndpoint`, the release of
the slot of an endpoint after its drain; `install`, `derive`, `send`, `move`
and `revokeAll`, entries of the capabilities component, a send and a move
being a reservation and its commit and `revokeAll` the calls of `revoke`
until completion; `reap`, the teardown of the table of a process, the reap
of its thread by the composed layer of the budget ledger, the release of its
thread slot and process slot and a fresh thread slot of this component;
`respawn`, a new process and its thread in the slots of a reaped one, at
their next generations; and `runAt`, the scheduler's choice of the thread
that runs, which is not an entry of this component. An entry of this
component by a thread first makes that thread the current one, as the
dispatch of its system call finds it. The value `served` of a call or a
receive is whether the bound thread of the endpoint lives, as the composer
passes it, unless a case passes it: a call made between the steps of the
destruction of the owner of an endpoint, which is not alive from the start
of its destruction, is passed the endpoint as not served.
-/

@[expose] public section

namespace Krepi.SpecTests.Ipc

open Krepi.Spec
open Krepi.Spec.Objects (ObjectRef ObjectTable Record Capacities Storage Pool)
open Krepi.Spec.Ipc
open Krepi.Spec.Capabilities (TransferMode RevokeResult TeardownResult)

/-! ## Fixtures -/

/-- The amounts of every created thread: 4 of the interactive class. -/
def AMOUNTS : BudgetLedger.PerClass UInt64 := ⟨0, 4, 0⟩

/-- The object part of the record of a fixture of `n` threads beside the
root's, with `endpoints` endpoint slots and `slots` capability slots. -/
def recordOf (n endpoints slots : Nat) : Record :=
  ⟨UInt32.ofNat (n + 1), UInt32.ofNat (n + 1), UInt32.ofNat endpoints, 1, 1, UInt32.ofNat slots,
    1, 0, 0, 0, 0, 0⟩

/-- The capacities of a record: one table pool of 1 page and one CPU. -/
def capsOf (r : Record) : Capacities := ⟨r, 1, 1⟩

/-- The storage that the boot carves for a record. -/
def storageOf (r : Record) : Storage :=
  ⟨r.processes.toNat, r.threads.toNat, r.endpoints.toNat, 1, 1⟩

/-- The root's thread, in thread slot 0. -/
def ROOT : ObjectRef := ⟨2, 0, 1⟩

/-- A transition of the composed layer of the budget ledger, its error
carried; one that is not enabled gives `NoCreator`. -/
def ledgerStep (c : BudgetLedger.Composed) (a : BudgetLedger.Action) :
    Except IpcError BudgetLedger.Composed :=
  match c.apply a with
  | some (.ok c') => .ok c'
  | some (.error e) => .error (.ledger e)
  | none => .error (.ledger .noCreator)

/-- The creation by the root of the thread of thread slot `i` for the
process of process slot `i` at the generation `g`. -/
def spawnAction (i : Nat) (g : UInt64) : BudgetLedger.Action :=
  .spawn ROOT (UInt32.ofNat i) (.process ⟨1, UInt32.ofNat i, g⟩) .interactive AMOUNTS .interactive 0

/-- The table with slot `i` of pool `p` occupied for the kernel domain, or
an error. -/
def occupy (t : ObjectTable) (p : Pool) (i : Nat) (o : Objects.Owner := .kernel) :
    Except IpcError (ObjectTable × ObjectRef) :=
  match t.slot? p i with
  | some sl =>
    match t.occupyCopy p i o sl (t.counts p) with
    | .ok (sl', c', r) => .ok ((t.setSlot p i sl').setCounts p c', r)
    | .error e => .error (.object e)
  | none => .error (.object .invalidState)

/-- The table with the object `r` of pool `p` released, or an error. -/
def release (t : ObjectTable) (p : Pool) (r : ObjectRef) : Except IpcError ObjectTable :=
  match t.slot? p r.slot.toNat with
  | some sl =>
    match Objects.ObjectTable.releaseCopy p r sl (t.counts p) with
    | .ok (sl', c') => .ok ((t.setSlot p r.slot.toNat sl').setCounts p c')
    | .error e => .error (.object e)
  | none => .error .staleReference

/-- The fixture of `n` threads with `endpoints` endpoint slots and `slots`
capability slots, or an error of its construction. -/
def build (n endpoints slots : Nat) : Except IpcError State := do
  let r := recordOf n endpoints slots
  let t ← (ObjectTable.new (capsOf r) 1 (storageOf r)).mapError .object
  let l ← (List.range n).foldlM (fun c i => ledgerStep c (spawnAction (i + 1) 1))
    (← ledgerStep (BudgetLedger.Composed.init t ComposedWitnesses.ledger0) (.bootRoot 0 0))
  let objects ← (List.range n).foldlM (fun t i => (occupy t .process (i + 1)).map (·.1))
    l.state.table
  let tables ← (Capabilities.Tables.new (capsOf r) ((n + 1) * slots)).mapError .capability
  pure (State.init ⟨objects, tables, Capabilities.zeroCounts objects⟩ l)

/-- The fixture, or the default state if its construction failed. -/
def fixture (n endpoints slots : Nat) : State := (build n endpoints slots).toOption.getD default

/-! ## Threads, processes and handles -/

/-- The reference of the process of process slot `i`, at the generation of
its slot. -/
def processRef (s : State) (i : Nat) : ObjectRef :=
  ⟨s.table.number .process, UInt32.ofNat i,
    ((s.table.slot? .process i).map (·.generation)).getD 0⟩

/-- The thread of thread slot `i` with its process, in the process slot of
the same number. -/
def party (s : State) (i : Nat) : Party := ⟨s.threadRef i, processRef s i⟩

/-- The handle `<slot>@<generation>`. -/
def h (i g : Nat) : UInt64 := Capabilities.Handle.make i g

/-- Whether the endpoint of endpoint slot `i` is served: its bound thread
lives, as the composer passes it. -/
def served (s : State) (i : Nat) : Bool := s.liveThread (s.endpointAt i).bound

/-- The state with thread slot `i` the current thread from the time `now`,
unless it is already. -/
def runAt (s : State) (i : Nat) (now : UInt64) : State :=
  if s.dispatch.any (·.thread == i) then s else ComposedWitnesses.run s i now

/-! ## Writes of the other components -/

/-- The creation of an endpoint owned by the process of process slot
`owner` in the lowest free endpoint slot, and `init_endpoint` with the
thread of thread slot `bound`: the state and the reference of the
endpoint. -/
def addEndpoint (s : State) (owner bound : Nat) : Except IpcError (State × ObjectRef) := do
  let t := s.caps.objects
  let some i := t.lowestFree .endpoint 0 (t.capacity .endpoint)
    | throw (.object .poolExhausted)
  let (t', r) ← occupy t .endpoint i (.process (processRef s owner))
  let s' ← { s with caps := { s.caps with objects := t' } }.initEndpoint r (s.threadRef bound)
  pure (s', r)

/-- The release of the endpoint `r`, as the destruction of its owner
releases it after its drain; its count cleared. -/
def releaseEndpoint (s : State) (r : ObjectRef) : Except IpcError State := do
  let t ← release s.caps.objects .endpoint r
  pure { s with caps := { s.caps with objects := t }.setCount .endpoint r.slot.toNat 0 }

/-- `Tables::install` of the object `r` of the kind `k` with the rights
`rights` into slot `slot` of the table of the process of process slot `p`:
the state and the handle. -/
def install (s : State) (p slot : Nat) (k : Objects.Kind) (r : ObjectRef) (rights : Nat) :
    Except IpcError (State × UInt64) := do
  let (c, hd) ← (s.caps.install (processRef s p) (UInt64.ofNat slot) k r
    (UInt64.ofNat rights) 0).mapError .capability
  pure ({ s with caps := c }, hd)

/-- `Tables::derive` by the process of process slot `p` from the handle
`src` with the rights `rights` into slot `slot`, with the badge `badge`:
the state and the handle. -/
def derive (s : State) (p : Nat) (src rights slot badge : UInt64) :
    Except IpcError (State × UInt64) := do
  let (c, hd) ← (s.caps.derive (processRef s p) src rights slot badge).mapError .capability
  pure ({ s with caps := c }, hd)

/-- The calls of `Tables::revoke` of `src` by the process of process slot
`p` until one reports completion, at most `n`. -/
def revokeAll (s : State) (p : Nat) (src : UInt64) : Nat → Except IpcError State
  | 0 => .ok s
  | n + 1 => do
    let (c, v) ← (s.caps.revoke (processRef s p) src).mapError .capability
    let s' := { s with caps := c }
    if v == .complete then pure s' else revokeAll s' p src n

/-- A send of `src` by the process of process slot `p` with `rights` into
slot `slot` of the table of the process of process slot `q`: a reservation
of a copy and its commit; the state and the receiver's handle. -/
def send (s : State) (p : Nat) (src rights : UInt64) (q slot : Nat) :
    Except IpcError (State × UInt64) := do
  let (c, r) ← (s.caps.reserve (processRef s p) src rights .copy (processRef s q)
    (UInt64.ofNat slot)).mapError .capability
  let (c, hd) ← (c.commit r).mapError .capability
  pure ({ s with caps := c }, hd)

/-- A move of `src` by the process of process slot `p` into slot `slot` of
the table of the process of process slot `q`, with `rights`: a reservation
of a move and its commit; the state and the receiver's handle. -/
def move (s : State) (p : Nat) (src rights : UInt64) (q slot : Nat) :
    Except IpcError (State × UInt64) := do
  let (c, r) ← (s.caps.reserve (processRef s p) src rights .move (processRef s q)
    (UInt64.ofNat slot)).mapError .capability
  let (c, hd) ← (c.commit r).mapError .capability
  pure ({ s with caps := c }, hd)

/-- The steps of the teardown of the table of the process of process slot
`p` from the progress `next` until completion, at most `n`. -/
def teardownFrom (s : State) (p : Nat) (next : UInt64) : Nat → Except IpcError State
  | 0 => .ok s
  | n + 1 => do
    match ← (s.caps.teardownStep (processRef s p) next).mapError .capability with
    | (c, .complete) => pure { s with caps := c }
    | (c, .next m) => teardownFrom { s with caps := c } p m n

/-- The bound of the calls of a revocation or a teardown: every entry of every
table and two more for each slot. -/
def fuel (s : State) : Nat := s.caps.tables.length * s.caps.slots + 2 * s.caps.slots + 2

/-- The reap of the process of process slot `i` and its thread at the time
`now`: the teardown of its table; the reap of its thread by the composed
layer of the budget ledger, which releases its thread slot of that layer's
table; the release of the same thread slot and of its process slot in the
object table of the capabilities state; and a fresh thread slot of this
component, its reply record cleared. -/
def reap (s : State) (i : Nat) (now : UInt64) : Except IpcError State := do
  let s1 ← teardownFrom s i 0 (fuel s)
  let r := s1.threadRef i
  let l ← ledgerStep s1.ledger (.reap r now)
  let t ← release s1.caps.objects .thread r
  let t ← release t .process (processRef s1 i)
  let s2 := { s1 with caps := { s1.caps with objects := t }, ledger := l }
  pure (s2.modifyThread i fun _ => .fresh)

/-- A new process and its thread in process slot and thread slot `i`, at
their generations, which a reap left: the occupation of the process slot and
the creation of the thread by the root. -/
def respawn (s : State) (i : Nat) : Except IpcError State := do
  let (t, p) ← occupy s.caps.objects .process i
  let l ← ledgerStep s.ledger (spawnAction i p.generation)
  let (t, _) ← occupy t .thread i (.process p)
  pure { s with caps := { s.caps with objects := t }, ledger := l }

/-- The state with the reply generation of thread slot `i` set to `g`, as a
test sets it. -/
def setReplyGeneration (s : State) (i : Nat) (g : UInt64) : State :=
  s.modifyReply i fun x => { x with generation := g }

/-! ## Entries by a thread -/

/-- The lowest empty slot of the table of the process of process slot `p`
from slot `lo`. -/
def emptySlot (s : State) (p lo : Nat) : Nat :=
  ((List.range' lo (s.caps.slots - lo)).find? fun i =>
    (s.caps.view (processRef s p) i).state == .empty).getD s.caps.slots

/-- A send capability with the badge `badge`, derived by the process of
process slot `p` from its `0@1` with SEND into its lowest empty slot from
slot 5: the state and the handle. -/
def mint (s : State) (p : Nat) (badge : UInt64) : Except IpcError (State × UInt64) :=
  derive s p (h 0 1) 1 (UInt64.ofNat (emptySlot s p 5)) badge

/-- `call` by the thread of thread slot `i` through `hd` at `now`, with the
transfer `t`, which first makes it the current thread; `served` as `sv`
gives it, or else from the endpoint that its lookup names. -/
def callBy (s : State) (i : Nat) (hd : UInt64) (w : Words) (deadline now : UInt64)
    (t : Option TransferArg := none) (sv : Option Bool := none) :
    Except IpcError (State × CallReturn) :=
  let s1 := runAt s i now
  let p := party s1 i
  let sv := sv.getD <| match s1.caps.lookupFor p.process hd .call with
    | .ok f => served s1 f.object.slot.toNat
    | .error _ => true
  s1.call p hd w deadline t sv now

/-- `receive` by the thread of thread slot `i` through `hd` into the slots
`rs` and `ts` at `now`, which first makes it the current thread; `served`
from the endpoint that its lookup names. -/
def receiveBy (s : State) (i : Nat) (hd deadline rs ts now : UInt64) :
    Except IpcError (State × ReceiveReturn) :=
  let s1 := runAt s i now
  let p := party s1 i
  let sv := match s1.caps.lookupFor p.process hd .receive with
    | .ok f => served s1 f.object.slot.toNat
    | .error _ => true
  s1.receive p hd deadline rs ts sv now

/-- `reply` by the thread of thread slot `i` through `hd` at `now`, which
first makes it the current thread. -/
def replyBy (s : State) (i : Nat) (hd : UInt64) (w : Words) (now : UInt64) :
    Except IpcError (State × Results) :=
  let s1 := runAt s i now
  s1.reply (party s1 i) hd w now

/-- The steps of `drain_step` of the endpoint `ep` at `now` until it gives
`drained`, at most `n`: the state and the bound thread. -/
def drainAll (s : State) (ep : ObjectRef) (now : UInt64) :
    Nat → Except IpcError (State × ObjectRef)
  | 0 => .ok (s, (s.endpointAt ep.slot.toNat).bound)
  | n + 1 => do
    match ← s.drainStep ep now with
    | (s', .more) => drainAll s' ep now n
    | (s', .drained b) => pure (s', b)

/-! ## Fixtures of the tests -/

/-- The fixture of `src/ipc/tests/`: the threads A, B, S, D and O in thread
and process slots 1 to 5, with tables of 12 slots; O's endpoint E in
endpoint slot 0 with S's thread bound; `0@1` of A, B and D a capability to E
with SEND and GRANT and `0@1` of S one with RECEIVE. -/
def ipcFixture : Except IpcError State := do
  let (s, e) ← addEndpoint (← build 5 3 12) 5 3
  let s ← [1, 2, 4].foldlM (fun s i => (install s i 0 .endpoint e 5).map (·.1)) s
  pure (← install s 3 0 .endpoint e 2).1

/-- The link `j` of a chain of calls: the endpoint of the process of slot
`j + 1` with its thread bound, with RECEIVE in slot 0 of its table and SEND
and GRANT in slot 1 of the table of the process of slot `j`. -/
def link (s : State) (j : Nat) : Except IpcError State := do
  let (s, e) ← addEndpoint s (j + 1) (j + 1)
  let (s, _) ← install s (j + 1) 0 .endpoint e 2
  pure (← install s j 1 .endpoint e 5).1

/-- The chain of `k` nested delivered calls of the threads of slots 1 to
`k + 1`: for each `j` from 1 to `k`, its link, the receive of the thread of
slot `j + 1` at `2j`, which blocks, and the call of the thread of slot `j`
at `2j + 1`, which it delivers, lending the context of the thread of slot 1
on at the depth `j`. -/
def lendChain (s : State) (k : Nat) : Except IpcError State :=
  (List.range k).foldlM (fun s j => do
    let s ← link s (j + 1)
    let (s, _) ← receiveBy s (j + 2) (h 0 1) 0 2 3 (UInt64.ofNat (2 * j + 2))
    pure (← callBy s (j + 1) (h 1 1) ⟨0, 0⟩ 0 (UInt64.ofNat (2 * j + 3))).1) s

end Krepi.SpecTests.Ipc
