module

public import Krepi.Spec.Lifecycle.Composed

/-!
# Lifecycle: the states of the witnesses

The states on which the witnesses of the entries of the `lifecycle` component are
evaluated, and the steps of other components that change them.

The capacity record is that of the fixture of the creation contract
(`docs/domains/objects-capabilities/creation/contract.md`, `Legacy test vectors`):
`processes=4 threads=8 endpoints=8 notifications=8 device_grants=1 capability_slots=16
vm_regions=1 reserved_processes=1 reserved_threads=1`, with 32 pages in the table segment of
a process and one CPU. The first pool number is 1, so that the pools of processes, threads,
endpoints and notifications have the numbers 1 to 4. The ledger has a frequency of 1,000,000
Hz, the epoch 0, a period of 100 microseconds, the caps 20, 50 and 20 of control, interactive
and background and a margin of 10. The page pool has 8 frames.

`F` is a literal, worked out by hand from the contracts of the components whose fields it
holds. It is the state at the time 0 after the boot of the root R, with its process in slot
3 and its thread in slot 7, and four creations. R has created its child P, in process slot 0
with its thread S in thread slot 0, the notification N, and its child Q, in the slots 1 with
the thread QT; and Q has created the notification M. R[0] and R[1] name R and its thread, by
`0@1` and `1@1`, and in the same way `2@1` and `3@1` of R name P and S, `4@1` N, and `5@1` and
`6@1` Q and its thread; `2@1` of Q names M. The first two slots of P and of Q hold the
capabilities to themselves, and every capability has every right of its kind. P and Q have
16 committed pages and 2 private pages, both taken, as their shares, and Q a notification;
R is the current thread and runs on its own context, and S and QT are ready. The contexts of
the two children have the same entry and stack.

`exited`, `dead` and `reaped` are literals too, each by its changes from the one before: P has
left Alive by `exit(7)`, is dead, and has been reaped. The witness `fixtureReached`
(`Krepi.Spec.Lifecycle.Witnesses.Steps`) states that the four are the states that the steps
give, from the boot on.
-/

@[expose] public section

namespace Krepi.Spec.Lifecycle.Witnesses

open Krepi.Spec.Objects (Capacities ItemQuota Kind Limits ObjectRef PoolState QuotaRecord Slot)
open Krepi.Spec.Capabilities (CapabilityError Entry EntryRef)
open Krepi.Spec.BudgetLedger (Class PerClass)

/-- Equality of two `Except` values, decided by their constructors and payloads; Lean core
has no such instance. -/
scoped instance instDecidableEqExcept {ε α : Type} [DecidableEq ε] [DecidableEq α] :
    DecidableEq (Except ε α)
  | .ok a, .ok b => if h : a = b then isTrue (h ▸ rfl) else isFalse fun e => h (Except.ok.inj e)
  | .error a, .error b =>
    if h : a = b then isTrue (h ▸ rfl) else isFalse fun e => h (Except.error.inj e)
  | .ok _, .error _ => isFalse nofun
  | .error _, .ok _ => isFalse nofun

/-! ## The references and the handles -/

/-- The processes R, P and Q, and their threads. -/
def R : ObjectRef := ⟨1, 3, 1⟩
@[inherit_doc R] def P : ObjectRef := ⟨1, 0, 1⟩
@[inherit_doc R] def Q : ObjectRef := ⟨1, 1, 1⟩
@[inherit_doc R] def RT : ObjectRef := ⟨2, 7, 1⟩
@[inherit_doc R] def S : ObjectRef := ⟨2, 0, 1⟩
@[inherit_doc R] def QT : ObjectRef := ⟨2, 1, 1⟩

/-- The notifications of R and of Q, and the first endpoint that a witness creates. -/
def N : ObjectRef := ⟨4, 0, 1⟩
@[inherit_doc N] def M : ObjectRef := ⟨4, 1, 1⟩
@[inherit_doc N] def E : ObjectRef := ⟨3, 0, 1⟩

/-- The three processes with their threads, as callers. -/
def byR : Ipc.Party := ⟨RT, R⟩
@[inherit_doc byR] def byP : Ipc.Party := ⟨S, P⟩
@[inherit_doc byR] def byQ : Ipc.Party := ⟨QT, Q⟩

/-- The handle `<slot>@<generation>`. -/
def handle (slot : UInt64) (generation : UInt64 := 1) : UInt64 := generation * 65536 + slot

/-! ## The state `F` -/

/-- The capacities. -/
def CAPS : Capacities := ⟨⟨4, 8, 8, 8, 1, 16, 1, 1, 1, 0, 0, 0⟩, 32, 1⟩

/-- A quota record: the limit, the ordinary and the control usage of child processes,
endpoints, notifications, capability slots, committed pages and loaded pages; its page
tables are all in use. -/
def quota (a b c d e f : ItemQuota) : QuotaRecord := ⟨⟨a, b, c, d, e, f, ⟨32, 32, 0⟩⟩⟩

/-- A free slot at the generation `g`, one owned by the kernel domain and one by the process
`p`, at generation 1. -/
def freeSlot (g : UInt64 := 1) : Slot := ⟨.free, g, .zero⟩
@[inherit_doc freeSlot] def kernelSlot (r : QuotaRecord := .zero) : Slot :=
  ⟨.allocated .kernel, 1, r⟩
@[inherit_doc freeSlot] def slotOf (p : ObjectRef) (r : QuotaRecord := .zero) : Slot :=
  ⟨.allocated (.process p), 1, r⟩

/-- A pool whose first slots are `l`, of which `a` hold an object, and the other ones of its 8
slots free. -/
def pool8 (l : List Slot) (a : Nat) : PoolState :=
  ⟨l ++ List.replicate (8 - l.length) freeSlot, ⟨8 - a, a, 0⟩⟩

/-- An entry that has never been filled, and one whose first capability is gone. -/
def EMPTY : Entry :=
  ⟨.empty, 1, 0, .process, 0, .clear, ⟨0, 0, 0⟩, 0, .none, [], .none, .none, .none, .none⟩
@[inherit_doc EMPTY] def CLOSED : Entry := { EMPTY with generation := 2, epoch := 1 }

/-- A capability of the kind `k` with every right of it to the object `o`, without a parent,
and a copy of the capability in slot `parent` of R; `child` is the only child. -/
def cap (k : Kind) (o : ObjectRef) (child : EntryRef := .none) : Entry :=
  ⟨.usable, 1, 1, k, .ofNat (Capabilities.kindRights k), .clear, o, 0, .none, [], .none, .none,
    child, child⟩
@[inherit_doc cap] def copy (k : Kind) (o : ObjectRef) (parent : UInt16) : Entry :=
  { cap k o with path := [⟨3, 1, parent, 1⟩] }

/-- A table whose first entries are `l`, and the other ones of its 16 entries never used. -/
def table16 (l : List Entry) : List Entry := l ++ List.replicate (16 - l.length) EMPTY

/-- The record of the thread of a child in the budget ledger, with its holdings of
interactive and background. -/
def interactive (i b : UInt64) : BudgetLedger.Record :=
  ⟨.interactive, .interactive, ⟨0, i, b⟩, 0, 0, 0, none, .interactive, 0⟩

/-- The quota records of P, of Q and of R with the usages, and for R the limits, that the
states below change: capability slots and private pages of P, capability slots of Q, and
child processes, endpoints, capability slots, committed pages and private pages of R. -/
def quotaP (slots loaded : UInt64) : QuotaRecord :=
  quota ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ ⟨16, slots, 0⟩ ⟨16, 0, 0⟩ ⟨2, loaded, 0⟩
@[inherit_doc quotaP] def quotaQ (slots : UInt64) : QuotaRecord :=
  quota ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ ⟨1, 1, 0⟩ ⟨16, slots, 0⟩ ⟨16, 0, 0⟩ ⟨2, 2, 0⟩
@[inherit_doc quotaP] def quotaR (children endpoints slots committed loaded : UInt64) :
    QuotaRecord :=
  quota ⟨3, children, 0⟩ ⟨8, endpoints, 0⟩ ⟨7, 1, 0⟩ ⟨16, slots, 0⟩ ⟨committed, 0, 0⟩
    ⟨loaded, 3, 0⟩

/-- The thread pool with the slot of S as `s`, while `n` slots hold a thread. -/
def threads (s : Slot) (n : Nat) : PoolState :=
  ⟨[s, slotOf R, freeSlot, freeSlot, freeSlot, freeSlot, freeSlot, kernelSlot], ⟨8 - n, n, 0⟩⟩

/-- The counts of the capabilities to P, to S and to the endpoint E, with those of the other
objects of the states below. -/
def counts (p s e : Nat) : Objects.PerPool (List Nat) :=
  ⟨[p, 2, 0, 1], [s, 2, 0, 0, 0, 0, 0, 1], [e, 0, 0, 0, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0, 0, 0],
    [0], [0]⟩

/-- The space of a process whose image is not mapped: its root table alone, with `n` pages
outside the page pool. -/
def space (n : Nat) : Vm.Space := ⟨⟨[], [], none⟩, [], 1, false, 0, n⟩

/-- The saved context of the thread of P and of that of Q, and that of the thread of R. -/
def CHILD : Context.Context := .new 0x4020000000 0x4020200000
@[inherit_doc CHILD] def ROOT : Context.Context := .new 0x4000001000 0x4000200000

/-- The state of the witnesses. -/
def F : State where
  caps :=
    { kernel :=
        { table :=
            { caps := CAPS, first := 1
              pools :=
                { process :=
                    ⟨[slotOf R (quotaP 2 2), slotOf R (quotaQ 3), freeSlot,
                      kernelSlot (quotaR 2 0 7 96 60)], ⟨1, 3, 0⟩⟩
                  thread := threads (slotOf R) 3
                  endpoint := pool8 [] 0
                  notification := pool8 [slotOf R, slotOf Q] 2
                  deviceDirectory := ⟨[kernelSlot], ⟨0, 1, 0⟩⟩
                  deviceGrant := ⟨[freeSlot], ⟨1, 0, 0⟩⟩ }
              kernel := { QuotaRecord.zero with items.childProcesses := ⟨0, 0, 1⟩ } }
          audit := ⟨⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩
          held := [⟨2, 0, 2⟩, ⟨3, 0, 2⟩, ⟨0, 0, 0⟩, ⟨7, 0, 3⟩]
          booted := true
          rootStart := ⟨3, 8, 8, 128, 64⟩ }
      tables :=
        [table16 [copy .process P 2, copy .thread S 3],
          table16 [copy .process Q 5, copy .thread QT 6, cap .notification M], table16 [],
          table16 [cap .process R, cap .thread RT, cap .process P ⟨0, 1, 0, 1⟩,
            cap .thread S ⟨0, 1, 1, 1⟩, cap .notification N, cap .process Q ⟨1, 1, 0, 1⟩,
            cap .thread QT ⟨1, 1, 1, 1⟩]]
      counts := counts 2 2 0 }
  ledger :=
    { state :=
        { ledger := ⟨0, 100, ⟨20, 50, 20⟩, 10, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨0, 0, 0⟩, true⟩
          records :=
            [interactive 20 10, interactive 10 5, .cleared, .cleared, .cleared, .cleared, .cleared,
              ⟨.control, .control, ⟨20, 20, 5⟩, 0, 0, 0, none, .control, 0⟩]
          table :=
            { caps := CAPS, first := 1
              pools :=
                { process := ⟨[freeSlot, freeSlot, freeSlot, freeSlot], ⟨4, 0, 0⟩⟩
                  thread := threads (slotOf R) 3
                  endpoint := pool8 [] 0
                  notification := pool8 [] 0
                  deviceDirectory := ⟨[kernelSlot], ⟨0, 1, 0⟩⟩
                  deviceGrant := ⟨[freeSlot], ⟨1, 0, 0⟩⟩ }
              kernel := .zero } }
      creator := [some 7, some 7, none, none, none, none, none, none]
      lentTo := [none, none, none, none, none, none, none, none] }
  processes :=
    [{ Record.new with nextSibling := some 1 }, { Record.new with previousSibling := some 0 },
      .cleared, { Record.new with firstChild := some 0, lastChild := some 1 }]
  homes := [some P, some Q, none, none, none, none, none, some R]
  endpoints := List.replicate 8 .cleared
  threads :=
    [{ Ipc.ThreadSlot.fresh with run := .ready }, { Ipc.ThreadSlot.fresh with run := .ready },
      .fresh, .fresh, .fresh, .fresh, .fresh, { Ipc.ThreadSlot.fresh with run := .running }]
  dispatch := some ⟨7, 0, RT⟩
  notifications := List.replicate 8 .cleared
  waiting :=
    [{ Waits.ThreadSlot.fresh with context := CHILD },
      { Waits.ThreadSlot.fresh with context := CHILD },
      .fresh, .fresh, .fresh, .fresh, .fresh, { Waits.ThreadSlot.fresh with context := ROOT }]
  deadlines := .none
  bounds := ⟨0x4000000000, 0x4000000000, 0x4000000000, 0x4000000000⟩
  config := ⟨128, 64, 8, 8, 1⟩
  pool := ⟨0x40000000, 8, [4, 5, 6, 7],
    [[⟨1, .loaded⟩, ⟨0, .loaded⟩], [⟨3, .loaded⟩, ⟨2, .loaded⟩], [], []]⟩
  contents := [0, 0, 0, 0, 0, 0, 0, 0]
  spaces := [space 0, space 0, .empty, space 3]
  asids := [⟨true, 1⟩, ⟨true, 1⟩, ⟨true, 1⟩, ⟨false, 0⟩]
  addressSpaces := [some ⟨2, 1⟩, some ⟨3, 1⟩, none, some ⟨1, 1⟩]
  staged := [false, false, false, false]

/-! ## P after it has left Alive -/

/-- P has left Alive by `exit(7)` after 20 ticks, and R is the current thread again since
that time. Before, R has created the endpoint E, bound to S, into R[7]; a copy of its
capability to P with OBSERVE and CONTROL is in Q[3]; and P has staged a creation. -/
def exited : State :=
  { F with
    caps.kernel.table.pools.process.slots :=
      [slotOf R (quotaP 2 2), slotOf R (quotaQ 4), freeSlot, kernelSlot (quotaR 2 1 8 96 60)]
    caps.kernel.table.pools.endpoint := pool8 [slotOf R] 1
    caps.kernel.audit.endpoint := ⟨1, 0⟩
    caps.kernel.held := [⟨2, 0, 2⟩, ⟨4, 0, 2⟩, ⟨0, 0, 0⟩, ⟨8, 0, 3⟩]
    caps.tables :=
      [table16 [{ copy .process P 2 with next := ⟨1, 1, 3, 1⟩ }, copy .thread S 3],
        table16 [copy .process Q 5, copy .thread QT 6, cap .notification M,
          { copy .process P 2 with rights := 3, previous := ⟨0, 1, 0, 1⟩ }], table16 [],
        table16 [cap .process R, cap .thread RT,
          { cap .process P with firstChild := ⟨0, 1, 0, 1⟩, lastChild := ⟨1, 1, 3, 1⟩ },
          cap .thread S ⟨0, 1, 1, 1⟩, cap .notification N, cap .process Q ⟨1, 1, 0, 1⟩,
          cap .thread QT ⟨1, 1, 1, 1⟩, cap .endpoint E]]
    caps.counts := counts 3 2 1
    ledger.state.ledger.classes.interactive := ⟨20, 0⟩
    ledger.state.records :=
      F.ledger.state.records.set 0 { interactive 20 10 with spent := 20, cpu := 20 }
    processes := F.processes.set 0
      ⟨.dying, some .exited, 7, none, noWatches, some .devices, none, none, none, some 1⟩
    endpoints := F.endpoints.set 0 ⟨S, none, none, none⟩
    threads := F.threads.set 0 .fresh
    dispatch := some ⟨7, 20, RT⟩
    staged := [true, false, false, false] }

/-- P is dead: its capabilities, its frames, its ASID and its address space are gone, and its
limits and the holdings of its thread are still its own. -/
def dead : State :=
  { exited with
    caps.kernel.table.pools.process.slots :=
      [slotOf R (quotaP 0 0), slotOf R (quotaQ 4), freeSlot, kernelSlot (quotaR 2 1 8 96 60)]
    caps.kernel.held := [⟨0, 0, 0⟩, ⟨4, 0, 2⟩, ⟨0, 0, 0⟩, ⟨8, 0, 3⟩]
    caps.tables :=
      [table16 [CLOSED, CLOSED],
        table16 [copy .process Q 5, copy .thread QT 6, cap .notification M,
          { copy .process P 2 with rights := 3 }], table16 [],
        table16 [cap .process R, cap .thread RT, cap .process P ⟨1, 1, 3, 1⟩, cap .thread S,
          cap .notification N, cap .process Q ⟨1, 1, 0, 1⟩, cap .thread QT ⟨1, 1, 1, 1⟩,
          cap .endpoint E]]
    caps.counts := counts 2 1 1
    processes := F.processes.set 0
      ⟨.dead, some .exited, 7, none, noWatches, none, none, none, none, some 1⟩
    pool := ⟨0x40000000, 8, [0, 1, 4, 5, 6, 7], [[], [⟨3, .loaded⟩, ⟨2, .loaded⟩], [], []]⟩
    spaces := [⟨⟨[], [], none⟩, [], 1, true, 0, 0⟩, space 0, .empty, space 3]
    asids := [⟨true, 1⟩, ⟨false, 1⟩, ⟨true, 1⟩, ⟨false, 0⟩]
    addressSpaces := [none, some ⟨3, 1⟩, none, some ⟨1, 1⟩] }

/-- P has been reaped by R at the time 30, 10 ticks after `dead`: its two slots are free at
the next generation, its limits and the holdings of its thread are R's again, and Q is the
only child of R. The capabilities to P and to S stay, which no count of a live object holds
any more, and the endpoint still names S as its bound thread. -/
def reaped : State :=
  { dead with
    caps.kernel.table.pools.process :=
      ⟨[freeSlot 2, slotOf R (quotaQ 4), freeSlot, kernelSlot (quotaR 1 1 8 112 62)], ⟨2, 2, 0⟩⟩
    caps.kernel.table.pools.thread := threads (freeSlot 2) 2
    caps.kernel.audit.process := ⟨3, 1⟩
    caps.kernel.audit.thread := ⟨3, 1⟩
    caps.counts := counts 0 0 1
    ledger.state.ledger.classes.control := ⟨10, 0⟩
    ledger.state.records :=
      [.cleared, interactive 10 5, .cleared, .cleared, .cleared, .cleared, .cleared,
        ⟨.control, .control, ⟨20, 40, 15⟩, 10, 0, 10, none, .control, 0⟩]
    ledger.state.table.pools.thread := threads (freeSlot 2) 2
    ledger.creator := [none, some 7, none, none, none, none, none, none]
    processes :=
      [.cleared, .new, .cleared, { Record.new with firstChild := some 1, lastChild := some 1 }]
    homes := [none, some Q, none, none, none, none, none, some R]
    dispatch := some ⟨7, 30, RT⟩
    waiting := F.waiting.set 0 .fresh
    spaces := [.empty, space 0, .empty, space 3]
    staged := [false, false, false, false] }

/-! ## Steps of other components -/

/-- What a step gives, and the default value, of which no witness holds, for a step that
fails; `got` is the state alone of a step that gives more. -/
def after [Inhabited α] : Except ε α → α
  | .ok a => a
  | .error _ => default
@[inherit_doc after] def got (r : Except ε (State × α)) : State := after (r.map (·.1))

/-- A transaction of the capabilities component. -/
def onCaps (s : State) (f : Capabilities.State → Except CapabilityError Capabilities.State) :
    State :=
  after ((f s.caps.state).map fun c => s.putCaps (s.caps.after c))

/-- `derive` without a badge, `close` and one call of `revoke` by the process `p`. -/
def derive (s : State) (p : ObjectRef) (source rights slot : UInt64) : State :=
  onCaps s fun c => (c.derive p source rights slot 0).map (·.1)
@[inherit_doc derive] def close (s : State) (p : ObjectRef) (x : UInt64) : State :=
  onCaps s (·.close p x)
@[inherit_doc derive] def revoke (s : State) (p : ObjectRef) (x : UInt64) : State :=
  onCaps s fun c => (c.revoke p x).map (·.1)

/-- A transfer from the table of `p` into slot `slot` of that of `q`: a copy, committed, and
a move that is reserved and not committed. -/
def give (s : State) (p : ObjectRef) (source rights : UInt64) (q : ObjectRef) (slot : UInt64) :
    State :=
  onCaps s fun c => do
    let (c, r) ← c.reserve p source rights .copy q slot
    (c.commit r).map (·.1)
@[inherit_doc give] def move (s : State) (p : ObjectRef) (source rights : UInt64) (q : ObjectRef)
    (slot : UInt64) : State :=
  onCaps s fun c => (c.reserve p source rights .move q slot).map (·.1)

/-- The creation by `p` of a notification, and of an endpoint with its bound thread, with its
first capability in slot `slot`. -/
def notification (s : State) (p : ObjectRef) (slot : UInt64) : State :=
  after ((Creation.FirstCaps.createObject s.caps p .notification slot).map fun x =>
    { s with caps := x.1 })
@[inherit_doc notification] def endpoint (s : State) (p : ObjectRef) (slot : UInt64)
    (bound : ObjectRef) : State :=
  match Creation.FirstCaps.createObject s.caps p .endpoint slot with
  | .ok (c, r, _) => after (({ s with caps := c }.ipc.initEndpoint r bound).map
      ({ s with caps := c } : State).putIpc)
  | .error _ => default

/-- The dispatch of the thread of slot `t` at the time `now`; the current thread, if any, is
charged up to it and ready. -/
def dispatch (s : State) (t : Nat) (now : UInt64) : State :=
  let s' := match s.dispatch with
    | some d => after ((s.ipc.requeue d.thread now).map fun (i : Ipc.State) =>
        s.putIpc (i.enqueue d.thread))
    | none => s
  { s' with
    threads := s'.threads.modify t ({ · with run := .running })
    dispatch := some ⟨t, now, s'.ipc.contextOwner t⟩ }

/-- The dispatch of the thread of slot `t` at the time at which the current one began. -/
def turn (s : State) (t : Nat) : State := dispatch s t ((s.dispatch.map (·.since)).getD 0)

/-- A call by `p` that joins the queue of its endpoint, begun in both wait records, and a
receive by `p` that finds it there, with the reply capability in slot `slot`. -/
def call (s : State) (p : Ipc.Party) (x now : UInt64) : State :=
  got (ε := Unit) do
    let (i, _) ← (s.ipc.call p x ⟨1, 2⟩ 0 none true now).mapError fun _ => ()
    let r := i.waitAt p.thread.slot.toNat
    let w ← (s.waits.begin p.thread .call r.source (r.entries.headD .none) none 0 now).mapError
      fun _ => ()
    pure ((s.putIpc i).putWaits (linkCalls w i), ())
@[inherit_doc call] def receive (s : State) (p : Ipc.Party) (x slot now : UInt64) : State :=
  after ((s.ipc.receive p x 0 slot (slot + 1) true now).map fun (i, _) =>
    ((onCaps s fun _ => .ok i.caps).putIpc i).putWaits (linkCalls s.waits i))

/-- An entry of the waits component by which `p` begins a wait and blocks. -/
def block (s : State) (p : Ipc.Party) (now : UInt64)
    (r : Except Waits.WaitsError (Waits.State × Waits.WaitReturn)) : State :=
  after ((r.mapError fun _ => .broken .waits).bind fun (w, _) =>
    (s.afterWaits w p.thread.slot.toNat).remove p.thread.slot.toNat now)

/-! ## Runs of the entries -/

/-- The acknowledgements of the plans that follow the result `x` of a step on `target`, at
most `n`: the state, the result of the last, and the plans before those of `ps`. -/
def acknowledged (target : ObjectRef) (s : State) (x : Step) (ps : List Plan) :
    Nat → State × Step × List Plan
  | 0 => (default, x, ps)
  | n + 1 => match x with
    | .plan p => match s.acknowledge target with
      | .ok (s', x') => acknowledged target s' x' (ps ++ [p]) n
      | .error _ => (default, x, ps)
    | _ => (s, x, ps)

/-- `n` calls of the entry `f`, each with every plan that it gives acknowledged: the state
after them, and for each what `read` gives of the state after it, its result and its
plans. -/
def run (f : State → Except Error (State × Step)) (target : ObjectRef) (read : State → α)
    (s : State) : Nat → State × List (α × Step × List Plan)
  | 0 => (s, [])
  | n + 1 => match f s with
    | .ok (s', x) =>
      let (s1, x1, ps) := acknowledged target s' x [] 4
      let (s2, l) := run f target read s1 n
      (s2, (read s1, x1, ps) :: l)
    | .error _ => (default, [])

/-- The state after `n` calls of `kill(2@1)` by R at the time `now`, and of
`destroy_step(P)`, each with its plans acknowledged. -/
def kills (s : State) (n : Nat) (now : UInt64) : State :=
  (run (·.kill byR (handle 2) now false) P (fun _ => ()) s n).1
@[inherit_doc kills] def steps (s : State) (n : Nat) (now : UInt64) : State :=
  (run (·.destroyStep P now false) P (fun _ => ()) s n).1

/-! ## The boot and the creations -/

/-- What fixes the root at the boot. -/
def FIRST : Root := ⟨64, 3, 0x4000001000, 0x4000200000⟩

/-- The state before the boot of the root for the capacities `c`, as the entries of the boot
build it at the time 0, and that after the boot with R as the current thread. -/
def before (c : Capacities) : State :=
  .before (after (Objects.ObjectTable.new c 1 ⟨c.record.processes.toNat, 8, 8, 8, 1⟩))
    (after (Capabilities.Tables.new c (c.record.processes.toNat * 16)))
    (after (BudgetLedger.Ledger.new ⟨100, 20, 50, 20, 10⟩ 1000000 0)) F.config 0x40000000 F.bounds
@[inherit_doc before] def booted (c : Capacities) : State :=
  dispatch (after ((before c).boot FIRST 0)) 7 0

/-- The commit of a child with its two capabilities in the slots `slot` and `slot + 1`, the
masks 31 and 15 and `pages` private pages, of the class interactive. -/
def child (slot : UInt64) (shares : Limits) (pages : UInt64) (amounts : PerClass UInt64) :
    Commit :=
  ⟨⟨slot, slot + 1, 31, 15, shares, pages, []⟩, .interactive, .interactive, amounts,
    0x4020000000, 0x4020200000⟩

end Krepi.Spec.Lifecycle.Witnesses
