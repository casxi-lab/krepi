module

public import Krepi.Spec.BudgetLedger.Composed
public import Krepi.Spec.Context.Basic
public import Krepi.Spec.Creation.FirstCaps

/-!
# Creation: the state

The state on which the entries of the `creation` component act, without the
staging records of the processes and the inputs of the loading part
(`docs/domains/objects-capabilities/creation/contract.md`, `Check and execute`,
`State fields`). It has three parts:

- the state of the layer of the first capabilities (`caps`,
  `Krepi.Spec.Creation.FirstCaps`): the object table with its quota records,
  the capability tables and the counts;
- the state of the composed layer of the budget-ledger component (`ledger`):
  the class ledgers, the unallocated holdings and the budget record of each
  thread, with that component's view of the thread pool;
- the fields of the process slots, of the thread slots and of the endpoint
  slots, and the state outside the write sets, that the creations read or write
  and that belong to other components. Each is a **local abstraction**: a value
  as wide as the rules of this component need, which the component named below
  is to align with its own state.

- `links` and `alive`, the chain of the children of each process and whether its
  state is Alive: the lifecycle component.
- `processOf`, the process of each thread: the lifecycle component, which reads
  it when it ends the thread of a process.
- `bound`, the thread that each endpoint binds: the IPC component, whose
  `init_endpoint` writes it. A statement of this component states that alignment.
- `ready`, whether each thread is in a run queue, without the order of the
  queues, and `dispatch`, the current thread with the owner of its context and
  the start of its dispatch: the scheduler component.
- `asids` and `spaces`, the slots of the ASID allocator and the record of the
  address space of each process, without the CPUs that it records: the
  address-space component.
- `freeFrames`, the number of the free frames of the page pool, without the
  frames and their chains: the VM component.
- `contexts`, the saved context of each thread: the context component, whose
  `Context::new` gives the initial one.

The owner of a thread slot is the process of its creator, or the kernel domain
for the root's, never the process of the thread, which `processOf` holds: a
creation writes the two together. The VM head of a region table, the
descriptors of the tables of a process and the watches of a CPU are not in the
state; the first is an item of a write set all the same. The entries take
whether a fault-injection point of the test build is armed as an argument.

The lists have one element for each slot of their pool, or for each ASID, by
slot number; an element of a free slot is cleared by the release, which belongs
to the component above.
-/

@[expose] public section

namespace Krepi.Spec.Creation

open Krepi.Spec.Objects (ObjectRef ObjectTable Pool)
open Krepi.Spec.BudgetLedger (Class)
open Krepi.Spec.Context (Context)

/-! ## The fields of the slots -/

/-- The links of a process in the chains of children (`State fields`): its first
and its last child, and its previous and its next sibling, as process slots. -/
structure Links where
  first : Option Nat
  last : Option Nat
  previous : Option Nat
  next : Option Nat
  deriving DecidableEq, Repr, Inhabited

/-- The links of a process without a child or a sibling. -/
def Links.none : Links := ⟨.none, .none, .none, .none⟩

/-- A slot of the ASID allocator: whether the ASID is held, and its generation,
0 until its first take. The slot of index `i` is that of ASID `i + 1`. -/
structure AsidSlot where
  held : Bool
  generation : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- The record of an address space: its ASID with the generation of its
token. -/
structure Space where
  asid : Nat
  generation : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- The dispatch of the executing CPU: the current thread, the owner of the
context on which it runs, and the start of the dispatch or of its last charge,
the parameters of `ledger::charge` at its stop. -/
structure Dispatch where
  thread : ObjectRef
  owner : ObjectRef
  since : UInt64
  deriving DecidableEq, Repr, Inhabited

/-! ## The state -/

/-- The state of the component without the staging records. -/
structure Core where
  caps : Capabilities.Composed
  ledger : BudgetLedger.Composed
  links : List Links
  alive : List Bool
  processOf : List (Option ObjectRef)
  bound : List (Option ObjectRef)
  ready : List Bool
  dispatch : Option Dispatch
  asids : List AsidSlot
  spaces : List (Option Space)
  freeFrames : Nat
  contexts : List (Option Context)
  deriving DecidableEq, Repr, Inhabited

/-- The object table. -/
def Core.table (c : Core) : ObjectTable := c.caps.kernel.table

/-- The links of process slot `i`. -/
def Core.linksAt (c : Core) (i : Nat) : Links := c.links.getD i .none

/-- `lifecycle::is_alive(process)`: whether `p` is the live reference of a
process that is in the state Alive; false for every other reference, among them
a stale one. -/
def Core.isAlive (c : Core) (p : ObjectRef) : Bool :=
  (c.table.resolve p .process).isOk && c.alive.getD p.slot.toNat false

/-- Whether `lifecycle::is_alive` holds of the process of the thread `t`, the
process that the thread slot of `t` records: false when it records none. -/
def Core.threadAlive (c : Core) (t : ObjectRef) : Bool :=
  match c.processOf.getD t.slot.toNat none with
  | some p => c.isAlive p
  | none => false

/-- The state before the boot of the root: that of the layer of the first
capabilities and that of the composed layer of the budget-ledger component as
their entries of the boot build them, no process and no thread, every ASID of
the process capacity free at generation 0, and `frames` free frames. -/
def Core.init (caps : Capabilities.Composed) (ledger : BudgetLedger.Composed) (frames : Nat) :
    Core :=
  let t := caps.kernel.table
  let processes := t.capacity .process
  let threads := t.capacity .thread
  { caps, ledger
    links := List.replicate processes .none
    alive := List.replicate processes false
    processOf := List.replicate threads none
    bound := List.replicate (t.capacity .endpoint) none
    ready := List.replicate threads false
    dispatch := none
    asids := List.replicate processes ⟨false, 0⟩
    spaces := List.replicate processes none
    freeFrames := frames
    contexts := List.replicate threads none }

/-! ## The items of the write sets -/

/-- The items of a write set of this component (`Check and execute`): an object
slot, with every field that the component of its pool, or this one, keeps in it:
the slot of a process its quota record, its links, its state and the record of
its address space, that of a thread its process, its budget record, its
scheduling state and its saved context, and that of an endpoint its bound
thread; the counts of a pool; an entry of a capability table; the record of the
kernel domain; the unallocated holdings of the ledger with its root flag; the
class ledger of a class; the scheduler record, which holds the dispatch; the slot
of the last thread of the run queue of a class, whose link the state does not
hold; and the VM head of the region table of a process, which is not in the state
either. -/
inductive Key where
  | slot (q : Pool) (i : Nat)
  | counts (q : Pool)
  | entry (p i : Nat)
  | kernel
  | unallocated
  | classLedger (k : Class)
  | scheduler
  | queueTail (k : Class)
  | vmHead (p : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- The items of the capabilities component that the items `keys` hold: the slot
of a process holds its quota record beside the object slot. -/
def Key.capsKeys (keys : List Key) : List Capabilities.Key :=
  keys.flatMap fun
    | .slot .process i => [.object .process i, .record i]
    | .slot q i => [.object q i]
    | .counts q => [.counts q]
    | .entry p i => [.entry p i]
    | .kernel => [.kernel]
    | _ => []

/-- The items of the budget-ledger component that the items `keys` hold: the
slot of a thread holds its budget record. -/
def Key.ledgerKeys (keys : List Key) : List BudgetLedger.Key :=
  keys.filterMap fun
    | .slot .thread i => some (.slot i)
    | .classLedger k => some (.classLedger k)
    | .unallocated => some .unallocated
    | _ => none

/-- Whether `c'` equals `c` outside the items of `keys`: the state of the
capabilities component; the class ledgers, the unallocated holdings and the
budget records, with the thread pool that the budget-ledger component sees and
its two relations; the fields of every process slot, thread slot and endpoint
slot, and the numbers of these slots; and the dispatch. What no item of a write
set holds is not compared here: the ASIDs and the free frames, and the audit
counters and abstract counts of the layers. -/
def Core.SameOutside (keys : List Key) (c c' : Core) : Prop :=
  Capabilities.State.SameOutside (Key.capsKeys keys) c.caps.state c'.caps.state ∧
    BudgetLedger.State.SameOutside (Key.ledgerKeys keys)
      { c.ledger.state with table := c'.ledger.state.table } c'.ledger.state ∧
    (Key.counts .thread ∉ keys →
      c'.ledger.state.table.counts .thread = c.ledger.state.table.counts .thread) ∧
    (∀ i, Key.slot .thread i ∉ keys →
      c'.ledger.state.table.slot? .thread i = c.ledger.state.table.slot? .thread i ∧
        c'.ledger.creatorAt i = c.ledger.creatorAt i ∧ c'.ledger.lentAt i = c.ledger.lentAt i ∧
        c'.processOf[i]? = c.processOf[i]? ∧ c'.ready[i]? = c.ready[i]? ∧
        c'.contexts[i]? = c.contexts[i]?) ∧
    (∀ i, Key.slot .process i ∉ keys →
      c'.links[i]? = c.links[i]? ∧ c'.alive[i]? = c.alive[i]? ∧
        c'.spaces[i]? = c.spaces[i]?) ∧
    (∀ i, Key.slot .endpoint i ∉ keys → c'.bound[i]? = c.bound[i]?) ∧
    c'.links.length = c.links.length ∧ c'.alive.length = c.alive.length ∧
    c'.spaces.length = c.spaces.length ∧ c'.processOf.length = c.processOf.length ∧
    c'.ready.length = c.ready.length ∧ c'.contexts.length = c.contexts.length ∧
    c'.bound.length = c.bound.length ∧
    (Key.scheduler ∉ keys → c'.dispatch = c.dispatch)

end Krepi.Spec.Creation
