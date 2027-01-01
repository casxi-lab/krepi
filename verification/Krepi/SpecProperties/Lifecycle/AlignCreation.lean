module

public import Krepi.SpecProperties.Lifecycle.Align
public import Krepi.SpecProperties.Lifecycle.Properties
public import Krepi.Spec.Creation.Commit

/-!
# Lifecycle: the alignment with the creation of a process

The specification of the creation component was written before this one. Its core state
(`Krepi.Spec.Creation.Core`) holds abstractions of its own of fields that belong here: the links of
the chains of children, whether each process is alive, the process of each thread, the slots of the
ASID allocator and the address spaces. Two statements relate them to the state of this component
(`docs/domains/objects-capabilities/lifecycle/contract.md`, `Entry points`, `States and exit
reasons`, `Children`):

- `InitMatchesCreation`: a commit of this component, which calls `init`, and the boot of the root
  write what `Core.start` and `Core.linkChild` write there: the child alive, the process of its
  thread, its ASID and its address space, and the child at the end of the chain of its creator; and
  leave no private page to take. The commit takes the steps of the creation on the capabilities and
  on the budget ledger, and leaves the rows of every other thread and process;
- `IsAliveMatchesCreation`: `is_alive` is the predicate that the creation reads, `Core.isAlive`, and
  so is what it reads of the process of a thread.

What the boot does to the two layers below the core and to the row of the thread of the root is said
by neither, and nor is the count of the free frames after a commit or after the boot.
-/

@[expose] public section

namespace Krepi.SpecProperties.Lifecycle

open Krepi.Spec
open Krepi.Spec.Lifecycle
open Krepi.Spec.Objects (ObjectRef)

/-! ## The core state of the creation -/

/-- The four links of a record as the creation component holds them. -/
def linksOf (r : Record) : Creation.Links :=
  ⟨r.firstChild, r.lastChild, r.previousSibling, r.nextSibling⟩

/-- Whether the core state `c` of the creation component abstracts the state `s`, slot by slot: the
links and whether the process is alive from the records; the process of each thread from `homes`;
and the slots of the ASID allocator and the address spaces as they are. -/
def Abstracts (c : Creation.Core) (s : State) : Prop :=
  c.links = s.processes.map linksOf ∧ c.alive = s.processes.map (·.state == .alive) ∧
    c.processOf = s.homes ∧ c.asids = s.asids.map (fun a => ⟨a.held, a.generation⟩) ∧
    c.spaces = s.addressSpaces.map (·.map fun x => ⟨x.asid, x.generation⟩)

/-- What a commit of `a` by the process of slot `o` from `s` to `s'`, whose child is that of slot
`i` and whose new thread is that of slot `t`, writes in the rows of the threads and of the processes
(the creation contract, `Child processes`, Write and After the write-backs):

- the new thread is ready, with the context of its first instruction and of its stack, and its other
  fields are those of a slot that nothing has used;
- the new process has the record of a new process but for its links, so no registration of a
  notification, and a new space with one table, whose private pages are all taken; and no page
  changes its content;
- the staging record of the creator is empty;
- every other thread keeps its fields; every other process keeps its record but for the links, its
  space and its frames; and the endpoints, the notifications, the deadlines, the bounds of the
  window and the `Config` stay. -/
def startsAlone (s s' : State) (a : Commit) (o i t : Nat) : Prop :=
  s'.ipc.threadAt t = { Ipc.ThreadSlot.fresh with run := .ready } ∧
    s'.waits.threadAt t = { Waits.ThreadSlot.fresh with context := .new a.entry a.stack } ∧
    unchained (s'.recordAt i) = .new ∧
    s'.spaceAt i = { Vm.Space.empty with tables := 1 } ∧
    s'.contents = s.contents ∧
    s'.staged = s.staged.set o false ∧
    (∀ u, u ≠ t → s'.ipc.threadAt u = s.ipc.threadAt u ∧
      s'.waits.threadAt u = s.waits.threadAt u) ∧
    (∀ j, j ≠ i → unchained (s'.recordAt j) = unchained (s.recordAt j) ∧
      s'.spaceAt j = s.spaceAt j ∧ s'.pool.chainAt j = s.pool.chainAt j) ∧
    s'.endpoints = s.endpoints ∧ s'.notifications = s.notifications ∧
    s'.deadlines = s.deadlines ∧ s'.bounds = s.bounds ∧ s'.config = s.config

/-- **A creation writes what the creation component writes** (`Entry points`; `States and exit
reasons`, Initialization; `Children`, The chain). Let a core state abstract the state before.

- After a commit by `creator` that gives the child and its thread, the core state of `Core.start`
  for the two, with an ASID that was free, and then of `Core.linkChild` for the creator and the
  child, abstracts the state after. That the ASID is the lowest free one is not said here.
- After the boot of the root, which has no creator, that of `Core.start` alone does.
- After either, every private page that a creation has charged is taken, in the space of every slot
  (the creation contract, `Child processes`, After the write-backs).
- A commit is, on the capabilities with their objects, the transaction of the creation component
  (`Creation.FirstCaps.spawnCommit`), which gives the references and the handles too. On the ledger
  it is the charge of the dispatch, when that runs on the context of the thread of the creator, and
  then the admission of the new thread; and the dispatch continues, after a charge from `now`. The
  rows of the threads and of the processes are those of `startsAlone`. -/
def InitMatchesCreation : Prop :=
  (∀ (s s' : State) (creator : Ipc.Party) (a : Commit) (now : UInt64)
      (new : Creation.FirstCaps.Spawned) (c : Creation.Core), s.Holds →
    s.Permits (.init creator a now) → s.commit creator a now = .ok (s', new) → Abstracts c s →
      let charged := s.dispatch.toList.filter (·.owner == creator.thread)
      let l : List BudgetLedger.Action := charged.map (fun d =>
          .account (.charge (s.threadRef d.thread) d.owner d.since now)) ++
        [.spawn creator.thread new.thread.slot (.process creator.process) a.cls a.amounts a.ceiling
          now]
      (∀ x ∈ s'.spaces, x.untaken = 0) ∧
        Creation.FirstCaps.spawnCommit s.caps creator.process a.spawn = .ok (s'.caps, new) ∧
        (ledgerAfter s.ledger l = some s'.ledger ∧ s'.dispatch = dispatchAfter s s' l now) ∧
        startsAlone s s' a creator.process.slot.toNat new.child.slot.toNat
          new.thread.slot.toNat ∧
        ∃ asid, (s.asids[asid]?).any (!·.held) = true ∧
          Abstracts ((c.start new.child new.thread asid).linkChild creator.process.slot.toNat
            new.child.slot.toNat) s') ∧
  ∀ (s : State) (t : Objects.ObjectTable) (tables : List (List Capabilities.Entry))
    (l : BudgetLedger.Ledger) (config : Vm.Config) (base : UInt64) (bounds : Context.Bounds)
    (a : Root) (now : UInt64) (c : Creation.Core),
    let before := State.before t tables l config base bounds
    before.boot a now = .ok s → Abstracts c before →
      (∀ x ∈ s.spaces, x.untaken = 0) ∧
        ∃ root thread, s.live root = true ∧ s.ownerAt .process root.slot.toNat = some .kernel ∧
          s.homeAt thread.slot.toNat = some root ∧ Abstracts (c.start root thread 0) s

/-- **`is_alive` is the predicate of the creation** (`States and exit reasons`, Alive). For a core
state that abstracts the state and has its object table, `is_alive` gives for every reference what
`Core.isAlive` gives; and for the reference of a thread in its slot, whether the creation finds its
process alive (`Core.threadAlive`) is whether the scheduler has not removed it here. -/
def IsAliveMatchesCreation : Prop :=
  ∀ (s : State) (c : Creation.Core), s.Holds → Abstracts c s → c.table = s.table →
    (∀ p : ObjectRef, s.isAlive p = c.isAlive p) ∧
      ∀ t < s.table.capacity .thread, c.threadAlive (s.threadRef t) = s.schedulable t

end Krepi.SpecProperties.Lifecycle
