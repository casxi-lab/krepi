module

public import Krepi.Spec.Objects.Kernel

/-!
# Objects: invariants

The invariants of the state of the `objects` component and the statements
that its entries and the transitions of its composed layer establish and
preserve them. The state is an object table; the copies of a write-set
buffer; the quota records, in the process slots and the table; and the state
of the composed layer, `Kernel`, which adds the audit counters, the abstract
counts of the items that other components count, whether the root has booted
and the root's starting limits.

The invariants are of two kinds:

- **Structural**, the shape of the values that the entries write: a
  well-formed table (`ObjectTable.WellFormed`), its pool numbers, its pools
  of their capacities, its counts that tally its slots, its generations and
  the records of its free slots; a well-formed buffer
  (`WriteSet.WellFormed`), at most $W$ distinct keys, each with a copy of its
  kind; a buffer whose copies written back give a well-formed table
  (`WriteSet.Fits`); a record whose limits bound its ordinary usages
  (`QuotaRecord.WithinLimits`); and a well-formed state of the composed layer
  (`Kernel.WellFormed`).
- **Functional**, what the state means: the owner of every allocated slot is
  a live calling domain (`Kernel.OwnersLive`); each domain owns as many
  threads as processes (`Kernel.ThreadsMatchProcesses`); a slot that holds
  no process has no abstract count (`Kernel.HeldOnlyLive`); no device grant
  is allocated (`Kernel.GrantsFree`); the records of the live domains keep
  their limits (`Kernel.RecordsWithinLimits`); the three statements of
  Conservation (`Kernel.UsagesOwned`,
  `Kernel.UsagesAllocated`, `Kernel.LimitsConserved`); and no reference that
  the table holds is dangling (`ObjectTable.NoDangling`).

Every invariant quantifies over lists, the pools, items, slots and domains of
a value, so it is decidable and its decision is its check: the definitions
are reducible, so that `decide` finds the instances of their quantifiers. The
statements are propositions that theorems below `Krepi.Proofs.Objects`
prove; they are of four groups: the establishment of the invariants by
`ObjectTable::new` and by the state after it; the preservation of the
structural invariants and of the transfer of limits by each write entry; the
preservation of the structural and the functional invariants by each
transition of the composed layer, one lemma of each for each; and the
invariants on every reachable state, Conservation among them, without a
premise. Conservation concerns only the composed layer: the entries charge
and credit nothing themselves, so a buffer that only occupies slots does not
keep it, and the entries have no statement of it. The definitions extend the
namespace of the specification, so that they read as fields of its values. -/

@[expose] public section

namespace Krepi.Spec.Objects

/-! ## The object table -/

/-- Whether the slot is retired. -/
def Slot.isRetired (s : Slot) : Bool :=
  match s.state with
  | .retired => true
  | _ => false

/-- The counts of a list of slots: its free, allocated and retired slots. -/
def Counts.tally (slots : List Slot) : Counts :=
  ⟨slots.countP (·.isFree), slots.countP (·.owner?.isSome), slots.countP (·.isRetired)⟩

/-- A slot of pool `p` as the entries write it: its generation at least 1,
since every slot starts at 1 and none decreases; retired only at
$2^{64} - 1$; and a record of 0 unless it holds a process. -/
abbrev Slot.Shaped (p : Pool) (s : Slot) : Prop :=
  1 ≤ s.generation.toNat ∧ (s.isRetired = true → s.generation.toNat = GENERATION_MAX) ∧
    ((p = .process ∧ s.owner?.isSome = true) ∨ s.record = .zero)

/-- **Structural invariant of the object table.** Its capacities pass checks
2 to 4; its first pool number is not 0 and its five successors fit 64 bits;
every pool holds exactly the slots of its capacity, counts its free,
allocated and retired slots (`Identities and generations`, Counts) and holds
only shaped slots; and the device directory holds its one slot, allocated at
generation 1 for the kernel domain. These are the rules that
`ObjectTable::new` checks and writes and that the write entries keep. -/
abbrev ObjectTable.WellFormed (t : ObjectTable) : Prop :=
  t.caps.valid = true ∧ 1 ≤ t.first.toNat ∧ t.first.toNat + 5 < 2 ^ 64 ∧
    (∀ p ∈ Pool.all, (t.pools.get p).slots.length = t.capacity p ∧
      t.counts p = Counts.tally (t.pools.get p).slots ∧ ∀ s ∈ (t.pools.get p).slots, s.Shaped p) ∧
    (t.pools.get .deviceDirectory).slots = [⟨.allocated .kernel, 1, .zero⟩]

/-- The owners of the allocated slots of pool `p`, in slot order. -/
def ObjectTable.ownersIn (t : ObjectTable) (p : Pool) : List Owner :=
  (t.pools.get p).slots.filterMap (·.owner?)

/-- The allocated slots of pool `p` that owner `o` owns. -/
def ObjectTable.ownedIn (t : ObjectTable) (p : Pool) (o : Owner) : Nat := (t.ownersIn p).count o

/-- The allocated slots of pool `p`. -/
def ObjectTable.allocatedIn (t : ObjectTable) (p : Pool) : Nat :=
  (t.pools.get p).slots.countP (·.owner?.isSome)

/-- Whether an owner reference that the table holds is not dangling
(`Identities and generations`, No dangling reference): the kernel domain, or
a reference into the process pool whose slot number is below its capacity,
whose generation is at most the current generation of its slot and, where
the two are equal, whose slot is allocated. -/
def ObjectTable.notDangling (t : ObjectTable) : Owner → Bool
  | .kernel => true
  | .process r =>
    r.pool.toNat == t.numberNat .process &&
      match t.slot? .process r.slot.toNat with
      | some q => r.generation.toNat ≤ q.current && (r.generation.toNat != q.current || q.owner?.isSome)
      | none => false

/-- **Functional invariant of the object table: no dangling reference.** Every
reference that the table holds, the owner of an allocated slot, is not
dangling. The references of capability entries are the capabilities
component's. -/
abbrev ObjectTable.NoDangling (t : ObjectTable) : Prop :=
  ∀ p ∈ Pool.all, ∀ o ∈ t.ownersIn p, t.notDangling o = true

/-! ## Write sets -/

/-- Whether a copy is of the kind of its key in table `t`: a slot for a slot
of the table, no copy for a slot beyond its pool and for a key of another
component, counts for the counts of a pool, and a record for the record of
the kernel domain. -/
def Copy.fits (t : ObjectTable) : Key → Copy → Bool
  | .slot p i, .slot _ => (t.slot? p i).isSome
  | .slot p i, .none => (t.slot? p i).isNone
  | .counts _, .counts _ => true
  | .kernel, .record _ => true
  | .other _, .none => true
  | _, _ => false

/-- **Structural invariant of a buffer.** At most $W$ items, each key once,
each copy of the kind of its key in table `t`. -/
abbrev WriteSet.WellFormed (ws : WriteSet) (t : ObjectTable) : Prop :=
  ws.entries.length ≤ W ∧ ws.keys.Nodup ∧ ∀ e ∈ ws.entries, Copy.fits t e.1 e.2 = true

/-- The table after the write-back of every copy of the buffer in its order,
the table that `commit` gives. -/
def WriteSet.result (ws : WriteSet) (t : ObjectTable) : ObjectTable :=
  ws.entries.foldl (fun t' e => t'.writeBack e.1 e.2) t

/-- **Structural invariant of a buffer over a table: its copies fit
together.** Written back, the copies give a well-formed table: the copies of
the slots and of the counts of a pool agree. `stage`, `occupy` and `release`
keep it, so that `commit` writes a well-formed table. -/
abbrev WriteSet.Fits (ws : WriteSet) (t : ObjectTable) : Prop := (ws.result t).WellFormed

/-! ## Quota records -/

/-- **Structural invariant of a quota record: the limits bound the ordinary
usages.** For every item the ordinary usage is at most the limit; the control
usage is not bounded (`Metadata quotas`, Records). -/
abbrev QuotaRecord.WithinLimits (r : QuotaRecord) : Prop :=
  ∀ i ∈ Item.all, (r.get i).ordinary.toNat ≤ (r.get i).limit.toNat

/-! ## The composed layer -/

/-- The reference of the process of slot `i` of the process pool, at the
generation of its slot `s`. -/
def ObjectTable.processRef (t : ObjectTable) (i : Nat) (s : Slot) : ObjectRef :=
  ⟨t.number .process, UInt32.ofNat i, s.generation⟩

/-- A live calling domain: its owner, its quota record and, for a process, the
number of its slot. -/
structure Domain where
  owner : Owner
  record : QuotaRecord
  slot : Option Nat
  deriving DecidableEq, Repr

/-- The live calling domains of the table: the kernel domain, and the process
of each allocated slot of the process pool, in slot order. -/
def ObjectTable.domains (t : ObjectTable) : List Domain :=
  ⟨.kernel, t.kernel, none⟩ :: ((t.pools.get .process).slots.zipIdx.filterMap fun (s, i) =>
    if s.owner?.isSome then some ⟨.process (t.processRef i s), s.record, some i⟩ else none)

/-- What domain `d` owns of item `i`: the allocated process, endpoint and
notification slots of which it is the owner; the abstract counts of its slot
for the capability slots, committed VM pages and private pages of loaded
images; and, for a process, the tables of its table pool. The kernel domain
owns no item of a process. -/
def Kernel.owned (s : Kernel) (d : Domain) : Item → Nat
  | .childProcesses => s.table.ownedIn .process d.owner
  | .endpoints => s.table.ownedIn .endpoint d.owner
  | .notifications => s.table.ownedIn .notification d.owner
  | .capabilitySlots => d.slot.elim 0 fun i => (s.heldAt i).capabilitySlots
  | .committedPages => d.slot.elim 0 fun i => (s.heldAt i).committedPages
  | .loadedPages => d.slot.elim 0 fun i => (s.heldAt i).loadedPages
  | .pageTables => if d.slot.isSome then s.table.caps.tablePool.toNat else 0

/-- What is allocated for item `i` (`Metadata quotas`, Conservation): the
allocated process, endpoint and notification slots; the abstract counts of
all allocated process slots; and the tables of the table pools of all
allocated process slots. -/
def Kernel.allocatedFor (s : Kernel) : Item → Nat
  | .childProcesses => s.table.allocatedIn .process
  | .endpoints => s.table.allocatedIn .endpoint
  | .notifications => s.table.allocatedIn .notification
  | .capabilitySlots => (s.table.domains.map fun d => d.slot.elim 0 (s.heldAt · |>.capabilitySlots)).sum
  | .committedPages => (s.table.domains.map fun d => d.slot.elim 0 (s.heldAt · |>.committedPages)).sum
  | .loadedPages => (s.table.domains.map fun d => d.slot.elim 0 (s.heldAt · |>.loadedPages)).sum
  | .pageTables => s.table.caps.tablePool.toNat * s.table.allocatedIn .process

/-- **Structural invariant of the composed layer.** A well-formed table, an
abstract count for each slot of the process pool, and the root's starting
limits 0 until the boot of the root. -/
abbrev Kernel.WellFormed (s : Kernel) : Prop :=
  s.table.WellFormed ∧ s.held.length = s.table.capacity .process ∧
    (s.booted = false → s.rootStart = Limits.zero)

/-- **Functional invariant: owners are live.** The owner of every allocated
slot is a live calling domain: the kernel domain or the process of an
allocated slot at its generation (`Metadata quotas`, Calling domains and
owners). -/
abbrev Kernel.OwnersLive (s : Kernel) : Prop :=
  ∀ p ∈ Pool.all, ∀ o ∈ s.table.ownersIn p, o ∈ s.table.domains.map (·.owner)

/-- **Functional invariant: pairs.** Every owner owns as many thread slots as
process slots: a process has one thread, occupied and released with it. -/
abbrev Kernel.ThreadsMatchProcesses (s : Kernel) : Prop :=
  ∀ o ∈ s.table.ownersIn .process ++ s.table.ownersIn .thread,
    s.table.ownedIn .thread o = s.table.ownedIn .process o

/-- **Functional invariant: abstract counts of live processes only.** A slot
of the process pool that holds no process has the counts of 0. -/
abbrev Kernel.HeldOnlyLive (s : Kernel) : Prop :=
  ∀ i < s.held.length, (s.table.slot? .process i).any (·.owner?.isSome) = false → s.heldAt i = .zero

/-- **Functional invariant: no device grant.** No slot of the device-grant
pool is allocated: the component that creates grants is not modelled and no
transition of the layer occupies one, so no grant has an owner whose reap
would leave it dangling. -/
abbrev Kernel.GrantsFree (s : Kernel) : Prop := s.table.allocatedIn .deviceGrant = 0

/-- **Functional invariant: limits.** The record of every live domain keeps
its limits. -/
abbrev Kernel.RecordsWithinLimits (s : Kernel) : Prop :=
  ∀ d ∈ s.table.domains, d.record.WithinLimits

/-- **Conservation, statement 1: the usages of different calling domains never
overlap.** For every live domain and item, its usage, ordinary and control
together, is what it owns of the item, and an owner is a field of each slot,
so each slot that an item counts is counted in the usage of exactly one
domain, its owner; for the items that other components count, the abstract
counts of its slot. -/
abbrev Kernel.UsagesOwned (s : Kernel) : Prop :=
  ∀ d ∈ s.table.domains, ∀ i ∈ Item.all, (d.record.get i).used = s.owned d i

/-- **Conservation, statement 2: the usages add up to what is allocated.** For
every item, the usages of all live domains, ordinary and control together,
add up to what is allocated for it. -/
abbrev Kernel.UsagesAllocated (s : Kernel) : Prop :=
  ∀ i ∈ Item.all, (s.table.domains.map fun d => (d.record.get i).used).sum = s.allocatedFor i

/-- **Conservation of limits** (`Metadata quotas`, Consequence). For each of
the five split items, the limits of the live domains, the kernel domain
among them, add up to the root's starting limit: 0 before the boot of the
root, which writes them once. -/
abbrev Kernel.LimitsConserved (s : Kernel) : Prop :=
  ∀ i ∈ SplitItem.all,
    (s.table.domains.map fun d => (d.record.get i.item).limit.toNat).sum = (s.rootStart.get i).toNat

/-- The functional invariants of the composed layer together: the hypothesis
of the preservation of each by the transitions. -/
abbrev Kernel.Holds (s : Kernel) : Prop :=
  s.OwnersLive ∧ s.ThreadsMatchProcesses ∧ s.HeldOnlyLive ∧ s.GrantsFree ∧ s.RecordsWithinLimits ∧
    s.UsagesOwned ∧ s.UsagesAllocated ∧ s.LimitsConserved

end Krepi.Spec.Objects

namespace Krepi.SpecProperties.Objects

open Krepi.Spec.Objects

/-! ## Establishment

`ObjectTable::new` and the state of the composed layer after it establish the
invariants. -/

/-- The table of `ObjectTable::new` is well-formed. -/
def NewWellFormed : Prop :=
  ∀ (c : Capacities) (first : UInt64) (st : Storage) (t : ObjectTable),
    ObjectTable.new c first st = .ok t → t.WellFormed

/-- The state after `ObjectTable::new` is well-formed. -/
def InitWellFormed : Prop :=
  ∀ (c : Capacities) (first : UInt64) (st : Storage) (t : ObjectTable),
    ObjectTable.new c first st = .ok t → (Kernel.init t).WellFormed

/-- The state after `ObjectTable::new` keeps the functional invariants: no slot
of the five carved pools is allocated and every usage and limit is 0, so
Conservation holds from the return of `ObjectTable::new` on. -/
def InitHolds : Prop :=
  ∀ (c : Capacities) (first : UInt64) (st : Storage) (t : ObjectTable),
    ObjectTable.new c first st = .ok t → (Kernel.init t).Holds

/-! ## The write entries

The write entries change the copies of a buffer or the records that their
caller passes; each keeps the structural invariants of what it changes.
`commit` writes a buffer whose copies fit into a well-formed table. -/

/-- `stage` keeps a buffer well-formed. -/
def StageWellFormed : Prop :=
  ∀ (ws ws' : WriteSet) (t : ObjectTable) (k : Key),
    ws.WellFormed t → ws.stage t k = .ok ws' → ws'.WellFormed t

/-- `stage` keeps the copies of a buffer fitting: the copy of a new key is the
item of the table, which the write-back leaves as it is. -/
def StageFits : Prop :=
  ∀ (ws ws' : WriteSet) (t : ObjectTable) (k : Key),
    ws.WellFormed t → ws.Fits t → ws.stage t k = .ok ws' → ws'.Fits t

/-- `occupy` keeps a buffer well-formed. -/
def OccupyWellFormed : Prop :=
  ∀ (t : ObjectTable) (ws ws' : WriteSet) (n : UInt64) (i : UInt32) (o : Owner) (r : ObjectRef),
    ws.WellFormed t → t.occupy ws n i o = .ok (ws', r) → ws'.WellFormed t

/-- `occupy` keeps the copies of a buffer fitting: it moves one slot from
free to allocated in the copies of the slot and of the counts of its pool. -/
def OccupyFits : Prop :=
  ∀ (t : ObjectTable) (ws ws' : WriteSet) (n : UInt64) (i : UInt32) (o : Owner) (r : ObjectRef),
    ws.WellFormed t → ws.Fits t → t.occupy ws n i o = .ok (ws', r) → ws'.Fits t

/-- `release` keeps a buffer well-formed. -/
def ReleaseWellFormed : Prop :=
  ∀ (t : ObjectTable) (ws ws' : WriteSet) (r : ObjectRef) (k : Kind),
    ws.WellFormed t → t.release ws r k = .ok ws' → ws'.WellFormed t

/-- `release` keeps the copies of a buffer fitting: it moves one slot from
allocated to free at the next generation, or to retired at $2^{64} - 1$, in
the copies of the slot and of the counts of its pool. -/
def ReleaseFits : Prop :=
  ∀ (t : ObjectTable) (ws ws' : WriteSet) (r : ObjectRef) (k : Kind),
    ws.WellFormed t → ws.Fits t → t.release ws r k = .ok ws' → ws'.Fits t

/-- `discard` gives a well-formed buffer whose copies fit a well-formed table. -/
def DiscardWellFormed : Prop :=
  ∀ (ws : WriteSet) (t : ObjectTable), t.WellFormed → ws.discard.WellFormed t ∧ ws.discard.Fits t

/-- `commit` of a well-formed buffer whose copies fit writes a well-formed
table. -/
def CommitWellFormed : Prop :=
  ∀ (ws : WriteSet) (t t' : ObjectTable) (a a' : Audit) (armed : Bool),
    ws.WellFormed t → ws.Fits t → ws.commit t a armed = .ok (t', a') → t'.WellFormed

/-- `charge` keeps the limits of a record. -/
def ChargeWithinLimits : Prop :=
  ∀ (r r' : QuotaRecord) (i : Item) (n : UInt64) (c : AllocClass),
    r.WithinLimits → r.charge i n c = .ok r' → r'.WithinLimits

/-- `credit` keeps the limits of a record. -/
def CreditWithinLimits : Prop :=
  ∀ (r r' : QuotaRecord) (i : Item) (n : UInt64) (c : AllocClass),
    r.WithinLimits → r.credit i n c = .ok r' → r'.WithinLimits

/-- `split` keeps the limits of both records: the share is at most what the
parent has left. -/
def SplitWithinLimits : Prop :=
  ∀ (p c p' c' : QuotaRecord) (i : SplitItem) (n : UInt64),
    p.WithinLimits → c.WithinLimits → p.split c i n = .ok (p', c') →
      p'.WithinLimits ∧ c'.WithinLimits

/-- `merge` keeps the limits of both records: the child's limits that it takes
bound no usage. -/
def MergeWithinLimits : Prop :=
  ∀ (p c p' c' : QuotaRecord),
    p.WithinLimits → c.WithinLimits → p.merge c = .ok (p', c') → p'.WithinLimits ∧ c'.WithinLimits

/-- `start_root` keeps the limits of a record. -/
def StartRootWithinLimits : Prop :=
  ∀ (r r' : QuotaRecord) (l : Limits), r.WithinLimits → r.startRoot l = .ok r' → r'.WithinLimits

/-- `split` transfers limit: for every split item, the limits of the two
records add up to what they did, and every usage is unchanged. -/
def SplitKeepsLimits : Prop :=
  ∀ (p c p' c' : QuotaRecord) (i : SplitItem) (n : UInt64), p.split c i n = .ok (p', c') →
    ∀ j ∈ SplitItem.all,
      (p'.get j.item).limit.toNat + (c'.get j.item).limit.toNat =
        (p.get j.item).limit.toNat + (c.get j.item).limit.toNat ∧
      ∀ k ∈ Item.all, (p'.get k).used = (p.get k).used ∧ (c'.get k).used = (c.get k).used

/-- `merge` returns limits: for every split item the limits of the two records
add up to what they did, the child's are 0 afterwards, and every usage is
unchanged. -/
def MergeKeepsLimits : Prop :=
  ∀ (p c p' c' : QuotaRecord), p.merge c = .ok (p', c') →
    ∀ j ∈ SplitItem.all,
      (p'.get j.item).limit.toNat = (p.get j.item).limit.toNat + (c.get j.item).limit.toNat ∧
      (c'.get j.item).limit = 0 ∧
      ∀ k ∈ Item.all, (p'.get k).used = (p.get k).used ∧ (c'.get k).used = (c.get k).used

/-! ## The transitions of the composed layer

For each transition, one lemma that it keeps the state well-formed and one
that it keeps the functional invariants, Conservation among them, on a
well-formed state. -/

/-- The boot of the root keeps the state well-formed. -/
def BootRootWellFormed : Prop :=
  ∀ (s s' : Kernel) (committed loaded pages caps : UInt64) (armed : Bool),
    s.WellFormed → s.apply (.bootRoot committed loaded pages caps armed) = some (.ok s') →
      s'.WellFormed

/-- The boot of the root keeps the functional invariants: the root's pair is
the kernel domain's, charged to its control usage of child processes, and
its starting limits are the root's starting limits. -/
def BootRootHolds : Prop :=
  ∀ (s s' : Kernel) (committed loaded pages caps : UInt64) (armed : Bool),
    s.WellFormed → s.Holds →
      s.apply (.bootRoot committed loaded pages caps armed) = some (.ok s') → s'.Holds

/-- The creation of an endpoint or a notification keeps the state well-formed. -/
def CreateWellFormed : Prop :=
  ∀ (s s' : Kernel) (caller : ObjectRef) (k : SimpleKind) (cls : AllocClass) (armed : Bool),
    s.WellFormed → s.apply (.create caller k cls armed) = some (.ok s') → s'.WellFormed

/-- The creation of an endpoint or a notification keeps the functional
invariants. -/
def CreateHolds : Prop :=
  ∀ (s s' : Kernel) (caller : ObjectRef) (k : SimpleKind) (cls : AllocClass) (armed : Bool),
    s.WellFormed → s.Holds → s.apply (.create caller k cls armed) = some (.ok s') → s'.Holds

/-- The creation of a process and its thread keeps the state well-formed. -/
def SpawnWellFormed : Prop :=
  ∀ (s s' : Kernel) (creator : ObjectRef) (shares : Limits) (pages caps : UInt64) (armed : Bool),
    s.WellFormed → s.apply (.spawn creator shares pages caps armed) = some (.ok s') →
      s'.WellFormed

/-- The creation of a process and its thread keeps the functional invariants:
the shares move from the creator's limits to the child's. -/
def SpawnHolds : Prop :=
  ∀ (s s' : Kernel) (creator : ObjectRef) (shares : Limits) (pages caps : UInt64) (armed : Bool),
    s.WellFormed → s.Holds → s.apply (.spawn creator shares pages caps armed) = some (.ok s') →
      s'.Holds

/-- The release of an endpoint or a notification keeps the state well-formed. -/
def ReleaseObjectWellFormed : Prop :=
  ∀ (s s' : Kernel) (r : ObjectRef) (k : SimpleKind) (cls : AllocClass) (holder : Option ObjectRef)
    (armed : Bool),
    s.WellFormed → s.apply (.releaseObject r k cls holder armed) = some (.ok s') → s'.WellFormed

/-- The release of an endpoint or a notification keeps the functional
invariants. -/
def ReleaseObjectHolds : Prop :=
  ∀ (s s' : Kernel) (r : ObjectRef) (k : SimpleKind) (cls : AllocClass) (holder : Option ObjectRef)
    (armed : Bool),
    s.WellFormed → s.Holds → s.apply (.releaseObject r k cls holder armed) = some (.ok s') →
      s'.Holds

/-- The reap of a process keeps the state well-formed. -/
def ReapWellFormed : Prop :=
  ∀ (s s' : Kernel) (target thread : ObjectRef) (cls : AllocClass) (armed : Bool),
    s.WellFormed → s.apply (.reap target thread cls armed) = some (.ok s') → s'.WellFormed

/-- The reap of a process keeps the functional invariants: the process, whose
usages but its page-table pages are 0, owns no slot, and its limits return
to its owner. -/
def ReapHolds : Prop :=
  ∀ (s s' : Kernel) (target thread : ObjectRef) (cls : AllocClass) (armed : Bool),
    s.WellFormed → s.Holds → s.apply (.reap target thread cls armed) = some (.ok s') → s'.Holds

/-- A step of a counted item keeps the state well-formed. -/
def CountWellFormed : Prop :=
  ∀ (s s' : Kernel) (d : ObjectRef) (i : CountedItem) (n : UInt64) (dir : Direction) (armed : Bool),
    s.WellFormed → s.apply (.count d i n dir armed) = some (.ok s') → s'.WellFormed

/-- A step of a counted item keeps the functional invariants: it charges or
credits the item and changes the abstract count of the domain by the same
amount. -/
def CountHolds : Prop :=
  ∀ (s s' : Kernel) (d : ObjectRef) (i : CountedItem) (n : UInt64) (dir : Direction) (armed : Bool),
    s.WellFormed → s.Holds → s.apply (.count d i n dir armed) = some (.ok s') → s'.Holds

/-! ## Reachable states

The invariants hold on every state that the entries of the kernel reach, with
no premise but reachability: from the return of `ObjectTable::new` on and
after every write-back of the composed layer, also while processes are
destroyed. -/

/-- Every reachable state is well-formed. -/
def ReachableWellFormed : Prop := ∀ s : Kernel, Kernel.Reachable s → s.WellFormed

/-- **Conservation, statement 1, on every reachable state.** The usages of
different calling domains never overlap: each domain's usage of each item is
what it owns, and the owner of every allocated slot is a live domain. -/
def ReachableUsagesOwned : Prop :=
  ∀ s : Kernel, Kernel.Reachable s → s.OwnersLive ∧ s.UsagesOwned

/-- **Conservation, statement 2, on every reachable state.** The usages of all
calling domains add up to what is allocated for each item. -/
def ReachableUsagesAllocated : Prop := ∀ s : Kernel, Kernel.Reachable s → s.UsagesAllocated

/-- **Conservation of limits on every reachable state.** For each split item,
the limits of the live domains add up to the root's starting limit. -/
def ReachableLimitsConserved : Prop := ∀ s : Kernel, Kernel.Reachable s → s.LimitsConserved

/-- **No dangling reference on every reachable state.** Every reference that
the table holds is not dangling. -/
def ReachableNoDangling : Prop := ∀ s : Kernel, Kernel.Reachable s → s.table.NoDangling

end Krepi.SpecProperties.Objects
