module

public import Krepi.SpecProperties.Creation.Errors

/-!
# Creation: properties of the entries

Seven properties of the nine entries of the component, beside the order of its errors
(`Krepi.SpecProperties.Creation.Errors`)
(`docs/domains/objects-capabilities/creation/contract.md`):

1. `CreationNeedsOwnRight`: a creation takes a capability of its caller to the caller's own
   process with CREATE, and a grant one with GRANT and the rights that it gives (`Rights`).
2. `ChildStartsWithGiven`: the table of a new child holds copies of capabilities of its
   creator, for its fixed slots and its grants, and nothing else (`Initial capabilities`).
3. `CreationCharged`: the owner and the first capability of each new object, and the quota
   records of the caller, the child, the root and the kernel domain, field by field
   (`Quotas and admission`, `Capabilities of new objects`, `The boot of the root`).
4. `CommitRechecks`: a commit succeeds exactly when every condition of its checks holds of
   the state in which it runs (`Child processes`, The commit).
5. `RefusalChangesNothing`: a refused call gives no state and no plan, and an armed
   fault-injection point refuses exactly the calls that would succeed (`Check and execute`).
6. `WritesWithinKeys`: a call that succeeds leaves every item outside its write set as it
   was, and a commit has at most 31 items and the boot 10 (`Check and execute`).
7. `PlansInOrder`: the plans of a creation, one at a time in the order of the contract, and
   then the result (`Child processes`, After the write-back).

The statements about a state take the invariants of the component as their premises, those
of the capabilities component and of the budget ledger among them. The expected values are
written from the contract: a right, an address and a size as a number, a handle as
$65536 g + s$. The definitions below read a state; none is an entry or a check of the
specification of this component.
-/

@[expose] public section

namespace Krepi.SpecProperties.Creation

open Krepi.Spec
open Krepi.Spec.Creation
open Krepi.Spec.Capabilities (Entry EntryRef objectKind)
open Krepi.Spec.BudgetLedger (Class)
open Krepi.Spec.Objects (Item ItemQuota Kind ObjectRef Owner Pool)

/-! ## 1. The creation right -/

/-- The handle `h` names a usable capability in the table of the live process `p`: its entry, at
the generation of the handle, holds every right of `rights` and names a live object, neither it
nor a live ancestor of it is marked for revocation, it is not the source of a move, and `q`
holds of it. An entry is not the source of a move when its `moving` is none as the lookup reads it,
by the generation 0 alone (`EntryRef.isNone`); the invariants bind no other field of such a
reference. -/
def Usable (c : Core) (p : ObjectRef) (h : UInt64) (rights : Nat) (q : Entry → Bool) : Prop :=
  ∃ e ∈ c.caps.state.entry? p.slot.toNat (h.toNat % 65536),
    e.state = .usable ∧ e.epoch = p.generation ∧ e.generation.toNat = h.toNat / 65536 ∧
      rights &&& e.rights.toNat = rights ∧ (c.table.resolve e.object (objectKind e.kind)).isOk ∧
      e.revocation = .clear ∧ c.caps.state.markedAncestor e.path = false ∧
      e.moving.isNone = true ∧ q e = true

/-- `h` is the creation right of the process `p` on itself: a capability to `p` with CREATE, the
bit 4. -/
def OwnRight (c : Core) (p : ObjectRef) (h : UInt64) : Prop :=
  Usable c p h 16 fun e => e.kind == .process && e.object == p

/-- **A creation needs the creator's own right** (`Rights`; CREA-R01). Each of the four entries
that take `create` succeeds only with a usable capability of the caller, or of the creator, to its
own live process with CREATE; `create_endpoint` only with one of CONTROL, the bit 1, on the thread
that it binds; and `spawn_grant`, and `spawn_commit` for each grant of its staging, only with one
that has GRANT, the bit 2, and the rights that the grant gives. -/
def CreationNeedsOwnRight : Prop :=
  ∀ s : State, FirstCaps.Holds s.core.caps → s.Holds →
    (∀ caller create thread slot armed r,
      s.createEndpoint caller create thread slot armed = .ok r →
        OwnRight s.core caller create ∧ Usable s.core caller thread 2 (·.kind == .thread)) ∧
    (∀ caller create slot armed r, s.createNotification caller create slot armed = .ok r →
      OwnRight s.core caller create) ∧
    (∀ caller create r1 r2 r3 image armed s',
      s.spawnBegin caller create r1 r2 r3 image armed = .ok s' → OwnRight s.core caller create) ∧
    (∀ caller source rights slot armed s',
      s.spawnGrant caller source rights slot armed = .ok s' →
        Usable s.core caller source (4 ||| rights.toNat) fun _ => true) ∧
    ∀ decode creator thread a now armed r,
      s.spawnCommit decode creator thread a now armed = .ok r →
        OwnRight s.core creator a.create ∧ ∃ t ∈ stagedBy s creator, ∀ g ∈ t.grants,
          Usable s.core creator g.source (4 ||| g.rights.toNat) fun _ => true

/-! ## 2. The initial capabilities of a child -/

/-- The reference of the entry of slot `slot` of the table of the process `p`. -/
def entryRef (c : Core) (p : ObjectRef) (slot : Nat) : Option EntryRef :=
  (c.caps.state.entry? p.slot.toNat slot).map fun e =>
    ⟨p.slot, p.generation, UInt16.ofNat slot, e.generation⟩

/-- Slot `slot` of the table of `child` in `c'` holds, at generation 1, a usable copy with the
rights `rights` of the entry of slot `i` of the table of `creator`: of the same kind and object
and with its badge, whose path is that entry and then its live ancestors. -/
def Copied (c' : Core) (creator child : ObjectRef) (i : Nat) (rights slot : UInt64) : Prop :=
  ∃ e ∈ c'.caps.state.entry? child.slot.toNat slot.toNat,
    ∃ e0 ∈ c'.caps.state.entry? creator.slot.toNat i, ∃ r0 ∈ entryRef c' creator i,
      e.state = .usable ∧ e.generation = 1 ∧ e.epoch = child.generation ∧
        e.rights.toNat = rights.toNat ∧ e.revocation = .clear ∧ e.moving = .none ∧
        e.kind = e0.kind ∧ e.object = e0.object ∧ e.badge = e0.badge ∧
        e.path = r0 :: e0.path.filter c'.caps.state.live

/-- **A child starts with what its creator gives it** (`Initial capabilities`; CREA-R06,
CREA-R01). After a commit, for the slots, the masks and the grants that were staged:

- slot 0 of the table of the child holds a copy of the creator's new capability to the child with
  the mask of the process, slot 1 one of its new capability to the thread of the child with the
  mask of the thread, each when its mask is not 0, and the slot of each grant a copy of its source
  with its rights; every other slot is empty, that of a mask of 0 among them;
- every entry of every other table, but the two of the creator that the commit fills, is as it was
  except the links that a copy of it or of its parent changes (`unlinked`), and each entry of the
  creator has the children that it had and after them its copies of this commit, in the order in
  which the commit makes them; so every initial capability descends from its creator's;
- the child has a usable capability to its own process with CREATE exactly when the mask of the
  process has the bit 4;
- the child is alive, without a child, and its thread is ready; it comes last among the children of
  its creator, after the earlier ones in their order, and every other process has the children that
  it had, in their order. -/
def ChildStartsWithGiven : Prop :=
  ∀ (s s' : State) decode creator thread a now step,
    FirstCaps.Holds s.core.caps → s.Holds → s.core.CreatorRuns creator thread →
      s.spawnCommit decode creator thread a now false = .ok (s', step) →
        ∃ t ∈ stagedBy s creator, ∃ new ∈ childOf s' creator,
          let r := t.request
          let c' := s'.core
          let entryAt (i : Nat) := c'.caps.state.entry? new.1.slot.toNat i
          (r.processMask ≠ 0 →
            Copied c' creator new.1 r.processSlot.toNat r.processMask 0) ∧
          (r.threadMask ≠ 0 → Copied c' creator new.1 r.threadSlot.toNat r.threadMask 1) ∧
          (∀ g ∈ t.grants, Copied c' creator new.1 (g.source.toNat % 65536) g.rights g.slot) ∧
          (∀ i < c'.caps.state.slots,
            (i = 0 ∧ r.processMask ≠ 0) ∨ (i = 1 ∧ r.threadMask ≠ 0) ∨
              i ∈ t.grants.map (·.slot.toNat) ∨ (entryAt i).all (!·.filled) = true) ∧
          (∀ p i, (p = creator.slot.toNat ∧ (i = r.processSlot.toNat ∨ i = r.threadSlot.toNat)) ∨
            p = new.1.slot.toNat ∨ (c'.caps.state.entry? p i).map unlinked =
              (s.core.caps.state.entry? p i).map unlinked) ∧
          (∀ i < c'.caps.state.slots, ∀ r0 ∈ entryRef c' creator i, c'.caps.state.children r0 =
            s.core.caps.state.children r0 ++ ((initialSlots t).filter (·.1 = i)).map fun x =>
              ⟨new.1.slot, new.1.generation, UInt16.ofNat x.2, 1⟩) ∧
          ((∃ i < c'.caps.state.slots, ∃ e ∈ entryAt i, e.state = .usable ∧ e.kind = .process ∧
              e.object = new.1 ∧ 16 &&& e.rights.toNat = 16) ↔ 16 ≤ r.processMask.toNat) ∧
          c'.alive[new.1.slot.toNat]? = some true ∧ c'.ready[new.2]? = some true ∧
          ∀ i < c'.links.length, c'.childrenAt i =
            s.core.childrenAt i ++ if i = creator.slot.toNat then [new.1.slot.toNat] else []

/-! ## 3. The charges, the owners and the first capabilities -/

/-- The limit, the ordinary and the control usage of an item, as numbers. -/
def amounts (q : ItemQuota) : Nat × Nat × Nat :=
  (q.limit.toNat, q.ordinary.toNat, q.control.toNat)

/-- A new object `r` of the kind `k` in the pool `q`: its slot was free and holds it for `owner`,
and slot `slot` of the table of `p` holds its first capability, usable, with the rights `rights`,
without a badge, an ancestor or a sibling, at the generation that the slot had. -/
def FirstCapability (c c' : Core) (q : Pool) (k : Kind) (owner : Owner) (p : ObjectRef)
    (slot rights : Nat) (r : ObjectRef) : Prop :=
  (c.table.slot? q r.slot.toNat).any (·.isFree) = true ∧
    c'.objectAt q r.slot.toNat = some r ∧ c'.ownerAt q r.slot.toNat = some owner ∧
    ∃ e ∈ c'.caps.state.entry? p.slot.toNat slot,
      e.state = .usable ∧ e.epoch = p.generation ∧ e.kind = k ∧ e.object = r ∧
        e.rights.toNat = rights ∧ e.badge = 0 ∧ e.path = [] ∧ e.previous = .none ∧ e.next = .none ∧
        e.revocation = .clear ∧ e.moving = .none ∧
        e.generation = (c.caps.state.view p slot).generation

/-- The charges of a new endpoint or notification, of the item `item` and the kind `k`: the object
and one capability slot, ordinary, to the caller, whose other amounts and limits stay; the kernel
domain nothing. The handle `h` is that of the first capability, which has the rights 1, 2, 4 and
8. -/
def ObjectCharged (c c' : Core) (caller : ObjectRef) (q : Pool) (k : Kind) (item : Item)
    (slot h : UInt64) : Prop :=
  (∀ i ∈ Item.all, amounts (quotaOf c' caller i) =
      let (l, o, x) := amounts (quotaOf c caller i)
      if i = item ∨ i = .capabilitySlots then (l, o + 1, x) else (l, o, x)) ∧
    c'.table.kernel = c.table.kernel ∧
    ∃ e ∈ c'.caps.state.entry? caller.slot.toNat slot.toNat,
      h.toNat = 65536 * e.generation.toNat + slot.toNat ∧
        FirstCapability c c' q k (.process caller) caller slot.toNat 15 e.object

/-- **Creations are charged to their creator** (`Quotas and admission`, Items of each creation;
`Capabilities of new objects`; `The boot of the root`, Write; CREA-R02, R03, R07, R09, R10). Every
new object has its creator as its owner, the kernel domain for the root's, and a first capability
in the slot that the call names, with every right of its kind; and field by field, with every
amount that is not named unchanged:

- a creation of an endpoint or a notification is `ObjectCharged`;
- a commit lowers the five split limits of the creator by the shares and charges it one child
  process and two capability slots; the child has the shares as those limits, `capability_slots`
  capability slots and its table pool as the others, and uses its private pages, as many
  capability slots as its initial capabilities, and its table pool; the kernel domain is charged
  nothing. The page pool lends the private pages, and the lowest ASID that is free and below its
  last generation is held at its next, for the address space of the child;
- the boot charges the pair of the root to the control usage of child processes of the kernel
  domain, and nothing else to it; the root has the ordinary capacities, `committed` and
  `root_private_pages` as its split limits, and uses its private pages, two capability slots and
  its table pool; it is alive, and its thread is ready. -/
def CreationCharged : Prop :=
  (∀ (s s' : State) caller create thread slot h, FirstCaps.Holds s.core.caps → s.Holds →
      s.createEndpoint caller create thread slot false = .ok (s', h) →
        ObjectCharged s.core s'.core caller .endpoint .endpoint .endpoints slot h) ∧
    (∀ (s s' : State) caller create slot h, FirstCaps.Holds s.core.caps → s.Holds →
      s.createNotification caller create slot false = .ok (s', h) →
        ObjectCharged s.core s'.core caller .notification .notification .notifications slot h) ∧
    (∀ (s s' : State) decode creator thread a now step, FirstCaps.Holds s.core.caps → s.Holds →
      s.core.CreatorRuns creator thread →
      s.spawnCommit decode creator thread a now false = .ok (s', step) →
        ∃ t ∈ stagedBy s creator, ∃ new ∈ childOf s' creator, ∃ th ∈ s'.core.objectAt .thread new.2,
          let r := t.request
          let c := s.core
          let c' := s'.core
          let pages := Loader.privatePagesOf t.plan.segments + s.limits.imageStackPages.toNat
          let given := (initialSlots t).length
          let tables := c.table.caps.tablePool.toNat
          let share : Item → Nat
            | .childProcesses => r.shares.childProcesses.toNat
            | .endpoints => r.shares.endpoints.toNat
            | .notifications => r.shares.notifications.toNat
            | .committedPages => r.shares.committedPages.toNat
            | .loadedPages => r.shares.loadedPages.toNat
            | .capabilitySlots | .pageTables => 0
          (∀ i ∈ Item.all, amounts (quotaOf c' creator i) =
            let (l, o, x) := amounts (quotaOf c creator i)
            (l - share i,
              o + (if i = .childProcesses then 1 else if i = .capabilitySlots then 2 else 0), x)) ∧
          (∀ i ∈ Item.all, amounts (quotaOf c' new.1 i) =
            if i = .capabilitySlots then (c.caps.state.slots, given, 0)
            else if i = .pageTables then (tables, tables, 0)
            else (share i, if i = .loadedPages then pages else 0, 0)) ∧
          c'.table.kernel = c.table.kernel ∧
          FirstCapability c c' .process .process (.process creator) creator r.processSlot.toNat 31
            new.1 ∧
          FirstCapability c c' .thread .thread (.process creator) creator r.threadSlot.toNat 15
            th ∧
          c'.freeFrames + pages = c.freeFrames ∧
          ∃ i ∈ c.asids.findIdx? (fun x => !x.held && x.generation.toNat < 2 ^ 64 - 1),
            ∃ x ∈ c.asids[i]?, c'.asids = c.asids.set i ⟨true, x.generation + 1⟩ ∧
            c'.spaces[new.1.slot.toNat]? = some (some ⟨i + 1, x.generation + 1⟩)) ∧
    ∀ (s s' : State) committed (plan : RootPlan) now step, FirstCaps.Holds s.core.caps → s.Holds →
      s.bootRoot committed plan now false = .ok (s', step) →
        ∃ i < s'.records.length, ∃ root ∈ s'.core.objectAt .process i,
          ∃ new ∈ childOf s' root, ∃ th ∈ s'.core.objectAt .thread new.2,
            let c := s.core
            let c' := s'.core
            let ordinary (q : Pool) := c.table.capacity q - c.table.reserve q
            let tables := c.table.caps.tablePool.toNat
            new.1 = root ∧ c'.alive[i]? = some true ∧ c'.ready[new.2]? = some true ∧
            (∀ i ∈ Item.all, amounts (c'.table.kernel.get i) =
              let (l, o, x) := amounts (c.table.kernel.get i)
              (l, o, if i = .childProcesses then x + 1 else x)) ∧
            (∀ i ∈ Item.all, amounts (quotaOf c' root i) = match i with
              | .childProcesses => (min (ordinary .process) (ordinary .thread), 0, 0)
              | .endpoints => (ordinary .endpoint, 0, 0)
              | .notifications => (ordinary .notification, 0, 0)
              | .capabilitySlots => (c.caps.state.slots, 2, 0)
              | .committedPages => (committed.toNat, 0, 0)
              | .loadedPages => (s.limits.rootPrivatePages.toNat, rootPages plan, 0)
              | .pageTables => (tables, tables, 0)) ∧
            FirstCapability c c' .process .process .kernel root 0 31 root ∧
            FirstCapability c c' .thread .thread .kernel root 1 15 th

/-! ## 4. The conditions of a commit -/

/-- A slot of the table of `p` that a creation can fill: no capability of `p`, and not retired. -/
def Vacant (c : Core) (p : ObjectRef) (slot : Nat) : Prop :=
  ∃ e ∈ c.caps.state.entry? p.slot.toNat slot,
    e.epoch ≠ p.generation ∨ e.state = .empty

/-- **A commit checks again what can have changed** (`Child processes`, The commit, Checks; Early
checks; CREA-R04). With the thread that the dispatch gives, `spawn_commit` succeeds exactly when
all of this holds of the state in which it runs, whatever held when the creation was staged:

- the register of the classes names two, neither above the class of the thread; the amount of the
  class is not 0, that of a higher class is, and the thread holds every amount;
- the creator still has its creation right, and for each grant a usable source with GRANT and the
  rights of the grant whose copy is at most 16 deep;
- the staged plan has an RX segment that holds the entry, a multiple of 4, and its private pages are
  within `image_private_pages`, within their share and free;
- the two slots of the creator's table can be filled, and each share, that of child processes with
  the child itself, is within the limit of the creator together with what it uses;
- an ordinary process slot and thread slot are free, and an ASID below its last generation. -/
def CommitRechecks : Prop :=
  ∀ (s : State) decode creator thread (a : CommitArguments) now,
    FirstCaps.Holds s.core.caps → s.Holds → s.core.CreatorRuns creator thread →
      let c := s.core
      let own := c.ledger.state.recordAt thread.slot.toNat
      let free (q : Pool) := ∃ i < c.table.capacity q - c.table.reserve q,
        (c.table.slot? q i).any (·.isFree) = true
      let within (i : Item) (n : Nat) :=
        (quotaOf c creator i).ordinary.toNat + n ≤ (quotaOf c creator i).limit.toNat
      ((s.spawnCommit decode creator thread a now false).isOk ↔
        a.classAndCeiling.toNat < 65536 ∧
        (∃ k ∈ decode (UInt64.ofNat (a.classAndCeiling.toNat % 256)),
          ∃ m ∈ decode (UInt64.ofNat (a.classAndCeiling.toNat / 256)),
            k.level ≤ own.cls.level ∧ m.level ≤ own.cls.level ∧ a.amounts.get k ≠ 0 ∧
            ∀ j ∈ Class.all, (k.level < j.level → a.amounts.get j = 0) ∧
              (a.amounts.get j).toNat ≤ own.holding j) ∧
        OwnRight c creator a.create ∧
        (∃ t ∈ stagedBy s creator,
          let r := t.request
          let pages := Loader.privatePagesOf t.plan.segments + s.limits.imageStackPages.toNat
          (∀ g ∈ t.grants, Usable c creator g.source (4 ||| g.rights.toNat) fun e =>
            decide ((e.path.filter c.caps.state.live).length < 16)) ∧
          (∃ x ∈ t.plan.segments, x.flags = 5 ∧ x.address.toNat ≤ a.entry.toNat ∧
            a.entry.toNat < x.address.toNat + x.memoryBytes.toNat) ∧ a.entry.toNat % 4 = 0 ∧
          pages ≤ s.limits.imagePrivatePages.toNat ∧ pages ≤ r.shares.loadedPages.toNat ∧
          pages ≤ c.freeFrames ∧
          Vacant c creator r.processSlot.toNat ∧ Vacant c creator r.threadSlot.toNat ∧
          within .childProcesses (r.shares.childProcesses.toNat + 1) ∧
          within .endpoints r.shares.endpoints.toNat ∧
          within .notifications r.shares.notifications.toNat ∧
          within .committedPages r.shares.committedPages.toNat ∧
          within .loadedPages r.shares.loadedPages.toNat) ∧
        free .process ∧ free .thread ∧
        ∃ x ∈ c.asids, x.held = false ∧ x.generation.toNat < 2 ^ 64 - 1)

/-! ## 5. Refusals -/

/-- What an entry gives with its fault-injection point armed, `r true`, for what it gives without,
`r false`: the injected fault, which it gives nowhere else, for a success, and every error as it is.
-/
def FaultsLast {α : Type} (r : Bool → Except Error α) : Prop :=
  (r true = match r false with
    | .ok _ => .error .injectedFault
    | .error e => .error e) ∧ r false ≠ .error .injectedFault

/-- **A refusal changes nothing** (`Errors`; `Check and execute`; CREA-R08). A call that is refused
gives its error and neither a state nor a step, by the type of its result: the kernel keeps the
state from before the call, with every staging record and cursor, and has no plan to execute. This
states what the types do not, on every state and for all arguments: each of the eight entries whose
write phase has a fault-injection point fails with the injected fault, when the point is armed,
exactly where the same call without it succeeds, and with the same error everywhere else. So a fault
takes the place of the whole write phase, after every check, and the same call then succeeds on the
state that stays. `acknowledge` has no such point. -/
def RefusalChangesNothing : Prop :=
  ∀ s : State,
    (∀ caller create thread slot, FaultsLast (s.createEndpoint caller create thread slot)) ∧
    (∀ caller create slot, FaultsLast (s.createNotification caller create slot)) ∧
    (∀ caller create r1 r2 r3 image, FaultsLast (s.spawnBegin caller create r1 r2 r3 image)) ∧
    (∀ caller segment, FaultsLast (s.spawnSegment caller segment)) ∧
    (∀ caller source rights slot, FaultsLast (s.spawnGrant caller source rights slot)) ∧
    (∀ decode creator thread a now, FaultsLast (s.spawnCommit decode creator thread a now)) ∧
    (∀ caller, FaultsLast (s.spawnAbort caller)) ∧
    (∀ committed plan now, FaultsLast (s.bootRoot committed plan now)) ∧
    ∀ process, s.acknowledge process ≠ .error .injectedFault

/-! ## 6. The write sets -/

/-- **A call writes within its write set** (`Check and execute`, The write set of a commit and that
of the boot of the root; CREA-R04, CREA-R08). A call that succeeds leaves every item that its write
set does not name as it was: 4 items for a creation of one object; the process slot of the caller
alone for a staging operation, whose record then stages what the call adds, or nothing; those of
`State.commitKeys` for a commit, each once and at most 31; those of `State.bootKeys` for the boot,
each once and 10; and for `acknowledge` the slot of its process, with the thread slot of the child,
or of the root, when it gives the result. An item holds more fields than a call writes: a creation
of one object changes the capabilities layer alone, that of an endpoint also the bound threads, and
a commit, of the fields that this component adds to its two layers, those of `committed`. The ASIDs
and the free frames are in no write set: the commit takes them as `CreationCharged` states, and the
boot the ASID 1, at generation 1. -/
def WritesWithinKeys : Prop :=
  ∀ s s' : State, FirstCaps.Holds s.core.caps → s.Holds →
    let record (p : ObjectRef) := [Key.slot .process p.slot.toNat]
    let taken := s'.core.asids = s.core.asids ∧ s'.core.freeFrames = s.core.freeFrames
    (∀ caller create thread slot h, s.createEndpoint caller create thread slot false = .ok (s', h) →
      let keys := s.core.createKeys caller .endpoint slot
      State.SameOutside keys s s' ∧ keys.Nodup ∧ keys.length = 4 ∧
        s' = { s with core.caps := s'.core.caps, core.bound := s'.core.bound }) ∧
    (∀ caller create slot h, s.createNotification caller create slot false = .ok (s', h) →
      let keys := s.core.createKeys caller .notification slot
      State.SameOutside keys s s' ∧ keys.Nodup ∧ keys.length = 4 ∧
        s' = { s with core.caps := s'.core.caps }) ∧
    (∀ caller create r1 r2 r3 image, s.spawnBegin caller create r1 r2 r3 image false = .ok s' →
      ∃ e ∈ s.directory[image.toNat]?, s' = staging s caller (some (begun r1 r2 r3 image e))) ∧
    (∀ caller segment, s.spawnSegment caller segment false = .ok s' → ∃ t ∈ stagedBy s caller,
      s' = staging s caller (some { t with plan.segments := t.plan.segments ++ [segment] })) ∧
    (∀ caller source rights slot, s.spawnGrant caller source rights slot false = .ok s' →
      ∃ t ∈ stagedBy s caller,
        s' = staging s caller (some { t with grants := t.grants ++ [⟨source, rights, slot⟩] })) ∧
    (∀ caller, s.spawnAbort caller false = .ok s' → s' = staging s caller none) ∧
    (∀ decode creator thread a now step, s.core.CreatorRuns creator thread →
      s.spawnCommit decode creator thread a now false = .ok (s', step) →
        let keys := s.commitKeys decode creator thread a
        State.SameOutside keys s s' ∧ keys.Nodup ∧ keys.length ≤ 31 ∧
          ∃ new ∈ childOf s' creator, s' = committed s s' creator new.1 new.2) ∧
    (∀ process step, s.acknowledge process = .ok (s', step) → taken ∧
      match step, childOf s process with
      | .plan _, _ => State.SameOutside (record process) s s' ∧ s'.core = s.core
      | _, some (_, j) => State.SameOutside (.slot .thread j :: record process) s s'
      | _, none => False) ∧
    ∀ committed plan now step, s.bootRoot committed plan now false = .ok (s', step) →
      State.SameOutside s.bootKeys s s' ∧ s.bootKeys.Nodup ∧ s.bootKeys.length = 10 ∧
        s'.core.freeFrames = s.core.freeFrames ∧ s'.core.asids = s.core.asids.set 0 ⟨true, 1⟩

/-! ## 7. The plans -/

/-- The plans of the image `p` in the order of the contract (`Child processes`, After the
write-back, steps 4 to 6), with the private pages numbered in that order: the copy of the lower
kernel set; for page `j` of each segment, with the flags 4, 5 and 6 for R, RX and RW, the mapping
of its page of the boot bundle for reading, or for reading and execution, or, for writing, the copy
of the bytes of the file that the page holds, if any, and then the mapping of its private page; and
the mapping of each page of the initial stack, the highest pages of the window. -/
def imagePlans (p : Loader.Plan) (l : Loader.Limits) : List Plan :=
  .cloneKernel ::
    (p.segments.zipIdx.flatMap fun (t, n) =>
      (List.range (t.memoryBytes.toNat / 4096)).flatMap fun j =>
        let address := t.address.toNat + 4096 * j
        let offset := p.offset.toNat + t.offset.toNat + 4096 * j
        let page := Loader.privatePagesOf (p.segments.take n) + j
        let bytes := t.fileBytes.toNat - 4096 * j
        if t.flags = 6 then
          (if bytes = 0 then [] else [.copy offset page (min 4096 bytes)]) ++
            [.map address (.privatePage page) .readWrite]
        else [.map address (.bundle offset) (if t.flags = 5 then .readExecute else .readOnly)]) ++
    (List.range l.imageStackPages.toNat).map fun j =>
      .map (0x4020000000 + 4096 * (l.imageWindowPages.toNat - l.imageStackPages.toNat + j))
        (.privatePage (Loader.privatePagesOf p.segments + j)) .readWrite

/-- The plans of the boot of the root (`The boot of the root`, After the write-back): the copy of
the lower kernel set, and each page of each mapping of the plan of the root in their order. -/
def rootPlans (p : RootPlan) : List Plan :=
  .cloneKernel :: p.mappings.flatMap fun m => (List.range m.pages.toNat).map fun j =>
    .map (m.address.toNat + 4096 * j) (match m.source with
      | .bundle offset => .bundle (offset + 4096 * j)
      | .privatePage n => .privatePage (n + j)) m.access

/-- The handle `h` names slot `i` of the table of `p`, which holds a usable capability of the
kind `k` to the object `r`. -/
def HandleTo (c : Core) (p : ObjectRef) (k : Kind) (r : ObjectRef) (i h : UInt64) : Prop :=
  ∃ e ∈ c.caps.state.entry? p.slot.toNat i.toNat, e.state = .usable ∧
    e.epoch = p.generation ∧ e.kind = k ∧ e.object = r ∧
      h.toNat = 65536 * e.generation.toNat + i.toNat

/-- **The plans come one at a time in the order of the contract** (`Child processes`, After the
write-back and The round trip of plans; `The boot of the root`; CREA-R05, CREA-R10). A commit and
the boot give the copy of the lower kernel set, and the record of the creator, or of the root, holds
the cursor at step 0 beside what was staged, or nothing. While a record holds a cursor at step `i`:

- each `acknowledge` but the last gives the plan `i + 1` of the list and advances the step by 1, and
  changes nothing else, so one plan fewer remains;
- the one after the last plan gives the result, writes the initial context of the thread, with the
  entry and the end of the initial stack, empties the record and changes nothing else; the result of
  a commit is the handles of the creator's capabilities to the child and to its thread; and the
  next `acknowledge` is refused with `InvalidState`;
- the plans of a commit map no address twice, map the private pages each once in their order, as
  many as its charge, and never the guard, the page below the initial stack. -/
def PlansInOrder : Prop :=
  ∀ s : State, FirstCaps.Holds s.core.caps → s.Holds →
    (∀ decode creator thread a now s' step,
      s.spawnCommit decode creator thread a now false = .ok (s', step) →
        step = .plan .cloneKernel ∧ ∃ r ∈ s'.records[creator.slot.toNat]?, ∃ k ∈ r.cursor,
          r.staged = stagedBy s creator ∧ k.entry = a.entry ∧ k.step = 0 ∧ k.root = none) ∧
    (∀ committed plan now s' step, s.bootRoot committed plan now false = .ok (s', step) →
        step = .plan .cloneKernel ∧ ∃ r ∈ s'.records, ∃ k ∈ r.cursor,
          r.staged = none ∧ k.entry = plan.entry ∧ k.step = 0 ∧ k.root = some plan) ∧
    ∀ (p : ObjectRef), ∀ r ∈ s.records[p.slot.toNat]?, ∀ k ∈ r.cursor,
      s.core.objectAt .process p.slot.toNat = some p →
        let plans : List Plan := match k.root, r.staged with
          | some root, _ => rootPlans root
          | none, some t => imagePlans t.plan s.limits
          | none, none => []
        let top := if k.root.isSome then 0x4000200000
          else 0x4020000000 + 4096 * s.limits.imageWindowPages.toNat
        k.step < plans.length ∧ r.next s.limits = plans[k.step + 1]? ∧
        (∀ plan ∈ plans[k.step + 1]?,
          let r' : Record := ⟨r.staged, some { k with step := k.step + 1 }⟩
          s.acknowledge p = .ok ({ s with records := s.records.set p.slot.toNat r' }, .plan plan)) ∧
        (plans.length = k.step + 1 → ∃ new ∈ childOf s p,
          let s' := { s with
            records := s.records.set p.slot.toNat ⟨none, none⟩
            core.contexts := s.core.contexts.set new.2
              (some (Context.Context.new k.entry (UInt64.ofNat top))) }
          s'.acknowledge p = .error .invalidState ∧ match k.root, r.staged, s.acknowledge p with
            | some _, _, .ok (t, .root) => t = s'
            | none, some x, .ok (t, .child h1 h2) => t = s' ∧
              HandleTo s.core p .process k.process x.request.processSlot h1 ∧
              ∃ th ∈ s.core.objectAt .thread new.2,
                HandleTo s.core p .thread th x.request.threadSlot h2
            | _, _, _ => False) ∧
        (k.root = none → ∀ x ∈ r.staged,
          let addresses := plans.filterMap fun
            | Plan.map address _ _ => some address
            | _ => none
          addresses.Nodup ∧ top - 4096 * (s.limits.imageStackPages.toNat + 1) ∉ addresses ∧
            plans.filterMap (fun
              | Plan.map _ (.privatePage n) _ => some n
              | _ => none) = List.range
                (Loader.privatePagesOf x.plan.segments + s.limits.imageStackPages.toNat))

end Krepi.SpecProperties.Creation
