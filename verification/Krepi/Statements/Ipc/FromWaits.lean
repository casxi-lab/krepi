module

public import KrepiGen.Ipc.Funs
public import Krepi.Statements.Basic
public import Krepi.Spec.Objects.WriteSet
public import Krepi.Spec.Ipc.Call
public import Krepi.SpecProperties.Context.Invariants

/-!
# IPC: what the target `waits` proves of the functions that the entries call

Five propositions about `begin`, `deliver`, `complete`, `source_ready` and
`Completion::write` of the waits, as this target extracts them. Each is the
statement of the same name of the target `waits`
(`Krepi.Statements.Waits.Provided`), with a theorem there, over the generated
definitions of this target. So a theorem of this target that takes one of
them as a premise assumes what that target proves of the same function of the
code, and no more. This module proves none of them.

**The text is that of the originals.** Every definition here, its
documentation included, is word for word that of the same name in
`Krepi.Statements.Waits.ObjectsRepresentation`, `Krepi.Statements.Waits.Copies`
or `Krepi.Statements.Waits.Provided`, one section for each. Those modules say
what the definitions leave out and why each proposition has its premises. Only
the generated types and the namespace differ, in the `open` lines at the head of
each section. A definition is here only if one of the five propositions reaches
it. The check of the premises that a target registers compares the texts
(`docs/formal-verification.md`, Premises), so a change of an original is a change
here, and none is made here alone.

**Beside the assumptions of the entries.** The refinement statements of the
entries take the propositions of the same names in
`Krepi.Statements.Ipc.Assumptions`, which are other definitions than these. The
documentation of a proposition here is that of its original, and where it says
that the statement of an entry assumes it, it means that namesake. That a
proposition here gives its namesake is for a theorem to show, and nothing here
says it. The assumptions on the scheduler have no counterpart here: no target
states what its functions do.

**Imports.** Beside the generated definitions, the module imports what the
originals import outside their own target, and nothing below
`Krepi.Statements.Ipc`: the definitions of the same names there could otherwise
be what a name of a copy stands for.
-/

@[expose] public section

section

open Aeneas
open Aeneas.Std (Slice U8 U32 U64 Usize)
open KrepiGen.Ipc
open Krepi.Spec.Objects

namespace Krepi.Statements.Ipc.FromWaits

/-! ## Enumerations -/

/-- A pool of the code as the pool of the specification of the same name. -/
def Objects.poolOf : objects.Pool → Pool
  | .Process => .process
  | .Thread => .thread
  | .Endpoint => .endpoint
  | .Notification => .notification
  | .DeviceDirectory => .deviceDirectory
  | .DeviceGrant => .deviceGrant

/-! ## References, owners and the states of slots -/

/-- A reference of the code as the reference of its pool number, slot number
and generation. -/
def Objects.refOf (r : objects.ObjectRef) : ObjectRef :=
  ⟨word64 r.pool, word32 r.slot, word64 r.generation⟩

/-- An owner of the code as the owner of the specification: the kernel domain,
or the process of the reference. -/
def Objects.ownerOf : objects.ObjectOwner → Owner
  | .Kernel => .kernel
  | .Process r => .process (refOf r)

/-- The state of a slot of the code as the state of the specification. -/
def Objects.stateOf : objects.SlotState → SlotState
  | .Free => .free
  | .Allocated o => .allocated (ownerOf o)
  | .Retired => .retired

/-! ## Quota records -/

/-- The limit and the two usages of an item of the code. -/
def Objects.itemQuotaOf (q : objects.ItemQuota) : ItemQuota :=
  ⟨word64 q.limit, word64 q.ordinary, word64 q.control⟩

/-- A quota record of the code as the record of the specification whose item
of each place, in the order of `QuotaItem`, is the item of that place of its
array of seven. -/
def Objects.recordOf (r : objects.QuotaRecord) : QuotaRecord :=
  let q := fun i => (r.items.val.map itemQuotaOf).getD i .zero
  ⟨⟨q 0, q 1, q 2, q 3, q 4, q 5, q 6⟩⟩

/-! ## Slots and counts -/

/-- A slot as the entries give it and the buffer copies it: the slot of its
state, generation and record. -/
def Objects.slotOf (s : objects.Slot) : Slot :=
  ⟨stateOf s.state, word64 s.generation, recordOf s.record⟩

/-- A slot of the process pool: the slot of its state, generation and the
record of its process. -/
def Objects.processSlotOf (s : objects.ProcessSlot) : Slot :=
  ⟨stateOf s.state, word64 s.generation, recordOf s.record⟩

/-- A slot of another pool, or the slot of the device directory: the slot of
its state and generation, with the record of 0. -/
def Objects.objectSlotOf (s : objects.ObjectSlot) : Slot :=
  ⟨stateOf s.state, word64 s.generation, .zero⟩

/-- The counts of a pool of the code as exact numbers. -/
def Objects.countsOf (c : objects.Counts) : Counts :=
  ⟨c.free.val, c.allocated.val, c.retired.val⟩

/-! ## The capacity record -/

/-- The twelve fields of the capacities of the code as the object part of the
record. -/
def Objects.capacityRecordOf (c : objects.Capacities) : Record :=
  ⟨word32 c.processes, word32 c.threads, word32 c.endpoints, word32 c.notifications,
    word32 c.device_grants, word32 c.capability_slots, word32 c.vm_regions,
    word32 c.reserved_processes, word32 c.reserved_threads, word32 c.reserved_endpoints,
    word32 c.reserved_notifications, word32 c.reserved_device_grants⟩

/-- The capacities of the code as those of the specification: the object part
of the record, the pages of one table pool and the number of CPUs. -/
def Objects.capsOf (c : objects.Capacities) : Capacities :=
  ⟨capacityRecordOf c, word64 c.table_pool, word64 c.cpus⟩

/-! ## The table -/

/-- A table of the code as the table of the specification: its capacities,
its first pool number and the record of the kernel domain; the five carved
pools with the slots of its slices, the device directory with its one slot,
and each pool with the counts of its place in the order of `Pool`. -/
def Objects.tableOf (t : objects.ObjectTable) : ObjectTable :=
  let c := fun i => (t.counts.val.map countsOf).getD i ⟨0, 0, 0⟩
  { caps := capsOf t.capacities
    first := word64 t.first
    pools :=
      ⟨⟨t.processes.val.map processSlotOf, c 0⟩, ⟨t.threads.val.map objectSlotOf, c 1⟩,
        ⟨t.endpoints.val.map objectSlotOf, c 2⟩,
        ⟨t.notifications.val.map objectSlotOf, c 3⟩, ⟨[objectSlotOf t.directory], c 4⟩,
        ⟨t.device_grants.val.map objectSlotOf, c 5⟩⟩
    kernel := recordOf t.kernel }

/-- The backward function `back` of a table `t` that an entry takes by `&mut`
writes the pools and the capability tables in place: when the borrow of the
storage ends, it gives that storage the six slices of the table as they are
then, and every other field of `t`. -/
def Objects.InPlace (t : objects.ObjectTable) (back : objects.ObjectTable → objects.ObjectTable) :
    Prop :=
  ∀ t', back t' =
    { t with
      processes := t'.processes, threads := t'.threads, endpoints := t'.endpoints,
      notifications := t'.notifications, device_grants := t'.device_grants,
      capability_tables := t'.capability_tables }

/-! ## Write sets -/

/-- A key of the code as the key of the specification of the same name: a
slot by its pool and slot number, the counts of a pool, the record of the
kernel domain, or an item of another component by its number. The entry of
slot `s` of the capability table of process slot `p` is an item of another
component, of the number $2^{64} + p \cdot 2^{32} + s$: `p` and `s` have 32
bits, so two entries have the same number only when both are equal, and the
number is at least $2^{64}$, above the 64-bit number of every other item of
another component. Keys that the code compares as distinct stay distinct. -/
def Objects.keyOf : objects.WriteKey → Key
  | .Slot p i => .slot (poolOf p) i.val
  | .Counts p => .counts (poolOf p)
  | .Kernel => .kernel
  | .Other n => .other n.val
  | .Entry p s => .other (2 ^ 64 + p.val * 2 ^ 32 + s.val)

/-- A copy of the code as the copy of the specification of the same name; the
copy of a capability entry, an item of another component, as no copy. -/
def Objects.copyOf : objects.WriteCopy → Copy
  | .Slot s => .slot (slotOf s)
  | .Counts c => .counts (countsOf c)
  | .Record r => .record (recordOf r)
  | .None => .none
  | .Entry _ => .none

/-- A write-set buffer of the code stands for the buffer of the
specification of its first `len` keys, each with the copy of the same
index, in their order, with `len` at most $W$. -/
def Objects.WriteSetRepr (ws : objects.WriteSet) (B : WriteSet) : Prop :=
  ws.len.val ≤ W ∧
    B.entries = ((ws.keys.val.zip ws.copies.val).take ws.len.val).map fun (k, c) =>
      (keyOf k, copyOf c)

end Krepi.Statements.Ipc.FromWaits

end

section

open Aeneas
open Aeneas.Std (U8 U32)
open KrepiGen.Ipc
open Krepi.Spec
open Krepi.Spec.Objects (ObjectTable WriteSet W)
open Krepi.Statements.Ipc.FromWaits.Objects (refOf tableOf WriteSetRepr InPlace)

namespace Krepi.Statements.Ipc.FromWaits

/-! ## Records that hold nothing

The fields that the code reads beyond its tables and in a record of another
object, but for the reference. They are literals here, not the constants of the
code, so that a change of one of those contradicts the statements. -/

/-- The reference that no object has, since no pool has the number 0. -/
def NOREF : objects.ObjectRef := ⟨0#u64, 0#u32, 0#u64⟩

/-- The links of a thread in no queue. -/
def UNLINKED : waits.Links := ⟨none, none⟩

/-- The fields of the wait record of a new thread. -/
def NEW : waits.Wait :=
  { thread := NOREF, kind := .None, source := none,
    entries := Std.Array.make 2#usize [none, none], generation := 0#u64, deadline := 0#u64,
    form := .Two, pause := none, direct := UNLINKED, deadlines := UNLINKED }

/-- A wait set without a registration. -/
def NO_SET : waits.WaitSet :=
  ⟨NOREF, Std.Array.make 4#usize [⟨none⟩, ⟨none⟩, ⟨none⟩, ⟨none⟩]⟩

/-! ## Reads through the copies -/

/-- The entry of slot `i` in the index of a table of copies: 0 when the copies
hold no record of the slot, one more than the place of its copy when they do,
and 0 at and beyond the 256 slots of the array. -/
def placeOf (index : Std.Array U8 256#usize) (i : Nat) : Nat := (index.val.getD i 0#u8).val

/-- What the code reads for slot `i`, whose entry in the index is `place`: its
copy when it has one, otherwise the item of the table, and `d` beyond it. -/
def rawAt {α : Type} (place : Nat) (table copies : List α) (i : Nat) (d : α) : α :=
  if place = 0 then table.getD i d else copies.getD (place - 1) d

/-- The wait record of thread slot `i` with its links in the queue of its
source, whatever thread it describes. -/
def rawWait (w : waits.Waits) (wc : waits.WaitCopies) (i : Nat) : waits.WaitRecord :=
  rawAt (placeOf wc.index i) w.records.val wc.records.val i ⟨NEW, UNLINKED⟩

/-- The wait set of thread slot `i`, whatever thread it describes. -/
def rawSet (w : waits.Waits) (wc : waits.WaitCopies) (i : Nat) : waits.WaitSet :=
  rawAt (placeOf wc.sets.index i) w.sets.val wc.sets.fields.val i NO_SET

/-- What position `p` of the wait set of the thread `r` holds: its
registration, and none at a free position, beyond the four positions and when
the wait set of its slot is that of another thread. -/
def heldAt (w : waits.Waits) (wc : waits.WaitCopies) (r : objects.ObjectRef) (p : Nat) :
    Option waits.Registered :=
  let set := rawSet w wc r.slot.val
  if refOf set.thread = refOf r then set.positions.val[p]?.bind (·.held) else none

/-! ## The shape of the copies -/

/-- The shape of a table of copies: at most 64 of them, and `index` and
`slots`, the slot number of each copy, are the inverse of each other on the
places below `len`. -/
def PlacesShaped (index : Std.Array U8 256#usize) (slots : List U32) (len : Nat) : Prop :=
  len ≤ 64 ∧ (∀ j < len, placeOf index (slots.getD j 0#u32).val = j + 1) ∧
    ∀ i, placeOf index i ≠ 0 →
      placeOf index i ≤ len ∧ (slots.getD (placeOf index i - 1) 0#u32).val = i

/-- The three tables of copies of the waits keep their shape. Those of the wait
sets and of the notifications hold no slot numbers: the slot of a copy is that
of the reference in it. -/
def WaitsShaped (wc : waits.WaitCopies) : Prop :=
  PlacesShaped wc.index wc.slots.val wc.len.val ∧
    PlacesShaped wc.sets.index (wc.sets.fields.val.map (·.thread.slot)) wc.sets.len.val ∧
    PlacesShaped wc.notifications.index (wc.notifications.fields.val.map (·.object.slot))
      wc.notifications.len.val

/-- The buffer `B` holds the key of the slot of each copy of the waits: of a
wait record and of a wait set the thread slot, and of a notification its slot. -/
def WaitsStaged (wc : waits.WaitCopies) (B : WriteSet) : Prop :=
  (∀ i, placeOf wc.index i ≠ 0 ∨ placeOf wc.sets.index i ≠ 0 → .slot .thread i ∈ B.keys) ∧
    ∀ i, placeOf wc.notifications.index i ≠ 0 → .slot .notification i ∈ B.keys

/-! ## Keys -/

/-- The key of thread slot `i`, under which the buffer holds every record of
its thread. -/
abbrev T (i : Nat) : Objects.Key := .slot .thread i

/-- The key of the ends of the deadline table, the ASCII bytes of `WAITS` above
24 bits. -/
abbrev TAB : Objects.Key := .other 0x5741_4954_5300_0000

/-- The key of a neighbour in the deadline table: its thread slot, or the ends
of the table where there is none. -/
def nbr : Option U32 → Objects.Key
  | some j => T j.val
  | none => TAB

/-- The keys of the two neighbours of the wait `x` in the deadline table, none
for a wait without a deadline. -/
def deadlineKeys (x : waits.Wait) : List Objects.Key :=
  if x.deadline.val = 0 then [] else [nbr x.deadlines.prev, nbr x.deadlines.next]

/-- The keys of the neighbours of the thread `r`, which waits on its wait set,
in the waiter queue of each notification that it has registered: the thread
slot of each, or the slot of the notification where there is none. -/
def noticeKeys (w : waits.Waits) (wc : waits.WaitCopies) (r : objects.ObjectRef) :
    List Objects.Key :=
  (List.range 4).flatMap fun p =>
    match heldAt w wc r p with
    | none => []
    | some x =>
      match x.source.kind with
      | .Endpoint => []
      | .Notification =>
        let key : Option U32 → Objects.Key := fun
          | some j => T j.val
          | none => .slot .notification x.source.object.slot.val
        [key x.links.prev, key x.links.next]

/-! ## Room in the buffer and what is staged -/

/-- The number of the keys `keys` that the buffer `B` does not hold, each
counted once. -/
def newKeys (B : WriteSet) (keys : List Objects.Key) : Nat :=
  ((keys.filter (· ∉ B.keys)).eraseDups).length

/-- The buffer `B` has room for the keys `keys` and for `n` more: its items,
those of `keys` that it does not hold, each once, and `n` are at most $W$. -/
def Room (B : WriteSet) (keys : List Objects.Key) (n : Nat) : Prop :=
  B.entries.length + newKeys B keys + n ≤ W

/-- The buffer `B` with the keys `keys` staged one after the other over the
table `T`, each by `WriteSet.stage`, whose error leaves the buffer as it was
and does not end the staging. `WriteSet.stageAll` ends at the first error
and gives no buffer then, so it does not describe an entry that ignores the
results of its calls of `stage`, as those of the waits do. -/
def stageEach (B : WriteSet) (T : ObjectTable) (keys : List Krepi.Spec.Objects.Key) :
    WriteSet :=
  keys.foldl (init := B) fun B k =>
    match B.stage T k with
    | .ok B' => B'
    | .error _ => B

/-- What an entry that stages the keys `keys` over the table `T` does to the
buffer `ws`, which stands for `B`: the buffer `ws'` that it leaves stands for
`stageEach B T keys`, and the items that `ws` held are its first items, each
key and each copy as it was. -/
def Staged (ws ws' : objects.WriteSet) (B : WriteSet) (T : ObjectTable)
    (keys : List Krepi.Spec.Objects.Key) : Prop :=
  WriteSetRepr ws' (stageEach B T keys) ∧
    (ws'.keys.val.zip ws'.copies.val).take ws.len.val =
      (ws.keys.val.zip ws.copies.val).take ws.len.val

/-! ## The object table -/

/-- An entry that takes the object table by `&mut` leaves it: it returns the
table `t` itself, and a backward function that writes the storage in place. -/
def TableKept (t t' : objects.ObjectTable) (back : objects.ObjectTable → objects.ObjectTable) :
    Prop :=
  t' = t ∧ InPlace t back

end Krepi.Statements.Ipc.FromWaits

end

section

open Aeneas
open Aeneas.Std (U64)
open KrepiGen.Ipc
open Krepi.Spec
open Krepi.Spec.Ipc
open Krepi.Spec.Objects (WriteSet)
open Krepi.Statements.Ipc.FromWaits.Objects (refOf tableOf WriteSetRepr InPlace)

namespace Krepi.Statements.Ipc.FromWaits

/-! ## Threads and their records -/

/-- The reference `r` is that of a live thread of the object table `t`. For any
other the functions below that resolve their thread give `StaleReference` or
`WrongPool`. -/
def Live (t : objects.ObjectTable) (r : objects.ObjectRef) : Prop :=
  isOk ((tableOf t).resolve (refOf r) .thread) = true

/-- The wait of the thread `r` as the code reads it: that of the record of its
slot, or that of a new thread when the record is that of another thread. -/
def waitFor (w : waits.Waits) (wc : waits.WaitCopies) (r : objects.ObjectRef) : waits.Wait :=
  let x := (rawWait w wc r.slot.val).wait
  if refOf x.thread = refOf r then x else NEW

/-- The first position at which the thread `r` has registered the endpoint
`endpoint` in its wait set, none without one. -/
def registeredAt (w : waits.Waits) (wc : waits.WaitCopies) (r endpoint : objects.ObjectRef) :
    Option Nat :=
  (List.range 4).find? fun p => (heldAt w wc r p).any fun x =>
    match x.source.kind with
    | .Endpoint => refOf x.source.object == refOf endpoint
    | .Notification => false

/-- The wait set of the thread `r` is linked in the waiter queues: no two of its
positions register the same notification; and for each notification that it
registers, the thread before it and the one after it in the waiter queue,
where there is one, has a record that names its own slot and waits on a
notification or on its wait set. -/
def WaitSetLinked (w : waits.Waits) (wc : waits.WaitCopies) (r : objects.ObjectRef) : Prop :=
  (∀ p q x y, heldAt w wc r p = some x → heldAt w wc r q = some y →
    x.source.kind = .Notification → y.source.kind = .Notification →
    x.source.object = y.source.object → p = q) ∧
  ∀ p x j, heldAt w wc r p = some x → x.source.kind = .Notification →
    x.links.prev = some j ∨ x.links.next = some j →
    (rawWait w wc j.val).wait.thread.slot = j ∧
      ((rawWait w wc j.val).wait.kind = .Notification ∨
        (rawWait w wc j.val).wait.kind = .WaitSet)

/-! ## What stays and what is staged -/

/-- From the copies `wc` to `wc'` every wait record but that of slot `i` keeps
its links in the queue of its source and its wait, whose links in the deadline
table alone may change. -/
def LinksOnly (w : waits.Waits) (wc wc' : waits.WaitCopies) (i : Nat) : Prop :=
  ∀ j ≠ i, (rawWait w wc' j).queue = (rawWait w wc j).queue ∧
    ∃ links, (rawWait w wc' j).wait = { (rawWait w wc j).wait with deadlines := links }

/-- From the copies `wc` to `wc'` every wait set keeps its thread and, at each
position, whether it holds a registration and of which source. -/
def SetsKept (w : waits.Waits) (wc wc' : waits.WaitCopies) : Prop :=
  let sourceAt := fun (c : waits.WaitCopies) (j p : Nat) =>
    ((rawSet w c j).positions.val[p]?.bind (·.held)).map (·.source)
  ∀ j, (rawSet w wc' j).thread = (rawSet w wc j).thread ∧
    ∀ p, sourceAt wc' j p = sourceAt wc j p

/-- After a function of the waits that found the buffer `ws`, which stands for
`B`, and staged the keys `keys` in their order: `ws'` holds the items of `ws`
as they were and then the new ones, the copies `wc'` keep their shape, and the
buffer holds the key of each. -/
def WaitsAfter (ws ws' : objects.WriteSet) (B : WriteSet) (t : objects.ObjectTable)
    (keys : List Objects.Key) (wc' : waits.WaitCopies) : Prop :=
  Staged ws ws' B (tableOf t) keys ∧ WaitsShaped wc' ∧
    WaitsStaged wc' (stageEach B (tableOf t) keys)

/-! ## The four entries -/

/-- The kind of the record of a wait that `begin` begins, of the same name. -/
def ipcKindOf : waits.IpcWait → waits.WaitKind
  | .Call => .Call
  | .Receive => .Receive

/-- `waits::begin(thread, kind, endpoint, entry, transfer, deadline, now)`, the
beginning of a wait: it succeeds; the record of the thread is a wait of the
kind on the endpoint, through the entry and the source of the transfer, at the
next generation, with the deadline, the form of six registers and no pause, in
no queue but, with a deadline, the deadline table; the other records change in
their links in that table alone; and the completion, the wait sets and the
notifications stay. It stages the thread slot and, with a deadline, the two
neighbours that the new record has in the table, the one before it first.

The statements of `call` and `receive` assume it. Without its premises it would be
false of a thread that waits or is paused, and with a deadline that is not later
than `now` (`InvalidState`); of a thread without a next generation
(`GenerationExhausted`); and of one that is not live.
Feature: `krepi.kernel.waits`. -/
def WaitsBegin : Prop :=
  Usize64 →
  ∀ (w : waits.Waits) (wc : waits.WaitCopies) (t : objects.ObjectTable) (ws : objects.WriteSet)
    (B : WriteSet) (thread : objects.ObjectRef) (kind : waits.IpcWait)
    (endpoint : objects.ObjectRef) (entry : capabilities.EntryRef)
    (transfer : Option capabilities.EntryRef) (deadline now : U64),
    let i := thread.slot.val
    let old := waitFor w wc thread
    WaitsShaped wc → WaitsStaged wc B → WriteSetRepr ws B → i < 256 → Live t thread →
    Room B [T i] (if deadline.val = 0 then 0 else 2) →
    old.kind = .None → old.pause = none → deadline.val = 0 ∨ now.val < deadline.val →
    old.generation.val < 2 ^ 64 - 1 →
    waits.begin w wc t ws thread kind endpoint entry transfer deadline now ⦃ r wc' t' back ws' =>
      r = .Ok () ∧ TableKept t t' back ∧ LinksOnly w wc wc' i ∧
        wc'.completion = wc.completion ∧ wc'.sets = wc.sets ∧
        wc'.notifications = wc.notifications ∧
        (∃ (generation : U64) (links : waits.Links),
          generation.val = old.generation.val + 1 ∧ (deadline.val = 0 → links = UNLINKED) ∧
          rawWait w wc' i =
            { wait :=
                { thread, kind := ipcKindOf kind, source := some endpoint,
                  entries := Std.Array.make 2#usize [some entry, transfer], generation, deadline,
                  form := .Six, pause := none, direct := UNLINKED, deadlines := links }
              queue := UNLINKED }) ∧
        WaitsAfter ws ws' B t (T i :: deadlineKeys (rawWait w wc' i).wait) wc' ⦄

/-- `waits::deliver(thread)`, the delivery of the queued call of the thread: it
succeeds, and takes the source of the transfer out of the entries of the wait.
The rest of the record, every other record, the completion, the wait sets and
the notifications stay. It stages the thread slot.

The statement of `receive` assumes it. Without its premises it would be false of a
thread that does not wait in a call (`InvalidState`) and of one that is not live.
Feature: `krepi.kernel.waits`. -/
def WaitsDeliver : Prop :=
  Usize64 →
  ∀ (w : waits.Waits) (wc : waits.WaitCopies) (t : objects.ObjectTable) (ws : objects.WriteSet)
    (B : WriteSet) (thread : objects.ObjectRef),
    let i := thread.slot.val
    let x := waitFor w wc thread
    WaitsShaped wc → WaitsStaged wc B → WriteSetRepr ws B → i < 256 → Live t thread →
    Room B [T i] 0 → x.kind = .Call →
    waits.deliver w wc t ws thread ⦃ r wc' t' back ws' =>
      r = .Ok () ∧ TableKept t t' back ∧ (∀ j ≠ i, rawWait w wc' j = rawWait w wc j) ∧
        wc'.completion = wc.completion ∧ wc'.sets = wc.sets ∧
        wc'.notifications = wc.notifications ∧
        rawWait w wc' i =
          { rawWait w wc i with
            wait.entries := Std.Array.make 2#usize [x.entries.val.getD 0 none, none] } ∧
        WaitsAfter ws ws' B t [T i] wc' ⦄

/-- Whether the end of a wait of a call or of a receive with the outcome gives
the thread to make ready: not for a revocation, which pauses it, and not for a
kill. -/
def wakes : waits.Outcome → Bool
  | .Success _ => true
  | .Timeout => true
  | .PeerClosed => true
  | .Refused _ => true
  | .Revoked _ _ => false
  | .Cancelled => false

/-- The pause that the end of such a wait leaves: the entry of a revocation, and
none for any other outcome. -/
def pauseOf : waits.Outcome → Option capabilities.EntryRef
  | .Revoked entry _ => some entry
  | .Success _ => none
  | .Timeout => none
  | .PeerClosed => none
  | .Refused _ => none
  | .Cancelled => none

/-- The completion that the end of the wait `x` of `thread` leaves in the copies:
the outcome in the form of the wait, and none for a kill, which also takes away
a completion that they held. -/
def completionOf (thread : objects.ObjectRef) (x : waits.Wait) (outcome : waits.Outcome) :
    Option waits.Completion :=
  match outcome with
  | .Cancelled => none
  | .Success _ => some ⟨thread, outcome, x.form⟩
  | .Timeout => some ⟨thread, outcome, x.form⟩
  | .PeerClosed => some ⟨thread, outcome, x.form⟩
  | .Refused _ => some ⟨thread, outcome, x.form⟩
  | .Revoked _ _ => some ⟨thread, outcome, x.form⟩

/-- `waits::complete(thread, generation, outcome)`, the end of the wait of a
call or of a receive: it gives the thread when it is to be made ready; the
record keeps its fields but for the kind, now none, the pause of the outcome
and its links in the deadline table, and keeps its links in the queue of the
endpoint; the other records change in their links in the deadline table alone;
the copies hold the completion; and the wait sets and the notifications stay.
It stages the thread slot and the two neighbours of the wait in the deadline
table, none without a deadline.

The statements of `ipc` for every write entry but `init_endpoint` assume it. Without
its premises it would be false of a thread that does not wait, or whose wait has
another generation, for which the code writes nothing and gives none; of a wait on a
notification or on a wait set, whose end changes the links of other threads in the
queue of their source too; and of a thread that is not live.
Feature: `krepi.kernel.waits`. -/
def WaitsComplete : Prop :=
  Usize64 →
  ∀ (w : waits.Waits) (wc : waits.WaitCopies) (t : objects.ObjectTable) (ws : objects.WriteSet)
    (B : WriteSet) (thread : objects.ObjectRef) (generation : U64) (outcome : waits.Outcome),
    let i := thread.slot.val
    let x := waitFor w wc thread
    let keys := T i :: deadlineKeys x
    WaitsShaped wc → WaitsStaged wc B → WriteSetRepr ws B → i < 256 → Live t thread →
    Room B keys 0 → x.kind = .Call ∨ x.kind = .Receive → x.generation = generation →
    waits.complete w wc t ws thread generation outcome ⦃ r wc' t' back ws' =>
      r = .Ok (if wakes outcome then some thread else none) ∧ TableKept t t' back ∧
        LinksOnly w wc wc' i ∧ wc'.sets = wc.sets ∧ wc'.notifications = wc.notifications ∧
        (∃ links, rawWait w wc' i =
          { wait := { x with kind := .None, pause := pauseOf outcome, deadlines := links }
            queue := (rawWait w wc i).queue }) ∧
        wc'.completion = completionOf thread x outcome ∧ WaitsAfter ws ws' B t keys wc' ⦄

/-- `waits::source_ready(endpoint, thread)`, after a call has joined the queue
of the endpoint, whose bound thread is `thread`.

When the thread is live and waits on its wait set with the endpoint registered,
at the position `p` first, its wait ends: the entry gives the thread; its
record keeps its fields but for the kind, now none, the pause, now none, and
its links in the deadline table, and keeps its links in the queue of its source;
the completion is a success whose first value, the report, has the bit `p` and
whose other values are 0; every wait set keeps its thread and the sources of
its positions; and another record changes in its links in the deadline table
and, if it waits on a notification, in those in the queue of its source. It
stages the thread slot, then for each position in turn the two neighbours in
the waiter queue of the notification registered there, and last the two
neighbours in the deadline table (`noticeKeys`, `deadlineKeys`). Otherwise it
changes and stages nothing, and gives none or an error.

The statement of `call` assumes it. Without its premises the first case would be
false of a wait set that is not linked (`WaitSetLinked`): a neighbour that waits in
a call would lose its links in the queue of its endpoint, a neighbour whose record
names another slot would have its registration written without a key, and a
notification registered twice would have its ends written without its key. The
second case needs the shape of the copies too, but is not known to need that the
buffer holds their keys. It takes no bound on the slot number: an endpoint may name
as its bound thread a reference to no thread, with any slot number.
Feature: `krepi.kernel.waits`. -/
def WaitsSourceReady : Prop :=
  Usize64 →
  ∀ (w : waits.Waits) (wc : waits.WaitCopies) (t : objects.ObjectTable) (ws : objects.WriteSet)
    (B : WriteSet) (endpoint thread : objects.ObjectRef),
    let i := thread.slot.val
    let x := waitFor w wc thread
    let keys := T i :: noticeKeys w wc thread ++ deadlineKeys x
    WaitsShaped wc → WaitsStaged wc B → WriteSetRepr ws B →
    (∀ p, i < 256 → Live t thread → x.kind = .WaitSet → registeredAt w wc thread endpoint = some p →
      WaitSetLinked w wc thread → Room B keys 0 →
      waits.source_ready w wc t ws endpoint thread ⦃ r wc' t' back ws' =>
        r = .Ok (some thread) ∧ TableKept t t' back ∧
          (∃ links, rawWait w wc' i =
            { wait := { x with kind := .None, pause := none, deadlines := links }
              queue := (rawWait w wc i).queue }) ∧
          (∃ report : U64, report.val.testBit p ∧ wc'.completion = some
            ⟨thread, .Success (Std.Array.make 5#usize [report, 0#u64, 0#u64, 0#u64, 0#u64]),
              x.form⟩) ∧
          SetsKept w wc wc' ∧
          (∀ j ≠ i,
            (∃ links, (rawWait w wc' j).wait =
              { (rawWait w wc j).wait with deadlines := links }) ∧
            ((rawWait w wc' j).queue = (rawWait w wc j).queue ∨
              (rawWait w wc j).wait.kind = .Notification)) ∧
          WaitsAfter ws ws' B t keys wc' ⦄) ∧
    (¬Live t thread ∨ x.kind ≠ .WaitSet ∨ registeredAt w wc thread endpoint = none →
      waits.source_ready w wc t ws endpoint thread ⦃ r wc' t' back ws' =>
        wc' = wc ∧ ws' = ws ∧ TableKept t t' back ∧ (r = .Ok none ∨ ∃ e, r = .Err e) ⦄)

/-! ## The write of a completion -/

/-- The bounds of the EL0 window as those of the specification of the context
component. -/
def boundsOf (b : context.Bounds) : Context.Bounds :=
  ⟨word64 b.code_start, word64 b.code_len, word64 b.stack_start, word64 b.stack_len⟩

/-- The bounds are well formed: neither range is empty, each is aligned, and
each ends within 64 bits. -/
def BoundsWellFormed (b : context.Bounds) : Prop := (boundsOf b).WellFormed

/-- `Completion::write(context, bounds, code)`, the write of the results of an
ended wait into the saved context of its thread: it returns. It does
not say what the function writes, nor that it writes: the code leaves a context that
it refuses as it is, and reports nothing. `CompletionWrite` of
`Krepi.Statements.Waits.Results` says both.

The statement of `receive` assumes it. Without the premise it would be false: the
check of the context adds the start and the length of a range, and the code fails
where the sum leaves 64 bits.
Feature: `krepi.kernel.waits`. -/
def CompletionWriteReturns : Prop :=
  Usize64 →
  ∀ (d : waits.Completion) (c : context.Context) (bounds : context.Bounds) (code : U64),
    BoundsWellFormed bounds → waits.records.Completion.write d c bounds code ⦃ _ => True ⦄

end Krepi.Statements.Ipc.FromWaits

end
