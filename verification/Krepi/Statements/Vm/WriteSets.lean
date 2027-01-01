module

public import Krepi.Statements.Vm.Representation

/-!
# VM: the write sets of the entries

What the statements of the entries share beside the relation of the state: the
keys that an entry puts into the write-set buffer that its caller lends, and what
stays.

**The keys.** An entry stages its items, writes them back and empties the buffer
itself, all in one call. The empty buffer after it shows none of them. But it is
emptied by its length alone, so its array still holds each key at the place at which
the entry staged it, and a statement reads them there: the places from the length
before the call on hold exactly the keys of the entry, in whatever order, and every
other place the key that it held before (`Staged`). That is the write set of the
entry, which the contract lists (`docs/domains/memory/vm/contract.md`, `Check and
execute`), and it bounds the room that the entry needs. The statements say it of a
success: what a refused call has staged has no effect.

The specification has neither keys nor the links of rows, so the lists below take the
link of the row of the region. The keys of this component are numbers, one for the VM
head of each process slot and one for each link of its rows.

**What stays.** `ObjectsKept` states what an entry leaves as it was when its buffer came
empty. The contents of the buffer beyond its length, the copies among them, are of no
entry, so the statements say nothing of them but the keys.
-/

@[expose] public section

open Aeneas
open Aeneas.Std (Slice)
open KrepiGen.Vm
open Krepi.Spec.Vm
open Krepi.Spec.Objects (Key)
open Krepi.Statements.Vm.Objects (auditOf keyOf CapsFrame InPlace WriteSetRepr)

namespace Krepi.Statements.Vm

/-! ## Keys -/

/-- The key of an item of process slot `i`: of its VM head for the link 0, and of the
row of any other link, at most 256. It is a number of the component from
`0x564d524547530000` on, with 257 for each process slot. -/
def itemKey (i link : Nat) : Key := .other (0x564d524547530000 + i * 257 + link)

/-- The key of the process slot `i`, whose copy holds the quota record. -/
def recordKey (i : Nat) : Key := .slot .process i

/-- The keys of a row that joins or leaves the region table, with its neighbours in
`rows` and the VM head, each once: at either end of the table the neighbour is the
link 0, whose key is that of the VM head. -/
def borderKeys (i : Nat) (rows : Slice vm.Row) (link : Nat) : List Key :=
  [0, link, previousRow rows link, nextRow rows link].eraseDups.map (itemKey i)

/-- The keys of a release by the link of its row and the step that it gives: with a plan,
the VM head and the row; at the end of a step, the row alone; and at the completion the
row, its neighbours and the VM head. -/
def releaseKeys (i : Nat) (rows : Slice vm.Row) (link : Nat) : Step → List Key
  | .plan _ => [itemKey i 0, itemKey i link]
  | .again => [itemKey i link]
  | .done => borderKeys i rows link

/-- The keys of an `acknowledge` by the link of the row of the region, the cursor whose
plan it confirms and the step that it gives. It always writes the VM head. The
acknowledgement of a zero plan returns a frame, so it writes the quota record as well, and
for a decommit or a release the row, with its neighbours when it completes the release. -/
def acknowledgeKeys (i : Nat) (rows : Slice vm.Row) (link : Nat) : Cursor → Step → List Key
  | .decommit _ true, _ | .release _ true, .plan _ | .release _ true, .again =>
    [recordKey i, itemKey i 0, itemKey i link]
  | .release _ true, .done => recordKey i :: borderKeys i rows link
  | .revoke .., _ => [recordKey i, itemKey i 0]
  | .commit _, _ | .decommit _ false, _ | .mprotect .., _ | .release _ false, _ => [itemKey i 0]

/-- An entry has staged exactly the keys `keys`, each at a place of its own from `n` on,
where `n` is the number of the items that the buffer held: the array of the buffer
`ws'` holds them there, in whatever order, and at every other place the key that `ws`
held. -/
def Staged (ws ws' : objects.WriteSet) (n : Nat) (keys : List Key) : Prop :=
  (((ws'.keys.val.drop n).take keys.length).map keyOf).Perm keys ∧
    ∀ j, j < n ∨ n + keys.length ≤ j → ws'.keys.val[j]? = ws.keys.val[j]?

/-- No item of the buffer `ws` is an entry of a capability table. -/
def NoEntry (ws : objects.WriteSet) : Prop :=
  ∀ key ∈ ws.keys.val.take ws.len.val, match key with | .Entry _ _ => False | _ => True

/-! ## What stays -/

/-- What an entry whose buffer came empty leaves in both of its outcomes: the buffer
empty; the storage of the object table `t` written in place, in `t'`; no count of
capabilities changed, since it releases no object, and no entry of a capability table;
and the audit counters, since it occupies no slot either. -/
structure ObjectsKept (t t' : objects.ObjectTable)
    (back : objects.ObjectTable → objects.ObjectTable) (ws' : objects.WriteSet)
    (audit audit' : objects.Audit) : Prop where
  emptied : WriteSetRepr ws' .empty
  in_place : InPlace t back
  counts_eq : CapsFrame t .empty t'
  entries_eq : t'.capability_tables = t.capability_tables
  audit_eq : auditOf audit' = auditOf audit

end Krepi.Statements.Vm
