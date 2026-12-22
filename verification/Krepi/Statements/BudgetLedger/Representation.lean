module

public import Krepi.Statements.BudgetLedger.ObjectsRepresentation
public import Krepi.Spec.BudgetLedger.State
public import Krepi.Spec.BudgetLedger.Replenish
public import Krepi.Spec.BudgetLedger.Lending

/-!
# Budget ledger: the representation of the state of the code

How the values of the code of the `ledger` module, as Aeneas translates
them into `KrepiGen.BudgetLedger`, stand for the values of
`Krepi.Spec.BudgetLedger`, and when a ledger of the code, with an object
table, stands for a state of the specification. The refinement statements of
the component relate each function to its specification through these
definitions. The module reaches the generated definitions of the target
`budget-ledger` alone; the values of the objects component are those of
`Krepi.Statements.BudgetLedger.ObjectsRepresentation`.

- An error, a class, a withdrawal and a target of `replenish` stand for the
  value of the same name; an amount for each class, the class ledgers, the
  platform parameters, a source, a record and the four values of `available`
  for those of their fields, each read.
- A ledger of the code holds the class ledgers, the unallocated holdings,
  the root flag and the records twice: as the last write-back left them, and
  as the copies of the write set in progress. The entries read and write
  through the copies, so the state is that of the copies: the class ledgers,
  the unallocated holdings and the root flag of the copies, and of each slot
  the record that the code reads there (`readRecord`). The epoch, the
  period, the caps and the margin have no copies.
- `StateRepr` is a relation and builds no list of 256 records: a state of the
  specification holds one record for each slot of the thread pool, while the
  code holds `RECORDS` = 256 whatever the capacity is. The relation takes the
  capacity to be at most 256, which the boot wiring of each board checks, and
  relates the records at every slot number, at and beyond the capacity as
  well: an entry reads the class of the record of a reference before it knows
  that the reference resolves, and `available` reads the record of the owner
  of a source by its slot number alone.
- The relation reads through the copies, so it does not see the class
  ledgers, the unallocated holdings and the root flag that the last
  write-back left, nor a record of the record table whose slot has a copy;
  `Ledger::discard` restores them. `Frame` states what a successful write
  entry does to them.
- A write entry stages its keys before its checks and ignores the result of
  `stage`, so the buffer that it returns, on a failure as well, is
  `stageEach` of its keys in the order of the code. The relation of the
  buffers reads the copy of a capability entry as no copy
  (`Objects.copyOf`), so `Staged` states of the values of the code that the
  items which the buffer held stay as they were: the copy of a capability
  entry that the composer staged is kept, though no entry of the ledger
  stages one.
-/

@[expose] public section

open Aeneas
open KrepiGen.BudgetLedger
open Krepi.Spec.BudgetLedger
open Krepi.Spec.Objects (ObjectTable WriteSet)
open Krepi.Statements.BudgetLedger.Objects (refOf tableOf WriteSetRepr)

namespace Krepi.Statements.BudgetLedger

/-! ## Values -/

/-- An error of the code as the error of the specification of the same name. -/
def errorOf : ledger.LedgerError → Error
  | .InvalidConfiguration => .invalidConfiguration
  | .Overflow => .overflow
  | .WrongPool => .wrongPool
  | .StaleReference => .staleReference
  | .OutstandingLoan => .outstandingLoan
  | .AdmissionRejected => .admissionRejected
  | .LoanDepth => .loanDepth

/-- A class of the code as the class of the specification of the same name. -/
def classOf : ledger.Class → Class
  | .Control => .control
  | .Interactive => .interactive
  | .Background => .background

/-- An amount for each class. -/
def amountsOf (a : ledger.Amounts) : PerClass UInt64 :=
  ⟨word64 a.control, word64 a.interactive, word64 a.background⟩

/-- The platform parameters, in microseconds. -/
def parametersOf (p : ledger.Parameters) : Parameters :=
  ⟨word64 p.replenish_period, word64 p.control_cap, word64 p.interactive_cap,
    word64 p.background_cap, word64 p.kernel_margin⟩

/-- The `spent` and the `stamp` of a class ledger. -/
def classLedgerOf (c : ledger.ClassLedger) : ClassLedger := ⟨word64 c.spent, word64 c.stamp⟩

/-- The class ledger of each class. -/
def classesOf (c : ledger.Classes) : PerClass ClassLedger :=
  ⟨classLedgerOf c.control, classLedgerOf c.interactive, classLedgerOf c.background⟩

/-- A source: the reference of its owner and its depth. -/
def sourceOf (x : ledger.Source) : Source := ⟨refOf x.owner, x.depth.val⟩

/-- A budget record, by its nine fields. -/
def recordOf (r : ledger.Record) : Record :=
  ⟨classOf r.class, classOf r.ceiling, amountsOf r.holdings, word64 r.spent, word64 r.stamp,
    word64 r.cpu, r.source.map sourceOf, classOf r.effective, word64 r.pending⟩

/-- The target of `replenish`: a thread, by its reference, or a class. -/
def targetOf : ledger.ReplenishTarget → Target
  | .Thread r => .thread (refOf r)
  | .Class k => .cls (classOf k)

/-- The result of `withdraw`. -/
def withdrawalOf : ledger.Withdrawal → Withdrawal
  | .Withdrawn => .withdrawn
  | .None => .none

/-- The four values that `available` gives. -/
def availableOf (a : ledger.Available) : Available :=
  ⟨refOf a.owner, word64 a.credit, word64 a.end, classOf a.effective⟩

/-- A ledger of the code as the ledger of the specification: the epoch, the
period, the caps and the margin of the ledger itself, and the class ledgers,
the unallocated holdings and the root flag of its copies. -/
def ledgerOf (l : ledger.Ledger) : Ledger :=
  { epoch := word64 l.epoch
    period := word64 l.period
    caps := amountsOf l.caps
    margin := word64 l.margin
    classes := classesOf l.copies.classes
    unallocated := amountsOf l.copies.unallocated
    rootAdmitted := l.copies.root }

/-! ## The copies of the records -/

/-- The entry of slot `i` in `at`: 0 when the copies hold no record of the
slot, one more than the place of its copy when they do, and 0 at and beyond
the 256 slots of the array. -/
def atOf (c : ledger.Copies) (i : Nat) : Nat := (c.at.val.getD i 0#u8).val

/-- The slot number of the copy at the place `j`. -/
def slotOf (c : ledger.Copies) (j : Nat) : Nat := (c.slots.val.getD j 0#u32).val

/-- The shape of the copies: at most 64 records, and `at` and `slots` are the
inverse of each other on the places below `len`. So each copy has a slot of
its own, which is below 256 since `atOf` is 0 beyond, and a slot whose entry
is not 0 has its copy at that place. -/
def Shaped (c : ledger.Copies) : Prop :=
  c.len.val ≤ 64 ∧ (∀ j < c.len.val, atOf c (slotOf c j) = j + 1) ∧
    ∀ i, atOf c i ≠ 0 → atOf c i ≤ c.len.val ∧ slotOf c (atOf c i - 1) = i

/-- The record that the code reads at slot `i`: its copy when the copies hold
one, otherwise the record of the record table, and the cleared record at and
beyond the 256 slots of the table. -/
def readRecord (l : ledger.Ledger) (i : Nat) : Record :=
  if atOf l.copies i = 0 then (l.records.val.map recordOf).getD i .cleared
  else (l.copies.records.val.map recordOf).getD (atOf l.copies i - 1) .cleared

/-! ## The state -/

/-- The ledger `l` and the object table `t` of the code stand for the state
`s` of the specification. -/
structure StateRepr (l : ledger.Ledger) (t : objects.ObjectTable) (s : State) : Prop where
  /-- The table stands for the table of the state. -/
  table_eq : tableOf t = s.table
  /-- The ledger, read through its copies, stands for the ledger of the state. -/
  ledger_eq : ledgerOf l = s.ledger
  /-- The state holds one record for each slot of the thread pool. -/
  length_eq : s.records.length = s.table.capacity .thread
  /-- The thread pool has at most as many slots as the record table. -/
  capacity_le : s.table.capacity .thread ≤ 256
  /-- The code reads at every slot number the record of the state there, the
  cleared record at and beyond the capacity. -/
  record_eq : ∀ i, readRecord l i = s.recordAt i
  /-- The copies keep their shape. -/
  shaped : Shaped l.copies

/-! ## The write-set buffer -/

/-- The key under which an item of the ledger takes its place in a write-set
buffer: a thread slot under the key of that slot of the object table, and a
class ledger and the unallocated holdings with the root flag under keys of
another component, which the contract leaves to the module to number. The
first number, the ASCII bytes of `LEDGER` above 16 bits, and the place 3 are
literals here, not the constants `KEYS` and `UNALLOCATED` of the code, and
the level of a class is that of the specification, so that a change of a
constant or of a level in the code, which could give two items one key,
contradicts the statements. -/
def itemKey : Key → Krepi.Spec.Objects.Key
  | .slot i => .slot .thread i
  | .classLedger k => .other (0x4c45_4447_4552_0000 + k.level)
  | .unallocated => .other (0x4c45_4447_4552_0000 + 3)

/-- The buffer `B` with the items `keys` staged one after the other over the
table `T`, each by `WriteSet.stage`, whose error leaves the buffer as it was
and does not end the staging. `WriteSet.stageAll` ends at the first error
and gives no buffer then, so it does not describe an entry of the ledger. -/
def stageEach (B : WriteSet) (T : ObjectTable) (keys : List Key) : WriteSet :=
  keys.foldl (init := B) fun B k =>
    match B.stage T (itemKey k) with
    | .ok B' => B'
    | .error _ => B

/-- What a write entry that stages the items `keys` over the table `T` does
to the buffer `ws`, which stands for `B`: the buffer `ws'` that it leaves
stands for `stageEach B T keys`, and the items that `ws` held are its first
items, each key and each copy as it was. -/
def Staged (ws ws' : objects.WriteSet) (B : WriteSet) (T : ObjectTable) (keys : List Key) :
    Prop :=
  WriteSetRepr ws' (stageEach B T keys) ∧
    (ws'.keys.val.zip ws'.copies.val).take ws.len.val =
      (ws.keys.val.zip ws.copies.val).take ws.len.val

/-! ## The ledger outside the representation -/

/-- What a successful write entry that writes the records of `slots`, and no
other, does to the parts of the ledger that the representation does not
read. The class ledgers, the unallocated holdings and the root flag of the
last write-back are unchanged. With `k` the number of the slots of `slots`
of which the copies held no record, when `k` more records fit the copies,
the record table is unchanged as well, and the copies hold `k` more records,
those of these slots, so that the next entry of the same write set can tell
whether its records fit. When they do not fit, which a write set within the
capacity of a buffer never meets, the code writes a record into the table,
and `Frame` says nothing of the table and of the copies. -/
def Frame (slots : List Nat) (l l' : ledger.Ledger) : Prop :=
  l'.classes = l.classes ∧ l'.unallocated = l.unallocated ∧ l'.root = l.root ∧
    let k := (slots.filter (atOf l.copies · = 0)).eraseDups.length
    l.copies.len.val + k ≤ 64 →
      l'.records = l.records ∧ l'.copies.len.val = l.copies.len.val + k ∧
        ∀ i, atOf l'.copies i ≠ 0 ↔ atOf l.copies i ≠ 0 ∨ i ∈ slots

end Krepi.Statements.BudgetLedger
