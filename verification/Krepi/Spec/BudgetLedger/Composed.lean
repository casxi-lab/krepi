module

public import Krepi.Spec.BudgetLedger.Tokens

/-!
# Budget ledger: the composed layer

The transactions in which the composers of the kernel call the entries of
this component (`docs/domains/scheduling/budget-ledger/contract.md`, entry
table, column Called by), stated on the state of this component and on the
thread pool of the object table, so that the conservation of holdings and
the holdings by class can be stated on the states that they reach, without
a premise (`Admission and release`, Conservation; `Budget records`, Holdings
by class). Each transition combines the entries of this component with the
checks that the composer makes; an error of any of them gives the error,
and the state as it was.

- `bootRoot`, the boot of the root: the occupation of the root's thread slot
  by the kernel domain and the admission of the root, once, before every
  other transition (`Admission and release`, The root).
- `spawn`, the creation of the thread of a process: the occupation of a free
  thread slot, the admission of the thread for its creator, and the check of
  the scheduler's admission that the class and the ceiling are not above the
  class of the creator; the creator of the thread is recorded.
- `reap`, the reap of the thread of a process: when the thread has created
  no thread that lives, a process being reaped after its children
  (`Admission and release`, Order), and has lent its context to no thread,
  the loans downstream of a thread being withdrawn before its reap
  (`Lending`, Premises of the composition), the release of its record to
  its creator and the release of its thread slot.
- `deliver`, the delivery of a call: when the lender has lent its context to
  no other thread, a caller blocking in its call until its loans are
  withdrawn (`Lending`, Premises of the composition), and the borrower, a
  receiver that is not blocked in a call of its own, has lent its context to
  none, the loan, recorded as the thread the lender lent its context to.
- `finish`, the end of a call, for any reason: for a receiver to which a
  thread has lent its context, the withdrawal of the receiver and of each
  thread downstream of it, at most `MAX_LOAN_DEPTH` (`Lending`,
  Withdrawal); the loans upstream stay.
- `account`, a step that moves no holding: the charge of a dispatch, by a
  stop of the scheduler or by its `requeue`, or a replenishment.

The state holds the state of this component, with its object table, and two
abstract relations: the creator of each admitted thread, by thread slot,
and the thread to which each thread has lent its context. These relations
and the occupation of the thread slots are what the specifications of the
composing components, creation, lifecycle, IPC and dispatch, are to align
with these transitions: the projection of each of their transactions is a
finite sequence of these transitions, none for a transaction that changes
none of these items, from the projection of the state before the
transaction to that of the state after its write-back. The projection of a
state of the kernel is the ledger, the records by thread slot, the thread
pool of the object table, its slots and its counts, and the two relations;
the capacities, the first pool number, the other pools and the kernel's
quota record of the table are not in it, and this state keeps them as
`ObjectTable::new` built them, since no transition changes them.

The layer is wider than the kernel: it takes the slot to occupy, the owner
of the slot, the times and the owner of a charge as arguments, and admits
steps that the composers never make, such as a charge to a thread that is
not the owner of the context; once the alignment holds, its reachable
states include the projection of every state that the kernel reaches.
Process slots,
quota records, capabilities and write sets are not modelled, nor are the
selection, readiness and time slices of the scheduler. The order of the
errors of a transition is the order of its checks as written here; the
composers fix the orders of their own operations. The transitions are not
entries of the formal target of the component, and no code refines them
here.

A state is reachable when a successful `ObjectTable::new` builds its table
and a successful `Ledger::new` its ledger, with every thread slot free and
every record cleared, and a sequence of enabled transitions with any
arguments reaches it from there (`Composed.Reachable`). A transition that
fails changes nothing, so it adds no state.
-/

@[expose] public section

namespace Krepi.Spec.BudgetLedger

open Krepi.Spec.Objects (ObjectRef ObjectTable ObjectError Owner)

/-! ## Thread slots of the object table -/

/-- The reference of thread slot `i` at the generation of its slot. -/
def threadRef (t : ObjectTable) (i : Nat) : ObjectRef :=
  ⟨t.number .thread, UInt32.ofNat i, ((t.slot? .thread i).map (·.generation)).getD 0⟩

/-- The occupation of thread slot `i` for `owner`, with the effect of
`occupy` of the objects component on the copies of the slot and of the
counts of the thread pool, written back: `InvalidState` unless the slot
number is below the capacity and the slot is free; otherwise the table and
the reference of the new thread. -/
def occupyThread (t : ObjectTable) (i : UInt32) (owner : Owner) :
    Except ObjectError (ObjectTable × ObjectRef) :=
  match t.slot? .thread i.toNat with
  | none => .error .invalidState
  | some sl => do
    let (sl', c', r) ← t.occupyCopy .thread i.toNat owner sl (t.counts .thread)
    pure ((t.setSlot .thread i.toNat sl').setCounts .thread c', r)

/-- The release of the thread slot of `r`, with the effect of `release` of
the objects component on the copies, written back: `StaleReference` unless
the slot is allocated at the generation of the reference; otherwise the
slot free at the next generation, or retired, and the counts. -/
def releaseThread (t : ObjectTable) (r : ObjectRef) : Except ObjectError ObjectTable :=
  match t.slot? .thread r.slot.toNat with
  | none => .error .staleReference
  | some sl => do
    let (sl', c') ← Objects.ObjectTable.releaseCopy .thread r sl (t.counts .thread)
    pure ((t.setSlot .thread r.slot.toNat sl').setCounts .thread c')

/-! ## The state of the composed layer -/

/-- The state of the composed layer: the state of this component, with its
object table; the creator of the thread of each thread slot, by slot
number, none for the root's thread and for a free slot; and the thread to
which the thread of each slot has lent its context, by slot number. -/
structure Composed where
  state : State
  creator : List (Option Nat)
  lentTo : List (Option Nat)
  deriving DecidableEq, Repr, Inhabited

/-- The creator of the thread of slot `i`. -/
def Composed.creatorAt (c : Composed) (i : Nat) : Option Nat := c.creator.getD i none

/-- The thread to which the thread of slot `i` has lent its context. -/
def Composed.lentAt (c : Composed) (i : Nat) : Option Nat := c.lentTo.getD i none

/-- An error of a transition: of the occupation or the release of a thread
slot; of an entry of this component; or of a check of the composer: a class
or a ceiling above the class of the creator, the reap of a thread without a
creator, the root's, or of one whose created threads live, a lender or a
borrower, or a thread to reap, that has lent its context, and the end of a
call to a thread to which no thread has lent its context. -/
inductive StepError where
  | object (e : ObjectError)
  | ledger (e : Error)
  | classAboveCreator
  | noCreator
  | childrenLive
  | contextLent
  | noLoan
  deriving DecidableEq, Repr, Inhabited

/-! ## The transitions -/

/-- The boot of the root at the time `now`: the occupation of thread slot
`slot` for the kernel domain and `admit(kernel, root, now)`. -/
def Composed.bootRoot (c : Composed) (slot : UInt32) (now : UInt64) :
    Except StepError Composed := do
  let (t, root) ← (occupyThread c.state.table slot .kernel).mapError .object
  let s ← ({ c.state with table := t }.admitRoot root now).mapError .ledger
  pure { c with state := s }

/-- The creation of the thread of a new process for the thread `creator`:
the occupation of thread slot `slot` for `owner`; `admit(creator, child,
class, amounts, ceiling, now)` with the new reference; and the check of the
scheduler's admission that `class` and `ceiling` are not above the class of
`creator`. The creator of the new thread is recorded. -/
def Composed.spawn (c : Composed) (creator : ObjectRef) (slot : UInt32) (owner : Owner)
    (k : Class) (amounts : PerClass UInt64) (ceiling : Class) (now : UInt64) :
    Except StepError Composed := do
  let (t, child) ← (occupyThread c.state.table slot owner).mapError .object
  let s ← ({ c.state with table := t }.admit creator child k amounts ceiling now).mapError .ledger
  let ck := (c.state.recordAt creator.slot.toNat).cls
  if k.above ck || ceiling.above ck then throw .classAboveCreator
  pure { c with state := s, creator := c.creator.set slot.toNat (some creator.slot.toNat) }

/-- The reap of the thread `child` at the time `now`: `child` resolves; it
has a creator; no thread that it created lives; it has lent its context to
no thread; then `release(creator, child, now)` and the release of its
thread slot. The creator relation forgets it. -/
def Composed.reap (c : Composed) (child : ObjectRef) (now : UInt64) :
    Except StepError Composed := do
  let ci ← (c.state.resolve child).mapError .ledger
  let some oi := c.creatorAt ci | throw .noCreator
  if c.creator.any (· == some ci) then throw .childrenLive
  if (c.lentAt ci).isSome then throw .contextLent
  let s ← (c.state.release (threadRef c.state.table oi) child now).mapError .ledger
  let t ← (releaseThread s.table child).mapError .object
  pure { c with state := { s with table := t }, creator := c.creator.set ci none }

/-- The delivery of a call from `lender` to `borrower`: `lend(lender,
borrower)`, and the rules of the IPC component that the lender has lent its
context to no other thread and that the borrower has lent its context to
none. The loan is recorded. -/
def Composed.deliver (c : Composed) (lender borrower : ObjectRef) : Except StepError Composed := do
  let s ← (c.state.lend lender borrower).mapError .ledger
  let li := lender.slot.toNat
  let bi := borrower.slot.toNat
  if (c.lentAt li).isSome || (c.lentAt bi).isSome then throw .contextLent
  pure { c with state := s, lentTo := c.lentTo.set li (some bi) }

/-- The thread slot `i` and the slots downstream of it: the thread to which
it has lent its context, the thread to which that one has lent it, and so
on, at most `n` slots. -/
def Composed.chain (c : Composed) (i : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 =>
    i :: match c.lentAt i with
      | some j => c.chain j n
      | none => []

/-- The end of a call to `receiver`, a thread to which a thread has lent its
context: `withdraw` of the receiver and then of each thread downstream of
it, at most `MAX_LOAN_DEPTH`, in the order of the chain; the loan to the
receiver and the loans of these threads are forgotten, and the loans
upstream stay. The receiver's depth is at least 1, so the chain from it
holds every thread downstream of it. -/
def Composed.finish (c : Composed) (receiver : ObjectRef) : Except StepError Composed := do
  let ri := receiver.slot.toNat
  if !c.lentTo.any (· == some ri) then throw .noLoan
  let slots := c.chain ri MAX_LOAN_DEPTH
  let s ← (slots.foldlM (fun (s : State) j => do
      let (_, s') ← s.withdraw (if j = ri then receiver else threadRef s.table j)
      pure s') c.state).mapError .ledger
  let lent := c.lentTo.map fun l => if l = some ri then none else l
  pure { c with state := s, lentTo := slots.foldl (fun l j => l.set j none) lent }

/-- A step that moves no holding: the charge of a dispatch,
`charge(thread, owner, since, now)`, or a replenishment,
`replenish(target, now)`. -/
inductive Accounting where
  | charge (thread owner : ObjectRef) (since now : UInt64)
  | replenish (target : Target) (now : UInt64)
  deriving DecidableEq, Repr

/-- A step that moves no holding: the entry that it names. -/
def Composed.account (c : Composed) (a : Accounting) : Except StepError Composed := do
  let s ← (match a with
    | .charge thread owner since now => c.state.charge thread owner since now
    | .replenish target now => c.state.replenish target now).mapError .ledger
  pure { c with state := s }

/-! ## Reachable states -/

/-- A transition of the composed layer with its arguments. -/
inductive Action where
  | bootRoot (slot : UInt32) (now : UInt64)
  | spawn (creator : ObjectRef) (slot : UInt32) (owner : Owner) (k : Class)
      (amounts : PerClass UInt64) (ceiling : Class) (now : UInt64)
  | reap (child : ObjectRef) (now : UInt64)
  | deliver (lender borrower : ObjectRef)
  | finish (receiver : ObjectRef)
  | account (a : Accounting)
  deriving DecidableEq, Repr

/-- A transition of the state, none when it is not enabled: the boot of the
root while the root flag is clear, and every other transition once it is
set. -/
def Composed.apply (c : Composed) : Action → Option (Except StepError Composed)
  | .bootRoot i t => if c.state.ledger.rootAdmitted then none else some (c.bootRoot i t)
  | .spawn r i o k a ce t =>
    if c.state.ledger.rootAdmitted then some (c.spawn r i o k a ce t) else none
  | .reap r t => if c.state.ledger.rootAdmitted then some (c.reap r t) else none
  | .deliver a b => if c.state.ledger.rootAdmitted then some (c.deliver a b) else none
  | .finish r => if c.state.ledger.rootAdmitted then some (c.finish r) else none
  | .account a => if c.state.ledger.rootAdmitted then some (c.account a) else none

/-- A successful transition from `c` to `c'`, with any arguments. -/
def Composed.Step (c c' : Composed) : Prop := ∃ a, c.apply a = some (.ok c')

/-- The state after `ObjectTable::new` and `Ledger::new`: every record
cleared, no creator and no loan for any thread slot. -/
def Composed.init (t : ObjectTable) (l : Ledger) : Composed :=
  let n := t.capacity .thread
  ⟨⟨l, List.replicate n Record.cleared, t⟩, List.replicate n none, List.replicate n none⟩

/-- The reachable states: the state after a successful `ObjectTable::new`
and a successful `Ledger::new`, for any capacities, first pool number,
storage, platform parameters, frequency and time, and every state that a
successful transition reaches from a reachable one. -/
inductive Composed.Reachable : Composed → Prop
  | init {caps : Objects.Capacities} {first : UInt64} {st : Objects.Storage} {t : ObjectTable}
      {p : Parameters} {f now : UInt64} {l : Ledger} :
      ObjectTable.new caps first st = .ok t → Ledger.new p f now = .ok l →
      Composed.Reachable (Composed.init t l)
  | step {c c' : Composed} : Composed.Reachable c → Composed.Step c c' → Composed.Reachable c'

end Krepi.Spec.BudgetLedger

/-! ## Witnesses

Theorems that witness that the transitions of the composed layer are not
vacuous: for each, a state on which it succeeds, with the fields that it
changes, and states on which it fails or is not enabled. The table is that of
a record with `processes=1 threads=3 endpoints=1 notifications=1
device_grants=1 capability_slots=1 vm_regions=1` and no reserve, one table
pool of 1 page and one CPU, built with the first pool number 1, so that the
thread pool has the number 2; the ledger is
`period=100 caps=20/50/20 margin=10 epoch=0`, from the parameters in
microseconds at 1,000,000 Hz. The states `s0` to `s8` are the states after
`ObjectTable::new` and `Ledger::new` and after each step of one sequence:
the boot of the root R in thread slot 0 at 0; the creation by R of A in slot
1 in interactive with the amounts 0/30/10 and the ceiling control at 5; the
creation by A of B in slot 2 in background with the amounts 0/0/5 and the
ceiling interactive at 6; the delivery of a call of A to B; the charge of a
dispatch of B on the context of A from 10 to 15; the end of that call; the
reap of B at 20; and the reap of A at 25. The state `nested` follows `s4`
with the delivery of a call of B to R, which lends A's context one level
deeper, so that the loans form the chain A, B, R. Every expected value is a
literal
worked out from the contract, never computed by the specification. Each
witness is proved by `decide +kernel`; `reachableReaped` shows that the last
state is reachable. -/

namespace Krepi.Spec.BudgetLedger.ComposedWitnesses

open Krepi.Spec.BudgetLedger
open Krepi.Spec.Objects (ObjectRef ObjectTable Owner)

/-- Equality of two `Except` values, decided by their constructors and
payloads; Lean core has no such instance. -/
local instance instDecidableEqExcept {ε α : Type} [DecidableEq ε] [DecidableEq α] :
    DecidableEq (Except ε α)
  | .ok a, .ok b => if h : a = b then isTrue (h ▸ rfl) else isFalse fun e => h (Except.ok.inj e)
  | .error a, .error b =>
    if h : a = b then isTrue (h ▸ rfl) else isFalse fun e => h (Except.error.inj e)
  | .ok _, .error _ => isFalse nofun
  | .error _, .ok _ => isFalse nofun

/-- The object part of the capacity record of the witnesses. -/
def RECORD : Objects.Record := ⟨1, 3, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0⟩

/-- The table that `ObjectTable::new` builds for `RECORD` with the first pool
number 1, or the default table if it refused. -/
def table0 : ObjectTable :=
  match ObjectTable.new ⟨RECORD, 1, 1⟩ 1 ⟨1, 3, 1, 1, 1⟩ with
  | .ok t => t
  | .error _ => default

/-- The parameters of the witnesses in microseconds. -/
def PARAMS : Parameters := ⟨100, 20, 50, 20, 10⟩

/-- The ledger that `Ledger::new` builds for `PARAMS` at 1,000,000 Hz at the
time 0, or the default ledger if it refused. -/
def ledger0 : Ledger :=
  match Ledger.new PARAMS 1000000 0 with
  | .ok l => l
  | .error _ => default

/-- The state after a transition that succeeds, or the state before it. -/
def after (c : Composed) (a : Action) : Composed :=
  match c.apply a with
  | some (.ok c') => c'
  | _ => c

/-- Whether a transition succeeds with a state that satisfies `p`. -/
def okHolds (r : Option (Except StepError Composed)) (p : Composed → Bool) : Bool :=
  match r with
  | some (.ok c) => p c
  | _ => false

/-- The error of a transition that fails, none for one that succeeds or is not
enabled. -/
def errorOf (r : Option (Except StepError Composed)) : Option StepError :=
  match r with
  | some (.error e) => some e
  | _ => none

/-- The root's thread R, in thread slot 0. -/
def ROOT : ObjectRef := ⟨2, 0, 1⟩

/-- The thread A, in thread slot 1. -/
def A : ObjectRef := ⟨2, 1, 1⟩

/-- The thread B, in thread slot 2. -/
def B : ObjectRef := ⟨2, 2, 1⟩

/-- The owner of the slots of A and B: the process in slot 0 of the process
pool, which the layer does not model. -/
def PROC : Owner := .process ⟨1, 0, 1⟩

/-- The boot of the root. -/
def BOOT : Action := .bootRoot 0 0

/-- The creation of A by R. -/
def SPAWN_A : Action := .spawn ROOT 1 PROC .interactive ⟨0, 30, 10⟩ .control 5

/-- The creation of B by A. -/
def SPAWN_B : Action := .spawn A 2 PROC .background ⟨0, 0, 5⟩ .interactive 6

/-- The delivery of a call of A to B. -/
def DELIVER : Action := .deliver A B

/-- The charge of the dispatch of B on the context of A. -/
def CHARGE : Action := .account (.charge B A 10 15)

/-- The end of the call to B. -/
def FINISH : Action := .finish B

/-- The reap of B. -/
def REAP_B : Action := .reap B 20

/-- The reap of A. -/
def REAP_A : Action := .reap A 25

/-- The state after `ObjectTable::new` and `Ledger::new`. -/
def s0 : Composed := Composed.init table0 ledger0

/-- The state after the boot of the root. -/
def s1 : Composed := after s0 BOOT

/-- The state after the creation of A. -/
def s2 : Composed := after s1 SPAWN_A

/-- The state after the creation of B. -/
def s3 : Composed := after s2 SPAWN_B

/-- The state after the delivery. -/
def s4 : Composed := after s3 DELIVER

/-- The state after the charge. -/
def s5 : Composed := after s4 CHARGE

/-- The state after the end of the call. -/
def s6 : Composed := after s5 FINISH

/-- The state after the reap of B. -/
def s7 : Composed := after s6 REAP_B

/-- The state after the reap of A. -/
def s8 : Composed := after s7 REAP_A

/-- The state after a delivery of a call of B to R that follows `s4`: B, which
borrows A's context, lends it to R at depth 2. -/
def nested : Composed := after s4 (.deliver B ROOT)

/-- The record of thread slot `i`. -/
def recordOf (c : Composed) (i : Nat) : Record := c.state.recordAt i

/-- Whether thread slot `i` is free at the generation `g`. -/
def freeAt (c : Composed) (i : Nat) (g : UInt64) : Bool :=
  (c.state.table.slot? .thread i).map (fun x => (x.isFree, x.generation)) == some (true, g)

/-! ### The boot of the root -/

/-- The boot of the root: R in thread slot 0 for the kernel domain, with the
class and the ceiling control and the holdings 20/50/20 at the stamp 0; the
unallocated holdings 0 and the root flag set. -/
theorem bootRootOk :
    okHolds (s0.apply BOOT) (fun c =>
      c.state.table.counts .thread == ⟨2, 1, 0⟩ &&
        (c.state.table.slot? .thread 0).map (·.owner?) == some (some .kernel) &&
        recordOf c 0 == ⟨.control, .control, ⟨20, 50, 20⟩, 0, 0, 0, none, .control, 0⟩ &&
        c.state.ledger.unallocated == ⟨0, 0, 0⟩ && c.state.ledger.rootAdmitted) = true := by
  decide +kernel

/-- The boot of the root: in thread slot 3, beyond the capacity of 3,
`InvalidState`; it is enabled once, not again after it, and no creation is
enabled before it. -/
theorem bootRootRejected :
    errorOf (s0.apply (.bootRoot 3 0)) = some (.object .invalidState) ∧ s1.apply BOOT = none ∧
      s0.apply SPAWN_A = none := by
  decide +kernel

/-! ### Creations -/

/-- The creation of A by R: thread slot 1 occupied, R's holdings lowered to
20/20/10, A's record with the class interactive, the ceiling control and the
holdings 0/30/10 at the stamp 0, and R the creator of A. -/
theorem spawnOk :
    okHolds (s1.apply SPAWN_A) (fun c =>
      c.state.table.counts .thread == ⟨1, 2, 0⟩ &&
        (recordOf c 0).holdings == ⟨20, 20, 10⟩ &&
        recordOf c 1 == ⟨.interactive, .control, ⟨0, 30, 10⟩, 0, 0, 0, none, .interactive, 0⟩ &&
        c.creator == [none, some 0, none]) = true := by
  decide +kernel

/-- The creation of a thread: an amount of 51 of interactive beyond R's 50,
`AdmissionRejected`; an amount of control for an interactive thread,
`InvalidConfiguration`; a ceiling of control for a creator of interactive,
the scheduler's check; and an occupied slot, `InvalidState`. -/
theorem spawnRejected :
    errorOf (s1.apply (.spawn ROOT 1 PROC .interactive ⟨0, 51, 0⟩ .interactive 5)) =
        some (.ledger .admissionRejected) ∧
      errorOf (s1.apply (.spawn ROOT 1 PROC .interactive ⟨5, 10, 0⟩ .interactive 5)) =
        some (.ledger .invalidConfiguration) ∧
      errorOf (s2.apply (.spawn A 2 PROC .interactive ⟨0, 10, 0⟩ .control 6)) =
        some .classAboveCreator ∧
      errorOf (s2.apply (.spawn ROOT 1 PROC .interactive ⟨0, 10, 0⟩ .interactive 6)) =
        some (.object .invalidState) := by
  decide +kernel

/-! ### Loans -/

/-- The delivery of a call of A to B: B's source A at depth 1, its effective
class interactive, the lower of A's interactive and its ceiling interactive,
and the loan of A to B recorded. -/
theorem deliverOk :
    okHolds (s3.apply DELIVER) (fun c =>
      (recordOf c 2).source == some ⟨A, 1⟩ && (recordOf c 2).effective == .interactive &&
        c.lentTo == [none, some 2, none]) = true := by
  decide +kernel

/-- The delivery of a call: of A, which has lent its context to B, to R,
which the composer refuses; of R to A, a borrower that has lent its context
to B, which `lend` alone accepts and the composer refuses; and of B to A,
the owner of B's context, `OutstandingLoan`. -/
theorem deliverRejected :
    errorOf (s4.apply (.deliver A ROOT)) = some .contextLent ∧
      (s4.state.lend ROOT A).toOption.isSome = true ∧
      errorOf (s4.apply (.deliver ROOT A)) = some .contextLent ∧
      errorOf (s4.apply (.deliver B A)) = some (.ledger .outstandingLoan) := by
  decide +kernel

/-- The end of the call to B: B's source cleared and its effective class
background again, and no loan left. -/
theorem finishOk :
    okHolds (s5.apply FINISH) (fun c =>
      (recordOf c 2).source == none && (recordOf c 2).effective == .background &&
        c.lentTo == [none, none, none]) = true := by
  decide +kernel

/-- The end of a call to a stale reference of B, `StaleReference`, and to
A, to which no thread has lent its context. -/
theorem finishRejected :
    errorOf (s5.apply (.finish ⟨2, 2, 2⟩)) = some (.ledger .staleReference) ∧
      errorOf (s5.apply (.finish A)) = some .noLoan := by
  decide +kernel

/-- The chain A, B, R of `nested`: the delivery of a call of B to R lends
A's context to R at depth 2 with the effective class control, the higher of
R's class and the lower of B's interactive and R's ceiling. The end of the
call of B to R withdraws R alone, and B keeps A's context and the loan of A
to B stays; the end of the call of A to B withdraws B and R, and no loan is
left; after the first, the end of a call to R, to which no thread has lent
its context any more, is refused with `noLoan`. -/
theorem finishNested :
    okHolds (s4.apply (.deliver B ROOT)) (fun c =>
        (recordOf c 0).source == some ⟨A, 2⟩ && (recordOf c 0).effective == .control &&
          c.lentTo == [none, some 2, some 0]) = true ∧
      okHolds (nested.apply (.finish ROOT)) (fun c =>
        (recordOf c 0).source == none && (recordOf c 2).source == some ⟨A, 1⟩ &&
          c.lentTo == [none, some 2, none]) = true ∧
      okHolds (nested.apply (.finish B)) (fun c =>
        (recordOf c 0).source == none && (recordOf c 2).source == none &&
          (recordOf c 2).effective == .background && c.lentTo == [none, none, none]) = true ∧
      errorOf ((after nested (.finish ROOT)).apply (.finish ROOT)) = some .noLoan := by
  decide +kernel

/-! ### Steps that move no holding -/

/-- The charge of the dispatch of B on the context of A from 10 to 15: A's
`spent` 5 and the interactive class ledger's 5, both at the stamp 0, and B's
CPU time 5; and the replenishment of A at 120, one boundary later, which
brings A's `spent` and that of its class ledger to 0 at the stamp 1. -/
theorem accountOk :
    okHolds (s4.apply CHARGE) (fun c =>
        (recordOf c 1).spent == 5 && (recordOf c 1).stamp == 0 && (recordOf c 1).cpu == 0 &&
          c.state.ledger.classes.interactive == ⟨5, 0⟩ && (recordOf c 2).cpu == 5 &&
          (recordOf c 2).spent == 0) = true ∧
      okHolds (s5.apply (.account (.replenish (.thread A) 120))) (fun c =>
        (recordOf c 1).spent == 0 && (recordOf c 1).stamp == 1 &&
          c.state.ledger.classes.interactive == ⟨0, 1⟩) = true := by
  decide +kernel

/-- A charge of a stale reference of A, `StaleReference`, and a
replenishment of a reference in the process pool, `WrongPool`. -/
theorem accountRejected :
    errorOf (s4.apply (.account (.charge ⟨2, 1, 2⟩ A 10 15))) =
        some (.ledger .staleReference) ∧
      errorOf (s4.apply (.account (.replenish (.thread ⟨1, 0, 1⟩) 20))) =
        some (.ledger .wrongPool) := by
  decide +kernel

/-! ### Reaps -/

/-- The reap of B: A's holdings back at 0/30/10, B's record cleared and
thread slot 2 free at generation 2, with no creator; and the reap of A: R's
holdings back at 20/50/20, A's record cleared and thread slot 1 free at
generation 2, while the interactive class ledger keeps its charge. -/
theorem reapOk :
    okHolds (s6.apply REAP_B) (fun c =>
        (recordOf c 1).holdings == ⟨0, 30, 10⟩ && recordOf c 2 == Record.cleared &&
          freeAt c 2 2 && c.creator == [none, some 0, none]) = true ∧
      okHolds (s7.apply REAP_A) (fun c =>
        (recordOf c 0).holdings == ⟨20, 50, 20⟩ && recordOf c 1 == Record.cleared &&
          freeAt c 1 2 && c.creator == [none, none, none] &&
          c.state.ledger.classes.interactive == ⟨5, 0⟩) = true := by
  decide +kernel

/-- The reap of a thread: of R, which has no creator; of A while B, which it
created, lives; of B while it borrows A's context, `OutstandingLoan`; and of
B in `nested`, where it has lent that context to R, which the composer
refuses before `release`. -/
theorem reapRejected :
    errorOf (s5.apply (.reap ROOT 20)) = some .noCreator ∧
      errorOf (s5.apply (.reap A 20)) = some .childrenLive ∧
      errorOf (s5.apply (.reap B 20)) = some (.ledger .outstandingLoan) ∧
      errorOf (nested.apply (.reap B 20)) = some .contextLent := by
  decide +kernel

/-! ### Reachability -/

/-- The state after the reap of A is reachable: each state of the sequence is
that of a successful transition from the one before. -/
theorem reachableReaped : Composed.Reachable s8 :=
  have ht : ObjectTable.new ⟨RECORD, 1, 1⟩ 1 ⟨1, 3, 1, 1, 1⟩ = .ok table0 := by decide +kernel
  have hl : Ledger.new PARAMS 1000000 0 = .ok ledger0 := by decide +kernel
  have h1 : s0.apply BOOT = some (.ok s1) := by decide +kernel
  have h2 : s1.apply SPAWN_A = some (.ok s2) := by decide +kernel
  have h3 : s2.apply SPAWN_B = some (.ok s3) := by decide +kernel
  have h4 : s3.apply DELIVER = some (.ok s4) := by decide +kernel
  have h5 : s4.apply CHARGE = some (.ok s5) := by decide +kernel
  have h6 : s5.apply FINISH = some (.ok s6) := by decide +kernel
  have h7 : s6.apply REAP_B = some (.ok s7) := by decide +kernel
  have h8 : s7.apply REAP_A = some (.ok s8) := by decide +kernel
  .step (.step (.step (.step (.step (.step (.step (.step (.init ht hl) ⟨_, h1⟩) ⟨_, h2⟩)
    ⟨_, h3⟩) ⟨_, h4⟩) ⟨_, h5⟩) ⟨_, h6⟩) ⟨_, h7⟩) ⟨_, h8⟩

end Krepi.Spec.BudgetLedger.ComposedWitnesses
