module

public import Krepi.Spec.BudgetLedger.Composed

/-!
# Budget ledger: the builder of the specification tests

The inputs of the specification tests and of the replay of the frozen
vectors of the `budget-ledger` component, built as the `Legacy test vectors`
section of its contract writes them
(`docs/domains/scheduling/budget-ledger/contract.md`, Notation and
Fixtures):

- a ledger `period=P caps=c/i/b margin=M epoch=E` is `Ledger::new` of those
  values as parameters in microseconds at 1,000,000 Hz, where a microsecond
  is a tick, at the time `E`;
- the object table holds 16 thread slots: `ObjectTable::new` of a record of
  one process, 16 threads and one object of every other kind, with no
  reserve, a table pool of 1 page and one CPU, at the first pool number 1,
  so that the thread pool has the number 2; no vector holds more than 11
  threads at once;
- R is the root's thread: thread slot 0, occupied for the kernel domain, and
  `admit(kernel, R, E)` at the epoch;
- an admission of a thread T by X occupies the lowest free thread slot for
  T, as the creation of its process occupies one, and then calls
  `admit(X, T, class, amounts, ceiling, now)`;
- "T runs from s to t" is `available(T, s)`, which gives the owner O of the
  context of T, and `charge(T, O, s, t)`;
- the reap of T by X at `now` is `release(X, T, now)` and, when it
  succeeds, the release of the thread slot of T, so that the reference of T
  is no longer live;
- a record or a class ledger "as brought up to date at t" is read without a
  write.

Every thread slot is occupied for the kernel domain: no entry of this
component reads the owner of a slot. The checks of the composers, the
scheduler's check of the class and the ceiling and the rules of the IPC
component, are not made here: a vector calls the entries of this page in
the order that its row gives, and a test of the composed layer uses its
transitions. A step that fails changes nothing.
-/

@[expose] public section

namespace Krepi.SpecTests.BudgetLedger

open Krepi.Spec.BudgetLedger
open Krepi.Spec.Objects (ObjectRef ObjectTable)

/-! ## Ledgers and the table -/

/-- The ledger `period=P caps=c/i/b margin=M epoch=E`: `Ledger::new` of
these parameters in microseconds at 1,000,000 Hz at the time `E`. -/
def ledgerOf (P c i b M E : Nat) : Except Error Ledger :=
  Ledger.new ⟨UInt64.ofNat P, UInt64.ofNat c, UInt64.ofNat i, UInt64.ofNat b, UInt64.ofNat M⟩
    1000000 (UInt64.ofNat E)

/-- The ledger of the fixture, `period=100 caps=20/50/20 margin=10 epoch=0`,
or the default ledger if `Ledger::new` refused it. -/
def FIXTURE : Ledger := (ledgerOf 100 20 50 20 10 0).toOption.getD default

/-- The capacity record of the tests: one process, 16 threads and one object
of every other kind, with no reserve. -/
def RECORD : Krepi.Spec.Objects.Record := ⟨1, 16, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0⟩

/-- The object table of the tests, with every slot free, or the default
table if `ObjectTable::new` refused it. -/
def TABLE : ObjectTable :=
  (ObjectTable.new ⟨RECORD, 1, 1⟩ 1 ⟨1, 16, 1, 1, 1⟩).toOption.getD default

/-! ## Cases -/

/-- The state of a case: the state of the component and the reference of each
thread by its name, in the order of their admissions. -/
structure Env where
  state : State
  names : List (String × ObjectRef)
  deriving Inhabited

/-- The reference of a name. -/
def Env.ref? (env : Env) (n : String) : Option ObjectRef := (env.names.find? (·.1 == n)).map (·.2)

/-- The name of a reference, or `pool:slot:generation` for a reference that
no name has. -/
def Env.nameOf (env : Env) (r : ObjectRef) : String :=
  match env.names.find? (·.2 == r) with
  | some (n, _) => n
  | none => s!"{r.pool}:{r.slot}:{r.generation}"

/-- The state with a new state of the component. -/
def Env.set (env : Env) (s : State) : Env := { env with state := s }

/-- The state of a case on the ledger `l`: R in thread slot 0, admitted at
the epoch. -/
def Env.start (l : Ledger) : Except StepError Env := do
  let (t, r) ← (occupyThread TABLE 0 .kernel).mapError .object
  let s : State := ⟨l, List.replicate (t.capacity .thread) Record.cleared, t⟩
  let s ← (s.admitRoot r l.epoch).mapError .ledger
  pure ⟨s, [("R", r)]⟩

/-- The admission of the thread `name` by `x` in class `k` with the amounts
`a` and the ceiling `c` at `now`: the lowest free thread slot occupied for
it, then `admit`. -/
def Env.admit (env : Env) (x : ObjectRef) (name : String) (k : Class) (a : PerClass UInt64)
    (c : Class) (now : UInt64) : Except StepError Env := do
  let t := env.state.table
  let i := (t.lowestFree .thread 0 (t.capacity .thread)).getD (t.capacity .thread)
  let (t, r) ← (occupyThread t (UInt32.ofNat i) .kernel).mapError .object
  let s ← ({ env.state with table := t }.admit x r k a c now).mapError .ledger
  pure ⟨s, env.names ++ [(name, r)]⟩

/-- "T runs from `since` to `now`": the owner of the context that
`available` gives at `since`, and `charge` of the interval to it. -/
def Env.run (env : Env) (t : ObjectRef) (since now : UInt64) : Except StepError Env := do
  let av ← (env.state.available t since).mapError .ledger
  env.set <$> (env.state.charge t av.owner since now).mapError .ledger

/-- The reap of `t` by its owner `x` at `now`: `release` and the release of
the thread slot of `t`. -/
def Env.release (env : Env) (x t : ObjectRef) (now : UInt64) : Except StepError Env := do
  let s ← (env.state.release x t now).mapError .ledger
  let tb ← (releaseThread s.table t).mapError .object
  pure (env.set { s with table := tb })

/-- A write entry of the component on the state of the case. -/
def Env.entry (env : Env) (f : State → Except Error State) : Except StepError Env :=
  env.set <$> (f env.state).mapError .ledger

/-- The record of `r` as brought up to date at `t`, without a write; the
error of the resolution of `r` when it is not live. -/
def Env.recordAt (env : Env) (r : ObjectRef) (t : Nat) : Except Error Record := do
  let i ← env.state.resolve r
  pure (env.state.ledger.upToDate (env.state.recordAt i) t)

/-- The class ledger of class `k` as brought up to date at `t`, without a
write. -/
def Env.classAt (env : Env) (k : Class) (t : Nat) : ClassLedger :=
  env.state.ledger.classUpToDate k (env.state.ledger.classes.get k) t

/-! ## The arithmetic of a record -/

/-- The record of the vectors of `budget/credit.rs`: of class control, with
the budget `b`, the spent `s` up to date in period 0, and nothing else. -/
def creditRecord (b s : Nat) : Record :=
  ⟨.control, .control, ⟨UInt64.ofNat b, 0, 0⟩, UInt64.ofNat s, 0, 0, none, .control, 0⟩

/-- The ledger of the vectors of `budget/credit.rs` with the period `P`, the
epoch 0 and every cap and the margin 0, or the error of `Ledger::new`, which
refuses the period 0 and one of $2^{62}$ ticks or more. -/
def creditLedger (P : Nat) : Except Error Ledger := ledgerOf P 0 0 0 0 0

end Krepi.SpecTests.BudgetLedger
