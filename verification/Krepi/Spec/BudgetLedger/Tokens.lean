module

public import Krepi.Spec.BudgetLedger.Charge
public import Krepi.Spec.BudgetLedger.Admission
public import Krepi.Spec.BudgetLedger.Lending

/-!
# Budget ledger: the shared fields as transactions that hold a token

The two shared rows of the contract's `State fields`
(`docs/domains/scheduling/budget-ledger/contract.md`): the `source` and
`effective` of the budget record of each thread, under the token of the
thread slot of the borrower, which `lend`, `withdraw`, `charge`, `available`
and `release` hold; and the `pending` of the budget record of each thread,
under the token of the thread slot of the owner, which the write entries of
this component on the owner's CPU hold when they bring its `spent` up to
date or write it. The other rows are per-CPU: their single owner, the
executing CPU, lends the ledger to the entry that runs, so they hold no
token.

Each entry of this component is here a transaction that takes the tokens of
the keys that it names during its checks and releases them after its
write-back. A transaction that is not enabled, because its tokens do not
cover one of its keys, gives none; one that is enabled gives the result of
the entry. With one CPU the executing CPU holds every token,
`Tokens.executing`, so every transaction is enabled and is the entry itself.
Charges from another CPU, which add to `pending`, are not modelled: with one
CPU `pending` stays 0.
-/

@[expose] public section

namespace Krepi.Spec.BudgetLedger

open Krepi.Spec.Objects (ObjectRef)

/-! ## Tokens -/

/-- A token of a shared field of the record of thread slot `i`: the lending
fields, `source` and `effective`, or the pending ticks. -/
inductive TokenKey where
  | loan (i : Nat)
  | pending (i : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- The tokens that a transaction holds: the thread slots whose lending
fields it may read and write, and those whose pending ticks it may read and
write. -/
structure Tokens where
  loan : Nat → Bool
  pending : Nat → Bool

/-- The tokens that the executing CPU holds with one CPU: every token. -/
def Tokens.executing : Tokens := ⟨fun _ => true, fun _ => true⟩

/-- The tokens of a transaction that holds none. -/
def Tokens.empty : Tokens := ⟨fun _ => false, fun _ => false⟩

/-- Whether the tokens cover a key. -/
def Tokens.covers (tok : Tokens) : TokenKey → Bool
  | .loan i => tok.loan i
  | .pending i => tok.pending i

/-- A transaction under tokens: the result of the entry when the tokens
cover every key that it names, none otherwise. -/
def Tokens.hold (tok : Tokens) (keys : List TokenKey) (result : α) : Option α :=
  if keys.all tok.covers then some result else none

/-! ## The entries under tokens -/

/-- The admission of the root under tokens: the pending ticks of the root. -/
def State.admitRootUnder (tok : Tokens) (s : State) (root : ObjectRef) (now : UInt64) :
    Option (Except Error State) :=
  tok.hold [.pending root.slot.toNat] (s.admitRoot root now)

/-- The admission of a thread under tokens: the pending ticks of the creator
and of the child. -/
def State.admitUnder (tok : Tokens) (s : State) (creator child : ObjectRef) (k : Class)
    (amounts : PerClass UInt64) (ceiling : Class) (now : UInt64) : Option (Except Error State) :=
  tok.hold [.pending creator.slot.toNat, .pending child.slot.toNat]
    (s.admit creator child k amounts ceiling now)

/-- `release` under tokens: the lending fields of the child and the pending
ticks of the owner and of the child. -/
def State.releaseUnder (tok : Tokens) (s : State) (owner child : ObjectRef) (now : UInt64) :
    Option (Except Error State) :=
  tok.hold [.loan child.slot.toNat, .pending owner.slot.toNat, .pending child.slot.toNat]
    (s.release owner child now)

/-- `charge` under tokens: the lending fields of the thread that ran and the
pending ticks of the owner of the context. -/
def State.chargeUnder (tok : Tokens) (s : State) (thread owner : ObjectRef) (since now : UInt64) :
    Option (Except Error State) :=
  tok.hold [.loan thread.slot.toNat, .pending owner.slot.toNat] (s.charge thread owner since now)

/-- `replenish` under tokens: the pending ticks of a thread; a class needs
none. -/
def State.replenishUnder (tok : Tokens) (s : State) (target : Target) (now : UInt64) :
    Option (Except Error State) :=
  match target with
  | .thread r => tok.hold [.pending r.slot.toNat] (s.replenish target now)
  | .cls _ => tok.hold [] (s.replenish target now)

/-- `lend` under tokens: the lending fields of the borrower. -/
def State.lendUnder (tok : Tokens) (s : State) (lender borrower : ObjectRef) :
    Option (Except Error State) :=
  tok.hold [.loan borrower.slot.toNat] (s.lend lender borrower)

/-- `withdraw` under tokens: the lending fields of the borrower. -/
def State.withdrawUnder (tok : Tokens) (s : State) (borrower : ObjectRef) :
    Option (Except Error (Withdrawal × State)) :=
  tok.hold [.loan borrower.slot.toNat] (s.withdraw borrower)

/-- `available` under tokens: the lending fields of the thread. -/
def State.availableUnder (tok : Tokens) (s : State) (thread : ObjectRef) (now : UInt64) :
    Option (Except Error Available) :=
  tok.hold [.loan thread.slot.toNat] (s.available thread now)

/-- `cpu_time` under tokens: it reads a per-CPU field and needs none. -/
def State.cpuTimeUnder (tok : Tokens) (s : State) (thread : ObjectRef) :
    Option (Except Error UInt64) :=
  tok.hold [] (s.cpuTime thread)

end Krepi.Spec.BudgetLedger

/-! ## Witnesses

Theorems that witness that the transactions under tokens neither always run
nor never run: with the tokens of the executing CPU, `lend` and `charge` are
the entries themselves, on every state and every input; without the tokens
of their keys, they are not enabled. Each is proved by `rfl`. -/

namespace Krepi.Spec.BudgetLedger.TokenWitnesses

open Krepi.Spec.BudgetLedger
open Krepi.Spec.Objects (ObjectRef)

/-- With every token, `lend` and `charge` under tokens are the entries. -/
theorem executingEnables (s : State) (a b : ObjectRef) (since now : UInt64) :
    s.lendUnder Tokens.executing a b = some (s.lend a b) ∧
      s.chargeUnder Tokens.executing a b since now = some (s.charge a b since now) :=
  ⟨rfl, rfl⟩

/-- Without the token of the borrower, `lend` is not enabled, and without
the tokens of its keys, neither is `charge`. -/
theorem missingTokenDisables (s : State) (a b : ObjectRef) (since now : UInt64) :
    s.lendUnder Tokens.empty a b = none ∧ s.chargeUnder Tokens.empty a b since now = none :=
  ⟨rfl, rfl⟩

end Krepi.Spec.BudgetLedger.TokenWitnesses
