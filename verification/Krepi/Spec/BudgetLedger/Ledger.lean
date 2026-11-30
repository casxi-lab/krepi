module

public import Krepi.Spec.BudgetLedger.Basic

/-!
# Budget ledger: the ledger of a CPU

`Ledger::new`, row 1 of the contract's entry table
(`docs/domains/scheduling/budget-ledger/contract.md`), with the rules of
`Classes` and `Errors`.

The ledger of one CPU holds the epoch $E$, the period $P$, the cap $C_k$ of
each class $k$, the kernel margin $M$, the class ledger of each class with
its `spent` and its `stamp`, and the unallocated holding of each class with
the root flag (`Terms`, Ledger). The fields are 64 bits each, as the module
holds them. The epoch, the period, the caps and the margin are read-only
after boot: no entry of this specification writes them.

`Ledger::new(parameters, frequency, now)` converts each parameter $u$ into
$\lfloor u f / 10^6 \rfloor$ ticks and the margin into
$\lceil u f / 10^6 \rceil$ ticks, so that no conversion enlarges a cap or
shrinks the margin, and makes the four checks of `Classes` in their order on
the exact values, returning the error of the first that fails. It writes
nothing but the ledger that it returns.
-/

@[expose] public section

namespace Krepi.Spec.BudgetLedger

/-! ## Class ledgers and the ledger -/

/-- The class ledger of one class: its `spent` $S_k$, net of the
replenishments that it has received, and its `stamp`, the period index at
which `spent` is up to date (`Classes`). Its cap is that of the ledger. -/
structure ClassLedger where
  spent : UInt64
  stamp : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- `ledger::Ledger`: the ledger of one CPU. -/
structure Ledger where
  /-- The epoch $E$: the time of `Ledger::new`. -/
  epoch : UInt64
  /-- The period $P$ in ticks. -/
  period : UInt64
  /-- The cap $C_k$ of each class in ticks. -/
  caps : PerClass UInt64
  /-- The kernel margin $M$ in ticks, which no class and no record holds. -/
  margin : UInt64
  /-- The class ledger of each class. -/
  classes : PerClass ClassLedger
  /-- The unallocated holding of each class, which the admission of the root
  gives to the root's thread. -/
  unallocated : PerClass UInt64
  /-- The root flag: set once the root's thread is admitted. -/
  rootAdmitted : Bool
  deriving DecidableEq, Repr, Inhabited

/-- The epoch, exact. -/
def Ledger.E (l : Ledger) : Nat := l.epoch.toNat

/-- The period, exact. -/
def Ledger.P (l : Ledger) : Nat := l.period.toNat

/-- The cap of class `k`, exact. -/
def Ledger.cap (l : Ledger) (k : Class) : Nat := (l.caps.get k).toNat

/-- The period index $\pi(t)$ of the ledger. -/
def Ledger.index (l : Ledger) (t : Nat) : Nat := periodIndex l.E l.P t

/-- The end of the current period at `t`. -/
def Ledger.periodEnd (l : Ledger) (t : Nat) : Nat := BudgetLedger.periodEnd l.E l.P t

/-- The ledger with the class ledger of class `k` replaced by `c`. -/
def Ledger.setClass (l : Ledger) (k : Class) (c : ClassLedger) : Ledger :=
  { l with classes := l.classes.set k c }

/-! ## `Ledger::new` -/

/-- A parameter $u$ in ticks at the frequency $f$, rounded down:
$\lfloor u f / 10^6 \rfloor$. -/
def ticksDown (u f : Nat) : Nat := u * f / MICROS

/-- A parameter $u$ in ticks at the frequency $f$, rounded up:
$\lceil u f / 10^6 \rceil$. -/
def ticksUp (u f : Nat) : Nat := (u * f + MICROS - 1) / MICROS

/-- The period of the parameters in ticks, exact. -/
def Parameters.periodTicks (p : Parameters) (f : Nat) : Nat := ticksDown p.replenishPeriod.toNat f

/-- The cap of each class of the parameters in ticks, exact. -/
def Parameters.capTicks (p : Parameters) (f : Nat) : PerClass Nat :=
  PerClass.ofFn fun k => ticksDown (p.cap k).toNat f

/-- The margin of the parameters in ticks, rounded up, exact. -/
def Parameters.marginTicks (p : Parameters) (f : Nat) : Nat := ticksUp p.kernelMargin.toNat f

/-- `Ledger::new(parameters, frequency, now)`: it checks in this order and
returns the first error (`Classes`, Platform parameters):

1. the frequency is not 0 (`InvalidConfiguration`);
2. each of the five converted values fits 64 bits (`Overflow`);
3. the period is at least 1 tick and below $2^{62}$ ticks
   (`InvalidConfiguration`);
4. the three caps and the margin add up to at most the period
   (`InvalidConfiguration`).

Then the ledger of `Starting state`: the epoch `now`, the converted period,
caps and margin, every class ledger with `spent` 0 and `stamp` 0, an
unallocated holding of each class equal to its cap, and the root flag clear.
A cap of 0 passes the checks. -/
def Ledger.new (p : Parameters) (frequency now : UInt64) : Except Error Ledger :=
  let f := frequency.toNat
  let period := p.periodTicks f
  let caps := p.capTicks f
  let margin := p.marginTicks f
  if f = 0 then .error .invalidConfiguration
  else if [period, caps.control, caps.interactive, caps.background, margin].any (2 ^ 64 ≤ ·) then
    .error .overflow
  else if period = 0 ∨ 2 ^ 62 ≤ period then .error .invalidConfiguration
  else if period < caps.control + caps.interactive + caps.background + margin then
    .error .invalidConfiguration
  else
    let caps64 : PerClass UInt64 := PerClass.ofFn fun k => UInt64.ofNat (caps.get k)
    .ok { epoch := now, period := UInt64.ofNat period, caps := caps64,
          margin := UInt64.ofNat margin, classes := PerClass.const ⟨0, 0⟩,
          unallocated := caps64, rootAdmitted := false }

end Krepi.Spec.BudgetLedger
