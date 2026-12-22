module

public import Krepi.SpecTests.BudgetLedger.Builder
public meta import Krepi.SpecTests.BudgetLedger.Builder

/-!
# Replay of the budget-ledger vectors

`replay` answers one line of
`verification/vectors/scheduling/budget-ledger.vectors` through the
specification: it reads the input in the vector notation of the component's
`specification.md`, builds the ledger and the threads that it declares,
runs the calls that it names and writes the output of the last call in the
notation of the contract's `Legacy test vectors` section, in its canonical
form, so that `cargo xtask formal vectors` compares it with the expected
output as text. The expected outputs are the literals of the vector file;
nothing here computes them.

An input is fields separated by single spaces, in one of two forms.

A scenario, the vectors of every file but `budget/credit.rs`:

- `period=P caps=c/i/b margin=M epoch=E`, the ledger of the case, which
  `Ledger::new` builds from these parameters in microseconds at
  1,000,000 Hz at the time `E`; R, the root's thread, is then admitted at
  the epoch (`Krepi.SpecTests.BudgetLedger.Builder`);
- `do=` the earlier calls of the test, `-` for none, joined by `;`, run in
  order before the call, their outputs dropped;
- `call=` the call of the case.

The arithmetic of one record, the vectors of `budget/credit.rs`:
`period=P budget=b spent=s call=<call>`, a record of class control with the
budget `b` and the spent `s` up to date in period 0, on the ledger of the
period `P` with the epoch 0, every cap and the margin 0.

A call is `<name>(<arguments>)`, the arguments joined by `,`; threads are
named by their names in the rows, classes `control`, `interactive` and
`background`, and amounts `c/i/b`, one for each class from the highest:

- `admit(X,T,k,c/i/b,ceiling,now)`: the admission of the new thread `T` by
  `X`, in a new thread slot; `run(T,s,t)`: "T runs from s to t";
  `release(X,T,now)`: the reap of `T` by `X`, `release` and the release of
  the thread slot of `T`; `replenish(T,now)` and `replenish(k,now)`;
  `lend(A,B)`; `withdraw(B)`; `available(T,t)`; `cpu_time(T)`; and `new()`,
  the ledger of the case;
- `record(T,t)` and `class(k,t)`: the record of a thread and the class
  ledger of a class as brought up to date at `t`, without a write;
- in the arithmetic of a record, `charge(since,now)`, the charge of the
  record (`Ledger.chargeRecord`), and `replenish(now)`, the record brought up
  to date (`Ledger.upToDate`).

The output of a call is `ok`, followed by its fields, or `err=<error>`:
`available` gives `owner=<thread> credit=<n> end=<n> effective=<class>`,
`cpu_time` gives `cpu=<n>`, `withdraw` gives `withdrawn` or `none`, `new`
gives the ledger in the notation of the contract, and the arithmetic of a
record gives `spent=<n>`. `record` gives
`remaining=<n> debt=<n> spent=<n> cpu=<n> holdings=<c>/<i>/<b>
source=<owner>:<depth> effective=<class>`, with `source=none` without a
source, and `class` gives `remaining=<n> debt=<n> spent=<n>`, each without
`ok`. A call followed by `.` and names of fields of its output, joined by
`.`, gives those fields alone, in that order. The ledger is built once the
numbers before the calls are read, so a case of either form whose ledger
`Ledger::new` refuses gives its error, whatever its calls are. Any other
input that names an unknown call, thread, class or field, a number that does
not fit 64 bits, or the admission of a name already taken gives `malformed`.

The `#guard`s below run one case of each replayed vector of the file, its
input and output literals of the file, and inputs of both forms whose ledger
`Ledger::new` refuses, which the file does not hold. The whole file is
replayed by the driver of `cargo xtask formal vectors`.
-/

@[expose] public section

namespace Krepi.SpecTests.BudgetLedger.Replay

open Krepi.Spec.BudgetLedger Krepi.SpecTests.BudgetLedger
open Krepi.Spec.Objects (ObjectRef)

/-! ## Reading the input -/

/-- The pieces of `s` between the characters `c`. -/
def splitOnChar (c : Char) (s : String) : List String :=
  let rec go : List Char → List Char → List String
    | [], acc => [String.ofList acc.reverse]
    | x :: rest, acc =>
      if x == c then String.ofList acc.reverse :: go rest [] else go rest (x :: acc)
  go s.toList []

/-- A field `key=value`, split at its first `=`. -/
def keyValue (f : String) : Option (String × String) :=
  match f.toList.span (· != '=') with
  | (key, '=' :: value) => some (String.ofList key, String.ofList value)
  | _ => none

/-- The fields `key=value` of an input, in their order. -/
def fields (input : String) : List (String × String) := (splitOnChar ' ' input).filterMap keyValue

/-- The value of the field `key`. -/
def field (fs : List (String × String)) (key : String) : Option String :=
  (fs.find? (·.1 == key)).map (·.2)

/-- A number written in decimal digits, below $2^{64}$. -/
def number (s : String) : Option Nat :=
  match s.toList with
  | [] => none
  | digits =>
    let n? := digits.foldlM (fun acc c =>
      if c.isDigit then some (acc * 10 + (c.toNat - '0'.toNat)) else none) 0
    n?.bind fun n => if n < 2 ^ 64 then some n else none

/-- A 64-bit number. -/
def word (s : String) : Option UInt64 := (number s).map UInt64.ofNat

/-- A class by its name. -/
def classOf (s : String) : Option Class := Class.all.find? (·.name == s)

/-- The amounts `c/i/b`. -/
def amountsOf (s : String) : Option (PerClass UInt64) :=
  match splitOnChar '/' s with
  | [c, i, b] => do pure ⟨← word c, ← word i, ← word b⟩
  | _ => none

/-- A call `<name>(<arguments>)` with the names of the fields after it: the
name, the arguments and the fields. -/
def parseCall (s : String) : Option (String × List String × List String) :=
  match s.toList.span (· != '(') with
  | (name, '(' :: rest) =>
    match rest.span (· != ')') with
    | (inner, ')' :: after) =>
      let args := if inner.isEmpty then [] else splitOnChar ',' (String.ofList inner)
      match after with
      | [] => some (String.ofList name, args, [])
      | '.' :: fs => some (String.ofList name, args, splitOnChar '.' (String.ofList fs))
      | _ => none
    | _ => none
  | _ => none

/-! ## Writing the output -/

/-- The output of an error of a step. -/
def showError : StepError → String
  | .object e => "err=" ++ e.name
  | .ledger e => "err=" ++ e.name
  | _ => "malformed"

/-- The holdings `c/i/b`. -/
def showHoldings (h : PerClass UInt64) : String := s!"{h.control}/{h.interactive}/{h.background}"

/-- The fields of a record as brought up to date. -/
def showRecord (env : Env) (r : Record) : String :=
  let src := match r.source with
    | none => "none"
    | some s => s!"{env.nameOf s.owner}:{s.depth}"
  s!"remaining={r.remaining} debt={r.debt} spent={r.spent} cpu={r.cpu} " ++
    s!"holdings={showHoldings r.holdings} source={src} effective={r.effective.name}"

/-- The fields of the class ledger `c` of class `k`. -/
def showClass (l : Ledger) (k : Class) (c : ClassLedger) : String :=
  s!"remaining={l.classRemaining k c} debt={l.classDebt k c} spent={c.spent}"

/-- The fields `names` of an output, in that order, or the output itself for
none. -/
def select (out : String) (names : List String) : Option String :=
  if names.isEmpty then some out
  else do
    let parts := splitOnChar ' ' out
    let picked ← names.mapM fun n => parts.find? (·.startsWith (n ++ "="))
    pure (" ".intercalate picked)

/-! ## Running a scenario -/

/-- The reference of a thread name. -/
def thread (env : Env) (n : String) : Option ObjectRef := env.ref? n

/-- The output of a step that writes: `ok`, or its error. -/
def stepped (env : Env) (r : Except StepError Env) : Env × String :=
  match r with
  | .ok env' => (env', "ok")
  | .error e => (env, showError e)

/-- A call of a scenario: the state after it and its output, or none for a
malformed call. -/
def runCall (env : Env) (name : String) (args : List String) : Option (Env × String) :=
  match name, args with
  | "admit", [x, t, k, a, c, now] => do
    if (env.ref? t).isSome then none
    pure (stepped env
      (env.admit (← thread env x) t (← classOf k) (← amountsOf a) (← classOf c) (← word now)))
  | "run", [t, s, e] => do pure (stepped env (env.run (← thread env t) (← word s) (← word e)))
  | "release", [x, t, now] => do
    pure (stepped env (env.release (← thread env x) (← thread env t) (← word now)))
  | "replenish", [t, now] => do
    let target ← match classOf t with
      | some k => some (Target.cls k)
      | none => (thread env t).map Target.thread
    let now ← word now
    pure (stepped env (env.entry (·.replenish target now)))
  | "lend", [a, b] => do
    let a ← thread env a
    let b ← thread env b
    pure (stepped env (env.entry (·.lend a b)))
  | "withdraw", [b] => do
    match env.state.withdraw (← thread env b) with
    | .ok (w, s) => pure (env.set s, if w == .withdrawn then "ok withdrawn" else "ok none")
    | .error e => pure (env, "err=" ++ e.name)
  | "available", [t, now] => do
    match env.state.available (← thread env t) (← word now) with
    | .ok av =>
      pure (env, s!"ok owner={env.nameOf av.owner} credit={av.credit} end={av.periodEnd} " ++
        s!"effective={av.effective.name}")
    | .error e => pure (env, "err=" ++ e.name)
  | "cpu_time", [t] => do
    match env.state.cpuTime (← thread env t) with
    | .ok c => pure (env, s!"ok cpu={c}")
    | .error e => pure (env, "err=" ++ e.name)
  | "new", [] =>
    let l := env.state.ledger
    some (env,
      s!"ok period={l.period} caps={showHoldings l.caps} margin={l.margin} epoch={l.epoch}")
  | "record", [t, now] => do
    match env.recordAt (← thread env t) (← number now) with
    | .ok r => pure (env, showRecord env r)
    | .error e => pure (env, "err=" ++ e.name)
  | "class", [k, now] => do
    let k ← classOf k
    pure (env, showClass env.state.ledger k (env.classAt k (← number now)))
  | _, _ => none

/-- A call of a scenario with the fields that it selects. -/
def runSelected (env : Env) (call : String) : Option (Env × String) := do
  let (name, args, names) ← parseCall call
  let (env', out) ← runCall env name args
  pure (env', ← select out names)

/-- The output of a scenario, or none for a malformed input. -/
def runScenario (fs : List (String × String)) : Option String := do
  let P ← number (← field fs "period")
  let (c, i, b) ← match splitOnChar '/' (← field fs "caps") with
    | [c, i, b] => do pure (← number c, ← number i, ← number b)
    | _ => none
  let M ← number (← field fs "margin")
  let E ← number (← field fs "epoch")
  match ledgerOf P c i b M E with
  | .error e => some ("err=" ++ e.name)
  | .ok l =>
    match Env.start l with
    | .error e => some (showError e)
    | .ok env =>
      let before ← field fs "do"
      let calls := if before == "-" then [] else splitOnChar ';' before
      let env ← calls.foldlM (fun env c => (runSelected env c).map (·.1)) env
      (runSelected env (← field fs "call")).map (·.2)

/-! ## The arithmetic of a record -/

/-- The output of the arithmetic of one record: the error of `Ledger::new`
for a period that it refuses, as in a scenario, or none for a malformed
input. -/
def runRecord (fs : List (String × String)) : Option String := do
  let P ← number (← field fs "period")
  let r := creditRecord (← number (← field fs "budget")) (← number (← field fs "spent"))
  match creditLedger P with
  | .error e => some ("err=" ++ e.name)
  | .ok l =>
    let (name, args, names) ← parseCall (← field fs "call")
    let out ← match name, args with
      | "charge", [since, now] => do
        pure s!"ok spent={(l.chargeRecord r (← number since) (← number now)).spent}"
      | "replenish", [now] => do pure s!"ok spent={(l.upToDate r (← number now)).spent}"
      | _, _ => none
    select out names

/-- The output of a line of the vector file for its input. -/
def replay (input : String) : String :=
  let fs := fields input
  let out := if (field fs "budget").isSome then runRecord fs else runScenario fs
  out.getD "malformed"

/-! ## Representative cases -/

-- `scheduler-budget-credit-1.26100`: a charge across five boundaries, budget 50.
#guard replay "period=100 budget=50 spent=57 call=charge(99,598)" == "ok spent=306"

-- `scheduler-budget-credit-2.480`: 29 boundaries of the budget 23 from the spent 1000.
#guard replay "period=100 budget=23 spent=1000 call=replenish(2900)" == "ok spent=333"

-- `scheduler-budget-scopes-accounting-1.13`: a stop at 267 after two boundaries.
#guard replay
  "period=100 caps=20/50/20 margin=10 epoch=0 \
  do=admit(R,T,interactive,0/10/0,interactive,0);run(T,0,267) \
  call=record(T,267).remaining.debt.cpu" ==
  "remaining=0 debt=237 cpu=267"

-- `scheduler-budget-scopes-accounting-2.9`: D has no credit at 50.
#guard replay
  "period=100 caps=20/50/20 margin=10 epoch=0 \
  do=admit(R,A,interactive,0/30/0,interactive,0);\
  admit(R,D,interactive,0/20/0,interactive,0);admit(A,B,interactive,0/20/0,interactive,0);\
  admit(B,C,interactive,0/10/0,interactive,0);run(A,0,10);run(B,10,20);run(C,20,30);\
  run(D,30,40);run(D,40,50) call=available(D,50).credit.end" ==
  "credit=0 end=100"

-- `scheduler-budget-scopes-accounting-3.2`: no credit at 20 after a yield.
#guard replay
  "period=100 caps=20/50/20 margin=10 epoch=0 \
  do=admit(R,T,control,20/0/0,control,0);run(T,0,3);run(T,3,20) \
  call=available(T,20).credit" ==
  "credit=0"

-- `scheduler-budget-scopes-accounting-4.7`: the class has 50 again at 100.
#guard replay
  "period=100 caps=20/50/20 margin=10 epoch=0 \
  do=admit(R,O,interactive,0/20/0,interactive,0);\
  admit(R,Q,interactive,0/30/0,interactive,0);run(O,0,45);release(R,O,45);run(Q,45,50) \
  call=class(interactive,100).remaining" ==
  "remaining=50"

-- `scheduler-budget-scopes-accounting-5.3`: the class bounds the credit of Q to 3.
#guard replay
  "period=100 caps=20/50/20 margin=10 epoch=0 \
  do=admit(R,P,control,20/0/0,control,0);run(P,0,17);release(R,P,17);\
  admit(R,Q,control,20/0/0,control,17) call=available(Q,17).credit" ==
  "credit=3"

-- `scheduler-budget-scopes-accounting-7.4`: the class repaid across 10^10 - 2 boundaries.
#guard replay
  "period=100 caps=20/50/20 margin=10 epoch=0 \
  do=admit(R,P,control,20/0/0,control,0);run(P,0,250);release(R,P,250);\
  replenish(control,1000000000000) call=class(control,1000000000000).remaining.debt" ==
  "remaining=20 debt=0"

-- `scheduler-budget-scopes-lifecycle-1.5`: the control class has nothing left at 20.
#guard replay
  "period=100 caps=20/50/20 margin=10 epoch=0 \
  do=admit(R,P,control,20/0/0,control,0);run(P,0,20);release(R,P,20);\
  admit(R,Q,control,20/0/0,control,20) call=class(control,20).remaining" ==
  "remaining=0"

-- `scheduler-budget-scopes-lifecycle-3.9`: S admitted with 10 after the reap of Q.
#guard replay
  "period=100 caps=20/50/20 margin=10 epoch=0 \
  do=admit(R,P,control,20/0/0,control,0);admit(P,Q,control,10/0/0,control,0);run(Q,0,3);\
  release(P,Q,3);replenish(control,100);admit(P,S,control,10/0/0,control,100) \
  call=record(S,100).remaining" ==
  "remaining=10"

-- `scheduler-budget-scopes-lifecycle-7.14`: R holds 20 of control again after six reaps.
#guard replay
  "period=100 caps=20/50/20 margin=10 epoch=0 \
  do=admit(R,N0,control,20/0/0,control,0);admit(N0,N1,control,20/0/0,control,0);\
  admit(N1,N2,control,20/0/0,control,0);admit(N2,N3,control,20/0/0,control,0);\
  admit(N3,N4,control,20/0/0,control,0);admit(N4,N5,control,20/0/0,control,0);\
  run(N5,0,10);release(N4,N5,100);release(N3,N4,100);release(N2,N3,100);\
  release(N1,N2,100);release(N0,N1,100);release(R,N0,100) call=record(R,100).holdings" ==
  "holdings=20/50/20"

-- `scheduler-budget-4.2`: the interactive class keeps its cap.
#guard replay
  "period=100 caps=20/50/20 margin=10 epoch=0 \
  do=admit(R,T,control,20/0/0,control,0);run(T,0,10);run(T,10,20) \
  call=class(interactive,20).remaining" ==
  "remaining=50"

-- `scheduler-budget-6.4`: the credit 20 after 10^10 boundaries.
#guard replay
  "period=100 caps=20/50/20 margin=10 epoch=0 \
  do=admit(R,T,control,20/0/0,control,0);run(T,0,3);replenish(T,1000000000000) \
  call=available(T,1000000000000).credit" ==
  "credit=20"

-- `scheduler-budget-8.2`: the period that starts at 137.
#guard replay
  "period=100 caps=20/50/20 margin=10 epoch=37 \
  do=admit(R,A,control,20/0/0,control,37);run(A,40,60);\
  admit(R,B,background,0/0/20,background,60);run(B,135,137) \
  call=available(A,137).credit.end" ==
  "credit=20 end=237"

-- `scheduler-budget-accounting-1.6`: the credit 3 at 110.
#guard replay
  "period=100 caps=20/50/20 margin=10 epoch=0 \
  do=admit(R,T,control,20/0/0,control,0);run(T,0,27);run(T,100,110) \
  call=available(T,110).credit" ==
  "credit=3"

-- `scheduler-budget-accounting-2.8`: debt 0 and credit 10 at 800.
#guard replay
  "period=100 caps=20/50/20 margin=10 epoch=0 \
  do=admit(R,T,control,20/0/0,control,0);run(T,0,10);run(T,90,250);replenish(T,700) \
  call=record(T,800).debt.remaining" ==
  "debt=0 remaining=10"

-- `scheduler-budget-accounting-3.1`: the service of the final period.
#guard replay
  "period=100 caps=20/50/20 margin=10 epoch=0 \
  do=admit(R,T,control,20/0/0,control,0);run(T,90,110) call=record(T,110).remaining.cpu" ==
  "remaining=10 cpu=20"

-- `scheduler-budget-accounting-4.2`: a stop at the boundary.
#guard replay
  "period=100 caps=20/50/20 margin=10 epoch=0 \
  do=admit(R,T,control,20/0/0,control,0);run(T,90,100) call=available(T,100).end" ==
  "end=200"

-- `scheduler-budget-accounting-5.22`: the CPU time 20 after twenty dispatches.
#guard replay
  "period=100 caps=20/50/20 margin=10 epoch=0 \
  do=admit(R,T,control,20/0/0,control,0);run(T,0,1);run(T,1,2);run(T,2,3);run(T,3,4);\
  run(T,4,5);run(T,5,6);run(T,6,7);run(T,7,8);run(T,8,9);run(T,9,10);run(T,10,11);\
  run(T,11,12);run(T,12,13);run(T,13,14);run(T,14,15);run(T,15,16);run(T,16,17);\
  run(T,17,18);run(T,18,19);run(T,19,20) call=record(T,20).cpu" ==
  "cpu=20"

-- `scheduler-budget-accounting-6.5`: the credit 15 at 200.
#guard replay
  "period=100 caps=20/50/20 margin=10 epoch=0 \
  do=admit(R,T,control,20/0/0,control,0);run(T,0,45);replenish(T,150) \
  call=available(T,200).credit" ==
  "credit=15"

-- `scheduler-budget-accounting-7.1`: the charge of a stop by a yield.
#guard replay
  "period=100 caps=20/50/20 margin=10 epoch=0 \
  do=admit(R,T,control,20/0/0,control,0);run(T,0,3) call=record(T,3).remaining.cpu" ==
  "remaining=17 cpu=3"

-- `scheduler-budget-accounting-8.5`: the debt 50 of the interactive class.
#guard replay
  "period=100 caps=20/50/20 margin=10 epoch=0 \
  do=admit(R,A,interactive,0/25/0,interactive,0);\
  admit(R,B,interactive,0/25/0,interactive,0);admit(R,C,background,0/0/20,background,0);\
  run(A,0,5);run(B,5,15);run(C,15,20);run(A,90,250) call=class(interactive,250).debt" ==
  "debt=50"

-- `scheduler-budget-accounting-9.1`: a stop after 10^12 boundaries.
#guard replay
  "period=100 caps=20/50/20 margin=10 epoch=0 \
  do=admit(R,T,control,20/0/0,control,0);run(T,0,100000000000000) \
  call=record(T,100000000000000).cpu.debt" ==
  "cpu=100000000000000 debt=79999999999980"

-- `scheduler-budget-lifecycle-3.6`: the class leaves the credit 8 to B.
#guard replay
  "period=100 caps=20/50/20 margin=10 epoch=0 \
  do=admit(R,A,control,20/0/0,control,0);run(A,0,12);release(R,A,12);\
  admit(R,B,control,20/0/0,control,12) call=available(B,12).credit" ==
  "credit=8"

-- `scheduler-budget-lifecycle-4.6`: the credit 15 of B at 200.
#guard replay
  "period=100 caps=20/50/20 margin=10 epoch=0 \
  do=admit(R,A,control,20/0/0,control,0);run(A,0,45);release(R,A,45);\
  admit(R,B,control,20/0/0,control,45) call=available(B,200).credit" ==
  "credit=15"

-- `scheduler-budget-loan-scopes-1.10`: a loan from the reaped C.
#guard replay
  "period=100 caps=20/50/20 margin=10 epoch=0 \
  do=admit(R,P,interactive,0/40/0,interactive,0);admit(R,S,background,0/0/20,control,0);\
  admit(P,C,interactive,0/20/0,interactive,0);run(C,0,1);lend(C,S);run(S,1,65);\
  withdraw(S);release(P,C,65) call=lend(C,S)" ==
  "err=StaleReference"

-- `scheduler-budget-loans-1.10`: B on its own context after the withdrawal.
#guard replay
  "period=100 caps=20/50/20 margin=10 epoch=0 \
  do=admit(R,A,control,20/0/0,control,0);run(A,0,2);\
  admit(R,B,background,0/0/10,control,2);admit(R,C,background,0/0/10,control,2);\
  admit(R,D,interactive,0/50/0,interactive,2);lend(A,B);run(B,2,9);withdraw(B) \
  call=available(B,9).owner.credit.effective" ==
  "owner=B credit=10 effective=background"

-- `scheduler-budget-loans-2.4`: C on the context of A at depth 2.
#guard replay
  "period=100 caps=20/50/20 margin=10 epoch=0 \
  do=admit(R,A,control,20/0/0,control,0);run(A,0,2);\
  admit(R,B,background,0/0/10,interactive,2);admit(R,C,background,0/0/10,control,2);\
  lend(A,B);run(B,2,5);lend(B,C) call=record(C,5).source.effective" ==
  "source=A:2 effective=interactive"

-- `scheduler-budget-loans-3.6`: a second withdrawal of C.
#guard replay
  "period=100 caps=20/50/20 margin=10 epoch=0 \
  do=admit(R,A,control,20/0/0,control,0);run(A,0,2);\
  admit(R,B,background,0/0/10,control,2);admit(R,C,background,0/0/10,control,2);lend(A,B);\
  run(B,2,3);lend(B,C);withdraw(B);withdraw(C) call=withdraw(C)" ==
  "ok none"

-- `scheduler-budget-loans-4.4`: B on the context of A after one boundary.
#guard replay
  "period=100 caps=20/50/20 margin=10 epoch=0 \
  do=admit(R,A,control,20/0/0,control,0);run(A,0,2);\
  admit(R,B,background,0/0/10,control,2);admit(R,C,background,0/0/10,control,2);lend(A,B);\
  run(B,2,20) call=available(B,100).owner.credit" ==
  "owner=A credit=20"

-- `scheduler-budget-loans-5.2`: the debt 190 and the spent 210 of A.
#guard replay
  "period=100 caps=20/50/20 margin=10 epoch=0 \
  do=admit(R,A,control,20/0/0,control,0);run(A,0,2);\
  admit(R,B,background,0/0/10,control,2);admit(R,C,background,0/0/10,control,2);lend(A,B);\
  run(B,2,250) call=record(A,250).debt.spent" ==
  "debt=190 spent=210"

-- `scheduler-budget-loans-7.2`: the release of a borrower.
#guard replay
  "period=100 caps=20/50/20 margin=10 epoch=0 \
  do=admit(R,A,control,20/0/0,control,0);run(A,0,2);\
  admit(R,B,background,0/0/10,control,2);admit(R,C,background,0/0/10,control,2);lend(A,B) \
  call=release(R,B,2)" ==
  "err=OutstandingLoan"

-- `scheduler-budget-loans-8.4`: a loan back to the owner of the context.
#guard replay
  "period=100 caps=20/50/20 margin=10 epoch=0 \
  do=admit(R,A,control,20/0/0,control,0);run(A,0,2);\
  admit(R,B,background,0/0/10,control,2);admit(R,C,background,0/0/10,control,2);lend(A,A);\
  lend(A,B);run(B,2,3) call=lend(B,A)" ==
  "err=OutstandingLoan"

-- `scheduler-budget-loans-9.10`: a ninth level of depth.
#guard replay
  "period=1000 caps=100/600/200 margin=100 epoch=0 \
  do=admit(R,T0,control,100/0/0,control,0);admit(R,T1,background,0/0/10,control,0);\
  admit(R,T2,background,0/0/10,control,0);admit(R,T3,background,0/0/10,control,0);\
  admit(R,T4,background,0/0/10,control,0);admit(R,T5,background,0/0/10,control,0);\
  admit(R,T6,background,0/0/10,control,0);admit(R,T7,background,0/0/10,control,0);\
  admit(R,T8,background,0/0/10,control,0);admit(R,T9,background,0/0/10,control,0);\
  run(T0,0,1);lend(T0,T1);run(T1,1,2);lend(T1,T2);run(T2,2,3);lend(T2,T3);run(T3,3,4);\
  lend(T3,T4);run(T4,4,5);lend(T4,T5);run(T5,5,6);lend(T5,T6);run(T6,6,7);lend(T6,T7);\
  run(T7,7,8);lend(T7,T8);run(T8,8,9) call=lend(T8,T9)" ==
  "err=LoanDepth"

-- `scheduler-budget-loans-10.17`: the pair interactive and control: A's class charged 7.
#guard replay
  "period=100 caps=20/50/20 margin=10 epoch=0 \
  do=admit(R,A,interactive,0/10/0,interactive,0);run(A,0,0);\
  admit(R,B,control,5/0/0,control,0);lend(A,B);run(B,0,7) \
  call=class(interactive,7).remaining" ==
  "remaining=43"

-- `scheduler-budget-loans-11.2`: a second lender of B.
#guard replay
  "period=100 caps=20/50/20 margin=10 epoch=0 \
  do=admit(R,A,control,20/0/0,control,0);run(A,0,2);\
  admit(R,B,background,0/0/10,control,2);admit(R,C,background,0/0/10,control,2);lend(A,B);\
  admit(R,D,interactive,0/50/0,interactive,2) call=lend(D,B)" ==
  "err=OutstandingLoan"

-- `scheduler-budget-waits-1.6`: no credit at 20 after four blocks.
#guard replay
  "period=100 caps=20/50/20 margin=10 epoch=0 \
  do=admit(R,T,control,20/0/0,control,0);run(T,0,5);run(T,5,10);run(T,10,15);run(T,15,20) \
  call=available(T,20).credit.end" ==
  "credit=0 end=100"

-- `scheduler-budget-waits-2.5`: the credit 20 at 1000.
#guard replay
  "period=100 caps=20/50/20 margin=10 epoch=0 \
  do=admit(R,T,control,20/0/0,control,0);run(T,0,45);replenish(T,100);replenish(T,1000) \
  call=record(T,1000).remaining.cpu" ==
  "remaining=20 cpu=45"

-- `scheduler-budget-waits-3.5`: no credit at 100.
#guard replay
  "period=100 caps=20/50/20 margin=10 epoch=0 \
  do=admit(R,T,control,20/0/0,control,0);run(T,0,45);replenish(T,100) \
  call=available(T,100).credit" ==
  "credit=0"

/-! ## Ledgers that `Ledger::new` refuses

No line of the file has such a ledger. The case gives the error of
`Ledger::new`, in the arithmetic of a record as in a scenario, and not a
value on another ledger; the longest period that check 3 accepts gives a
value, and a number that cannot be read gives `malformed` before the ledger
is built. -/

-- Check 3 in the arithmetic of a record: the period 0, for both calls.
#guard replay "period=0 budget=50 spent=57 call=charge(99,598)" == "err=InvalidConfiguration"
#guard replay "period=0 budget=23 spent=1000 call=replenish(2900)" == "err=InvalidConfiguration"

-- Its other limit: the period of 2^62 ticks, and the longest period accepted.
#guard replay "period=4611686018427387904 budget=50 spent=57 call=charge(99,598).spent" ==
  "err=InvalidConfiguration"
#guard replay "period=4611686018427387903 budget=50 spent=57 call=charge(99,598)" ==
  "ok spent=556"

-- The same two limits in a scenario, and check 4: caps and a margin beyond the period.
#guard replay "period=0 caps=0/0/0 margin=0 epoch=0 do=- call=new()" ==
  "err=InvalidConfiguration"
#guard replay "period=4611686018427387904 caps=20/50/20 margin=10 epoch=0 do=- call=new()" ==
  "err=InvalidConfiguration"
#guard replay "period=99 caps=20/50/20 margin=10 epoch=0 do=- call=new()" ==
  "err=InvalidConfiguration"

-- A period beyond 64 bits, and a refused period with a budget that cannot be read.
#guard replay "period=18446744073709551616 budget=50 spent=57 call=charge(99,598)" == "malformed"
#guard replay "period=0 budget=+5 spent=57 call=charge(99,598)" == "malformed"

end Krepi.SpecTests.BudgetLedger.Replay
