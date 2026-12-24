module

public import Krepi.Spec.Loader.Validate
public import Krepi.SpecTests.Dispatch.Builder
public meta import Krepi.Spec.Loader.Validate
public meta import Krepi.SpecTests.Dispatch.Builder

/-!
# Replay of the dispatch vectors

`replay` answers one line of `verification/vectors/runtime-sdk/dispatch.vectors`
through the specification: it reads the input, runs on the fixture that it names
the steps of the test before the case, and writes the output of the step of the
case in the notation of `Legacy test vectors` of the contract
(`docs/domains/runtime-sdk/dispatch/contract.md`), in its canonical form, so that
`cargo xtask formal vectors` compares it with the expected output as text. The
expected outputs are the literals of the vector file; nothing here computes them.

An input is these fields in this order, each once, separated by single spaces:
`fixture=`, `loader` or `abi`; for `loader` also `bytes=`, the bytes of the entry of the
image I; `do=`, the earlier steps of the test joined by `;`, or `-` for none, their
outputs dropped; and `call=`, the step of the case. A step is `<name>(<arguments>)`, the
arguments joined by `,`. A value is a decimal number, `B`, `G` or `M` of the contract,
the name of an operation for its number, or a handle `<slot>@<generation>`; or one of
these, `+` or `-`, and another.

**The fixture `loader`.** The steps run on a plan, at first `plan(I, bytes)`, and
the limits L of the contract:

- `seg(o,f,a,m,x)`, the validation of that segment into the plan: `ok plan=` with
  the segments of the plan with it, in the same form with decimal numbers, joined
  by `;`. As a step of `do=` it is staged: the plan is then that plan, and after a
  refusal the one before;
- `commit(e)`, the commit of the plan at `e`: `ok private_pages=<n>`.

**The fixture `abi`.** The steps run on the state and the tables of
`Krepi.SpecTests.Dispatch.Builder`:

- `<operation>(X,<value>,…)`, the system call of the operation by the thread of X,
  one of C and O: the values are the argument registers from `x0`, and each
  `x<i>=<value>` after them sets another of `x0` to `x8`; the registers that a call
  does not name hold 0, `x7` the version 1 and `x8` the number of the operation. A
  `revoke` is called again until its result. The output is `ok`, with the handle of a
  `derive` or a `copy` after it, or `passes` for a `kill` or a `query` whose handle has
  passed its lookup;
- `reap(P)`, R kills and reaps P, and `child()`, R creates its next child: `ok`.

A refusal of either fixture is `err=<error>`, and any other input `malformed`, among
them one with a call that `syscall` accepts of an operation that the builder does not
run.

The `#guard`s below run a case or more of each replayed vector of the file, their
inputs and outputs literals of the file, and check the names of the errors against
the contract. The whole file is replayed by the driver of `cargo xtask formal
vectors`.
-/

@[expose] public section

namespace Krepi.SpecTests.Dispatch.Replay

open Krepi.Spec.Dispatch (Operation Registers Status)
open Krepi.Spec.Objects (ObjectRef)
open Krepi.Spec.Capabilities (State)
open Krepi.Spec.Capabilities.Handle (slot generation)
open Krepi.Spec.Loader (Accepted Limits Plan Segment validate)
open Krepi.SpecTests.Dispatch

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

/-- The fields of an input in their order, or none when a part of it is not a field. -/
def fields (input : String) : Option (List (String × String)) :=
  (splitOnChar ' ' input).mapM keyValue

/-- A number written in decimal digits. -/
def number (s : String) : Option Nat :=
  if s.isEmpty then none
  else s.toList.foldlM (fun a c =>
    if c.isDigit then some (a * 10 + (c.toNat - '0'.toNat)) else none) 0

/-- A handle `<slot>@<generation>`. -/
def handle (s : String) : Option Nat :=
  match splitOnChar '@' s with
  | [i, g] => do
    let i ← number i
    let g ← number g
    if i < 2 ^ 16 && g < 2 ^ 48 then some (h i g).toNat else none
  | _ => none

/-- An operation by its name in the contract. -/
def operation (s : String) : Option Operation := Operation.all.find? (·.name == s)

/-- The values that the contract names: B, the start of the image window; G, the guard
of the limits L; and M, $2^{64} - 4096$. -/
def NAMED : List (String × Nat) :=
  [("B", 0x40_2000_0000), ("G", 0x40_201F_B000), ("M", 0xFFFF_FFFF_FFFF_F000)]

/-- A value without `+` or `-`. -/
def atom (s : String) : Option Nat :=
  number s <|> handle s <|> (NAMED.find? (·.1 == s)).map (·.2) <|>
    (operation s).map fun o => (numberOf o).toNat

/-- A 64-bit value: an atom, or two joined by `+` or `-`. -/
def value (s : String) : Option UInt64 := do
  let n ← match s.toList.span fun c => c != '+' && c != '-' with
    | (a, []) => atom (String.ofList a)
    | (a, c :: b) => do
      let a ← atom (String.ofList a)
      let b ← atom (String.ofList b)
      if c == '+' then some (a + b) else if b ≤ a then some (a - b) else none
  if n < 2 ^ 64 then some (UInt64.ofNat n) else none

/-- A step `<name>(<arguments>)`. -/
def parseStep (s : String) : Option (String × List String) :=
  match s.toList.span (· != '(') with
  | (name, '(' :: rest) =>
    match rest.span (· != ')') with
    | (inner, [')']) =>
      some (String.ofList name,
        if inner.isEmpty then [] else splitOnChar ',' (String.ofList inner))
    | _ => none
  | _ => none

/-- The steps of the value `before` of `do=` and the step of the value `call` of `call=`. -/
def steps (before call : String) :
    Option (List (String × List String) × String × List String) := do
  let before ← if before == "-" then some [] else (splitOnChar ';' before).mapM parseStep
  pure (before, ← parseStep call)

/-! ## The fixture `loader` -/

/-- The limits L of the contract, and values that no step reads for the three fields that
the contract does not give. -/
def LIMITS : Limits := ⟨512, 8, 64, 4, 1, 1, 1⟩

/-- A segment in the notation of the contract. -/
def showSegment (s : Segment) : String :=
  s!"seg({s.offset},{s.fileBytes},{s.address},{s.memoryBytes},{s.flags})"

/-- A step on the plan `p`: the plan after it and its output, or none for a malformed
step. -/
def loaderStep (p : Plan) (name : String) (args : List String) : Option (Plan × String) := do
  let step ← match ← args.mapM value with
    | [o, f, a, m, x] =>
      if name == "seg" then some (.segment ⟨o, f, a, m, x⟩) else none
    | [e] => if name == "commit" then some (.commit e) else none
    | _ => none
  pure (match validate (some p) step LIMITS with
    | .ok (.segment p') => (p', "ok plan=" ++ ";".intercalate (p'.segments.map showSegment))
    | .ok (.commit n) => (p, s!"ok private_pages={n}")
    | .ok (.limits _) => (p, "ok")
    | .error e => (p, "err=" ++ e.name))

/-! ## The fixture `abi` -/

/-- The output of a call. -/
def showAnswer : Answer → String
  | .refused e => "err=" ++ e.name
  | .error e => "err=" ++ e.name
  | .handle h => s!"ok {slot h}@{generation h}"
  | .done => "ok"
  | .again => "again"
  | .passed => "passes"
  | .unserved => "unserved"

/-- The registers `r` with `v` in `x<i>`, for `i` at most 8. -/
def setRegister (r : Registers) (i : Nat) (v : UInt64) : Option Registers :=
  if h : i < 6 then some { r with args := r.args.set i v }
  else if i == 6 then some { r with x6 := v }
  else if i == 7 then some { r with x7 := v }
  else if i == 8 then some { r with x8 := v }
  else none

/-- The registers of a call of `o` with the arguments `args`: the values from `x0` on, and
then the registers that `x<i>=<value>` names, each once and none that has a value. -/
def registers (o : Operation) (args : List String) : Option Registers := do
  let (plain, named) := args.span fun a => !a.toList.contains '='
  let values ← plain.mapM value
  let named ← named.mapM fun a => do
    let (x, v) ← keyValue a
    pure (← ["x0", "x1", "x2", "x3", "x4", "x5", "x6", "x7", "x8"].idxOf? x, ← value v)
  let places := List.range values.length ++ named.map (·.1)
  if 6 < values.length || !decide places.Nodup then none
  named.foldlM (fun r (i, v) => setRegister r i v) (request o values)

/-- A step on the state `s`: the state after it and its output, or none for a malformed
step. -/
def abiStep (s : State) (name : String) (args : List String) : Option (State × String) := do
  if name == "reap" && args == ["P"] then
    return (← reaped s, "ok")
  if name == "child" && args.isEmpty then
    return (← nextChild s, "ok")
  let o ← operation name
  let caller ← args.head?
  let x ← if caller == "C" then some C else if caller == "O" then some O else none
  let r ← registers o (args.drop 1)
  let (s', a) := callAll s x r (Krepi.SpecTests.Capabilities.fuel s)
  if a == .unserved then none
  pure (s', showAnswer a)

/-! ## The cases -/

/-- The output of the step `call` after the steps `before` from `s`. -/
def runSteps (step : α → String → List String → Option (α × String)) (s : α)
    (before : List (String × List String)) (call : String × List String) : Option String := do
  let s ← before.foldlM (fun s c => (step s c.1 c.2).map (·.1)) s
  pure (← step s call.1 call.2).2

/-- The output of a case, or none for a malformed input. -/
def runCase (input : String) : Option String := do
  match ← fields input with
  | [("fixture", "loader"), ("bytes", bytes), ("do", before), ("call", call)] =>
    let (before, call) ← steps before call
    runSteps loaderStep (Plan.new 0 0 (← value bytes)) before call
  | [("fixture", "abi"), ("do", before), ("call", call)] =>
    let (before, call) ← steps before call
    runSteps abiStep START before call
  | _ => none

/-- The output of a line of the vector file for its input. -/
def replay (input : String) : String := (runCase input).getD "malformed"

/-! ## Representative cases -/

-- `loader-1.1`: an entry of one byte does not hold the page of S.
#guard replay "fixture=loader bytes=1 do=- call=seg(4096,4096,B,4096,5)" == "err=Truncated"

-- `loader-1.4096`: an entry that ends with the page before S.
#guard replay "fixture=loader bytes=4096 do=- call=seg(4096,4096,B,4096,5)" == "err=Truncated"

-- `loader-1.4097`: an entry with one byte in the page of S, which belongs to it.
#guard replay "fixture=loader bytes=4097 do=- call=seg(4096,4096,B,4096,5)" ==
  "ok plan=seg(4096,4096,275414777856,4096,5)"

-- `loader-1.8192`: the entry of the fixture.
#guard replay "fixture=loader bytes=8192 do=- call=seg(4096,4096,B,4096,5)" ==
  "ok plan=seg(4096,4096,275414777856,4096,5)"

-- `loader-2.6`: a size in memory whose sum with B exceeds 64 bits.
#guard replay "fixture=loader bytes=8192 do=- call=seg(4096,4096,B,M,5)" == "err=Overflow"

-- `loader-3.2`: an entry in an R segment.
#guard replay "fixture=loader bytes=8192 do=seg(4096,4096,B,4096,4) call=commit(B)" == "err=Entry"

-- `loader-4.3`: the plan with S alone, after two refusals.
#guard replay "fixture=loader bytes=8192 do=seg(4096,4096,B,4096,5);seg(4096,4096,B,4096,5);\
  seg(4096,4096,B,4096,7) call=commit(B)" == "ok private_pages=4"

-- `loader-5.1`: an RW segment of no byte of the file, from the end of the entry.
#guard replay "fixture=loader bytes=8192 do=- call=seg(8192,0,B+4096,4096,6)" ==
  "ok plan=seg(8192,0,275414781952,4096,6)"

-- `loader-6.1`: the overflow before the check of the window.
#guard replay "fixture=loader bytes=8192 do=- call=seg(4096,4096,M,4096,5)" == "err=Overflow"

-- `loader-7.3`: the 16 private pages of V and the 4 of the stack.
#guard replay "fixture=loader bytes=8192 do=seg(4096,4096,G-4096,4096,5);seg(8192,0,B,65536,6) \
  call=commit(G-4096)" == "ok private_pages=20"

-- `loader-9.6`: an entry of $2^{64} - 1$.
#guard replay "fixture=loader bytes=8192 do=seg(4096,4096,B,4096,5) \
  call=commit(18446744073709551615)" == "err=Entry"

-- `abi-validation-1.5`: $2^{32}$ plus the number of `kill`.
#guard replay "fixture=abi do=kill(C,2@1,x7=0);kill(C,2@1,x7=4294967296);\
  kill(C,2@1,x7=18446744073709551615);kill(C,2@1,x8=0) call=kill(C,2@1,x8=4294967296+kill)" ==
  "err=UNSUPPORTED_OPERATION"

-- `abi-validation-2.7`: `x6` of a `derive`, after the cases of `query`.
#guard replay "fixture=abi do=query(C,2@1,0,x6=1);query(C,2@1,0,x6=18446744073709551615);\
  query(C,2@1,0,x2=18446744073709551615);query(C,2@1,0,x3=18446744073709551615);\
  query(C,2@1,0,x4=18446744073709551615);query(C,2@1,0,x5=18446744073709551615) \
  call=derive(C,3@1,1,5,0,x6=1)" == "err=INVALID_ARGUMENT"

-- `abi-validation-3.2`: bit 4, which a thread does not define.
#guard replay "fixture=abi do=derive(C,3@1,0,5) call=derive(C,3@1,16,5)" == "err=PermissionDenied"

-- `abi-authority-1.5`: O derives from the slot 2 of its own table, which is empty.
#guard replay "fixture=abi do=query(O,2@1,0);close(O,2@1);revoke(O,2@1);kill(O,2@1) \
  call=derive(O,2@1,1,4)" == "err=NoCapability"

-- `abi-authority-2.5`: a capability without GRANT derives nothing.
#guard replay "fixture=abi do=derive(C,2@1,1,4);query(C,4@1,0);kill(C,4@1);revoke(C,4@1) \
  call=derive(C,4@1,1,5)" == "err=PermissionDenied"

-- `abi-authority-3.7`: a `revoke` with REVOKE and no descendant.
#guard replay "fixture=abi do=derive(C,2@1,5,4);derive(C,4@1,2,5);derive(C,4@1,1,5);\
  derive(C,2@1,12,6);query(C,6@1,0);kill(C,6@1) call=revoke(C,6@1)" == "ok"

-- `abi-authority-4.2`: a slot beyond the table.
#guard replay "fixture=abi do=derive(C,2@1,1,0);derive(C,2@1,1,1);derive(C,2@1,1,4);\
  derive(C,2@1,1,5);derive(C,2@1,1,6);derive(C,2@1,1,7);derive(C,2@1,1,4) call=derive(C,2@1,1,8)" ==
  "err=InvalidSlot"

-- `abi-authority-5.2`: the next child of R in the slot of P does not revive the capability.
#guard replay "fixture=abi do=reap(P);query(C,2@1,0);child() call=query(C,2@1,0)" ==
  "err=StaleReference"

-- `abi-lifecycle-2.9`: the next generation of a slot that a `revoke` has emptied.
#guard replay "fixture=abi do=derive(C,2@1,31,4);derive(C,4@1,1,5);close(C,4@1);query(C,4@1,0);\
  query(C,5@1,0);revoke(C,2@1);query(C,5@1,0);query(C,2@1,0) call=derive(C,2@1,1,4)" == "ok 4@2"

-- `abi-lifecycle-3.2`: CONTROL does not give OBSERVE.
#guard replay "fixture=abi do=derive(C,2@1,2,4) call=query(C,4@1,0)" == "err=PermissionDenied"

/-! Vectors of other pages, whose cases of the dispatch are here. -/

-- `abi-ipc-validation-1.1`: the version 0.
#guard replay "fixture=abi do=- call=call(C,0@1,x7=0)" == "err=UNSUPPORTED_VERSION"

-- `abi-ipc-validation-2.5`: `x4` of a `receive`, after the cases of `call`.
#guard replay "fixture=abi do=call(C,0@1,x6=1);call(C,0@1,x6=9223372036854775808);\
  call(C,0@1,x6=18446744073709551615);receive(C,0@1,x6=1) call=receive(C,0@1,x4=1)" ==
  "err=INVALID_ARGUMENT"

-- `waits-transfers-5.2`: `x6` of a call that transfers a capability.
#guard replay "fixture=abi do=call(C,0@1,13,17,0,2@1,31,x7=0) \
  call=call(C,0@1,13,17,0,2@1,31,x6=1)" == "err=INVALID_ARGUMENT"

-- `abi-notification-3.3`: a number of all 64 bits.
#guard replay "fixture=abi do=signal(C,0@1,1,x7=0);signal(C,0@1,1,x6=1) \
  call=signal(C,0@1,1,x8=18446744073709551615)" == "err=UNSUPPORTED_OPERATION"

-- `abi-waits-3.5`: the version 0 of a `receive`, after its unused registers.
#guard replay "fixture=abi do=call(C,0@1,x7=0);call(C,0@1,x6=1);receive(C,0@1,x4=1);\
  receive(C,0@1,x5=1) call=receive(C,0@1,x7=0)" == "err=UNSUPPORTED_VERSION"

/-! ## Names -/

-- The names of the errors and of the statuses as the contract writes them (`Errors`): the 14
-- of the module `loader`, in the order of its table, and the 3 of the module `dispatch`.
#guard [Krepi.Spec.Loader.Error.bounds, .alignment, .overflow, .permissions, .entry, .notStaged,
    .truncated, .overlap, .capacity, .privatePages, .invalidConfiguration, .windowTables,
    .rootPrivatePages, .bundleLimits].map (·.name) ==
  ["Bounds", "Alignment", "Overflow", "Permissions", "Entry", "NotStaged", "Truncated", "Overlap",
    "Capacity", "PrivatePages", "InvalidConfiguration", "WindowTables", "RootPrivatePages",
    "BundleLimits"]
#guard [Status.unsupportedOperation, .unsupportedVersion, .invalidArgument].map (·.name) ==
  ["UNSUPPORTED_OPERATION", "UNSUPPORTED_VERSION", "INVALID_ARGUMENT"]

-- An input that names no fixture, an unknown step, a wrong count of arguments, a value beyond
-- 64 bits or a register beyond `x8` is malformed; so is one with a part that is not a field, a
-- field that its fixture does not have, one out of its order or twice, a register named twice or
-- with a value already, or a call that the builder does not run.
#guard ["", "fixture=loader bytes=8192 do=- call=seg(4096,4096,B,4096)",
    "fixture=loader bytes=8192 do=- call=commit(18446744073709551616)",
    "fixture=abi do=- call=kill(X,2@1)", "fixture=abi do=- call=nothing(C)",
    "fixture=abi do=- call=kill(C,2@1,x9=0)", "fixture=abi do=-  call=kill(C,2@1)",
    "fixture=abi do=- call=kill(C,2@1) kill", "fixture=abi bytes=1 do=- call=kill(C,2@1)",
    "fixture=abi call=kill(C,2@1) do=-", "fixture=abi do=- call=kill(C,2@1) call=kill(C)",
    "fixture=abi do=- call=kill(C,2@1,x7=0,x7=1)", "fixture=abi do=- call=kill(C,0@1,x0=2@1)",
    "fixture=abi do=- call=kill(C,x7=1,2@1)", "fixture=abi do=- call=kill(C,2@1,x07=1)",
    "fixture=abi do=- call=wait_set_add(C,0,99@99)",
    "fixture=abi do=yield(C) call=kill(C,2@1)"].all (replay · == "malformed")

end Krepi.SpecTests.Dispatch.Replay
