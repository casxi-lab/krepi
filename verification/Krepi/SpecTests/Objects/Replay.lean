module

public import Krepi.SpecTests.Objects.Builder
public meta import Krepi.SpecTests.Objects.Builder

/-!
# Replay of the objects vectors

`replay` answers one line of
`verification/vectors/objects-capabilities/objects.vectors` through the
specification: it reads the input in the vector notation of the component's
`specification.md`, builds the table that it declares, runs the calls that it
names and writes the output of the last call in the notation of the
contract's `Legacy test vectors` section, in its canonical form, so that
`cargo xtask formal vectors` compares it with the expected output as text.
The expected outputs are the literals of the vector file; nothing here
computes them.

An input is fields separated by single spaces:

- `table=` the fields of the capacity record that the case sets,
  `<name>=<value>` joined by `,` with the names of the contract's field
  table, or `-` for none: the other capacities 1 and the other reserves 0;
- `first=` the number of the first pool;
- `do=` the earlier calls of the test, `-` for none, joined by `;`, run in
  order before the call, their outputs dropped;
- `call=` the call of the case.

The table is that of `ObjectTable::new` of the record's capacities, with a
table pool of 32 pages and one CPU, at the first pool number, with its
storage; when `ObjectTable::new` refuses there is no table, and only
`validate` and `new` can run. The audit counters start at 0.

A call is `<entry>(<arguments>)`, the arguments joined by `,`:
`validate(<fields>)`, `validate_capacities` of the 48 bytes of the record of
those fields with $2^{64} - 1$ free pages and no pages for other holders;
`new()`, `ObjectTable::new` of the table's record at its first pool number;
`pair(<class>)` and `pair(<class>,fault)`, the creation of a process and its
thread of a test (`pair`), owned by the kernel domain, the second at an
armed fault-injection point; `release_pair(<reference>,<reference>)`, their
release (`releasePair`); `choose(<pool>,<class>)`; `resolve(<reference>,<kind>)`;
`counts(<pool>)`; `check(kernel,<item>,<n>)`, `check` of the record of the
kernel domain; and `audit(<pool>)`, the audit counters of the pool. The
rounds of `objects-10` are `round()`, one round: an ordinary pair, the
process reference of the round before resolved, and the release of the
pair; and `rounds(<n>)`, `n` rounds. The writes of a test are
`set_generation(<pool>,<slot>,<generation>)`, `set_generations(<generation>)`
of every carved slot, `set_free(<pool>,<slot>)` and
`set_capacity(<pool>,<capacity>)`. A reference is
`<pool>:<slot>:<generation>`; pools are `process`, `thread`, `endpoint`,
`notification`, `device_directory` and `device_grant`; kinds those and
`reply` and `vm_region`; classes `ordinary` and `control`; items
`child_processes`, `endpoints`, `notifications`, `capability_slots`,
`committed_pages`, `loaded_pages` and `page_table_pages`.

The output of a call is `ok`, followed by its fields, or `err=<error>`:
`pair` gives `process=<reference> thread=<reference>`, `choose` gives
`slot=<n>` and `counts` gives `free=<n> allocated=<n> retired=<n>`; the
others give `ok` alone. `audit` gives `occupied=<n> released=<n>` and
`round` gives `process=<reference> thread=<reference> stale=<output>`, the
output of the resolution, `-` in the first round, the forms of the lines of
`objects-10`; a test write gives `ok`. A call followed by `.` and the name
of a field of its output gives that field alone, `<field>=<value>`. An input
that names an unknown call, pool, kind, class, item or field, or a call on no
table, gives `malformed`.

The `#guard`s below run one case of each vector of the file, its input and
output literals of the file; `activation-legacy-<n>` and
`activation-parallel-<n>` have the same cases, so one guard runs the case of
both. The whole file is replayed by the driver of `cargo xtask formal
vectors`.
-/

@[expose] public section

namespace Krepi.SpecTests.Objects.Replay

open Krepi.Spec.Objects Krepi.SpecTests.Objects

/-! ## Reading the input -/

/-- The pieces of `s` between the characters `c`. -/
def splitOnChar (c : Char) (s : String) : List String :=
  let rec go : List Char → List Char → List String
    | [], acc => [String.ofList acc.reverse]
    | x :: rest, acc => if x == c then String.ofList acc.reverse :: go rest [] else go rest (x :: acc)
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

/-- A number written in decimal digits. -/
def number (s : String) : Option Nat :=
  match s.toList with
  | [] => none
  | digits => digits.foldlM (fun acc c => if c.isDigit then some (acc * 10 + (c.toNat - '0'.toNat)) else none) 0

/-- A number below $2^{\mathrm{bits}}$. -/
def numberBelow (bits : Nat) (s : String) : Option Nat := do
  let n ← number s
  if n < 2 ^ bits then some n else none

/-- A reference `<pool>:<slot>:<generation>`. -/
def reference (s : String) : Option ObjectRef :=
  match splitOnChar ':' s with
  | [p, i, g] => do
    pure ⟨UInt64.ofNat (← numberBelow 64 p), UInt32.ofNat (← numberBelow 32 i), UInt64.ofNat (← numberBelow 64 g)⟩
  | _ => none

/-- A pool by its name. -/
def pool (s : String) : Option Pool :=
  match s with
  | "process" => some .process
  | "thread" => some .thread
  | "endpoint" => some .endpoint
  | "notification" => some .notification
  | "device_directory" => some .deviceDirectory
  | "device_grant" => some .deviceGrant
  | _ => none

/-- A kind by its name: the kinds of the pools, a reply and a VM region. -/
def kind (s : String) : Option Kind :=
  match s with
  | "reply" => some .reply
  | "vm_region" => some .vmRegion
  | _ => (pool s).map Pool.kind

/-- An allocation class by its name. -/
def allocClass (s : String) : Option AllocClass :=
  match s with
  | "ordinary" => some .ordinary
  | "control" => some .control
  | _ => none

/-- A quota item by its name. -/
def item (s : String) : Option Item :=
  match s with
  | "child_processes" => some .childProcesses
  | "endpoints" => some .endpoints
  | "notifications" => some .notifications
  | "capability_slots" => some .capabilitySlots
  | "committed_pages" => some .committedPages
  | "loaded_pages" => some .loadedPages
  | "page_table_pages" => some .pageTables
  | _ => none

/-- A record from the fields `<name>=<value>` that a case sets, the others
those of `DEFAULT`. -/
def record (fs : List String) : Option Record :=
  fs.foldlM (fun r f => do
    let (name, value) ← keyValue f
    withField r name (UInt32.ofNat (← numberBelow 32 value))) DEFAULT

/-- The record of the field `table=`. -/
def tableRecord (s : String) : Option Record := if s == "-" then some DEFAULT else record (splitOnChar ',' s)

/-- A call `<entry>(<arguments>)` with an optional `.<field>` after it: the
entry, its arguments and the field. -/
def parseCall (s : String) : Option (String × List String × Option String) :=
  match s.toList.span (· != '(') with
  | (name, '(' :: rest) =>
    match rest.span (· != ')') with
    | (inner, ')' :: after) =>
      let args := if inner.isEmpty then [] else splitOnChar ',' (String.ofList inner)
      match after with
      | [] => some (String.ofList name, args, none)
      | '.' :: f => some (String.ofList name, args, some (String.ofList f))
      | _ => none
    | _ => none
  | _ => none

/-! ## Running the calls -/

/-- The state of a case: the record and first pool number of its table, the
table, the audit counters, and the process reference of the last round. -/
structure Env where
  record : Record
  first : UInt64
  table : Option ObjectTable
  audit : Audit
  last : Option ObjectRef

/-- A reference in the vector notation. -/
def showRef (r : ObjectRef) : String := s!"{r.pool}:{r.slot}:{r.generation}"

/-- The output of an error. -/
def showError (e : ObjectError) : String := "err=" ++ e.name

/-- The output of an entry without a value. -/
def showUnit : Except ObjectError α → String
  | .ok _ => "ok"
  | .error e => showError e

/-- One round of `objects-10` on the table: an ordinary pair, the resolution
of the process reference of the round before, and the release of the pair;
the state after it and the output of the round. -/
def round (env : Env) (t : ObjectTable) : Env × String :=
  match pair t env.audit .ordinary .kernel false with
  | .error e => (env, showError e)
  | .ok (t₁, a₁, pr, tr) =>
    let stale := match env.last with
      | none => "-"
      | some r => showUnit (t₁.resolve r .process)
    match releasePair t₁ a₁ pr tr with
    | .error e => (env, showError e)
    | .ok (t₂, a₂) =>
      ({ env with table := some t₂, audit := a₂, last := some pr },
        s!"process={showRef pr} thread={showRef tr} stale={stale}")

/-- `n` rounds of `objects-10`. -/
def rounds (env : Env) : Nat → Env
  | 0 => env
  | n + 1 =>
    match env.table with
    | some t => rounds (round env t).1 n
    | none => env

/-- A call on a table: the state after it and its output, or none for a
malformed call. -/
def runOnTable (env : Env) (t : ObjectTable) (name : String) (args : List String) :
    Option (Env × String) :=
  match name, args with
  | "pair", c :: rest => do
    let cls ← allocClass c
    let armed ← match rest with
      | [] => some false
      | ["fault"] => some true
      | _ => none
    pure <| match pair t env.audit cls .kernel armed with
      | .ok (t', a', pr, tr) =>
        ({ env with table := some t', audit := a' }, s!"ok process={showRef pr} thread={showRef tr}")
      | .error e => (env, showError e)
  | "release_pair", [r₁, r₂] => do
    let pr ← reference r₁
    let tr ← reference r₂
    pure <| match releasePair t env.audit pr tr with
      | .ok (t', a') => ({ env with table := some t', audit := a' }, "ok")
      | .error e => (env, showError e)
  | "choose", [p, c] => do
    let p ← pool p
    let cls ← allocClass c
    pure (env, match t.choose (t.number p) cls with
      | .ok i => s!"ok slot={i}"
      | .error e => showError e)
  | "resolve", [r, k] => do pure (env, showUnit (t.resolve (← reference r) (← kind k)))
  | "counts", [p] => do
    let c := t.counts (← pool p)
    pure (env, s!"ok free={c.free} allocated={c.allocated} retired={c.retired}")
  | "check", ["kernel", i, n] => do
    pure (env, showUnit (t.kernel.check (← item i) (UInt64.ofNat (← numberBelow 64 n))))
  | "audit", [p] => do
    let a := env.audit.get (← pool p)
    pure (env, s!"occupied={a.occupied} released={a.released}")
  | "round", [] => some (round env t)
  | "rounds", [n] => do pure (rounds env (← number n), "ok")
  | "set_generation", [p, i, g] => do
    let t' := setGeneration t (← pool p) (← number i) (UInt64.ofNat (← numberBelow 64 g))
    pure ({ env with table := some t' }, "ok")
  | "set_generations", [g] => do
    pure ({ env with table := some (setGenerations t (UInt64.ofNat (← numberBelow 64 g))) }, "ok")
  | "set_free", [p, i] => do pure ({ env with table := some (setFree t (← pool p) (← number i)) }, "ok")
  | "set_capacity", [p, n] => do
    pure ({ env with table := some (setCapacity t (← pool p) (UInt32.ofNat (← numberBelow 32 n))) }, "ok")
  | _, _ => none

/-- A call: `validate` and `new`, which need no table, or a call on the
table, with the field that the call selects. -/
def runCall (env : Env) (call : String) : Option (Env × String) := do
  let (name, args, sel) ← parseCall call
  let (env', out) ← match name, args with
    | "validate", fs => do pure (env, showUnit (validate (← record fs)))
    | "new", [] => some (env, showUnit (tableOf env.record env.first))
    | _, _ => do runOnTable env (← env.table) name args
  match sel with
  | none => pure (env', out)
  | some f =>
    let pre := f ++ "="
    let found ← (splitOnChar ' ' out).find? (·.startsWith pre)
    pure (env', found)

/-- The output of a case, or none for a malformed input. -/
def runCase (fs : List (String × String)) : Option String := do
  let r ← tableRecord (← field fs "table")
  let first ← numberBelow 64 (← field fs "first")
  let first := UInt64.ofNat first
  let env : Env := ⟨r, first, (tableOf r first).toOption, Audit.zero, none⟩
  let before := (← field fs "do")
  let calls := if before == "-" then [] else splitOnChar ';' before
  let env ← calls.foldlM (fun env c => (runCall env c).map (·.1)) env
  let (_, out) ← runCall env (← field fs "call")
  pure out

/-- The output of a line of the vector file for its input. -/
def replay (input : String) : String := (runCase (fields input)).getD "malformed"

/-! ## Representative cases -/

-- `objects-1.9`: the control pair takes the reserved process slot 2 and
-- thread slot 3 after a faulted creation, two ordinary pairs and a refusal.
#guard replay
  "table=processes=3,threads=4,reserved_processes=1,reserved_threads=1 first=1 \
  do=pair(ordinary,fault);counts(process);counts(thread);pair(ordinary);pair(ordinary);\
  pair(ordinary);choose(process,control);check(kernel,child_processes,1) call=pair(control)" ==
  "ok process=1:2:1 thread=2:3:1"

-- `objects-2.3`: the first pool number 0.
#guard replay "table=processes=1,threads=1 first=0 \
  do=validate(processes=0,threads=1);validate(processes=1,threads=0) call=new()" ==
  "err=InvalidConfiguration"

-- `objects-3.25`: after eight faulted creations a pair commits at generation 1.
#guard replay
  "table=processes=2,threads=2 first=1 \
  do=pair(ordinary,fault);counts(process);counts(thread);\
  pair(ordinary,fault);counts(process);counts(thread);\
  pair(ordinary,fault);counts(process);counts(thread);\
  pair(ordinary,fault);counts(process);counts(thread);\
  pair(ordinary,fault);counts(process);counts(thread);\
  pair(ordinary,fault);counts(process);counts(thread);\
  pair(ordinary,fault);counts(process);counts(thread);\
  pair(ordinary,fault);counts(process);counts(thread) \
  call=pair(ordinary)" ==
  "ok process=1:0:1 thread=2:0:1"

-- `objects-4.1`: the thread pool runs out through its control reserve.
#guard replay "table=processes=2,threads=2,reserved_threads=1 first=1 do=pair(ordinary) \
  call=pair(ordinary)" == "err=PoolExhausted"

-- `objects-5.3`: the control pair takes the reserved slots.
#guard replay
  "table=processes=2,threads=2,reserved_processes=1,reserved_threads=1 first=1 \
  do=pair(ordinary);choose(thread,ordinary);pair(ordinary) call=pair(control)" ==
  "ok process=1:1:1 thread=2:1:1"

-- `objects-6.1`: the root's pair in pools of every slot reserved, from the
-- first pool number 13.
#guard replay
  "table=processes=1,threads=1,reserved_processes=1,reserved_threads=1 first=13 do=- \
  call=pair(control)" == "ok process=13:0:1 thread=14:0:1"

-- `objects-8.1`: a process reference of another table.
#guard replay "table=processes=1,threads=1 first=7 do=pair(ordinary) \
  call=resolve(1:0:1,process)" == "err=WrongPool"

-- `objects-10.3`: the third round.
#guard replay
  "table=processes=8,threads=16,reserved_processes=1,reserved_threads=2 first=1 \
  do=pair(control);rounds(2) call=round()" ==
  "process=1:0:3 thread=2:0:3 stale=err=StaleReference"

-- `objects-11.3`: a release at generation $2^{64} - 1$ retires the slot.
#guard replay
  "table=processes=2,threads=3 first=1 do=set_generations(18446744073709551615);\
  pair(ordinary);release_pair(1:0:18446744073709551615,2:0:18446744073709551615) \
  call=counts(process)" == "ok free=1 allocated=0 retired=1"

-- `activation-legacy-1` and `activation-parallel-1`: a missing owner.
#guard replay
  "table=processes=2,threads=3 first=1 do=set_generation(thread,0,2);set_generation(process,1,3);\
  set_generation(thread,1,4);pair(ordinary);pair(ordinary);set_free(process,0) \
  call=resolve(1:0:1,process)" == "err=StaleReference"

-- `activation-legacy-2` and `activation-parallel-2`: a pool of no process
-- slot, which `validate_capacities` refuses.
#guard replay
  "table=processes=2,threads=3 first=1 do=set_generation(thread,0,2);set_generation(process,1,3);\
  set_generation(thread,1,4);pair(ordinary);pair(ordinary);validate(processes=0,threads=3);\
  set_capacity(process,0) call=resolve(1:0:1,process)" == "err=StaleReference"

-- `activation-legacy-3` to `-6`, `-8` to `-10` and their `activation-parallel`
-- counterparts: the owner references of the fixture, in this order.
#guard ["1:2:1", "1:4294967295:1", "2:0:1", "1:0:2", "1:1:1", "2:0:1", "1:0:2"].map (fun r =>
  replay ("table=processes=2,threads=3 first=1 do=set_generation(thread,0,2);\
  set_generation(process,1,3);set_generation(thread,1,4);pair(ordinary);pair(ordinary) \
  call=resolve(" ++ r ++ ",process)")) ==
  ["err=StaleReference", "err=StaleReference", "err=WrongPool", "err=StaleReference",
    "err=StaleReference", "err=WrongPool", "err=StaleReference"]

end Krepi.SpecTests.Objects.Replay
