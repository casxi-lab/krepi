module

public import Krepi.SpecTests.Capabilities.Builder
public meta import Krepi.SpecTests.Capabilities.Builder

/-!
# Replay of the capabilities vectors

`replay` answers one line of
`verification/vectors/objects-capabilities/capabilities.vectors` through the
specification: it reads the input in the vector notation of the component's
`specification.md`, builds the fixture that it declares, runs the calls that
it names and writes the output of the last call in the notation of the
contract's `Legacy test vectors` section, in its canonical form, so that
`cargo xtask formal vectors` compares it with the expected output as text.
The expected outputs are the literals of the vector file; nothing here
computes them.

An input is fields separated by single spaces:

- `table=` the fields of the capacity record that the case sets,
  `<name>=<value>` joined by `,` with the names of the objects contract's
  field table: the fixture of that record
  (`Krepi.SpecTests.Capabilities.Builder`), the root's pair and the processes
  A, B, C and D in process and thread slots 0 to 3;
- `do=` the earlier calls of the test, `-` for none, joined by `;`, run in
  order before the call, their outputs dropped;
- `call=` the call of the case.

A call is `<name>(<arguments>)`, the arguments joined by `,`. A process is
`A`, `B`, `C` or `D`, or a reference; a reference is
`<pool>:<slot>:<generation>`, with the pool numbers 1 to 6 of the process,
thread, endpoint, notification, device-directory and device-grant pools, so
that T, the thread of C, is `2:2:1`; a handle is `<slot>@<generation>`; a
rights mask is `all`, every right of the kind, a decimal value, or names of
rights joined by `+`, such as `send+grant`; kinds are `process`, `thread`,
`endpoint`, `reply`, `notification`, `device_directory`, `device_grant` and
`vm_region`, and modes `copy` and `move`. The entries:

- `install(X,<slot>,<reference>,<kind>,<rights>)`, with `,<record>` for a
  reply; `derive(X,<handle>,<rights>,<slot>)`, with `,<badge>` for a badge;
  `copy(X,<handle>,<slot>)`; `close(X,<handle>)`;
  `lookup(X,<handle>,<kind>,<rights>)`; `count(<reference>)`;
- `reserve(X,<handle>,<rights>,<mode>,Y,<slot>)`; `commit(Y,<reservation>)`
  and `abort(Y,<reservation>)`, the reservation named by its slot and
  generation in the table of Y, `<slot>@<generation>`;
  `send(X,<handle>,<rights>,Y,<slot>)` and `move(...)`, a reservation of a
  copy or a move and its commit;
- `revoke(X,<handle>)`, the calls of `revoke` until one reports completion;
  `teardown_step(X,<next>)`, one step; `teardown(X)`, the steps from
  progress 0 to completion.

The reads of a test: `usage(X)`, the usage of capability slots of X;
`slot(X,<slot>)`, the state and generation of a slot of the table of X as
X sees it; `object(<pool>,<slot>)`, the state, generation and count of a
slot of the object table; and `validate(<fields>)`, `validate_capacities`
of a record of those fields, the others those of the notation. The writes of
a test: `create(X,endpoint)` and `create(X,notification)`; `release(<reference>)`;
`release_pair(<process>,<thread>)`; `pair()`; and
`set_generation(X,<slot>,<generation>)`.

The output of a call is `ok`, followed by its fields, or `err=<error>`, with
the name of the error: `install`, `derive` and `copy` give
`handle=<handle>`; `reserve` gives `reservation=<slot>@<generation>`;
`commit`, `send` and `move` give `received=<handle>`; `lookup` gives
`object=<reference> badge=<n>`; `count` gives `count=<n>`; `revoke` and
`teardown` give `ok` once complete; `teardown_step` gives `next=<n>` or
`complete`; `usage` gives `usage=<n>`; `slot` gives `state=<state>
generation=<n>`, the states `empty`, `usable`, `reserved_copy`,
`reserved_move` and `retired`; `object` gives `state=<state>
generation=<n> count=<n>`, the states `free`, `allocated` and `retired`;
`create` gives `object=<reference>` and `pair` gives `process=<reference>
thread=<reference>`; the others give `ok` alone. `abort` gives `aborted` or
`gone`, without `ok`. A call followed by `.` and the name of a field of its
output gives that field alone, `<field>=<value>`. An input whose fixture
cannot be built, or that names an unknown call, process, kind, mode, pool or
field, gives `malformed`.

The `#guard`s below run one case of each replayed vector of the file, its
input and output literals of the file. The whole file is replayed by the
driver of `cargo xtask formal vectors`.
-/

@[expose] public section

namespace Krepi.SpecTests.Capabilities.Replay

open Krepi.Spec.Objects Krepi.Spec.Capabilities Krepi.SpecTests.Capabilities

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

/-- The value of the field `key` of an input. -/
def field (input : String) (key : String) : Option String :=
  (((splitOnChar ' ' input).filterMap keyValue).find? (·.1 == key)).map (·.2)

/-- A number below $2^{\mathrm{bits}}$ written in decimal digits. -/
def numberBelow (bits : Nat) (s : String) : Option Nat := do
  let n ← match s.toList with
    | [] => none
    | ds => ds.foldlM (fun a c =>
      if c.isDigit then some (a * 10 + (c.toNat - '0'.toNat)) else none) 0
  if n < 2 ^ bits then some n else none

/-- A 64-bit value in decimal. -/
def u64 (s : String) : Option UInt64 := (numberBelow 64 s).map UInt64.ofNat

/-- A reference `<pool>:<slot>:<generation>`. -/
def reference (s : String) : Option ObjectRef :=
  match splitOnChar ':' s with
  | [p, i, g] => do pure ⟨← u64 p, UInt32.ofNat (← numberBelow 32 i), ← u64 g⟩
  | _ => none

/-- A process: A to D, or a reference. -/
def process (s : String) : Option ObjectRef :=
  match s with
  | "A" => some (procRef 0)
  | "B" => some (procRef 1)
  | "C" => some (procRef 2)
  | "D" => some (procRef 3)
  | _ => reference s

/-- A slot and a generation `<slot>@<generation>`. -/
def slotAt (s : String) : Option (Nat × Nat) :=
  match splitOnChar '@' s with
  | [i, g] => do pure (← numberBelow 16 i, ← numberBelow 48 g)
  | _ => none

/-- A handle `<slot>@<generation>`. -/
def handle (s : String) : Option UInt64 := (slotAt s).map fun (i, g) => Handle.make i g

/-- A kind by its name. -/
def kind (s : String) : Option Kind :=
  match s with
  | "process" => some .process
  | "thread" => some .thread
  | "endpoint" => some .endpoint
  | "reply" => some .reply
  | "notification" => some .notification
  | "device_directory" => some .deviceDirectory
  | "device_grant" => some .deviceGrant
  | "vm_region" => some .vmRegion
  | _ => none

/-- A right by its name. -/
def right (s : String) : Option Nat :=
  match s with
  | "observe" | "send" | "reply" | "signal" | "map" => some OBSERVE
  | "control" | "receive" | "wait" | "issue" | "interrupt" => some CONTROL
  | "grant" => some GRANT
  | "revoke" => some REVOKE
  | "create" => some CREATE
  | _ => none

/-- A rights mask for an entry of the kind `k`: `all`, a decimal value or
names joined by `+`. -/
def rights (k : Kind) (s : String) : Option UInt64 :=
  if s == "all" then some (UInt64.ofNat (kindRights k))
  else match u64 s with
    | some v => some v
    | none => (splitOnChar '+' s).foldlM (fun m n => (right n).map (UInt64.ofNat · ||| m)) 0

/-- A call `<name>(<arguments>)` with an optional `.<field>` after it. -/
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

/-! ## Writing the output -/

/-- A reference in the vector notation. -/
def showRef (r : ObjectRef) : String := s!"{r.pool}:{r.slot}:{r.generation}"

/-- A handle in the vector notation. -/
def showHandle (h : UInt64) : String := s!"{Handle.slot h}@{Handle.generation h}"

/-- The name of the state of an entry. -/
def showState : EntryState → String
  | .empty => "empty"
  | .usable => "usable"
  | .reservedCopy => "reserved_copy"
  | .reservedMove => "reserved_move"
  | .retired => "retired"

/-- The name of the state of a slot of the object table. -/
def showSlot : SlotState → String
  | .free => "free"
  | .allocated _ => "allocated"
  | .retired => "retired"

/-- The output of a call of a write entry: the state after it, or the state
before it with the error. -/
def outWith (s : State) (r : Except CapabilityError (State × α)) (fmt : α → String) :
    State × String :=
  match r with
  | .ok (s', v) => (s', fmt v)
  | .error e => (s, "err=" ++ e.name)

/-- The output of a read entry. -/
def outRead (s : State) (r : Except CapabilityError α) (fmt : α → String) : State × String :=
  match r with
  | .ok v => (s, fmt v)
  | .error e => (s, "err=" ++ e.name)

/-- The output of an entry that gives a handle of a new capability. -/
def handleOut (h : UInt64) : String := "ok handle=" ++ showHandle h

/-- The output of an entry that gives the receiver's handle. -/
def receivedOut (h : UInt64) : String := "ok received=" ++ showHandle h

/-! ## Running the calls -/

/-- The rights of an argument for the entry of the source of handle `h` of `x`:
its kind as `x` sees it. -/
def sourceRights (s : State) (x : ObjectRef) (h : UInt64) (a : String) : Option UInt64 :=
  rights (s.view x (Handle.slot h)).kind a

/-- A call of an entry or of a test on the state: the state after it and its
output, or none for a malformed call. -/
def run (s : State) (name : String) (args : List String) : Option (State × String) :=
  match name, args with
  | "install", x :: sl :: r :: k :: rt :: rest => do
    let k ← kind k
    let rc ← match rest with
      | [] => some 0
      | [rc] => u64 rc
      | _ => none
    let x ← process x
    pure (outWith s (s.install x (← u64 sl) k (← reference r) (← rights k rt) rc) handleOut)
  | "derive", x :: h :: rt :: sl :: rest => do
    let x ← process x
    let h ← handle h
    let b ← match rest with
      | [] => some 0
      | [b] => u64 b
      | _ => none
    pure (outWith s (s.derive x h (← sourceRights s x h rt) (← u64 sl) b) handleOut)
  | "copy", [x, h, sl] => do
    pure (outWith s (s.copy (← process x) (← handle h) (← u64 sl)) handleOut)
  | "close", [x, h] => do
    pure (outWith s ((s.close (← process x) (← handle h)).map ((·, ()))) fun _ => "ok")
  | "revoke", [x, h] => do
    let x ← process x
    let h ← handle h
    pure (outWith s (revokeAll s x h (fuel s)) fun
      | .complete => "ok"
      | .again => "again")
  | "reserve", [x, h, rt, m, y, sl] => do
    let x ← process x
    let h ← handle h
    let m ← match m with
      | "copy" => some TransferMode.copy
      | "move" => some .move
      | _ => none
    pure (outWith s (s.reserve x h (← sourceRights s x h rt) m (← process y) (← u64 sl))
      fun r => s!"ok reservation={r.slot}@{r.generation}")
  | "commit", [y, r] => do
    let (i, g) ← slotAt r
    pure (outWith s (s.commit (refAt (← process y) i (UInt64.ofNat g))) receivedOut)
  | "abort", [y, r] => do
    let (i, g) ← slotAt r
    pure (outWith s (s.abort (refAt (← process y) i (UInt64.ofNat g))) fun
      | .aborted => "aborted"
      | .gone => "gone")
  | "send", [x, h, rt, y, sl] => do
    let x ← process x
    let h ← handle h
    pure (outWith s (send s x h (← sourceRights s x h rt) .copy (← process y) (← u64 sl))
      receivedOut)
  | "move", [x, h, rt, y, sl] => do
    let x ← process x
    let h ← handle h
    pure (outWith s (send s x h (← sourceRights s x h rt) .move (← process y) (← u64 sl))
      receivedOut)
  | "teardown_step", [x, n] => do
    pure (outWith s (s.teardownStep (← process x) (← u64 n)) fun
      | .next m => s!"ok next={m}"
      | .complete => "ok complete")
  | "teardown", [x] => do
    pure (outWith s (teardownAll s (← process x)) fun
      | .complete => "ok"
      | .next _ => "again")
  | "lookup", [x, h, k, rt] => do
    let k ← kind k
    pure (outRead s (s.lookup (← process x) (← handle h) k (UInt8.ofNat (← rights k rt).toNat))
      fun f => s!"ok object={showRef f.object} badge={f.badge}")
  | "count", [r] => do pure (outRead s (s.count (← reference r)) fun n => s!"ok count={n}")
  | "usage", [x] => do
    let n ← usage s (← process x)
    pure (s, s!"ok usage={n}")
  | "slot", [x, i] => do
    let e := s.view (← process x) (← numberBelow 16 i)
    pure (s, s!"ok state={showState e.state} generation={e.generation}")
  | "object", [p, i] => do
    let q ← (kind p).bind Kind.pool?
    let i ← numberBelow 32 i
    let sl ← s.objects.slot? q i
    pure (s, s!"ok state={showSlot sl.state} generation={sl.generation} count={s.countAt q i}")
  | "validate", fs => do
    let r ← fs.foldlM (fun r f => do
      let (n, v) ← keyValue f
      withField r n (UInt32.ofNat (← numberBelow 32 v))) DEFAULT
    pure (s, match validate r with
      | .ok _ => "ok"
      | .error e => "err=" ++ e.name)
  | "create", [x, k] => do
    let k ← match k with
      | "endpoint" => some SimpleKind.endpoint
      | "notification" => some .notification
      | _ => none
    let (s', r) ← create s (← process x) k
    pure (s', s!"ok object={showRef r}")
  | "release", [r] => do pure (← releaseObject s (← reference r), "ok")
  | "release_pair", [p, t] => do
    pure (← releaseObject (← releaseObject s (← reference p)) (← reference t), "ok")
  | "pair", [] => do
    let (s', p, t) ← pair s .ordinary
    pure (s', s!"ok process={showRef p} thread={showRef t}")
  | "set_generation", [x, i, g] => do
    let g := UInt64.ofNat (← numberBelow 48 g)
    pure (setGeneration s (← process x) (← numberBelow 16 i) g, "ok")
  | _, _ => none

/-- A call with the field that it selects. -/
def runCall (s : State) (call : String) : Option (State × String) := do
  let (name, args, sel) ← parseCall call
  let (s', out) ← run s name args
  match sel with
  | none => pure (s', out)
  | some f => pure (s', ← (splitOnChar ' ' out).find? (·.startsWith (f ++ "=")))

/-- The output of a case, or none for a malformed input. -/
def runCase (input : String) : Option String := do
  let t ← field input "table"
  let r ← if t == "-" then some DEFAULT else
    (splitOnChar ',' t).foldlM (fun r f => do
      let (n, v) ← keyValue f
      withField r n (UInt32.ofNat (← numberBelow 32 v))) DEFAULT
  let s ← fixture r
  let before ← field input "do"
  let calls := if before == "-" then [] else splitOnChar ';' before
  let s ← calls.foldlM (fun s c => (runCall s c).map (·.1)) s
  pure (← runCall s (← field input "call")).2

/-- The output of a line of the vector file for its input. -/
def replay (input : String) : String := (runCase input).getD "malformed"

/-! ## Representative cases -/

-- `caps-admission-1.7`: the creation right, which a thread capability never holds.
#guard replay "table=processes=8,threads=16,endpoints=2,capability_slots=8,\
  reserved_processes=1,reserved_threads=1 do=validate(processes=0);\
  validate(capability_slots=0);install(A,0,2:2:1,thread,all);derive(A,0@1,0,1);\
  derive(A,0@1,32,1);derive(A,0@1,18446744073709551615,1) call=derive(A,0@1,16,1)" ==
  "err=PermissionDenied"

-- `caps-admission-2.3`: the handle value $2^{64} - 1$ is out of range.
#guard replay "table=processes=8,threads=16,endpoints=2,capability_slots=8,\
  reserved_processes=1,reserved_threads=1 do=install(A,0,2:2:1,thread,all);\
  lookup(A,0@0,thread,observe) call=lookup(A,65535@281474976710655,thread,observe)" ==
  "err=InvalidHandle"

-- `caps-admission-3.3`: a lookup for CONTROL gives the reference alone.
#guard replay "table=processes=8,threads=16,endpoints=2,capability_slots=8,\
  reserved_processes=1,reserved_threads=1 do=install(A,0,2:2:1,thread,all);\
  lookup(A,0@1,thread,observe) call=lookup(A,0@1,thread,control)" == "ok object=2:2:1 badge=0"

-- `caps-admission-4.5`: a revocation from a capability without REVOKE.
#guard replay "table=processes=8,threads=16,endpoints=2,capability_slots=8,\
  reserved_processes=1,reserved_threads=1 do=install(A,0,2:2:1,thread,all);\
  derive(A,0@1,observe,1);derive(A,1@1,observe,2);derive(A,1@1,all,2) call=revoke(A,1@1)" ==
  "err=PermissionDenied"

-- `caps-admission-5.4`: a send into the one slot of B's table.
#guard replay "table=processes=8,threads=16,endpoints=2,capability_slots=1,\
  reserved_processes=1,reserved_threads=1 do=install(A,0,2:2:1,thread,all);derive(A,0@1,all,0);\
  derive(A,0@1,all,1) call=send(A,0@1,observe,B,0)" == "ok received=0@1"

-- `caps-admission-6.6`: an installation into the slot that a close freed.
#guard replay "table=processes=8,threads=16,endpoints=2,capability_slots=2,\
  reserved_processes=1,reserved_threads=1 do=install(A,0,2:2:1,thread,all);\
  send(A,0@1,observe,B,0);close(A,0@1);usage(A);count(2:2:1) call=install(A,0,2:2:1,thread,\
  all)" == "ok handle=0@2"

-- `caps-admission-7.4`: an installation into the slot that its close retired.
#guard replay "table=processes=8,threads=16,endpoints=2,capability_slots=8,\
  reserved_processes=1,reserved_threads=1 do=set_generation(A,0,281474976710655);\
  install(A,0,2:2:1,thread,all);close(A,0@281474976710655);slot(A,0) \
  call=install(A,0,2:2:1,thread,all)" == "err=GenerationExhausted"

-- `caps-admission-8.1`: an installation of a released thread.
#guard replay "table=processes=8,threads=16,endpoints=2,capability_slots=8,\
  reserved_processes=1,reserved_threads=1 do=release(2:2:1) call=install(A,0,2:2:1,thread,all)" ==
  "err=StaleReference"

-- `caps-endpoint-admission-1.13`: one step of the teardown releases E at its last capability.
#guard replay "table=processes=8,threads=16,endpoints=2,capability_slots=8,\
  reserved_processes=1,reserved_threads=1 do=create(C,endpoint);install(A,0,3:0:1,endpoint,\
  all);derive(A,0@1,send,1,71);install(A,2,2:2:1,thread,all);lookup(A,1@1,thread,observe);\
  lookup(A,2@1,endpoint,send);lookup(A,1@1,endpoint,send);lookup(A,1@1,endpoint,receive);\
  lookup(B,1@1,endpoint,send);count(3:0:1);count(2:2:1);teardown_step(A,0);\
  count(2:2:1) call=object(endpoint,0)" == "ok state=free generation=2 count=0"

-- `caps-endpoint-admission-2.5`: the badge $2^{64} - 1$ kept by a send.
#guard replay "table=processes=8,threads=16,endpoints=2,capability_slots=8,\
  reserved_processes=1,reserved_threads=1 do=create(C,endpoint);install(A,0,3:0:1,endpoint,\
  all);derive(A,0@1,all,1,18446744073709551615);send(A,1@1,send,B,0);\
  derive(A,1@1,receive,2) call=lookup(B,0@1,endpoint,send)" ==
  "ok object=3:0:1 badge=18446744073709551615"

-- `caps-endpoint-admission-3.1`: an installation of a released endpoint.
#guard replay "table=processes=8,threads=16,endpoints=2,capability_slots=8,\
  reserved_processes=1,reserved_threads=1 do=create(C,endpoint);release(3:0:1) \
  call=install(A,0,3:0:1,endpoint,all)" == "err=StaleReference"

-- `caps-endpoint-admission-4.6`: a lookup after a new endpoint took the slot of E.
#guard replay "table=processes=8,threads=16,endpoints=2,capability_slots=8,\
  reserved_processes=1,reserved_threads=1 do=create(C,endpoint);install(A,0,3:0:1,endpoint,\
  all);lookup(A,0@1,endpoint,receive);close(A,0@1);object(endpoint,0);\
  create(C,endpoint) call=lookup(A,0@1,endpoint,receive)" == "err=NoCapability"

-- `caps-endpoint-admission-5.1`: an installation at the generation $2^{48} - 1$.
#guard replay "table=processes=8,threads=16,endpoints=2,capability_slots=8,\
  reserved_processes=1,reserved_threads=1 do=create(C,endpoint);set_generation(A,0,\
  281474976710655) call=install(A,0,3:0:1,endpoint,all)" == "ok handle=0@281474976710655"

-- `caps-endpoint-lifetime-1.9`: the revocation removed the capability below the closed one.
#guard replay "table=processes=8,threads=16,endpoints=2,capability_slots=8,\
  reserved_processes=1,reserved_threads=1 do=create(C,endpoint);install(A,0,3:0:1,endpoint,\
  all);derive(A,0@1,all,1,41);send(A,1@1,all,B,0);send(B,0@1,send,A,2);close(B,0@1);\
  count(3:0:1);lookup(A,2@1,endpoint,send);revoke(A,1@1) call=lookup(A,2@1,endpoint,send)" ==
  "err=NoCapability"

-- `caps-endpoint-lifetime-2.3`: a lookup with the badge 12.
#guard replay "table=processes=8,threads=16,endpoints=2,capability_slots=8,\
  reserved_processes=1,reserved_threads=1 do=create(C,endpoint);install(A,0,3:0:1,endpoint,\
  all);derive(A,0@1,all,1,12) call=lookup(A,1@1,endpoint,send)" == "ok object=3:0:1 badge=12"

-- `caps-endpoint-lifetime-3.5`: E released by the teardown.
#guard replay "table=processes=8,threads=16,endpoints=2,capability_slots=8,\
  reserved_processes=1,reserved_threads=1 do=create(C,endpoint);install(A,0,2:1:1,thread,all);\
  install(A,1,3:0:1,endpoint,all);teardown_step(A,0);count(2:1:1) call=object(endpoint,0)" ==
  "ok state=free generation=2 count=0"

-- `caps-endpoint-lifetime-4.6`: the teardown releases E across three badges.
#guard replay "table=processes=8,threads=16,endpoints=2,capability_slots=8,\
  reserved_processes=1,reserved_threads=1 do=create(C,endpoint);install(A,0,3:0:1,endpoint,\
  all);derive(A,0@1,all,1,1);derive(A,0@1,all,2,2);count(3:0:1);teardown_step(A,0) \
  call=object(endpoint,0)" == "ok state=free generation=2 count=0"

-- `caps-endpoint-lifetime-5.7`: the new process of A's slot finds its table empty.
#guard replay "table=processes=8,threads=16,endpoints=2,capability_slots=8,\
  reserved_processes=1,reserved_threads=1 do=create(C,endpoint);install(A,0,3:0:1,endpoint,\
  all);derive(A,0@1,all,1,20);send(A,1@1,send,B,0);teardown(A);count(3:0:1);\
  release_pair(1:0:1,2:0:1);pair() call=lookup(1:0:2,1@1,endpoint,send)" == "err=NoCapability"

-- `caps-lifetime-1.12`: a revocation without children completes at once.
#guard replay "table=processes=8,threads=16,endpoints=2,capability_slots=8,\
  reserved_processes=1,reserved_threads=1 do=install(A,0,2:2:1,thread,all);send(A,0@1,all,B,0);\
  send(B,0@1,observe,A,1);close(B,0@1);lookup(A,1@1,thread,observe);\
  lookup(B,0@1,thread,observe);count(2:2:1);revoke(A,0@1);lookup(A,1@1,thread,observe);\
  lookup(A,0@1,thread,observe);count(2:2:1) call=revoke(A,0@1)" == "ok"

-- `caps-lifetime-2.5`: a lookup after the slot of T was taken again.
#guard replay "table=processes=8,threads=16,endpoints=2,capability_slots=8,\
  reserved_processes=1,reserved_threads=1 do=install(A,0,2:2:1,thread,all);\
  lookup(A,0@1,thread,observe);close(A,0@1);release_pair(1:2:1,2:2:1);\
  pair() call=lookup(A,0@1,thread,observe)" == "err=NoCapability"

-- `caps-lifetime-3.2`: the teardown of a table.
#guard replay "table=processes=8,threads=16,endpoints=2,capability_slots=8,\
  reserved_processes=1,reserved_threads=1 do=install(A,0,2:2:1,thread,all) call=teardown(A)" == "ok"

-- `caps-lifetime-4.5`: B's capability outlives the teardown of A's table.
#guard replay "table=processes=8,threads=16,endpoints=2,capability_slots=8,\
  reserved_processes=1,reserved_threads=1 do=install(A,0,2:2:1,thread,all);\
  send(A,0@1,observe,B,0);teardown(A);lookup(A,0@1,thread,observe) \
  call=lookup(B,0@1,thread,observe)" == "ok object=2:2:1 badge=0"

-- `caps-lifetime-5.4`: the handle of a deleted capability, its slot filled again.
#guard replay "table=processes=8,threads=16,endpoints=2,capability_slots=8,\
  reserved_processes=1,reserved_threads=1 do=install(A,0,2:2:1,thread,all);close(A,0@1);\
  install(A,0,2:2:1,thread,all) call=lookup(A,0@1,thread,observe)" == "err=StaleHandle"

-- `caps-lifetime-6.12`: the end of the chain of twelve after the teardown of A's table.
#guard replay "table=processes=8,threads=16,endpoints=2,capability_slots=8,\
  reserved_processes=1,reserved_threads=1 do=install(A,0,2:2:1,thread,all);send(A,0@1,all,B,0);\
  send(B,0@1,all,A,1);send(A,1@1,all,B,1);send(B,1@1,all,A,2);send(A,2@1,all,B,2);\
  send(B,2@1,all,A,3);send(A,3@1,all,B,3);send(B,3@1,all,A,4);send(A,4@1,all,B,4);\
  send(B,4@1,all,A,5);send(A,5@1,all,B,5);teardown(A) call=lookup(B,5@1,thread,observe)" ==
  "ok object=2:2:1 badge=0"

-- `caps-lifetime-7.7`: the revocation of B's capability leaves C's.
#guard replay "table=processes=8,threads=16,endpoints=2,capability_slots=8,\
  reserved_processes=1,reserved_threads=1 do=install(A,0,2:2:1,thread,all);send(A,0@1,all,B,0);\
  send(A,0@1,all,C,0);derive(B,0@1,observe,1);revoke(B,0@1);lookup(B,1@1,thread,observe) \
  call=lookup(C,0@1,thread,observe)" == "ok object=2:2:1 badge=0"

-- `caps-lifetime-8.3`: one step of the teardown deletes both capabilities.
#guard replay "table=processes=8,threads=16,endpoints=2,capability_slots=8,\
  reserved_processes=1,reserved_threads=1 do=install(A,0,2:1:1,thread,all);\
  install(A,1,2:2:1,thread,all) call=teardown_step(A,0)" == "ok next=4"

-- `caps-lifetime-9.4`: B's capability outlives the teardown of A's table.
#guard replay "table=processes=8,threads=16,endpoints=2,capability_slots=1,\
  reserved_processes=1,reserved_threads=1 do=install(A,0,2:2:1,thread,all);send(A,0@1,all,B,0);\
  teardown(A) call=lookup(B,0@1,thread,observe)" == "ok object=2:2:1 badge=0"

-- `caps-quota-1.5`: a reserved entry is not reached by a lookup.
#guard replay "table=processes=8,threads=16,capability_slots=1,reserved_processes=1,\
  reserved_threads=1 do=install(A,0,2:0:1,thread,all);reserve(A,0@1,observe,copy,B,0);usage(B);\
  count(2:0:1) call=lookup(B,0@1,thread,observe)" == "err=NoCapability"

-- `caps-quota-2.9`: the abort of a committed move.
#guard replay "table=processes=8,threads=16,capability_slots=1,reserved_processes=1,\
  reserved_threads=1 do=install(A,0,2:0:1,thread,all);reserve(A,0@1,observe,move,B,0);\
  lookup(A,0@1,thread,observe);install(A,0,2:0:1,thread,all);usage(A);commit(B,0@1);usage(A);\
  install(A,0,2:0:1,thread,observe) call=abort(B,0@1)" == "gone"

-- `caps-quota-3.8`: the commit of a revoked reservation.
#guard replay "table=processes=8,threads=16,capability_slots=1,reserved_processes=1,\
  reserved_threads=1 do=install(A,0,2:0:1,thread,all);reserve(A,0@1,observe,copy,B,0);\
  revoke(A,0@1);slot(B,0);usage(B);install(B,0,2:0:1,thread,observe);\
  abort(B,0@1) call=commit(B,0@1)" == "err=TransferGone"

-- `caps-quota-4.4`: the commit of a move whose source was torn down.
#guard replay "table=processes=8,threads=16,capability_slots=1,reserved_processes=1,\
  reserved_threads=1 do=install(A,0,2:0:1,thread,all);reserve(A,0@1,observe,move,B,0);\
  teardown(A) call=commit(B,0@1)" == "err=TransferGone"

-- `caps-transfer-1.10`: a second commit.
#guard replay "table=processes=8,threads=16,capability_slots=6,reserved_processes=1,\
  reserved_threads=1 do=install(A,0,2:2:1,thread,all);count(2:2:1);\
  reserve(A,0@1,observe,copy,B,0);count(2:2:1);lookup(B,0@1,thread,observe);\
  lookup(A,0@1,thread,control);commit(B,0@1);lookup(B,0@1,thread,observe);\
  lookup(B,0@1,thread,control) call=commit(B,0@1)" == "err=TransferGone"

-- `caps-transfer-2.4`: the close of the source of a pending move.
#guard replay "table=processes=8,threads=16,capability_slots=6,reserved_processes=1,\
  reserved_threads=1 do=install(A,0,2:2:1,thread,all);reserve(A,0@1,observe,move,B,0);\
  lookup(A,0@1,thread,observe) call=close(A,0@1)" == "err=TransferPending"

-- `caps-transfer-3.5`: the source of a committed move is deleted.
#guard replay "table=processes=8,threads=16,capability_slots=6,reserved_processes=1,\
  reserved_threads=1 do=install(A,0,2:2:1,thread,all);reserve(A,0@1,observe,move,B,0);\
  commit(B,0@1);usage(A) call=lookup(A,0@1,thread,observe)" == "err=NoCapability"

-- `caps-transfer-4.6`: the revocation removed the source of the move.
#guard replay "table=processes=8,threads=16,capability_slots=6,reserved_processes=1,\
  reserved_threads=1 do=install(C,0,2:2:1,thread,all);send(C,0@1,all,A,0);\
  reserve(A,0@1,observe,move,B,0);revoke(C,0@1);slot(B,0) call=slot(A,0)" ==
  "ok state=empty generation=2"

-- `caps-transfer-5.10`: a reservation into a full table.
#guard replay "table=processes=8,threads=16,capability_slots=6,reserved_processes=1,\
  reserved_threads=1 do=install(A,0,2:2:1,thread,observe);reserve(A,0@1,observe,copy,B,0);\
  install(A,1,2:2:1,thread,all);install(B,0,2:2:1,thread,observe);install(B,1,2:2:1,thread,\
  observe);install(B,2,2:2:1,thread,observe);install(B,3,2:2:1,thread,observe);\
  install(B,4,2:2:1,thread,observe);install(B,5,2:2:1,thread,observe) \
  call=reserve(A,1@1,observe,move,B,0)" == "err=SlotOccupied"

-- `caps-transfer-6.12`: the abort after the teardown of the receiver's table.
#guard replay "table=processes=8,threads=16,capability_slots=6,reserved_processes=1,\
  reserved_threads=1 do=install(A,0,2:2:1,thread,all);reserve(A,0@1,observe,move,B,0);\
  teardown(B);commit(B,0@1) call=abort(B,0@1)" == "gone"

-- `caps-transfer-7.19`: a derivation into the slot that five closes left at generation 6.
#guard replay "table=processes=8,threads=16,capability_slots=6,reserved_processes=1,\
  reserved_threads=1 do=install(A,0,2:2:1,thread,all);derive(A,0@1,all,1);\
  send(A,1@1,observe,B,0);close(A,1@1);derive(A,0@1,all,1);send(A,1@2,observe,B,1);\
  close(A,1@2);derive(A,0@1,all,1);send(A,1@3,observe,B,2);close(A,1@3);derive(A,0@1,all,1);\
  send(A,1@4,observe,B,3);close(A,1@4);derive(A,0@1,all,1);send(A,1@5,observe,B,4);\
  close(A,1@5);slot(A,1);usage(A) call=derive(A,0@1,all,1)" == "ok handle=1@6"

-- `objects-7.5`: a widening of a capability with OBSERVE alone.
#guard replay "table=processes=8,threads=16,endpoints=2,capability_slots=8,\
  reserved_processes=1,reserved_threads=1 do=install(A,0,1:1:1,process,observe);\
  install(A,1,2:1:1,thread,observe);lookup(A,0@1,process,observe);lookup(A,1@1,thread,observe) \
  call=derive(A,0@1,all,2)" == "err=PermissionDenied"

end Krepi.SpecTests.Capabilities.Replay
