module

public import Krepi.Spec.Ipc.Call
public import Krepi.Spec.Ipc.Receive
public import Krepi.Spec.Ipc.Settle
public import Krepi.Spec.Waits.State
public import Krepi.SpecTests.Creation.Builder
public import Krepi.SpecTests.Lifecycle.Builder
public meta import Krepi.Spec.Ipc.Call
public meta import Krepi.Spec.Ipc.Receive
public meta import Krepi.Spec.Ipc.Settle
public meta import Krepi.Spec.Waits.State
public meta import Krepi.SpecTests.Creation.Builder
public meta import Krepi.SpecTests.Lifecycle.Builder

/-!
# Creation: the replay of the vectors

`replay` runs one line of
`verification/vectors/objects-capabilities/creation.vectors` through the
specification of the `creation` component and gives its output in the
notation of `docs/domains/objects-capabilities/creation/contract.md`,
Notation, with the forms of the vector notation of `specification.md` beside
it. The driver of the vectors calls it with the input field of each line and
compares its output with the expected one, so an output is written in the
canonical form of the file.

An input is `fixture=<fixture> do=<steps> call=<step>`: the fixture `child`,
that of the contract, or `start`, the state before the boot; the earlier
steps of the test joined by `;`, or `-`, run in order, their outputs dropped;
and the step of the case. A step is `<name>(<arguments>)`:

- the entries of this component, by the process R and its thread at the time
  1000: `create_endpoint`, `create_notification`, `spawn_begin`,
  `spawn_segment`, `spawn_commit` and `boot_root`, the last two with their
  calls of `acknowledge` up to the result;
- the entries of the capabilities component by R: `derive`, `close` and
  `lookup`; and those of the IPC component, `call`, by the thread of R, with
  the words 0, no deadline and `served` from the state of the process of the
  bound thread, and `drain`, the steps of `drain_step` until `drained`;
- the entries of the lifecycle component by R: `kill(<handle>)`, with its
  calls and those of `acknowledge` up to the result, and `reap(<handle>)`;
- what a test writes: `leave_alive`, `set_generations` and `set_free`;
- the reads: `object`, `endpoint`, `notification`, `slot`, `count`, `usage`,
  `counts`, `context` and `unchanged`.

The state of this component holds the bound thread of an endpoint and no
other field of an endpoint or of a notification. The state of the IPC
component that `call`, `drain` and `endpoint` read is built from it by
`init_endpoint` for each endpoint that has a bound thread; where that refuses
a bound thread, one whose slot has a new thread since, it is that of the state
of the lifecycle component. The word and the
queues that `notification` reads are those of a new notification, the value
`cleared` of the specification of the waits component, whatever the slot held
before; no vector of the file makes a step after which they would hold
anything else.

The two entries of the lifecycle component run on the state of that component
that `Lifecycle.compose` builds from this one, and `Lifecycle.project` takes
the fields of this one back. What they step from and to is checked as in the
tests of that component (`Machine.sound`), and `unsound` is the output of a
step for which that fails.

`unchanged()` compares the state with that before the last of the earlier
steps, and `unchanged(<thread>)` the slot of a thread with that of the
fixture. An input of another form, one that names an unknown fixture, step,
reference, handle, kind or right, a read of a slot that is beyond its pool or
table or, for `endpoint`, `notification` and `context`, that holds none, and
`leave_alive`, `context` or `unchanged` of a reference that is not that of a live
object of its kind, at its generation, give `malformed`; `count` takes every
reference, and `drain` every one of the pool of the endpoints, and each gives the
error of its function; a refused step leaves the state before it.

The `#guard`s below run one case of each vector of the file, its input and
output literals of the file, check the largest write set of a commit, and that
inputs of another form are `malformed`. The whole file is replayed by the driver
of the vectors.
-/

@[expose] public section

namespace Krepi.SpecTests.Creation.Replay

open Krepi.Spec
open Krepi.Spec.Objects (ObjectRef Kind Pool Item)
open Krepi.Spec.Creation
open Krepi.SpecTests.Creation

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

/-- The values of the fields `fixture`, `do` and `call` of an input, which has these three
alone, in this order. -/
def fields (input : String) : Option (String × String × String) :=
  match (splitOnChar ' ' input).map keyValue with
  | [some ("fixture", f), some ("do", d), some ("call", c)] => some (f, d, c)
  | _ => none

/-- The value of a digit, decimal or lowercase hexadecimal. -/
def digit (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else none

/-- The number that the digits `ds` write in the base `base`. -/
def digits (base : Nat) (ds : List Char) : Option Nat :=
  if ds.isEmpty then none
  else ds.foldlM (fun a c => do
    let d ← digit c
    if d < base then some (a * base + d) else none) 0

/-- A number below $2^{\mathrm{bits}}$, in decimal, or in hexadecimal after
`0x`. -/
def numberBelow (bits : Nat) (s : String) : Option Nat := do
  let n ← match s.toList with
    | '0' :: 'x' :: ds => digits 16 ds
    | ds => digits 10 ds
  if n < 2 ^ bits then some n else none

/-- A 64-bit value. -/
def u64 (s : String) : Option UInt64 := (numberBelow 64 s).map UInt64.ofNat

/-- A handle `<slot>@<generation>`: the slot in the bits 0 to 15 and the
generation above them. -/
def handle (s : String) : Option UInt64 :=
  match splitOnChar '@' s with
  | [i, g] => do
    pure (UInt64.ofNat ((← numberBelow 48 g) * 65536 + (← numberBelow 16 i)))
  | _ => none

/-- The names of the references: R and P, the thread S, E and N. -/
def NAMES : List (String × ObjectRef) := [("R", R), ("P", P), ("S", S), ("E", E), ("N", N)]

/-- A reference, by its name or `<pool>:<slot>:<generation>`. -/
def reference (s : String) : Option ObjectRef :=
  match NAMES.find? (·.1 == s), splitOnChar ':' s with
  | some (_, r), _ => some r
  | none, [p, i, g] => do pure ⟨← u64 p, UInt32.ofNat (← numberBelow 32 i), ← u64 g⟩
  | none, _ => none

/-- A reference to an object of the pool with the number `p`. -/
def referenceIn (p : UInt64) (s : String) : Option ObjectRef := (reference s).filter (·.pool == p)

/-- A reference to a live object of the kind `k` in the state `s`, at its generation. -/
def live (s : State) (k : Kind) (t : String) : Option ObjectRef :=
  (reference t).filter fun r => (s.core.table.resolve r k).isOk

/-- A pool, with its kind, by the name of the kind. -/
def pool : String → Option (Pool × Kind)
  | "process" => some (.process, .process)
  | "thread" => some (.thread, .thread)
  | "endpoint" => some (.endpoint, .endpoint)
  | "notification" => some (.notification, .notification)
  | _ => none

/-- The rights of a kind by their names, from the bit 0 on. -/
def rightNames : Kind → List String
  | .process => ["observe", "control", "grant", "revoke", "create"]
  | .thread => ["observe", "control", "grant", "revoke"]
  | .endpoint => ["send", "receive", "grant", "revoke"]
  | .notification => ["signal", "wait", "grant", "revoke"]
  | _ => []

/-- A mask of rights of the kind `k`, the names of the rights joined by `+`, from the
lowest bit on and each once. -/
def rights (k : Kind) (s : String) : Option Nat :=
  (splitOnChar '+' s).foldlM (fun m n => do
    let i ← (rightNames k).findIdx? (· == n)
    if m < 2 ^ i then some (m + 2 ^ i) else none) 0

/-- A step `<name>(<arguments>)`. -/
def call (s : String) : Option (String × List String) :=
  match s.toList.span (· != '(') with
  | (name, '(' :: rest) =>
    match rest.span (· != ')') with
    | (inner, [')']) =>
      some (String.ofList name,
        if inner.isEmpty then [] else splitOnChar ',' (String.ofList inner))
    | _ => none
  | _ => none

/-! ## Writing the output -/

/-- A reference, by its name where it has one. -/
def refText (r : ObjectRef) : String :=
  match NAMES.find? (·.2 == r) with
  | some (n, _) => n
  | none => s!"{r.pool}:{r.slot}:{r.generation}"

/-- A handle `<slot>@<generation>`. -/
def handleText (h : UInt64) : String := s!"{h.toNat % 65536}@{h.toNat / 65536}"

/-- A number in hexadecimal after `0x`. -/
def hex (n : UInt64) : String := "0x" ++ String.ofList (Nat.toDigits 16 n.toNat)

/-- A mask of rights of the kind `k`, by the names of its bits. -/
def rightsText (k : Kind) (m : UInt8) : String :=
  "+".intercalate (((rightNames k).zipIdx.filter fun (_, i) => m.toNat.testBit i).map (·.1))

/-- The end of a queue whose first thread slot is given. -/
def queueText : Option Nat → String
  | none => "empty"
  | some i => toString i

/-- The output of an entry: the state after it with the text of its result, or
the state before it with the error. -/
def out (s : State) (r : Except Error (State × α)) (text : α → String) : State × String :=
  match r with
  | .ok (s', a) => (s', text a)
  | .error e => (s, s!"err={e.name}")

/-- The result of a creation, after its calls of `acknowledge`. -/
def stepText : List Plan × Step → String
  | (_, .child p t) => s!"ok {handleText p} {handleText t}"
  | (_, .root) => "ok"
  | (_, .plan _) => "unfinished"

/-! ## The entries -/

/-- The entries of this component, by R. -/
def creationStep (s : State) : String × List String → Option (State × String)
  | ("create_endpoint", [c, t, i]) => do
    pure (out s (s.createEndpoint R (← handle c) (← handle t) (← u64 i) false)
      fun h => s!"ok {handleText h}")
  | ("create_notification", [c, i]) => do
    pure (out s (s.createNotification R (← handle c) (← u64 i) false)
      fun h => s!"ok {handleText h}")
  | ("spawn_begin", [c, m, p, o, i]) => do
    let r := s.spawnBegin R (← handle c) (← u64 m) (← u64 p) (← u64 o) (← u64 i) false
    pure (out s (r.map (·, ())) fun _ => "ok")
  | ("spawn_segment", [o, f, a, m, x]) => do
    let r := s.spawnSegment R ⟨← u64 o, ← u64 f, ← u64 a, ← u64 m, ← u64 x⟩ false
    pure (out s (r.map (·, ())) fun _ => "ok")
  | ("spawn_commit", [c, e, k, a, b, d]) => do
    let x : Child := { create := ← handle c, entry := ← u64 e, classAndCeiling := ← u64 k
                       amounts := ⟨← u64 a, ← u64 b, ← u64 d⟩ }
    pure (out s (commit s R RT x) stepText)
  | ("boot_root", []) => some (out s (boot s) stepText)
  | _ => none

/-- The entries of the capabilities component, by R. -/
def capsStep (s : State) : String × List String → Option (State × String)
  | ("derive", [h, m, i]) => do
    let h ← handle h
    let k := (s.core.caps.state.view R (h.toNat % 65536)).kind
    let i ← u64 i
    let r := onCaps s (.derive R h (UInt64.ofNat (← rights k m)) i 0)
    pure (out s (r.map fun s' => (s', s'.core.handleAt R i)) fun h => s!"ok {handleText h}")
  | ("close", [h]) => do
    pure (out s ((onCaps s (.close R (← handle h))).map (·, ())) fun _ => "ok")
  | ("lookup", [h, k, m]) => do
    let (_, k) ← pool k
    match s.core.caps.state.lookup R (← handle h) k (UInt8.ofNat (← rights k m)) with
    | .ok f => pure (s, s!"ok {refText f.object}")
    | .error e => pure (s, s!"err={e.name}")
  | _ => none

/-- The state of the lifecycle component that `s` stands for. -/
def composed (s : State) : Spec.Lifecycle.State :=
  SpecTests.Lifecycle.compose s.core (s.records.map (· != .empty))

/-- The state of the IPC component: that of its boot on the tables and the
ledger of `s`, with each endpoint that has a bound thread initialized by
`init_endpoint`, or that of `composed` where it refuses one. -/
def ipcOf (s : State) : Option Ipc.State :=
  s.core.bound.zipIdx.foldlM (fun i (b, n) =>
    match b with
    | some t => (i.initEndpoint ⟨3, UInt32.ofNat n, 1⟩ t).toOption
    | none => some i) (Ipc.State.init s.core.caps.state s.core.ledger) <|>
  some (composed s).ipc

/-- The entries of the lifecycle component, by R at the time 1000. A creation
that they abandon leaves its record empty. -/
def lifecycleStep (s : State) : String × List String → Option (State × String)
  | (name, [h]) => do
    let h ← handle h
    let entry ← match name with
      | "kill" => some SpecTests.Lifecycle.kill
      | "reap" => some SpecTests.Lifecycle.reap
      | _ => none
    let (m, o) := entry ⟨RT, R⟩ h 1000 (.of (composed s))
    let s' : State :=
      { s with
          core := SpecTests.Lifecycle.project s.core m.state
          records := s.records.zipWith (fun x b => if b then x else .empty) m.state.staged }
    match m.sound, o with
    | false, _ => pure (s, "unsound")
    | true, .refused e => pure (s, s!"err={e.name}")
    | true, _ => pure (s', "ok")
  | _ => none

/-- The entries of the IPC component: `call` by the thread of R, and the steps
of `drain_step` until `drained`, one for each thread and one more. Neither
writes the state of this component. -/
def ipcStep (s : State) : String × List String → Option (State × String)
  | ("call", ["R", h]) => do
    let i ← ipcOf s
    let h ← handle h
    let served := match s.core.caps.state.lookupFor R h .call with
      | .ok f => s.core.threadAlive (i.endpointAt f.object.slot.toNat).bound
      | .error _ => false
    match i.call ⟨RT, R⟩ h ⟨0, 0⟩ 0 none served 1000 with
    | .ok (_, .ended (.status .peerClosed)) => pure (s, "PeerClosed")
    | .ok (_, .ended _) => pure (s, "ended")
    | .ok (_, .blocked) => pure (s, "blocked")
    | .error e => pure (s, s!"err={e.name}")
  | ("drain", [r]) => do
    let i ← ipcOf s
    let r ← referenceIn 3 r
    let rec go : Nat → Ipc.State → String
      | 0, _ => "more"
      | n + 1, i =>
        match i.drainStep r 1000 with
        | .ok (i', .more) => go n i'
        | .ok (_, .drained b) => s!"drained bound={refText b}"
        | .error e => s!"err={e.name}"
    pure (s, go (i.threadCapacity + 1) i)
  | _ => none

/-- What a test writes into the state. -/
def writeStep (s : State) : String × List String → Option (State × String)
  | ("leave_alive", [p]) => do pure (leaveAlive s (← live s .process p).slot.toNat, "ok")
  | ("set_generations", [q, g]) => do pure (setGenerations s (← pool q).1 (← u64 g), "ok")
  | ("set_free", [n]) => do pure (setFree s (← numberBelow 32 n), "ok")
  | _ => none

/-! ## The reads -/

/-- What the slot of the thread `t` holds: its object slot, its budget record,
its process, whether it is in a run queue, and its saved context. -/
def threadSlot (s : State) (t : ObjectRef) :=
  let i := t.slot.toNat
  (s.core.table.slot? .thread i, s.core.ledger.state.recordAt i, s.core.processOf[i]?,
    s.core.ready[i]?, s.core.contexts[i]?)

/-- The text of whether nothing has changed. -/
def unchangedText (b : Bool) : String := if b then "unchanged" else "changed"

/-- The reads of a state `s`, with the state `first` of the fixture and the
state `last` before the last of the earlier steps. -/
def readStep (first last s : State) : String × List String → Option String
  | ("object", [q, i]) => do
    let x ← s.core.table.slot? (← pool q).1 (← numberBelow 32 i)
    pure <| match x.state with
      | .free => s!"state=free generation={x.generation}"
      | .allocated .kernel => s!"state=allocated generation={x.generation} owner=kernel"
      | .allocated (.process p) =>
        s!"state=allocated generation={x.generation} owner={refText p}"
      | .retired => s!"state=retired generation={x.generation}"
  | ("endpoint", [n]) => do
    let i ← numberBelow 32 n
    let _ ← (← s.core.table.slot? .endpoint i).owner?
    let e := (← ipcOf s).endpointAt i
    let receiver := (e.receiver.map toString).getD "none"
    pure s!"bound={refText e.bound} queue={queueText e.first} receiver={receiver}"
  | ("notification", [n]) => do
    let i ← numberBelow 32 n
    let _ ← (← s.core.table.slot? .notification i).owner?
    let x := Waits.Notification.cleared
    pure s!"word={x.word} waiters={queueText x.waiters.first} direct={queueText x.direct.first}"
  | ("slot", ["R", i]) => do
    let i ← numberBelow 16 i
    let _ ← s.core.caps.state.entry? R.slot.toNat i
    let e := s.core.caps.state.view R i
    pure (if e.filled then s!"object={refText e.object} rights={rightsText e.kind e.rights}"
      else "empty")
  | ("count", [r]) => do
    match s.core.caps.state.count (← reference r) with
    | .ok n => pure s!"count={n}"
    | .error e => pure s!"err={e.name}"
  | ("usage", ["R", i]) => do
    let i ← match i with
      | "endpoints" => some Item.endpoints
      | "notifications" => some Item.notifications
      | _ => none
    pure s!"usage={(← itemOf s R i).used}"
  | ("counts", [q]) => do
    let c := s.core.table.counts (← pool q).1
    pure s!"free={c.free} allocated={c.allocated} retired={c.retired}"
  | ("context", [t]) => do
    let c ← (s.core.contexts.getD (← live s .thread t).slot.toNat none)
    pure (if c == Context.Context.new c.elr c.sp then s!"Context::new({hex c.elr},{hex c.sp})"
      else "other")
  | ("unchanged", []) => some (unchangedText (s == last))
  | ("unchanged", [t]) => do
    let t ← live s .thread t
    pure (unchangedText (threadSlot s t == threadSlot first t))
  | _ => none

/-! ## The replay -/

/-- A step on the state `s`, with the states that the reads compare. -/
def step (first last s : State) (text : String) : Option (State × String) := do
  let c ← call text
  creationStep s c <|> capsStep s c <|> ipcStep s c <|> lifecycleStep s c <|> writeStep s c <|>
    (readStep first last s c).map (s, ·)

/-- The states before and after the last of the earlier steps, from the state
`first` of the fixture. -/
def run (first : State) (steps : List String) : Option (State × State) :=
  steps.foldlM (fun (last, s) t => do
    let (s', _) ← step first last s t
    pure (s, s')) (first, first)

/-- The state of a fixture by its name. -/
def fixtureOf : String → Option State
  | "child" => fixture
  | "start" => start
  | _ => none

/-- The output of the last step of an input, `malformed` for one that cannot
be read. -/
def replay (input : String) : String :=
  (do
    let (name, earlier, call) ← fields input
    let first ← fixtureOf name
    let (last, s) ← run first (if earlier == "-" then [] else splitOnChar ';' earlier)
    let (_, o) ← step first last s call
    pure o).getD "malformed"

/-! ## Representative cases -/

-- `endpoints-admission-1.4`: the rights of a first capability.
#guard replay "fixture=child do=create_endpoint(0@1,3@1,4) call=slot(R,4)" ==
  "object=E rights=send+receive+grant+revoke"

-- `endpoints-admission-2.6`: a thread whose process is not alive.
#guard replay "fixture=child do=derive(3@1,observe,5);derive(3@1,control,6);\
  create_endpoint(0@1,5@1,4);create_endpoint(0@1,6@1,4);leave_alive(P) \
  call=create_endpoint(0@1,3@1,7)" == "err=ProcessNotAlive"

-- `endpoints-admission-3.17`: the ninth endpoint.
#guard replay "fixture=child do=create_endpoint(0@1,3@1,4);create_endpoint(0@1,3@1,5);\
  create_endpoint(0@1,3@1,6);create_endpoint(0@1,3@1,7);create_endpoint(0@1,3@1,8);\
  create_endpoint(0@1,3@1,9);create_endpoint(0@1,3@1,10);create_endpoint(0@1,3@1,11) \
  call=create_endpoint(0@1,3@1,12)" == "err=QuotaExceeded"

-- `endpoints-admission-4.4`: a slot that retires after its last generation.
#guard replay "fixture=child do=set_generations(endpoint,18446744073709551615);\
  create_endpoint(0@1,3@1,4);close(4@1) call=counts(endpoint)" ==
  "free=7 allocated=0 retired=1"

-- `endpoints-admission-6.7`: a derivation with SEND alone.
#guard replay "fixture=child do=create_endpoint(0@1,3@1,4);derive(4@1,send,5) \
  call=lookup(5@1,endpoint,receive)" == "err=PermissionDenied"

-- `endpoints-lifetime-1.8`: the release at the last capability.
#guard replay "fixture=child do=create_endpoint(0@1,3@1,4);derive(4@1,send,5);close(4@1);\
  close(5@1) call=object(endpoint,0)" == "state=free generation=2"

-- `endpoints-lifetime-2.2`: a call to an endpoint that is not served.
#guard replay "fixture=child do=create_endpoint(0@1,3@1,4);leave_alive(P) call=call(R,4@1)" ==
  "PeerClosed"

-- `endpoints-lifetime-2.6`, `.7` and `.10`: the reap, a second child in the slots of the first, and
-- an endpoint whose bound thread is gone.
#guard replay "fixture=child do=create_endpoint(0@1,3@1,4);kill(2@1);call(R,4@1) call=reap(2@1)" ==
  "ok"
#guard ["spawn_commit(0@1,0x4020000000,0x101,0,10,5)", "endpoint(0)"].map (fun c =>
    replay ("fixture=child do=create_endpoint(0@1,3@1,4);kill(2@1);call(R,4@1);reap(2@1);\
      spawn_begin(0@1,0x1ff00060005,0x200000010,0x0,1);\
      spawn_segment(0,4096,0x4020000000,4096,5);\
      spawn_segment(4096,100,0x4020001000,4096,6) call=" ++ c)) ==
  ["ok 5@1 6@1", "bound=S queue=empty receiver=none"]

-- `notifications-admission-1.3`: the fields of a new notification.
#guard replay "fixture=child do=create_notification(0@1,4) call=notification(0)" ==
  "word=0 waiters=empty direct=empty"

-- `notifications-admission-2.1`: no other process is read.
#guard replay "fixture=child do=leave_alive(P) call=create_notification(0@1,4)" == "ok 4@1"

-- `notifications-admission-3.23`: a handle of an earlier generation.
#guard replay "fixture=child do=create_notification(0@1,4);create_notification(0@1,5);\
  create_notification(0@1,6);create_notification(0@1,7);create_notification(0@1,8);\
  create_notification(0@1,9);create_notification(0@1,10);create_notification(0@1,11);\
  create_notification(0@1,12);close(4@1);create_notification(0@1,4) call=close(4@1)" ==
  "err=StaleHandle"

-- `notifications-admission-4.5`: the next slot after one that has retired.
#guard replay "fixture=child do=set_generations(notification,18446744073709551615);\
  create_notification(0@1,4);close(4@1) call=create_notification(0@1,4)" == "ok 4@2"

-- `notifications-admission-6.3`: the count of a derivation.
#guard replay "fixture=child do=create_notification(0@1,4);derive(4@1,signal,5) call=count(N)" ==
  "count=2"

-- `notifications-lifetime-1.10`: a handle of an empty slot.
#guard replay "fixture=child do=create_notification(0@1,4);derive(4@1,signal,5);close(4@1);\
  close(5@1) call=close(4@1)" == "err=NoCapability"

-- `notifications-lifetime-2.2`: a notification when its creator's child is not alive.
#guard replay "fixture=child do=create_notification(0@1,4);leave_alive(P) \
  call=object(notification,0)" == "state=allocated generation=1 owner=R"

-- `notifications-lifetime-2.6`: its count after the reap of the child.
#guard replay "fixture=child do=create_notification(0@1,4);kill(2@1);reap(2@1) call=count(N)" ==
  "count=1"

-- A process that is alive is not reaped, and P owns no notification.
#guard ["reap(2@1)", "kill(3@1)", "reap(5@1)"].map (fun c =>
    replay ("fixture=child do=- call=" ++ c)) ==
  ["err=InvalidState", "err=WrongType", "err=NoCapability"]

-- `as-12.3`: one free frame for an image of two private pages.
#guard replay "fixture=child do=spawn_begin(0@1,0x1ff00050004,0x200000010,0x0,1);\
  spawn_segment(0,4096,0x4020000000,4096,5);spawn_segment(4096,100,0x4020001000,4096,6);\
  set_free(0);spawn_commit(0@1,0x4020000000,0x101,0,10,5);set_free(1) \
  call=spawn_commit(0@1,0x4020000000,0x101,0,10,5)" == "err=OutOfPages"

-- `as-16.7`: a share of one page for an image of two private pages.
#guard replay "fixture=child do=spawn_begin(0@1,0x1ff00050004,0x100000010,0x0,1);\
  spawn_segment(0,4096,0x4020000000,4096,5);spawn_segment(4096,100,0x4020001000,4096,6) \
  call=spawn_commit(0@1,0x4020000000,0x101,0,10,5)" == "err=ImageShare"

-- `cx-12.3`: the child P of the fixture, from the state before the boot.
#guard replay "fixture=start do=boot_root();spawn_begin(0@1,0x1ff00030002,0x200000010,0x0,1);\
  spawn_segment(0,4096,0x4020000000,4096,5);spawn_segment(4096,100,0x4020001000,4096,6) \
  call=spawn_commit(0@1,0x4020000000,0x101,0,20,10)" == "ok 2@1 3@1"

/-! ## The largest write set of a commit

R has created two endpoints and two notifications and derived a capability
from each; it stages a second child with both fixed slots and a grant of each
of the four, and runs on its own context. S, the thread of its former last
child, waits in the queue of the class interactive, that of the new thread. The
commit then reaches the 31 items of the contract: 7 for the pair and the two
entries of the table of R, 2 for the fixed slots, 4 for each grant, the slot
of the thread of R, the scheduler record, the VM head of the child, the slot of
the last thread of the queue, the class ledger of the owner of the context and
the slot of the former last child. -/

/-- The second child of the largest write set, with its four grants. -/
def wideChild : Child :=
  { slotsAndMasks := 0x1FF_000D_000C, amounts := ⟨0, 10, 5⟩
    grants := [⟨0x1_0004, 1, 2⟩, ⟨0x1_0005, 1, 3⟩, ⟨0x1_0006, 1, 4⟩, ⟨0x1_0007, 1, 5⟩] }

/-- The state before that commit. -/
def wide : Except Error State := do
  let (s, _) ← F.createEndpoint R 0x1_0000 0x1_0003 4 false
  let (s, _) ← s.createEndpoint R 0x1_0000 0x1_0003 5 false
  let (s, _) ← s.createNotification R 0x1_0000 6 false
  let (s, _) ← s.createNotification R 0x1_0000 7 false
  let s ← onCaps s (.derive R 0x1_0004 1 8 0)
  let s ← onCaps s (.derive R 0x1_0005 1 9 0)
  let s ← onCaps s (.derive R 0x1_0006 1 10 0)
  let s ← onCaps s (.derive R 0x1_0007 1 11 0)
  pure (running (← stage s R wideChild) RT)

/-- The number of the items of the write set of that commit, and whether it
succeeds. -/
def wideItems : Option (Nat × Bool) :=
  wide.toOption.map fun s =>
    ((s.commitKeys sampleClasses R RT
        ⟨wideChild.create, wideChild.entry, wideChild.classAndCeiling, wideChild.amounts⟩).length,
      (commit s R RT wideChild).toOption.isSome)

#guard wideItems == some (31, true)

/-- Inputs that `replay` refuses: a piece that is no field, an unknown field, a field twice, a
space too many, the fields and two rights in another order, a right twice, a slot that holds no
endpoint, slots beyond the pool and the table, a process for a thread and for an endpoint, and
references to a slot beyond the pool, to a free slot and at another generation. -/
def malformed : List String :=
  ["fixture=child garbage do=- call=counts(endpoint)",
    "fixture=child key=value do=- call=counts(endpoint)",
    "fixture=child do=- do=- call=counts(endpoint)", "fixture=child  do=- call=counts(endpoint)",
    "do=- fixture=child call=counts(endpoint)",
    "fixture=child do=create_endpoint(0@1,3@1,4) call=derive(4@1,grant+send,5)",
    "fixture=child do=create_endpoint(0@1,3@1,4) call=derive(4@1,send+send,5)",
    "fixture=child do=- call=endpoint(0)", "fixture=child do=- call=endpoint(8)",
    "fixture=child do=- call=slot(R,16)", "fixture=child do=- call=context(P)",
    "fixture=child do=- call=drain(P)",
    "fixture=child do=- call=unchanged(2:99:1)", "fixture=child do=- call=unchanged(2:1:1)",
    "fixture=child do=- call=unchanged(2:0:2)", "fixture=child do=- call=context(2:0:2)",
    "fixture=child do=leave_alive(1:99:1) call=counts(process)",
    "fixture=child do=leave_alive(1:0:2) call=counts(process)"]
#guard malformed.all (replay · == "malformed")

end Krepi.SpecTests.Creation.Replay
