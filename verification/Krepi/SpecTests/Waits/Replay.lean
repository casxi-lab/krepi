module

public import Krepi.SpecTests.Waits.Builder
public meta import Krepi.SpecTests.Waits.Builder

/-!
# Replay of the waits vectors

`replay` answers one line of `verification/vectors/ipc-waits/waits.vectors`
through the specification: it reads the input in the vector notation of the
component's `specification.md`, builds the fixture that it names, runs the
steps that it lists on the joint state of this component and the IPC component
(`Krepi.SpecTests.Waits.Joint`) and writes the output of the last step in the
notation of the contract's `Legacy test vectors` section, in its canonical
form, so that a driver compares it with the expected output as text. The
expected outputs are the literals of the vector file; nothing here computes
them.

An input is fields separated by single spaces, the first `fixture=`, a fixture
of the builder with the names of its threads and objects:

- `waits` and `transfer`: the threads T0 to T3 in the slots 1 to 4, N0 to N3 and
  E0 to E3; `budget`: T0 to T2, N0 to N2 and E0 to E2;
- `notification`, `object`, `execution` and `model`, one state: T and U in the
  slots 1 and 2, N, N2 and E;
- `dispatch`: H and Q, and N; `abi-notification`: R and P, and N;
  `abi-waits`: T0 to T2, N and E0 to E2.

An input of a sequence then has `do=`, the earlier steps of the test, `-` for
none, joined by `;`, run in order and their outputs dropped, and `call=`, the
step of the case. A step is `<name>(<arguments>)`, the arguments joined by `,`.
A thread is a name of its fixture, which names the thread that its slot holds,
or a reference `<pool>:<slot>:<generation>`, with the pool numbers 1 to 4 of the
process, thread, endpoint and notification pools; an object is a name or a
reference; a handle is `<slot>@<generation>`; a rights mask is decimal. Every
number is decimal. The steps, each by a thread at a time `<t>` that it first
makes the current thread:

- entries of this component: `wait(X,<handle>,<deadline>,<t>)`;
  `sleep(X,<deadline>,<t>)`; `signal(X,<handle>,<bits>,<t>)`, or
  `signal(kernel,<object>,<bits>,<t>)` for a signal of the kernel through the
  reference; `add_source(X,<position>,<handle>)`;
  `wait_set_wait(X,<deadline>,<t>)`; `complete(X,<generation>,<outcome>)`, the
  outcome `timeout`, `peer-closed` or `bits:<n>`; and `cancel(X)`;
- entries of the IPC component: `call(X,<handle>,<w0>,<w1>,<deadline>,<t>)`, with
  `,<handle>,<rights>,<mode>` for a transfer, the mode `copy` or `move`;
  `receive(X,<handle>,<deadline>,<t>)`, into the reply slot 4 and the transfer
  slot 5; and `reply(X,<handle>,<w0>,<w1>,<t>)`;
- composers: `expire(<t>)`, the expiry at the start of the transition at `<t>`;
  `kill(X,<t>)`; `release(<object>,<t>)`, the drains and the release of a
  notification or an endpoint; `revoke(X,<handle>,<t>)`, one call of `revoke` with
  the settlements or the ends of pauses that its composer makes; `reap(X,<t>)`,
  after the releases of the objects of the process of X, and `respawn(X)`;
  `run(X,<t>)`, the scheduler's choice of X from `<t>`; and `stop(<t>)`, the end of
  the current dispatch;
- `install(X,<slot>,<object>,<rights>)`; `derive(X,<handle>,<rights>,<slot>,<badge>)`;
  `send(X,<handle>,<rights>,Y,<slot>)`; `lookup(X,<handle>,<object>,<rights>)`, for
  the kind of the object; `add_endpoint(X)` and `add_notification(X)`, a new
  object of the process of X; and `set_generation(X,<n>)`, which a test sets;
- reads: `result(X)`, the result that the last completion of a wait of X wrote;
  `received(X)`, the same of a receive; `registers(X)`, all its result registers;
  `register(X,<n>)`, register `<n>` of its saved context; `record(X)`, the kind
  and the generation of its wait record; `pause(X)`; `state(X)`, that of its
  call; `scheduled(X)`; `cpu(X)`; `budget(X)`; `class(X)`, its effective class;
  `source(X)`, that of its budget record; `word(<object>)` and
  `queues(<object>)`.

The output of a call that returns is `ok`, `ok bits=<n>` for a wait, an outcome
`timeout`, `peer-closed` or `revoked`, `ok ready=<positions> removed=<positions>`
for a wait set, `ok reply=<handle> badge=<n> words=[<w0>, <w1>] transfer=<handle>`
for a receive, the handle 0 written `0`, or `err=<error>`; a call that blocks its
thread gives `blocks`. `complete`, `cancel` and `kill` give `settled` when they end
a wait or a pause and `none` otherwise; `expire` and `release` give
`settled=<threads>`, the threads whose waits they end, in their order, joined by
`,`, `-` for none; `revoke` gives `again` or `complete` with ` threads=<threads>`,
those that it settles or makes ready; `install`, `derive` and `send` give
`handle=<handle>`, `add_endpoint` and `add_notification` `object=<reference>`,
`lookup` `ok` or its error, and the other steps `ok`. The reads give
`ok words=[<w0>, <w1>]` for a call that its reply ended and otherwise the forms
above, `none` before a completion wrote one; `x0=<result> x1=<n> ...`; `x<n>=<value>`;
`kind=<kind> generation=<n>`, the kind `none`, `notification`, `call`, `receive`,
`wait-set` or `sleep`; `pause=<process slot>:<slot>@<generation>` or `pause=none`;
`none`, `queued` or `delivered`; `running`, `ready` or `blocked`; `cpu=<n>`;
`spent=<n> remaining=<n>`; `class=<class>`; `source=<thread> depth=<n>` or
`source=none`; `word=<n>`; and `waiters=<threads> direct=<threads>`.

The vectors of a property have other fields. With `deadline=` and `events=`,
the four events of an order joined by `,`, T waits on N at 1 with the deadline
and the events follow at 2, 3, 4 and 5, each after the expiry at its time:
`signal` of 8, `cancel` and `die`, both the kill of T, and `release` of N. The
output is the one outcome that is found after every event, with no wait of T
pending and no queue naming T: `ok bits=8`, `timeout`, `cancelled` for a wait that
ended without a result, or `peer-closed`; or `fails`. With `family=`,
`notification` or `call`, and `actions=`, every order of the actions is driven
against the model of one wait (`Model`), and the output is `holds`, with
` outcomes=<outcomes>`, those that occurred, for `check=property+outcomes`; or
`fails` with the order that fails.

An input whose fixture cannot be built, or that names an unknown step, thread,
object or handle, or a step of the other components that fails, gives
`malformed`; a step after which the two parts of the joint state disagree gives
`misaligned`.

The `#guard`s below run one case of each vector of the file and every case of the
vectors of a property, with the inputs and the outputs of the file. The whole
file is replayed by the driver of the vectors.
-/

@[expose] public section

namespace Krepi.SpecTests.Waits.Replay

open Krepi.Spec
open Krepi.Spec.Objects (ObjectRef Kind)
open Krepi.Spec.Waits
open Krepi.SpecTests.Waits

/-! ## Reading the input -/

/-- The pieces of `s` between the characters `c`. -/
def splitOnChar (c : Char) (s : String) : List String :=
  let rec go : List Char → List Char → List String
    | [], acc => [String.ofList acc.reverse]
    | x :: rest, acc =>
      if x == c then String.ofList acc.reverse :: go rest [] else go rest (x :: acc)
  go s.toList []

/-- The value of the field `key` of an input. -/
def field (input key : String) : Option String :=
  (splitOnChar ' ' input).findSome? fun f =>
    match f.toList.span (· != '=') with
    | (k, '=' :: value) => if String.ofList k == key then some (String.ofList value) else none
    | _ => none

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

/-- A handle `<slot>@<generation>`. -/
def handle (s : String) : Option UInt64 :=
  match splitOnChar '@' s with
  | [i, g] => do pure (h (← numberBelow 16 i) (← numberBelow 48 g))
  | _ => none

/-- A step `<name>(<arguments>)`: the name and the arguments. -/
def call (s : String) : Option (String × List String) :=
  match s.toList.span (· != '(') with
  | (name, '(' :: rest) =>
    match rest.reverse with
    | ')' :: args => some (String.ofList name, splitOnChar ',' (String.ofList args.reverse))
    | _ => none
  | _ => none

/-! ## Fixtures -/

/-- The names of a fixture: its threads from thread slot 1, its notifications
and its endpoints, each from slot 0 of its pool at the generation 1. -/
structure Names where
  threads : List String
  notifications : List String
  endpoints : List String

/-- The fixture of a name with its names. -/
def fixtureOf (name : String) : Option (Joint × Names) :=
  let of (s : Except StepError Joint) (ts ns es : List String) : Option (Joint × Names) :=
    s.toOption.map (·, ⟨ts, ns, es⟩)
  let numbered (x : String) (n : Nat) : List String := (List.range n).map fun i => s!"{x}{i}"
  match name with
  | "waits" => of waitsFixture (numbered "T" 4) (numbered "N" 4) (numbered "E" 4)
  | "transfer" => of transferFixture (numbered "T" 4) (numbered "N" 4) (numbered "E" 4)
  | "budget" => of budgetFixture (numbered "T" 3) (numbered "N" 3) (numbered "E" 3)
  | "notification" | "object" | "execution" | "model" =>
    of pairFixture ["T", "U"] ["N", "N2"] ["E"]
  | "dispatch" => of dispatchFixture ["H", "Q"] ["N"] []
  | "abi-notification" => of abiNotificationFixture ["R", "P"] ["N"] []
  | "abi-waits" => of abiWaitsFixture (numbered "T" 3) ["N"] (numbered "E" 3)
  | _ => none

/-- The thread slot of a thread: a name, or a reference. -/
def threadSlot (ns : Names) (x : String) : Option Nat :=
  ((ns.threads.idxOf? x).map (· + 1)).or ((reference x).map (·.slot.toNat))

/-- The reference of a thread: that of its slot at its generation for a name, or
the reference itself. -/
def threadRef (ns : Names) (s : Joint) (x : String) : Option ObjectRef :=
  (reference x).or ((threadSlot ns x).map s.waits.threadRef)

/-- An object: the name of a notification or of an endpoint, or a reference. -/
def object (ns : Names) (x : String) : Option ObjectRef :=
  let at' (p : UInt64) (l : List String) : Option ObjectRef :=
    (l.idxOf? x).map fun i => ⟨p, UInt32.ofNat i, 1⟩
  ((at' 4 ns.notifications).or (at' 3 ns.endpoints)).or (reference x)

/-- The kind of an object, by the number of its pool. -/
def kindOf (r : ObjectRef) : Kind :=
  match r.pool with
  | 1 => .process
  | 2 => .thread
  | 3 => .endpoint
  | _ => .notification

/-! ## Outputs -/

/-- Words joined by `,`, `-` for none. -/
def commas (l : List String) : String := if l.isEmpty then "-" else ",".intercalate l

/-- Thread slots by their names, joined by `,`, `-` for none. -/
def threadsText (ns : Names) (l : List Nat) : String :=
  commas (l.map fun i => if i == 0 then "root" else ns.threads.getD (i - 1) s!"{i}")

/-- A handle as `<slot>@<generation>`, 0 as `0`. -/
def handleText (hd : UInt64) : String :=
  if hd == 0 then "0" else s!"{Capabilities.Handle.slot hd}@{Capabilities.Handle.generation hd}"

/-- The error of a refused delivery. -/
def deliveryText : DeliveryError → String
  | .staleReference => "StaleReference"
  | .loanDepth => "LoanDepth"

/-- A status, success as `ok`. -/
def statusText : Status → String
  | .success => "ok"
  | .timeout => "timeout"
  | .peerClosed => "peer-closed"
  | .revoked => "revoked"
  | .refused e => s!"err={deliveryText e}"

/-- The results of a receive from its registers. -/
def receivedText (x1 x2 x3 x4 x5 : UInt64) : String :=
  s!"ok reply={handleText x1} badge={x2} words=[{x3}, {x4}] transfer={handleText x5}"

/-- The results of a wait; five registers are those of a call. -/
def resultText (r : Results) : String :=
  match r.status, r.values with
  | .success, .bits b => s!"ok bits={b}"
  | .success, .report p =>
    s!"ok ready={commas (p.ready.map toString)} removed={commas (p.removed.map toString)}"
  | .success, .registers x1 x2 _ _ _ => s!"ok words=[{x1}, {x2}]"
  | st, _ => statusText st

/-- The results of the IPC component for a call or a receive that returns at
once. -/
def ipcText (r : Ipc.Results) : String :=
  match outcomeOf r with
  | .success (.registers x1 x2 x3 x4 x5) => receivedText x1 x2 x3 x4 x5
  | .timeout => "timeout"
  | _ => "peer-closed"

/-- An error that stopped a step. -/
def errText : StepError → String
  | .waits e => s!"err={e.name}"
  | .ipc e => s!"err={e.name}"
  | .misaligned => "misaligned"

/-- The values of a result that go into the registers after `x0`; the encoding
of the sets of a report belongs to the ABI inventory. -/
def valuesOf : Values → List UInt64
  | .bits b => [b]
  | .registers x1 x2 x3 x4 x5 => [x1, x2, x3, x4, x5]
  | _ => []

/-- The values of the result registers after `x0` that the last completion wrote,
as many as its form has. -/
def writtenOf (w : Written) : List UInt64 :=
  let n := if w.form == .two then 1 else 5
  (List.range n).map fun i => (valuesOf w.results.values).getD i 0

/-- The kind of a wait. -/
def kindText : WaitKind → String
  | .none => "none"
  | .notification => "notification"
  | .call => "call"
  | .receive => "receive"
  | .waitSet => "wait-set"
  | .sleep => "sleep"

/-! ## Steps -/

/-- The output of an entry: its text on the state after it, or its error on the
state before it. -/
def entry (s : Joint) (r : Except StepError (Joint × α)) (text : α → String) : Joint × String :=
  match r with
  | .ok (s', a) => (s', text a)
  | .error e => (s, errText e)

/-- The return of a wait of this component. -/
def returnText : WaitReturn → String
  | .blocked => "blocks"
  | .results r => resultText r

/-- Whether an entry has ended a wait or a pause. -/
def settledText (b : Bool) : String := if b then "settled" else "none"

/-- A step of an entry of either component or of a composer, none for a malformed
step. -/
def entryStep (ns : Names) (s : Joint) : String × List String → Option (Joint × String)
  | ("wait", [x, hd, d, t]) => do
    pure (entry s (waitBy s (← threadSlot ns x) (← handle hd) (← u64 d) (← u64 t)) returnText)
  | ("sleep", [x, d, t]) => do
    pure (entry s (sleepBy s (← threadSlot ns x) (← u64 d) (← u64 t)) returnText)
  | ("signal", ["kernel", n, b, _]) => do
    pure (entry s (kernelSignal s (← object ns n) (← u64 b)) fun _ => "ok")
  | ("signal", [x, hd, b, t]) => do
    pure (entry s (signalBy s (← threadSlot ns x) (← handle hd) (← u64 b) (← u64 t)) fun _ => "ok")
  | ("add_source", [x, i, hd]) => do
    pure (entry s (addSourceBy s (← threadSlot ns x) (← u64 i) (← handle hd)) fun _ => "ok")
  | ("wait_set_wait", [x, d, t]) => do
    pure (entry s (waitSetWaitBy s (← threadSlot ns x) (← u64 d) (← u64 t)) returnText)
  | ("complete", [x, g, o]) => do
    let o ← match splitOnChar ':' o with
      | ["timeout"] => some Outcome.timeout
      | ["peer-closed"] => some .peerClosed
      | ["bits", b] => do pure (.success (.bits (← u64 b)))
      | _ => none
    pure (entry s (s.own (s.waits.complete (← threadRef ns s x) (← u64 g) o) id)
      fun r => settledText r.isSome)
  | ("cancel", [x]) => do
    let r := s.waits.cancel (← threadRef ns s x)
    pure (entry s (s.own (r.map fun w => (w, w != s.waits)) fun _ => none) settledText)
  | ("call", x :: hd :: w0 :: w1 :: d :: t :: transfer) => do
    let tr ← match transfer with
      | [] => some none
      | [src, rt, m] => do
        let m ← match m with
          | "copy" => some Capabilities.TransferMode.copy
          | "move" => some .move
          | _ => none
        pure (some (⟨← handle src, ← u64 rt, m⟩ : Ipc.TransferArg))
      | _ => none
    pure (entry s (callBy s (← threadSlot ns x) (← handle hd) (← u64 w0) (← u64 w1) (← u64 d)
      (← u64 t) tr) fun
        | .blocked => "blocks"
        | .ended r => ipcText r)
  | ("receive", [x, hd, d, t]) => do
    pure (entry s (receiveBy s (← threadSlot ns x) (← handle hd) (← u64 d) (← u64 t)) fun
      | .blocked => "blocks"
      | .results r => ipcText r)
  | ("reply", [x, hd, w0, w1, t]) => do
    pure (entry s (replyBy s (← threadSlot ns x) (← handle hd) (← u64 w0) (← u64 w1) (← u64 t))
      fun _ => "ok")
  | ("expire", [t]) => do
    pure (entry s (expire s (← u64 t)) fun ts => s!"settled={threadsText ns ts}")
  | ("kill", [x, t]) => do pure (entry s (kill s (← threadSlot ns x) (← u64 t)) settledText)
  | ("release", [o, t]) => do
    let r ← object ns o
    let now ← u64 t
    pure (entry s (if kindOf r == .endpoint then releaseEndpoint s r now
      else releaseNotification s r) fun ts => s!"settled={threadsText ns ts}")
  | ("revoke", [x, hd, t]) => do
    pure (entry s (revokeBy s (← threadSlot ns x) (← handle hd) (← u64 t)) fun (v, ts) =>
      let word := if v == .again then "again" else "complete"
      s!"{word} threads={threadsText ns ts}")
  | _ => none

/-- A step of the other components, none for a malformed step or one that
fails. -/
def otherStep (ns : Names) (s : Joint) : String × List String → Option (Joint × String)
  | ("run", [x, t]) => do pure (s.runAt (← threadSlot ns x) (← u64 t), "ok")
  | ("stop", [t]) => do pure ((← (stop s (← u64 t)).toOption).1, "ok")
  | ("reap", [x, t]) => do pure ((← (reap s (← threadSlot ns x) (← u64 t)).toOption).1, "ok")
  | ("respawn", [x]) => do pure ((← (respawn s (← threadSlot ns x)).toOption).1, "ok")
  | ("install", [x, i, o, rt]) => do
    let r ← object ns o
    let (s, hd) ← (install s (← threadSlot ns x) (← numberBelow 16 i) (kindOf r) r
      (← numberBelow 8 rt)).toOption
    pure (s, s!"handle={handleText hd}")
  | ("derive", [x, hd, rt, i, b]) => do
    let (s, hd) ← (derive s (← threadSlot ns x) (← handle hd) (← u64 rt) (← u64 i)
      (← u64 b)).toOption
    pure (s, s!"handle={handleText hd}")
  | ("send", [x, hd, rt, y, i]) => do
    let (s, hd) ← (send s (← threadSlot ns x) (← handle hd) (← u64 rt) (← threadSlot ns y)
      (← numberBelow 16 i)).toOption
    pure (s, s!"handle={handleText hd}")
  | ("add_endpoint", [x]) => do
    let (s, r) ← (addEndpoint s (← threadSlot ns x)).toOption
    pure (s, s!"object={r.pool}:{r.slot}:{r.generation}")
  | ("add_notification", [x]) => do
    let (s, r) ← (addNotification s (← threadSlot ns x)).toOption
    pure (s, s!"object={r.pool}:{r.slot}:{r.generation}")
  | ("set_generation", [x, g]) => do pure (setGeneration s (← threadSlot ns x) (← u64 g), "ok")
  | ("lookup", [x, hd, o, rt]) => do
    let p := (party s (← threadSlot ns x)).process
    pure (s, match s.waits.caps.lookup p (← handle hd) (kindOf (← object ns o))
        (UInt8.ofNat (← numberBelow 8 rt)) with
      | .ok _ => "ok"
      | .error e => s!"err={e.name}")
  | _ => none

/-- A read of the state, none for a malformed one. -/
def read (ns : Names) (s : Joint) : String × List String → Option String
  | ("result", [x]) => do
    pure (((s.waits.threadAt (← threadSlot ns x)).results.map (resultText ·.results)).getD "none")
  | ("received", [x]) => do
    pure (match (s.waits.threadAt (← threadSlot ns x)).results with
      | some ⟨_, .success, .registers x1 x2 x3 x4 x5⟩ => receivedText x1 x2 x3 x4 x5
      | some w => resultText w.results
      | none => "none")
  | ("registers", [x]) => do
    pure (((s.waits.threadAt (← threadSlot ns x)).results.map fun w =>
      " ".intercalate (s!"x0={statusText w.results.status}" ::
        (writtenOf w).zipIdx.map fun (v, i) => s!"x{i + 1}={v}")).getD "none")
  | ("register", [x, n]) => do
    let y := s.waits.threadAt (← threadSlot ns x)
    let n ← numberBelow 5 n
    let written := (y.results.map writtenOf).getD []
    pure s!"x{n}={(written[n - 1]?).getD (y.context.x.toList.getD n 0)}"
  | ("record", [x]) => do
    let w := s.waits.waitAt (← threadSlot ns x)
    pure s!"kind={kindText w.kind} generation={w.generation}"
  | ("pause", [x]) => do
    pure (match (s.waits.waitAt (← threadSlot ns x)).pause with
      | some e => s!"pause={e.process}:{e.slot}@{e.generation}"
      | none => "pause=none")
  | ("state", [x]) => do
    pure (match (s.ipc.replyAt (← threadSlot ns x)).call with
      | .none => "none"
      | .queued => "queued"
      | .delivered => "delivered")
  | ("scheduled", [x]) => do
    pure (match (s.ipc.threadAt (← threadSlot ns x)).run with
      | .running => "running"
      | .ready => "ready"
      | .blocked => "blocked")
  | ("cpu", [x]) => do
    let r ← (s.ipc.ledger.state.cpuTime (← threadRef ns s x)).toOption
    pure s!"cpu={r}"
  | ("budget", [x]) => do
    let r := s.ipc.ledger.state.recordAt (← threadSlot ns x)
    pure s!"spent={r.spent} remaining={r.remaining}"
  | ("class", [x]) => do
    pure s!"class={(s.ipc.ledger.state.recordAt (← threadSlot ns x)).effective.name}"
  | ("source", [x]) => do
    pure (match (s.ipc.ledger.state.recordAt (← threadSlot ns x)).source with
      | some src => s!"source={threadsText ns [src.owner.slot.toNat]} depth={src.depth}"
      | none => "source=none")
  | ("word", [n]) => do
    pure s!"word={(s.waits.notificationAt (← object ns n).slot.toNat).word}"
  | ("queues", [n]) => do
    let i := (← object ns n).slot.toNat
    pure s!"waiters={threadsText ns (s.waits.queue (.waiters i))} \
      direct={threadsText ns (s.waits.queue (.direct i))}"
  | _ => none

/-- A step or a read: the state after it and its output. -/
def step (ns : Names) (s : Joint) (text : String) : Option (Joint × String) := do
  let c ← call text
  ((entryStep ns s c).or (otherStep ns s c)).or ((read ns s c).map (s, ·))

/-! ## The orders of the ends of one wait -/

/-- How a wait has ended, as a test observes it: with success, `Timeout`,
`PeerClosed`, or `Cancelled`, which writes no result. -/
inductive End where
  | ok
  | timeout
  | cancelled
  | peerClosed
  deriving DecidableEq, Repr, Inhabited

/-- The text of an end; that of a success of a wait on a notification with the
bits 8 is `ok bits=8` where a vector states its value. -/
def End.text : End → String
  | .ok => "ok"
  | .timeout => "timeout"
  | .cancelled => "cancelled"
  | .peerClosed => "peer-closed"

/-- The bits of every signal, and the words of every reply, of the orders. -/
def BITS : UInt64 := 8

/-- The end that the result registers of a wait show: success only with the bits
or with the words of the reply that the events give. -/
def endOf (r : Results) : Option End :=
  match r with
  | ⟨.success, .bits b⟩ => if b == BITS then some .ok else none
  | ⟨.success, .registers 7 11 0 0 0⟩ => some .ok
  | ⟨.timeout, .none⟩ => some .timeout
  | ⟨.peerClosed, .none⟩ => some .peerClosed
  | _ => none

/-- One event at `now` on the wait of T on N, after the expiry at `now`; a signal
of a released N is refused. -/
def event (s : Joint) (now : UInt64) (e : String) : Option Joint := do
  let (s, _) ← (expire s now).toOption
  match e with
  | "signal" => pure ((kernelSignal s ⟨4, 0, 1⟩ BITS).toOption.map (·.1) |>.getD s)
  | "cancel" | "die" => (kill s 1 now).toOption.map (·.1)
  | "release" => (releaseNotification s ⟨4, 0, 1⟩).toOption.map (·.1)
  | _ => none

/-- The one end that is found after every event of an order from the state in
which T waits; `fails` when a wait of T is pending after an event, a queue names
T, or the end changes. -/
def orderText (s : Joint) (events : List String) : Option String := do
  let (_, ends) ← events.zipIdx.foldlM (fun ((s, ends) : Joint × List (Option End)) (e, i) => do
    let s ← event s (UInt64.ofNat (i + 2)) e
    let free := (s.waits.waitAt 1).kind == .none &&
      [Queue.waiters 0, .direct 0, .deadlines].all fun q => !(s.waits.queue q).contains 1
    let found := match (s.waits.threadAt 1).results with
      | some w => endOf w.results
      | none => some .cancelled
    pure (s, ends ++ [if free then found else none])) (s, [])
  let first ← ends.head?
  pure (match first with
    | some .ok => if ends.all (· == first) then s!"ok bits={BITS}" else "fails"
    | some e => if ends.all (· == first) then e.text else "fails"
    | none => "fails")

/-! ## The model of one wait -/

/-- The actions of the bounded traces. -/
inductive Act where
  | charge
  | block
  | publish
  | cancel
  | close
  | advance
  | poll
  | deliver
  | die
  deriving DecidableEq, Repr, Inhabited

/-- The model of one wait of a thread that runs from 0, written from the
contract and not from the specification: a wait on a notification, or a call for
`call`, which begins at 1 with the deadline 10. `late` is that the time is 10
and not 1; `charged` that the dispatch has stopped, `begun` that the call that
begins the wait has been made, and `waiting` that the wait is pending; `bits`
that the word holds the bits of a signal; `closed` that the object is released
and `dead` that the waiter is killed; `ended` is the outcome; `ready` that the
completion has made the waiter ready and `delivered` that this has been
observed; and `ticks` its CPU time. -/
structure Model where
  call : Bool
  late : Bool := false
  charged : Bool := false
  begun : Bool := false
  waiting : Bool := false
  bits : Bool := false
  closed : Bool := false
  dead : Bool := false
  ended : Option End := none
  ready : Bool := false
  delivered : Bool := false
  ticks : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- The time of the model. -/
def Model.now (m : Model) : Nat := if m.late then 10 else 1

/-- The end of the pending wait of the model with `e`; nothing without one. -/
def Model.finish (m : Model) (e : End) : Model :=
  if m.waiting then { m with waiting := false, ended := some e, ready := e != .cancelled } else m

/-- The start of a transition of the model: the expiry of a wait whose deadline
has passed. -/
def Model.expire (m : Model) : Model := if m.late then m.finish .timeout else m

/-- One action of the model, none when it refuses the action. A block follows the
stop of the dispatch, once, by a live waiter on an object that is not released:
it times out at once when the deadline has passed, takes at once the bits of an
earlier signal, and otherwise waits, its dispatch charged. A signal reaches the
wait or sets the word, and is refused once the notification is released; the
delivery and the reply of a call need a call that waits. The release happens
once. The waiter is made ready once, by a completion, and never after its
kill. -/
def Model.step (m : Model) : Act → Option Model
  | .charge => if m.charged || m.dead then none else some { m with charged := true }
  | .block =>
    if !m.charged || m.begun || m.dead || m.closed then none
    else
      let m := { m with begun := true }
      if m.late then some { m with ended := some .timeout }
      else if m.bits && !m.call then some { m with ended := some .ok, bits := false }
      else some { m with waiting := true, ticks := m.now }
  | .publish =>
    if m.call then if m.waiting then some (m.expire.finish .ok) else none
    else if m.closed then none
    else
      let m := m.expire
      some (if m.waiting then m.finish .ok else { m with bits := true })
  | .cancel | .die =>
    let m := m.expire
    let runs := !m.waiting && !m.ready && !m.dead
    some { m.finish .cancelled with
      dead := true, ready := false, ticks := if runs then m.now else m.ticks }
  | .close =>
    if m.closed then none
    else some { m.expire.finish .peerClosed with closed := true, bits := false }
  | .advance => some { m with late := true }
  | .poll => some m.expire
  | .deliver => if m.ready && !m.delivered then some { m with delivered := true } else none

/-! ## The entries against the model -/

/-- The entries driven beside the model: the joint state, and the end that the
call that begins the wait gave when it returned at once. -/
structure Drive where
  state : Joint
  atOnce : Option End := none

/-- The delivery of T's call to U's receive and U's reply with 7 and 11 at `now`,
none when they fail or when between them T is ready or U does not run on T's
context. -/
def serve (s : Joint) (now : UInt64) : Option Joint := do
  let (s, r) ← (receiveBy s 2 (h 1 1) 0 now).toOption
  let .results x := r | none
  let lent := (s.ipc.ledger.state.recordAt 2).source.any (·.owner == s.waits.threadRef 1)
  if !lent || (s.waits.waitAt 1).kind != .call || (s.ipc.threadAt 1).run == .ready then none
  pure (← (replyBy s 2 x.x1 7 11 now).toOption).1

/-- One action on the entries at `now`, after the expiry of the transition;
none when an entry refuses it. The charge is the stop of the dispatch within the
call that blocks, and a completion makes its thread ready in its own transaction,
so `charge` and `deliver` are no steps of the entries. -/
def Drive.step (d : Drive) (m : Model) (a : Act) : Option Drive := do
  let now := UInt64.ofNat m.now
  if a == .charge || a == .deliver || a == .advance then return d
  let (s, _) ← (expire d.state now).toOption
  match a with
  | .block =>
    if m.call then
      let (s, r) ← (callBy s 1 (h 1 1) 19 23 10 now).toOption
      match r with
      | .blocked => pure { d with state := s }
      | .ended x => pure ⟨s, if outcomeOf x == .timeout then some .timeout else none⟩
    else
      let (s, r) ← (waitBy s 1 (h 0 1) 10 now).toOption
      match r with
      | .blocked => pure { d with state := s }
      | .results x => pure ⟨s, endOf x⟩
  | .publish =>
    if m.call then
      if (s.waits.waitAt 1).kind == .none then pure { d with state := s }
      else pure { d with state := ← serve s now }
    else pure { d with state := (← (kernelSignal s ⟨4, 0, 1⟩ BITS).toOption).1 }
  | .cancel | .die => pure { d with state := (← (kill s 1 now).toOption).1 }
  | .close =>
    if m.call then pure { d with state := (← (releaseEndpoint s ⟨3, 0, 1⟩ now).toOption).1 }
    else pure { d with state := (← (releaseNotification s ⟨4, 0, 1⟩).toOption).1 }
  | _ => pure { d with state := s }

/-- The outcome that the entries show for a wait that has begun: none while it is
pending, otherwise the end that its call gave at once or that its completion
wrote, `Cancelled` for one that ended without a result. -/
def Drive.ended (d : Drive) : Option End :=
  if (d.state.waits.waitAt 1).kind != .none then none
  else match d.atOnce, (d.state.waits.threadAt 1).results with
    | some e, _ => some e
    | none, some w => endOf w.results
    | none, none => if (d.state.waits.waitAt 1).generation == 0 then none else some .cancelled

/-- Whether the entries show what the model has: its outcome; whether the wait is
pending, in the queues of its source and in the deadline table exactly then;
whether the waiter runs, is ready or is blocked; its CPU time; the word; and U
without the context of T. -/
def Drive.shows (d : Drive) (m : Model) : Bool :=
  let s := d.state
  let runs := !m.waiting && !m.ready && !m.dead
  let inQueue (q : Queue) (b : Bool) : Bool := (s.waits.queue q).contains 1 == b
  d.ended == m.ended && ((s.waits.waitAt 1).kind != .none) == m.waiting &&
    inQueue (.waiters 0) (m.waiting && !m.call) && inQueue (.direct 0) (m.waiting && !m.call) &&
    inQueue .deadlines m.waiting && ((s.ipc.queue 0).contains 1) == (m.waiting && m.call) &&
    ((s.ipc.threadAt 1).run == .running) == runs && ((s.ipc.threadAt 1).run == .ready) == m.ready &&
    (s.ipc.ledger.state.recordAt 1).cpu.toNat == m.ticks &&
    (s.waits.notificationAt 0).word == (if m.bits then BITS else 0) &&
    (s.ipc.ledger.state.recordAt 2).source.isNone

/-- Every order of the actions `rest`, `n` of them, from the entries `d` and the
model `m`, over their shared prefixes: an action that the model refuses is
passed over, and after each other one the entries must show the model. It gives
the outcomes that occur, or the actions of the first order that fails, last
first. -/
def explore : Nat → Drive → Model → List Act → List Act → Except (List Act) (List End)
  | 0, _, _, _, _ => .ok []
  | n + 1, d, m, path, rest => rest.foldlM (fun seen a => do
      let (d', m') ← match m.step a with
        | none => pure (d, m)
        | some m' =>
          match d.step m a with
          | some d' => if d'.shows m' then pure (d', m') else throw (a :: path)
          | none => throw (a :: path)
      let deeper ← explore n d' m' (a :: path) (rest.erase a)
      pure ((m'.ended.toList ++ deeper).foldl (fun l e => if l.contains e then l else l ++ [e])
        seen)) []

/-- The name of an action. -/
def Act.text : Act → String
  | .charge => "charge"
  | .block => "block"
  | .publish => "publish"
  | .cancel => "cancel"
  | .close => "close"
  | .advance => "advance"
  | .poll => "poll"
  | .deliver => "deliver"
  | .die => "die"

/-- The actions of a name. -/
def actOf (s : String) : Option Act :=
  [Act.charge, .block, .publish, .cancel, .close, .advance, .poll, .deliver, .die].find?
    (·.text == s)

/-- The property of every order of the actions `acts` for a wait of the family
from the fixture `s`, in which T runs from 0. -/
def familyText (s : Joint) (family : String) (acts : List Act) (outcomes : Bool) :
    Option String := do
  let call ← match family with
    | "notification" => some false
    | "call" => some true
    | _ => none
  let d : Drive := { state := s.runAt 1 0 }
  let m : Model := { call }
  pure (match if d.shows m then explore acts.length d m [] acts else .error [] with
    | .ok seen =>
      if outcomes then
        let l := [End.ok, .timeout, .cancelled, .peerClosed].filter seen.contains
        s!"holds outcomes={commas (l.map End.text)}"
      else "holds"
    | .error path => s!"fails {commas (path.reverse.map Act.text)}")

/-! ## The replay -/

/-- The output of an input: of the last step of a sequence, of an order of events
or of a family of orders, `malformed` for one that cannot be read or run. -/
def replay (input : String) : String :=
  (do
    let (s, ns) ← fixtureOf (← field input "fixture")
    match field input "events", field input "family" with
    | some es, _ =>
      let (s, _) ← (waitBy s 1 (h 0 1) (← u64 (← field input "deadline")) 1).toOption
      orderText s (splitOnChar ',' es)
    | none, some family =>
      let acts ← (splitOnChar ',' (← field input "actions")).mapM actOf
      let outcomes ← match ← field input "check" with
        | "property" => some false
        | "property+outcomes" => some true
        | _ => none
      familyText s family acts outcomes
    | none, none =>
      let earlier ← field input "do"
      let s ← (if earlier == "-" then [] else splitOnChar ';' earlier).foldlM
        (fun s t => (step ns s t).map Prod.fst) s
      let (_, out) ← step ns s (← field input "call")
      pure out).getD "malformed"

/-! ## The vectors of a property -/

/-- The orders of the `n` words `l`. -/
def orders : Nat → List String → List (List String)
  | 0, _ => [[]]
  | n + 1, l => l.flatMap fun x => (orders n (l.erase x)).map (x :: ·)

-- `notifications-cancellation-6`: with the deadline 2 the expiry decides, without one the first
-- event.
#guard
  let all := orders 4 ["signal", "cancel", "die", "release"]
  all.length == 24 && all.all fun es =>
    let input (d : Nat) := s!"fixture=notification deadline={d} events={commas es}"
    replay (input 2) == "timeout" && replay (input 0) == match es.head? with
      | some "signal" => "ok bits=8"
      | some "release" => "peer-closed"
      | _ => "cancelled"

-- `verification-waits-1`
#guard ["notification", "call"].all fun family =>
  replay s!"fixture=model family={family} \
    actions=charge,block,publish,cancel,close,advance,poll,deliver check=property+outcomes" ==
  "holds outcomes=ok,timeout,cancelled,peer-closed"

-- `verification-waits-2`
#guard ["notification", "call"].all fun family =>
  replay s!"fixture=model family={family} \
    actions=charge,block,cancel,close,advance,poll,die check=property" == "holds"

/-! ## Representative cases -/

-- `waits-admission-2.5`
#guard replay "fixture=waits do=wait(T0,0@1,0,1);call(T1,2@1,13,17,0,2) call=receive(T2,1@1,0,\
  3)" == "ok reply=4@1 badge=9 words=[13, 17] transfer=0"

-- `waits-admission-3.7`
#guard replay "fixture=waits do=signal(T1,0@1,4,1);word(N1);wait(T0,9@1,0,2);install(T0,8,N1,1);\
  wait(T0,8@1,0,2);word(N1) call=record(T0)" == "kind=none generation=0"

-- `waits-admission-4.3`
#guard replay "fixture=waits do=install(T1,8,E0,1);call(T1,8@1,13,17,0,2) call=state(T1)" ==
  "queued"

-- `waits-admission-5.9`
#guard replay "fixture=waits do=set_generation(T0,18446744073709551614);wait(T0,0@1,0,1);\
  record(T0);signal(kernel,N0,1,2);result(T0);wait(T0,0@1,0,3);record(T0);word(N0) \
  call=result(T0)" == "ok bits=1"

-- `waits-budgets-1.10`
#guard replay "fixture=budget do=run(T0,0);call(T0,2@1,13,17,50,1);state(T0);source(T1);class(T1);\
  receive(T1,1@1,0,1);state(T0);source(T1);class(T1) call=source(T0)" == "source=none"

-- `waits-budgets-2.16`
#guard replay "fixture=budget do=run(T0,0);call(T0,2@1,13,17,50,1);receive(T1,1@1,0,1);install(T2,\
  8,E1,5);derive(T2,8@1,1,9,22);call(T2,9@1,2,2,0,2);state(T2);receive(T1,1@1,0,2);state(T2);\
  source(T1);reply(T1,4@1,7,8,3);result(T0);source(T1);scheduled(T0);state(T2) call=receive(T1,\
  1@1,0,3)" == "ok reply=4@2 badge=22 words=[2, 2] transfer=0"

-- `waits-budgets-3.20`
#guard replay "fixture=budget do=run(T0,0);call(T0,2@1,13,17,50,1);receive(T1,1@1,0,1);kill(T1,7);\
  release(E1,7) call=budget(T0)" == "spent=7 remaining=13"

-- `waits-budgets-4.18`
#guard replay "fixture=budget do=run(T0,0);call(T0,2@1,13,17,50,1);receive(T1,1@1,0,1);call(T1,\
  2@1,13,17,0,2);receive(T2,1@1,0,2);source(T2);record(T1);kill(T0,6);source(T1);source(T2);\
  record(T1);result(T1);scheduled(T1);reply(T2,4@1,1,2,7);result(T1);scheduled(T1);class(T1) \
  call=source(T2)" == "source=none"

-- `waits-budgets-5.8`
#guard replay "fixture=budget do=run(T0,0);call(T0,2@1,13,17,50,1);receive(T1,1@1,0,1);expire(50);\
  budget(T0);source(T1);result(T0) call=scheduled(T0)" == "ready"

-- `waits-budgets-6.9`
#guard replay "fixture=budget do=run(T0,0);call(T0,2@1,13,17,3,1);receive(T1,1@1,0,1);source(T1);\
  expire(3);result(T0);source(T1);class(T1) call=scheduled(T0)" == "ready"

-- `waits-execution-1.10`
#guard replay "fixture=dispatch do=run(H,1);wait(H,0@1,0,3);scheduled(H);cpu(H);run(Q,3);\
  signal(kernel,N,7,4);result(H);registers(H);scheduled(H) call=cpu(H)" == "cpu=2"

-- `waits-lifecycle-1.28`
#guard replay "fixture=waits do=sleep(T0,2,1);expire(2);result(T0);record(T0);sleep(T0,10,3);\
  record(T0);complete(T0,1,timeout);record(T0) call=result(T0)" == "ok"

-- `waits-lifecycle-2.21`
#guard replay "fixture=waits do=receive(T0,1@1,10,1);expire(10);result(T0);kill(T0,10);result(T0);\
  complete(T0,1,peer-closed) call=result(T0)" == "timeout"

-- `waits-lifecycle-3.8`
#guard replay "fixture=waits do=wait(T0,0@1,0,1);signal(kernel,N0,1,2);result(T0);word(N0);\
  signal(kernel,N0,8,3);word(N0);result(T0) call=wait(T0,0@1,0,4)" == "ok bits=8"

-- `waits-lifecycle-4.7`
#guard replay "fixture=waits do=wait(T0,0@1,0,1);queues(N0);kill(T0,2);queues(N0);result(T0);\
  record(T0) call=scheduled(T0)" == "blocked"

-- `waits-lifecycle-6.6`
#guard replay "fixture=waits do=call(T0,2@1,13,17,10,1);receive(T1,1@1,0,2);expire(10);result(T0);\
  reply(T1,4@1,3,4,10) call=result(T0)" == "timeout"

-- `waits-lifecycle-7.12`
#guard replay "fixture=waits do=call(T0,2@1,13,17,10,1);receive(T1,1@1,0,2);signal(kernel,N2,1,3);\
  state(T0);reply(T1,0@0,3,4,3);reply(T2,4@1,3,4,3);state(T0);result(T0);reply(T1,4@1,3,4,4);\
  result(T0);reply(T1,4@1,5,6,4) call=result(T0)" == "ok words=[3, 4]"

-- `waits-reuse-1.14`
#guard replay "fixture=waits do=wait(T0,0@1,0,1);kill(T0,2);release(E0,2);release(N0,2);reap(T0,\
  2);respawn(T0);record(2:1:2);add_endpoint(2:1:2);install(2:1:2,0,3:0:2,2);receive(2:1:2,0@1,0,\
  3);complete(2:1:1,1,timeout);cancel(2:1:1);record(2:1:2) call=result(2:1:2)" == "none"

-- `waits-transfers-1.35`
#guard replay "fixture=transfer do=call(T0,7@1,19,23,50,0,6@1,1,move);received(T1);lookup(T1,5@1,\
  2:3:1,1);receive(T1,1@1,0,1);lookup(T1,5@1,2:3:1,1);lookup(T1,5@1,2:3:1,2) call=lookup(T0,6@1,\
  2:3:1,1)" == "err=NoCapability"

-- `waits-transfers-3.24`
#guard replay "fixture=transfer do=install(T2,8,2:3:1,15);send(T2,8@1,15,T0,8);call(T0,7@1,19,23,\
  20,0,8@1,1,move);revoke(T2,8@1,5);result(T0);pause(T0);scheduled(T0) call=revoke(T2,8@1,5)" ==
  "complete threads=T0"

-- `waits-transfers-4.13`
#guard replay "fixture=transfer do=install(T2,8,E1,13);derive(T2,8@1,5,9,99);send(T2,9@1,1,T0,8);\
  call(T0,8@1,13,17,0,0);state(T0);revoke(T2,8@1,1);result(T0);pause(T0);scheduled(T0);revoke(T2,\
  8@1,1);pause(T0);scheduled(T0) call=result(T0)" == "revoked"

-- `waits-transfers-5.6`
#guard replay "fixture=transfer do=call(T0,65535@281474976710655,19,23,0,0,6@1,1,move);call(T0,\
  7@1,19,23,0,0,65535@281474976710655,1,move);record(T0);state(T0);lookup(T0,6@1,2:3:1,15) \
  call=lookup(T1,5@1,2:3:1,1)" == "err=NoCapability"

-- `notifications-1.9`
#guard replay "fixture=notification do=signal(T,0@1,1,1);signal(T,0@1,1,1);signal(T,0@1,4,1);\
  signal(T,0@1,9223372036854775808,1);word(N);wait(T,0@1,0,2);word(N);wait(T,0@1,0,3) \
  call=result(T)" == "none"

-- `notifications-2.4`
#guard replay "fixture=notification do=wait(T,0@1,0,1);signal(kernel,N,2,2);result(T) \
  call=scheduled(T)" == "ready"

-- `notifications-3.7`
#guard replay "fixture=notification do=wait(T,0@1,0,1);signal(kernel,N,1,2);result(T);\
  signal(kernel,N,8,3);result(T);word(N) call=wait(T,0@1,0,4)" == "ok bits=8"

-- `notifications-4.7`
#guard replay "fixture=notification do=wait(T,0@1,10,1);expire(10);result(T);signal(kernel,N,4,\
  10);word(N);result(T) call=wait(T,0@1,0,10)" == "ok bits=4"

-- `notifications-6.6`
#guard replay "fixture=notification do=wait(T,0@1,10,1);release(N,9);result(T);expire(10);\
  result(T) call=signal(T,0@1,1,10)" == "err=StaleReference"

-- `notifications-7.9`
#guard replay "fixture=notification do=wait(T,0@1,10,1);signal(kernel,N,1,9);result(T);release(N,\
  9);result(T);expire(11);result(T);kill(T,11) call=result(T)" == "ok bits=1"

-- `notifications-8.5`
#guard replay "fixture=notification do=wait(T,0@1,10,1);expire(10);result(T);kill(T,10) \
  call=result(T)" == "timeout"

-- `notifications-9.9`
#guard replay "fixture=notification do=wait(T,0@1,0,1);kill(T,2);release(N,2) call=reap(T,2)" ==
  "ok"

-- `notifications-10.13`
#guard replay "fixture=notification do=signal(T,0@1,1,5);wait(U,9@1,0,5);install(T,8,N,1);wait(T,\
  8@1,0,5);signal(T,0@1,0,5);install(T,9,N,2);signal(T,9@1,2,5);word(N);record(U);wait(T,0@1,6,6);\
  word(N);record(T) call=wait(T,0@1,0,6)" == "ok bits=1"

-- `notifications-11.5`
#guard replay "fixture=notification do=wait(T,0@1,0,1);signal(U,0@1,2,2);wait(U,0@1,0,3);\
  signal(kernel,N,1,3) call=result(T)" == "ok bits=1"

-- `notifications-12.13`
#guard replay "fixture=notification do=set_generation(T,18446744073709551614);signal(T,0@1,1,1);\
  wait(T,0@1,0,2);record(T);wait(T,0@1,0,3);record(T);signal(kernel,N,2,4);result(T);\
  signal(kernel,N,4,5);wait(T,0@1,0,6);word(N);wait(T,0@1,0,7) call=record(T)" ==
  "kind=none generation=18446744073709551615"

-- `notifications-cancellation-5.8`
#guard replay "fixture=notification do=wait(T,0@1,10,1);release(N,9);result(T);kill(T,9) \
  call=result(T)" == "peer-closed"

-- `notifications-cancellation-7.8`
#guard replay "fixture=notification do=set_generation(T,18446744073709551614);wait(T,0@1,0,1);\
  record(T);signal(kernel,N,1,2);result(T);wait(T,0@1,0,3);record(T) call=result(T)" == "ok bits=1"

-- `notifications-quotas-2.2`
#guard replay "fixture=notification do=signal(kernel,N,8,1) call=wait(T,0@1,0,2)" == "ok bits=8"

-- `notifications-quotas-6.15`
#guard replay "fixture=notification do=wait(T,0@1,10,1);kill(T,2);result(T);record(T);queues(N) \
  call=expire(10)" == "settled=-"

-- `objects-wait-contract-1.11`
#guard replay "fixture=object do=wait(T,0@1,0,1);kill(T,2);result(T);complete(T,1,timeout);\
  record(T) call=result(T)" == "none"

-- `objects-wait-contract-2.16`
#guard replay "fixture=object do=wait(T,0@1,0,1);budget(T);lookup(T,0@1,N,3);record(U);result(U);\
  budget(U);lookup(U,0@1,N2,3);complete(T,1,peer-closed);registers(T);register(T,6);budget(T);\
  lookup(T,0@1,N,3);record(U);result(U);budget(U) call=lookup(U,0@1,N2,3)" == "ok"

-- `objects-wait-contract-3.4`
#guard replay "fixture=object do=install(T,8,N,1);release(N,1);wait(T,8@1,0,2) call=record(T)" ==
  "kind=none generation=0"

-- `execution-waits-1.28`
#guard replay "fixture=execution do=run(T,1);wait(T,0@1,10,3);scheduled(T);cpu(T);release(N,4);\
  registers(T);register(T,6);register(T,30);cpu(T);scheduled(T);complete(T,1,bits:4) \
  call=registers(T)" ==
  "x0=peer-closed x1=0 x2=0 x3=0 x4=0 x5=0"

-- `execution-waits-4.14`
#guard replay "fixture=execution do=wait(T,0@1,10,1);kill(T,2);queues(N);result(T);record(T);\
  complete(T,1,timeout);expire(10) call=result(T)" == "none"

-- `execution-waits-5.6`
#guard replay "fixture=execution do=wait(T,0@1,0,1);cancel(T);record(T);queues(N);cancel(T) \
  call=result(T)" == "none"

-- `execution-waits-7.13`
#guard replay "fixture=execution do=wait(T,0@1,0,1);kill(T,2);reap(T,2);respawn(T);install(2:1:2,\
  0,N,2);wait(2:1:2,0@1,10,3);complete(2:1:1,1,timeout);cancel(2:1:1);record(2:1:2);\
  scheduled(2:1:2);expire(10);registers(2:1:2) call=register(2:1:2,6)" == "x6=5"

-- `abi-notification-1.6`
#guard replay "fixture=abi-notification do=signal(R,2@1,129,10);signal(R,0@1,129,10);wait(R,1@1,0,\
  10);word(N);record(R) call=wait(P,2@1,0,10)" == "blocks"

-- `abi-notification-2.6`
#guard replay "fixture=abi-notification do=wait(R,0@1,0,10);signal(P,2@1,129,10);result(R);\
  registers(R);signal(P,2@1,129,10) call=wait(R,0@1,0,10)" == "ok bits=129"

-- `abi-notification-4.5`
#guard replay "fixture=abi-notification do=derive(P,2@1,1,3,0);signal(P,3@1,129,10);revoke(P,2@1,\
  10);revoke(P,2@1,10) call=signal(P,3@1,1,10)" == "err=NoCapability"

-- `abi-notification-7.3`
#guard replay "fixture=abi-notification do=wait(R,0@1,10,10);record(R) call=signal(P,2@1,0,10)" ==
  "err=InvalidBits"

-- `abi-notification-8.6`
#guard replay "fixture=abi-notification do=add_notification(P);install(R,8,4:1:1,2);install(R,9,\
  4:1:1,15);signal(kernel,4:1:1,4,10);word(4:1:1) call=wait(R,8@1,0,10)" == "ok bits=4"

-- `abi-notification-cancellation-3.10`
#guard replay "fixture=abi-notification do=wait(R,0@1,0,10);install(P,3,2:1:1,15);derive(P,3@1,3,\
  4,0);lookup(P,4@1,2:1:1,3);revoke(P,3@1,11);revoke(P,3@1,11);lookup(P,4@1,2:1:1,3);record(R);\
  signal(P,2@1,129,12) call=result(R)" == "ok bits=129"

-- `abi-notification-cancellation-6.13`
#guard replay "fixture=abi-notification do=wait(R,0@1,20,10);release(N,18);result(R);kill(R,19) \
  call=result(R)" == "peer-closed"

-- `abi-notification-quotas-2.3`
#guard replay "fixture=abi-notification do=signal(P,2@1,129,10);word(N) call=wait(R,0@1,0,10)" ==
  "ok bits=129"

-- `abi-waits-4.10`
#guard replay "fixture=abi-waits do=receive(T0,1@1,10,1);expire(10);result(T0);kill(T0,10) \
  call=result(T0)" == "timeout"

-- `abi-waits-5.7`
#guard replay "fixture=abi-waits do=signal(T2,0@1,8,1);wait(T0,0@1,0,1);call(T0,2@1,11,12,0,2);\
  state(T0);receive(T1,1@1,0,2);reply(T1,4@1,21,22,2) call=registers(T0)" ==
  "x0=ok x1=21 x2=22 x3=0 x4=0 x5=0"

-- `abi-waits-7.11`
#guard replay "fixture=abi-waits do=add_notification(T2);install(T0,8,4:1:1,2);install(T1,8,4:1:1,\
  2);install(T0,9,4:1:1,15);signal(T0,8@1,8,1);signal(kernel,4:1:1,8,1);word(4:1:1);wait(T1,8@1,0,\
  1);wait(T0,8@1,10,3);release(4:1:1,4) call=result(T0)" == "peer-closed"

-- `verification-waits-3.6`
#guard replay "fixture=model do=wait(T,0@1,0,1);signal(kernel,N,1,2);scheduled(T);complete(T,1,\
  timeout);result(T) call=scheduled(T)" == "ready"

-- `verification-waits-5.6`
#guard replay "fixture=model do=call(T,1@1,13,17,10,10);state(T) call=record(T)" ==
  "kind=none generation=0"

-- `verification-waits-6.29`
#guard replay "fixture=model do=call(T,1@1,13,17,5,1);receive(U,1@1,0,2);expire(5);result(T);\
  call(T,1@1,13,17,0,6);record(T);complete(T,1,peer-closed);reply(U,4@1,3,4,7);record(T) \
  call=result(T)" == "timeout"

-- `objects-8.5`
#guard replay "fixture=object do=wait(T,0@1,0,1);complete(8:1:1,1,timeout);record(T);record(U) \
  call=result(T)" == "none"

-- `objects-9.43`
#guard replay "fixture=object do=wait(T,0@1,10,1);complete(T,0,timeout);record(T);release(N,2);\
  result(T);complete(T,1,bits:4);complete(T,1,timeout);complete(T,1,peer-closed);complete(T,0,\
  timeout);cancel(T);expire(10);record(T) call=result(T)" == "peer-closed"

-- `objects-12.18`
#guard replay "fixture=object do=set_generation(T,18446744073709551614);wait(T,0@1,0,1);record(T);\
  signal(kernel,N,1,2);result(T);call(T,1@1,13,17,0,3);record(T) call=result(T)" == "ok bits=1"

end Krepi.SpecTests.Waits.Replay
