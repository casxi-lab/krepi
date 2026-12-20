module

public import Krepi.SpecTests.Ipc.Builder
public meta import Krepi.SpecTests.Ipc.Builder

/-!
# Replay of the IPC vectors

`replay` answers one line of `verification/vectors/ipc-waits/ipc.vectors`
through the specification: it reads the input in the vector notation of the
component's `specification.md`, builds the fixture that it names, runs the
steps that it lists and writes the output of the last step in the notation
of the contract's `Legacy test vectors` section, in its canonical form, so
that a driver compares it with the expected output as text. The expected
outputs are the literals of the vector file; nothing here computes them.

An input is fields separated by single spaces:

- `fixture=` `ipc`, the fixture of `src/ipc/tests/`: the threads A, B, S, D
  and O in thread and process slots 1 to 5, with tables of 12 slots, O's
  endpoint E in endpoint slot 0 with S's thread bound, `0@1` of A, B and D a
  capability to E with SEND and GRANT and `0@1` of S one with RECEIVE; or
  `abi`, the fixture of `src/abi/ipc/tests/`: the threads C, S, N and X in
  slots 1 to 4, with tables of 12 slots, S's endpoint E in endpoint slot 0
  with S's thread bound, `4@1` of S a capability to E with every right, `0@1`
  of S one with RECEIVE, not derived from it, and `0@1` of C one with SEND,
  GRANT and REVOKE and the badge B = 9833440827789222417, which S derived
  from `4@1` and moved to C. The root's thread R is in thread slot 0.
- `do=` the earlier steps of the test, `-` for none, joined by `;`, run in
  order before the step of the case, their outputs dropped;
- `call=` the step of the case.

A step is `<name>(<arguments>)`, the arguments joined by `,`. A thread is a
name of its fixture, `R`, or a reference `<pool>:<slot>:<generation>`, with
the pool numbers 1 to 6 of the process, thread, endpoint, notification,
device-directory and device-grant pools; an endpoint is `E`, `3:0:1`, or a
reference; a handle is `<slot>@<generation>`, and `<handle>~<badge>` is a
send capability with that badge, which the caller derives from the handle
with SEND into its lowest empty slot from slot 5 before the call; a rights
mask is a decimal value, `all`, or names joined by `+`. The steps of this
component, each by a thread at a time `<t>`, which it first makes the
current thread:

- `call(X,<handle>,<w0>,<w1>,<deadline>,<t>)`;
- `receive(X,<handle>,<deadline>,<t>)`, into the reply slot 1 and the
  transfer slot 2, or `receive(X,<handle>,<deadline>,<t>,<reply>,<transfer>)`;
- `reply(X,<handle>,<w0>,<w1>,<t>)`;
- `settle(X,<outcome>,<t>)`, the outcome `timeout`, `cancelled`, or
  `revoked:<slot>@<generation>` with the entry of that slot of X's table;
  `reply_deleted(X,<generation>,<t>)`; `drain_step(<endpoint>,<t>)`, one
  step, and `drain(<endpoint>,<t>)`, the steps until `drained`;
- `init_endpoint(<endpoint>,X)`, `check_receiver(<endpoint>,X)` and
  `has_call(<endpoint>)`.

The steps of the other components: `add(<owner>,<bound>,<callers>)`, the
creation of an endpoint, with a capability to it with RECEIVE in slot 3 of
the table of the bound thread's process and one with SEND and GRANT in slot
4 of each caller's, the callers joined by `+`, `-` for none;
`release(<endpoint>)`; `reap(X,<t>)` and `respawn(X)`;
`install(X,<slot>,<reference>,<kind>,<rights>)`, the kinds `endpoint` and
`thread`; `derive(X,<handle>,<rights>,<slot>)`, with `,<badge>` for a badge;
`send(X,<handle>,<rights>,Y,<slot>)` and `move(...)`; `close(X,<handle>)`;
`revoke(X,<handle>)`, the calls of `revoke` until completion; and
`reply_generation(X,<generation>)`, which a test sets. The reads of a test:
`result(X)`, the result of X's call; `received(X)`, the result of X's
receive; `registers(X)`, the six result registers; `state(X)`, the state of
X's call; `run(X)`, its scheduling state; `serving(X)`; `source(X)`, the
source of its budget record; `generation(X)`, its reply generation;
`deadline(X)` and `pause(X)`, of its wait record; `slot(X,<slot>)`, the state
and generation of a slot of its table, and `badge(X,<slot>)`; and
`idle(<endpoint>)`, whether no thread waits on the endpoint and its bound
thread serves no call on it.

The output of `call` is `queued` or `delivered` for a call that blocks, the
outcome for one that ends at once, or `err=<error>`, with the name of the
error; of `receive`, `ok reply=<handle> badge=<badge> words=[<w0>, <w1>]
transfer=<handle>`, the handle 0 written `0`, `blocked`, the outcome or the
error; of `reply`, `ok`; of `settle` and `reply_deleted`, `settled` or
`none`; of `drain_step`, `more` or `drained bound=<reference>`, and of
`drain` the last; of `has_call`, `has_call=true` or `has_call=false`; of
`add`, `object=<reference>`; of `install`, `derive`, `send` and `move`,
`handle=<handle>`; and of the other steps `ok`. `result(X)` gives
`reply [<w0>, <w1>]` for a reply, the outcome, `err=<error>` for the error
of a refused delivery, or `none`; `received(X)` the form of a receive or
the outcome; `registers(X)` `x0=<status> x1=<n> ... x5=<n>`, the status
`ok` for success, or `none`; `state(X)` `none`, `queued` or `delivered`;
`run(X)` `running`, `ready` or `blocked`; `serving(X)` `serving=<reference>`
or `serving=none`; `source(X)` `source=<reference> depth=<n>` or
`source=none`; `generation(X)` `generation=<n>`; `deadline(X)`
`deadline=<n>`; `pause(X)` `pause=<slot>@<generation>` or `pause=none`;
`slot(X,<slot>)` `state=<state> generation=<n>`; `badge(X,<slot>)`
`badge=<n>`; and `idle(<endpoint>)` `idle` or `busy`. An input whose fixture
cannot be built, or that names an unknown step, thread, endpoint, handle,
kind or rights, or a step of the other components that fails, gives
`malformed`.

The `#guard`s below run one case of each replayed vector of the file, its
input and output literals of the file. The whole file is replayed by the
driver of the vectors.
-/

@[expose] public section

namespace Krepi.SpecTests.Ipc.Replay

open Krepi.Spec
open Krepi.Spec.Objects (ObjectRef Kind)
open Krepi.Spec.Ipc
open Krepi.SpecTests.Ipc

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

/-- A handle `<slot>@<generation>`. -/
def handle (s : String) : Option UInt64 :=
  match splitOnChar '@' s with
  | [i, g] => do pure (h (← numberBelow 16 i) (← numberBelow 48 g))
  | _ => none

/-- A rights mask: decimal, `all`, or names joined by `+`. -/
def rights (k : Kind) (s : String) : Option Nat :=
  if s == "all" then some (Capabilities.kindRights k)
  else match numberBelow 64 s with
    | some n => some n
    | none => (splitOnChar '+' s).foldlM (fun m n =>
      match n with
      | "send" => some (m ||| Capabilities.SEND)
      | "receive" => some (m ||| Capabilities.RECEIVE)
      | "grant" => some (m ||| Capabilities.GRANT)
      | "revoke" => some (m ||| Capabilities.REVOKE)
      | _ => none) 0

/-- A kind of an installed capability. -/
def kind : String → Option Kind
  | "endpoint" => some .endpoint
  | "thread" => some .thread
  | _ => none

/-- A step `<name>(<arguments>)`: the name and the arguments. -/
def call (s : String) : Option (String × List String) :=
  match s.toList.span (· != '(') with
  | (name, '(' :: rest) =>
    match rest.reverse with
    | ')' :: args =>
      let a := String.ofList args.reverse
      some (String.ofList name, if a.isEmpty then [] else splitOnChar ',' a)
    | _ => none
  | _ => none

/-! ## Fixtures -/

/-- The names of the threads of a fixture, from thread slot 1. -/
def names : String → List String
  | "ipc" => ["A", "B", "S", "D", "O"]
  | "abi" => ["C", "S", "N", "X"]
  | _ => []

/-- The endpoint E of the fixtures, in endpoint slot 0. -/
def E : ObjectRef := ⟨3, 0, 1⟩

/-- The badge B of the fixture of `src/abi/ipc/tests/`. -/
def BADGE_B : UInt64 := 9833440827789222417

/-- The fixture of `src/abi/ipc/tests/`. -/
def abiFixture : Except IpcError State := do
  let s ← build 4 2 12
  let (s, _) ← addEndpoint s 2 2
  let (s, _) ← install s 2 4 .endpoint E 15
  let (s, _) ← install s 2 0 .endpoint E 2
  let (s, _) ← derive s 2 (h 4 1) 13 5 BADGE_B
  pure (← move s 2 (h 5 1) 13 1 0).1

/-- The fixture of a name. -/
def fixtureOf : String → Option State
  | "ipc" => ipcFixture.toOption
  | "abi" => abiFixture.toOption
  | _ => none

/-- The thread slot of a thread: a name of the fixture, `R`, or a reference. -/
def threadSlot (fx : String) (x : String) : Option Nat :=
  if x == "R" then some 0
  else match (names fx).idxOf? x with
    | some i => some (i + 1)
    | none => (reference x).map (·.slot.toNat)

/-- The reference of a thread: its slot at its generation, or the reference
itself. -/
def threadRef (fx : String) (s : State) (x : String) : Option ObjectRef :=
  match reference x with
  | some r => some r
  | none => (threadSlot fx x).map s.threadRef

/-- An endpoint: `E` or a reference. -/
def endpoint (x : String) : Option ObjectRef := if x == "E" then some E else reference x

/-! ## Outputs -/

/-- A handle as `<slot>@<generation>`, 0 as `0`. -/
def handleText (hd : UInt64) : String :=
  if hd == 0 then "0" else s!"{Capabilities.Handle.slot hd}@{Capabilities.Handle.generation hd}"

/-- A reference as `<pool>:<slot>:<generation>`. -/
def refText (r : ObjectRef) : String := s!"{r.pool}:{r.slot}:{r.generation}"

/-- A status as an outcome or an error, success as `ok`. -/
def statusText : IpcStatus → String
  | .success => "ok"
  | .timeout => "Timeout"
  | .revoked => "Revoked"
  | .peerClosed => "PeerClosed"
  | .refused e => s!"err={e.name}"

/-- The results of a receive. -/
def receivedText (r : Results) : String :=
  match r.x0 with
  | .success =>
    s!"ok reply={handleText r.x1} badge={r.x2} words=[{r.x3}, {r.x4}] transfer={handleText r.x5}"
  | st => statusText st

/-- The results of a call. -/
def resultText (r : Results) : String :=
  match r.x0 with
  | .success => s!"reply [{r.x1}, {r.x2}]"
  | st => statusText st

/-- The output of an entry that fails. -/
def errText (e : IpcError) : String := s!"err={e.name}"

/-! ## Steps -/

/-- The words of a step. -/
def words (a b : String) : Option Words := do pure ⟨← u64 a, ← u64 b⟩

/-- A step of this component, or a read: the state after it and its output,
none for a malformed step. -/
def entryStep (fx : String) (s : State) : String × List String → Option (State × String)
  | ("call", [x, hd, w0, w1, d, t]) => do
    let i ← threadSlot fx x
    let w ← words w0 w1
    let (s, hd) ← match splitOnChar '~' hd with
      | [hd] => do pure (s, ← handle hd)
      | [hd, b] => (mint' s i (← handle hd) (← u64 b)).toOption
      | _ => none
    match callBy s i hd w (← u64 d) (← u64 t) with
    | .ok (s', .blocked) =>
      pure (s', if (s'.replyAt i).call == .delivered then "delivered" else "queued")
    | .ok (s', .ended r) => pure (s', statusText r.x0)
    | .error e => pure (s, errText e)
  | ("receive", x :: hd :: d :: t :: slots) => do
    let i ← threadSlot fx x
    let (rs, ts) ← match slots with
      | [] => some (1, 2)
      | [a, b] => do pure (← u64 a, ← u64 b)
      | _ => none
    match receiveBy s i (← handle hd) (← u64 d) rs ts (← u64 t) with
    | .ok (s', .results r) => pure (s', receivedText r)
    | .ok (s', .blocked) => pure (s', "blocked")
    | .error e => pure (s, errText e)
  | ("reply", [x, hd, w0, w1, t]) => do
    match replyBy s (← threadSlot fx x) (← handle hd) (← words w0 w1) (← u64 t) with
    | .ok (s', _) => pure (s', "ok")
    | .error e => pure (s, errText e)
  | ("settle", [x, o, t]) => do
    let r ← threadRef fx s x
    let o ← match splitOnChar ':' o with
      | ["timeout"] => some SettleOutcome.timeout
      | ["cancelled"] => some .cancelled
      | ["revoked", e] => do
        let hd ← handle e
        let p := processRef s r.slot.toNat
        pure (.revoked (Capabilities.refAt p (Capabilities.Handle.slot hd)
          (UInt64.ofNat (Capabilities.Handle.generation hd))))
      | _ => none
    match s.settle r o (← u64 t) with
    | .ok (s', .settled) => pure (s', "settled")
    | .ok (s', .none) => pure (s', "none")
    | .error e => pure (s, errText e)
  | ("reply_deleted", [x, g, t]) => do
    match s.replyDeleted (← threadRef fx s x) (← u64 g) (← u64 t) with
    | .ok (s', .settled) => pure (s', "settled")
    | .ok (s', .none) => pure (s', "none")
    | .error e => pure (s, errText e)
  | ("drain_step", [ep, t]) => do
    match s.drainStep (← endpoint ep) (← u64 t) with
    | .ok (s', .more) => pure (s', "more")
    | .ok (s', .drained b) => pure (s', s!"drained bound={refText b}")
    | .error e => pure (s, errText e)
  | ("drain", [ep, t]) => do
    match drainAll s (← endpoint ep) (← u64 t) (s.threadCapacity + 2) with
    | .ok (s', b) => pure (s', s!"drained bound={refText b}")
    | .error e => pure (s, errText e)
  | ("init_endpoint", [ep, x]) => do
    match s.initEndpoint (← endpoint ep) (← threadRef fx s x) with
    | .ok s' => pure (s', "ok")
    | .error e => pure (s, errText e)
  | ("check_receiver", [ep, x]) => do
    match s.checkReceiver (← endpoint ep) (← threadRef fx s x) with
    | .ok () => pure (s, "ok")
    | .error e => pure (s, errText e)
  | ("has_call", [ep]) => do
    match s.hasCall (← endpoint ep) with
    | .ok b => pure (s, s!"has_call={b}")
    | .error e => pure (s, errText e)
  | ("result", [x]) => do
    pure (s, ((s.threadAt (← threadSlot fx x)).results.map resultText).getD "none")
  | ("received", [x]) => do
    pure (s, ((s.threadAt (← threadSlot fx x)).results.map receivedText).getD "none")
  | ("registers", [x]) => do
    pure (s, ((s.threadAt (← threadSlot fx x)).results.map fun r =>
      s!"x0={statusText r.x0} x1={r.x1} x2={r.x2} x3={r.x3} x4={r.x4} x5={r.x5}").getD "none")
  | ("state", [x]) => do
    pure (s, match (s.replyAt (← threadSlot fx x)).call with
      | .none => "none"
      | .queued => "queued"
      | .delivered => "delivered")
  | ("run", [x]) => do
    pure (s, match (s.threadAt (← threadSlot fx x)).run with
      | .running => "running"
      | .ready => "ready"
      | .blocked => "blocked")
  | ("serving", [x]) => do
    pure (s, match (s.replyAt (← threadSlot fx x)).serving with
      | some c => s!"serving={refText (s.threadRef c)}"
      | none => "serving=none")
  | ("source", [x]) => do
    pure (s, match (s.ledger.state.recordAt (← threadSlot fx x)).source with
      | some src => s!"source={refText src.owner} depth={src.depth}"
      | none => "source=none")
  | ("generation", [x]) => do
    pure (s, s!"generation={(s.replyAt (← threadSlot fx x)).generation}")
  | ("deadline", [x]) => do
    pure (s, s!"deadline={(s.waitAt (← threadSlot fx x)).deadline}")
  | ("pause", [x]) => do
    pure (s, match (s.waitAt (← threadSlot fx x)).pause with
      | some e => s!"pause={e.slot}@{e.generation}"
      | none => "pause=none")
  | ("slot", [x, i]) => do
    let e := s.caps.view (processRef s (← threadSlot fx x)) (← numberBelow 16 i)
    let st := match e.state with
      | .empty => "empty"
      | .usable => "usable"
      | .reservedCopy => "reserved_copy"
      | .reservedMove => "reserved_move"
      | .retired => "retired"
    pure (s, s!"state={st} generation={e.generation}")
  | ("badge", [x, i]) => do
    let e := s.caps.view (processRef s (← threadSlot fx x)) (← numberBelow 16 i)
    pure (s, s!"badge={e.badge}")
  | ("idle", [ep]) => do
    let r ← endpoint ep
    let e := s.endpointAt r.slot.toNat
    pure (s, if e.receiver.isNone && e.first.isNone && (s.servedCall? r r.slot.toNat).isNone then
      "idle" else "busy")
  | _ => none
where
  /-- A send capability with the badge `b` derived by the process of `i` from
  `hd` with SEND into its lowest empty slot from slot 5. -/
  mint' (s : State) (i : Nat) (hd b : UInt64) : Except IpcError (State × UInt64) :=
    derive s i hd 1 (UInt64.ofNat (emptySlot s i 5)) b

/-- A step of the other components: the state after it and its output, none
for a malformed step or one that fails. -/
def otherStep (fx : String) (s : State) : String × List String → Option (State × String)
  | ("add", [o, b, callers]) => do
    let (s, r) ← (addEndpoint s (← threadSlot fx o) (← threadSlot fx b)).toOption
    let (s, _) ← (install s (← threadSlot fx b) 3 .endpoint r Capabilities.RECEIVE).toOption
    let cs := if callers == "-" then [] else splitOnChar '+' callers
    let s ← cs.foldlM (fun s c => do
      pure (← (install s (← threadSlot fx c) 4 .endpoint r 5).toOption).1) s
    pure (s, s!"object={refText r}")
  | ("release", [ep]) => do pure ((← (releaseEndpoint s (← endpoint ep)).toOption), "ok")
  | ("reap", [x, t]) => do pure ((← (reap s (← threadSlot fx x) (← u64 t)).toOption), "ok")
  | ("respawn", [x]) => do pure ((← (respawn s (← threadSlot fx x)).toOption), "ok")
  | ("install", [x, i, r, k, rt]) => do
    let k ← kind k
    let r ← match reference r with
      | some r => some r
      | none => endpoint r
    let (s, hd) ← (install s (← threadSlot fx x) (← numberBelow 16 i) k r (← rights k rt)).toOption
    pure (s, s!"handle={handleText hd}")
  | ("derive", x :: hd :: rt :: i :: badge) => do
    let b ← match badge with
      | [] => some 0
      | [b] => u64 b
      | _ => none
    let (s, hd) ← (derive s (← threadSlot fx x) (← handle hd)
      (UInt64.ofNat (← rights .endpoint rt)) (← u64 i) b).toOption
    pure (s, s!"handle={handleText hd}")
  | ("send", [x, hd, rt, y, i]) => do
    let (s, hd) ← (send s (← threadSlot fx x) (← handle hd) (UInt64.ofNat (← rights .endpoint rt))
      (← threadSlot fx y) (← numberBelow 16 i)).toOption
    pure (s, s!"handle={handleText hd}")
  | ("move", [x, hd, rt, y, i]) => do
    let (s, hd) ← (move s (← threadSlot fx x) (← handle hd) (UInt64.ofNat (← rights .endpoint rt))
      (← threadSlot fx y) (← numberBelow 16 i)).toOption
    pure (s, s!"handle={handleText hd}")
  | ("close", [x, hd]) => do
    let c ← (s.caps.close (processRef s (← threadSlot fx x)) (← handle hd)).toOption
    pure ({ s with caps := c }, "ok")
  | ("revoke", [x, hd]) => do
    pure ((← (revokeAll s (← threadSlot fx x) (← handle hd) (fuel s)).toOption), "ok")
  | ("reply_generation", [x, g]) => do
    pure (setReplyGeneration s (← threadSlot fx x) (← u64 g), "ok")
  | _ => none

/-- A step: of this component, a read, or of the other components. -/
def step (fx : String) (s : State) (text : String) : Option (State × String) := do
  let c ← call text
  match entryStep fx s c with
  | some r => some r
  | none => otherStep fx s c

/-- The output of the last step of an input, `malformed` for one that cannot
be read or run. -/
def replay (input : String) : String :=
  (do
    let fx ← field input "fixture"
    let s ← fixtureOf fx
    let earlier ← field input "do"
    let s ← (if earlier == "-" then [] else splitOnChar ';' earlier).foldlM
      (fun s t => (step fx s t).map Prod.fst) s
    let (_, out) ← step fx s (← field input "call")
    pure out).getD "malformed"

/-! ## Representative cases -/

-- `ipc-admission-1.7`
#guard replay "fixture=ipc do=receive(S,0@1,0,1);call(A,0@1~2748,18446744073709551615,7,0,2);\
  run(S);received(S);reply(S,1@1,11,12,3);result(A) call=idle(E)" ==
  "idle"

-- `ipc-admission-2.12`
#guard replay "fixture=ipc do=call(A,0@1~10,1,2,0,1);call(B,0@1~20,3,4,0,2);receive(S,0@1,0,3);\
  reply(S,1@1,5,6,4);result(A);call(A,0@1~30,7,8,0,5);receive(S,0@1,0,6);reply(S,1@2,9,10,7);\
  result(B);receive(S,0@1,0,8);reply(S,1@3,11,12,9) call=result(A)" ==
  "reply [11, 12]"

-- `ipc-admission-3.10`
#guard replay "fixture=ipc do=call(A,0@1~1,1,2,0,1);call(B,0@1~2,3,4,0,2);call(D,0@1~3,5,6,0,3);\
  receive(S,0@1,0,3);settle(A,cancelled,4);serving(S);close(S,1@1);reply_deleted(A,1,4);receive(S,\
  0@1,0,4) call=state(D)" ==
  "queued"

-- `ipc-admission-4.8`
#guard replay "fixture=ipc do=derive(A,0@1,grant,1);call(A,1@1,0,0,0,1);install(A,3,E,endpoint,\
  receive);receive(A,3@1,0,1);install(S,3,E,endpoint,send);call(S,3@1,0,0,0,1);state(A) \
  call=idle(E)" ==
  "idle"

-- `ipc-admission-5.8`
#guard replay "fixture=ipc do=add(O,B,A);add(O,A,S);call(A,4@1,0,0,0,1);call(B,0@1,0,0,0,2);\
  call(S,4@1,0,0,0,3);state(A);state(B) call=state(S)" ==
  "none"

-- `ipc-admission-6.8`
#guard replay "fixture=ipc do=reply_generation(A,18446744073709551614);call(A,0@1,0,0,0,1);\
  receive(S,0@1,0,1);badge(S,1);reply(S,1@1,0,0,2);generation(A);call(A,0@1,0,0,0,3) call=call(B,\
  0@1,0,0,0,3)" ==
  "queued"

-- `ipc-admission-7.3`
#guard replay "fixture=ipc do=init_endpoint(3:1:1,9:1:1);settle(9:1:1,cancelled,1) call=idle(E)" ==
  "idle"

-- `ipc-closure-1.40`
#guard replay "fixture=ipc do=call(A,0@1~1,1,2,10,1);receive(S,0@1,0,2);settle(A,timeout,11);\
  drain(E,11);result(A);settle(A,timeout,20);reply(S,1@1,3,4,20) call=result(A)" ==
  "Timeout"

-- `ipc-closure-2.11`
#guard replay "fixture=ipc do=add(R,D,A);receive(S,0@1,10,1);call(A,4@1~2,3,4,12,2);drain(E,9);\
  received(S);run(S);state(A);has_call(3:1:1);settle(S,timeout,10);received(S) call=state(A)" ==
  "queued"

-- `ipc-closure-3.5`
#guard replay "fixture=ipc do=call(A,0@1~1,1,2,10,5);drain_step(9:0:1,5);state(A);drain(E,9) \
  call=result(A)" ==
  "PeerClosed"

-- `ipc-closure-4.13`
#guard replay "fixture=ipc do=call(A,0@1~1,1,2,10,1);settle(A,cancelled,3);drain(E,4);state(A);\
  registers(A) call=release(E)" ==
  "ok"

-- `ipc-lifetime-1.10`
#guard replay "fixture=ipc do=call(A,0@1~1,1,2,0,1);receive(S,0@1,0,2);call(B,0@1~2,3,4,0,3);\
  drain_step(E,4);result(B);drain_step(E,4);result(A);drain_step(E,4);release(E) call=reply(S,1@1,\
  5,6,4)" ==
  "err=ReplyGone"

-- `ipc-lifetime-2.15`
#guard replay "fixture=ipc do=call(A,0@1~1,1,2,0,1);receive(S,0@1,0,2);source(S);settle(A,\
  cancelled,3);source(S);reply(S,1@1,3,4,3);reap(A,3);reply(S,1@1,3,4,3);call(B,0@1~2,5,6,0,4);\
  settle(S,cancelled,5);drain(E,5);result(B);reap(S,5);call(D,0@1,0,0,0,5) call=state(D)" ==
  "none"

-- `ipc-lifetime-3.7`
#guard replay "fixture=ipc do=receive(S,0@1,0,1);drain(E,2);received(S);release(E);add(R,S,A);\
  call(A,0@1,0,0,0,3) call=call(A,4@1~3,7,8,0,3)" ==
  "queued"

-- `ipc-lifetime-4.7`
#guard replay "fixture=ipc do=add(O,D,-);receive(S,0@1,0,1);receive(D,3@1,0,2);call(A,0@1~12,13,\
  14,0,2);received(S);reply(S,1@1,15,16,3) call=result(A)" ==
  "reply [15, 16]"

-- `ipc-lifetime-6.8`
#guard replay "fixture=ipc do=call(A,0@1~1,1,2,0,1);settle(A,cancelled,2);reap(A,2);respawn(A);\
  install(A,0,E,endpoint,send+grant);call(A,0@1~2,3,4,0,3);settle(2:1:1,cancelled,4) \
  call=state(A)" ==
  "queued"

-- `ipc-ordering-1.7`
#guard replay "fixture=ipc do=receive(S,0@1,10,1);settle(S,timeout,10);received(S);run(S);call(A,\
  0@1~1,1,2,10,10);state(A) call=idle(E)" ==
  "idle"

-- `ipc-ordering-2.10`
#guard replay "fixture=ipc do=call(A,0@1~1,1,2,10,1);receive(S,0@1,0,2);settle(A,timeout,10);\
  reply(S,1@1,3,4,10);call(A,0@1~2,5,6,0,11);receive(S,0@1,0,12,3,2);reply(S,1@1,7,8,13);state(A);\
  reply(S,3@1,9,10,13) call=result(A)" ==
  "reply [9, 10]"

-- `ipc-ordering-3.10`
#guard replay "fixture=ipc do=call(A,0@1~1,1,2,0,1);receive(S,0@1,0,2);reply(D,1@1,3,4,3);reply(S,\
  0@0,3,4,3);state(A);reply(S,1@1,5,6,3);reply(S,1@1,7,8,4);settle(A,cancelled,4);drain(E,99) \
  call=result(A)" ==
  "reply [5, 6]"

-- `ipc-ordering-4.12`
#guard replay "fixture=ipc do=call(A,0@1~3,7,8,20,11);settle(A,timeout,20);settle(A,cancelled,20) \
  call=result(A)" ==
  "Timeout"

-- `ipc-ordering-5.8`
#guard replay "fixture=ipc do=call(A,0@1~1,1,2,3,1);settle(A,timeout,3);receive(S,0@1,9,3);call(A,\
  0@1~2,3,4,5,4);received(S);settle(A,timeout,5);received(S) call=reply(S,1@1,0,0,5)" ==
  "err=ReplyGone"

-- `ipc-ordering-7.7`
#guard replay "fixture=ipc do=add(O,A,S);call(A,0@1~1,1,2,5,1);settle(A,timeout,5);call(S,4@1~2,3,\
  4,0,5);receive(A,3@1,0,6);reply(A,1@1,5,6,7) call=result(S)" ==
  "reply [5, 6]"

-- `abi-ipc-authority-1.3`
#guard replay "fixture=abi do=call(X,0@1,18446744073709551615,9223372036854775809,0,10);receive(X,\
  0@1,0,10) call=idle(E)" ==
  "idle"

-- `abi-ipc-authority-2.3`
#guard replay "fixture=abi do=receive(C,0@1,0,10);call(S,0@1,18446744073709551615,\
  9223372036854775809,0,10) call=idle(E)" ==
  "idle"

-- `abi-ipc-authority-3.4`
#guard replay "fixture=abi do=install(C,1,2:2:1,thread,all);call(C,1@1,18446744073709551615,\
  9223372036854775809,0,10);receive(C,1@1,0,10) call=idle(E)" ==
  "idle"

-- `abi-ipc-authority-4.6`
#guard replay "fixture=abi do=install(N,0,E,endpoint,receive);receive(N,0@1,0,10);call(C,0@1,\
  18446744073709551615,9223372036854775809,0,10);receive(S,0@1,0,11);reply(N,1@1,0,0,11) \
  call=state(C)" ==
  "delivered"

-- `abi-ipc-authority-5.3`
#guard replay "fixture=abi do=reap(C,9);respawn(C) call=call(C,0@1,18446744073709551615,\
  9223372036854775809,0,10)" ==
  "err=NoCapability"

-- `abi-ipc-authority-6.3`
#guard replay "fixture=abi do=derive(S,4@1,send,3,9);call(S,3@1,18446744073709551615,\
  9223372036854775809,0,10) call=idle(E)" ==
  "idle"

-- `abi-ipc-authority-7.9`
#guard replay "fixture=abi do=derive(C,0@1,send,1);call(C,1@1,18446744073709551615,\
  9223372036854775809,0,10);settle(C,revoked:1@1,11);result(C);run(C);pause(C);revoke(S,4@1);\
  receive(S,0@1,0,12) call=call(C,1@1,18446744073709551615,9223372036854775809,0,13)" ==
  "err=NoCapability"

-- `abi-ipc-lifecycle-1.9`
#guard replay "fixture=abi do=receive(S,0@1,0,10);call(C,0@1,18446744073709551615,\
  9223372036854775809,0,11);state(C);received(S);run(S);reply(S,1@1,9,10,12);result(C);slot(S,1) \
  call=idle(E)" ==
  "idle"

-- `abi-ipc-lifecycle-2.6`
#guard replay "fixture=abi do=call(C,0@1,18446744073709551615,9223372036854775809,0,10);receive(S,\
  0@1,0,11);reply(S,1@1,0,18446744073709551615,12);result(C);reply(S,1@1,99,99,13) call=reply(S,\
  1@1,99,99,14)" ==
  "err=NoCapability"

-- `abi-ipc-lifecycle-3.7`
#guard replay "fixture=abi do=call(C,0@1,18446744073709551615,9223372036854775809,20,10);\
  receive(S,0@1,0,11);settle(C,timeout,20);registers(C);source(S);reply(S,1@1,99,99,20) \
  call=idle(E)" ==
  "idle"

-- `abi-ipc-lifecycle-4.5`
#guard replay "fixture=abi do=call(C,0@1,18446744073709551615,9223372036854775809,0,10);receive(S,\
  0@1,0,11);settle(C,cancelled,12);registers(C) call=reply(S,1@1,0,0,13)" ==
  "err=ReplyGone"

-- `abi-ipc-lifecycle-5.5`
#guard replay "fixture=abi do=call(C,0@1,18446744073709551615,9223372036854775809,12,10);drain(E,\
  11);registers(C);run(C) call=settle(C,timeout,12)" ==
  "none"

-- `abi-ipc-lifecycle-6.9`
#guard replay "fixture=abi do=call(C,0@1,18446744073709551615,9223372036854775809,12,10);\
  receive(S,0@1,0,11);settle(C,timeout,12);reply_deleted(C,1,12) call=registers(C)" ==
  "x0=Timeout x1=0 x2=0 x3=0 x4=0 x5=0"

-- `abi-ipc-lifecycle-7.10`
#guard replay "fixture=abi do=call(C,0@1,18446744073709551615,9223372036854775809,0,10);receive(S,\
  0@1,0,11);reply(S,1@1,1,2,12);result(C);call(C,0@1,0,0,0,13);receive(S,0@1,0,14);reply(S,1@1,99,\
  99,15);state(C);reply(S,1@2,3,4,16) call=result(C)" ==
  "reply [3, 4]"

-- `abi-ipc-lifecycle-9.4`
#guard replay "fixture=abi do=call(C,0@1,18446744073709551615,9223372036854775809,11,10);settle(C,\
  timeout,11);drain(E,11) call=result(C)" ==
  "Timeout"

-- `abi-ipc-validation-3.12`
#guard replay "fixture=abi do=receive(S,0@1,10,10) call=idle(E)" ==
  "idle"

-- `abi-ipc-validation-4.6`
#guard replay "fixture=abi do=call(C,0@1,18446744073709551615,9223372036854775809,\
  18446744073709551615,10) call=deadline(C)" ==
  "deadline=18446744073709551615"

-- `abi-ipc-validation-5.10`
#guard replay "fixture=abi do=call(C,0@0,18446744073709551615,9223372036854775809,0,10);call(C,\
  0@65536,18446744073709551615,9223372036854775809,0,10);call(C,65535@281474976710655,\
  18446744073709551615,9223372036854775809,0,10);receive(S,0@0,0,10);receive(S,0@65536,0,10);\
  receive(S,65535@281474976710655,0,10);reply(S,0@0,0,0,10);reply(S,0@65536,0,0,10);reply(S,\
  65535@281474976710655,0,0,10) call=idle(E)" ==
  "idle"

-- `abi-ipc-validation-6.5`
#guard replay "fixture=abi do=derive(S,4@1,send+grant,6,17);send(S,6@1,send,X,0);call(C,0@1,\
  18446744073709551615,9223372036854775809,0,10);call(X,0@1,0,0,0,11) call=receive(S,0@1,0,11)" ==
  "ok reply=1@1 badge=9833440827789222417 words=[18446744073709551615, 9223372036854775809] \
    transfer=0"

end Krepi.SpecTests.Ipc.Replay
