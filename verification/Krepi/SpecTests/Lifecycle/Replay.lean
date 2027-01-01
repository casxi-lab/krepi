module

public import Krepi.SpecTests.Lifecycle.Builder
public meta import Krepi.SpecTests.Lifecycle.Builder

/-!
# Lifecycle: the replay of the vectors

`replay` runs one line of `verification/vectors/objects-capabilities/lifecycle.vectors` through the
specification of the `lifecycle` component and gives its output in the notation of
`docs/domains/objects-capabilities/lifecycle/contract.md`, Notation. The driver of the vectors calls
it with the input field of each line and compares its output with the expected one, so an output is
written in the canonical form of the file.

An input is `fixture=<fixture> do=<steps> call=<step>`: a fixture of the contract, by its name; the
earlier steps of the test joined by `;`, or `-`, run in order, their outputs dropped; and the step
of the case. A step is `<name>(<arguments>)`, its first argument the process that calls, and the
last one of a step with a time the time, in ticks:

- the entries of this component: `exit(P,<code>,<time>)`, `fault(P,DataTranslation,<time>)`, at the
  address 0x1000, `kill(P,<handle>,<time>)`, which goes on to its result, `kill_first`, its first
  call, and `kill_held`, its calls up to the first plan, which the test holds,
  `acknowledge(P,<handle>)` of that plan, `reap`, `query(P,<handle>,<selector>)` and
  `watch(P,<process>,<notification>,<bits>,<time>)`;
- the entries of other components: `spawn(P,<slot>,<slot>)`, a creation with the image and the
  shares of P and the amounts 0, 10 and 5, `create_notification(P,<handle>,<slot>)`,
  `derive(P,<handle>,<rights>,<slot>)`, `close`, `revoke`, `lookup(P,<handle>,<kind>,<rights>)`,
  `wait(P,<handle>,<deadline>,<time>)`, `signal(P,<handle>,<bits>,<time>)` and `expire(<time>)`, the
  end of the waits whose deadline has passed;
- what a test itself writes: `send(P,<handle>,<rights>,Q,<slot>)`, a copy of a capability of P in
  the table of Q; `pages(P,<n>)`, that many pages committed at the start of the VM window of P, and
  `fill(P,<n>,<byte>)`, a byte written into each; and `sleep(P,<deadline>,<time>)`;
- a round of `joins-14`, `round()`: R creates a child into R[2] and R[3], registers N for it and
  waits on N, the child exits with 0, and R kills it, reaps it and closes its two stale
  capabilities; `rounds(<n>)` is that many of them. The output of `round()` is the result of the
  wait and the reads of `resources`; when a round before it gave another one than the first, it is
  the output of the first round that did;
- the reads of the state: `resources()`, of R and of the pools, `usages(P)`, `free_frames()`,
  `free_asids()`, `object(<pool>,<slot>)`, `scheduled(P)`, `result(P)`, what the last end of a wait
  of the thread of P wrote, `context(P)`, `progress(P)`, `space(P)`, `bytes(P,<n>)`, `watches(P)`,
  `word(<notification>)`, and `unchanged()`, whether the last of the earlier steps left every field
  as it was.

A thread that is to call and does not run is dispatched first, at the time of the call. Every step
is evaluated against its premises and what has to hold after it (`Machine.sound`); a line with a
step for which that fails gives `unsound`. An input of another form, one that names an unknown
fixture, step, process, handle, kind or right, a call of a process without a thread, and a read of
an object that is not live or of a slot beyond its pool give `malformed`. A refused step leaves the
state before it.

The `#guard`s below run one case of each vector of the file, its input and output literals of the
file, and check that inputs of another form are `malformed`. The whole file is replayed by the
driver of the vectors.
-/

@[expose] public section

namespace Krepi.SpecTests.Lifecycle.Replay

open Krepi.Spec
open Krepi.Spec.Objects (Item Kind ObjectRef Pool)
open Krepi.Spec.Lifecycle
open Krepi.Spec.Lifecycle.Witnesses (N RT R P Q M handle)
open Krepi.SpecTests.Lifecycle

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

/-- The values of the fields `fixture`, `do` and `call` of an input, which has these three alone, in
this order. -/
def fields (input : String) : Option (String × String × String) :=
  match (splitOnChar ' ' input).map keyValue with
  | [some ("fixture", f), some ("do", d), some ("call", c)] => some (f, d, c)
  | _ => none

/-- The value of a digit, decimal or lowercase hexadecimal. -/
def digit (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else none

/-- A number below $2^{\mathrm{bits}}$, in decimal without a leading zero, or in hexadecimal after
`0x`. -/
def numberBelow (bits : Nat) (s : String) : Option Nat := do
  let (base, ds) := match s.toList with
    | '0' :: 'x' :: ds => (16, ds)
    | '0' :: _ :: _ => (10, [])
    | ds => (10, ds)
  if ds.isEmpty then none
  let n ← ds.foldlM (fun a c => do
    let d ← digit c
    if d < base then some (a * base + d) else none) 0
  if n < 2 ^ bits then some n else none

/-- A 64-bit value; a time, a number that a test counts and a slot of a table are such values. -/
def u64 (s : String) : Option UInt64 := (numberBelow 64 s).map UInt64.ofNat

/-- A handle `<slot>@<generation>`. -/
def handleOf (s : String) : Option UInt64 :=
  match splitOnChar '@' s with
  | [i, g] => do
    pure (handle (.ofNat (← numberBelow 16 i)) (.ofNat (← numberBelow 48 g)))
  | _ => none

/-- The names of the references of a fixture: the processes, and the notifications of R and of its
other children. -/
def namesOf (fixture : String) : List (String × ObjectRef) :=
  match fixture with
  | "single" => [("R", (root 2).process), ("P", P)]
  | "crowd" => [("R", (root 8).process), ("P", P), ("N", N)] ++
    [1, 2, 3, 4].flatMap fun (i : Nat) =>
      [(s!"Q{i}", ⟨1, .ofNat i, 1⟩), (s!"M{i}", ⟨4, .ofNat i, 1⟩)]
  | "abi" => [("R", R), ("P", P), ("C", (inSlot 1).process), ("O", (inSlot 2).process)]
  | "peer" => [("R", R), ("P", P), ("N", N), ("Q", Q), ("M", M)]
  | _ => [("R", R), ("P", P), ("N", N)]

/-- A reference, by its name or `<pool>:<slot>:<generation>`. -/
def reference (names : List (String × ObjectRef)) (s : String) : Option ObjectRef :=
  match names.lookup s, splitOnChar ':' s with
  | some r, _ => some r
  | none, [p, i, g] => do pure ⟨← u64 p, .ofNat (← numberBelow 32 i), ← u64 g⟩
  | none, _ => none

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
  | .notification => ["signal", "wait", "grant", "revoke"]
  | _ => []

/-- A mask of rights of the kind `k`, the names of the rights joined by `+`, from the lowest bit on
and each once. -/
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
def refText (names : List (String × ObjectRef)) (r : ObjectRef) : String :=
  match names.find? (·.2 == r) with
  | some (n, _) => n
  | none => s!"{r.pool}:{r.slot}:{r.generation}"

/-- A handle `<slot>@<generation>`. -/
def handleText (h : UInt64) : String := s!"{h.toNat % 65536}@{h.toNat / 65536}"

/-- A number in hexadecimal after `0x`. -/
def hex (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)

/-- The results of a query: the reason and the code are left out when there is none and the code
is 0. -/
def statusText : Status → String
  | .state s r c _ =>
    let name (l : List String) (i : UInt64) := l.getD i.toNat (toString i)
    let state := name ["Alive", "Dying", "Dead"] s
    let reason := name ["none", "Exited", "Killed", "Faulted"] r
    s!"ok state={state}" ++ if r == 0 && c == 0 then "" else s!" reason={reason} code={c}"
  | .fault c f e a => s!"ok cause={c} flags={f} ec={hex e.toNat} address={hex a.toNat}"

/-- The results of a wait. -/
def resultsText (r : Waits.Results) : String :=
  match r.status, r.values with
  | .success, .bits b => s!"ok bits={b}"
  | .success, _ => "ok"
  | .timeout, _ => "timeout"
  | .peerClosed, _ => "peer-closed"
  | .revoked, _ => "revoked"
  | .refused _, _ => "refused"

/-- The output of a step, in the state `s` after it. -/
def text (names : List (String × ObjectRef)) (s : State) : Out → String
  | .step .noReturn => "ends"
  | .step .halt => "halt"
  | .step .again => "again"
  | .step (.plan (.release _)) => "plan=release"
  | .step (.plan (.reset _)) => "plan=reset"
  | .step (.plan (.zero _)) => "plan=zero"
  | .step .done | .done => "ok"
  | .refused e => s!"err={e.name}"
  | .failed e => s!"err={e}"
  | .status x => statusText x
  | .handle h => s!"ok {handleText h}"
  | .handles p t => s!"ok {handleText p} {handleText t}"
  | .results r => resultsText r
  | .blocks => "blocks"
  | .settled [] => "settled=-"
  | .settled l =>
    "settled=" ++ ",".intercalate (l.map fun t =>
      ((s.homeAt t.slot.toNat).map (refText names)).getD "-")

/-! ## The reads -/

/-- The usages of the quota record of the process of slot `i` for the items `l`. -/
def usagesText (s : State) (i : Nat) (l : List (String × Item)) : Option String := do
  let x ← s.table.slot? .process i
  let _ ← x.owner?
  pure (" ".intercalate (l.map fun (n, item) => s!"{n}={(x.record.get item).used}"))

/-- The five items that a creator gives its child a share of. -/
def SHARES : List (String × Item) :=
  [("child_processes", .childProcesses), ("endpoints", .endpoints),
    ("notifications", .notifications), ("committed_pages", .committedPages),
    ("loaded_pages", .loadedPages)]

/-- The number of the ASIDs that are free. -/
def freeAsids (s : State) : Nat := s.asids.countP fun a => !a.held

/-- The usages of R, those of `SHARES` and of capability slots, and of page tables when `tables`;
the free slots of the pools, the free frames and the free ASIDs. -/
def resourcesText (names : List (String × ObjectRef)) (s : State) (tables : Bool) :
    Option String := do
  let r ← names.lookup "R"
  let usages ← usagesText s r.slot.toNat (SHARES ++ [("capability_slots", .capabilitySlots)] ++
    if tables then [("page_tables", .pageTables)] else [])
  let free (n : String) (q : Pool) := s!"free_{n}={(s.table.counts q).free}"
  pure (" ".intercalate [usages, free "processes" .process, free "threads" .thread,
    free "endpoints" .endpoint, free "notifications" .notification,
    s!"free_frames={s.pool.free}", s!"free_asids={freeAsids s}"])

/-- Where a destruction stands: the phase, with the sub-step of phase 6, and whether a plan of the
process of slot `i` is in flight. -/
def progressText (s : State) (i : Nat) (p : Progress) : String :=
  let phase := match p with
    | .devices => "1"
    | .endpoints _ => "2"
    | .bindings _ => "3"
    | .notifications _ => "4"
    | .table _ => "5"
    | .asid _ => "6a"
    | .tables _ => "6b"
    | .frames => "6c"
    | .release => "6d"
    | .children => "7"
  let plan := if s.inFlight i then "given" else "none"
  s!"phase={phase} plan={plan}"

/-- Where thread slot `t` stands with the scheduler: running, ready, blocked in a wait or in a
pause, or removed, blocked with neither in either record. -/
def scheduledText (s : State) (t : Nat) : String :=
  match (s.ipc.threadAt t).run with
  | .running => if s.isCurrent t then "running" else "broken"
  | .ready => "ready"
  | .blocked =>
    let w := s.waits.waitAt t
    let x := s.ipc.waitAt t
    if w.kind == .none && w.pause.isNone && x.kind == .none && x.pause.isNone then "removed"
    else "blocked"

/-- The reads of a run. -/
def readStep (names : List (String × ObjectRef)) (m : Machine) :
    String × List String → Option String
  | ("resources", []) => resourcesText names m.state false
  | ("free_frames", []) => some s!"free_frames={m.state.pool.free}"
  | ("free_asids", []) => some s!"free_asids={freeAsids m.state}"
  | ("unchanged", []) => some (if m.state == m.prior then "unchanged" else "changed")
  | ("object", [q, i]) => do
    let x ← m.state.table.slot? (← pool q).1 (← numberBelow 32 i)
    pure <| match x.state with
      | .free => s!"state=free generation={x.generation}"
      | .allocated .kernel => s!"state=allocated generation={x.generation} owner=kernel"
      | .allocated (.process p) =>
        s!"state=allocated generation={x.generation} owner={refText names p}"
      | .retired => s!"state=retired generation={x.generation}"
  | ("word", [n]) => do
    let r ← (reference names n).filter fun r =>
      Waits.isOk (m.state.table.resolve r .notification)
    pure s!"word={(m.state.waits.notificationAt r.slot.toNat).word}"
  | (name, p :: rest) => do
    let s := m.state
    let r ← (reference names p).filter s.live
    let i := r.slot.toNat
    let t ← s.threadOf r
    match name, rest with
    | "usages", [] => usagesText s i SHARES
    | "scheduled", [] => pure (scheduledText s t)
    | "result", [] => pure (((s.waits.threadAt t).results.map (resultsText ·.results)).getD "none")
    | "context", [] =>
      let c := (s.waits.threadAt t).context
      pure (if c == .new c.elr c.sp then s!"Context::new({hex c.elr.toNat},{hex c.sp.toNat})"
        else "other")
    | "progress", [] => (s.recordAt i).progress.map (progressText s i)
    | "space", [] => (s.addressSpaces.getD i none).map fun x => s!"asid={x.asid} segment={i}"
    | "bytes", [n] => do
      let frames ← (List.range (← numberBelow 6 n)).mapM fun k =>
        ((s.spaceAt i).leafAt (WINDOW.toNat / 4096 + k)).map (·.frame)
      pure ("bytes=" ++ ",".intercalate (frames.map fun f => hex (s.contents.getD f 0)))
    | "watches", [] =>
      let l := (s.recordAt i).watches.zipIdx.filterMap fun (w, k) =>
        w.map fun w => s!"{k}:{refText names w.notification}({w.bits})"
      pure ("watches=" ++ if l.isEmpty then "-" else ",".intercalate l)
    | "lookup", [h, k, x] => do
      let (_, k) ← pool k
      match s.caps.state.lookup r (← handleOf h) k (.ofNat (← rights k x)) with
      | .ok f => pure s!"ok {refText names f.object}"
      | .error e => pure s!"err={e.name}"
    | _, _ => none
  | _ => none

/-! ## The steps -/

/-- A replay: the run, and an output that replaces every later one. -/
structure Tape where
  machine : Machine
  stuck : Option String

/-- The step of a call by the process `c` with its thread. -/
def stepBy (s : State) (names : List (String × ObjectRef)) (c : Ipc.Party) :
    String × List String → Option Act
  | ("exit", [x, t]) => do pure (exit c (← u64 x) (← u64 t))
  | ("fault", ["DataTranslation", t]) => do pure (fault c (.dataTranslation 0x1000) (← u64 t))
  | ("kill", [h, t]) => do pure (kill c (← handleOf h) (← u64 t))
  | ("kill_first", [h, t]) => do pure (killOnce c (← handleOf h) (← u64 t))
  | ("kill_held", [h, t]) => do pure (killHeld c (← handleOf h) (← u64 t))
  | ("acknowledge", [h]) => do
    pure (acknowledge (← (s.lookup c.process (← handleOf h) .kill).toOption))
  | ("reap", [h, t]) => do pure (reap c (← handleOf h) (← u64 t))
  | ("query", [h, x]) => do pure (query c (← handleOf h) (← u64 x))
  | ("watch", [h, n, b, t]) => do pure (watch c (← handleOf h) (← handleOf n) (← u64 b) (← u64 t))
  | ("spawn", [i, j]) => do
    let i ← u64 i
    if (← u64 j) == i + 1 then pure (spawn c (newborn i 0 10 5)) else none
  | ("create_notification", [h, i]) => do pure (createNotification c (← handleOf h) (← u64 i))
  | ("derive", [h, x, i]) => do
    let h ← handleOf h
    pure (derived c h (.ofNat (← rights (kindAt h) x)) (← u64 i))
  | ("close", [h]) => do pure (closing c (← handleOf h))
  | ("revoke", [h]) => do pure (revoked c (← handleOf h))
  | ("wait", [h, d, t]) => do pure (wait c (← handleOf h) (← u64 d) (← u64 t))
  | ("sleep", [d, t]) => do pure (sleep c (← u64 d) (← u64 t))
  | ("signal", [h, b, t]) => do pure (signal c (← handleOf h) (← u64 b) (← u64 t))
  | ("send", [h, x, q, i]) => do
    let h ← handleOf h
    let q ← (reference names q).filter s.live
    pure (send c.process h (.ofNat (← rights (kindAt h) x)) q (← u64 i))
  | ("pages", [n]) => do pure (pages c.process (← numberBelow 6 n))
  | ("fill", [n, b]) => do pure (fill c.process (← numberBelow 6 n) (← numberBelow 8 b))
  | _ => none
where
  kindAt (h : UInt64) : Kind := (s.caps.state.view c.process (h.toNat % 65536)).kind

/-- A round of `joins-14` and its output; the error of the first step that is refused, if any. -/
def round (names : List (String × ObjectRef)) (m : Machine) : Option (Machine × String) := do
  let r := root 4
  let t := m.now
  match spawn r (newborn 2 0 20 10) m with
  | (m, .handles p s) =>
    let child ← (m.state.lookup r.process p .kill).toOption
    let c : Ipc.Party := ⟨m.state.threadRef (← m.state.threadOf child), child⟩
    let (m, l) := m.run [watch r p (handle 4) 1 t, wait r (handle 4) 0 t, exit c 0 (t + 1),
      kill r p (t + 2), reap r p (t + 2), closing r p, closing r s]
    let bad := l.find? fun
      | .refused _ | .failed _ => true
      | _ => false
    let result := (m.state.waits.threadAt RT.slot.toNat).results.map (resultsText ·.results)
    let last := result.getD "none"
    let all ← resourcesText names m.state true
    pure (m, match bad with
      | some o => text names m.state o
      | none => s!"{last} {all}")
  | (m, o) => pure (m, text names m.state o)

/-- `n` rounds, from the output `first` of the first one, if any: each is checked, and the output of
one that is not sound, or that differs from the first, replaces the later ones. -/
def rounds (names : List (String × ObjectRef)) : Nat → Option String → Machine → Option Tape
  | 0, _, m => some ⟨m, none⟩
  | n + 1, first, m => do
    let (m, o) ← round names { m with visits := [] }
    if !m.sound then pure ⟨m, some "unsound"⟩
    else if first.any (· != o) then pure ⟨m, some o⟩
    else rounds names n (some (first.getD o)) m

/-- A step of a replay, with its output. -/
def step (names : List (String × ObjectRef)) (x : Tape) (s : String) : Option (Tape × String) := do
  let c ← call s
  let m := x.machine
  match c with
  | ("round", []) => do
    let (m, o) ← round names m
    pure (⟨m, x.stuck⟩, o)
  | ("rounds", [n]) => do pure (← rounds names (← numberBelow 7 n) none m, "ok")
  | ("expire", [t]) => do
    let (m, o) := expire (← u64 t) m
    pure (⟨m, x.stuck⟩, text names m.state o)
  | _ => (do pure (x, ← readStep names m c)) <|> do
    let (name, p :: rest) := c | none
    let p ← (reference names p).filter m.state.live
    let by_ : Ipc.Party := ⟨m.state.threadRef (← m.state.threadOf p), p⟩
    let (m, o) := (← stepBy m.state names by_ (name, rest)) m
    pure (⟨m, x.stuck⟩, text names m.state o)

/-- The output of the last step of an input, `malformed` for one that cannot be read. -/
def replay (input : String) : String :=
  (do
    let (name, earlier, last) ← fields input
    let names := namesOf name
    let first := Machine.of (← fixtures.lookup name).state
    let x ← (if earlier == "-" then [] else splitOnChar ';' earlier).foldlM
      (fun (x : Tape) s => (step names x s).map Prod.fst) (⟨first, none⟩ : Tape)
    let (x, o) ← step names x last
    pure (x.stuck.getD (if x.machine.sound then o else "unsound"))).getD "malformed"

/-! ## Representative cases -/

-- `execution-lifecycle-1.7`: everything is back after the reap but the two stale capabilities.
#guard replay "fixture=child do=exit(P,17,0);query(R,2@1,0);kill(R,2@1,0);query(R,2@1,0);\
  reap(R,2@1,0) call=resources()" ==
  "child_processes=0 endpoints=0 notifications=0 \
    committed_pages=0 loaded_pages=19 capability_slots=4 free_processes=3 \
    free_threads=7 free_endpoints=8 free_notifications=8 free_frames=32 free_asids=3"
-- `execution-lifecycle-2.3`: a capability to the thread does not hold its process back.
#guard replay "fixture=peer do=send(R,3@1,observe,Q,3);kill(R,2@1,0);reap(R,2@1,0) \
  call=lookup(Q,3@1,thread,observe)" == "err=StaleReference"
-- `execution-lifecycle-3.2`: a dead process uses nothing.
#guard replay "fixture=child do=pages(P,2);kill(R,2@1,0) call=usages(P)" ==
  "child_processes=0 endpoints=0 notifications=0 committed_pages=0 loaded_pages=0"
-- `execution-lifecycle-4.3`: the plan of the first sub-step, not acknowledged.
#guard replay "fixture=child do=kill_held(R,2@1,0);query(R,2@1,0) call=progress(P)" ==
  "phase=6a plan=given"
-- `execution-lifecycle-5.6`: a second child reads zeros in the frames of the first.
#guard replay "fixture=child do=pages(P,2);fill(P,2,0xdb);kill(R,2@1,0);reap(R,2@1,0);\
  spawn(R,5,6);pages(1:0:2,2) call=bytes(1:0:2,2)" == "bytes=0x0,0x0"
-- `execution-lifecycle-6.1`: an observer does not kill.
#guard replay "fixture=peer do=send(R,2@1,observe,Q,3) call=kill(Q,3@1,0)" == "err=PermissionDenied"
-- `execution-lifecycle-9.3`: a kill after a fault keeps the cause.
#guard replay "fixture=child do=fault(P,DataTranslation,0);kill(R,2@1,0) call=query(R,2@1,0)" ==
  "ok state=Dead reason=Faulted code=0"
-- `execution-lifecycle-10.7`: a fault after a kill has begun changes nothing.
#guard replay "fixture=child do=kill_first(R,2@1,0);fault(P,DataTranslation,0) call=unchanged()" ==
  "unchanged"
-- `joins-1.4`: an exit ends the wait of the owner.
#guard replay "fixture=notified do=watch(R,2@1,4@1,1,0);wait(R,4@1,0,0);exit(P,37,1) \
  call=result(R)" == "ok bits=1"
-- `joins-2.5`: no status after the reap.
#guard replay "fixture=notified do=exit(P,0xfffffff7,0);query(R,2@1,0);kill(R,2@1,0);\
  reap(R,2@1,0) call=query(R,2@1,0)" == "err=StaleReference"
-- `joins-3.4`: a kill ends the wait of the owner.
#guard replay "fixture=peer do=send(R,2@1,control,Q,3);watch(R,2@1,4@1,1,0);wait(R,4@1,0,0);\
  kill(Q,3@1,1) call=result(R)" == "ok bits=1"
-- `joins-4.2`: the registration of the owner.
#guard replay "fixture=notified do=watch(R,2@1,4@1,1,0) call=watches(P)" == "watches=0:N(1)"
-- `joins-5.5`: the deadline comes before an exit at the same time.
#guard replay "fixture=notified do=watch(R,2@1,4@1,1,0);wait(R,4@1,10,0);expire(10);exit(P,3,10) \
  call=result(R)" == "timeout"
-- `joins-6.8`: a result stays through a later deadline and a kill.
#guard replay "fixture=peer do=send(R,2@1,control,Q,3);watch(R,2@1,4@1,1,0);wait(R,4@1,10,0);\
  exit(P,3,9);expire(10);kill(Q,3@1,11) call=result(R)" == "ok bits=1"
-- `joins-10.12`: a registration does not reach the next process of the slot.
#guard replay "fixture=notified do=watch(R,2@1,4@1,1,0);wait(R,4@1,0,0);exit(P,0,1);\
  kill(R,2@1,2);reap(R,2@1,2);spawn(R,5,6);watch(R,2@1,4@1,1,2);exit(1:0:2,0,3) call=word(N)" ==
  "word=0"
-- `joins-12.10`: the registration of a dead observer, and its place again.
#guard replay "fixture=peer do=send(R,2@1,observe,Q,3);watch(Q,3@1,2@1,1,0);kill(R,5@1,0);\
  reap(R,5@1,0);create_notification(R,0@1,7);watch(R,2@1,4@1,1,0);watch(R,2@1,7@1,2,0) \
  call=watches(P)" == "watches=0:N(1),1:4:1:2(2)"
-- `joins-13.7`: a registration does not reach the next notification of the slot.
#guard replay "fixture=peer do=send(R,2@1,observe,Q,3);watch(Q,3@1,2@1,1,0);close(Q,2@1);\
  create_notification(Q,0@1,2);exit(P,0,1) call=word(4:1:2)" == "word=0"
-- `joins-14.2`: a second round gives what the first one gave.
#guard replay "fixture=root do=rounds(1) call=round()" ==
  "ok bits=1 child_processes=0 endpoints=0 notifications=1 \
    committed_pages=0 loaded_pages=19 capability_slots=3 page_tables=32 free_processes=3 \
    free_threads=7 free_endpoints=8 free_notifications=7 free_frames=32 free_asids=3"
-- `joins-failures-2.8`: a registration with a dying process signals at once.
#guard replay "fixture=peer do=send(R,2@1,control,Q,3);send(R,2@1,observe,Q,4);\
  send(R,4@1,wait,Q,5);send(R,4@1,signal,Q,6);watch(Q,3@1,2@1,1,0);watch(Q,4@1,2@1,1,0);\
  watch(Q,4@1,5@1,1,0);kill_first(R,2@1,0);watch(Q,4@1,6@1,1,0) call=word(N)" == "word=1"
-- `joins-failures-3.7`: a holder of CONTROL that is not the owner does not reap.
#guard replay "fixture=peer do=send(R,2@1,observe,Q,3);send(R,2@1,control,Q,4);query(Q,3@1,0);\
  watch(Q,3@1,2@1,1,0);kill(Q,3@1,0);reap(Q,3@1,0);query(Q,4@1,0);watch(Q,4@1,2@1,1,0) \
  call=reap(Q,4@1,0)" == "err=NotOwner"
-- `joins-failures-6.5`: a second registration adds its bits.
#guard replay "fixture=notified do=watch(R,2@1,4@1,1,0);watch(R,2@1,4@1,2,0);exit(P,0,1) \
  call=word(N)" == "word=3"
-- `joins-failures-9.4`: the fourth observer.
#guard replay "fixture=crowd do=watch(Q1,3@1,2@1,1,0);watch(Q2,3@1,2@1,1,0);\
  watch(Q3,3@1,2@1,1,0) call=watch(Q4,3@1,2@1,1,0)" == "err=WatchCapacity"
-- `joins-failures-13.2`: no reap before the process is dead.
#guard replay "fixture=peer do=exit(P,4,0) call=reap(R,2@1,0)" == "err=InvalidState"
-- `objects-lifecycle-1.2`: a dying child counts against the limit.
#guard replay "fixture=single do=exit(P,0,0) call=spawn(R,5,6)" == "err=QuotaExceeded"
-- `objects-lifecycle-2.3`: no reap after an exit alone.
#guard replay "fixture=child do=exit(P,23,0);query(R,2@1,0) call=reap(R,2@1,0)" ==
  "err=InvalidState"
-- `objects-lifecycle-3.5`: a signal after the kill of the waiter stays in the word.
#guard replay "fixture=notified do=send(R,4@1,wait,P,2);wait(P,2@1,100,0);kill(R,2@1,10);\
  signal(R,4@1,1,20) call=word(N)" == "word=1"
-- `objects-lifecycle-4.3`: a kill of the owner of a notification ends the wait on it.
#guard replay "fixture=peer do=send(Q,2@1,wait,P,2);wait(P,2@1,0,0);kill(R,5@1,1) call=result(P)" ==
  "peer-closed"
-- `objects-lifecycle-5.2`: neither pages nor a capability hold a reap back.
#guard replay "fixture=peer do=pages(P,2);send(R,2@1,observe,Q,3);kill(R,2@1,0) \
  call=reap(R,2@1,0)" == "ok"
-- `objects-lifecycle-6.5`: a killed waiter does not run again.
#guard replay "fixture=notified do=send(R,4@1,wait,P,2);wait(P,2@1,0,0);kill(R,2@1,1);\
  signal(R,4@1,1,2) call=scheduled(P)" == "removed"
-- `objects-lifecycle-7.6`: an exit after a completed wait.
#guard replay "fixture=peer do=send(Q,2@1,wait,P,2);wait(P,2@1,0,0);kill(R,5@1,1);exit(P,7,2);\
  kill(R,2@1,3) call=query(R,2@1,0)" == "ok state=Dead reason=Exited code=7"
-- `cx-18.3`: the saved context of an ended thread.
#guard replay "fixture=child do=exit(P,0,0) call=context(P)" ==
  "Context::new(0x4020000000,0x4020200000)"
-- `cx-29.7`: the initial context of the next thread of the slot.
#guard replay "fixture=notified do=send(R,4@1,wait,P,2);wait(P,2@1,0,0);kill(R,2@1,1);\
  reap(R,2@1,1);spawn(R,5,6);query(R,2@1,0) call=context(1:0:2)" ==
  "Context::new(0x4020000000,0x4020200000)"
-- `activations-dying-owner.2`: the thread of a dying process.
#guard replay "fixture=child do=kill_first(R,2@1,0) call=scheduled(P)" == "removed"
-- `activations-dead-owner.2`: the thread of a dead process.
#guard replay "fixture=child do=kill(R,2@1,0) call=scheduled(P)" == "removed"
-- `abi-lifecycle-1.3`: a process that queries itself after its sleep.
#guard replay "fixture=abi do=query(C,2@1,0);sleep(P,100,0);query(C,2@1,0);expire(100) \
  call=query(P,0@1,0)" == "ok state=Alive"
-- `abi-lifecycle-3.4`: a kill with CONTROL alone.
#guard replay "fixture=abi do=derive(C,2@1,control,4);query(C,4@1,0);kill(C,4@1,0) \
  call=query(C,2@1,0)" == "ok state=Dead reason=Killed code=0"
-- `abi-authority-1.6`: the calls of another process on its own table.
#guard replay "fixture=abi do=query(O,2@1,0);close(O,2@1);revoke(O,2@1);kill(O,2@1,0);\
  derive(O,2@1,observe,4) call=query(C,2@1,0)" == "ok state=Alive"
-- `abi-authority-2.2`: a query with OBSERVE alone.
#guard replay "fixture=abi do=derive(C,2@1,observe,4) call=query(C,4@1,0)" == "ok state=Alive"
-- `abi-authority-4.3`: a query beside a full table.
#guard replay "fixture=abi do=derive(C,2@1,observe,0);derive(C,2@1,observe,1);\
  derive(C,2@1,observe,4);derive(C,2@1,observe,5);derive(C,2@1,observe,6);\
  derive(C,2@1,observe,7);derive(C,2@1,observe,4);derive(C,2@1,observe,8) call=query(C,2@1,0)" ==
  "ok state=Alive"
-- `abi-lifecycle-2.11`: a query through the second capability of a slot.
#guard replay "fixture=abi do=derive(C,2@1,observe+control+grant+revoke+create,4);\
  derive(C,4@1,observe,5);close(C,4@1);query(C,4@1,0);query(C,5@1,0);revoke(C,2@1);\
  query(C,5@1,0);query(C,2@1,0);derive(C,2@1,observe,4);close(C,5@1) call=query(C,4@2,0)" ==
  "ok state=Alive"

/-- Inputs that `replay` refuses: a piece that is no field, the fields in another order, an unknown
fixture, step, process, handle and cause, a number with a leading zero, a right twice, two slots of
a creation that are not next to each other, an argument too many, a process without a thread, and
reads of an object that is gone, of a slot beyond the pool and of the progress of a process that is
alive. -/
def malformed : List String :=
  ["fixture=child garbage do=- call=resources()", "do=- fixture=child call=resources()",
    "fixture=other do=- call=resources()", "fixture=child do=- call=stop(R,2@1,0)",
    "fixture=child do=- call=kill(Q,2@1,0)", "fixture=child do=- call=kill(R,2,0)",
    "fixture=child do=- call=fault(P,Other,0)", "fixture=child do=- call=exit(P,017,0)",
    "fixture=child do=- call=derive(R,2@1,grant+grant,5)",
    "fixture=child do=- call=spawn(R,5,7)", "fixture=child do=- call=kill(R,2@1,0,0)",
    "fixture=child do=kill(R,2@1,0);reap(R,2@1,0) call=exit(P,0,0)",
    "fixture=child do=kill(R,2@1,0);reap(R,2@1,0) call=scheduled(P)",
    "fixture=child do=- call=word(N)", "fixture=child do=- call=object(process,4)",
    "fixture=child do=- call=progress(P)", "fixture=child do=- call="]
#guard malformed.all (replay · == "malformed")

end Krepi.SpecTests.Lifecycle.Replay
