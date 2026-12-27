module

public import Krepi.SpecTests.Vm.Builder
public meta import Krepi.SpecTests.Vm.Builder

/-!
# VM: the replay of the vectors

`replay` runs one line of `verification/vectors/memory/vm.vectors` through the specification of the
`vm` component and gives its output in the notation of `docs/domains/memory/vm/contract.md`, Legacy
test vectors: addresses and bytes as `0x` and lowercase hexadecimal digits, counts and the numbers
of frames in decimal, and an error as `err=<error>`. The driver of the vectors calls it with the
input field of each line and compares its output with the expected one, so an output is written in
the canonical form of the file.

An input is `pool=<n> vm_regions=<n> cap=<n> limit=<n> do=<steps> call=<step>`: the frames of the
page pool, the rows of a region table, `vm_page_cap` and the limit of committed VM pages of the
processes A and B, which the root has created and which have no region; the earlier steps of the
test joined by `;`, or `-`, run in order, their outputs dropped; and the step of the case. A step is
`<name>(<arguments>)`, with A or B for the process:

- the operations with the execution and the `acknowledge` of each of their plans, up to the result:
  `reserve(X,<address>,<pages>)`, which gives `ok start=<address>`, `commit(X,<address>,<pages>)`
  and `revoke(X)`, the calls of `revoke_step`, each of which gives `ok`;
- the parts of an operation: `release_first(X,<address>)` and `revoke_first(X)`, one call of
  `release` or of `revoke_step` alone; `acknowledge(X)`, of the plan in flight, which is executed
  unless `execute` has done it; and `finish(X)`, everything from the plan in flight up to the
  result, with the calls that continue the operation after `Again`. The output of the first three is
  what the entry gives: `plan=map(<address>,<frame>,<kind>)`, `plan=unmap(<address>)`,
  `plan=zero(<frame>)`, `again` or `ok`;
- what a test writes, each of which gives `ok`: `fill(X,<address>,<pages>,<byte>)`, the bytes of
  committed pages; `execute(X)`, the execution of the plan in flight without its `acknowledge`; and
  `reset(X)`, the reset of the lower tables of the process in its destruction;
- the reads: `free()`, the free frames, `ok <n>`; `usage(X)`, the usage of committed VM pages,
  `usage=<n>`; `frames(X,<address>,<pages>)`, the frames that map the pages, `frames=<frame>,...`,
  `none` for a page that is not mapped; `bytes(<frame>)`, `bytes=<byte>`; `region(X,<address>)`, the
  region that starts there, `pages=<n> count=<n> phase=<live or pending>` or `none`; `chain(X)`, the
  frames of the committed chain from its head, `frames=<frame>,...`, or `frames=-` for an empty one;
  and `unchanged()`, whether the state and the memory are those before the last of the earlier
  steps, `unchanged` or `changed`.

`frames` and `bytes` read the memory that the executed plans have left (`Machine`), and not the
state, which takes the effect of a plan with its `acknowledge`. A step after which the two disagree
gives `misaligned`, and an operation of more than `MOST` steps `unfinished`; no vector has such a
step. A refused step leaves the state before it.

An input of another form gives `malformed`: a field that is unknown, missing, twice or in another
place, a number that is not written in the canonical form of its kind, an unknown step or process, a
wrong number of arguments, a `fill` or a `frames` at an address within a page, of no page or of more
than 512, a `fill` of a page that the process cannot write, an `execute`, a `finish` or a `reset`
that the state does not admit, `bytes` of a frame that the pool does not have, and `unchanged`
without an earlier step.

The `#guard`s below run one case or more of each vector of the file, their inputs and outputs
literals of the file, and check that inputs of another form are `malformed`. The driver of the
vectors replays the whole file.
-/

@[expose] public section

namespace Krepi.SpecTests.Vm.Replay

open Krepi.Spec.Vm
open Krepi.Spec.Vm.Witnesses (P Q)
open Krepi.Spec.Objects (ObjectRef)
open Krepi.SpecTests.Vm

/-! ## Writing the output -/

/-- An address or a byte in hexadecimal after `0x`. -/
def hex (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)

/-- The texts joined by `,`. -/
def joined (texts : List String) : String := ",".intercalate texts

/-- What an entry gives. -/
def stepText : Step → String
  | .plan (.map address frame kind) => s!"plan=map({hex address},{frame},{kind.name})"
  | .plan (.unmap address) => s!"plan=unmap({hex address})"
  | .plan (.zero frame) => s!"plan=zero({frame})"
  | .again => "again"
  | .done => "ok"

/-- What ends a step that fails. -/
def faultText : Fault → String
  | .refused e => s!"err={e.name}"
  | .misaligned => "misaligned"
  | .unfinished => "unfinished"

/-- A region, or none. -/
def regionText : Option Region → String
  | some r =>
    let phase := match r.phase with
      | .live => "live"
      | .pending _ => "pending"
    s!"pages={r.pages} count={r.count} phase={phase}"
  | none => "none"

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

/-- A count or the number of a frame, in decimal, below $2^{64}$, as `toString` writes it. -/
def count (s : String) : Option Nat :=
  (digits 10 s.toList).filter fun n => n < 2 ^ 64 && toString n == s

/-- An address or a byte, in hexadecimal, below $2^{64}$, as `hex` writes it. -/
def value (s : String) : Option Nat :=
  match s.toList with
  | '0' :: 'x' :: ds => (digits 16 ds).filter fun n => n < 2 ^ 64 && hex n == s
  | _ => none

/-- A process by its name: A has process slot 0 and B slot 1. -/
def process : String → Option ObjectRef
  | "A" => some P
  | "B" => some Q
  | _ => none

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

/-- The parts of an input: the numbers of its fixture, its earlier steps and the step of the
case. -/
structure Case where
  pool : UInt32
  rows : UInt32
  cap : UInt32
  limit : UInt32
  earlier : List String
  call : String

/-- A number of the fixture, which fits a field of the capacity record. -/
def field (s : String) : Option UInt32 := ((count s).filter (· < 2 ^ 32)).map UInt32.ofNat

/-- The parts of an input, which has its six fields alone, in their order. -/
def fields (input : String) : Option Case :=
  match (splitOnChar ' ' input).map keyValue with
  | [some ("pool", pool), some ("vm_regions", rows), some ("cap", cap), some ("limit", limit),
      some ("do", earlier), some ("call", call)] => do
    pure ⟨← field pool, ← field rows, ← field cap, ← field limit,
      if earlier == "-" then [] else splitOnChar ';' earlier, call⟩
  | _ => none

/-! ## The steps -/

/-- The output of a step from what it gives: the machine after it with the text of its result, or
the machine before it with the text of what ended it. -/
def out (m : Machine) (r : Except Fault (Machine × α)) (text : α → String) : Machine × String :=
  match r with
  | .ok (m', a) => (m', text a)
  | .error e => (m, faultText e)

/-- The output of an operation with everything up to its result. -/
def outDone (m : Machine) (r : Except Fault Machine) : Machine × String :=
  out m (r.map fun m' => (m', ())) fun _ => "ok"

/-- The entries of the component on the machine `m`, alone or up to the result. -/
def entryStep (m : Machine) : String × List String → Option (Machine × String)
  | ("reserve", [x, a, n]) => do
    let p ← process x
    let r := m.state.reserve p (.ofNat (← value a)) (.ofNat (← count n)) false
    pure (out m (m.give p r) fun start => s!"ok start={hex start.toNat}")
  | ("commit", [x, a, n]) => do
    let p ← process x
    let a ← value a
    let n ← count n
    pure (outDone m (m.complete p (·.commit p (.ofNat a) (.ofNat n) false)))
  | ("revoke", [x]) => do
    let p ← process x
    pure (outDone m (m.complete p (·.revokeStep p)))
  | ("release_first", [x, a]) => do
    let p ← process x
    pure (out m (m.give p (m.state.release p (.ofNat (← value a)) false)) stepText)
  | ("revoke_first", [x]) => do
    let p ← process x
    pure (out m (m.give p (m.state.revokeStep p)) stepText)
  | ("acknowledge", [x]) => do
    pure (out m (m.acknowledge (← process x)) stepText)
  | ("finish", [x]) => do
    pure (outDone m (← m.finish (← process x)))
  | _ => none

/-- Whether the `pages` pages from `address` are a range that a write or a read of a test takes. -/
def isRange (address pages : Nat) : Bool := address % 4096 == 0 && 1 ≤ pages && pages ≤ 512

/-- What a test writes. -/
def writeStep (m : Machine) : String × List String → Option (Machine × String)
  | ("fill", [x, a, n, b]) => do
    let p ← process x
    let a ← value a
    let n ← count n
    let b ← value b
    if !isRange a n || 256 ≤ b then none
    else
      let m ← (List.range n).foldlM (fun (m : Machine) k => m.fill p (a / 4096 + k) b) m
      pure (m, "ok")
  | ("execute", [x]) => do pure (← m.execute (← process x), "ok")
  | ("reset", [x]) => do pure (← m.reset (← process x), "ok")
  | _ => none

/-- The reads, on the machine `m` and, for `unchanged`, on that before the last of the earlier
steps, if there is one. -/
def readStep (last : Option Machine) (m : Machine) : String × List String → Option String
  | ("free", []) => some s!"ok {m.state.pool.free}"
  | ("usage", [x]) => do
    let i := (← process x).slot.toNat
    pure s!"usage={((m.state.recordAt i).get .committedPages).ordinary.toNat}"
  | ("frames", [x, a, n]) => do
    let p ← process x
    let a ← value a
    let n ← count n
    let frame (k : Nat) : String :=
      ((m.leafAt p (a / 4096 + k)).map fun l => toString l.frame).getD "none"
    if !isRange a n then none
    else pure s!"frames={joined ((List.range n).map frame)}"
  | ("bytes", [f]) => do
    pure s!"bytes={hex (← m.bytes[← count f]?)}"
  | ("region", [x, a]) => do
    let i := (← process x).slot.toNat
    pure (regionText ((m.state.spaceAt i).head.startingAt (← value a)))
  | ("chain", [x]) => do
    let chain := m.state.pool.chainAt (← process x).slot.toNat
    pure ("frames=" ++ if chain.isEmpty then "-" else joined (chain.map (toString ·.frame)))
  | ("unchanged", []) => do
    pure (if m == (← last) then "unchanged" else "changed")
  | _ => none

/-- A step on the machine `m`, with that before the last of the earlier steps: the machine after it
and its output. -/
def step (last : Option Machine) (m : Machine) (text : String) : Option (Machine × String) := do
  let c ← call text
  entryStep m c <|> writeStep m c <|> (readStep last m c).map (m, ·)

/-- The machines before and after the last of the earlier steps, from that of the fixture. -/
def run (first : Machine) (steps : List String) : Option (Option Machine × Machine) :=
  steps.foldlM (fun (last, m) text => do
    let (m', _) ← step last m text
    pure (some m, m')) (none, first)

/-- The output of the last step of an input, `malformed` for one that cannot be read. -/
def replay (input : String) : String :=
  (do
    let c ← fields input
    let first ← setup c.pool c.rows c.cap c.limit 0
    let (last, m) ← run (.of first) c.earlier
    let (_, o) ← step last m c.call
    pure o).getD "malformed"

/-! ## Representative cases -/

-- `vm-1.6`: the frames of the second process.
#guard replay "pool=8 vm_regions=8 cap=8 limit=8 do=reserve(A,0x4040000000,2);\
  commit(A,0x4040000000,2);reserve(B,0x4040000000,2);commit(B,0x4040000000,2) \
  call=frames(B,0x4040000000,2)" == "frames=2,3"

-- `vm-1.14`: the return of the first frame, and the plan of the second page.
#guard replay "pool=8 vm_regions=8 cap=8 limit=8 do=reserve(A,0x4040000000,2);\
  commit(A,0x4040000000,2);reserve(B,0x4040000000,2);commit(B,0x4040000000,2);\
  fill(A,0x4040000000,2,0xa5);fill(B,0x4040000000,2,0xb6);release_first(A,0x4040000000);\
  acknowledge(A) call=acknowledge(A)" == "plan=unmap(0x4040001000)"

-- `vm-1.23`: the two frames again, that which returned last on the first page.
#guard replay "pool=8 vm_regions=8 cap=8 limit=8 do=reserve(A,0x4040000000,2);\
  commit(A,0x4040000000,2);reserve(B,0x4040000000,2);commit(B,0x4040000000,2);\
  fill(A,0x4040000000,2,0xa5);fill(B,0x4040000000,2,0xb6);release_first(A,0x4040000000);\
  acknowledge(A);acknowledge(A);acknowledge(A);acknowledge(A);reserve(A,0x4040000000,2);\
  commit(A,0x4040000000,2) call=frames(A,0x4040000000,2)" == "frames=1,0"

-- `vm-2.3`: a commit of 513 pages without a region.
#guard replay "pool=8 vm_regions=8 cap=8 limit=3 do=reserve(A,0x4040000000,0) \
  call=commit(A,0x4040000000,513)" == "err=Length"

-- `vm-2.16`: the refusal of a commit beyond the limit changes nothing.
#guard replay "pool=8 vm_regions=8 cap=8 limit=3 do=reserve(A,0x4040000000,0);\
  commit(A,0x4040000000,513);reserve(A,0x4040000001,1);reserve(A,0x4080000000,1);\
  reserve(A,0x407ffff000,2);reserve(A,0x4040000000,2);commit(A,0x4040000000,2);\
  reserve(A,0x4040001000,1);reserve(A,0x4040002000,2);commit(A,0x4040002000,2) \
  call=unchanged()" == "unchanged"

-- `vm-3.4`: a second process finds no free frame.
#guard replay "pool=16 vm_regions=8 cap=16 limit=16 do=reserve(A,0x4040000000,16);\
  commit(A,0x4040000000,16);reserve(B,0x4040000000,1) call=commit(B,0x4040000000,1)" ==
  "err=OutOfPages"

-- `vm-3.13`: a ninth region in a table of 8 rows.
#guard replay "pool=16 vm_regions=8 cap=16 limit=16 do=reserve(A,0x4040000000,1);\
  reserve(A,0x4040001000,1);reserve(A,0x4040002000,1);reserve(A,0x4040003000,1);\
  reserve(A,0x4040004000,1);reserve(A,0x4040005000,1);reserve(A,0x4040006000,1);\
  reserve(A,0x4040007000,1) call=reserve(A,0x4040008000,1)" == "err=RegionTableFull"

-- `vm-4.6`: the bytes of a committed page after a refused commit.
#guard replay "pool=2 vm_regions=8 cap=8 limit=8 do=reserve(A,0x4040000000,2);\
  commit(A,0x4040000000,2);fill(A,0x4040000000,2,0x5a);reserve(A,0x4040002000,1);\
  commit(A,0x4040002000,1) call=bytes(0)" == "bytes=0x5a"

-- `vm-authority-5.1`: the address 0 is a placement by the kernel.
#guard replay "pool=8 vm_regions=8 cap=8 limit=4 do=- call=reserve(A,0x0,1)" ==
  "ok start=0x4040000000"

-- `vm-authority-5.6`: a range whose end does not fit 64 bits.
#guard replay "pool=8 vm_regions=8 cap=8 limit=4 do=reserve(A,0x4040000001,1);\
  reserve(A,0x4040000000,0) call=reserve(A,0x4040000000,18446744073709551615)" == "err=Window"

-- `vm-failures-2.5`: a `reserve` while the first plan of a release is held.
#guard replay "pool=8 vm_regions=8 cap=8 limit=4 do=reserve(A,0x4040000000,2);\
  commit(A,0x4040000000,2);release_first(A,0x4040000000) call=reserve(A,0x4040002000,1)" ==
  "err=InvalidState"

-- `vm-failures-2.6`: the commit in the region, whose release is pending.
#guard replay "pool=8 vm_regions=8 cap=8 limit=4 do=reserve(A,0x4040000000,2);\
  commit(A,0x4040000000,2);release_first(A,0x4040000000);reserve(A,0x4040002000,1) \
  call=commit(A,0x4040000000,1)" == "err=Pending"

-- `vm-failures-3.2`: the first plan executed and not acknowledged: the frame keeps its bytes.
#guard replay "pool=8 vm_regions=8 cap=8 limit=4 do=reserve(A,0x4040000000,2);\
  commit(A,0x4040000000,2);fill(A,0x4040000000,2,0xde);release_first(A,0x4040000000);execute(A) \
  call=bytes(0)" == "bytes=0xde"

-- `vm-failures-3.6`: the release completes from the first.
#guard replay "pool=8 vm_regions=8 cap=8 limit=4 do=reserve(A,0x4040000000,2);\
  commit(A,0x4040000000,2);fill(A,0x4040000000,2,0xde);release_first(A,0x4040000000);execute(A) \
  call=finish(A)" == "ok"

-- `vm-failures-3.8`: the same plan not executed.
#guard replay "pool=8 vm_regions=8 cap=8 limit=4 do=reserve(A,0x4040000000,2);\
  commit(A,0x4040000000,2);fill(A,0x4040000000,2,0xde);release_first(A,0x4040000000) \
  call=bytes(0)" == "bytes=0xde"

-- `vm-failures-4.1`: a revocation begins with the frame taken last.
#guard replay "pool=8 vm_regions=8 cap=8 limit=4 do=reserve(A,0x4040000000,2);\
  commit(A,0x4040000000,2);reserve(B,0x4040000000,1);commit(B,0x4040000000,1);\
  fill(B,0x4040000000,1,0xf3);reset(A) call=revoke_first(A)" == "plan=zero(1)"

-- `vm-failures-4.6`: the page of the other process after it.
#guard replay "pool=8 vm_regions=8 cap=8 limit=4 do=reserve(A,0x4040000000,2);\
  commit(A,0x4040000000,2);reserve(B,0x4040000000,1);commit(B,0x4040000000,1);\
  fill(B,0x4040000000,1,0xf3);reset(A);revoke_first(A);finish(A) call=bytes(2)" == "bytes=0xf3"

/-- Inputs that `replay` refuses: a piece that is no field, an unknown field, a field twice, one
missing, one in another place and a space too many; a number that does not fit its field, an address
in decimal, with a leading zero and in uppercase, and a count in hexadecimal and with a leading
zero; an unknown step and an unknown process, an argument missing and one too many, a step without
its last parenthesis and an empty one; a `fill` of a page that is not committed, `execute`, `finish`
and `reset` where they cannot run, a frame beyond the pool and `unchanged` without an earlier
step. -/
def malformed : List String :=
  ["pool=8 vm_regions=8 cap=8 limit=3 garbage do=- call=free()",
    "pool=8 vm_regions=8 cap=8 limit=3 key=value do=- call=free()",
    "pool=8 vm_regions=8 cap=8 limit=3 do=- do=- call=free()",
    "pool=8 vm_regions=8 cap=8 do=- call=free()",
    "vm_regions=8 pool=8 cap=8 limit=3 do=- call=free()",
    "pool=8  vm_regions=8 cap=8 limit=3 do=- call=free()",
    "pool=4294967296 vm_regions=8 cap=8 limit=3 do=- call=free()"] ++
  ["reserve(A,1,1)", "reserve(A,0x04040000000,1)", "reserve(A,0x407FFFF000,1)",
    "reserve(A,0x4040000000,0x1)", "reserve(A,0x4040000000,01)", "grow(A,1)", "usage(C)",
    "reserve(A,0x4040000000)", "free(A)", "free(", "", "fill(A,0x4040000000,1,0x5a)", "execute(A)",
    "finish(A)", "bytes(8)", "unchanged()"].map
      ("pool=8 vm_regions=8 cap=8 limit=3 do=- call=" ++ ·) ++
  ["pool=8 vm_regions=8 cap=8 limit=3 do=reset(A) call=reset(A)",
    "pool=8 vm_regions=8 cap=8 limit=3 do=free(); call=free()"]
#guard malformed.all (replay · == "malformed")
-- The input that they change is read.
#guard replay "pool=8 vm_regions=8 cap=8 limit=3 do=- call=free()" == "ok 8"

end Krepi.SpecTests.Vm.Replay
