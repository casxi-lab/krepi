module

public import Krepi.Spec.Context.Results
public meta import Krepi.Spec.Context.Results

/-!
# Replay of the context vectors

`replay` answers one line of
`verification/vectors/boot-platform/context.vectors` through the
specification: it reads the input in the vector notation of the component's
`specification.md`, runs the call that it names and writes the output in
the notation of the contract's `Legacy test vectors` section, in its
canonical form, so that `cargo xtask formal vectors` compares it with the
expected output as text. The expected outputs are the literals of the vector
file; nothing here computes them.

An input is fields separated by single spaces, of which a case gives those
that its call reads, in this order and each once:

- `context=` the saved context of the test: `new(<entry>,<sp>)`, the
  context of `Context::new`, followed by `;` and `<field>=<value>` for each
  field that the test writes, in the order of the test; a field is a name
  of the layout, and the value of `x` or `q` a list;
- `code=` and `stack=` the code range and the stack range,
  `<start>+<length>`, that the test gives `Bounds::new`;
- `do=` the earlier calls of the test on the context, each `validate` or a
  write entry, joined by `;`, each run on the context that the calls before
  it left;
- `call=` the call of the case.

So `new` and `layout` read `call=` alone, `value` and `copy` `context=` and
`call=`, and `validate` and the write entries `context=`, `code=`,
`stack=`, `do=` when the case has earlier calls, and `call=`. A value is
`0x` and lowercase hexadecimal digits without a leading zero, zero as
`0x0`, and fits in 64 bits or, for a vector register, in 128; a list is
the values of `x0` to `x30` or of `q0` to `q31` joined by `,`, where
`<value>*<n>` stands for a run of `n` equal values, `n` at least 2 and
written in decimal without a leading zero, and the canonical form writes
every run of at least 2 equal values so.

A call is `new(<entry>,<sp>)`, `Context::new`; `validate`, `Bounds::new` on
`code=` and `stack=` and then `validate` of the context with the bounds;
`set_return_values(<x0>,<x1>)` and
`set_return_registers(<x0>,<x1>,<x2>,<x3>,<x4>,<x5>)`, `Bounds::new` and then
the entry on the context; `layout`, the layout of the context; `value`, the
context as a value; and `copy`, a copy of the context, after which the test
sets the vector registers, FPCR and FPSR of the original to 0. The output is
`ok`, followed by its fields, or `err=<error>`, with the error of
`Bounds::new` when it refuses the ranges and otherwise that of the entry:
`new`, `value` and a write entry that succeeds give the context, `x=`,
`sp=`, `elr=`, `spsr=`, `tpidr=`, `tpidrro=`, `q=`, `fpcr=` and `fpsr=`;
`layout` gives `size=` and `align=` and the offset of each field by its
name, with `q_bytes=`, the bytes of the vector registers, after that of `q`,
all in decimal; `copy` gives `original.q=`, `original.fpcr=`,
`original.fpsr=`, `copy.q=`, `copy.fpcr=` and `copy.fpsr=`; `validate` gives
nothing after `ok`. An input that cannot be read gives `malformed`: the
whole input is read before any call is made, the earlier calls and the call
of the case among it, so this holds also when `Bounds::new` refuses its
ranges. The inputs that can be read are those that the host tests of the
component read.
-/

@[expose] public section

namespace Krepi.SpecTests.Context.Replay

open Krepi.Spec.Context

/-! ## Reading the input -/

/-- The pieces of `s` between the characters `c`. -/
def splitOnChar (c : Char) (s : String) : List String :=
  let rec go : List Char → List Char → List String
    | [], acc => [String.ofList acc.reverse]
    | x :: rest, acc => if x == c then String.ofList acc.reverse :: go rest [] else go rest (x :: acc)
  go s.toList []

/-- The key and the value of `key=value`, split at the first `=`. -/
def keyValue (f : String) : Option (String × String) :=
  match f.toList.span (· != '=') with
  | (key, '=' :: value) => some (String.ofList key, String.ofList value)
  | _ => none

/-- The fields `key=value` of an input, in their order, or none when a piece
between two spaces is not a field. -/
def fields (input : String) : Option (List (String × String)) :=
  (splitOnChar ' ' input).mapM keyValue

/-- The value of the field `key`. -/
def field (fs : List (String × String)) (key : String) : Option String :=
  (fs.find? (·.1 == key)).map (·.2)

/-- The value of a lowercase hexadecimal digit. -/
def hexDigit (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else none

/-- A value written as `0x` and lowercase hexadecimal digits without a leading
zero, zero as `0x0`. -/
def hexValue (s : String) : Option Nat :=
  match s.toList with
  | '0' :: 'x' :: '0' :: _ :: _ => none
  | '0' :: 'x' :: digits@(_ :: _) => digits.foldlM (fun acc c => (hexDigit c).map (acc * 16 + ·)) 0
  | _ => none

/-- A count written in decimal digits without a leading zero. -/
def decimal (s : String) : Option Nat :=
  match s.toList with
  | '0' :: _ :: _ => none
  | digits@(_ :: _) =>
    digits.foldlM (fun acc c => if c.isDigit then some (acc * 10 + (c.toNat - '0'.toNat)) else none) 0
  | [] => none

/-- A 64-bit value. -/
def value64 (s : String) : Option UInt64 := do
  let n ← hexValue s
  if n < 2 ^ 64 then some (UInt64.ofNat n) else none

/-- A 128-bit value, a vector register. -/
def value128 (s : String) : Option (BitVec 128) := do
  let n ← hexValue s
  if n < 2 ^ 128 then some (BitVec.ofNat 128 n) else none

/-- A list of exactly `n` values joined by `,`, where `<value>*<k>` is a run of
`k`; a list is refused as soon as it holds more than `n` values. -/
def vector (read : String → Option α) (n : Nat) (s : String) : Option (Vector α n) := do
  let l ← (splitOnChar ',' s).foldlM (init := []) fun acc item => do
    let (v, k) ← match splitOnChar '*' item with
      | [v] => some (v, 1)
      | [v, count] => do let k ← decimal count; if k < 2 then none else some (v, k)
      | _ => none
    if n < acc.length + k then none
    let a ← read v
    pure (acc ++ List.replicate k a)
  if h : l.length = n then some ⟨l.toArray, by simpa using h⟩ else none

/-- A call `<entry>(<arguments>)` or `<entry>`: the entry and its arguments,
none for `<entry>` and one empty argument for `<entry>()`. -/
def parseCall (s : String) : Option (String × List String) :=
  match s.toList.span (· != '(') with
  | (name, []) => some (String.ofList name, [])
  | (name, '(' :: rest) =>
    match rest.reverse with
    | ')' :: inner => some (String.ofList name, splitOnChar ',' (String.ofList inner.reverse))
    | _ => none
  | _ => none

/-- A range `<start>+<length>`, its two values. -/
def range (s : String) : Option (UInt64 × UInt64) :=
  match splitOnChar '+' s with
  | [start, len] => do pure (← value64 start, ← value64 len)
  | _ => none

/-- The context `c` with the field of `<field>=<value>` written. -/
def writeField (c : Context) (item : String) : Option Context := do
  let (name, v) ← keyValue item
  match name with
  | "x" => pure { c with x := ← vector value64 31 v }
  | "sp" => pure { c with sp := ← value64 v }
  | "elr" => pure { c with elr := ← value64 v }
  | "spsr" => pure { c with spsr := ← value64 v }
  | "tpidr" => pure { c with tpidr := ← value64 v }
  | "tpidrro" => pure { c with tpidrro := ← value64 v }
  | "q" => pure { c with q := ← vector value128 32 v }
  | "fpcr" => pure { c with fpcr := ← value64 v }
  | "fpsr" => pure { c with fpsr := ← value64 v }
  | _ => none

/-- The context of `context=`: `Context::new` and the writes of the test. -/
def context (s : String) : Option Context :=
  match splitOnChar ';' s with
  | first :: writes => do
    let c ← match parseCall first with
      | some ("new", [entry, sp]) => do pure (Context.new (← value64 entry) (← value64 sp))
      | _ => none
    writes.foldlM writeField c
  | [] => none

/-! ## Writing the output -/

/-- A value as `0x` and lowercase hexadecimal digits. -/
def hex (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)

/-- The runs of equal values of a list, each value with its count. -/
def runs [BEq α] : List α → List (α × Nat)
  | [] => []
  | a :: rest =>
    match runs rest with
    | (b, n) :: more => if a == b then (b, n + 1) :: more else (a, 1) :: (b, n) :: more
    | [] => [(a, 1)]

/-- A list in its canonical form. -/
def showList [BEq α] (fmt : α → String) (l : List α) : String :=
  ",".intercalate ((runs l).map fun (a, n) => if n == 1 then fmt a else fmt a ++ "*" ++ toString n)

/-- The fields of a context in the order of the layout. -/
def showContext (c : Context) : String :=
  s!"x={showList (hex ·.toNat) c.x.toList} sp={hex c.sp.toNat} elr={hex c.elr.toNat} " ++
  s!"spsr={hex c.spsr.toNat} tpidr={hex c.tpidr.toNat} tpidrro={hex c.tpidrro.toNat} " ++
  s!"q={showList (hex ·.toNat) c.q.toList} fpcr={hex c.fpcr.toNat} fpsr={hex c.fpsr.toNat}"

/-- The output of an entry: `ok` with its fields, or `err=<error>`. -/
def result : Except Error String → String
  | .ok "" => "ok"
  | .ok s => "ok " ++ s
  | .error e => "err=" ++ e.name

/-- The layout: the size, the alignment and the offsets of the fields, with
the bytes of the vector registers after their offset. -/
def showLayout : String :=
  s!"size={CONTEXT_SIZE} align={CONTEXT_ALIGN} " ++
  " ".intercalate (Field.all.map fun f =>
    if f == .q then s!"q={f.offset} q_bytes={f.bytes}" else s!"{f.name}={f.offset}")

/-! ## Calls -/

/-- A call of `validate` or of a write entry, its arguments read. -/
inductive Call where
  /-- `validate`. -/
  | validate
  /-- `set_return_values(<x0>,<x1>)`. -/
  | values (x0 x1 : UInt64)
  /-- `set_return_registers(<x0>,...,<x5>)`. -/
  | registers (values : Vector UInt64 6)

/-- The call of an entry and its arguments, or none when it cannot be read. -/
def readCall : String × List String → Option Call
  | ("validate", []) => some .validate
  | ("set_return_values", [x0, x1]) => do pure (.values (← value64 x0) (← value64 x1))
  | ("set_return_registers", vs) => do
    let l ← vs.mapM value64
    if h : l.length = 6 then some (.registers ⟨l.toArray, by simpa using h⟩) else none
  | _ => none

/-- A call on the context with the bounds: the context after it, the context
itself after `validate`, or the error of the entry. -/
def make (c : Context) (b : Bounds) : Call → Except Error Context
  | .validate => (c.validate b).map fun () => c
  | .values x0 x1 => c.setReturnValues b x0 x1
  | .registers vs => c.setReturnRegisters b vs

/-- The fields of an input of `validate` or of a write entry, in their order,
without and with earlier calls. -/
def entryKeys : List (List String) :=
  [["context", "code", "stack", "call"], ["context", "code", "stack", "do", "call"]]

/-- The output of the case of an input, or none when it cannot be read. The
input holds the fields that its call reads, in their order, each once; it
is read whole before a call is made. The calls of `do=` are made each on
the context that the calls before it left, and a call that fails leaves
it. -/
def runCase (input : String) : Option String := do
  let fs ← fields input
  let (name, args) ← parseCall (← field fs "call")
  match name, args, fs.map (·.1) with
  | "new", [entry, sp], ["call"] =>
    pure (result (.ok (showContext (Context.new (← value64 entry) (← value64 sp)))))
  | "layout", [], ["call"] => pure (result (.ok showLayout))
  | "value", [], ["context", "call"] =>
    pure (result (.ok (showContext (← context (← field fs "context")))))
  | "copy", [], ["context", "call"] =>
    let original ← context (← field fs "context")
    let copy := original
    let cleared := { original with q := Vector.replicate 32 0, fpcr := 0, fpsr := 0 }
    pure (result (.ok (s!"original.q={showList (hex ·.toNat) cleared.q.toList} " ++
      s!"original.fpcr={hex cleared.fpcr.toNat} original.fpsr={hex cleared.fpsr.toNat} " ++
      s!"copy.q={showList (hex ·.toNat) copy.q.toList} copy.fpcr={hex copy.fpcr.toNat} " ++
      s!"copy.fpsr={hex copy.fpsr.toNat}")))
  | _, _, keys =>
    if !entryKeys.contains keys then none
    let c ← context (← field fs "context")
    let (cs, cl) ← range (← field fs "code")
    let (ss, sl) ← range (← field fs "stack")
    let calls := ((field fs "do").map (splitOnChar ';')).getD []
    let earlier ← calls.mapM fun s => do readCall (← parseCall s)
    let call ← readCall (name, args)
    match Bounds.new cs cl ss sl with
    | .error e => pure (result (.error e))
    | .ok b =>
      let c := earlier.foldl (fun c k => match make c b k with | .ok c' => c' | .error _ => c) c
      let shown := fun c' => if call matches .validate then "" else showContext c'
      pure (result ((make c b call).map shown))

/-- The output of one vector for its input. -/
def replay (input : String) : String := (runCase input).getD "malformed"

/-! ## Representative cases

One case of each vector of the file that has a case, its input and expected
output copied from the vector file. The long inputs are written in pieces
with string gaps: a backslash at the end of a line, whose newline and the
indentation after it are not part of the string. -/

-- `cx-01.1`: the initial context of `Context::new`.
#guard replay "call=new(0x10000000,0x10004000)" ==
  "ok x=0x0*31 sp=0x10004000 elr=0x10000000 spsr=0x340 tpidr=0x0 tpidrro=0x0 q=0x0*32 fpcr=0x0 fpsr=0x0"

-- `cx-01.2`: the initial context is valid in the ranges of the tests.
#guard replay
  "context=new(0x10000000,0x10004000) code=0x10000000+0x1000 stack=0x10003000+0x1000 call=validate" ==
  "ok"

-- `cx-02.1`: the size, the alignment and the offsets of the layout.
#guard replay "call=layout" ==
  "ok size=816 align=16 x=0 sp=248 elr=256 spsr=264 tpidr=272 tpidrro=280 q=288 q_bytes=512 \
  fpcr=800 fpsr=808"

-- `cx-03.1`: the context that an entry saves, with NZCV `0b1010`, is valid.
#guard replay
  "context=new(0x10000000,0x10004000);x=0xa53a760000000000,0xa53a760000000001,0xa53a760000000002,\
  0xa53a760000000003,0xa53a760000000004,0xa53a760000000005,0xa53a760000000006,0xa53a760000000007,\
  0xa53a760000000008,0xa53a760000000009,0xa53a76000000000a,0xa53a76000000000b,0xa53a76000000000c,\
  0xa53a76000000000d,0xa53a76000000000e,0xa53a76000000000f,0xa53a760000000010,0xa53a760000000011,\
  0xa53a760000000012,0xa53a760000000013,0xa53a760000000014,0xa53a760000000015,0xa53a760000000016,\
  0xa53a760000000017,0xa53a760000000018,0xa53a760000000019,0xa53a76000000001a,0xa53a76000000001b,\
  0xa53a76000000001c,0xa53a76000000001d,0xa53a76000000001e;sp=0x10003fc0;elr=0x10000080;\
  spsr=0xa0000340 code=0x10000000+0x1000 stack=0x10003000+0x1000 call=validate" ==
  "ok"

-- `cx-04.1`: a copy keeps all 128 bits of each vector register, FPCR and
-- FPSR after the original is cleared.
#guard replay
  "context=new(0x10000000,0x10004000);q=0x80000000000000001000000000000000,\
  0x80000000000000011000000000000001,0x80000000000000021000000000000002,\
  0x80000000000000031000000000000003,0x80000000000000041000000000000004,\
  0x80000000000000051000000000000005,0x80000000000000061000000000000006,\
  0x80000000000000071000000000000007,0x80000000000000081000000000000008,\
  0x80000000000000091000000000000009,0x800000000000000a100000000000000a,\
  0x800000000000000b100000000000000b,0x800000000000000c100000000000000c,\
  0x800000000000000d100000000000000d,0x800000000000000e100000000000000e,\
  0x800000000000000f100000000000000f,0x80000000000000101000000000000010,\
  0x80000000000000111000000000000011,0x80000000000000121000000000000012,\
  0x80000000000000131000000000000013,0x80000000000000141000000000000014,\
  0x80000000000000151000000000000015,0x80000000000000161000000000000016,\
  0x80000000000000171000000000000017,0x80000000000000181000000000000018,\
  0x80000000000000191000000000000019,0x800000000000001a100000000000001a,\
  0x800000000000001b100000000000001b,0x800000000000001c100000000000001c,\
  0x800000000000001d100000000000001d,0x800000000000001e100000000000001e,\
  0x800000000000001f100000000000001f;fpcr=0x400000;fpsr=0x8000010 call=copy" ==
  "ok original.q=0x0*32 original.fpcr=0x0 original.fpsr=0x0 \
  copy.q=0x80000000000000001000000000000000,0x80000000000000011000000000000001,\
  0x80000000000000021000000000000002,0x80000000000000031000000000000003,\
  0x80000000000000041000000000000004,0x80000000000000051000000000000005,\
  0x80000000000000061000000000000006,0x80000000000000071000000000000007,\
  0x80000000000000081000000000000008,0x80000000000000091000000000000009,\
  0x800000000000000a100000000000000a,0x800000000000000b100000000000000b,\
  0x800000000000000c100000000000000c,0x800000000000000d100000000000000d,\
  0x800000000000000e100000000000000e,0x800000000000000f100000000000000f,\
  0x80000000000000101000000000000010,0x80000000000000111000000000000011,\
  0x80000000000000121000000000000012,0x80000000000000131000000000000013,\
  0x80000000000000141000000000000014,0x80000000000000151000000000000015,\
  0x80000000000000161000000000000016,0x80000000000000171000000000000017,\
  0x80000000000000181000000000000018,0x80000000000000191000000000000019,\
  0x800000000000001a100000000000001a,0x800000000000001b100000000000001b,\
  0x800000000000001c100000000000001c,0x800000000000001d100000000000001d,\
  0x800000000000001e100000000000001e,0x800000000000001f100000000000001f \
  copy.fpcr=0x400000 copy.fpsr=0x8000010"

-- `cx-05.11`: NZCV `0b1010` in bits 28 to 31 is valid.
#guard replay
  "context=new(0x10000000,0x10004000);spsr=0xa0000340 code=0x10000000+0x1000 \
  stack=0x10003000+0x1000 call=validate" ==
  "ok"

-- `cx-06.13`: `SSBS`, bit 12, set at EL0 is refused by rule 5.
#guard replay
  "context=new(0x10000000,0x10004000);spsr=0x1340 code=0x10000000+0x1000 stack=0x10003000+0x1000 \
  call=validate" ==
  "err=Pstate"

-- `cx-07.8`: a return address whose instruction would end at $2^{64}$ is outside the code
-- range, with no wrapping.
#guard replay
  "context=new(0x10000000,0x10004000);elr=0xfffffffffffffffc code=0x10000000+0x1000 \
  stack=0x10003000+0x1000 call=validate" ==
  "err=ProgramCounter"

-- `cx-08.4`: the top of the stack range is a valid stack pointer.
#guard replay
  "context=new(0x10000000,0x10003000);sp=0x10004000 code=0x10000000+0x1000 \
  stack=0x10003000+0x1000 call=validate" ==
  "ok"

-- `cx-09.4`: a code range whose end is $2^{64}$ is `CodeRange`.
#guard replay
  "context=new(0x10000000,0x10004000) code=0xfffffffffffffffc+0x4 stack=0x10003000+0x1000 \
  call=validate" ==
  "err=CodeRange"

-- `cx-10.4`: a stack range whose end is $2^{64}$ is `StackRange`.
#guard replay
  "context=new(0x10000000,0x10004000) code=0x10000000+0x1000 stack=0xfffffffffffffff0+0x10 \
  call=validate" ==
  "err=StackRange"

-- `cx-11.1`: TLS values are opaque to `validate`.
#guard replay
  "context=new(0x10000000,0x10004000);tpidr=0xffffffffffffffff;tpidrro=0xdeadbeef12345678 \
  code=0x10000000+0x1000 stack=0x10003000+0x1000 call=validate" ==
  "ok"

-- `cx-13.4`: the saved context of the fourth turn reads back bit for bit.
#guard replay
  "context=new(0x10000000,0x10004000);x=0x40000,0x40001,0x40002,0x40003,0x40004,0x40005,0x40006,\
  0x40007,0x40008,0x40009,0x4000a,0x4000b,0x4000c,0x4000d,0x4000e,0x4000f,0x40010,0x40011,\
  0x40012,0x40013,0x40014,0x40015,0x40016,0x40017,0x40018,0x40019,0x4001a,0x4001b,0x4001c,\
  0x4001d,0x4001e;elr=0x10000010;sp=0x10003fc0;tpidr=0x1004;tpidrro=0x1104;\
  q=0x4000000000000000000000000,0x4000000000000000000000001,0x4000000000000000000000002,\
  0x4000000000000000000000003,0x4000000000000000000000004,0x4000000000000000000000005,\
  0x4000000000000000000000006,0x4000000000000000000000007,0x4000000000000000000000008,\
  0x4000000000000000000000009,0x400000000000000000000000a,0x400000000000000000000000b,\
  0x400000000000000000000000c,0x400000000000000000000000d,0x400000000000000000000000e,\
  0x400000000000000000000000f,0x4000000000000000000000010,0x4000000000000000000000011,\
  0x4000000000000000000000012,0x4000000000000000000000013,0x4000000000000000000000014,\
  0x4000000000000000000000015,0x4000000000000000000000016,0x4000000000000000000000017,\
  0x4000000000000000000000018,0x4000000000000000000000019,0x400000000000000000000001a,\
  0x400000000000000000000001b,0x400000000000000000000001c,0x400000000000000000000001d,\
  0x400000000000000000000001e,0x400000000000000000000001f;fpcr=0x400000;fpsr=0x1 call=value" ==
  "ok x=0x40000,0x40001,0x40002,0x40003,0x40004,0x40005,0x40006,0x40007,0x40008,0x40009,0x4000a,\
  0x4000b,0x4000c,0x4000d,0x4000e,0x4000f,0x40010,0x40011,0x40012,0x40013,0x40014,0x40015,\
  0x40016,0x40017,0x40018,0x40019,0x4001a,0x4001b,0x4001c,0x4001d,0x4001e sp=0x10003fc0 \
  elr=0x10000010 spsr=0x340 tpidr=0x1004 tpidrro=0x1104 q=0x4000000000000000000000000,\
  0x4000000000000000000000001,0x4000000000000000000000002,0x4000000000000000000000003,\
  0x4000000000000000000000004,0x4000000000000000000000005,0x4000000000000000000000006,\
  0x4000000000000000000000007,0x4000000000000000000000008,0x4000000000000000000000009,\
  0x400000000000000000000000a,0x400000000000000000000000b,0x400000000000000000000000c,\
  0x400000000000000000000000d,0x400000000000000000000000e,0x400000000000000000000000f,\
  0x4000000000000000000000010,0x4000000000000000000000011,0x4000000000000000000000012,\
  0x4000000000000000000000013,0x4000000000000000000000014,0x4000000000000000000000015,\
  0x4000000000000000000000016,0x4000000000000000000000017,0x4000000000000000000000018,\
  0x4000000000000000000000019,0x400000000000000000000001a,0x400000000000000000000001b,\
  0x400000000000000000000001c,0x400000000000000000000001d,0x400000000000000000000001e,\
  0x400000000000000000000001f fpcr=0x400000 fpsr=0x1"

-- `cx-14.4`: an empty code range is `CodeRange`, before any rule of `validate`.
#guard replay
  "context=new(0x10000000,0x10004000) code=0x10000000+0x0 stack=0x10003000+0x1000 call=validate" ==
  "err=CodeRange"

-- `cx-15.1`: a return address below the code range is `ProgramCounter`.
#guard replay
  "context=new(0x10000000,0x10004000);elr=0xffffffc code=0x10000000+0x1000 \
  stack=0x10003000+0x1000 call=validate" ==
  "err=ProgramCounter"

-- `cx-19.1`: the context of a new thread is the initial one, as in `cx-01`.
#guard replay
  "call=new(0x10000000,0x10004000)" ==
  "ok x=0x0*31 sp=0x10004000 elr=0x10000000 spsr=0x340 tpidr=0x0 tpidrro=0x0 q=0x0*32 fpcr=0x0 \
  fpsr=0x0"

-- `cx-21.1`: `set_return_values` writes `x0` and `x1` alone.
#guard replay
  "context=new(0x10000000,0x10004000);x=0xb,0xc,0xd,0xe,0xf,0x10,0x11,0x12,0x13,0x14,0x15,0x16,\
  0x17,0x18,0x19,0x1a,0x1b,0x1c,0x1d,0x1e,0x1f,0x20,0x21,0x22,0x23,0x24,0x25,0x26,0x27,0x28,\
  0x29;q=0xffffffffffffffffffffffffffffffff*32;tpidr=0x1234;tpidrro=0x5678 \
  code=0x10000000+0x1000 stack=0x10003000+0x1000 call=set_return_values(0x7,0xffffffffffffffe9)" ==
  "ok x=0x7,0xffffffffffffffe9,0xd,0xe,0xf,0x10,0x11,0x12,0x13,0x14,0x15,0x16,0x17,0x18,0x19,\
  0x1a,0x1b,0x1c,0x1d,0x1e,0x1f,0x20,0x21,0x22,0x23,0x24,0x25,0x26,0x27,0x28,0x29 \
  sp=0x10004000 elr=0x10000000 spsr=0x340 tpidr=0x1234 tpidrro=0x5678 \
  q=0xffffffffffffffffffffffffffffffff*32 fpcr=0x0 fpsr=0x0"

-- `cx-23.1`: `set_return_values` on a return address moved by a page is refused.
#guard replay
  "context=new(0x10000000,0x10004000);x=0xb,0xc,0xd,0xe,0xf,0x10,0x11,0x12,0x13,0x14,0x15,0x16,\
  0x17,0x18,0x19,0x1a,0x1b,0x1c,0x1d,0x1e,0x1f,0x20,0x21,0x22,0x23,0x24,0x25,0x26,0x27,0x28,\
  0x29;q=0xffffffffffffffffffffffffffffffff*32;tpidr=0x1234;tpidrro=0x5678;elr=0x10001000 \
  code=0x10000000+0x1000 stack=0x10003000+0x1000 call=set_return_values(0x1,0x2)" ==
  "err=ProgramCounter"

-- `cx-25.2`: after `set_return_registers`, `set_return_values` changes only `x0` and `x1`.
#guard replay
  "context=new(0x10000000,0x10004000);x=0xb,0xc,0xd,0xe,0xf,0x10,0x11,0x12,0x13,0x14,0x15,0x16,\
  0x17,0x18,0x19,0x1a,0x1b,0x1c,0x1d,0x1e,0x1f,0x20,0x21,0x22,0x23,0x24,0x25,0x26,0x27,0x28,\
  0x29;q=0xffffffffffffffffffffffffffffffff*32;tpidr=0x1234;tpidrro=0x5678 \
  code=0x10000000+0x1000 stack=0x10003000+0x1000 do=set_return_registers(0x0,\
  0xffffffffffffffff,0x8000000000000000,0x0,0x2a,0x0) call=set_return_values(0x47,0x48)" ==
  "ok x=0x47,0x48,0x8000000000000000,0x0,0x2a,0x0,0x11,0x12,0x13,0x14,0x15,0x16,0x17,0x18,0x19,\
  0x1a,0x1b,0x1c,0x1d,0x1e,0x1f,0x20,0x21,0x22,0x23,0x24,0x25,0x26,0x27,0x28,0x29 \
  sp=0x10004000 elr=0x10000000 spsr=0x340 tpidr=0x1234 tpidrro=0x5678 \
  q=0xffffffffffffffffffffffffffffffff*32 fpcr=0x0 fpsr=0x0"

-- `cx-28.1`: `set_return_registers` on a return address moved by a page is refused.
#guard replay
  "context=new(0x10000000,0x10004000);x=0xb,0xc,0xd,0xe,0xf,0x10,0x11,0x12,0x13,0x14,0x15,0x16,\
  0x17,0x18,0x19,0x1a,0x1b,0x1c,0x1d,0x1e,0x1f,0x20,0x21,0x22,0x23,0x24,0x25,0x26,0x27,0x28,\
  0x29;q=0xffffffffffffffffffffffffffffffff*32;tpidr=0x1234;tpidrro=0x5678;elr=0x10001000 \
  code=0x10000000+0x1000 stack=0x10003000+0x1000 call=set_return_registers(0x9,0x9,0x9,0x9,0x9,\
  0x9)" ==
  "err=ProgramCounter"

/-! ## Inputs that cannot be read

Inputs that the notation does not allow give `malformed`, as the host tests
read them: a field out of its order, a value or a count with a leading zero,
a field that the call does not read, a field given twice or a piece that is
not a field, a call with arguments of another form, and a call that cannot
be read after ranges that `Bounds::new` refuses, where the input, read
whole first, is malformed rather than the error of the ranges. -/

-- A field out of its order: `stack=` before `code=`.
#guard replay
  "context=new(0x10000000,0x10004000) stack=0x10003000+0x1000 code=0x10000000+0x1000 \
  call=validate" == "malformed"

-- A value with a leading zero, and a count with one.
#guard replay "call=new(0x010000000,0x10004000)" == "malformed"
#guard replay "context=new(0x10000000,0x10004000);q=0x0*032 call=value" == "malformed"

-- A field that the call does not read, a field given twice, and an empty piece
-- between two spaces.
#guard replay "context=new(0x0,0x0) call=layout" == "malformed"
#guard replay "call=new(0x10000000,0x10004000) call=new(0x10000000,0x10004000)" == "malformed"
#guard replay
  "context=new(0x10000000,0x10004000)  code=0x10000000+0x1000 stack=0x10003000+0x1000 \
  call=validate" == "malformed"

-- Arguments of another form: empty parentheses, and a run among the six values.
#guard replay "call=layout()" == "malformed"
#guard replay
  "context=new(0x10000000,0x10004000) code=0x10000000+0x1000 stack=0x10003000+0x1000 \
  call=set_return_registers(0x9*6)" == "malformed"

-- A call that cannot be read, and an earlier call that cannot be read, after a
-- code range that `Bounds::new` refuses.
#guard replay
  "context=new(0x10000000,0x10004000) code=0x10000000+0x0 stack=0x10003000+0x1000 call=frob" ==
  "malformed"
#guard replay
  "context=new(0x10000000,0x10004000) code=0x10000000+0x0 stack=0x10003000+0x1000 do=commit \
  call=validate" == "malformed"

end Krepi.SpecTests.Context.Replay
