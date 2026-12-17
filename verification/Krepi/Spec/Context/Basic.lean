module

/-!
# Context: the saved context, its constants and its layout

The values that every part of the specification of the `context` component
shares, as its contract (`docs/domains/boot-platform/context/contract.md`)
states them:

- the saved context `Context` of one thread, with the nine fields of the
  table of `Layout` (`Terms`, `Layout`);
- the five errors of `ContextError`, in the order of the rules of
  `Validation` that give them;
- the value type `Bounds`, the code range and the stack range of a thread
  (`Terms`), whose entry `Bounds::new` is in
  `Krepi.Spec.Context.Validate`;
- the constants `USER_PSTATE`, `NZCV_MASK`, `DEFAULT_FPCR` and
  `DEFAULT_FPSR`, and `Context::new` (`Initial context`, `Validation`);
- the layout: the offset and the bytes of each field, the size 816 and the
  alignment 16 (`Layout`), which the offset constants of the module fix.

Machine widths are explicit: the general registers, `sp`, `elr`, `spsr`,
the two TLS registers, FPCR and FPSR are `UInt64`, and each vector register
is a `BitVec 128`, all 128 bits of it. A context is a value of Lean, so a
copy holds every field of the original, and a later change of one of the
two leaves the other unchanged.
-/

@[expose] public section

namespace Krepi.Spec.Context

/-! ## The saved context -/

/-- The saved context of a thread, `context::Context`: the user state of the
thread while it does not execute at EL0, each field with the content of its
row of the layout. Every value of the fields is a context; which of them a
return restores is the rule of `Context.validate`. -/
structure Context where
  /-- `x0` to `x30`. -/
  x : Vector UInt64 31
  /-- `SP_EL0`, the stack pointer of EL0. -/
  sp : UInt64
  /-- `ELR_EL1`: the address at which the thread resumes at EL0. -/
  elr : UInt64
  /-- `SPSR_EL1`: the PSTATE with which the thread resumes, NZCV among it. -/
  spsr : UInt64
  /-- `TPIDR_EL0`, which EL0 reads and writes. -/
  tpidr : UInt64
  /-- `TPIDRRO_EL0`, which EL0 reads and only the kernel writes. -/
  tpidrro : UInt64
  /-- `q0` to `q31`, all 128 bits of each. -/
  q : Vector (BitVec 128) 32
  /-- FPCR. -/
  fpcr : UInt64
  /-- FPSR. -/
  fpsr : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- The context `c` with `x0` to `x(n-1)` replaced by the `n` values `vs`,
in order, and every other field kept; the values after the 31st are
dropped. The write phase of `set_return_values` and `set_return_registers`
(`Results of a call`). -/
def Context.withResults (c : Context) (vs : List UInt64) : Context :=
  { c with x := Vector.ofFn fun i => vs.getD i.val c.x[i] }

/-! ## Errors -/

/-- The errors of `context::ContextError`, in the order of the rules 1 to 5 of
`Validation` that give them. -/
inductive Error where
  /-- Rule 1, of `Bounds::new`: the code range. -/
  | codeRange
  /-- Rule 2, of `Bounds::new`: the stack range. -/
  | stackRange
  /-- Rule 3, of `validate`: the return address. -/
  | programCounter
  /-- Rule 4, of `validate`: the stack pointer. -/
  | stackPointer
  /-- Rule 5, of `validate`: the SPSR. -/
  | pstate
  deriving DecidableEq, Repr, Inhabited

/-- The name of a variant of `Error` as the contract writes it. -/
def Error.name : Error → String
  | .codeRange => "CodeRange"
  | .stackRange => "StackRange"
  | .programCounter => "ProgramCounter"
  | .stackPointer => "StackPointer"
  | .pstate => "Pstate"

/-! ## Bounds -/

/-- The bounds of a thread, `context::Bounds`: the code range
`[codeStart, codeStart + codeLen)` and the stack range
`[stackStart, stackStart + stackLen]`, against which `validate` checks a
context. The type admits any four values; the fields of the Rust type are
private, so a value comes from `Bounds::new`, which admits only the ranges
of rules 1 and 2 (`Bounds.WellFormed`). -/
structure Bounds where
  /-- The start of the code range. -/
  codeStart : UInt64
  /-- The length of the code range. -/
  codeLen : UInt64
  /-- The start of the stack range. -/
  stackStart : UInt64
  /-- The length of the stack range. -/
  stackLen : UInt64
  deriving DecidableEq, Repr, Inhabited

/-! ## Constants and the initial context -/

/-- `USER_PSTATE`, `0x340`: M[3:0] `0b0000`, EL0 with `SP_EL0`, M[4] 0,
AArch64; F, bit 6, and A, bit 8, 1; I, bit 7, 0; D, bit 9, 1; NZCV and every
other bit 0. -/
def USER_PSTATE : UInt64 := 0x340

/-- `NZCV_MASK`, `0xf000_0000`: bits 28 to 31, which hold NZCV. -/
def NZCV_MASK : UInt64 := 0xf000_0000

/-- `DEFAULT_FPCR`, `0x0000_0000`: every field of FPCR 0, so RMode `0b00`,
round to nearest with ties to even, no flush to zero, no default NaN, the
IEEE half-precision format and no trap. -/
def DEFAULT_FPCR : UInt64 := 0

/-- `DEFAULT_FPSR`, 0: no cumulative exception flag and no saturation
flag. -/
def DEFAULT_FPSR : UInt64 := 0

/-- `Context::new(entry, sp)`: the initial context of a new thread. Its
general registers, TLS registers and vector registers are 0; `elr` is
`entry` and `sp` is `sp`, the top of the initial stack; `spsr` is
`USER_PSTATE`, `fpcr` `DEFAULT_FPCR` and `fpsr` `DEFAULT_FPSR`. It reads
nothing but its two arguments, so no field comes from another thread. -/
def Context.new (entry sp : UInt64) : Context :=
  { x := Vector.replicate 31 0, sp, elr := entry, spsr := USER_PSTATE, tpidr := 0, tpidrro := 0,
    q := Vector.replicate 32 0, fpcr := DEFAULT_FPCR, fpsr := DEFAULT_FPSR }

/-! ## Layout -/

/-- A field of the saved context, a row of the table of `Layout`, in the
order of the table. -/
inductive Field where
  | x
  | sp
  | elr
  | spsr
  | tpidr
  | tpidrro
  | q
  | fpcr
  | fpsr
  deriving DecidableEq, Repr, Inhabited

/-- The fields in the order of the table. -/
def Field.all : List Field := [.x, .sp, .elr, .spsr, .tpidr, .tpidrro, .q, .fpcr, .fpsr]

/-- The name of a field as the contract writes it. -/
def Field.name : Field → String
  | .x => "x"
  | .sp => "sp"
  | .elr => "elr"
  | .spsr => "spsr"
  | .tpidr => "tpidr"
  | .tpidrro => "tpidrro"
  | .q => "q"
  | .fpcr => "fpcr"
  | .fpsr => "fpsr"

/-- The offset of a field, the Offset column of the table and the value of
its constant `OFFSET_<NAME>`. -/
def Field.offset : Field → Nat
  | .x => 0
  | .sp => 248
  | .elr => 256
  | .spsr => 264
  | .tpidr => 272
  | .tpidrro => 280
  | .q => 288
  | .fpcr => 800
  | .fpsr => 808

/-- The bytes of a field, the Bytes column of the table. -/
def Field.bytes : Field → Nat
  | .x => 248
  | .q => 512
  | _ => 8

/-- The bytes of one register of a field, as a store at EL1 writes it: 16
for each vector register, 8 for every other register. -/
def Field.registerBytes : Field → Nat
  | .q => 16
  | _ => 8

/-- The registers of a field in `Context`: 31 for `x`, 32 for `q`, 1 for
every other field. -/
def Field.registers : Field → Nat
  | .x => 31
  | .q => 32
  | _ => 1

/-- The size of the saved context, 816 bytes. -/
def CONTEXT_SIZE : Nat := 816

/-- The alignment of the saved context, 16 bytes. -/
def CONTEXT_ALIGN : Nat := 16

end Krepi.Spec.Context
