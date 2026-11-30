module

public import Krepi.Spec.Context.Validate

/-!
# Context: the save and the restore of the adapter

An abstract model of the adapter `fpsimd` of `krepi-arch`, written from
`FP/SIMD and TLS state` of the contract
(`docs/domains/boot-platform/context/contract.md`): one CPU with its FP/SIMD
and TLS registers of EL0, the field FPEN of `CPACR_EL1` and the phase that
it runs in, and the saved contexts of `T` threads. Its two transitions are
`__fpsimd_save`, `Cpu.save`, and `__fpsimd_restore` after `validate`,
`Cpu.restore`, each giving the state after the routine from the state
before it by the rules `save-fp`, `save-tls`, `fpen-window`, `restore-fp`,
`restore-tls` and `new-context-clear`; `el1-fp-trap` is the invariant
`Cpu.FpWindow` of `Krepi.SpecProperties.Context.Invariants`.

The routines are assembly, so the model is the specification that the
adapter's open obligations of the contract refer to as the context logic;
it is not a model of the module `context` of the core and is no part of its
target. The other steps of `Step` are those of the entry from EL0, of the
return to EL0, of EL0 and of the kernel that the save and the restore sit
between, so that a run of the model is a sequence of entries, returns and
writes of other components. The general registers, `SP_EL0`, `ELR_EL1` and
`SPSR_EL1` belong to the entry and the return of the address-space
component and are not registers of the model. In the model a saved context
changes in these fields only by the steps `results` and `create`: the model
does not track that the entry stores them at every exception, or that
dispatch moves the saved `elr` back by 4 for a call that executes
again. Those writes change no register of the model and no field that the
restore loads; they decide only whether `validate` lets a return take
place.
-/

@[expose] public section

namespace Krepi.Spec.Context

/-! ## `CPACR_EL1.FPEN` -/

/-- The bits of FPEN in `CPACR_EL1`, 20 and 21. -/
def FPEN_MASK : UInt64 := 0x30_0000

/-- FPEN `0b00`: FP/SIMD instructions of EL0 and EL1 trap. -/
def FPEN_TRAP : UInt64 := 0

/-- FPEN `0b11`: no FP/SIMD instruction traps. -/
def FPEN_OPEN : UInt64 := 3

/-- The field FPEN of a value of `CPACR_EL1`. -/
def fpen (cpacr : UInt64) : UInt64 := (cpacr >>> 20) &&& 3

/-- `cpacr` with FPEN set to the low two bits of `v` and every other bit
kept: the read-modify-write of the save and of the restore. -/
def withFpen (cpacr v : UInt64) : UInt64 := (cpacr &&& ~~~FPEN_MASK) ||| ((v &&& 3) <<< 20)

/-- Whether an FP/SIMD instruction at EL1 traps with the exception class
`0x07`: FPEN `0b00` or `0b10`; `0b01` traps those of EL0 alone. -/
def fpTrapsAtEl1 (cpacr : UInt64) : Bool := fpen cpacr == 0 || fpen cpacr == 2

/-- Whether an FP/SIMD instruction at EL0 traps: every encoding but `0b11`. -/
def fpTrapsAtEl0 (cpacr : UInt64) : Bool := fpen cpacr != FPEN_OPEN

/-! ## The state of a CPU -/

/-- The phase that a CPU runs in. -/
inductive Phase where
  /-- A thread runs at EL0. -/
  | el0
  /-- The FP window of an entry from EL0: from the exception up to the point
  at which the save sets FPEN to `0b00`. -/
  | entryWindow
  /-- EL1 outside the FP window, where Rust code of the kernel runs. -/
  | kernel
  /-- The FP window of a return to EL0: from the point at which the restore
  sets FPEN to `0b11` up to the `ERET`. -/
  | returnWindow
  deriving DecidableEq, Repr, Inhabited

/-- The FP/SIMD and TLS registers of EL0 on one CPU, `q0` to `q31`, FPCR,
FPSR, `TPIDR_EL0` and `TPIDRRO_EL0`: per-CPU state of `State fields`. -/
structure UserRegs where
  q : Vector (BitVec 128) 32
  fpcr : UInt64
  fpsr : UInt64
  tpidr : UInt64
  tpidrro : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- The fields of a saved context that the restore loads into the
registers. -/
def Context.user (c : Context) : UserRegs := ⟨c.q, c.fpcr, c.fpsr, c.tpidr, c.tpidrro⟩

/-- One CPU and the saved contexts of `T` threads: its registers of EL0, its
`CPACR_EL1`, its phase, its current thread, whose context an entry from EL0
saves, and the saved context of each thread. -/
structure Cpu (T : Nat) where
  regs : UserRegs
  cpacr : UInt64
  phase : Phase
  current : Fin T
  saved : Vector Context T
  deriving DecidableEq, Repr

/-- The state after the cold entry, before any entry from EL0: Rust code of
the kernel runs, the boot CPU has set FPEN to `0b00` and kept every other
bit of `cpacr`, and the registers, the current thread and the saved
contexts hold any value. -/
def Cpu.coldEntry (regs : UserRegs) (cpacr : UInt64) (current : Fin T) (saved : Vector Context T) :
    Cpu T :=
  { regs, cpacr := withFpen cpacr FPEN_TRAP, phase := .kernel, current, saved }

/-! ## The save and the restore -/

/-- `__fpsimd_save`, at an entry from EL0 with FPEN `0b11` from EL0: it
stores `q0` to `q31`, FPCR, FPSR and `TPIDR_EL0` into the saved context of
the current thread before any of them changes (`save-fp`, `save-tls`), and
not `TPIDRRO_EL0`; then it sets FPEN to `0b00`, keeping every other bit of
`CPACR_EL1`, and the CPU leaves the FP window (`fpen-window`). -/
def Cpu.save (s : Cpu T) : Cpu T :=
  let c := s.saved[s.current]
  { s with
    saved := s.saved.set s.current
      { c with q := s.regs.q, fpcr := s.regs.fpcr, fpsr := s.regs.fpsr, tpidr := s.regs.tpidr }
      s.current.isLt
    cpacr := withFpen s.cpacr FPEN_TRAP
    phase := .kernel }

/-- The return of thread `t` with the bounds `b` that the address-space
component gives it: `validate` of its saved context, and only when that
passes `__fpsimd_restore`, which sets FPEN to `0b11`, keeping every other
bit, and loads `q0` to `q31`, FPCR, FPSR, `TPIDR_EL0` and `TPIDRRO_EL0` from
the context (`fpen-window`, `restore-fp`, `restore-tls`); the CPU then runs
the FP window of the return, with `t` its current thread. A refusal gives
the error of `validate`, and no state: the restore does not run. -/
def Cpu.restore (s : Cpu T) (t : Fin T) (b : Bounds) : Except Error (Cpu T) :=
  match (s.saved[t]).validate b with
  | .error e => .error e
  | .ok () =>
    .ok { s with regs := (s.saved[t]).user, cpacr := withFpen s.cpacr FPEN_OPEN,
                 phase := .returnWindow, current := t }

/-! ## Runs -/

/-- A step of a run of the model. -/
inductive Step (T : Nat) where
  /-- An exception taken from EL0 to EL1, by the entry of the address-space
  component: the CPU enters the FP window of the entry, and no register of
  the model changes. -/
  | exception
  /-- `__fpsimd_save`. -/
  | save
  /-- The return of thread `t` with the bounds `b`: `validate` and
  `__fpsimd_restore`. -/
  | restore (t : Fin T) (b : Bounds)
  /-- The `ERET` of the return of the address-space component: the current
  thread runs at EL0. -/
  | eret
  /-- EL0 runs and leaves the given `q0` to `q31`, FPCR, FPSR and
  `TPIDR_EL0`; it cannot write `TPIDRRO_EL0`. -/
  | user (q : Vector (BitVec 128) 32) (fpcr fpsr tpidr : UInt64)
  /-- A completer writes the given values to the saved context of thread
  `t`, from `x0` on, by `Context.withResults`. The step is wider than the
  write phases of `set_return_values` and `set_return_registers`, which
  write `x0` and `x1` or `x0` to `x5` after `validate` passed: it takes any
  number of values and checks nothing, so what holds of every run holds of
  the runs whose writes are those of the two entries. -/
  | results (t : Fin T) (values : List UInt64)
  /-- The kernel writes the field `tpidrro` of the saved context of thread
  `t`. -/
  | setTpidrro (t : Fin T) (v : UInt64)
  /-- The kernel gives thread `t` the initial context `Context::new(entry, sp)`. -/
  | create (t : Fin T) (entry sp : UInt64)

/-- One step, or none where the phase does not admit it or `validate`
refuses the context of a return: the entry, the save, the restore and the
`ERET` follow one another, EL0 runs only at EL0, and the kernel writes a
saved context only outside the FP window. -/
def Cpu.step (s : Cpu T) : Step T → Option (Cpu T)
  | .exception => if s.phase = .el0 then some { s with phase := .entryWindow } else none
  | .save => if s.phase = .entryWindow then some s.save else none
  | .restore t b => if s.phase = .kernel then (s.restore t b).toOption else none
  | .eret => if s.phase = .returnWindow then some { s with phase := .el0 } else none
  | .user q fpcr fpsr tpidr =>
    if s.phase = .el0 then some { s with regs := { s.regs with q, fpcr, fpsr, tpidr } } else none
  | .results t values =>
    if s.phase = .kernel then
      some { s with saved := s.saved.set t ((s.saved[t]).withResults values) t.isLt }
    else none
  | .setTpidrro t v =>
    if s.phase = .kernel then
      some { s with saved := s.saved.set t { s.saved[t] with tpidrro := v } t.isLt }
    else none
  | .create t entry sp =>
    if s.phase = .kernel then some { s with saved := s.saved.set t (Context.new entry sp) t.isLt }
    else none

/-- The steps in order, or none when one of them is not admitted. -/
def Cpu.run (s : Cpu T) : List (Step T) → Option (Cpu T)
  | [] => some s
  | st :: rest => (s.step st).bind (·.run rest)

end Krepi.Spec.Context
