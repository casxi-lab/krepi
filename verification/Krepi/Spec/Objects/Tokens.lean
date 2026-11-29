module

public import Krepi.Spec.Objects.WriteSet

/-!
# Objects: the shared fields as transactions that hold a token

The five shared rows of the contract's `State fields`
(`docs/domains/objects-capabilities/objects/contract.md`): the state,
generation and owner of each slot of the five carved pools; the counts of
each pool; the quota record of each process and of the kernel domain; the
capacities, the pool numbers and the slot of the device directory, read-only
after boot; and the audit counters, one set for each CPU. `Shared` holds
them: the object table, none until it is built, and the audit counters of
each CPU. The sixth row, the write-set buffer of each CPU, is per-CPU: its
single owner lends it to the entry that runs, so it holds no token and is an
argument of the transactions below.

Every write of a shared field is a transaction that takes the evidence of
the owner that the field's row names, during its checks, and releases it
after its write-back (`Write-set transactions`, Tokens):

- the boot CPU (`BootCpu`) builds the table once with `ObjectTable::new`,
  before any token exists, and so publishes the fields that are read-only
  after boot; no transaction writes them afterwards;
- a token (`Tokens`) holds pools, whose token covers their slots and
  counts, records, the record of the kernel domain or of the process of a
  process slot, and the audit counters of one CPU, which that CPU alone
  increases. A transaction stages and reads only the items whose tokens it
  holds, and commits only a buffer whose every key it holds, on the CPU
  whose counters it holds; the items of other components are covered by
  their own tokens, which their specifications state.

A transaction that is not enabled gives none; one whose entry fails gives
the error of the entry and leaves the shared fields as they were. With one
CPU the executing CPU holds every token, `Tokens.executing`, and is the boot
CPU, `BootCpu.boot`.
-/

@[expose] public section

namespace Krepi.Spec.Objects

/-! ## Tokens -/

/-- The boot CPU before any entry from EL0: the owner of every field while it
builds the table. -/
structure BootCpu where
  deriving DecidableEq, Repr, Inhabited

/-- The executing CPU at boot, the boot CPU. -/
def BootCpu.boot : BootCpu := {}

/-- A quota record by its token: the record of the kernel domain, or the
record of the process in slot `i` of the process pool. -/
inductive RecordId where
  | kernel
  | process (i : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- The tokens that a transaction holds: the pools whose slots and counts it
may read and change, the records it may read and change, and the CPU whose
audit counters it increases, the CPU that runs it. -/
structure Tokens where
  pool : Pool → Bool
  record : RecordId → Bool
  cpu : Nat

/-- The tokens that the executing CPU holds with one CPU: every pool and
every record, and the audit counters of CPU 0. -/
def Tokens.executing : Tokens := ⟨fun _ => true, fun _ => true, 0⟩

/-- Whether the tokens cover the item of a key: a slot needs the token of its
pool, and a process slot, which holds the record of its process, the token
of that record as well; the counts of a pool need the token of the pool; the
record of the kernel domain needs its token. A key of another component
needs a token of that component, which these tokens neither give nor deny.
-/
def Tokens.covers (tok : Tokens) : Key → Bool
  | .slot p i => tok.pool p && (p != .process || tok.record (.process i))
  | .counts p => tok.pool p
  | .kernel => tok.record .kernel
  | .other _ => true

/-! ## The shared state -/

/-- The shared fields of the component: the object table, none until it is
built, and the audit counters of each CPU, by CPU number. -/
structure Shared where
  table : Option ObjectTable
  audit : List Audit
  deriving DecidableEq, Repr

/-- The state that the boot starts from: no table, and the audit counters of
`cpus` CPUs at 0. -/
def Shared.boot (_ : BootCpu) (cpus : Nat) : Shared := ⟨none, List.replicate cpus Audit.zero⟩

/-- `ObjectTable::new` by the boot CPU, enabled once, while no table is
built: the table, which publishes its read-only fields, or the error with the
state unchanged. -/
def Shared.build (_ : BootCpu) (s : Shared) (c : Capacities) (first : UInt64) (st : Storage) :
    Option (Except ObjectError Shared) :=
  match s.table with
  | some _ => none
  | none => some ((ObjectTable.new c first st).map fun t => { s with table := some t })

/-- A read entry under tokens, enabled once the table is built and when the
tokens cover the keys that it reads: `resolve`, `choose` and `counts` read
one pool, `check` and `usage` one record, as their callers pass them. The
keys are the read set that the caller names for the entry; nothing here
checks them against what `entry` reads, which the five read entries keep to
the one pool or record that their keys name. -/
def Shared.read (tok : Tokens) (s : Shared) (keys : List Key) (entry : ObjectTable → α) :
    Option α :=
  match s.table with
  | some t => if keys.all tok.covers then some (entry t) else none
  | none => none

/-- `stage` of a key under tokens, enabled once the table is built and when
the tokens cover the key: the buffer of the executing CPU with the copy, or
`WriteSetFull`. The shared fields do not change. -/
def Shared.stage (tok : Tokens) (s : Shared) (ws : WriteSet) (k : Key) :
    Option (Except ObjectError WriteSet) :=
  match s.table with
  | some t => if tok.covers k then some (ws.stage t k) else none
  | none => none

/-- `commit` of a buffer under tokens, enabled once the table is built, when
the tokens cover every key of the buffer and when their CPU has audit
counters: the table after the write-back and the counters of that CPU
increased, the linearization point of the transaction; or `InjectedFault`
with the shared fields unchanged. The buffer is empty afterwards. -/
def Shared.commit (tok : Tokens) (s : Shared) (ws : WriteSet) (armed : Bool) :
    Option (Except ObjectError Shared) :=
  match s.table, s.audit[tok.cpu]? with
  | some t, some a =>
    if ws.keys.all tok.covers then
      some ((ws.commit t a armed).map fun (t', a') =>
        { table := some t', audit := s.audit.set tok.cpu a' })
    else none
  | _, _ => none

end Krepi.Spec.Objects
