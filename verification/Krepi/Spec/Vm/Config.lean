module

public import Krepi.Spec.Vm.Basic

/-!
# VM: the VM part of the capacity record

`vm::check_config` with its value type `vm::Config` (`docs/domains/memory/vm/contract.md`,
`Configuration and the page pool`).

The VM part of a capacity record is its bytes 48 to 63, four unsigned 32-bit fields,
little-endian (`Part.decode`), after the object part, which the objects component reads,
and before the loading part, which belongs to the dispatch component.
`check_config(record, processes)` checks the bytes, as untrusted input, in three checks
that share one error, `InvalidConfiguration`:

- the record holds its bytes up to the end of its VM part;
- `root_vm_pages`, `vm_page_cap` and `pool_pages` are each at least 1, and `pool_pages` is
  at most `MAX_POOL_PAGES`;
- `vm_reserved` is 0.

It gives the three values and the pages of the two allocations that the boot wiring
carves, the page pool and the frame metadata. The metadata has 16 bytes for each frame and
8 for the head of the committed chain of each process slot, rounded up to whole pages; the
count is computed exactly on `Nat`, since the boot wiring takes `processes` from the
record before the objects component has checked it, so that it is any number of 32 bits.

The function writes nothing. That the boot publishes the `Config` once is stated with the
tokens of the shared fields. The owner identities of the two allocations and their carving
are not in the specification: the page ownership table, which records them, belongs to the
page-tables component.
-/

@[expose] public section

namespace Krepi.Spec.Vm

open Krepi.Spec.Objects (le32)
open Krepi.Spec.PageTables (PAGE_SIZE)

/-! ## The bytes of the VM part -/

/-- The end of the VM part of a capacity record, 64 bytes. -/
def RECORD_END : Nat := 64

/-- The VM part of a capacity record: its four fields, in the order of the field table of
`Configuration and the page pool`. -/
structure Part where
  rootVmPages : UInt32
  vmPageCap : UInt32
  poolPages : UInt32
  vmReserved : UInt32
  deriving DecidableEq, Repr, Inhabited

/-- The VM part of the bytes of a record, or none when they end before it does. The bytes
from 64 on are the loading part, which this component does not read. -/
def Part.decode (bytes : List UInt8) : Option Part :=
  if bytes.length < RECORD_END then none
  else some ⟨le32 bytes 48, le32 bytes 52, le32 bytes 56, le32 bytes 60⟩

/-- Check 2 on a decoded part: the three counts of pages at least 1, and the frames of the
page pool at most `MAX_POOL_PAGES`. -/
def Part.check2 (p : Part) : Bool :=
  1 ≤ p.rootVmPages.toNat && 1 ≤ p.vmPageCap.toNat && 1 ≤ p.poolPages.toNat &&
    p.poolPages.toNat ≤ MAX_POOL_PAGES

/-- Check 3: the reserved field is 0. -/
def Part.check3 (p : Part) : Bool := p.vmReserved == 0

/-! ## The allocations -/

/-- The bytes of the metadata of one frame, and of the head of the committed chain of one
process slot. -/
def FRAME_BYTES : Nat := 16
@[inherit_doc FRAME_BYTES] def HEAD_BYTES : Nat := 8

/-- The pages of the frame metadata of `frames` frames and `processes` process slots: the
least number of pages that holds its bytes. -/
def metadataPages (frames processes : Nat) : Nat :=
  (FRAME_BYTES * frames + HEAD_BYTES * processes + 0xfff) / PAGE_SIZE

/-! ## `check_config` -/

/-- `vm::Config`: the values of the VM part that the boot and the entries read, the root's
starting limit of committed VM pages, the cap of the committed VM pages of each process
and the frames of the page pool; and the pages of the two allocations, in the order in
which the boot wiring carves them, those of the page pool and those of the frame
metadata. -/
structure Config where
  rootVmPages : UInt32
  vmPageCap : UInt32
  poolPages : UInt32
  poolAllocation : Nat
  metadataAllocation : Nat
  deriving DecidableEq, Repr, Inhabited

/-- `vm::check_config(record, processes)`: the three checks in their order on the bytes of
the record, and then the `Config` for the process capacity `processes`, which the boot
wiring reads from the first 4 bytes of the record and passes as 0 for a shorter one. -/
def checkConfig (record : List UInt8) (processes : UInt32) : Except Error Config :=
  match Part.decode record with
  -- 1. The bytes up to the end of the VM part.
  | none => .error .invalidConfiguration
  | some p =>
    -- 2. The counts of pages.
    if !p.check2 then .error .invalidConfiguration
    -- 3. The reserved field.
    else if !p.check3 then .error .invalidConfiguration
    else .ok
      { rootVmPages := p.rootVmPages, vmPageCap := p.vmPageCap, poolPages := p.poolPages
        poolAllocation := p.poolPages.toNat
        metadataAllocation := metadataPages p.poolPages.toNat processes.toNat }

end Krepi.Spec.Vm
