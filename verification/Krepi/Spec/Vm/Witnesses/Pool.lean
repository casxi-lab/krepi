module

public import Krepi.Spec.Vm.Witnesses.Fixture

/-!
# VM: witnesses of the configuration and of the page pool

Theorems that witness, on concrete inputs, what `check_config`, `Pool::new`, `Pool::free`,
`Pool::take`, `Pool::next` and `Regions::new` give, each error of `check_config` and of
`Pool::take`, and which of two errors decides when a take breaks two rules
(`docs/domains/memory/vm/contract.md`, `Configuration and the page pool`, `VM window and
regions` and `Errors`). Every expected value is a literal worked out from the contract,
never computed by the specification; each is proved by evaluation.

The states are changes of `F` (`Krepi.Spec.Vm.Witnesses.Fixture`), whose pool starts at
0x100000, so that the frame of the number $n$ is at $0x100000 + 4096\,n$.
-/

@[expose] public section

namespace Krepi.Spec.Vm.Witnesses

/-! ## The configuration -/

/-- A record whose VM part has the bytes `part`. The 48 bytes of the object part, which
`check_config` does not read, are 0xff. -/
def record (part : List UInt8) : List UInt8 := List.replicate 48 0xff ++ part

/-- `check_config` gives the three values and the pages of the two allocations: for the
least values and one process, one page each, and so for 510 processes, whose heads of
chains and the metadata of one frame fill the page; for `root_vm_pages` 256, `vm_page_cap`
512 and the largest `pool_pages`, whose metadata and the head of one chain take 8 bytes
more than 16,384 pages; and for the largest count of processes, whose heads of chains and
the metadata of one frame take 8 bytes more than 8,388,608 pages. -/
theorem checkConfigOk :
    checkConfig (record [1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]) 1 =
        .ok ⟨1, 1, 1, 1, 1⟩ ∧
      checkConfig (record [1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]) 510 =
        .ok ⟨1, 1, 1, 1, 1⟩ ∧
      checkConfig (record [0, 1, 0, 0, 0, 2, 0, 0, 0, 0, 0x40, 0, 0, 0, 0, 0]) 1 =
        .ok ⟨256, 512, 4194304, 4194304, 16385⟩ ∧
      checkConfig (record [1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]) 4294967295 =
        .ok ⟨1, 1, 1, 1, 8388609⟩ := by
  decide +kernel

/-- `check_config` refuses, with `InvalidConfiguration`, a record of 63 bytes; and, in a
record of 64 bytes whose other fields pass, a `root_vm_pages`, a `vm_page_cap` and a
`pool_pages` of 0, a `pool_pages` of 4,194,305 and a `vm_reserved` of 1. -/
theorem checkConfigInvalidConfiguration :
    checkConfig (record [1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]) 1 =
        .error .invalidConfiguration ∧
      checkConfig (record [0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]) 1 =
        .error .invalidConfiguration ∧
      checkConfig (record [1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]) 1 =
        .error .invalidConfiguration ∧
      checkConfig (record [1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) 1 =
        .error .invalidConfiguration ∧
      checkConfig (record [1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0x40, 0, 0, 0, 0, 0]) 1 =
        .error .invalidConfiguration ∧
      checkConfig (record [1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0]) 1 =
        .error .invalidConfiguration := by
  decide +kernel

/-! ## The pool -/

/-- `Pool::new` gives every frame free, the lowest on top of the free stack, and an empty
chain for each process slot; and so it does for a range from 4 GiB on. -/
theorem poolNewOk :
    Pool.new 0x100000 3 2 = ⟨0x100000, 3, [0, 1, 2], [[], []]⟩ ∧
      Pool.new 0x100000000 3 2 = ⟨0x100000000, 3, [0, 1, 2], [[], []]⟩ := by
  decide +kernel

/-- `Pool::free` gives the 3 frames of a new pool, and 2 after the take of one. -/
theorem poolFreeOk :
    (Pool.new 0x100000 3 2).free = 3 ∧
      ((Pool.new 0x100000 3 2).take 0 .loaded).map (·.2.free) = some 2 := by
  decide +kernel

/-! ## `Pool::take` -/

/-- The state after `n` takes of P; a state with a pool of no frame when one fails. -/
def takes (s : State) : Nat → State
  | 0 => s
  | n + 1 =>
    match s.take P with
    | .ok (s, _) => takes s n
    | .error _ => { s with pool := default }

/-- `Pool::take` of P in its creation, with one private page charged and not yet taken,
gives the address of the lowest frame of a new pool of 3, which heads the chain of P as a
loaded frame, and changes nothing else: no quota and no byte of a frame. -/
theorem poolTakeOk :
    (loading (withFrames F 3) 1).Loading P ∧
      (loading (withFrames F 3) 1).take P =
        .ok ({ loading (withFrames F 3) 1 with
          pool := ⟨0x100000, 3, [1, 2], [[⟨0, .loaded⟩], [], []]⟩
          spaces := F.spaces }, 0x100000) := by
  decide +kernel

/-- `Pool::take` resolves the reference before any other check: that of a thread is
`WrongPool`, and that of the slot of P at another generation `StaleReference`, also when
the pool has no free frame. -/
theorem poolTakeBadReference :
    F.take THREAD = .error .wrongPool ∧ F.take STALE = .error .staleReference ∧
      (takes (loading (withFrames F 1) 1) 1).pool.free = 0 ∧
      (takes (loading (withFrames F 1) 1) 1).take STALE = .error .staleReference := by
  decide +kernel

/-- `Pool::take` is `OutOfPages` for the second frame of a pool of one. -/
theorem poolTakeOutOfPages :
    ((loading (withFrames F 1) 2).take P).isOk = true ∧
      (takes (loading (withFrames F 1) 2) 1).take P = .error .outOfPages := by
  decide +kernel

/-! ## `Pool::next` -/

/-- A pool of 4 frames of which P has taken 3. -/
def TAKEN : Pool := (takes (loading (withFrames F 4) 3) 3).pool

/-- `Pool::next` gives the frames of a chain in the reverse of the order of their takes,
from the last to the first, and then none; and none for a free frame, for an address
outside the pool and for one within it that no frame starts at. -/
theorem poolNextOk :
    TAKEN = ⟨0x100000, 4, [3], [[⟨2, .loaded⟩, ⟨1, .loaded⟩, ⟨0, .loaded⟩], [], []]⟩ ∧
      TAKEN.next 0x102000 = some 0x101000 ∧ TAKEN.next 0x101000 = some 0x100000 ∧
      TAKEN.next 0x100000 = none ∧ TAKEN.next 0x103000 = none ∧
      TAKEN.next 0x200000 = none ∧ TAKEN.next 0x102001 = none := by
  decide +kernel

/-! ## `Regions::new` -/

/-- `Regions::new` gives a VM head without a region, without a 2 MiB slot that has a table
and without a cursor. -/
theorem regionsNewOk :
    Regions.new.regions = [] ∧ Regions.new.slots = [] ∧ Regions.new.cursor = none :=
  ⟨rfl, rfl, rfl⟩

end Krepi.Spec.Vm.Witnesses
