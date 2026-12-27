module

public import Krepi.Spec.Vm.State

/-!
# VM: the states of the witnesses

The state on which the witnesses of the entries of the `vm` component are evaluated, and
the changes of it that they share. They are literals, worked out by hand from the
contracts of the components whose fields they hold.

The capacity record is `processes=3 threads=3 endpoints=1 notifications=1 device_grants=1
capability_slots=8 vm_regions=2 reserved_processes=1 reserved_threads=1`, with 33 pages in
the table segment of a process and one CPU; its VM part is `root_vm_pages=20 vm_page_cap=9
pool_pages=9`. The first pool number is 1, so that the pools of processes and threads have
the numbers 1 and 2. The page pool has its frames 0 to 8 from the physical address
0x100000.

`F` is the state after the boot of the root and the creation of two processes by it,
before any call of theirs:

- the root R in slot 2, the reserved tail, with 3 private pages in its private allocation,
  which no witness uses;
- P in slot 0 and Q in slot 1, each with a limit of 9 committed pages and of 4 private
  pages of loaded images, no private page and 2 capabilities, and with 30 tables in use
  for the pages of their images.

An image always has the pages of its initial stack; P and Q have none here, so that every
frame of the pool is free and a witness counts from 0. `loading` gives a process pages
that are charged and not yet taken. The changes of a state below keep every other field.
-/

@[expose] public section

namespace Krepi.Spec.Vm.Witnesses

open Krepi.Spec.Objects (Capacities ItemQuota ObjectRef PoolState QuotaRecord Slot)

/-- Equality of two `Except` values, decided by their constructors and payloads; Lean core
has no such instance. -/
scoped instance instDecidableEqExcept {ε α : Type} [DecidableEq ε] [DecidableEq α] :
    DecidableEq (Except ε α)
  | .ok a, .ok b => if h : a = b then isTrue (h ▸ rfl) else isFalse fun e => h (Except.ok.inj e)
  | .error a, .error b =>
    if h : a = b then isTrue (h ▸ rfl) else isFalse fun e => h (Except.error.inj e)
  | .ok _, .error _ => isFalse nofun
  | .error _, .ok _ => isFalse nofun

/-! ## The references -/

/-- The capacities. -/
def CAPS : Capacities := ⟨⟨3, 3, 1, 1, 1, 8, 2, 1, 1, 0, 0, 0⟩, 33, 1⟩

/-- The process P, the process Q and the root's process R. -/
def P : ObjectRef := ⟨1, 0, 1⟩
@[inherit_doc P] def Q : ObjectRef := ⟨1, 1, 1⟩
@[inherit_doc P] def R : ObjectRef := ⟨1, 2, 1⟩

/-- Two references that do not resolve: that of the thread of P, in the pool of the
threads, and one of the slot of P at the next generation. -/
def THREAD : ObjectRef := ⟨2, 0, 1⟩
@[inherit_doc THREAD] def STALE : ObjectRef := ⟨1, 0, 2⟩

/-! ## The object table -/

/-- A quota record: the limit, the ordinary and the control usage of child processes,
endpoints, notifications, capability slots, committed pages, loaded pages and page
tables. -/
def quota (a b c d e f g : ItemQuota) : QuotaRecord := ⟨⟨a, b, c, d, e, f, g⟩⟩

/-- A free slot at generation 1, one owned by the kernel domain and one owned by R. -/
def FREE : Slot := ⟨.free, 1, .zero⟩
@[inherit_doc FREE] def KERNELS (r : QuotaRecord) : Slot := ⟨.allocated .kernel, 1, r⟩
@[inherit_doc FREE] def ROOTS (r : QuotaRecord) : Slot := ⟨.allocated (.process R), 1, r⟩

/-- The quota record of P or of Q with its items of committed pages and of loaded
pages. -/
def child (committed loaded : ItemQuota) : QuotaRecord :=
  quota ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ ⟨8, 2, 0⟩ committed loaded ⟨33, 33, 0⟩

/-- The quota record of R, out of whose limits the shares of P and Q are split. -/
def QUOTA_R : QuotaRecord :=
  quota ⟨2, 2, 0⟩ ⟨1, 0, 0⟩ ⟨1, 0, 0⟩ ⟨8, 6, 0⟩ ⟨2, 0, 0⟩ ⟨8, 3, 0⟩ ⟨33, 33, 0⟩

/-- A pool of one free slot. -/
def UNUSED_POOL : PoolState := ⟨[FREE], ⟨1, 0, 0⟩⟩

/-! ## The state `F` -/

/-- The space of a process whose creation is complete: 30 tables in use, and none of them
of the VM window. -/
def CREATED : Space := ⟨⟨[], [], none⟩, [], 30, false, 0, 0⟩

/-- The state of the witnesses. -/
def F : State where
  kernel :=
    { table :=
        { caps := CAPS, first := 1
          pools :=
            { process :=
                ⟨[ROOTS (child ⟨9, 0, 0⟩ ⟨4, 0, 0⟩), ROOTS (child ⟨9, 0, 0⟩ ⟨4, 0, 0⟩),
                  KERNELS QUOTA_R], ⟨0, 3, 0⟩⟩
              thread := ⟨[ROOTS .zero, ROOTS .zero, KERNELS .zero], ⟨0, 3, 0⟩⟩
              endpoint := UNUSED_POOL
              notification := UNUSED_POOL
              deviceDirectory := ⟨[KERNELS .zero], ⟨0, 1, 0⟩⟩
              deviceGrant := UNUSED_POOL }
          kernel :=
            quota ⟨0, 0, 1⟩ ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ }
      audit := ⟨⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩
      held := [⟨2, 0, 0⟩, ⟨2, 0, 0⟩, ⟨6, 0, 3⟩]
      booted := true
      rootStart := ⟨2, 1, 1, 20, 16⟩ }
  config := ⟨20, 9, 9, 9, 1⟩
  pool := ⟨0x100000, 9, [0, 1, 2, 3, 4, 5, 6, 7, 8], [[], [], []]⟩
  contents := [0, 0, 0, 0, 0, 0, 0, 0, 0]
  spaces := [CREATED, CREATED, ⟨⟨[], [], none⟩, [], 1, false, 0, 3⟩]

/-! ## Changes of a state -/

/-- The state with the space of P replaced. -/
def withSpace (s : State) (x : Space) : State := { s with spaces := s.spaces.set 0 x }

/-- The state with the quota record of P and its abstract counts replaced. -/
def withQuota (s : State) (committed loaded : ItemQuota) : State :=
  { s with
    kernel.table.pools.process.slots :=
      s.kernel.table.pools.process.slots.set 0 (ROOTS (child committed loaded))
    kernel.held :=
      s.kernel.held.set 0
        ⟨2, committed.ordinary.toNat, loaded.ordinary.toNat⟩ }

/-- `s` with a pool of `n` free frames, from the same address. -/
def withFrames (s : State) (n : Nat) : State :=
  { s with
    config.poolPages := UInt32.ofNat n
    config.poolAllocation := n
    pool := ⟨0x100000, n, List.range n, [[], [], []]⟩
    contents := List.replicate n 0 }

/-- `s` with the cap `n` of the committed pages of a process. -/
def withCap (s : State) (n : UInt32) : State := { s with config.vmPageCap := n }

/-- `s` with `n` rows in each region table. -/
def withRows (s : State) (n : UInt32) : State :=
  { s with kernel.table.caps.record.vmRegions := n }

/-- `s` with `n` tables of P in use. -/
def withTables (s : State) (n : Nat) : State :=
  { s with spaces := s.spaces.modify 0 ({ · with tables := n }) }

/-- `s` in the commit of the creation of P, which has charged `n` private pages and taken
none of them. -/
def loading (s : State) (n : Nat) : State :=
  { withQuota s ⟨9, 0, 0⟩ ⟨4, UInt64.ofNat n, 0⟩ with
    spaces := s.spaces.modify 0 ({ · with untaken := n }) }

end Krepi.Spec.Vm.Witnesses
