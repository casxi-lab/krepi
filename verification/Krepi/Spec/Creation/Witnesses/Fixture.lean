module

public import Krepi.Spec.Creation.Create

/-!
# Creation: the states of the witnesses

The states on which the witnesses of the entries of the `creation` component
are evaluated, without the staging records, which the witnesses of the staging
add. They are literals, worked out by hand from the contracts of the components
whose fields they hold.

The capacity record is `processes=4 threads=8 endpoints=4 notifications=4
device_grants=1 capability_slots=8 vm_regions=1 reserved_processes=1
reserved_threads=1 reserved_endpoints=1 reserved_notifications=1`, with one
table pool of 1 page and one CPU, and the first pool number is 1, so that the
pools of processes, threads, endpoints and notifications have the numbers 1 to
4. The slot 3 of the last two is the reserved tail of their pool, which no
creation takes. The root is the process R in slot 3, its
thread in slot 7; its child is the process P in slot 0, whose thread S is in
slot 0 of the thread pool. The slot of a process, that of its thread and a slot
of a table differ wherever an entry could take one for another. The budget
ledger has a frequency of 1,000,000 Hz, the epoch 1,000, a period of 100
microseconds, the caps 20, 50 and 20 of control, interactive and background and
a margin of 10.

- `booted` is the state after the boot of the root: R has the limits 3 child
  processes, 3 endpoints, 3 notifications, 128 committed pages and 64 private
  pages of loaded images, of which it uses 18, and the capabilities R[0] to
  itself and R[1] to its thread, with every right of their kinds.
- `parent` is the state after R has created P, with the shares 0 child
  processes, 1 endpoint, 1 notification, 4 committed pages and 8 private pages,
  of which the image takes 3; the masks 31 and 15; the class interactive with
  the ceiling control; and the amounts 0, 30 and 10. R[2] and R[3] name P and S
  with every right, and P[0] and P[1] are their copies in the table of P.

The changes of a state below keep every other field. `run` makes transitions of
the layer of the capabilities component on `caps` alone. Where these release a
process, the thread pool that the ledger sees and the fields of the slots keep
what the release would have cleared; such a state is an input of a check that
does not read them, and no state that the entries reach.
-/

@[expose] public section

namespace Krepi.Spec.Creation.Witnesses

open Krepi.Spec.Objects (Capacities ItemQuota ObjectRef PoolState QuotaRecord Slot)
open Krepi.Spec.Capabilities (Entry)
open Krepi.Spec.Context (Context)

/-- Equality of two `Except` values, decided by their constructors and
payloads; Lean core has no such instance. -/
scoped instance instDecidableEqExcept {ε α : Type} [DecidableEq ε] [DecidableEq α] :
    DecidableEq (Except ε α)
  | .ok a, .ok b => if h : a = b then isTrue (h ▸ rfl) else isFalse fun e => h (Except.ok.inj e)
  | .error a, .error b =>
    if h : a = b then isTrue (h ▸ rfl) else isFalse fun e => h (Except.error.inj e)
  | .ok _, .error _ => isFalse nofun
  | .error _, .ok _ => isFalse nofun

/-! ## The references -/

/-- The capacities. -/
def CAPS : Capacities := ⟨⟨4, 8, 4, 4, 1, 8, 1, 1, 1, 1, 1, 0⟩, 1, 1⟩

/-- The root's process and its thread, and its child and the thread of the
child. -/
def R : ObjectRef := ⟨1, 3, 1⟩
@[inherit_doc R] def RT : ObjectRef := ⟨2, 7, 1⟩
@[inherit_doc R] def P : ObjectRef := ⟨1, 0, 1⟩
@[inherit_doc R] def S : ObjectRef := ⟨2, 0, 1⟩

/-! ## The entries of the tables -/

/-- An empty entry that has never been filled. -/
def EMPTY : Entry :=
  ⟨.empty, 1, 0, .process, 0, .clear, ⟨0, 0, 0⟩, 0, .none, [], .none, .none, .none, .none⟩

/-- The entries of the tables: R[0], R[1], R[2] and R[3], the last two without a
child, and P[0] and P[1]. -/
def ENTRY_R0 : Entry :=
  ⟨.usable, 1, 1, .process, 31, .clear, R, 0, .none, [], .none, .none, .none, .none⟩
@[inherit_doc ENTRY_R0] def ENTRY_R1 : Entry :=
  ⟨.usable, 1, 1, .thread, 15, .clear, RT, 0, .none, [], .none, .none, .none, .none⟩
@[inherit_doc ENTRY_R0] def ENTRY_R2 : Entry :=
  ⟨.usable, 1, 1, .process, 31, .clear, P, 0, .none, [], .none, .none, ⟨0, 1, 0, 1⟩, ⟨0, 1, 0, 1⟩⟩
@[inherit_doc ENTRY_R0] def ENTRY_R3 : Entry :=
  ⟨.usable, 1, 1, .thread, 15, .clear, S, 0, .none, [], .none, .none, ⟨0, 1, 1, 1⟩, ⟨0, 1, 1, 1⟩⟩
@[inherit_doc ENTRY_R0] def ENTRY_P0 : Entry :=
  ⟨.usable, 1, 1, .process, 31, .clear, P, 0, .none, [⟨3, 1, 2, 1⟩], .none, .none, .none, .none⟩
@[inherit_doc ENTRY_R0] def ENTRY_P1 : Entry :=
  ⟨.usable, 1, 1, .thread, 15, .clear, S, 0, .none, [⟨3, 1, 3, 1⟩], .none, .none, .none, .none⟩

/-- The tables that no process has used, of the process slots 1 and 2. -/
def UNUSED : List Entry := List.replicate 8 EMPTY

/-! ## The state after the boot of the root -/

/-- A quota record: the limit, the ordinary and the control usage of child
processes, endpoints, notifications, capability slots, committed pages, loaded
pages and page tables. -/
def quota (a b c d e f g : ItemQuota) : QuotaRecord := ⟨⟨a, b, c, d, e, f, g⟩⟩

/-- A free slot at generation 1, and an allocated one. -/
def FREE : Slot := ⟨.free, 1, .zero⟩
@[inherit_doc FREE] def KERNELS (r : QuotaRecord) : Slot := ⟨.allocated .kernel, 1, r⟩
@[inherit_doc FREE] def ROOTS (r : QuotaRecord) : Slot := ⟨.allocated (.process R), 1, r⟩

/-- The pool of the endpoints, or of the notifications, before any creation, and one
of which every slot has retired, or every slot but that of the reserved tail. -/
def UNUSED_POOL : PoolState := ⟨[FREE, FREE, FREE, FREE], ⟨4, 0, 0⟩⟩
@[inherit_doc UNUSED_POOL] def RETIRED_POOL : PoolState :=
  ⟨List.replicate 4 ⟨.retired, 18446744073709551615, .zero⟩, ⟨0, 0, 4⟩⟩
@[inherit_doc UNUSED_POOL] def TAIL_POOL : PoolState :=
  ⟨List.replicate 3 ⟨.retired, 18446744073709551615, .zero⟩ ++ [FREE], ⟨1, 0, 3⟩⟩

/-- The pool of the threads after the boot of the root. -/
def THREADS : PoolState := ⟨List.replicate 7 FREE ++ [KERNELS .zero], ⟨7, 1, 0⟩⟩

/-- The state after the boot of the root. -/
def booted : Core where
  caps :=
    { kernel :=
        { table :=
            { caps := CAPS, first := 1
              pools :=
                { process :=
                    ⟨[FREE, FREE, FREE, KERNELS (quota ⟨3, 0, 0⟩ ⟨3, 0, 0⟩ ⟨3, 0, 0⟩ ⟨8, 2, 0⟩
                      ⟨128, 0, 0⟩ ⟨64, 18, 0⟩ ⟨1, 1, 0⟩)], ⟨3, 1, 0⟩⟩
                  thread := THREADS
                  endpoint := UNUSED_POOL
                  notification := UNUSED_POOL
                  deviceDirectory := ⟨[KERNELS .zero], ⟨0, 1, 0⟩⟩
                  deviceGrant := ⟨[FREE], ⟨1, 0, 0⟩⟩ }
              kernel :=
                quota ⟨0, 0, 1⟩ ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ }
          audit := ⟨⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩
          held := [⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨2, 0, 18⟩]
          booted := true
          rootStart := ⟨3, 3, 3, 128, 64⟩ }
      tables := [UNUSED, UNUSED, UNUSED, [ENTRY_R0, ENTRY_R1] ++ List.replicate 6 EMPTY]
      counts := ⟨[0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0], [0, 0, 0, 0], [0], [0]⟩ }
  ledger :=
    { state :=
        { ledger :=
            { epoch := 1000, period := 100, caps := ⟨20, 50, 20⟩, margin := 10
              classes := ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, unallocated := ⟨0, 0, 0⟩, rootAdmitted := true }
          records := List.replicate 7 .cleared ++
            [⟨.control, .control, ⟨20, 50, 20⟩, 0, 0, 0, none, .control, 0⟩]
          table :=
            { caps := CAPS, first := 1
              pools :=
                { process := ⟨[FREE, FREE, FREE, FREE], ⟨4, 0, 0⟩⟩
                  thread := THREADS
                  endpoint := UNUSED_POOL
                  notification := UNUSED_POOL
                  deviceDirectory := ⟨[KERNELS .zero], ⟨0, 1, 0⟩⟩
                  deviceGrant := ⟨[FREE], ⟨1, 0, 0⟩⟩ }
              kernel := .zero } }
      creator := List.replicate 8 none
      lentTo := List.replicate 8 none }
  links := List.replicate 4 ⟨none, none, none, none⟩
  alive := [false, false, false, true]
  processOf := List.replicate 7 none ++ [some R]
  bound := [none, none, none, none]
  ready := List.replicate 7 false ++ [true]
  dispatch := none
  asids := [⟨true, 1⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩]
  spaces := [none, none, none, some ⟨1, 1⟩]
  freeFrames := 32
  contexts := List.replicate 7 none ++ [some (Context.new 0x4000001000 0x4000200000)]

/-! ## The state after the creation of the child -/

/-- The quota record of R when it has created P: 1 of its 3 child processes and 4
capability slots used, and the shares of P out of its limits. -/
def QUOTA_R : QuotaRecord :=
  quota ⟨3, 1, 0⟩ ⟨2, 0, 0⟩ ⟨2, 0, 0⟩ ⟨8, 4, 0⟩ ⟨124, 0, 0⟩ ⟨56, 18, 0⟩ ⟨1, 1, 0⟩

/-- The process slots of the state after the creation of the child, with the
quota record of R. -/
def processes (r : QuotaRecord) : PoolState :=
  ⟨[ROOTS (quota ⟨0, 0, 0⟩ ⟨1, 0, 0⟩ ⟨1, 0, 0⟩ ⟨8, 2, 0⟩ ⟨4, 0, 0⟩ ⟨8, 3, 0⟩ ⟨1, 1, 0⟩), FREE, FREE,
    KERNELS r], ⟨2, 2, 0⟩⟩

/-- The table of P, and that of R with the entry `e` in slot 4. -/
def TABLE_P : List Entry := [ENTRY_P0, ENTRY_P1, EMPTY, EMPTY, EMPTY, EMPTY, EMPTY, EMPTY]
@[inherit_doc TABLE_P] def tableR (e : Entry) : List Entry :=
  [ENTRY_R0, ENTRY_R1, ENTRY_R2, ENTRY_R3, e, EMPTY, EMPTY, EMPTY]

/-- The pool of the threads after the creation of the child. The owner of the
slot of S is R. -/
def THREADS_S : PoolState :=
  ⟨[ROOTS .zero, FREE, FREE, FREE, FREE, FREE, FREE, KERNELS .zero], ⟨6, 2, 0⟩⟩

/-- The state after the creation of the child. -/
def parent : Core :=
  { booted with
    caps.kernel.table.pools.process := processes QUOTA_R
    caps.kernel.table.pools.thread := THREADS_S
    caps.kernel.audit := ⟨⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩
    caps.kernel.held := [⟨2, 0, 3⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨4, 0, 18⟩]
    caps.tables := [TABLE_P, UNUSED, UNUSED, tableR EMPTY]
    caps.counts := ⟨[2, 0, 0, 1], [2, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0], [0, 0, 0, 0], [0], [0]⟩
    ledger.state.records :=
      [⟨.interactive, .control, ⟨0, 30, 10⟩, 0, 0, 0, none, .interactive, 0⟩] ++
        List.replicate 6 .cleared ++
          [⟨.control, .control, ⟨20, 20, 10⟩, 0, 0, 0, none, .control, 0⟩]
    ledger.state.table.pools.thread := THREADS_S
    ledger.creator := some 7 :: List.replicate 7 none
    links := [⟨none, none, none, none⟩, ⟨none, none, none, none⟩, ⟨none, none, none, none⟩,
      ⟨some 0, some 0, none, none⟩]
    alive := [true, false, false, true]
    processOf := [some P, none, none, none, none, none, none, some R]
    ready := [true, false, false, false, false, false, false, true]
    asids := [⟨true, 1⟩, ⟨true, 1⟩, ⟨false, 0⟩, ⟨false, 0⟩]
    spaces := [some ⟨2, 1⟩, none, none, some ⟨1, 1⟩]
    freeFrames := 29
    contexts := [some (Context.new 0x4020000000 0x4020010000), none, none, none, none, none, none,
      some (Context.new 0x4000001000 0x4000200000)] }

/-! ## Changes of a state -/

/-- The state after a sequence of transitions of the layer of the capabilities
component on `caps`; a state without a slot of any table when one of them does
not succeed, on which every entry with a slot gives `InvalidSlot`. -/
def run (c : Core) : List Capabilities.Action → Core
  | [] => c
  | a :: as =>
    match c.caps.apply a with
    | some (.ok caps) => run { c with caps } as
    | _ => { c with caps := default }

/-- The state with entry `i` of the table of process slot `p` changed. -/
def editEntry (c : Core) (p i : Nat) (f : Entry → Entry) : Core :=
  { c with caps.tables := c.caps.tables.modify p (·.modify i f) }

/-- The state with the pool of the endpoints, or of the notifications, replaced. -/
def endpointPool (c : Core) (pool : PoolState) : Core :=
  { c with caps.kernel.table.pools.endpoint := pool }
@[inherit_doc endpointPool] def notificationPool (c : Core) (pool : PoolState) : Core :=
  { c with caps.kernel.table.pools.notification := pool }

/-- The state with P no longer alive and not yet reaped, as its kill leaves it. -/
def dying (c : Core) : Core := { c with alive := [false, false, false, true] }

/-- The transitions that reap P with S: the teardown of its table, the return of
its private pages and the reap. -/
def REAP : List Capabilities.Action :=
  [.teardownStep P 0, .kernel (.count P .loadedPages 3 .credit false),
    .kernel (.reap P S .ordinary false)]

end Krepi.Spec.Creation.Witnesses
