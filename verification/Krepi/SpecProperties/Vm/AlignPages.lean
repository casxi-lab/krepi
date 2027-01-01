module

public import Krepi.SpecProperties.Vm.Invariants
public import Krepi.Spec.PageTables.Map
public import Krepi.SpecProperties.PageTables.Properties

/-!
# VM: the alignment with the page tables

The state of this component holds three abstractions of the lower tables of a process: its leaves
that map frames of the pool, the 2 MiB slots of its VM window that hold a level 3 table, and the
number of its tables in use (`Krepi.Spec.Vm.State`). Here they are aligned with the table set of
that process, a `Tables .lower 32` of the page-tables component in its segment of the table pool.
`Represents` relates the two, and three statements follow it through the entries:

- `PlansApply`: a map or an unmap in flight is a plan that `Tables::map_page` or
  `Tables::unmap_page` gives on that table set, without an error, and once it has been executed the
  table set stands for the state after its `acknowledge`;
- `OthersKeepTables`: every other call, and every step of another component that writes no lower
  table of the process, leaves a table set that stands for the state; and for a new process that of
  `Tables::new` stands, the zero tables with the root in use;
- `LookupMatchesLeaves`: `Tables::lookup_page` finds in it the leaves of the state.

**The tables still to build.** A commit counts at its write-back every table that its range needs
(`docs/domains/memory/vm/contract.md`, `Tables and extents`, The count), while the table set takes
each one with the plan of the first page that needs it. Between the two the state is ahead by the
tables that the commit in progress has still to build (`toBuild`), and otherwise by none.

A process whose tables have been reset is not related: its table set holds its root alone, while its
region table keeps the slots until the revocation completes. The reset itself, and the tables and
the pages of the creation of a process, are write plans of other components; the statements that
align those steps with their plans are of those components.
-/

@[expose] public section

namespace Krepi.SpecProperties.Vm

open Krepi.Spec
open Krepi.Spec.Vm
open Krepi.Spec.Objects (ObjectRef)
open Krepi.Spec.PageTables (BLOCK_SIZE Kind PAGE_SIZE Tables descriptor outputAddress)

/-! ## A table set that stands for the space of a process -/

/-- The virtual address of a page, as the entries of a table set take it. -/
def pageAddress (page : Nat) : UInt64 := UInt64.ofNat (addressOf page)

/-- The virtual address of the 2 MiB slot `k` of the VM window. -/
def slotAddress (k : Nat) : UInt64 := UInt64.ofNat (WINDOW.start + BLOCK_SIZE * k)

/-- The physical address of the frame `f`, as the entries of a table set take it. -/
def frameAddress (p : Pool) (f : Nat) : UInt64 := UInt64.ofNat (p.addressOf f)

/-- What a leaf of the state is in the abstract mapping of a table set: a page descriptor of its
kind for its frame. -/
def mappingOf (p : Pool) (l : Leaf) : PageTables.Leaf := ⟨frameAddress p l.frame, l.kind, .page⟩

/-- Whether the commit in progress has a page of the slot `k` that it has not mapped yet, that whose
map is in flight among them. -/
def Mapping (h : Regions) (k : Nat) : Prop :=
  ∃ w : Work, h.cursor = some (.commit w) ∧ ∃ p, w.page ≤ p ∧ p < w.stop ∧ slotOf p = k

/-- The number of the tables of the VM window that a region table records and that the table set at
`base` does not hold: a level 3 table for each of its slots that is not among those of the table set
(`Tables.pSlots`), and the level 2 table of the window when it has a slot and the table set does not
have that table (`Tables.gSlots`). -/
def toBuild (T : Tables .lower 32) (base : UInt64) (h : Regions) : Nat :=
  h.slots.countP (fun k => !(T.pSlots base).contains (slotAddress k)) +
    if h.slots = [] ∨ (T.gSlots base).contains (slotAddress 0) then 0 else 1

/-- The table set `T` in the pool of tables at `base`, with physical addresses of `bits` bits,
stands for the space of process slot `i`, whose process has not had its tables reset:

- it is well-formed, and the page pool ends within the physical addresses;
- every leaf of the space is one of its mappings; and every mapping of a page of the VM window, and
  every mapping of an address of the page pool wherever its page lies, is that of a leaf of the
  space. Its other mappings are the copy of the lower kernel set and the pages of the boot bundle
  and of the root's private allocation, none of which is a frame of the pool;
- each level 3 table that it holds in the VM window is that of a slot of the region table; each slot
  has its level 3 table in the table set, or the commit in progress has yet to map a page of it; and
  the level 2 table of the window is there only with a level 3 table under it;
- its tables in use, with those still to build, are the tables of the space. -/
def Represents (T : Tables .lower 32) (base : UInt64) (bits : UInt8) (s : State) (i : Nat) : Prop :=
  let x := s.spaceAt i
  s.occupied i = true ∧ x.reset = false ∧ T.WellFormed base bits ∧
    s.pool.base.toNat + PAGE_SIZE * s.pool.frames ≤ 2 ^ bits.toNat ∧
    (∀ l ∈ x.leaves, T.M base (pageAddress l.page) (mappingOf s.pool l)) ∧
    (∀ (v : UInt64) (m : PageTables.Leaf), T.M base v m →
      (WINDOW.contains v.toNat = true ∨ s.pool.base.toNat ≤ m.pa.toNat ∧
        m.pa.toNat < s.pool.base.toNat + PAGE_SIZE * s.pool.frames) →
      ∃ l ∈ x.leaves, v = pageAddress l.page ∧ m = mappingOf s.pool l) ∧
    (∀ k < 512, T.P base (slotAddress k) → k ∈ x.head.slots) ∧
    (∀ k ∈ x.head.slots, T.P base (slotAddress k) ∨ Mapping x.head k) ∧
    (T.G base (slotAddress 0) → ∃ k ∈ x.head.slots, T.P base (slotAddress k)) ∧
    T.usedTables + toBuild T base x.head = x.tables

/-! ## The plans of the tables -/

/-- **The plans in flight are those of the table set** (`Terms`, Plan; `Acknowledgement and
reclamation`; `Tables and extents`). Let `T` stand for the space of a process, and let an
`acknowledge` of it succeed.

- When the plan in flight is a map, `Tables::map_page` of its page, frame and kind succeeds on `T`,
  so its tables are free and the page is not mapped; and `T` with the tables that it takes, after
  its write plan, stands for the space after the `acknowledge`.
- When it is an unmap, `Tables::unmap_page` of its page succeeds on `T` and gives the physical
  address of the frame that the next plan zeroes or maps again; and `T` after its write plan stands
  for the space after the `acknowledge`.
Feature: `krepi.kernel.private-memory`. -/
def PlansApply : Prop :=
  ∀ (s s' : State) (process : ObjectRef) (step : Step) (T : Tables .lower 32) (base : UInt64)
    (bits : UInt8), s.Holds → Represents T base bits s process.slot.toNat →
      s.acknowledge process = .ok (s', step) →
        let i := process.slot.toNat
        let inFlight := (s.spaceAt i).head.cursor.map Cursor.plan
        (∀ (address frame : Nat) (kind : Kind), inFlight = some (.map address frame kind) →
          ∃ (T' : Tables .lower 32) (plan : PageTables.Plan),
            T.mapPage (UInt64.ofNat address) (frameAddress s.pool frame) kind base bits =
                .ok (T', plan) ∧ Represents (T'.apply plan) base bits s' i) ∧
        ∀ address : Nat, inFlight = some (.unmap address) →
          ∃ (plan : PageTables.Plan) (frame : Nat),
            T.unmapPage (UInt64.ofNat address) base bits =
                .ok (plan, frameAddress s.pool frame) ∧
              (step = .plan (.zero frame) ∨ ∃ kind, step = .plan (.map address frame kind)) ∧
              Represents (T.apply plan) base bits s' i

/-! ## The steps without a plan of the tables -/

/-- Whether a call confirms a write plan of the lower tables of the process of slot `i`: the
`acknowledge` of that process while a map or an unmap is in flight. -/
def confirmsTables (s : State) (i : Nat) : Call → Bool
  | .acknowledge p =>
    p.slot.toNat == i && match (s.spaceAt i).head.cursor.map Cursor.plan with
      | some (.map ..) | some (.unmap _) => true
      | none | some (.zero _) => false
  | .take _ | .reserve .. | .commit .. | .decommit .. | .mprotect .. | .release ..
  | .revokeStep _ => false

/-- Whether a step of another component writes the lower tables of the process of slot `i` or ends
that process: the plans of its creation that take tables or map a page, their reset, and its reap. A
step that boots the root or creates a process finds its slot without a process. -/
def writesTables (i : Nat) : Other → Bool
  | .tables p _ | .mapLoaded p .. | .reset p | .kernel (.reap p ..) => p.slot.toNat == i
  | .kernel (.bootRoot ..) | .kernel (.create ..) | .kernel (.spawn ..)
  | .kernel (.releaseObject ..) | .kernel (.count ..) | .copy .. | .write .. => false

/-- **The other steps leave the tables as they stand** (`Terms`, Plan; `Tables and extents`, The
count).

- Let `T` stand for the space of the process of slot `i`. After every call that succeeds but the
  `acknowledge` of a map or an unmap of that process, whichever process it names, `T` still stands
  for the space: a commit has counted the tables that it has still to build. So it does after every
  step of another component that does not write the lower tables of that process or end it.
- The step that boots the root or creates a process gives no plan. It leaves a slot that it occupies
  with a space for which the table set of `Tables::new` on a segment of zero tables stands, wherever
  the segment and the page pool lie within the physical addresses. A creation calls no
  `Tables::new`: the segment that the carving leaves has the same tables with the record 0 of those
  in use, and `clone_kernel_from`, its first plan, takes either set and writes the record.
Feature: `krepi.kernel.private-memory`. -/
def OthersKeepTables : Prop :=
  ∀ (s s' : State) (i : Nat) (base : UInt64) (bits : UInt8), s.Holds →
    (∀ T : Tables .lower 32, Represents T base bits s i →
      (∀ c : Call, s.Permits c → s.call c = .ok s' → confirmsTables s i c = false →
        Represents T base bits s' i) ∧
      ∀ o : Other, s.other o = some s' → writesTables i o = false →
        Represents T base bits s' i) ∧
    ∀ a : Objects.Action, s.other (.kernel a) = some s' → s.occupied i = false →
      s'.occupied i = true → PageTables.PoolOk 32 base bits →
        s.pool.base.toNat + PAGE_SIZE * s.pool.frames ≤ 2 ^ bits.toNat →
          Represents (.new (.zero 32)) base bits s' i

/-! ## The lookup -/

/-- **The lookup of a page reads the record of the pages** (`VM window and regions`, The record of
the pages). Let `T` stand for the space of the process of slot `i`. For every page of the VM window,
`Tables::lookup_page` gives a descriptor exactly when the state has a leaf for the page, and
`NotMapped` otherwise; and the descriptor is that of the leaf, whose kind and whose frame it
determines.
Feature: `krepi.kernel.private-memory`. -/
def LookupMatchesLeaves : Prop :=
  ∀ (s : State) (i : Nat) (T : Tables .lower 32) (base : UInt64) (bits : UInt8), s.Holds →
    Represents T base bits s i → ∀ page : Nat, WINDOW.contains (addressOf page) = true →
      match (s.spaceAt i).leafAt page with
      | none => T.lookupPage (pageAddress page) base bits = .error .notMapped
      | some l =>
        let d := descriptor l.kind (frameAddress s.pool l.frame)
        T.lookupPage (pageAddress page) base bits = .ok d ∧ Kind.ofPage d = some l.kind ∧
          s.pool.frameAt (outputAddress d) = some l.frame

end Krepi.SpecProperties.Vm
