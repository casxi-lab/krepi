module

public import Krepi.Statements.Vm.ObjectsRepresentation
public import Krepi.Statements.Vm.PageTablesRepresentation
public import Krepi.SpecProperties.Vm.AlignPages

/-!
# VM: the representation of the state

How the values of the code of the `vm` component, as Aeneas translates it into
`KrepiGen.Vm`, stand for a state of its specification, `Krepi.Spec.Vm.State`.

An entry takes the page pool, which is one for the kernel, and the VM head, the
rows and the lower tables of one process, which its composer lends. So the
relation of the state is one relation for each of these arguments, and a
statement takes those of the arguments of its entry: for the object table, that
`Objects.tableOf` of it is the table of the state; `PoolRepr`; `HeadRepr`, of the
VM head with the rows, for the process slot `i`; and for the table set `Represents`
before an operation, `TablesConfirmed` before an `acknowledge` and `TablesBetween`
after a call. What a call does to the other processes is in the state of the
specification after it.

- **The rows.** In the code a region table is rows that are linked in both
  directions; in the specification it is a list. The walk from the first row
  gives that list, the links towards it agree with the walk, and the rows in use
  are those of the walk. A walk that ends visits no row twice, so that is not
  stated apart. The relation leaves open what the code leaves behind: a row that
  is not in use, and the words of a row that the code never reads.
- **The cursor.** That of the code names the row of its operation and the page
  after the one in flight; that of the specification names the region by its
  start and the page in flight.
- **The page pool.** The metadata are words of 32 bits, four for each frame, the
  frame after it, the frame before it, its kind and one that is not read, and
  then two for each process slot, the head of its chain and one that is not read.
  The free stack is linked in one direction and each chain in both. The relation
  leaves open the top of an empty stack, the link of its last frame, the link
  towards the top of every free frame, and the words that are not read.
- **The tables.** `Represents` of `Krepi.SpecProperties.Vm` relates a set of the
  specification with the space of a process. The code records the tables that a
  map takes when it gives the plan, before the plan is executed. So while a map is
  in flight the set of the code is not one that stands for the space, but that
  which `Tables::map_page` gives of one.

The code does not hold the bytes of the frames, whether the tables of a process
have been reset, or the numbers of its private pages that it has still to take
and that lie outside the pool: the relation says nothing of them.
-/

@[expose] public section

open Aeneas
open Aeneas.Std (Slice U8 U32 U64 Usize)
open KrepiGen.Vm
open Krepi.Spec.Vm
open Krepi.Spec.PageTables (Kind Tables)
open Krepi.SpecProperties.Vm (Represents frameAddress)
open Krepi.Statements.Vm.PageTables (kindOf lowerOf WritePlanRepr)

namespace Krepi.Statements.Vm

/-! ## Values -/

/-- An error of the code as the error of the specification of the same name. -/
def errorOf : vm.Error → Error
  | .InvalidConfiguration => .invalidConfiguration
  | .Alignment => .alignment
  | .Length => .length
  | .Window => .window
  | .Protection => .protection
  | .WrongPool => .wrongPool
  | .StaleReference => .staleReference
  | .NoRegion => .noRegion
  | .RegionBounds => .regionBounds
  | .ExecuteDenied => .executeDenied
  | .Overlap => .overlap
  | .WindowFull => .windowFull
  | .Pending => .pending
  | .AlreadyCommitted => .alreadyCommitted
  | .NotCommitted => .notCommitted
  | .QuotaExceeded => .quotaExceeded
  | .CommitLimit => .commitLimit
  | .OutOfTables => .outOfTables
  | .RegionTableFull => .regionTableFull
  | .OutOfPages => .outOfPages
  | .InvalidState => .invalidState
  | .InjectedFault => .injectedFault

/-- A `Config` of the code as that of the specification. The code holds the pages
of the allocation of the page pool as the number of its frames. -/
def configOf (c : vm.Config) : Config :=
  ⟨word32 c.root_vm_pages, word32 c.vm_page_cap, word32 c.pool_pages, c.pool_pages.val,
    c.metadata_pages.val⟩

/-- Whether the number `k` is in a set of the code: the bit `k % 64` of its word
`k / 64`, none beyond the words. -/
def bitAt {n : Usize} (words : Aeneas.Std.Array U64 n) (k : Nat) : Bool :=
  (words.val.getD (k / 64) 0#u64).val.testBit (k % 64)

/-- The numbers `l` are linked in both directions: a walk from `first` by `next`
gives them in their order and ends with `no`, which stands for no number, and
`previous` of each is the one before it, `no` for the first. -/
abbrev Linked (no first : Nat) (next previous : Nat → Nat) (l : List Nat) : Prop :=
  first = l.headD no ∧ l.map next = (l ++ [no]).tail ∧ l.map previous = (no :: l).dropLast

/-! ## The regions -/

/-- The row of a link, which is the number of a row plus 1: none for 0, the link
of no row, and for one beyond the rows. -/
def rowAt (rows : Slice vm.Row) : Nat → Option vm.Row
  | 0 => none
  | n + 1 => rows.val[n]?

/-- The links of the row of a link, 0 where there is no row: to the region after
it, and to the region before it. -/
def nextRow (rows : Slice vm.Row) (link : Nat) : Nat := (rowAt rows link).elim 0 (·.next.val)
@[inherit_doc nextRow] def previousRow (rows : Slice vm.Row) (link : Nat) : Nat :=
  (rowAt rows link).elim 0 (·.previous.val)

/-- The region of a row: none for a live row whose progress is not 0, since a
release starts at the progress of the row, whatever its phase. -/
def regionOfRow (row : vm.Row) : Option Region :=
  match row.phase with
  | .Live =>
    if row.progress.val = 0 then some ⟨row.start.val, row.pages.val, row.count.val, .live⟩
    else none
  | .Pending => some ⟨row.start.val, row.pages.val, row.count.val, .pending row.progress.val⟩

/-- The row of the link `link` is in use and holds the region that starts at
`start`. -/
abbrev InRow (r : vm.Regions) (rows : Slice vm.Row) (start link : Nat) : Prop :=
  (rowAt rows link).map (·.start.val) = some start ∧ bitAt r.used (link - 1) = true

/-- The rows of the code hold the regions, in address order: they are linked in
both directions from the first row of the VM head, and the set of the rows in use
is that of these rows, so it has no number beyond the rows. -/
def RowsRepr (r : vm.Regions) (rows : Slice vm.Row) (regions : List Region) : Prop :=
  ∃ links : List Nat, Linked 0 r.first.val (nextRow rows) (previousRow rows) links ∧
    links.map (fun link => (rowAt rows link).bind regionOfRow) = regions.map some ∧
    ∀ k, bitAt r.used k = true ↔ k + 1 ∈ links

/-- The pages of an operation of the code stand for those of the specification:
its row holds the region, its next page is that after the page in flight, and its
frame is the physical address of the frame. -/
abbrev WorkRepr (r : vm.Regions) (rows : Slice vm.Row) (p : Pool) (c : vm.Work) (w : Work) : Prop :=
  InRow r rows w.region c.row.val ∧ c.next.val = w.page + 1 ∧ c.stop.val = w.stop ∧
    c.frame.val = p.addressOf w.frame

/-- The cursor of the code stands for that of the specification: of the same
operation, with the same plan in flight, or none for none. -/
def CursorRepr (r : vm.Regions) (rows : Slice vm.Row) (p : Pool) :
    vm.Cursor → Option Cursor → Prop
  | .None, none => True
  | .Commit c, some (.commit w) => WorkRepr r rows p c w
  | .Decommit c z, some (.decommit w zeroing) => WorkRepr r rows p c w ∧ z = zeroing
  | .Mprotect c k m, some (.mprotect w kind mapping) =>
    WorkRepr r rows p c w ∧ kindOf k = kind ∧ m = mapping
  | .Release c z, some (.release w zeroing) => WorkRepr r rows p c w ∧ z = zeroing
  | .Revoke f n, some (.revoke frame left) => f.val = p.addressOf frame ∧ n.val = left
  | _, _ => False

/-- A VM head of the code with its rows stands for a region table of the
specification, whose frames are those of the pool `p`: the rows, the set of the
2 MiB slots with a level 3 table, each below 512, and the cursor. -/
structure RegionsRepr (r : vm.Regions) (rows : Slice vm.Row) (h : Regions) (p : Pool) : Prop where
  rows_eq : RowsRepr r rows h.regions
  slots_eq : ∀ k, bitAt r.slots k = true ↔ k ∈ h.slots
  cursor_eq : CursorRepr r rows p r.cursor h.cursor

/-- A VM head of the code with its rows stands for the region table of process
slot `i` of the state, and the rows are as many as the capacity record gives. -/
def HeadRepr (r : vm.Regions) (rows : Slice vm.Row) (s : State) (i : Nat) : Prop :=
  rows.val.length = s.rows ∧ RegionsRepr r rows (s.spaceAt i).head s.pool

/-! ## The page pool -/

/-- The link of no frame, $2^{32} - 1$. -/
def NO_FRAME : Nat := 0xffffffff

/-- The word `k` of the frame metadata, 0 beyond them. -/
def wordAt (p : vm.Pool) (k : Nat) : Nat := (p.metadata.val.getD k 0#u32).val

/-- The words of the frame `f`: the frame after it, below it on the free stack or
away from the head on a chain; the frame before it on a chain, towards the head;
and its kind. -/
def nextFrame (p : vm.Pool) (f : Nat) : Nat := wordAt p (4 * f)
@[inherit_doc nextFrame] def previousFrame (p : vm.Pool) (f : Nat) : Nat := wordAt p (4 * f + 1)
@[inherit_doc nextFrame] def kindWord (p : vm.Pool) (f : Nat) : Nat := wordAt p (4 * f + 2)

/-- The word of the head of the chain of process slot `i`, after the words of the
frames. -/
def chainHead (p : vm.Pool) (i : Nat) : Nat := wordAt p (4 * p.frames.val + 2 * i)

/-- The `n` numbers of a walk from `f` by `next`. -/
def walkFrom (next : Nat → Nat) : Nat → Nat → List Nat
  | _, 0 => []
  | f, n + 1 => f :: walkFrom next (next f) n

/-- The word of the kind of a frame that a process holds; that of a free frame
is 0. -/
def wordOfKind : FrameKind → Nat
  | .committed => 1
  | .loaded => 2

/-- The numbers of a page pool of the code are those of the pool of the
specification: the physical address of frame 0, the frames, the process slots and
the free frames; and the metadata have the words of each frame and of each process
slot. -/
structure PoolSizes (p : vm.Pool) (P : Pool) : Prop where
  base_eq : word64 p.base = P.base
  frames_eq : p.frames.val = P.frames
  processes_eq : p.processes.val = P.chains.length
  count_eq : p.count.val = P.stack.length
  room : 4 * P.frames + 2 * P.chains.length ≤ p.metadata.val.length

/-- The chain of process slot `i` of the code is `chain`: linked in both
directions from its head, each frame with the word of its kind. -/
abbrev ChainRepr (p : vm.Pool) (i : Nat) (chain : List Holding) : Prop :=
  Linked NO_FRAME (chainHead p i) (nextFrame p) (previousFrame p) (chain.map (·.frame)) ∧
    chain.map (fun h => kindWord p h.frame) = chain.map fun h => wordOfKind h.kind

/-- A page pool of the code stands for that of the specification: its numbers, the
free stack from its top, of free frames of the pool, and the chain of each process
slot. -/
structure PoolRepr (p : vm.Pool) (P : Pool) : Prop where
  sizes : PoolSizes p P
  stack_eq : walkFrom (nextFrame p) p.top.val p.count.val = P.stack
  stack_free : ∀ f ∈ P.stack, f < P.frames ∧ kindWord p f = 0
  chains_eq : ∀ i < P.chains.length, ChainRepr p i (P.chainAt i)

/-- The backward function `back` of a page pool `p` that an entry takes by `&mut`
writes the metadata in place: when the borrow of the storage ends, it gives that
storage the metadata of the pool as they are then, and every other field of `p`.
The entry gives back as many words as it took, in `p'`. -/
def PoolInPlace (p p' : vm.Pool) (back : vm.Pool → vm.Pool) : Prop :=
  p'.metadata.val.length = p.metadata.val.length ∧
    ∀ q, back q = { p with metadata := q.metadata }

/-! ## The tables -/

/-- The table set `t` of the code, at `base` and with physical addresses of `bits`
bits, stands for the space of process slot `i` before the plan in flight, if there
is one, has been executed. There is a set `T` of the specification that stands for
the space (`Represents`), so the tables of the process have not been reset. While
a map is in flight, `t` is what `Tables::map_page` gives of `T` for the page, the
frame and the kind of the plan, with the tables that the plan takes recorded and
none of it written; otherwise it is `T`. -/
def TablesBetween (t : page_tables.Tables 32#usize false) (base : U64) (bits : U8) (s : State)
    (i : Nat) : Prop :=
  ∃ T : Tables .lower 32, Represents T (word64 base) (byte bits) s i ∧
    match (s.spaceAt i).head.cursor.map Cursor.plan with
    | some (.map address frame kind) =>
      ∃ plan, T.mapPage (UInt64.ofNat address) (frameAddress s.pool frame) kind (word64 base)
        (byte bits) = .ok (lowerOf t, plan)
    | none | some (.unmap _) | some (.zero _) => lowerOf t = T

/-- The table set `t` of the code stands for the space of process slot `i` once the
plan in flight has been executed and before its acknowledgement. There is a set `T`
of the specification that stands for the space, which takes the effect of a plan
only with the acknowledgement; and `t` is what `Tables::map_page` or
`Tables::unmap_page` gives of `T` for the plan, with its write plan executed
(`Tables.apply`). A zero plan writes no table, so `t` is then `T`, as without a
plan. -/
def TablesConfirmed (t : page_tables.Tables 32#usize false) (base : U64) (bits : U8) (s : State)
    (i : Nat) : Prop :=
  ∃ T : Tables .lower 32, Represents T (word64 base) (byte bits) s i ∧
    match (s.spaceAt i).head.cursor.map Cursor.plan with
    | some (.map address frame kind) =>
      ∃ T' plan, T.mapPage (UInt64.ofNat address) (frameAddress s.pool frame) kind (word64 base)
        (byte bits) = .ok (T', plan) ∧ lowerOf t = T'.apply plan
    | some (.unmap address) =>
      ∃ plan page, T.unmapPage (UInt64.ofNat address) (word64 base) (byte bits) =
        .ok (plan, page) ∧ lowerOf t = T.apply plan
    | none | some (.zero _) => lowerOf t = T

/-! ## Steps -/

/-- A step without a write plan stands for that of the specification: the zero plan
of a frame by its physical address, `Again`, or the result. A copy stands for none,
since no entry of this component gives one, and `Failed` for none. -/
def FrameStep (p : Pool) : vm.Step → Step → Prop
  | .Frame (.Zero f), .plan (.zero frame) => f.val = p.addressOf frame
  | .Again, .again => True
  | .Done, .done => True
  | _, _ => False

/-- A step of an entry that takes the table set `t` and leaves `t'` stands for that
of the specification. The write plan of a map is that which `Tables::map_page` gives
of `t`, and `t'` the set that it gives; the write plan of an unmap is that of
`Tables::unmap_page`. With any plan but a map, and without one, `t'` is `t`. So an
entry writes no descriptor itself, whatever page it is of, and gives no plan for
another page. -/
def TableStep (t t' : page_tables.Tables 32#usize false) (base : U64) (bits : U8) (p : Pool) :
    vm.Step → Step → Prop
  | .Write w, .plan (.map address frame kind) =>
    ∃ plan, (lowerOf t).mapPage (UInt64.ofNat address) (frameAddress p frame) kind (word64 base)
      (byte bits) = .ok (lowerOf t', plan) ∧ WritePlanRepr w plan
  | .Write w, .plan (.unmap address) =>
    lowerOf t' = lowerOf t ∧ ∃ plan page,
      (lowerOf t).unmapPage (UInt64.ofNat address) (word64 base) (byte bits) = .ok (plan, page) ∧
        WritePlanRepr w plan
  | step, given => lowerOf t' = lowerOf t ∧ FrameStep p step given

end Krepi.Statements.Vm
