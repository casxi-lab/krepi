module

public import Krepi.Statements.Vm.Operations
public import Krepi.Statements.Vm.Pool
public import Krepi.Statements.Vm.Steps
public import Krepi.Spec.Vm.Witnesses.Steps

/-!
# VM: witnesses of the premises

A statement whose premises cannot hold together says nothing. The theorems here give, for
each entry that takes a premise, values of the code and a state of the specification on
which its premises hold together, and arguments on which the entry of the specification
succeeds there, but for what the last paragraph names. None proves a statement.
`check_config` and `Regions::new` take no premise.

**The states** start from `F` of `Krepi.Spec.Vm.Witnesses`, with the processes P, Q and R.
The process R, whose table set is the root table alone, has in `ROOT` a live region without
a committed page; in `MAPPING` the map of its one page is in flight; and in `MAPPED` the
page is mapped and no plan is in flight. In `CHARGED` P has a private page that is charged
and not yet taken, and no region; in `DYING` the tables of P have been reset, and its chain
has two frames; and in `REVOKING` the zero plan of the first is in flight.

**The table set.** Every premise of the five operations holds on `ROOT` with the table set
of R, and `reserve`, `commit` and `release` succeed there (`operations`). Every premise of
`acknowledge` holds on `MAPPING` with a table set on which the map has been executed, and
it succeeds (`mapping`), and so on `REVOKING`, where `TablesExecuted` asks nothing
(`revocation`). What the theorems do not cover is a table set that stands for a space with
a mapped page: with one `decommit` and `mprotect` succeed, and `acknowledge` confirms an
unmap. There is such a set: by `PlansApply` that of `mapping` stands for the space of R on
`MAPPED`. But `Represents` makes a claim on every address, which evaluation does not decide,
and no statement module imports the proof of `PlansApply`. On `MAPPED` the other premises
are shown (`mapped`).
-/

@[expose] public section

open Aeneas KrepiGen.Vm Krepi.Spec.Vm
open Aeneas.Std (Slice U8 U32 U64)
open Krepi.Spec.Objects (ObjectRef WriteSet)
open Krepi.Spec.PageTables (Table Tables isValid)
open Krepi.Spec.Vm.Witnesses
open Krepi.SpecProperties.Vm (Mapping Represents frameAddress toBuild)
open Krepi.Statements.Vm.Objects (refOf tableOf WriteSetRepr)
open Krepi.Statements.Vm.PageTables (lowerOf)

namespace Krepi.Statements.Vm.Witnesses

/-! ## The states -/

/-- `F` with a region of R of one page at the start of the window. -/
def ROOT : State := post (F.reserve R 0x4040000000 1 false)

/-- `ROOT` after the commit of the page, whose map is in flight; and after its
acknowledgement. -/
def MAPPING : State := post (ROOT.commit R 0x4040000000 1 false)
@[inherit_doc MAPPING] def MAPPED : State := post (MAPPING.acknowledge R)

/-- `F` in the creation of P, with one private page to take. -/
def CHARGED : State := loading F 1

/-- `DYING` after the first step of the revocation of P. -/
def REVOKING : State := post (DYING.revokeStep P)

/-- The invariants hold on each state. -/
theorem holds : ∀ s ∈ [ROOT, MAPPING, MAPPED, CHARGED, DYING, REVOKING], s.Holds := by
  refine fun s hs => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> revert s <;> decide +kernel

/-- What the composers give besides: the operations of a process that runs, its creation and
its destruction. No premise of a statement asks for it. -/
theorem composed : ROOT.Running R ∧ MAPPING.Running R ∧ MAPPED.Running R ∧
    CHARGED.Loading P ∧ DYING.Reset P ∧ REVOKING.Reset P := by decide +kernel

/-- Each entry succeeds on a state. -/
theorem succeeds :
    ((ROOT.reserve R 0 1 false).map (·.2) = .ok 0x4040001000 ∧
      (ROOT.commit R 0x4040000000 1 false).map (·.2) =
        .ok (.plan (.map 0x4040000000 0 .userReadWrite)) ∧
      (ROOT.release R 0x4040000000 false).map (·.2) = .ok .done) ∧
    ((MAPPED.decommit R 0x4040000000 1 false).map (·.2) = .ok (.plan (.unmap 0x4040000000)) ∧
      (MAPPED.mprotect R 0x4040000000 1 1 false).map (·.2) =
        .ok (.plan (.unmap 0x4040000000)) ∧
      (MAPPED.mprotect R 0x4040000000 1 3 false).map (·.2) = .ok .done ∧
      (MAPPED.release R 0x4040000000 false).map (·.2) = .ok (.plan (.unmap 0x4040000000))) ∧
    ((MAPPING.acknowledge R).map (·.2) = .ok .done ∧
      (REVOKING.acknowledge P).map (·.2) = .ok (.plan (.zero 0))) ∧
    (CHARGED.take P).map (·.2) = .ok 0x100000 ∧ DYING.pool.next 0x101000 = some 0x100000 ∧
      (DYING.revokeStep P).map (·.2) = .ok (.plan (.zero 1)) := by decide +kernel

/-! ## The values of the code -/

/-- The array of `n` items that begins with `l` and holds `x` after it. -/
def pad {α : Type} (n : Std.Usize) (l : List α) (x : α) : Std.Array α n :=
  .from ((l ++ List.replicate n.val x).take n.val) (by simp)

/-- The slice of at most 64 items. -/
def slice {α : Type} (l : List α) (h : l.length ≤ 64 := by simp) : Slice α :=
  .from l (by scalar_tac)

/-- The references of P and of R. -/
def cP : objects.ObjectRef := ⟨1#u64, 0#u32, 1#u64⟩
@[inherit_doc cP] def cR : objects.ObjectRef := ⟨1#u64, 2#u32, 1#u64⟩

/-- A quota record of the code by its items, in the order of the record. -/
def cQuota (l : List (U64 × U64 × U64)) : objects.QuotaRecord :=
  ⟨pad _ (l.map fun (a, b, c) => (⟨a, b, c⟩ : objects.ItemQuota)) ⟨0#u64, 0#u64, 0#u64⟩⟩

/-- The quota record of P or of Q, with the usage of its committed pages and of its loaded
pages. -/
def cChild (committed loaded : U64) : objects.QuotaRecord :=
  cQuota [(0#u64, 0#u64, 0#u64), (0#u64, 0#u64, 0#u64), (0#u64, 0#u64, 0#u64),
    (8#u64, 2#u64, 0#u64), (9#u64, committed, 0#u64), (4#u64, loaded, 0#u64),
    (33#u64, 33#u64, 0#u64)]

/-- The object table of the states, by the committed and the loaded pages of P and the
committed pages of R. -/
def cTable (committed loaded root : U64) : objects.ObjectTable :=
  let roots : objects.SlotState := .Allocated (.Process cR)
  let free : objects.ObjectSlot := ⟨.Free, 1#u64, 0#u64⟩
  let kernels : objects.ObjectSlot := ⟨.Allocated .Kernel, 1#u64, 0#u64⟩
  { capacities := ⟨3#u32, 3#u32, 1#u32, 1#u32, 1#u32, 8#u32, 2#u32, 1#u32, 1#u32, 0#u32, 0#u32,
      0#u32, 33#u64, 1#u64⟩
    first := 1#u64
    processes := slice [⟨roots, 1#u64, cChild committed loaded, 0#u64⟩,
      ⟨roots, 1#u64, cChild 0#u64 0#u64, 0#u64⟩,
      ⟨.Allocated .Kernel, 1#u64,
        cQuota [(2#u64, 2#u64, 0#u64), (1#u64, 0#u64, 0#u64), (1#u64, 0#u64, 0#u64),
          (8#u64, 6#u64, 0#u64), (2#u64, root, 0#u64), (8#u64, 3#u64, 0#u64),
          (33#u64, 33#u64, 0#u64)], 0#u64⟩]
    threads := slice [⟨roots, 1#u64, 0#u64⟩, ⟨roots, 1#u64, 0#u64⟩, kernels]
    endpoints := slice [free], notifications := slice [free], device_grants := slice [free]
    capability_tables := slice [], directory := kernels
    counts := pad _ [⟨0#u64, 3#u64, 0#u64⟩, ⟨0#u64, 3#u64, 0#u64⟩, ⟨1#u64, 0#u64, 0#u64⟩,
      ⟨1#u64, 0#u64, 0#u64⟩, ⟨0#u64, 1#u64, 0#u64⟩, ⟨1#u64, 0#u64, 0#u64⟩] ⟨0#u64, 0#u64, 0#u64⟩
    kernel := cQuota [(0#u64, 0#u64, 1#u64)] }

/-- The link of no frame. -/
def cNone : U32 := 4294967295#u32

/-- The words of a frame: the frame after it, the frame before it and its kind, with the
word that is not read. -/
def frameWords (next previous kind : U32) : List U32 := [next, previous, kind, 0#u32]

/-- The page pool of the states with the frames `held`, by their words from frame 0 on, and
the heads `p` and `r` of the chains of P and of R; the other frames are free, `count` of them
from `top` on. -/
def cPool (held : List (List U32)) (p r top count : U32)
    (h : ((held ++ [frameWords 1#u32 cNone 0#u32, frameWords 2#u32 cNone 0#u32,
      frameWords 3#u32 cNone 0#u32, frameWords 4#u32 cNone 0#u32, frameWords 5#u32 cNone 0#u32,
      frameWords 6#u32 cNone 0#u32, frameWords 7#u32 cNone 0#u32, frameWords 8#u32 cNone 0#u32,
      frameWords cNone cNone 0#u32].drop held.length).flatten ++
        [p, 0#u32, cNone, 0#u32, r, 0#u32]).length ≤ 64 := by decide +kernel) : vm.Pool :=
  ⟨0x100000#u64, 9#u32, top, count, 3#u32, slice _ h⟩

/-- The page pool with every frame free; with frame 0 committed by R; and with frame 1
committed by P and its private page on frame 0. -/
def cFree : vm.Pool := cPool [] cNone cNone 0#u32 9#u32
@[inherit_doc cFree] def cOne : vm.Pool :=
  cPool [frameWords cNone cNone 1#u32] cNone 0#u32 1#u32 8#u32
@[inherit_doc cFree] def cTwo : vm.Pool :=
  cPool [frameWords cNone 1#u32 2#u32, frameWords 0#u32 cNone 1#u32] 1#u32 cNone 2#u32 7#u32

/-- Two rows: the first with the region of one page at the start of the window, of which
`count` pages are committed, and the second not in use. -/
def cRows (count : U64) : Slice vm.Row :=
  let unused : Std.Array U32 5#usize := pad _ [] 0#u32
  slice [⟨0x4040000000#u64, 1#u64, count, 0#u64, .Live, 0#u32, 0#u32, unused⟩,
    ⟨0#u64, 0#u64, 0#u64, 0#u64, .Live, 0#u32, 0#u32, unused⟩]

/-- A VM head with the first row in use, the set `slots` of the first 64 of the 2 MiB slots
and a cursor. -/
def cHead (slots : U64) (cursor : vm.Cursor) : vm.Regions :=
  ⟨pad _ [1#u64] 0#u64, 1#u32, pad _ [slots] 0#u64, cursor⟩

/-- A VM head without a region. -/
def cEmpty : vm.Regions := ⟨pad _ [] 0#u64, 0#u32, pad _ [] 0#u64, .None⟩

/-- The cursor of the map in flight of `MAPPING`. -/
def cMapping : vm.Cursor :=
  .Commit ⟨1#u32, 0x4040001#u64, 0x4040001#u64, 0x100000#u64⟩

/-- The empty buffer; and one with an item that a composer has staged, the record of the
kernel domain. -/
def cBuffer : objects.WriteSet := ⟨pad _ [] .Kernel, pad _ [] .None, 0#usize⟩
@[inherit_doc cBuffer] def cStaged : objects.WriteSet :=
  ⟨pad _ [] .Kernel, pad _ [.Record (cTable 1#u64 1#u64 0#u64).kernel] .None, 1#usize⟩

/-- The values of the code for a table set of the specification, word by word, with the
record `used`. -/
def codeOf (T : Tables .lower 32) (used : Std.Usize) : page_tables.Tables 32#usize false :=
  let row (t : Nat) : Std.Array U64 512#usize :=
    .from ((List.range 512).map fun i => (⟨(T.entry t i).toBitVec⟩ : U64))
      (by rw [List.length_map, List.length_range]; rfl)
  ⟨.from ((List.range 32).map row) (by rw [List.length_map, List.length_range]; rfl), used⟩

/-- The table set of R on `ROOT`, in the specification and in the code: no table but the
root is in use, and the root is zero. -/
def NEW_TABLES : Tables .lower 32 := .new (.zero 32)
@[inherit_doc NEW_TABLES] def cTables : page_tables.Tables 32#usize false :=
  codeOf NEW_TABLES 1#usize

/-- The physical address of the pool of tables of R. -/
def cBase : U64 := 0x200000#u64

/-! ## The relations of the object table, the pool and the buffer -/

/-- The references and the object tables are those of the states. -/
theorem tables_eq : (refOf cP = P ∧ refOf cR = R) ∧
    tableOf (cTable 0#u64 0#u64 0#u64) = ROOT.kernel.table ∧
    (∀ s ∈ [MAPPING, MAPPED], tableOf (cTable 0#u64 0#u64 1#u64) = s.kernel.table) ∧
    tableOf (cTable 0#u64 1#u64 0#u64) = CHARGED.kernel.table ∧
    ∀ s ∈ [DYING, REVOKING], tableOf (cTable 1#u64 1#u64 0#u64) = s.kernel.table := by
  decide +kernel

private theorem poolRepr {c : vm.Pool} {p : Pool}
    (h : (word64 c.base = p.base ∧ c.frames.val = p.frames ∧ c.processes.val = p.chains.length ∧
        c.count.val = p.stack.length ∧
        4 * p.frames + 2 * p.chains.length ≤ c.metadata.val.length) ∧
      walkFrom (nextFrame c) c.top.val c.count.val = p.stack ∧
      (∀ f ∈ p.stack, f < p.frames ∧ kindWord c f = 0) ∧
      ∀ i < p.chains.length, ChainRepr c i (p.chainAt i)) : PoolRepr c p :=
  ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1, h.1.2.2.2.2⟩, h.2.1, h.2.2.1, h.2.2.2⟩

/-- The page pools are those of the states. -/
theorem pools_eq : PoolRepr cFree ROOT.pool ∧ PoolRepr cOne MAPPING.pool ∧
    PoolRepr cOne MAPPED.pool ∧ PoolRepr cFree CHARGED.pool ∧
    PoolRepr cTwo DYING.pool ∧ PoolRepr cTwo REVOKING.pool :=
  ⟨poolRepr (by decide +kernel), poolRepr (by decide +kernel), poolRepr (by decide +kernel),
    poolRepr (by decide +kernel), poolRepr (by decide +kernel), poolRepr (by decide +kernel)⟩

/-- The buffers: empty, and with the item of a composer, as `revoke_step` takes it for the
VM head of P; and the storage of the metadata has room for the pool. -/
theorem buffers : WriteSetRepr cBuffer .empty ∧
    StagedBefore cStaged ⟨[(.kernel, .record F.kernel.table.kernel)]⟩ (cTable 1#u64 1#u64 0#u64)
      0 ∧
    MetadataRoom 9#u32 cFree.metadata 3#u32 := by
  unfold StagedBefore WriteSetRepr MetadataRoom
  refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> decide +kernel

/-! ## The relation of the VM head -/

private theorem bitsRepr {n : Std.Usize} {words : Std.Array U64 n} {l : List Nat} (c : Nat)
    (near : ∀ k < 64 * n.val, bitAt words k = true ↔ k + c ∈ l)
    (small : ∀ m ∈ l, m < 64 * n.val + c) (k : Nat) : bitAt words k = true ↔ k + c ∈ l := by
  rcases Nat.lt_or_ge k (64 * n.val) with h | h
  · exact near k h
  · have length : words.val.length = n.val := words.property
    have zero : (0#u64).val = 0 := rfl
    rw [bitAt, List.getD_eq_default _ _ (by omega), zero, Nat.zero_testBit]
    exact ⟨nofun, fun m => absurd (small _ m) (by omega)⟩

private theorem headRepr {r : vm.Regions} {rows : Slice vm.Row} {s : State} {i : Nat}
    (head : Regions) (links : List Nat)
    (state : rows.val.length = s.rows ∧ (s.spaceAt i).head = head)
    (linked : Linked 0 r.first.val (nextRow rows) (previousRow rows) links ∧
      links.map (fun link => (rowAt rows link).bind regionOfRow) = head.regions.map some)
    (used : (∀ k < 64 * (4#usize).val, bitAt r.used k = true ↔ k + 1 ∈ links) ∧
      ∀ m ∈ links, m < 64 * (4#usize).val + 1)
    (slots : (∀ k < 64 * (8#usize).val, bitAt r.slots k = true ↔ k + 0 ∈ head.slots) ∧
      ∀ m ∈ head.slots, m < 64 * (8#usize).val + 0)
    (cursor : CursorRepr r rows s.pool r.cursor head.cursor) : HeadRepr r rows s i := by
  refine ⟨state.1, ?_⟩
  rw [state.2]
  exact ⟨⟨links, linked.1, linked.2, bitsRepr 1 used.1 used.2⟩, bitsRepr 0 slots.1 slots.2, cursor⟩

/-- The VM head of `MAPPING`: the region with its page counted, and the cursor of its map. -/
def MAPPING_HEAD : Regions :=
  ⟨[⟨0x4040000000, 1, 1, .live⟩], [0],
    some (.commit ⟨0x4040000000, 0x4040000, 0x4040001, 0⟩)⟩

/-- The VM heads with their rows are those of the states: a region without a page; one with
a page, with a map in flight and without a cursor; no region; and a region whose process is
destroyed, with the zero plan of a revocation in flight in the last. -/
theorem heads : HeadRepr (cHead 0#u64 .None) (cRows 0#u64) ROOT 2 ∧
    HeadRepr (cHead 1#u64 cMapping) (cRows 1#u64) MAPPING 2 ∧
    HeadRepr (cHead 1#u64 .None) (cRows 1#u64) MAPPED 2 ∧
    HeadRepr cEmpty (cRows 0#u64) CHARGED 0 ∧
    HeadRepr (cHead 1#u64 .None) (cRows 1#u64) DYING 0 ∧
    HeadRepr (cHead 1#u64 (.Revoke 0x101000#u64 64#u64)) (cRows 1#u64) REVOKING 0 := by
  refine ⟨headRepr ⟨[⟨0x4040000000, 1, 0, .live⟩], [], none⟩ [1] ?_ ?_ ?_ ?_ trivial,
    headRepr MAPPING_HEAD [1] ?_ ?_ ?_ ?_ ?map,
    headRepr ⟨[⟨0x4040000000, 1, 1, .live⟩], [0], none⟩ [1] ?_ ?_ ?_ ?_ trivial,
    headRepr ⟨[], [], none⟩ [] ?_ ?_ ?_ ?_ trivial,
    headRepr ⟨[⟨0x4040000000, 1, 1, .live⟩], [0], none⟩ [1] ?_ ?_ ?_ ?_ trivial,
    headRepr ⟨[⟨0x4040000000, 1, 1, .live⟩], [0], some (.revoke 1 64)⟩ [1] ?_ ?_ ?_ ?_ ?zero⟩
  case map =>
    change WorkRepr _ _ _ ⟨1#u32, 0x4040001#u64, 0x4040001#u64, 0x100000#u64⟩
      ⟨0x4040000000, 0x4040000, 0x4040001, 0⟩
    decide +kernel
  case zero =>
    change (0x101000#u64).val = REVOKING.pool.addressOf 1 ∧ (64#u64).val = 64
    decide +kernel
  all_goals decide +kernel

/-! ## The relation of the table set -/

private theorem codeOf_eq (T : Tables .lower 32) (used : Std.Usize) (h : T.used = used.val) :
    lowerOf (codeOf T used) = T := by
  have pool : @Eq (Krepi.Spec.PageTables.Pool (32#usize).val)
      (PageTables.poolOf (codeOf T used).pool) T.pool := by
    refine Vector.ext fun t (ht : t < 32) => Vector.ext fun i hi => ?_
    have read : ((codeOf T used).pool.val[t]?.bind fun row => row.val[i]?) =
        some (⟨(T.entry t i).toBitVec⟩ : U64) := by
      simp only [codeOf, Std.Array.from_val, List.getElem?_map, List.getElem?_range ht,
        List.getElem?_range (show i < 512 from hi), Option.map_some, Option.bind_some]
    have table : T.table t = T.pool[t] := dite_eq_left ht
    have entry : T.entry t i = T.pool[t][i] := by rw [Tables.entry, dite_eq_left hi, table]
    simp only [PageTables.poolOf, Vector.getElem_ofFn]
    refine (congrArg (fun o => word64 (o.getD 0#u64)) read).trans ?_
    exact UInt64.ofNat_toNat.trans entry
  have whole := congrArg (fun p => (⟨p, used.val⟩ : Tables .lower 32)) pool
  exact whole.trans (congrArg (fun n => (⟨T.pool, n⟩ : Tables .lower 32)) h.symm)

private theorem newTables_entry (t i : Nat) : NEW_TABLES.entry t i = 0 := by
  simp [NEW_TABLES, Tables.entry, Tables.table, Tables.new, Krepi.Spec.PageTables.Pool.zero,
    Table.zero]

private theorem newTables_points {base : UInt64} {t i c : Nat} :
    ¬ NEW_TABLES.PointsAt base t i c := by
  intro h
  have plain := h.2.1
  rw [newTables_entry] at plain
  exact absurd plain (by decide +kernel)

private theorem newTables_walk2 (base v : UInt64) : NEW_TABLES.walk2 base v = .ok none := by
  have invalid : isValid 0 = false := by decide +kernel
  simp only [Tables.walk2, newTables_entry, invalid]
  rfl

private theorem newTables_walk (base v : UInt64) : NEW_TABLES.walk base v = .ok .root := by
  simp only [Tables.walk, newTables_walk2]
  rfl

private theorem newTables_wellFormed : NEW_TABLES.WellFormed (word64 cBase) (byte 48#u8) := by
  have level2 (t : Nat) : ¬ NEW_TABLES.IsLevel2 (word64 cBase) t :=
    fun ⟨_, h⟩ => newTables_points h
  refine ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, Nat.le_refl 1,
    (by decide : 1 ≤ 32), fun t _ _ => ?_, fun i _ => .inl (newTables_entry 0 i),
    fun t h => absurd h (level2 t), fun t ⟨t2, _, h, _⟩ => absurd h (level2 t2),
    fun _ _ _ => newTables_points, fun c h1 h2 => absurd h1 (Nat.not_le_of_lt h2),
    fun _ _ _ _ _ _ _ h => absurd h newTables_points⟩
  simp [NEW_TABLES, Tables.table, Tables.new, Krepi.Spec.PageTables.Pool.zero]

private theorem newTables_gSlots (base : UInt64) : NEW_TABLES.gSlots base = [] := by
  rw [Tables.gSlots, List.filterMap_eq_nil_iff]
  intro i _
  simp only [newTables_walk2]

private theorem newTables_pSlots (base : UInt64) : NEW_TABLES.pSlots base = [] := by
  simp [Tables.pSlots, newTables_gSlots]

/-- The new table set stands for a space of R without a leaf, when a commit in progress has
yet to map a page of each of its slots. -/
private theorem newTables_represents {s : State} (head : Regions) {tables : Nat}
    (state : s.spaceAt 2 = ⟨head, [], tables, false, 0, 3⟩ ∧ s.occupied 2 = true ∧
      s.pool.base.toNat + Krepi.Spec.PageTables.PAGE_SIZE * s.pool.frames ≤
        2 ^ (byte 48#u8).toNat)
    (slots : ∀ k ∈ head.slots, Mapping head k)
    (count : 1 + toBuild NEW_TABLES (word64 cBase) head = tables) :
    Represents NEW_TABLES (word64 cBase) (byte 48#u8) s 2 := by
  have leaf (v : UInt64) (m : Krepi.Spec.PageTables.Leaf) : ¬ NEW_TABLES.M (word64 cBase) v m := by
    rintro ⟨-, -, ⟨t2, t3, d, h, -⟩ | ⟨t2, d, h, -⟩⟩ <;>
      rw [newTables_walk] at h <;> cases h
  have slot (v : UInt64) : ¬ NEW_TABLES.P (word64 cBase) v := by
    rintro ⟨-, -, t2, t3, d, h⟩
    rw [newTables_walk] at h
    cases h
  have gib (v : UInt64) : ¬ NEW_TABLES.G (word64 cBase) v := by
    rintro ⟨-, -, t2, e2, h⟩
    rw [newTables_walk2] at h
    cases h
  unfold Represents
  rw [state.1]
  exact ⟨state.2.1, rfl, newTables_wellFormed, state.2.2, by simp,
    fun v m h _ => absurd h (leaf v m), fun k _ h => absurd h (slot _),
    fun k hk => .inr (slots k hk), fun h => absurd h (gib _), count⟩

/-- It stands for the space of R on `ROOT`, and on `MAPPING`, where the map has not been
executed: it then has the two tables of the page still to build. -/
theorem represents : Represents NEW_TABLES (word64 cBase) (byte 48#u8) ROOT 2 ∧
    Represents NEW_TABLES (word64 cBase) (byte 48#u8) MAPPING 2 := by
  refine ⟨newTables_represents ⟨[⟨0x4040000000, 1, 0, .live⟩], [], none⟩ (tables := 1)
      (by decide +kernel) (by simp) ?_,
    newTables_represents MAPPING_HEAD (tables := 3) (by decide +kernel) (fun k hk => ?_) ?_⟩
  · simp [toBuild]
  · obtain rfl : k = 0 := List.mem_singleton.mp hk
    exact ⟨_, rfl, 0x4040000, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · simp [toBuild, MAPPING_HEAD, newTables_gSlots, newTables_pSlots]

/-- `Tables::map_page` gives a set with two tables more for the plan in flight on
`MAPPING`. -/
private theorem newTables_map : ∃ T plan, T.used = 3 ∧
    NEW_TABLES.mapPage (UInt64.ofNat (addressOf 0x4040000)) (frameAddress MAPPING.pool 0)
      .userReadWrite (word64 cBase) (byte 48#u8) = .ok (T, plan) := by
  have used : (NEW_TABLES.mapPage (UInt64.ofNat (addressOf 0x4040000))
      (frameAddress MAPPING.pool 0) .userReadWrite (word64 cBase) (byte 48#u8)).map (·.1.used) =
        .ok 3 := by decide +kernel
  cases e : NEW_TABLES.mapPage (UInt64.ofNat (addressOf 0x4040000))
      (frameAddress MAPPING.pool 0) .userReadWrite (word64 cBase) (byte 48#u8) with
  | error y => rw [e] at used; simp [Except.map] at used
  | ok x => rw [e] at used; exact ⟨x.1, x.2, Except.ok.inj used, rfl⟩

/-! ## The premises together -/

/-- The premises of `reserve`, `commit`, `decommit`, `mprotect` and `release` of R hold
together on `ROOT`, with the cap of its `Config`. -/
theorem operations : ROOT.Holds ∧ tableOf (cTable 0#u64 0#u64 0#u64) = ROOT.kernel.table ∧
    HeadRepr (cHead 0#u64 .None) (cRows 0#u64) ROOT (refOf cR).slot.toNat ∧
    PoolRepr cFree ROOT.pool ∧ CapGiven 9#u32 ROOT ∧ WriteSetRepr cBuffer .empty ∧
    TablesGiven cTables cBase 48#u8 ROOT (refOf cR) := by
  have number : (refOf cR).slot.toNat = 2 := by decide +kernel
  have cap : (9#u32).val = ROOT.config.vmPageCap.toNat := by decide +kernel
  have tables : lowerOf cTables = NEW_TABLES := codeOf_eq _ _ rfl
  refine ⟨holds _ (by simp), tables_eq.2.1, ?_, pools_eq.1, cap, buffers.1, fun _ _ => ?_⟩
  · rw [number]
    exact heads.1
  · rw [number, tables]
    exact represents.1

/-- The premises of `acknowledge` of R hold together on `MAPPING`, with a table set on which
the map in flight has been executed. -/
theorem mapping : MAPPING.Holds ∧
    tableOf (cTable 0#u64 0#u64 1#u64) = MAPPING.kernel.table ∧
    HeadRepr (cHead 1#u64 cMapping) (cRows 1#u64) MAPPING (refOf cR).slot.toNat ∧
    PoolRepr cOne MAPPING.pool ∧ WriteSetRepr cBuffer .empty ∧
    ∃ t, TablesExecuted t cBase 48#u8 MAPPING (refOf cR) := by
  have number : (refOf cR).slot.toNat = 2 := by decide +kernel
  have cursor : (MAPPING.spaceAt 2).head.cursor = MAPPING_HEAD.cursor := by decide +kernel
  obtain ⟨T, plan, used, e⟩ := newTables_map
  refine ⟨holds _ (by simp), tables_eq.2.2.1 _ (by simp), ?_, pools_eq.2.1, buffers.1,
    codeOf (T.apply plan) 3#usize, fun _ _ => ?_⟩
  · rw [number]
    exact heads.2.1
  · rw [number]
    refine ⟨NEW_TABLES, represents.2, ?_⟩
    rw [cursor]
    exact ⟨T, plan, e, codeOf_eq _ _ used⟩

/-- The premises of `acknowledge` of P hold together on `REVOKING`, for any table set, and
those of `revoke_step` on `DYING`, with an item that the composer has staged. -/
theorem revocation :
    (REVOKING.Holds ∧ tableOf (cTable 1#u64 1#u64 0#u64) = REVOKING.kernel.table ∧
      HeadRepr (cHead 1#u64 (.Revoke 0x101000#u64 64#u64)) (cRows 1#u64) REVOKING
        (refOf cP).slot.toNat ∧
      PoolRepr cTwo REVOKING.pool ∧ WriteSetRepr cBuffer .empty ∧
      ∀ t base bits, TablesExecuted t base bits REVOKING (refOf cP)) ∧
    DYING.Holds ∧ tableOf (cTable 1#u64 1#u64 0#u64) = DYING.kernel.table ∧
      HeadRepr (cHead 1#u64 .None) (cRows 1#u64) DYING (refOf cP).slot.toNat ∧
      PoolRepr cTwo DYING.pool ∧
      StagedBefore cStaged ⟨[(.kernel, .record F.kernel.table.kernel)]⟩
        (cTable 1#u64 1#u64 0#u64) (refOf cP).slot.toNat := by
  have number : (refOf cP).slot.toNat = 0 := by decide +kernel
  have reset : ¬ REVOKING.Running (refOf cP) := by decide +kernel
  have table := tables_eq.2.2.2.2
  rw [number]
  exact ⟨⟨holds _ (by simp), table _ (by simp), heads.2.2.2.2.2, pools_eq.2.2.2.2.2, buffers.1,
      fun _ _ _ h => absurd h reset⟩,
    holds _ (by simp), table _ (by simp), heads.2.2.2.2.1, pools_eq.2.2.2.2.1, buffers.2.1⟩

/-- The premises of `Pool::take` of P hold together on `CHARGED`, and those of `Pool::next`
and of `Pool::free` on `DYING`. -/
theorem taking :
    (CHARGED.Holds ∧ tableOf (cTable 0#u64 1#u64 0#u64) = CHARGED.kernel.table ∧
      PoolRepr cFree CHARGED.pool) ∧
    (DYING.Holds ∧ PoolRepr cTwo DYING.pool) ∧ PoolSizes cTwo DYING.pool :=
  ⟨⟨holds _ (by simp), tables_eq.2.2.2.1, pools_eq.2.2.2.1⟩,
    ⟨holds _ (by simp), pools_eq.2.2.2.2.1⟩, pools_eq.2.2.2.2.1.sizes⟩

/-- Beside the table set, the premises of `decommit`, `mprotect` and `release` of R hold
together on `MAPPED`. -/
theorem mapped : MAPPED.Holds ∧ tableOf (cTable 0#u64 0#u64 1#u64) = MAPPED.kernel.table ∧
    HeadRepr (cHead 1#u64 .None) (cRows 1#u64) MAPPED 2 ∧ PoolRepr cOne MAPPED.pool :=
  ⟨holds _ (by simp), tables_eq.2.2.1 _ (by simp), heads.2.2.1, pools_eq.2.2.1⟩

end Krepi.Statements.Vm.Witnesses
