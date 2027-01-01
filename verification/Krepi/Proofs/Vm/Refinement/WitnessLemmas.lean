module

public import Krepi.Statements.Vm.Witnesses
public import Krepi.Proofs.Vm.StandsLemmas
public import Krepi.Proofs.PageTables.Refinement.BasicLemmas
import Mathlib.Util.CountHeartbeats

/-!
# VM: witnesses of a table set with a mapped page

`Krepi.Statements.Vm.Witnesses` gives values on which the premises of the refinement statements
hold together, but no table set that stands for a space with a mapped page. Here is one, by the
maps and unmaps of `Krepi.Proofs.Vm.StandsLemmas`:

- `mapped_operations`: on `MAPPED` every premise of `decommit`, `mprotect` and `release` holds,
  and the premise on the table set says something: the reference resolves, no plan is in flight,
  and the page is mapped;
- `unmapped_steps`: after each of the three entries, when the unmap of the page has been
  executed, every premise of `acknowledge` holds, a plan of a running process is in flight, and
  the entry of the specification succeeds.
-/

@[expose] public section

open Aeneas KrepiGen.Vm Krepi.Spec.Vm
open Aeneas.Std (Slice U32)
open Krepi.Spec.PageTables (Tables)
open Krepi.Spec.Vm.Witnesses
open Krepi.SpecProperties.Vm (Mapping Represents pageAddress)
open Krepi.Statements Krepi.Statements.Vm Krepi.Statements.Vm.Witnesses
open Krepi.Statements.Vm.Objects (refOf tableOf WriteSetRepr)
open Krepi.Statements.Vm.PageTables (lowerOf)
open Krepi.Proofs.Vm.SlotLemmas Krepi.Proofs.Vm.StandsLemmas
open Krepi.Proofs.PageTables.Refinement (lt_usize_pow)

namespace Krepi.Proofs.Vm.Refinement.WitnessLemmas

/-! ## Table sets of the code -/

/-- The value that `codeOf` makes of a table set is that set: a copy of the theorem of this name in
`Krepi.Statements.Vm.Witnesses`, which is private there. -/
private theorem codeOf_eq (T : Tables .lower 32) (used : Std.Usize) (h : T.used = used.val) :
    lowerOf (codeOf T used) = T := by
  have pool : @Eq (Krepi.Spec.PageTables.Pool (32#usize).val)
      (Krepi.Statements.Vm.PageTables.poolOf (codeOf T used).pool) T.pool := by
    refine Vector.ext fun t (ht : t < 32) => Vector.ext fun i hi => ?_
    have read : ((codeOf T used).pool.val[t]?.bind fun row => row.val[i]?) =
        some (⟨(T.entry t i).toBitVec⟩ : Std.U64) := by
      simp only [codeOf, Std.Array.from_val, List.getElem?_map, List.getElem?_range ht,
        List.getElem?_range (show i < 512 from hi), Option.map_some, Option.bind_some]
    have table : T.table t = T.pool[t] := dite_eq_left ht
    have entry : T.entry t i = T.pool[t][i] := by rw [Tables.entry, dite_eq_left hi, table]
    simp only [Krepi.Statements.Vm.PageTables.poolOf, Vector.getElem_ofFn]
    refine (congrArg (fun o => word64 (o.getD 0#u64)) read).trans ?_
    exact UInt64.ofNat_toNat.trans entry
  have whole := congrArg (fun p => (⟨p, used.val⟩ : Tables .lower 32)) pool
  exact whole.trans (congrArg (fun n => (⟨T.pool, n⟩ : Tables .lower 32)) h.symm)

/-- Every table set of the specification that records no more tables than it has is that of a
value of the code. -/
theorem exists_code (T : Tables .lower 32) (h : T.used ≤ 32) :
    ∃ t : page_tables.Tables 32#usize false, lowerOf t = T :=
  ⟨codeOf T ⟨BitVec.ofNat _ T.used⟩, codeOf_eq T _ (((BitVec.toNat_ofNat _ _).trans
    (Nat.mod_eq_of_lt (lt_usize_pow (by omega)))).symm)⟩

/-- A table set stands for the space of R on `MAPPED`: that of `MAPPING`, with its map. -/
private theorem mapped_stands : ∃ T : Tables .lower 32,
    Stands T (word64 cBase) (byte 48#u8) MAPPED.pool (MAPPED.spaceAt 2) := by
  obtain ⟨ho, hx, S⟩ := represents_iff.1 represents.2
  have sh := (fits_of_holds (holds MAPPING (by simp)) (by decide +kernel) ho).shape
  obtain ⟨T', plan, -, hk⟩ := map_stands S sh hx (by decide +kernel) (q := 0x4040000) (f := 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) .userReadWrite
  have pool : MAPPED.pool = MAPPING.pool := by decide +kernel
  rw [pool]
  refine ⟨T'.apply plan, hk _ (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_⟩
  rintro j ⟨w, hw, q, h1, h2, h3⟩
  have cursor : (MAPPING.spaceAt 2).head.cursor = MAPPING_HEAD.cursor := by decide +kernel
  rw [cursor] at hw
  cases hw
  have h1 : 0x4040000 ≤ q := h1
  have h2 : q < 0x4040001 := h2
  obtain rfl : q = 0x4040000 := by omega
  exact .inl h3.symm

/-! ## Before the entries -/

/-- The premises of `decommit`, `mprotect` and `release` of R hold together on `MAPPED`, with a
table set that stands for a space with a mapped page. -/
theorem mapped_operations : ∃ t : page_tables.Tables 32#usize false,
    (MAPPED.Holds ∧ tableOf (cTable 0#u64 0#u64 1#u64) = MAPPED.kernel.table ∧
      HeadRepr (cHead 1#u64 .None) (cRows 1#u64) MAPPED (refOf cR).slot.toNat ∧
      PoolRepr cOne MAPPED.pool ∧ WriteSetRepr cBuffer .empty ∧
      TablesGiven t cBase 48#u8 MAPPED (refOf cR)) ∧
    MAPPED.resolve (refOf cR) = .ok (refOf cR).slot.toNat ∧
    (MAPPED.spaceAt (refOf cR).slot.toNat).head.cursor = none ∧
    (MAPPED.spaceAt (refOf cR).slot.toNat).leafAt 0x4040000 =
      some ⟨0x4040000, 0, .userReadWrite⟩ := by
  have number : (refOf cR).slot.toNat = 2 := by decide +kernel
  obtain ⟨T, S⟩ := mapped_stands
  obtain ⟨t, rfl⟩ := exists_code T S.formed.2.2.1
  obtain ⟨h, table, head, pool⟩ := mapped
  refine ⟨t, ?_⟩
  rw [TablesGiven, number]
  exact ⟨⟨h, table, head, pool, buffers.1, fun _ _ => represents_iff.2
    ⟨by decide +kernel, by decide +kernel, S⟩⟩, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

/-! ## After the entries -/

/-- `MAPPED` after the first step of `decommit`, of `mprotect` to read-only and of `release`. -/
def DECOMMITTING : State := post (MAPPED.decommit R 0x4040000000 1 false)
@[inherit_doc DECOMMITTING] def PROTECTING : State :=
  post (MAPPED.mprotect R 0x4040000000 1 1 false)
@[inherit_doc DECOMMITTING] def UNMAPPING : State := post (MAPPED.release R 0x4040000000 false)

/-- The pages in flight of the three states, in the specification and in the code. -/
def PAGES : Work := ⟨0x4040000000, 0x4040000, 0x4040001, 0⟩
@[inherit_doc PAGES] def cPages : vm.Work := ⟨1#u32, 0x4040001#u64, 0x4040001#u64, 0x100000#u64⟩

/-- The rows of `UNMAPPING`: those of `MAPPED` with the first region pending. -/
def cPending : Slice vm.Row :=
  slice [⟨0x4040000000#u64, 1#u64, 1#u64, 1#u64, .Pending, 0#u32, 0#u32, pad _ [] 0#u32⟩,
    ⟨0#u64, 0#u64, 0#u64, 0#u64, .Live, 0#u32, 0#u32, pad _ [] 0#u32⟩]

/-- The premises of `acknowledge` of R on the state `s` with the cursor and the rows of the code
and a table set on which the plan in flight has been executed; a plan of a running process is in
flight there, and the entry of the specification gives `step`. -/
def Acknowledges (t : page_tables.Tables 32#usize false) (s : State) (cursor : vm.Cursor)
    (rows : Slice vm.Row) (step : Step) : Prop :=
  (s.Holds ∧ tableOf (cTable 0#u64 0#u64 1#u64) = s.kernel.table ∧
    HeadRepr (cHead 1#u64 cursor) rows s (refOf cR).slot.toNat ∧ PoolRepr cOne s.pool ∧
    WriteSetRepr cBuffer .empty ∧ TablesExecuted t cBase 48#u8 s (refOf cR)) ∧
  s.Running (refOf cR) ∧ (s.spaceAt (refOf cR).slot.toNat).head.cursor ≠ none ∧
  (s.acknowledge (refOf cR)).map (·.2) = .ok step

/-- The invariants hold on each of the three states. -/
private theorem unmapped_holds : ∀ s ∈ [DECOMMITTING, PROTECTING, UNMAPPING], s.Holds := by
  refine fun s hs => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> revert s <;> decide +kernel

/-- What the three entries leave as it is on `MAPPED`. -/
private theorem unmapped_same : ∀ s ∈ [DECOMMITTING, PROTECTING, UNMAPPING],
    (tableOf (cTable 0#u64 0#u64 1#u64) = s.kernel.table ∧ s.pool = MAPPED.pool ∧
      (cRows 1#u64).val.length = s.rows) ∧
    (s.occupied 2 = true ∧ (s.spaceAt 2).reset = false ∧
      (s.spaceAt 2).leaves = (MAPPED.spaceAt 2).leaves ∧
      (s.spaceAt 2).head.slots = (MAPPED.spaceAt 2).head.slots ∧
      (s.spaceAt 2).tables = (MAPPED.spaceAt 2).tables) ∧ s.Running R := by decide +kernel

/-- One table set serves the three states: the unmap of the page on a set that stands for
`MAPPED`. -/
private theorem acknowledges {T : Tables .lower 32} {t : page_tables.Tables 32#usize false}
    {plan : Krepi.Spec.PageTables.Plan} {page : UInt64} {s : State} {code : vm.Cursor}
    {c : Cursor} {rows : Slice vm.Row} {step : Step}
    (hs : s ∈ [DECOMMITTING, PROTECTING, UNMAPPING])
    (S : Stands T (word64 cBase) (byte 48#u8) MAPPED.pool (MAPPED.spaceAt 2))
    (e : T.unmapPage (pageAddress 0x4040000) (word64 cBase) (byte 48#u8) = .ok (plan, page))
    (ht : lowerOf t = T.apply plan) (hc : (s.spaceAt 2).head.cursor = some c)
    (hp : c.plan = .unmap (addressOf 0x4040000))
    (head : RegionsRepr (cHead 1#u64 code) rows (s.spaceAt 2).head s.pool)
    (length : rows.val.length = (cRows 1#u64).val.length)
    (given : (s.acknowledge R).map (·.2) = .ok step) : Acknowledges t s code rows step := by
  have number : (refOf cR).slot.toNat = 2 := by decide +kernel
  obtain ⟨⟨table, pool, rows_eq⟩, ⟨ho, hx, hl, hk, hn⟩, run⟩ := unmapped_same s hs
  have none (w : Work) : (MAPPED.spaceAt 2).head.cursor ≠ some (.commit w) := by
    rw [show (MAPPED.spaceAt 2).head.cursor = none by decide +kernel]
    nofun
  rw [Acknowledges, TablesExecuted, number, tables_eq.1.2, hc]
  refine ⟨⟨unmapped_holds s hs, table, ⟨length.trans rows_eq, head⟩, ?_, buffers.1,
    fun _ _ => ⟨T, represents_iff.2 ⟨ho, hx, ?_⟩, ?_⟩⟩, run, nofun, given⟩
  · rw [pool]
    exact mapped.2.2.2
  · rw [pool]
    exact stands_congr S rfl rfl hl hk hn fun k h => absurd h (not_mapping none k)
  · rw [hc, Option.map_some, hp]
    exact ⟨plan, page, e, ht⟩

/-- The premises of `acknowledge` of R hold together after each of the three entries on
`MAPPED`, with one table set, on which the unmap of the page has been executed; and the entry
succeeds: it goes on with the zero plan of the frame, or with the map to the new protection. -/
theorem unmapped_steps : ∃ t : page_tables.Tables 32#usize false,
    Acknowledges t DECOMMITTING (.Decommit cPages false) (cRows 1#u64) (.plan (.zero 0)) ∧
    Acknowledges t PROTECTING (.Mprotect cPages .UserReadOnly false) (cRows 1#u64)
      (.plan (.map 0x4040000000 0 .userReadOnly)) ∧
    Acknowledges t UNMAPPING (.Release cPages false) cPending (.plan (.zero 0)) := by
  obtain ⟨T, S⟩ := mapped_stands
  have sh := (fits_of_holds mapped.1 (by decide +kernel : 2 < MAPPED.spaces.length)
    (by decide +kernel)).shape
  obtain ⟨plan, e, hk⟩ := unmap_stands S sh (q := 0x4040000) (l := ⟨0x4040000, 0, .userReadWrite⟩)
    (by decide +kernel)
  have formed := (hk ((MAPPED.spaceAt 2).unmap 0x4040000) rfl rfl rfl fun _ h => h).formed
  obtain ⟨t, ht⟩ := exists_code (T.apply plan) formed.2.2.1
  obtain ⟨rows, slots, -⟩ := heads.2.2.1.2
  refine ⟨t, acknowledges (c := .decommit PAGES false) (by simp) S e ht (by decide +kernel) rfl
      ?_ rfl (by decide +kernel),
    acknowledges (c := .mprotect PAGES .userReadOnly false) (by simp) S e ht (by decide +kernel)
      rfl ?_ rfl (by decide +kernel),
    acknowledges (c := .release PAGES false) (by simp) S e ht (by decide +kernel) rfl ?_ rfl
      (by decide +kernel)⟩
  · rw [show (DECOMMITTING.spaceAt 2).head =
      { (MAPPED.spaceAt 2).head with cursor := some (.decommit PAGES false) } by decide +kernel]
    refine ⟨rows, slots, ?_⟩
    change WorkRepr _ _ _ cPages PAGES ∧ false = false
    decide +kernel
  · rw [show (PROTECTING.spaceAt 2).head = { (MAPPED.spaceAt 2).head with
      cursor := some (.mprotect PAGES .userReadOnly false) } by decide +kernel]
    refine ⟨rows, slots, ?_⟩
    change WorkRepr _ _ _ cPages PAGES ∧ Krepi.Spec.PageTables.Kind.userReadOnly =
      .userReadOnly ∧ false = false
    decide +kernel
  · rw [show (UNMAPPING.spaceAt 2).head = { (MAPPED.spaceAt 2).head with
      regions := [⟨0x4040000000, 1, 1, .pending 1⟩], cursor := some (.release PAGES false) } by
        decide +kernel]
    obtain ⟨links, linked, regions, used⟩ := rows
    have one : links = [1] := by
      have count := congrArg List.length regions
      rw [List.length_map, List.length_map, show (MAPPED.spaceAt 2).head.regions.length = 1 by
        decide +kernel] at count
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 count
      exact congrArg (fun a => [a]) linked.1.symm
    subst one
    refine ⟨⟨[1], by decide +kernel, by decide +kernel, used⟩, slots, ?_⟩
    change WorkRepr _ _ _ cPages PAGES ∧ false = false
    decide +kernel

end Krepi.Proofs.Vm.Refinement.WitnessLemmas
