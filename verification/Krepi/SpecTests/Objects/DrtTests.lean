module

import Krepi.SpecTests.Objects.Drt
meta import Krepi.SpecTests.Objects.Drt

/-!
# Objects: the self-tests of the driver of the differential random tests

`#guard`s that run fixed request lines through `respond` of
`Krepi.SpecTests.Objects.Drt` from the empty world and compare its response
lines, the result and the canonical text, with literals written from the
contract (`docs/domains/objects-capabilities/objects/contract.md`) and the
notation of `docs/formal-verification.md`, Differential random tests: the
creation of a process by the kernel domain in a table of two process and two
thread slots, through `choose`, `stage`, `occupy` and `commit`, its
resolution by handle and a stale literal reference; an armed `commit`, a
release and a discarded buffer; the checks of the capacity record and the
root's limits; free records with a split, a charge and a refused merge, and
one in the starting state of a process; and requests that are not run. Nothing here computes an expected value.
-/

namespace Krepi.SpecTests.Objects.DrtTests

open Krepi.SpecTests.Objects.Drt

/-- A response with the fields of a result. -/
def ok (fields state : String) : String := r#"{"ok":{"# ++ fields ++ r#"},"state":""# ++ state ++ r#""}"#

/-- A response with the error of an entry. -/
def err (e state : String) : String := r#"{"err":""# ++ e ++ r#"","state":""# ++ state ++ r#""}"#

/-- A response to a request that was not run. -/
def bad (reason state : String) : String :=
  r#"{"bad":""# ++ reason ++ r#"","state":""# ++ state ++ r#""}"#

/-- A record with every limit and usage 0. -/
def ZERO : String := "0.0.0,0.0.0,0.0.0,0.0.0,0.0.0,0.0.0,0.0.0"

/-- The starting state of the record of a process with one capability slot
and a table pool of 32 pages. -/
def START : String := "0.0.0,0.0.0,0.0.0,1.0.0,0.0.0,0.0.0,32.32.0"

/-- The audit counters at 0. -/
def AUDIT : String := "audit=0/0;0/0;0/0;0/0;0/0;0/0"

/-- The canonical text of the empty world. -/
def EMPTY : String := "ws= " ++ AUDIT ++ " records="

/-- The sizes of the items of the eight allocations and of a page that the
constants of the core give. -/
def SIZES : String := "224/56/56/56/56/32/64/15368/4096"

/-- `validate_capacities` of the bytes `bytes` with `free` pages, the table
pool of 32 pages, one CPU, no pages for other holders and `SIZES`. -/
def validate (bytes free : String) : String :=
  r#"{"op":"objects::validate_capacities","args":{"bytes":""# ++ bytes ++ r#"","free":"# ++ free ++
    r#","table_pool":32,"cpus":1,"others":0,"sizes":""# ++ SIZES ++ r#""}}"#

/-- The 48 bytes of the record of two process and two thread slots, one slot
of each other carved pool, one capability slot, one VM region and no
reserve. -/
def BYTES : String :=
  "0200000002000000010000000100000001000000010000000100000000000000" ++
    "00000000000000000000000000000000"

/-- `ObjectTable::new` of the table of two process and two thread slots, one
slot of each other carved pool, one capability slot and one VM region, from
the first pool number 1. -/
def NEW : String :=
  r#"{"op":"ObjectTable::new","args":{"capacities":"2/2/1/1/1/1/1/0/0/0/0/0/32/1","first":1,"storage":"2/2/1/1/1"}}"#

/-- `WriteSet::stage` of the key `k`. -/
def stage (k : String) : String := r#"{"op":"WriteSet::stage","args":{"key":""# ++ k ++ r#""}}"#

/-- `WriteSet::commit` at the point `p`. -/
def commit (p : String) : String := r#"{"op":"WriteSet::commit","args":{"point":""# ++ p ++ r#""}}"#

/-- `ObjectTable::resolve` of the reference `r` to a process. -/
def resolve (r : String) : String :=
  r#"{"op":"ObjectTable::resolve","args":{"reference":""# ++ r ++ r#"","kind":"process"}}"#

/-- The occupation of process slot 0 by the kernel domain after the staging
of the slot and of the counts of its pool. -/
def OCCUPY : List String :=
  [stage "slot:process:0", stage "counts:process",
    r#"{"op":"ObjectTable::occupy","args":{"pool":1,"slot":0,"owner":"kernel"}}"#]

/-- A free slot at generation 1. -/
def FREE : String := "free/1/" ++ ZERO

/-- The slot of a process of the kernel domain at generation 1. -/
def OWNED : String := "kernel/1/" ++ START

/-- The world of that table with process slot 0 `p`, its counts `c`, the
buffer `ws`, the audit counters `a` of the process pool and no free
record. -/
def world (p c ws a : String) : String :=
  "pool=1:" ++ p ++ ";" ++ FREE ++ " pool=2:" ++ FREE ++ ";" ++ FREE ++ " pool=3:" ++ FREE ++ " pool=4:" ++
    FREE ++ " pool=5:kernel/1/" ++ ZERO ++ " pool=6:" ++ FREE ++ " counts=" ++ c ++
    ";2/0/0;1/0/0;1/0/0;0/1/0;1/0/0 kernel=" ++ ZERO ++ " ws=" ++ ws ++ " audit=" ++ a ++
    ";0/0;0/0;0/0;0/0;0/0 records="

/-- The world after `NEW`. -/
def FRESH : String := world FREE "2/0/0" "" "0/0"

/-- The copies of process slot 0, `s`, and of the counts of its pool, `c`. -/
def copies (s c : String) : String := "slot:process:0>" ++ s ++ ";counts:process>" ++ c

/-- The responses to `OCCUPY` from `FRESH`, with the handle `h`. -/
def occupied (h : String) : List String :=
  [ok "" (world FREE "2/0/0" ("slot:process:0>" ++ FREE) "0/0"), ok "" (world FREE "2/0/0" (copies FREE "2/0/0") "0/0"),
    ok (r#""handle":""# ++ h ++ r#"","reference":"r1:0:1""#) (world FREE "2/0/0" (copies OWNED "1/1/0") "0/0")]

/-- The canonical text of a world of the two free records `h0` and `h1`
alone. -/
def records (h0 h1 : String) : String := EMPTY ++ "h0:" ++ h0 ++ ";h1:" ++ h1

-- A second table not run, one of no process slot refused and a handle not
-- of the form `h<n>`; the creation of a process, owned by the kernel domain,
-- at generation 1: the first slot of the ordinary range, its start record,
-- one slot moved from free to allocated, one occupied slot in the audit
-- counters.
#guard
  let made := world OWNED "1/1/0" "" "1/0"
  session ([NEW, NEW, r#"{"op":"ObjectTable::new","args":{"capacities":"0/2/1/1/1/1/1/0/0/0/0/0/32/1","first":1,"storage":"0/2/1/1/1"}}"#,
    resolve "hx", r#"{"op":"ObjectTable::choose","args":{"pool":1,"class":"ordinary"}}"#] ++ OCCUPY ++
    [commit "none", resolve "h0", resolve "r1:0:2", stage "kernel"]) ==
  [ok "" FRESH, bad "table" FRESH, err "InvalidConfiguration" FRESH, bad "args" FRESH, ok r#""slot":0"# FRESH] ++
    occupied "h0" ++
    [ok "" made, ok (r#""slot":""# ++ OWNED ++ r#"""#) made, err "StaleReference" made,
      ok "" (world OWNED "1/1/0" ("kernel>" ++ ZERO) "1/0")]

-- An armed fault-injection point, which discards the buffer and writes
-- nothing; the release of the process at generation 1, which frees its slot
-- at generation 2 with a record of 0 and counts a released slot, after which
-- its reference is stale; and a buffer discarded.
#guard
  let gone := "free/2/" ++ ZERO
  let after := world gone "2/0/0" "" "1/1"
  session ([NEW] ++ OCCUPY ++ [commit "armed"] ++ OCCUPY ++
    [commit "none", stage "slot:process:0", stage "counts:process",
      r#"{"op":"ObjectTable::release","args":{"reference":"h1","kind":"process"}}"#, commit "none", resolve "h1",
      stage "kernel", r#"{"op":"WriteSet::discard","args":{}}"#]) ==
  [ok "" FRESH] ++ occupied "h0" ++ [err "InjectedFault" FRESH] ++ occupied "h1" ++
    [ok "" (world OWNED "1/1/0" "" "1/0"), ok "" (world OWNED "1/1/0" ("slot:process:0>" ++ OWNED) "1/0"),
      ok "" (world OWNED "1/1/0" (copies OWNED "1/1/0") "1/0"),
      ok "" (world OWNED "1/1/0" (copies gone "2/0/0") "1/0"), ok "" after, err "StaleReference" after,
      ok "" (world gone "2/0/0" ("kernel>" ++ ZERO) "1/1"), ok "" after]

-- Check 5 of the record of that table with the sizes of the core: 11 pages
-- of the eight allocations and 64 of two table pools fit 75 free pages and
-- not 74; the allocations, one page each but four of the buffer of one CPU;
-- and the root's limits, the smaller ordinary capacity of the process and
-- thread pools, the endpoints, the notifications and the two page limits.
#guard session
  [validate BYTES "75", validate BYTES "74", validate "0200000002000000" "75",
    r#"{"op":"Capacities::allocations","args":{"capacities":"2/2/1/1/1/1/1/0/0/0/0/0/32/1","sizes":""# ++
      SIZES ++ r#"","owners":"1/2/3/4/5/6/7/8"}}"#,
    r#"{"op":"Capacities::root_limits","args":{"capacities":"2/2/1/1/1/1/1/0/0/0/0/0/32/1","committed":8,"loaded":4}}"#] ==
  [ok r#""capacities":"2/2/1/1/1/1/1/0/0/0/0/0/32/1""# EMPTY, err "InsufficientMemory" EMPTY,
    err "InvalidConfiguration" EMPTY, ok r#""allocations":"1/1,1/2,1/3,1/4,1/5,1/6,1/7,4/8""# EMPTY,
    ok r#""limits":"2/1/1/8/4""# EMPTY]

-- Two free records: the root's limits in the first, a share beyond its
-- limit refused, a share of two child processes, a charge of the child and
-- a merge refused while the child counts a usage.
#guard session
  [r#"{"op":"record","args":{}}"#,
    r#"{"op":"record","args":{}}"#,
    r#"{"op":"QuotaRecord::start_root","args":{"record":"h0","limits":"3/1/1/8/4"}}"#,
    r#"{"op":"QuotaRecord::split","args":{"parent":"h0","child":"h1","item":"child_processes","share":4}}"#,
    r#"{"op":"QuotaRecord::split","args":{"parent":"h0","child":"h1","item":"child_processes","share":2}}"#,
    r#"{"op":"QuotaRecord::charge","args":{"record":"h1","item":"child_processes","n":1,"class":"ordinary"}}"#,
    r#"{"op":"QuotaRecord::merge","args":{"parent":"h0","child":"h1"}}"#,
    r#"{"op":"QuotaRecord::usage","args":{"record":"h1","item":"child_processes"}}"#] ==
  [ok r#""handle":"h0""# (EMPTY ++ "h0:" ++ ZERO), ok r#""handle":"h1""# (records ZERO ZERO),
    ok "" (records "3.0.0,1.0.0,1.0.0,0.0.0,8.0.0,4.0.0,0.0.0" ZERO),
    err "QuotaExceeded" (records "3.0.0,1.0.0,1.0.0,0.0.0,8.0.0,4.0.0,0.0.0" ZERO),
    ok "" (records "1.0.0,1.0.0,1.0.0,0.0.0,8.0.0,4.0.0,0.0.0" "2.0.0,0.0.0,0.0.0,0.0.0,0.0.0,0.0.0,0.0.0"),
    ok "" (records "1.0.0,1.0.0,1.0.0,0.0.0,8.0.0,4.0.0,0.0.0" "2.1.0,0.0.0,0.0.0,0.0.0,0.0.0,0.0.0,0.0.0"),
    err "InvalidState"
      (records "1.0.0,1.0.0,1.0.0,0.0.0,8.0.0,4.0.0,0.0.0" "2.1.0,0.0.0,0.0.0,0.0.0,0.0.0,0.0.0,0.0.0"),
    ok r#""usage":"2.1.0""#
      (records "1.0.0,1.0.0,1.0.0,0.0.0,8.0.0,4.0.0,0.0.0" "2.1.0,0.0.0,0.0.0,0.0.0,0.0.0,0.0.0,0.0.0")]

-- A free record in the starting state of a process of one capability slot
-- and a table pool of 32 pages: a check and a charge of the one capability
-- slot, a second check refused, and a credit of the page-table pages.
#guard
  let charged := EMPTY ++ "h0:0.0.0,0.0.0,0.0.0,1.1.0,0.0.0,0.0.0,32.32.0"
  session
    [r#"{"op":"start_record","args":{"capability_slots":1,"table_pool":32}}"#,
      r#"{"op":"QuotaRecord::check","args":{"record":"h0","item":"capability_slots","n":1}}"#,
      r#"{"op":"QuotaRecord::charge","args":{"record":"h0","item":"capability_slots","n":1,"class":"ordinary"}}"#,
      r#"{"op":"QuotaRecord::check","args":{"record":"h0","item":"capability_slots","n":1}}"#,
      r#"{"op":"QuotaRecord::credit","args":{"record":"h0","item":"page_table_pages","n":32,"class":"ordinary"}}"#] ==
  [ok r#""handle":"h0""# (EMPTY ++ "h0:" ++ START), ok "" (EMPTY ++ "h0:" ++ START), ok "" charged,
    err "QuotaExceeded" charged, ok "" (EMPTY ++ "h0:0.0.0,0.0.0,0.0.0,1.1.0,0.0.0,0.0.0,32.0.0")]

-- Requests that are not run: a line that is not JSON, numbers with an
-- exponent and a sign, which `Json.parse` never sees, an unknown operation,
-- an entry of the table before `ObjectTable::new`, also with an exponent in
-- a string, an argument too many and a handle of no value.
#guard session
  ["not json", r#"{"op":"seq","args":{"seed":1e4294967296}}"#, r#"{"op":"seq","args":{"seed":-1}}"#,
    r#"{"op":"ObjectTable::grow","args":{}}"#, r#"{"op":"ObjectTable::counts","args":{"pool":"process"}}"#,
    r#"{"op":"ObjectTable::counts","args":{"pool":"1e5"}}"#, r#"{"op":"record","args":{"n":1}}"#,
    r#"{"op":"QuotaRecord::usage","args":{"record":"h0","item":"endpoints"}}"#] ==
  [bad "line" EMPTY, bad "line" EMPTY, bad "line" EMPTY, bad "op" EMPTY, bad "table" EMPTY,
    bad "table" EMPTY, bad "args" EMPTY, bad "handle" EMPTY]

-- The operations: the 19 entries of the entry table, in its order, then the
-- three of the driver.
#guard OPS.map (·.1) ==
  ["objects::validate_capacities", "Capacities::allocations", "Capacities::root_limits",
    "ObjectTable::new", "ObjectTable::resolve", "ObjectTable::choose", "ObjectTable::occupy",
    "ObjectTable::release", "QuotaRecord::check", "QuotaRecord::charge", "QuotaRecord::credit",
    "QuotaRecord::split", "QuotaRecord::merge", "QuotaRecord::start_root", "WriteSet::stage",
    "WriteSet::commit", "WriteSet::discard", "ObjectTable::counts", "QuotaRecord::usage", "seq",
    "record", "start_record"]

end Krepi.SpecTests.Objects.DrtTests
