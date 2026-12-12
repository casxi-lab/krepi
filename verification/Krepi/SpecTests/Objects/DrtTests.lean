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
resolution by handle and a stale literal reference; the checks of the
capacity record and the root's limits; free records with a split, a charge
and a refused merge; and requests that are not run. Nothing here computes an
expected value.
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

/-- The pools of the table of two process and two thread slots and one slot
of each other carved pool from the first pool number 1, with process slot 0
`p` and its counts `c`. -/
def pools (p c : String) : String :=
  "pool=1:" ++ p ++ ";free/1 pool=2:free/1;free/1 pool=3:free/1 pool=4:free/1 pool=5:kernel/1 " ++
    "pool=6:free/1 counts=" ++ c ++ ";2/0/0;1/0/0;1/0/0;0/1/0;1/0/0"

/-- The pools after `ObjectTable::new`. -/
def FRESH : String := pools "free/1" "2/0/0"

/-- The canonical text of a world of the two free records `h0` and `h1`
alone. -/
def records (h0 h1 : String) : String := EMPTY ++ "h0:" ++ h0 ++ ";h1:" ++ h1

-- The creation of a process, owned by the kernel domain, at generation 1:
-- the first slot of the ordinary range, its start record, one slot moved
-- from free to allocated, one occupied slot in the audit counters.
#guard session
  [r#"{"op":"ObjectTable::new","args":{"capacities":"2/2/1/1/1/1/1/0/0/0/0/0/32/1","first":1,"storage":"2/2/1/1/1"}}"#,
    r#"{"op":"ObjectTable::choose","args":{"pool":1,"class":"ordinary"}}"#,
    r#"{"op":"WriteSet::stage","args":{"key":"slot:process:0"}}"#,
    r#"{"op":"WriteSet::stage","args":{"key":"counts:process"}}"#,
    r#"{"op":"ObjectTable::occupy","args":{"pool":1,"slot":0,"owner":"kernel"}}"#,
    r#"{"op":"WriteSet::commit","args":{"point":"none"}}"#,
    r#"{"op":"ObjectTable::resolve","args":{"reference":"h0","kind":"process"}}"#,
    r#"{"op":"ObjectTable::resolve","args":{"reference":"r1:0:2","kind":"process"}}"#,
    r#"{"op":"WriteSet::stage","args":{"key":"kernel"}}"#] ==
  [ok "" (FRESH ++ " " ++ EMPTY),
    ok r#""slot":0"# (FRESH ++ " " ++ EMPTY),
    ok "" (FRESH ++ " ws=slot:process:0>free/1/" ++ ZERO ++ " " ++ AUDIT ++ " records="),
    ok "" (FRESH ++ " ws=slot:process:0>free/1/" ++ ZERO ++ ";counts:process>2/0/0 " ++ AUDIT ++
      " records="),
    ok r#""handle":"h0","reference":"r1:0:1""#
      (FRESH ++ " ws=slot:process:0>kernel/1/" ++ START ++ ";counts:process>1/1/0 " ++ AUDIT ++
        " records="),
    ok "" (pools "kernel/1" "1/1/0" ++ " ws= audit=1/0;0/0;0/0;0/0;0/0;0/0 records="),
    ok (r#""slot":"kernel/1/"# ++ START ++ r#"""#)
      (pools "kernel/1" "1/1/0" ++ " ws= audit=1/0;0/0;0/0;0/0;0/0;0/0 records="),
    err "StaleReference" (pools "kernel/1" "1/1/0" ++ " ws= audit=1/0;0/0;0/0;0/0;0/0;0/0 records="),
    ok "" (pools "kernel/1" "1/1/0" ++ " ws=kernel>" ++ ZERO ++ " audit=1/0;0/0;0/0;0/0;0/0;0/0 records=")]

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
#guard (session
  [r#"{"op":"record","args":{}}"#,
    r#"{"op":"record","args":{}}"#,
    r#"{"op":"QuotaRecord::start_root","args":{"record":"h0","limits":"3/1/1/8/4"}}"#,
    r#"{"op":"QuotaRecord::split","args":{"parent":"h0","child":"h1","item":"child_processes","share":4}}"#,
    r#"{"op":"QuotaRecord::split","args":{"parent":"h0","child":"h1","item":"child_processes","share":2}}"#,
    r#"{"op":"QuotaRecord::charge","args":{"record":"h1","item":"child_processes","n":1,"class":"ordinary"}}"#,
    r#"{"op":"QuotaRecord::merge","args":{"parent":"h0","child":"h1"}}"#,
    r#"{"op":"QuotaRecord::usage","args":{"record":"h1","item":"child_processes"}}"#]).drop 2 ==
  [ok "" (records "3.0.0,1.0.0,1.0.0,0.0.0,8.0.0,4.0.0,0.0.0" ZERO),
    err "QuotaExceeded" (records "3.0.0,1.0.0,1.0.0,0.0.0,8.0.0,4.0.0,0.0.0" ZERO),
    ok "" (records "1.0.0,1.0.0,1.0.0,0.0.0,8.0.0,4.0.0,0.0.0" "2.0.0,0.0.0,0.0.0,0.0.0,0.0.0,0.0.0,0.0.0"),
    ok "" (records "1.0.0,1.0.0,1.0.0,0.0.0,8.0.0,4.0.0,0.0.0" "2.1.0,0.0.0,0.0.0,0.0.0,0.0.0,0.0.0,0.0.0"),
    err "InvalidState"
      (records "1.0.0,1.0.0,1.0.0,0.0.0,8.0.0,4.0.0,0.0.0" "2.1.0,0.0.0,0.0.0,0.0.0,0.0.0,0.0.0,0.0.0"),
    ok r#""usage":"2.1.0""#
      (records "1.0.0,1.0.0,1.0.0,0.0.0,8.0.0,4.0.0,0.0.0" "2.1.0,0.0.0,0.0.0,0.0.0,0.0.0,0.0.0,0.0.0")]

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
-- two of the driver.
#guard OPS.map (·.1) ==
  ["objects::validate_capacities", "Capacities::allocations", "Capacities::root_limits",
    "ObjectTable::new", "ObjectTable::resolve", "ObjectTable::choose", "ObjectTable::occupy",
    "ObjectTable::release", "QuotaRecord::check", "QuotaRecord::charge", "QuotaRecord::credit",
    "QuotaRecord::split", "QuotaRecord::merge", "QuotaRecord::start_root", "WriteSet::stage",
    "WriteSet::commit", "WriteSet::discard", "ObjectTable::counts", "QuotaRecord::usage", "seq",
    "record"]

end Krepi.SpecTests.Objects.DrtTests
