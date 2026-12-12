module

public import Krepi.Spec.Objects.WriteSet
public import Lean.Data.Json.Parser
public import Lean.Data.Json.Printer

/-!
# Objects: the driver of the differential random tests

The Lean side of the differential random tests of the `objects` component
(`docs/formal-verification.md`, Differential random tests): `respond`
answers one request, a line of JSON, through the hand-written specification
and gives the world after it with the response line, which holds the result
and the canonical text of that world. Each of the 19
entries of the contract's entry table
(`docs/domains/objects-capabilities/objects/contract.md`, Entry points)
runs the definition of `Krepi.Spec.Objects` that states it; nothing here
states an entry again, and nothing imports the generated definitions.

The world is the object table, none before `ObjectTable::new` succeeds; the
write-set buffer and the audit counters of the one CPU; and the values of
the handles: the references that `occupy` returned and the free quota
records, which the operation `record` makes with every limit and usage 0
and the operation `start_record` in the starting state of the record of a
process, `QuotaRecord.start`, and which the quota entries take and change.
The quota entries take free records only, never the records of the copies
of a buffer. The sizes and the owner identities that the specification
takes as parameters come with the request, and the storage of
`ObjectTable::new` is the number of slots of each carved pool. A later
`ObjectTable::new` that would succeed is not run, since a boot builds its
table once; one that the contract refuses answers its error.

A request names an operation and its arguments; the response holds `ok`
with the fields of the result, `err` with the name of the error of the
entry, or `bad` with the reason why the request was not run, and `state`,
the canonical text of the world after it. A refused entry changes nothing,
except that `commit` empties the buffer in both outcomes; a request that is
not run changes nothing. The executable `krepiDrtObjects`
(`verification/lakefile.toml`) runs `main`: it answers each line of
standard input on standard output from the empty world, or with
`--bench <n>` answers `n` requests of the cycle `BENCH` and prints the
nanoseconds that they took.
-/

@[expose] public section

namespace Krepi.SpecTests.Objects.Drt

open Lean (Json JsonNumber)
open Krepi.Spec.Objects

/-! ## The world -/

/-- The value of a handle: a reference that `occupy` returned, or a free
quota record. -/
inductive Held where
  | ref (r : ObjectRef)
  | record (r : QuotaRecord)

/-- The world of a sequence: the table, none before `ObjectTable::new`
succeeds; the write-set buffer and the audit counters of the one CPU; and
the values of the handles, by handle number from 0. -/
structure World where
  table : Option ObjectTable := none
  ws : WriteSet := .empty
  audit : Audit := Audit.zero
  held : Array Held := #[]

/-- The world with a new handle for `h`, and its name `h<n>`. -/
def World.hold (w : World) (h : Held) : World × String :=
  ({ w with held := w.held.push h }, s!"h{w.held.size}")

/-- The world with the record of handle `n` replaced by `r`. -/
def World.put (w : World) (n : Nat) (r : QuotaRecord) : World :=
  { w with held := w.held.modify n fun _ => .record r }

/-! ## Names -/

/-- The name of a pool in the vector notation of the component. -/
def poolName : Pool → String
  | .process => "process"
  | .thread => "thread"
  | .endpoint => "endpoint"
  | .notification => "notification"
  | .deviceDirectory => "device_directory"
  | .deviceGrant => "device_grant"

/-- The pools by their names, in the order of the pool numbers. -/
def POOLS : List (String × Pool) := Pool.all.map fun p => (poolName p, p)

/-- The kinds by their names: the kinds of the pools, a reply and a VM
region. -/
def KINDS : List (String × Kind) :=
  [("process", .process), ("thread", .thread), ("endpoint", .endpoint), ("reply", .reply),
    ("notification", .notification), ("vm_region", .vmRegion),
    ("device_directory", .deviceDirectory), ("device_grant", .deviceGrant)]

/-- The allocation classes by their names. -/
def CLASSES : List (String × AllocClass) := [("ordinary", .ordinary), ("control", .control)]

/-- The quota items by their names, in the order of the item table. -/
def ITEMS : List (String × Item) :=
  [("child_processes", .childProcesses), ("endpoints", .endpoints),
    ("notifications", .notifications), ("capability_slots", .capabilitySlots),
    ("committed_pages", .committedPages), ("loaded_pages", .loadedPages),
    ("page_table_pages", .pageTables)]

/-- The five split items by their names. -/
def SPLIT_ITEMS : List (String × SplitItem) :=
  [("child_processes", .childProcesses), ("endpoints", .endpoints),
    ("notifications", .notifications), ("committed_pages", .committedPages),
    ("loaded_pages", .loadedPages)]

/-- The fault-injection points of `commit` by their names: none, or armed. -/
def POINTS : List (String × Bool) := [("none", false), ("armed", true)]

/-- The operations: the 19 entries of the entry table, by the names of the
first column of the table of entries of the component, with the parameter
names of their functions and the parameters of the specification that the
code fixes, `sizes` and `owners`; then `seq`, which empties the world,
`record`, which makes a free record of 0, and `start_record`, with the
parameters of `QuotaRecord.start`, which makes one in its starting state. -/
def OPS : List (String × List String) :=
  [("objects::validate_capacities", ["bytes", "free", "table_pool", "cpus", "others", "sizes"]),
    ("Capacities::allocations", ["capacities", "sizes", "owners"]),
    ("Capacities::root_limits", ["capacities", "committed", "loaded"]),
    ("ObjectTable::new", ["capacities", "first", "storage"]),
    ("ObjectTable::resolve", ["reference", "kind"]),
    ("ObjectTable::choose", ["pool", "class"]),
    ("ObjectTable::occupy", ["pool", "slot", "owner"]),
    ("ObjectTable::release", ["reference", "kind"]),
    ("QuotaRecord::check", ["record", "item", "n"]),
    ("QuotaRecord::charge", ["record", "item", "n", "class"]),
    ("QuotaRecord::credit", ["record", "item", "n", "class"]),
    ("QuotaRecord::split", ["parent", "child", "item", "share"]),
    ("QuotaRecord::merge", ["parent", "child"]),
    ("QuotaRecord::start_root", ["record", "limits"]),
    ("WriteSet::stage", ["key"]),
    ("WriteSet::commit", ["point"]),
    ("WriteSet::discard", []),
    ("ObjectTable::counts", ["pool"]),
    ("QuotaRecord::usage", ["record", "item"]),
    ("seq", ["seed"]),
    ("record", []),
    ("start_record", ["capability_slots", "table_pool"])]

/-! ## Values as text -/

/-- A reference, `r<pool number>:<slot number>:<generation>`. -/
def refText (r : ObjectRef) : String := s!"r{r.pool}:{r.slot}:{r.generation}"

/-- An owner: `kernel`, or the reference of its process. -/
def ownerText : Owner → String
  | .kernel => "kernel"
  | .process r => refText r

/-- The state of a slot: `free`, `retired`, or the owner of an allocated
slot. -/
def slotStateText : SlotState → String
  | .free => "free"
  | .allocated o => ownerText o
  | .retired => "retired"

/-- An item of a record, `<limit>.<ordinary>.<control>`. -/
def itemText (q : ItemQuota) : String := s!"{q.limit}.{q.ordinary}.{q.control}"

/-- A record: its seven items in the order of the item table, joined by
`,`. -/
def recordText (r : QuotaRecord) : String := ",".intercalate (Item.all.map fun i => itemText (r.get i))

/-- A slot with its record, `<state>/<generation>/<record>`. -/
def slotText (s : Slot) : String := s!"{slotStateText s.state}/{s.generation}/{recordText s.record}"

/-- The counts of a pool, `<free>/<allocated>/<retired>`. -/
def countsText (c : Counts) : String := s!"{c.free}/{c.allocated}/{c.retired}"

/-- A key of a buffer: `slot:<pool name>:<slot number>`, `counts:<pool name>`,
`kernel` or `other:<n>`. -/
def keyText : Key → String
  | .slot p i => s!"slot:{poolName p}:{i}"
  | .counts p => s!"counts:{poolName p}"
  | .kernel => "kernel"
  | .other k => s!"other:{k}"

/-- The copy of a key: a slot, counts, a record, or `none`. -/
def copyText : Copy → String
  | .slot s => slotText s
  | .counts c => countsText c
  | .record r => recordText r
  | .none => "none"

/-- Numbers joined by `/`. -/
def fieldsText (ns : List Nat) : String := "/".intercalate (ns.map toString)

/-- Capacities: the twelve fields of the record in their order, the pages of
a table pool and the CPUs, joined by `/`. -/
def capsText (c : Capacities) : String :=
  let r := c.record
  fieldsText (([r.processes, r.threads, r.endpoints, r.notifications, r.deviceGrants,
    r.capabilitySlots, r.vmRegions, r.reservedProcesses, r.reservedThreads, r.reservedEndpoints,
    r.reservedNotifications, r.reservedDeviceGrants].map (·.toNat)) ++ [c.tablePool.toNat, c.cpus.toNat])

/-- Limits of the five split items in their order, joined by `/`. -/
def limitsText (l : Limits) : String := fieldsText (SplitItem.all.map fun i => (l.get i).toNat)

/-- Allocations, `<pages>/<owner>` each, joined by `,`. -/
def allocationsText (as : List Allocation) : String :=
  ",".intercalate (as.map fun a => s!"{a.pages}/{a.owner}")

/-! ## The canonical text -/

/-- The canonical text of a world: with a table, a segment
`pool=<pool number>:<slots>` for each pool in the order of the pool numbers,
its slots `<state>/<generation>/<record>` joined by `;`, `counts=` with the
counts of the six pools joined by `;`, and `kernel=` with the record of the
kernel domain; then `ws=` with the entries of the buffer in their order,
`<key>><copy>` joined by `;`; `audit=` with the counters of the six pools,
`<occupied>/<released>` joined by `;`; and `records=` with the free records
by handle number, `h<n>:<record>` joined by `;`. It leaves out the
capacities of the table. -/
def canonical (w : World) : String :=
  let pools := match w.table with
    | none => []
    | some t =>
      Pool.all.map (fun p => s!"pool={t.numberNat p}:" ++ ";".intercalate ((t.pools.get p).slots.map slotText)) ++
        ["counts=" ++ ";".intercalate (Pool.all.map fun p => countsText (t.counts p)),
          "kernel=" ++ recordText t.kernel]
  let audit := Pool.all.map fun p => s!"{(w.audit.get p).occupied}/{(w.audit.get p).released}"
  let records := w.held.toList.zipIdx.filterMap fun
    | (.record r, n) => some s!"h{n}:{recordText r}"
    | (.ref _, _) => none
  " ".intercalate (pools ++
    ["ws=" ++ ";".intercalate (w.ws.entries.map fun e => keyText e.1 ++ ">" ++ copyText e.2),
      "audit=" ++ ";".intercalate audit, "records=" ++ ";".intercalate records])

/-! ## Arguments -/

/-- The arguments of a request. -/
abbrev Args := Std.TreeMap.Raw String Json compare

/-- A result, or the reason why a request was not run. -/
abbrev Decode := Except String

/-- The pieces of `s` between the characters `c`. -/
def splitOn (c : Char) (s : String) : List String :=
  let rec go : List Char → List Char → List String
    | [], acc => [String.ofList acc.reverse]
    | x :: rest, acc => if x == c then String.ofList acc.reverse :: go rest [] else go rest (x :: acc)
  go s.toList []

/-- A number written in decimal digits. -/
def number (s : String) : Option Nat :=
  match s.toList with
  | [] => none
  | digits => digits.foldlM (fun acc c => if c.isDigit then some (acc * 10 + (c.toNat - '0'.toNat)) else none) 0

/-- `n` numbers below $2^{64}$ joined by `/`. -/
def fields (s : String) (n : Nat) : Option (List Nat) := do
  let ns ← (splitOn '/' s).mapM number
  if ns.length = n ∧ ns.all (· < 2 ^ 64) then some ns else none

/-- The value of a lowercase hexadecimal digit. -/
def hexDigit (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else none

/-- Bytes written as two lowercase hexadecimal digits each. -/
def hexBytes : List Char → Option (List UInt8)
  | [] => some []
  | h :: l :: rest => do pure (UInt8.ofNat ((← hexDigit h) * 16 + (← hexDigit l)) :: (← hexBytes rest))
  | [_] => none

/-- The value of an option, or `args`. -/
def opt : Option α → Decode α
  | some a => pure a
  | none => throw "args"

/-- The argument `k`. -/
def arg (a : Args) (k : String) : Decode Json := opt (a.get? k)

/-- The argument `k`, a JSON number below $2^{\mathrm{bits}}$. -/
def nat (a : Args) (k : String) (bits : Nat) : Decode Nat := do
  match (← arg a k).getNat? with
  | .ok n => if n < 2 ^ bits then pure n else throw "args"
  | .error _ => throw "args"

/-- The argument `k`, a number of 64 bits. -/
def u64 (a : Args) (k : String) : Decode UInt64 := UInt64.ofNat <$> nat a k 64

/-- The argument `k`, a number of 32 bits. -/
def u32 (a : Args) (k : String) : Decode UInt32 := UInt32.ofNat <$> nat a k 32

/-- The argument `k`, a JSON string. -/
def text (a : Args) (k : String) : Decode String := do
  match ← arg a k with
  | .str s => pure s
  | _ => throw "args"

/-- The argument `k`, a name of the table `names`. -/
def named (names : List (String × α)) (a : Args) (k : String) : Decode α := do
  opt (List.lookup (← text a k) names)

/-- The argument `capacities`. -/
def capsArg (a : Args) : Decode Capacities := do
  match ← opt (fields (← text a "capacities") 14) with
  | [p, t, e, n, d, c, v, rp, rt, re, rn, rd, tp, cpus] =>
    if [p, t, e, n, d, c, v, rp, rt, re, rn, rd].all (· < 2 ^ 32) then
      pure ⟨⟨.ofNat p, .ofNat t, .ofNat e, .ofNat n, .ofNat d, .ofNat c, .ofNat v, .ofNat rp,
        .ofNat rt, .ofNat re, .ofNat rn, .ofNat rd⟩, .ofNat tp, .ofNat cpus⟩
    else throw "args"
  | _ => throw "args"

/-- The argument `storage`: the slots of the five carved pools. -/
def storageArg (a : Args) : Decode Storage := do
  match ← opt (fields (← text a "storage") 5) with
  | [p, t, e, n, d] => pure ⟨p, t, e, n, d⟩
  | _ => throw "args"

/-- The argument `limits`: the limits of the five split items. -/
def limitsArg (a : Args) : Decode Limits := do
  match ← opt (fields (← text a "limits") 5) with
  | [p, e, n, c, l] => pure ⟨.ofNat p, .ofNat e, .ofNat n, .ofNat c, .ofNat l⟩
  | _ => throw "args"

/-- The argument `sizes`: the sizes of the items of the eight allocations and
of a page. -/
def sizesArg (a : Args) : Decode Sizes := do
  match ← opt (fields (← text a "sizes") 9) with
  | [p, t, e, n, d, c, r, w, page] => pure ⟨p, t, e, n, d, c, r, w, page⟩
  | _ => throw "args"

/-- The argument `owners`: the owner identities of the eight allocations. -/
def ownersArg (a : Args) : Decode OwnerIds := do
  match ← opt (fields (← text a "owners") 8) with
  | [p, t, e, n, d, c, r, w] =>
    pure ⟨.ofNat p, .ofNat t, .ofNat e, .ofNat n, .ofNat d, .ofNat c, .ofNat r, .ofNat w⟩
  | _ => throw "args"

/-- The argument `bytes`. -/
def bytesArg (a : Args) : Decode (List UInt8) := do opt (hexBytes (← text a "bytes").toList)

/-- The argument `key`. -/
def keyArg (a : Args) : Decode Key := do
  match splitOn ':' (← text a "key") with
  | ["slot", p, i] =>
    match List.lookup p POOLS, number i with
    | some p, some i => if i < 2 ^ 32 then pure (.slot p i) else throw "args"
    | _, _ => throw "args"
  | ["counts", p] => Key.counts <$> opt (List.lookup p POOLS)
  | ["kernel"] => pure .kernel
  | ["other", k] =>
    match number k with
    | some k => if k < 2 ^ 64 then pure (.other k) else throw "args"
    | none => throw "args"
  | _ => throw "args"

/-- The argument `k`, a reference: a handle of a reference, or a literal
reference. -/
def refArg (w : World) (a : Args) (k : String) : Decode ObjectRef := do
  match (← text a k).toList with
  | 'h' :: n =>
    match number (String.ofList n) with
    | some i =>
      match w.held[i]? with
      | some (.ref r) => pure r
      | _ => throw "handle"
    | none => throw "args"
  | 'r' :: rest =>
    match (splitOn ':' (String.ofList rest)).mapM number with
    | some [p, s, g] =>
      if p < 2 ^ 64 ∧ s < 2 ^ 32 ∧ g < 2 ^ 64 then pure ⟨.ofNat p, .ofNat s, .ofNat g⟩
      else throw "args"
    | _ => throw "args"
  | _ => throw "args"

/-- The argument `owner`: `kernel`, or a reference. -/
def ownerArg (w : World) (a : Args) : Decode Owner := do
  if (← text a "owner") == "kernel" then pure .kernel else Owner.process <$> refArg w a "owner"

/-- The argument `k`, the handle of a free record, with its number. -/
def recordArg (w : World) (a : Args) (k : String) : Decode (Nat × QuotaRecord) := do
  match (← text a k).toList with
  | 'h' :: n =>
    match number (String.ofList n) with
    | some i =>
      match w.held[i]? with
      | some (.record r) => pure (i, r)
      | _ => throw "handle"
    | none => throw "args"
  | _ => throw "args"

/-- The arguments `parent` and `child`, the handles of two free records. -/
def pairArg (w : World) (a : Args) : Decode (Nat × QuotaRecord × Nat × QuotaRecord) := do
  let (p, rp) ← recordArg w a "parent"
  let (c, rc) ← recordArg w a "child"
  if p = c then throw "handle" else pure (p, rp, c, rc)

/-! ## Running a request -/

/-- What a request gives: the fields of the result, the error of the entry,
or the reason why it was not run. -/
inductive Answer where
  | ok (fields : List (String × Json))
  | err (e : ObjectError)
  | bad (reason : String)

/-- A number as JSON. -/
def jnum (n : Nat) : Json := .num (JsonNumber.fromNat n)

/-- The answer of the result `r` of an entry: on success the world and the
fields that `f` gives, on an error the world `w` and the error. -/
def answer (w : World) (r : Except ObjectError α) (f : α → World × List (String × Json)) :
    World × Answer :=
  match r with
  | .ok v => let (w', fs) := f v; (w', .ok fs)
  | .error e => (w, .err e)

/-- The table of the world, or `table`. -/
def tableOf (w : World) : Decode ObjectTable :=
  match w.table with
  | some t => pure t
  | none => throw "table"

/-- The operation `op` with the arguments `a`: the world after it and its
answer, or the reason why it was not run. -/
def run (w : World) (op : String) (a : Args) : Decode (World × Answer) := do
  match op with
  | "objects::validate_capacities" =>
    let r := validateCapacities (← sizesArg a) (← bytesArg a) (← u64 a "free") (← u64 a "table_pool")
      (← u64 a "cpus") (← u64 a "others")
    pure (answer w r fun c => (w, [("capacities", .str (capsText c))]))
  | "Capacities::allocations" =>
    let r := (← capsArg a).allocations (← sizesArg a) (← ownersArg a)
    pure (w, .ok [("allocations", .str (allocationsText r))])
  | "Capacities::root_limits" =>
    let r := (← capsArg a).rootLimits (← u64 a "committed") (← u64 a "loaded")
    pure (w, .ok [("limits", .str (limitsText r))])
  | "ObjectTable::new" =>
    let r := ObjectTable.new (← capsArg a) (← u64 a "first") (← storageArg a)
    match r, w.table with
    | .ok _, some _ => throw "table"
    | _, _ => pure (answer w r fun t => ({ w with table := some t }, []))
  | "ObjectTable::resolve" =>
    let r := (← tableOf w).resolve (← refArg w a "reference") (← named KINDS a "kind")
    pure (answer w r fun s => (w, [("slot", .str (slotText s))]))
  | "ObjectTable::choose" =>
    let r := (← tableOf w).choose (← u64 a "pool") (← named CLASSES a "class")
    pure (answer w r fun i => (w, [("slot", jnum i.toNat)]))
  | "ObjectTable::occupy" =>
    let r := (← tableOf w).occupy w.ws (← u64 a "pool") (← u32 a "slot") (← ownerArg w a)
    pure (answer w r fun (ws, r') =>
      let (w', h) := World.hold { w with ws } (.ref r')
      (w', [("handle", .str h), ("reference", .str (refText r'))]))
  | "ObjectTable::release" =>
    let r := (← tableOf w).release w.ws (← refArg w a "reference") (← named KINDS a "kind")
    pure (answer w r fun ws => ({ w with ws }, []))
  | "QuotaRecord::check" =>
    let r := (← recordArg w a "record").2.check (← named ITEMS a "item") (← u64 a "n")
    pure (answer w r fun _ => (w, []))
  | "QuotaRecord::charge" =>
    let (h, q) ← recordArg w a "record"
    let r := q.charge (← named ITEMS a "item") (← u64 a "n") (← named CLASSES a "class")
    pure (answer w r fun q' => (w.put h q', []))
  | "QuotaRecord::credit" =>
    let (h, q) ← recordArg w a "record"
    let r := q.credit (← named ITEMS a "item") (← u64 a "n") (← named CLASSES a "class")
    pure (answer w r fun q' => (w.put h q', []))
  | "QuotaRecord::split" =>
    let (p, rp, c, rc) ← pairArg w a
    let r := rp.split rc (← named SPLIT_ITEMS a "item") (← u64 a "share")
    pure (answer w r fun (rp', rc') => ((w.put p rp').put c rc', []))
  | "QuotaRecord::merge" =>
    let (p, rp, c, rc) ← pairArg w a
    pure (answer w (rp.merge rc) fun (rp', rc') => ((w.put p rp').put c rc', []))
  | "QuotaRecord::start_root" =>
    let (h, q) ← recordArg w a "record"
    pure (answer w (q.startRoot (← limitsArg a)) fun q' => (w.put h q', []))
  | "WriteSet::stage" =>
    let r := w.ws.stage (← tableOf w) (← keyArg a)
    pure (answer w r fun ws => ({ w with ws }, []))
  | "WriteSet::commit" =>
    let empty := { w with ws := .empty }
    let r := w.ws.commit (← tableOf w) w.audit (← named POINTS a "point")
    pure (answer empty r fun (t, au) => ({ empty with table := some t, audit := au }, []))
  | "WriteSet::discard" => pure ({ w with ws := w.ws.discard }, .ok [])
  | "ObjectTable::counts" =>
    let c := (← tableOf w).counts (← named POOLS a "pool")
    pure (w, .ok [("counts", .str (countsText c))])
  | "QuotaRecord::usage" =>
    let q := (← recordArg w a "record").2.usage (← named ITEMS a "item")
    pure (w, .ok [("usage", .str (itemText q))])
  | "seq" =>
    let _ ← u64 a "seed"
    pure ({}, .ok [])
  | "record" =>
    let (w', h) := w.hold (.record .zero)
    pure (w', .ok [("handle", .str h)])
  | "start_record" =>
    let (w', h) := w.hold (.record (QuotaRecord.start (← u64 a "capability_slots") (← u64 a "table_pool")))
    pure (w', .ok [("handle", .str h)])
  | _ => throw "op"

/-- Whether a line writes a number other than in decimal digits: outside its
strings a sign, a point, or an exponent after a digit. `Json.parse` computes
`10 ^ e` for an exponent `e`, which a large `e` makes panic or fill the
memory. -/
def otherNumber : List Char → Bool :=
  go false false ' '
where
  go (str esc : Bool) (prev : Char) : List Char → Bool
    | [] => false
    | c :: cs =>
      if str then go (esc || c != '"') (!esc && c == '\\') c cs
      else if c == '"' then go true false c cs
      else if c == '-' || c == '+' || c == '.' || ((c == 'e' || c == 'E') && prev.isDigit) then true
      else go false false c cs

/-- A request line: a JSON object of exactly `op`, the name of an operation,
and `args`, an object of exactly its arguments, whose numbers are written in
decimal digits. -/
def request (w : World) (line : String) : Decode (World × Answer) := do
  if otherNumber line.toList then throw "line"
  let top ← match Json.parse line with
    | .ok (.obj top) => pure top
    | _ => throw "line"
  let (op, a) ← match top.get? "op", top.get? "args" with
    | some (.str op), some (.obj a) => if top.size = 2 then pure (op, a) else throw "line"
    | _, _ => throw "line"
  let keys ← (List.lookup op OPS).elim (throw "op") pure
  if a.size = keys.length ∧ keys.all (fun k => (a.get? k).isSome) then run w op a
  else throw "args"

/-- The response line to an answer with the canonical text of the world
after the request. -/
def render (w : World) (ans : Answer) : String :=
  let state := ("state", Json.str (canonical w))
  let fields := match ans with
    | .ok fs => [("ok", Json.mkObj fs), state]
    | .err e => [("err", Json.str e.name), state]
    | .bad reason => [("bad", Json.str reason), state]
  (Json.mkObj fields).compress

/-- The world after a request line and the response line. -/
def respond (w : World) (line : String) : World × String :=
  let (w', ans) := match request w line with
    | .ok r => r
    | .error reason => (w, .bad reason)
  (w', render w' ans)

/-- The response lines to request lines from the empty world. -/
def session (lines : List String) : List String :=
  let step := fun ((w, out) : World × List String) line =>
    let (w', r) := respond w line
    (w', r :: out)
  (lines.foldl step ({}, [])).2.reverse

/-! ## The executable -/

/-- The cycle of the benchmark: the creation of a process by the kernel
domain, its resolution and its release, then a free record with the root's
limits and a charge. Each cycle starts from the empty world. -/
def BENCH : List String :=
  [r#"{"op":"seq","args":{"seed":0}}"#,
    r#"{"op":"ObjectTable::new","args":{"capacities":"2/2/1/1/1/1/1/0/0/0/0/0/32/1","first":1,"storage":"2/2/1/1/1"}}"#,
    r#"{"op":"ObjectTable::choose","args":{"pool":1,"class":"ordinary"}}"#,
    r#"{"op":"WriteSet::stage","args":{"key":"slot:process:0"}}"#,
    r#"{"op":"WriteSet::stage","args":{"key":"counts:process"}}"#,
    r#"{"op":"ObjectTable::occupy","args":{"pool":1,"slot":0,"owner":"kernel"}}"#,
    r#"{"op":"WriteSet::commit","args":{"point":"none"}}"#,
    r#"{"op":"ObjectTable::resolve","args":{"reference":"h0","kind":"process"}}"#,
    r#"{"op":"WriteSet::stage","args":{"key":"slot:process:0"}}"#,
    r#"{"op":"WriteSet::stage","args":{"key":"counts:process"}}"#,
    r#"{"op":"ObjectTable::release","args":{"reference":"h0","kind":"process"}}"#,
    r#"{"op":"WriteSet::commit","args":{"point":"none"}}"#,
    r#"{"op":"record","args":{}}"#,
    r#"{"op":"QuotaRecord::start_root","args":{"record":"h1","limits":"1/1/1/8/8"}}"#,
    r#"{"op":"QuotaRecord::charge","args":{"record":"h1","item":"committed_pages","n":2,"class":"ordinary"}}"#,
    r#"{"op":"QuotaRecord::usage","args":{"record":"h1","item":"committed_pages"}}"#]

/-- `n` requests of the cycle `lines` from request `i`: the bytes of their
responses. -/
def bench (lines : Array String) : Nat → Nat → World → Nat → Nat
  | 0, _, _, bytes => bytes
  | n + 1, i, w, bytes =>
    let (w', out) := respond w (lines.getD (i % lines.size) "")
    bench lines n (i + 1) w' (bytes + out.utf8ByteSize)

/-- Answers each line of `input` on `output`, flushed after each response,
until the end of the input; the number of lines. -/
partial def serve (input output : IO.FS.Stream) (w : World) (n : Nat) : IO Nat := do
  let line ← input.getLine
  if line.isEmpty then return n
  let (w', out) := respond w line
  output.putStrLn out
  output.flush
  serve input output w' (n + 1)

/-- The program: without arguments it answers standard input from the empty
world; with `--bench <n>` it answers `n` requests of `BENCH` and prints
`steps <n> ns <total> ns/step <mean> bytes <bytes>`. Exit 2 for other
arguments. -/
def program (args : List String) : IO UInt32 := do
  match args, args.tail.head?.bind number with
  | [], _ =>
    let _ ← serve (← IO.getStdin) (← IO.getStdout) {} 0
    return 0
  | ["--bench", _], some n =>
    let t₀ ← IO.monoNanosNow
    let bytes := bench BENCH.toArray n 0 {} 0
    if bytes = 0 ∧ 0 < n then IO.eprintln "no response"
    let t₁ ← IO.monoNanosNow
    IO.println s!"steps {n} ns {t₁ - t₀} ns/step {(t₁ - t₀) / max n 1} bytes {bytes}"
    return 0
  | _, _ =>
    IO.eprintln "usage: krepiDrtObjects [--bench <steps>]"
    return 2

end Krepi.SpecTests.Objects.Drt

end

/-- The entry of the executable `krepiDrtObjects`, the only `main` below
`Krepi` (`docs/formal-verification.md`, Differential random tests). -/
public def main (args : List String) : IO UInt32 := Krepi.SpecTests.Objects.Drt.program args
