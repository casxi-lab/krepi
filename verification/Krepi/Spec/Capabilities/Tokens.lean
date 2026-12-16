module

public import Krepi.Spec.Capabilities.Teardown
public import Krepi.Spec.Capabilities.Transfer
public import Krepi.Spec.Objects.Tokens

/-!
# Capabilities: the fields under tokens

The rows of the contract's `State fields`
(`docs/domains/objects-capabilities/capabilities/contract.md`): the shared
row, the count of capabilities of each object, under the token of the pool of
the object; and the three per-process rows, the fields, the derivation links
and the revocation mark of each entry, under the token of the process of the
table. Every entry is here a transaction that takes, during its checks, the
tokens of the keys that it reads and writes, as each module of the entries
gives them, and releases them after its write-back: the token of every table
whose entries it reads or writes (its own, those of the ancestors that a lookup
reads, of the entries that it splices and of a receiver); the token of the
pool of every object slot or pool counts that it reads or writes, as for a
release (`Krepi.Spec.Objects.Tokens`); and for a quota record of a process,
which lies in its process slot, the tokens of the process pool and the record. A
transaction whose tokens do not cover one of its keys is not enabled and gives
none. With one CPU the executing CPU holds every token, `Tokens.executing`, so
every transaction is the entry itself. `Tables::new` runs on the boot CPU
before any token exists.
-/

@[expose] public section

namespace Krepi.Spec.Capabilities

open Krepi.Spec.Objects (Kind ObjectRef Pool RecordId BootCpu Capacities)

/-! ## Tokens -/

/-- The tokens that a transaction holds: the tables by process slot, the pools,
and the quota records. -/
structure Tokens where
  table : Nat → Bool
  pool : Pool → Bool
  record : RecordId → Bool

/-- The tokens that the executing CPU holds with one CPU: every token. -/
def Tokens.executing : Tokens := ⟨fun _ => true, fun _ => true, fun _ => true⟩

/-- The tokens of a transaction that holds none. -/
def Tokens.empty : Tokens := ⟨fun _ => false, fun _ => false, fun _ => false⟩

/-- Whether the tokens cover a key: an entry needs the token of its table; an
object slot and the counts of a pool the token of the pool; the record of a
process the tokens of the process pool and of the record; the record of the
kernel domain its token. -/
def Tokens.covers (tok : Tokens) : Key → Bool
  | .entry p _ => tok.table p
  | .object q _ => tok.pool q
  | .counts q => tok.pool q
  | .record i => tok.pool .process && tok.record (.process i)
  | .kernel => tok.record .kernel

/-- A transaction under tokens: the result of the entry when the tokens cover
every key that it names, none otherwise. -/
def Tokens.hold (tok : Tokens) (keys : List Key) (result : α) : Option α :=
  if keys.all tok.covers then some result else none

/-! ## The entries under tokens -/

/-- `Tables::new` on the boot CPU, before any token exists. -/
def Tables.newOnBoot (_ : BootCpu) (c : Capacities) (entries : Nat) :
    Except CapabilityError (List (List Entry)) :=
  Tables.new c entries

/-- `lookup` under tokens: the keys that the resolution reads. -/
def State.lookupUnder (tok : Tokens) (s : State) (caller : ObjectRef) (h : UInt64) (k : Kind)
    (rights : UInt8) : Option (Except CapabilityError Found) :=
  tok.hold (s.resolveKeys caller h) (s.lookup caller h k rights)

/-- `count` under tokens: the object slot of the reference. -/
def State.countUnder (tok : Tokens) (s : State) (r : ObjectRef) :
    Option (Except CapabilityError Nat) :=
  tok.hold ((s.objects.poolOf? r.pool).toList.map (Key.object · r.slot.toNat)) (s.count r)

/-- `derive` under tokens: the resolution of the source and the write set. -/
def State.deriveUnder (tok : Tokens) (s : State) (caller : ObjectRef)
    (source rights slot badge : UInt64) : Option (Except CapabilityError (State × UInt64)) :=
  tok.hold (s.resolveKeys caller source ++ s.deriveKeys caller source slot)
    (s.derive caller source rights slot badge)

/-- `copy` under tokens: the resolution of the source and the write set. -/
def State.copyUnder (tok : Tokens) (s : State) (caller : ObjectRef) (source slot : UInt64) :
    Option (Except CapabilityError (State × UInt64)) :=
  tok.hold (s.resolveKeys caller source ++ s.deriveKeys caller source slot)
    (s.copy caller source slot)

/-- `close` under tokens: the resolution of the handle and the write set. -/
def State.closeUnder (tok : Tokens) (s : State) (caller : ObjectRef) (h : UInt64) :
    Option (Except CapabilityError State) :=
  tok.hold (s.resolveKeys caller h ++ s.closeKeys caller h) (s.close caller h)

/-- `revoke` under tokens: the resolution of the handle and the write set. -/
def State.revokeUnder (tok : Tokens) (s : State) (caller : ObjectRef) (h : UInt64) :
    Option (Except CapabilityError (State × RevokeResult)) :=
  tok.hold (s.resolveKeys caller h ++ s.revokeKeys caller h) (s.revoke caller h)

/-- `install` under tokens: the write set, whose object slot it resolves. -/
def State.installUnder (tok : Tokens) (s : State) (process : ObjectRef) (slot : UInt64) (k : Kind)
    (r : ObjectRef) (rights record : UInt64) : Option (Except CapabilityError (State × UInt64)) :=
  tok.hold (State.installKeys process slot k r) (s.install process slot k r rights record)

/-- `reserve` under tokens: the resolution of the source, the receive slot and
the write set. -/
def State.reserveUnder (tok : Tokens) (s : State) (sender : ObjectRef) (source rights : UInt64)
    (mode : TransferMode) (receiver : ObjectRef) (slot : UInt64) :
    Option (Except CapabilityError (State × EntryRef)) :=
  tok.hold (s.resolveKeys sender source ++ .entry receiver.slot.toNat slot.toNat ::
      s.reserveKeys sender source receiver slot)
    (s.reserve sender source rights mode receiver slot)

/-- The keys that `commit` and `abort` read: the reservation and the entries
of the live references of its path, its source and ancestors. -/
def State.reservationKeys (s : State) (r : EntryRef) : List Key :=
  r.key :: ((((s.deref? r).map (·.path)).getD []).filter s.live).map (·.key)

/-- `commit` under tokens: the keys that it reads and the write set. -/
def State.commitUnder (tok : Tokens) (s : State) (r : EntryRef) :
    Option (Except CapabilityError (State × UInt64)) :=
  tok.hold (s.reservationKeys r ++ s.commitKeys r) (s.commit r)

/-- `abort` under tokens: the keys that it reads and the write set. -/
def State.abortUnder (tok : Tokens) (s : State) (r : EntryRef) :
    Option (Except CapabilityError (State × AbortResult)) :=
  tok.hold (s.reservationKeys r ++ s.abortKeys r) (s.abort r)

/-- A step of a teardown under tokens: the slots of the batch and the write
set. -/
def State.teardownStepUnder (tok : Tokens) (s : State) (process : ObjectRef) (next : UInt64) :
    Option (Except CapabilityError (State × TeardownResult)) :=
  tok.hold ((s.batch next.toNat).map (Key.entry process.slot.toNat) ++
      .entry process.slot.toNat next.toNat :: s.teardownKeys process next)
    (s.teardownStep process next)

end Krepi.Spec.Capabilities

/-! ## Witnesses

Theorems that witness that the transactions under tokens neither always run
nor never run: with the tokens of the executing CPU, `close` and `derive` are
the entries themselves, on every state and every input; without the tokens of
their keys, they are not enabled. -/

namespace Krepi.Spec.Capabilities.TokenWitnesses

open Krepi.Spec.Capabilities
open Krepi.Spec.Objects (ObjectRef)

/-- With every token, `close` and `derive` under tokens are the entries. -/
theorem executingEnables (s : State) (a : ObjectRef) (h rights slot badge : UInt64) :
    s.closeUnder Tokens.executing a h = some (s.close a h) ∧
      s.deriveUnder Tokens.executing a h rights slot badge =
        some (s.derive a h rights slot badge) :=
  ⟨ite_eq_left (List.all_eq_true.mpr fun k _ => by cases k <;> rfl),
    ite_eq_left (List.all_eq_true.mpr fun k _ => by cases k <;> rfl)⟩

/-- Without the token of the caller's table, `close` and `derive` are not
enabled. -/
theorem missingTokenDisables (s : State) (a : ObjectRef) (h rights slot badge : UInt64) :
    s.closeUnder Tokens.empty a h = none ∧
      s.deriveUnder Tokens.empty a h rights slot badge = none :=
  ⟨rfl, rfl⟩

end Krepi.Spec.Capabilities.TokenWitnesses
