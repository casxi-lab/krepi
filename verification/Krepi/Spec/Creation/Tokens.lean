module

public import Krepi.Spec.Creation.Boot

/-!
# Creation: the shared fields as transactions that hold a token

The two shared rows of the contract's `State fields`
(`docs/domains/objects-capabilities/creation/contract.md`):

- the chain of the children of each process, its first and last child and the
  siblings of each child, under the tokens of the process slots that a change of a
  link joins: a commit holds those of the creator, of the child and, when the creator
  has one, of its former last child;
- the process of each thread, under the token of the thread pool, which the
  creation of the thread holds in the write set that occupies its slot: a commit
  and the boot of the root. The field is read-only afterwards, so a creation that
  reads it to bind a thread holds no token of it.

The staging records are per-process, under the token of their process, and the
root is in no chain, so that its boot changes no link of another process. The items
of the other components are covered by their own tokens, which their specifications
state.

Every entry that writes one of the two fields is here a transaction that takes,
during its checks, the tokens of the keys that it names and releases them after its
write-back. A transaction whose tokens do not cover one of its keys is not enabled
and gives none. With one CPU the executing CPU holds every token,
`Tokens.executing`, so every transaction is the entry itself.
-/

@[expose] public section

namespace Krepi.Spec.Creation

open Krepi.Spec.Objects (ObjectRef)

/-! ## Tokens -/

/-- A token of a shared field: that of the links in process slot `i`, or that of the
thread pool for the processes of its threads. -/
inductive TokenKey where
  | process (i : Nat)
  | threads
  deriving DecidableEq, Repr, Inhabited

/-- The tokens that a transaction holds: the process slots, and whether it holds the
thread pool. -/
structure Tokens where
  process : Nat → Bool
  threads : Bool

/-- The tokens that the executing CPU holds with one CPU: every token. -/
def Tokens.executing : Tokens := ⟨fun _ => true, true⟩

/-- Whether the tokens cover a key. -/
def Tokens.covers (tok : Tokens) : TokenKey → Bool
  | .process i => tok.process i
  | .threads => tok.threads

/-- A transaction under tokens: the result of the entry when the tokens cover every
key that it names, none otherwise. -/
def Tokens.hold (tok : Tokens) (keys : List TokenKey) (result : α) : Option α :=
  if keys.all tok.covers then some result else none

/-! ## The entries under tokens -/

/-- The tokens of `spawn_commit`: the process slots of the creator, of the child,
the lowest free one of the ordinary range, and of the former last child of the
creator, when it has one; and the thread pool. -/
def Core.commitTokens (c : Core) (creator : ObjectRef) : List TokenKey :=
  let child : List TokenKey := match c.choosePool .process with
    | .ok i => [.process i.toNat]
    | .error _ => []
  let last := ((c.linksAt creator.slot.toNat).last.map TokenKey.process).toList
  [.process creator.slot.toNat, .threads] ++ child ++ last

/-- `spawn_commit` under tokens. -/
def State.spawnCommitUnder (tok : Tokens) (s : State) (decode : ClassDecoding)
    (creator thread : ObjectRef) (a : CommitArguments) (now : UInt64) (armed : Bool) :
    Option (Except Error (State × Step)) :=
  tok.hold (s.core.commitTokens creator) (s.spawnCommit decode creator thread a now armed)

/-- `boot_root` under tokens: the token of the thread pool. -/
def State.bootRootUnder (tok : Tokens) (s : State) (committed : UInt64) (plan : RootPlan)
    (now : UInt64) (armed : Bool) : Option (Except Error (State × Step)) :=
  tok.hold [.threads] (s.bootRoot committed plan now armed)

end Krepi.Spec.Creation

/-! ## Witnesses

Theorems that witness that the transactions under tokens neither always run nor
never run, on every state and every input. -/

namespace Krepi.Spec.Creation.TokenWitnesses

open Krepi.Spec.Creation
open Krepi.Spec.Objects (ObjectRef)

/-- With every token, `spawn_commit` and `boot_root` under tokens are the
entries. -/
theorem executingEnables (s : State) (decode : ClassDecoding) (creator thread : ObjectRef)
    (a : CommitArguments) (committed : UInt64) (plan : RootPlan) (now : UInt64) (armed : Bool) :
    s.spawnCommitUnder Tokens.executing decode creator thread a now armed =
        some (s.spawnCommit decode creator thread a now armed) ∧
      s.bootRootUnder Tokens.executing committed plan now armed =
        some (s.bootRoot committed plan now armed) :=
  ⟨ite_eq_left (List.all_eq_true.mpr fun k _ => by cases k <;> rfl), rfl⟩

/-- `spawn_commit` is not enabled without the token of the slot of the creator, of
the slot that the child takes, of that of the former last child of the creator or
of the thread pool; for a creator without a child, the tokens of the creator, of
the child and of the thread pool enable it. `boot_root` is not enabled without the
token of the thread pool. -/
theorem missingTokenDisables (tok : Tokens) (s : State) (decode : ClassDecoding)
    (creator thread : ObjectRef) (a : CommitArguments) (committed : UInt64) (plan : RootPlan)
    (now : UInt64) (armed : Bool) (child : UInt32) (h : s.core.choosePool .process = .ok child) :
    (tok.process creator.slot.toNat = false →
        s.spawnCommitUnder tok decode creator thread a now armed = none) ∧
      (tok.process child.toNat = false →
        s.spawnCommitUnder tok decode creator thread a now armed = none) ∧
      (∀ l, (s.core.linksAt creator.slot.toNat).last = some l → tok.process l = false →
        s.spawnCommitUnder tok decode creator thread a now armed = none) ∧
      (tok.threads = false →
        s.spawnCommitUnder tok decode creator thread a now armed = none ∧
          s.bootRootUnder tok committed plan now armed = none) ∧
      ((s.core.linksAt creator.slot.toNat).last = none → tok.process creator.slot.toNat = true →
        tok.process child.toNat = true → tok.threads = true →
        s.spawnCommitUnder tok decode creator thread a now armed =
          some (s.spawnCommit decode creator thread a now armed)) := by
  refine ⟨fun k => ?_, fun k => ?_, fun l e k => ?_, fun k => ⟨?_, ?_⟩, fun e k1 k2 k3 => ?_⟩ <;>
    simp_all [State.spawnCommitUnder, State.bootRootUnder, Tokens.hold, Core.commitTokens,
      Tokens.covers]

end Krepi.Spec.Creation.TokenWitnesses
