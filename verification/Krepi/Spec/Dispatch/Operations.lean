module

public import Krepi.Spec.Capabilities.Lookup

/-!
# Dispatch: the operations of release 0.1 and their rights

The 31 operations that the dispatch table serves in release 0.1, with the
lookups of their handles, as the table of `Rights` of the contract
(`docs/domains/runtime-sdk/dispatch/contract.md`) lists them. They are one
choice of the operations of a dispatch table: `syscall` and the statements
about it take any type of operations and do not name this one, so an operation that
a later contract adds takes a row here and changes no statement about
`syscall`. The numbers of the operations and the registers of their arguments
belong to the ABI inventory and are not here.

The dispatch makes no check of rights. Each right is a constant of the
operation, which the lookups of its entry check on the table of the caller's
own process; it is written here as the checks of the resolution of a handle
of the capabilities component (`Krepi.Spec.Capabilities.Lookup`):

- a lookup for a kind and a right makes all eight checks with the kind and
  the right of `Use`, as `State.lookupFor` does (`Lookup.needs`);
- a source of a new capability has any kind and needs GRANT and every right
  requested for that capability (`Lookup.source`);
- `close` and `revoke` make the checks of their own entries.

The requested rights are the mask of a new capability, which only
attenuates: no other value of EL0 changes the rights that a lookup checks,
and they only add rights that the source must hold.

Three conditions of the table are rules of the components after the lookup,
not rights: the capability `create` names the caller's process, `receive` is
called by the bound thread of its endpoint, and `reap` by the owner of the
process. The specification of the IPC component states the second; the creation
and lifecycle components, whose rules the others are, have no specification yet.
-/

@[expose] public section

namespace Krepi.Spec.Dispatch

open Krepi.Spec.Capabilities (Checks Use)

/-! ## Operations -/

/-- The operations of the native ABI in release 0.1, in the order of the
table of `Rights`: four of the capabilities component, three of the IPC
component, six of the waits component, one of the scheduler, seven of the
creation component, five of the VM component and five of the lifecycle
component. -/
inductive Operation where
  | copy
  | derive
  | close
  | revoke
  | call
  | receive
  | reply
  | signal
  | wait
  | sleep
  | waitSetAdd
  | waitSetRemove
  | waitSetWait
  | yield
  | createEndpoint
  | createNotification
  | spawnBegin
  | spawnSegment
  | spawnGrant
  | spawnCommit
  | spawnAbort
  | reserve
  | commit
  | decommit
  | mprotect
  | release
  | exit
  | kill
  | query
  | reap
  | watch
  deriving DecidableEq, Repr, Inhabited

/-- The operations in the order of the table. -/
def Operation.all : List Operation :=
  [.copy, .derive, .close, .revoke, .call, .receive, .reply, .signal, .wait, .sleep, .waitSetAdd,
    .waitSetRemove, .waitSetWait, .yield, .createEndpoint, .createNotification, .spawnBegin,
    .spawnSegment, .spawnGrant, .spawnCommit, .spawnAbort, .reserve, .commit, .decommit, .mprotect,
    .release, .exit, .kill, .query, .reap, .watch]

/-- The name of an operation as the contract writes it. -/
def Operation.name : Operation → String
  | .copy => "copy"
  | .derive => "derive"
  | .close => "close"
  | .revoke => "revoke"
  | .call => "call"
  | .receive => "receive"
  | .reply => "reply"
  | .signal => "signal"
  | .wait => "wait"
  | .sleep => "sleep"
  | .waitSetAdd => "wait_set_add"
  | .waitSetRemove => "wait_set_remove"
  | .waitSetWait => "wait_set_wait"
  | .yield => "yield"
  | .createEndpoint => "create_endpoint"
  | .createNotification => "create_notification"
  | .spawnBegin => "spawn_begin"
  | .spawnSegment => "spawn_segment"
  | .spawnGrant => "spawn_grant"
  | .spawnCommit => "spawn_commit"
  | .spawnAbort => "spawn_abort"
  | .reserve => "reserve"
  | .commit => "commit"
  | .decommit => "decommit"
  | .mprotect => "mprotect"
  | .release => "release"
  | .exit => "exit"
  | .kill => "kill"
  | .query => "query"
  | .reap => "reap"
  | .watch => "watch"

/-! ## The lookups of the handles -/

/-- A handle that an operation looks up: the argument that holds it, by its
name in the table, and the checks of its resolution. There is one set of
checks, or one for each kind of object that the operation takes in the
argument; the kind of the capability that the handle names then selects
the set. -/
structure Lookup where
  argument : String
  checks : List Checks
  deriving DecidableEq, Repr

/-- The handle `argument` of an operation that needs the kind and the right of
one of the uses `us`. -/
def Lookup.needs (argument : String) (us : List Use) : Lookup :=
  ⟨argument, us.map fun u => .lookup u.kind u.right⟩

/-- The handle `argument` of the source of a new capability with the rights
`requested`: any kind, with GRANT and those rights. -/
def Lookup.source (argument : String) (requested : Nat) : Lookup := ⟨argument, [.source requested]⟩

/-- The handles that an operation looks up, in the order of its row, with the
checks of each. `requested` is the mask of the rights that the call asks for
a new capability: of the capability of `derive`, of the transfer of a `call`,
of the grant of `spawn_grant`, and of each staged grant of `spawn_commit`,
which looks up the source of each grant again. A `call` without a transfer
and a `spawn_commit` without a grant look up only their first handle. -/
def Operation.lookups (requested : Nat) : Operation → List Lookup
  | .copy => [.source "source" 0]
  | .derive => [.source "source" requested]
  | .close => [⟨"handle", [.close]⟩]
  | .revoke => [⟨"handle", [.revoke]⟩]
  | .call => [.needs "endpoint" [.call], .source "transfer" requested]
  | .receive => [.needs "endpoint" [.receive]]
  | .reply => [.needs "reply" [.reply]]
  | .signal => [.needs "target" [.signal]]
  | .wait => [.needs "handle" [.wait]]
  | .waitSetAdd => [.needs "handle" [.wait, .receive]]
  | .createEndpoint => [.needs "create" [.create], .needs "thread" [.bindReceiver]]
  | .createNotification | .spawnBegin => [.needs "create" [.create]]
  | .spawnGrant => [.source "source" requested]
  | .spawnCommit => [.needs "create" [.create], .source "grant" requested]
  | .kill => [.needs "process" [.kill]]
  | .query => [.needs "process" [.query]]
  | .reap => [.needs "process" [.reap]]
  | .watch => [.needs "process" [.subscribe], .needs "notification" [.signal]]
  | .sleep | .waitSetRemove | .waitSetWait | .yield | .spawnSegment | .spawnAbort | .reserve
  | .commit | .decommit | .mprotect | .release | .exit => []

end Krepi.Spec.Dispatch
