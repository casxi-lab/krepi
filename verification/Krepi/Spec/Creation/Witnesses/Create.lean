module

public import Krepi.Spec.Creation.Witnesses.Fixture

/-!
# Creation: witnesses of `create_endpoint` and `create_notification`

Theorems that witness, on concrete states, that each of the two entries
succeeds, with the whole state that it leaves, that it gives each error of its
row of the error table, and which of two errors decides when a call breaks two
rules (`docs/domains/objects-capabilities/creation/contract.md`, `Endpoints`,
`Notifications` and `Errors`). Every expected value is a literal worked out from
the contract, never computed by the specification; each is proved by evaluation.

The states are changes of `parent` (`Krepi.Spec.Creation.Witnesses.Fixture`):
the calls of R name its handles `0@1` to itself, `1@1` to its thread, `2@1` to P
and `3@1` to S, 65536 to 65539, and `5@1` and `6@1`, 65541 and 65542, to entries
that transitions of the capabilities component make. Slot 4 is empty.
-/

@[expose] public section

namespace Krepi.Spec.Creation.Witnesses

open Krepi.Spec.Objects (ObjectRef QuotaRecord)

/-! ## The states -/

/-- `parent` after transitions of the capabilities component. -/
def after (as : List Capabilities.Action) : Core := run parent as

/-- `parent` when P has been reaped, after transitions of the capabilities
component. -/
def reaped (as : List Capabilities.Action) : Core := run parent (as ++ REAP)

/-- Transitions of R: a derivation without a badge, a copy, a close and the first
call of a revocation, by handles; and the reservation of a move of `5@1` with the
rights 1 into P[2], which is not committed. -/
def derive (source rights slot : UInt64) : Capabilities.Action := .derive R source rights slot 0
@[inherit_doc derive] def copy (source slot : UInt64) : Capabilities.Action := .copy R source slot
@[inherit_doc derive] def close (h : UInt64) : Capabilities.Action := .close R h
@[inherit_doc derive] def revoke (h : UInt64) : Capabilities.Action := .revoke R h
@[inherit_doc derive] def MOVE : Capabilities.Action := .reserve R 65541 1 .move P 2

/-- `parent` when R has made in slot 5 of its table: a copy of a capability, which
it has closed; a copy of another one after that, at the next generation; a
derivation from a capability, whose revocation is then pending; and a copy of a
capability, which is the source of a pending move. -/
def shut (h : UInt64) : Core := after [copy h 5, close 65541]
@[inherit_doc shut] def refilled (h h' : UInt64) : Core := after [copy h 5, close 65541, copy h' 5]
@[inherit_doc shut] def revoking (h rights : UInt64) : Core := after [derive h rights 5, revoke h]
@[inherit_doc shut] def moving (h : UInt64) : Core := after [copy h 5, MOVE]

/-- `parent` whose entries in `slots` of the table of R have a `moving` of generation 0
and other fields that are not 0: a reference that is none (`EntryRef.isNone`), so that
none of them is the source of a move. No entry writes it, only `EntryRef.none`. -/
def unmoved (slots : List Nat) : Core :=
  slots.foldl (fun c i => editEntry c 3 i ({ · with moving := ⟨1, 1, 1, 0⟩ })) parent

/-- The state after the creation by R, on `c`, of an endpoint, or of a
notification, into each of the slots; a state without a slot of any table when
one fails. -/
def endpoints (c : Core) : List UInt64 → Core
  | [] => c
  | i :: is =>
    match c.createEndpoint R 65536 65537 i false with
    | .ok (c', _) => endpoints c' is
    | .error _ => { c with caps := default }
@[inherit_doc endpoints] def notifications (c : Core) : List UInt64 → Core
  | [] => c
  | i :: is =>
    match c.createNotification R 65536 i false with
    | .ok (c', _) => notifications c' is
    | .error _ => { c with caps := default }

/-- `parent` when R has used its limit of 2 endpoints, or of 2 notifications, in
the slots 4 and 7, the last of its table; slot 2 of the pool is free. -/
def endpointsUsed : Core := endpoints parent [4, 7]
@[inherit_doc endpointsUsed] def notificationsUsed : Core := notifications parent [4, 7]

/-- The state with slot 6 of the table of R retired, at the last generation. -/
def retiredSlot (c : Core) : Core := editEntry c 3 6 fun _ =>
  ⟨.retired, 281474976710655, 1, .process, 0, .clear, ⟨0, 0, 0⟩, 0, .none, [], .none, .none, .none,
    .none⟩

/-- The call of R, in the state `c`, of `create_endpoint` with the arguments
`create`, `thread` and `slot`, or of `create_notification` with `create` and
`slot`, gives the error `e`. -/
abbrev EndpointRefused (c : Core) (create thread slot : UInt64) (e : Error) : Prop :=
  c.createEndpoint R create thread slot false = .error e
@[inherit_doc EndpointRefused] abbrev NotificationRefused (c : Core) (create slot : UInt64)
    (e : Error) : Prop :=
  c.createNotification R create slot false = .error e

/-! ## Success -/

/-- The state `c` with the endpoint of slot 0 of its pool at generation 1, owned
by R, with one capability, R[4], with SEND, RECEIVE, GRANT and REVOKE; bound to
`bound`; with the quota record `record` of R, whose table has `slots` entries. -/
def withEndpoint (c : Core) (bound : ObjectRef) (record : QuotaRecord) (slots : Nat) : Core :=
  { editEntry c 3 4 fun _ => ⟨.usable, 1, 1, .endpoint, 15, .clear, ⟨3, 0, 1⟩, 0, .none, [], .none,
      .none, .none, .none⟩ with
    caps.kernel.table.pools.process := processes record
    caps.kernel.table.pools.endpoint := ⟨[ROOTS .zero, FREE, FREE, FREE], ⟨3, 1, 0⟩⟩
    caps.kernel.audit := ⟨⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩
    caps.kernel.held := [⟨2, 0, 3⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨slots, 0, 18⟩]
    caps.counts.endpoint := [1, 0, 0, 0]
    bound := [some bound, none, none, none] }

/-- The state `c` with the notification of slot 0 of its pool at generation 1,
owned by R, with one capability, R[4], with SIGNAL, WAIT, GRANT and REVOKE. -/
def withNotification (c : Core) : Core :=
  { editEntry c 3 4 fun _ => ⟨.usable, 1, 1, .notification, 15, .clear, ⟨4, 0, 1⟩, 0, .none, [],
      .none, .none, .none, .none⟩ with
    caps.kernel.table.pools.process := processes
      (quota ⟨3, 1, 0⟩ ⟨2, 0, 0⟩ ⟨2, 1, 0⟩ ⟨8, 5, 0⟩ ⟨124, 0, 0⟩ ⟨56, 18, 0⟩ ⟨1, 1, 0⟩)
    caps.kernel.table.pools.notification := ⟨[ROOTS .zero, FREE, FREE, FREE], ⟨3, 1, 0⟩⟩
    caps.kernel.audit := ⟨⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩
    caps.kernel.held := [⟨2, 0, 3⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨5, 0, 18⟩]
    caps.counts.notification := [1, 0, 0, 0] }

/-- `create_endpoint` gives the handle `4@1` and the state with the endpoint, and
changes nothing else: for the thread S of another process, by a capability with
CONTROL alone, and for the thread of the caller. R uses one endpoint and one
capability slot more. -/
theorem createEndpointOk :
    (after [derive 65539 2 5]).createEndpoint R 65536 65541 4 false =
        .ok (withEndpoint (after [derive 65539 2 5]) S
          (quota ⟨3, 1, 0⟩ ⟨2, 1, 0⟩ ⟨2, 0, 0⟩ ⟨8, 6, 0⟩ ⟨124, 0, 0⟩ ⟨56, 18, 0⟩ ⟨1, 1, 0⟩) 6,
          65540) ∧
      parent.createEndpoint R 65536 65537 4 false =
        .ok (withEndpoint parent RT
          (quota ⟨3, 1, 0⟩ ⟨2, 1, 0⟩ ⟨2, 0, 0⟩ ⟨8, 5, 0⟩ ⟨124, 0, 0⟩ ⟨56, 18, 0⟩ ⟨1, 1, 0⟩) 5,
          65540) := by
  decide +kernel

/-- `create_notification` gives the handle `4@1` and the state with the
notification, and changes nothing else; so it does when P is no longer alive. -/
theorem createNotificationOk :
    parent.createNotification R 65536 4 false = .ok (withNotification parent, 65540) ∧
      (dying parent).createNotification R 65536 4 false =
        .ok (withNotification (dying parent), 65540) := by
  decide +kernel

/-! ## The errors of `create_endpoint` -/

/-- A slot not below `capability_slots`, 8: 8, $2^{16}$ and $2^{64} - 1$. -/
theorem createEndpointInvalidSlot :
    EndpointRefused parent 65536 65539 8 .invalidSlot ∧
      EndpointRefused parent 65536 65539 65536 .invalidSlot ∧
      EndpointRefused parent 65536 65539 18446744073709551615 .invalidSlot := by
  decide +kernel

/-- For `create` and for `thread`: a handle of a slot beyond the table, `8@1`; a
handle of a slot that has never been filled; a handle of an earlier generation of
a slot that holds a capability of the same kind again; and a capability of the
other kind. -/
theorem createEndpointHandles :
    EndpointRefused parent 65544 65539 4 .invalidHandle ∧
      EndpointRefused parent 65536 65544 4 .invalidHandle ∧
      EndpointRefused parent 65541 65539 4 .noCapability ∧
      EndpointRefused parent 65536 65541 4 .noCapability ∧
      EndpointRefused (refilled 65536 65536) 65541 65539 4 .staleHandle ∧
      EndpointRefused (refilled 65539 65539) 65536 65541 4 .staleHandle ∧
      EndpointRefused parent 65537 65539 4 .wrongType ∧
      EndpointRefused parent 65536 65538 4 .wrongType := by
  decide +kernel

/-- P has been reaped: `create` names P; `thread` names S. -/
theorem createEndpointStaleReference :
    EndpointRefused (reaped []) 65538 65537 4 .staleReference ∧
      EndpointRefused (reaped []) 65536 65539 4 .staleReference := by
  decide +kernel

/-- `create` with every right but CREATE; `thread` with OBSERVE alone. -/
theorem createEndpointPermissionDenied :
    EndpointRefused (after [derive 65536 15 5]) 65541 65539 4 .permissionDenied ∧
      EndpointRefused (after [derive 65539 1 5]) 65536 65541 4 .permissionDenied := by
  decide +kernel

/-- For `create` and for `thread`: the target of a pending revocation and a
capability of its subtree; and the source of a pending move. With `unmoved` no
move is pending, and the call succeeds. -/
theorem createEndpointPending :
    EndpointRefused (revoking 65536 31) 65536 65539 4 .revocationPending ∧
      EndpointRefused (revoking 65536 31) 65541 65539 4 .revocationPending ∧
      EndpointRefused (revoking 65539 15) 65536 65539 4 .revocationPending ∧
      EndpointRefused (revoking 65539 15) 65536 65541 4 .revocationPending ∧
      EndpointRefused (moving 65536) 65541 65539 4 .transferPending ∧
      EndpointRefused (moving 65539) 65536 65541 4 .transferPending ∧
      ((unmoved [0, 3]).createEndpoint R 65536 65539 4 false).toOption.isSome = true := by
  decide +kernel

/-- `create` has CREATE and names the child P. -/
theorem createEndpointNotOwnProcess :
    EndpointRefused parent 65538 65539 4 .notOwnProcess := by
  decide +kernel

/-- The process P of the thread S is no longer alive and has not been reaped. -/
theorem createEndpointProcessNotAlive :
    EndpointRefused (dying parent) 65536 65539 4 .processNotAlive := by
  decide +kernel

/-- A slot that holds a usable capability, and one that holds the reservation of a
copy and of a move from P; and a slot that has retired. -/
theorem createEndpointTargetSlot :
    EndpointRefused parent 65536 65539 2 .slotOccupied ∧
      EndpointRefused (after [.reserve P 65536 1 .copy R 4]) 65536 65539 4 .slotOccupied ∧
      EndpointRefused (after [.reserve P 65536 1 .move R 4]) 65536 65539 4 .slotOccupied ∧
      EndpointRefused (retiredSlot parent) 65536 65539 6 .slotGenerationExhausted := by
  decide +kernel

/-- R uses the 2 endpoints of its limit, and the pool has a free slot. -/
theorem createEndpointQuotaExceeded :
    EndpointRefused endpointsUsed 65536 65539 6 .quotaExceeded := by
  decide +kernel

/-- R uses none of its 2 endpoints, and every slot of the pool has retired, or every
one but that of the reserved tail. -/
theorem createEndpointPoolExhausted :
    EndpointRefused (endpointPool parent RETIRED_POOL) 65536 65539 4 .poolExhausted ∧
      EndpointRefused (endpointPool parent TAIL_POOL) 65536 65539 4 .poolExhausted := by
  decide +kernel

/-! ## The errors of `create_notification` -/

/-- A slot not below `capability_slots`, 8: 8, $2^{16}$ and $2^{64} - 1$. -/
theorem createNotificationInvalidSlot :
    NotificationRefused parent 65536 8 .invalidSlot ∧
      NotificationRefused parent 65536 65536 .invalidSlot ∧
      NotificationRefused parent 65536 18446744073709551615 .invalidSlot := by
  decide +kernel

/-- A handle of a slot beyond the table, `8@1`; a handle of a slot that has never
been filled; a handle of an earlier generation of a slot that holds a capability
to a process again; and a capability to a thread. -/
theorem createNotificationHandles :
    NotificationRefused parent 65544 4 .invalidHandle ∧
      NotificationRefused parent 65541 4 .noCapability ∧
      NotificationRefused (refilled 65536 65536) 65541 4 .staleHandle ∧
      NotificationRefused parent 65537 4 .wrongType := by
  decide +kernel

/-- `create` names P, which has been reaped. -/
theorem createNotificationStaleReference :
    NotificationRefused (reaped []) 65538 4 .staleReference := by
  decide +kernel

/-- `create` with every right but CREATE. -/
theorem createNotificationPermissionDenied :
    NotificationRefused (after [derive 65536 15 5]) 65541 4 .permissionDenied := by
  decide +kernel

/-- `create` is the target of a pending revocation, or a capability of its subtree;
and the source of a pending move. -/
theorem createNotificationPending :
    NotificationRefused (revoking 65536 31) 65536 4 .revocationPending ∧
      NotificationRefused (revoking 65536 31) 65541 4 .revocationPending ∧
      NotificationRefused (moving 65536) 65541 4 .transferPending := by
  decide +kernel

/-- `create` has CREATE and names the child P. -/
theorem createNotificationNotOwnProcess :
    NotificationRefused parent 65538 4 .notOwnProcess := by
  decide +kernel

/-- A slot that holds a usable capability; and a slot that has retired. -/
theorem createNotificationTargetSlot :
    NotificationRefused parent 65536 2 .slotOccupied ∧
      NotificationRefused (retiredSlot parent) 65536 6 .slotGenerationExhausted := by
  decide +kernel

/-- R uses the 2 notifications of its limit, and the pool has a free slot. -/
theorem createNotificationQuotaExceeded :
    NotificationRefused notificationsUsed 65536 6 .quotaExceeded := by
  decide +kernel

/-- R uses none of its 2 notifications, and every slot of the pool has retired, or
every one but that of the reserved tail. -/
theorem createNotificationPoolExhausted :
    NotificationRefused (notificationPool parent RETIRED_POOL) 65536 4 .poolExhausted ∧
      NotificationRefused (notificationPool parent TAIL_POOL) 65536 4 .poolExhausted := by
  decide +kernel

/-! ## The order of the errors

Each part of the two theorems is a call that breaks the two rules that are named,
with the error that decides; each is proved on its own. -/

/-- **The order of `create_endpoint`.** In turn, the error that decides and the
other: for `create`, `InvalidSlot` and `InvalidHandle`, `NoCapability` and
`StaleHandle`, `StaleHandle` and `WrongType`, `WrongType` and `StaleReference`;
`StaleReference` of `create` and `InvalidHandle` of `thread`, at the same place;
for `thread`, `NoCapability` and `StaleHandle`, `StaleHandle` and `WrongType`,
`WrongType` and `StaleReference`; `StaleReference` of `thread` and
`PermissionDenied` of `create`, `PermissionDenied` of `thread` and
`RevocationPending` of `create`, by their places; `RevocationPending` of `thread`
and `NotOwnProcess`; `NotOwnProcess` and `ProcessNotAlive`; `ProcessNotAlive` and
`SlotOccupied`; `SlotOccupied` and `QuotaExceeded`; `QuotaExceeded` and
`PoolExhausted`; `RevocationPending` and `TransferPending` of `create`;
`TransferPending` of `create` and `RevocationPending` of `thread`, at the same
place; `RevocationPending` and `TransferPending` of `thread`; `TransferPending` of
`thread` and `NotOwnProcess`; and `GenerationExhausted` and `QuotaExceeded`. -/
theorem createEndpointOrder :
    EndpointRefused parent 65544 65539 8 .invalidSlot ∧
      EndpointRefused (shut 65536) 65541 65539 4 .noCapability ∧
      EndpointRefused (refilled 65536 65537) 65541 65539 4 .staleHandle ∧
      EndpointRefused (reaped []) 65539 65537 4 .wrongType ∧
      EndpointRefused (reaped []) 65538 65544 4 .staleReference ∧
      EndpointRefused (shut 65539) 65536 65541 4 .noCapability ∧
      EndpointRefused (refilled 65539 65536) 65536 65541 4 .staleHandle ∧
      EndpointRefused (reaped []) 65536 65538 4 .wrongType ∧
      EndpointRefused (reaped [derive 65536 15 5]) 65541 65539 4 .staleReference ∧
      EndpointRefused (after [copy 65536 5, derive 65539 1 6, revoke 65536])
        65541 65542 4 .permissionDenied ∧
      EndpointRefused (revoking 65539 15) 65538 65541 4 .revocationPending ∧
      EndpointRefused (dying parent) 65538 65539 4 .notOwnProcess ∧
      EndpointRefused (dying parent) 65536 65539 2 .processNotAlive ∧
      EndpointRefused endpointsUsed 65536 65539 2 .slotOccupied ∧
      EndpointRefused (endpointPool endpointsUsed RETIRED_POOL) 65536 65539 6 .quotaExceeded ∧
      EndpointRefused (after [copy 65536 5, MOVE, revoke 65536]) 65541 65539 4 .revocationPending ∧
      EndpointRefused (after [copy 65536 5, MOVE, copy 65539 6, revoke 65539])
        65541 65542 4 .transferPending ∧
      EndpointRefused (after [copy 65539 5, MOVE, revoke 65539]) 65536 65541 4 .revocationPending ∧
      EndpointRefused (moving 65539) 65538 65541 4 .transferPending ∧
      EndpointRefused (retiredSlot endpointsUsed) 65536 65539 6 .slotGenerationExhausted := by
  repeat' apply And.intro
  all_goals decide +kernel

/-- **The order of `create_notification`.** In turn, the error that decides and the
other: `InvalidSlot` and `InvalidHandle`; `NoCapability`, `StaleHandle`,
`WrongType`, `StaleReference`, `PermissionDenied`, `RevocationPending`,
`NotOwnProcess`, `SlotOccupied`, `QuotaExceeded` and `PoolExhausted`, each with
the next; `RevocationPending` and `TransferPending`; `TransferPending` and
`NotOwnProcess`; and `GenerationExhausted` and `QuotaExceeded`. -/
theorem createNotificationOrder :
    NotificationRefused parent 65544 8 .invalidSlot ∧
      NotificationRefused (shut 65536) 65541 4 .noCapability ∧
      NotificationRefused (refilled 65536 65537) 65541 4 .staleHandle ∧
      NotificationRefused (reaped []) 65539 4 .wrongType ∧
      NotificationRefused (reaped [derive 65538 15 5]) 65541 4 .staleReference ∧
      NotificationRefused (revoking 65536 15) 65541 4 .permissionDenied ∧
      NotificationRefused (revoking 65538 31) 65541 4 .revocationPending ∧
      NotificationRefused parent 65538 2 .notOwnProcess ∧
      NotificationRefused notificationsUsed 65536 2 .slotOccupied ∧
      NotificationRefused (notificationPool notificationsUsed RETIRED_POOL) 65536 6 .quotaExceeded ∧
      NotificationRefused (after [copy 65536 5, MOVE, revoke 65536]) 65541 4 .revocationPending ∧
      NotificationRefused (moving 65538) 65541 4 .transferPending ∧
      NotificationRefused (retiredSlot notificationsUsed) 65536 6 .slotGenerationExhausted := by
  repeat' apply And.intro
  all_goals decide +kernel

end Krepi.Spec.Creation.Witnesses
