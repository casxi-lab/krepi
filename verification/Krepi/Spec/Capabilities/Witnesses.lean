module

public import Krepi.Spec.Capabilities.Composed

/-!
# Capabilities: witnesses

Theorems that witness that the specification of the `capabilities` component
is not vacuous: for each of the twelve functions of the entry table of its
contract (`docs/domains/objects-capabilities/capabilities/contract.md`,
`Entry points`), one input on which it succeeds, with the values that it
gives, and `gone` of `abort`; and for each error that the contract gives a
function, one input on which it fails with that error. Every expected value
is a literal worked out from the contract, never computed by the
specification; a refused call gives its error and no state.

For each pair of consecutive checks of `lookup` whose errors differ, and for
the consecutive errors of `derive` in the order of `Errors`, one more witness
gives an input that breaks both and states the error of the earlier;
`SlotOccupied` and `GenerationExhausted` cannot hold together, since a filled
slot is not retired. `revoke` has two more forms of success: the target
without children, which completes at once, and the pending transition. The
two variants of the specification that reject every input or accept every
input are refuted by `notAlwaysRejecting` and `notAlwaysSucceeding`. Each
witness is proved by `decide +kernel`, with a local instance that decides the
equality of `Except` values.

The inputs are the states of the composed witnesses
(`Krepi.Spec.Capabilities.ComposedWitnesses`), the table of a record with
`processes=3 threads=3 endpoints=1 capability_slots=8` and its reserves, the
root in process slot 2, A and B in slots 0 and 1 and E, the endpoint of the
root, in slot 0 of the endpoint pool: `S4` before any capability; `S5` with
A[0] holding E with all rights; `S6` with A[1] derived from it with SEND and
GRANT and the badge 7; `S7` with a move of A[1] reserved into B[0] with
SEND; `S8` after its commit; and `S9` with the revocation of A[0] pending.
Other inputs change one of them: `STALE`, `S6` after the release of E in a
step of the destruction of its owner; `RETIRED`, `S6` with A[2] and B[0]
retired; `DEEP`, `S6` with a path of sixteen references to A[0] in A[1], an
input that no sequence of entries makes but that the entries take;
`MARKED`, A[1] derived with all rights below A[0], whose revocation is
pending; `MOVING`, A[0] the source of a move into B[0]; and `MARKED_MOVE`,
`S7` with the revocation of A[0] pending. Handles are written `<slot>@<g>`
in the docstrings.
-/

@[expose] public section

namespace Krepi.Spec.Capabilities.Witnesses

open Krepi.Spec.Capabilities
open Krepi.Spec.Capabilities.ComposedWitnesses (CAPS A B E A0 A1 B0 H0 H1 s4 s5 s6 s7 s8 s9 after)
open Krepi.Spec.Objects (ObjectRef)

/-- Equality of two `Except` values, decided by their constructors and
payloads; Lean core has no such instance. -/
local instance instDecidableEqExcept {ε α : Type} [DecidableEq ε] [DecidableEq α] :
    DecidableEq (Except ε α)
  | .ok a, .ok b => if h : a = b then isTrue (h ▸ rfl) else isFalse fun e => h (Except.ok.inj e)
  | .error a, .error b =>
    if h : a = b then isTrue (h ▸ rfl) else isFalse fun e => h (Except.error.inj e)
  | .ok _, .error _ => isFalse nofun
  | .error _, .ok _ => isFalse nofun

/-! ## Inputs -/

/-- Whether a call succeeds with a value that satisfies `p`. -/
def okWith (r : Except CapabilityError α) (p : α → Bool) : Bool :=
  match r with
  | .ok v => p v
  | .error _ => false

/-- A call that succeeds with a value that satisfies a predicate succeeds. -/
private theorem exists_of_okWith {r : Except CapabilityError α} {p : α → Bool} (h : okWith r p = true) :
    ∃ v, r = .ok v := by
  cases r with
  | ok v => exact ⟨v, rfl⟩
  | error e => simp [okWith] at h

/-- The state that a write entry leaves, or the default state when it fails. -/
def st (r : Except CapabilityError (State × α)) : State :=
  match r with
  | .ok (s, _) => s
  | .error _ => default

/-- The state, generation, rights, badge and mark of slot `i` of the table of
process slot `p`. -/
def fieldsAt (s : State) (p i : Nat) :
    Option (EntryState × UInt64 × UInt8 × UInt64 × RevocationMark) :=
  (s.entry? p i).map fun e => (e.state, e.generation, e.rights, e.badge, e.revocation)

/-- The ends of the chain of children of slot `i` of the table of `p`. -/
def childrenAt (s : State) (p i : Nat) : Option (EntryRef × EntryRef) :=
  (s.entry? p i).map fun e => (e.firstChild, e.lastChild)

/-- The `moving` of slot `i` of the table of `p`. -/
def movingAt (s : State) (p i : Nat) : Option EntryRef := (s.entry? p i).map (·.moving)

/-- The count of capabilities of E. -/
def countE (s : State) : Nat := s.countAt .endpoint 0

/-- The ordinary usage of capability slots of the record of process slot `i`. -/
def usageAt (s : State) (i : Nat) : Option UInt64 :=
  (s.record? i).map fun r => (r.get .capabilitySlots).ordinary

/-- The states of the composed witnesses. -/
def S4 : State := s4.state
@[inherit_doc S4] def S5 : State := s5.state
@[inherit_doc S4] def S6 : State := s6.state
@[inherit_doc S4] def S7 : State := s7.state
@[inherit_doc S4] def S8 : State := s8.state
@[inherit_doc S4] def S9 : State := s9.state

/-- `S6` after the release of E in a step of the destruction of its owner. -/
def STALE : State := (after s6 (.kernel (.releaseObject E .endpoint .ordinary none false))).state

/-- The generation $2^{48} - 1$. -/
def GMAX : UInt64 := 281474976710655

/-- `S6` with A[2] and B[0] retired. -/
def RETIRED : State :=
  (S6.setEntry 0 2 (.cleared .retired GMAX 1)).setEntry 1 0 (.cleared .retired GMAX 1)

/-- `S6` with sixteen references to A[0] as the path of A[1]. -/
def DEEP : State := S6.update A1 fun e => { e with path := List.replicate 16 A0 }

/-- `DEEP` with A[2] retired. -/
def DEEP_RETIRED : State := DEEP.setEntry 0 2 (.cleared .retired GMAX 1)

/-- A[1] derived from A[0] of `S5` with all rights, and the revocation of A[0]
pending. -/
def MARKED : State := st ((st (S5.derive A H0 15 1 0)).revoke A H0)

/-- A[0] of `S5` the source of a move into B[0]. -/
def MOVING : State := st (S5.reserve A H0 1 .move B 0)

/-- `S7` with the revocation of A[0] pending. -/
def MARKED_MOVE : State := st (S7.revoke A H0)

/-- The handles `8@1`, beyond the table; `2@1`, of an empty slot; `0@2`, of
another generation; and `2@5`, of an empty slot at another generation. -/
def OUT : UInt64 := 65544
@[inherit_doc OUT] def EMPTY : UInt64 := 65538
@[inherit_doc OUT] def OLD : UInt64 := 131072
@[inherit_doc OUT] def EMPTY_OLD : UInt64 := 327682

/-- A reference of no pool of the table, and a stale reference of E. -/
def FOREIGN : ObjectRef := ⟨9, 0, 1⟩
@[inherit_doc FOREIGN] def STALE_E : ObjectRef := ⟨3, 0, 2⟩

/-! ## Successes -/

/-- `Tables::new` of `CAPS` with 24 entries: three tables of eight entries,
each empty at generation 1 with the epoch 0. -/
theorem newOk :
    Tables.new CAPS 24 = .ok (List.replicate 3 (List.replicate 8
      ⟨.empty, 1, 0, .process, 0, .clear, ⟨0, 0, 0⟩, 0, ⟨0, 0, 0, 0⟩, [], ⟨0, 0, 0, 0⟩,
        ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩)) := by
  decide +kernel

/-- `lookup` of `1@1` by A for an endpoint with SEND: the entry A[1], E and the
badge 7. -/
theorem lookupOk : S6.lookup A H1 .endpoint 1 = .ok ⟨A1, E, 7⟩ := by
  decide +kernel

/-- `derive` of `0@1` by A into A[1] with SEND and GRANT and the badge 7:
`1@1`, the only child of A[0], the count of E 2 and A's usage 2. -/
theorem deriveOk :
    okWith (S5.derive A H0 5 1 7) (fun (s, h) =>
      h == 65537 && fieldsAt s 0 1 == some (.usable, 1, 5, 7, .clear) &&
        childrenAt s 0 0 == some (A1, A1) && countE s == 2 && usageAt s 0 == some 2) = true := by
  decide +kernel

/-- `copy` of `1@1` by A into A[2]: `2@1` with SEND and GRANT and the badge 7,
the only child of A[1], and the count of E 3. -/
theorem copyOk :
    okWith (S6.copy A H1 2) (fun (s, h) =>
      h == 65538 && fieldsAt s 0 2 == some (.usable, 1, 5, 7, .clear) &&
        childrenAt s 0 1 == some (⟨0, 1, 2, 1⟩, ⟨0, 1, 2, 1⟩) && countE s == 3) = true := by
  decide +kernel

/-- `close` of `1@1` by A: A[1] empty at generation 2, A[0] without children,
the count of E 1 and A's usage 1. -/
theorem closeOk :
    okWith (S6.close A H1) (fun s =>
      fieldsAt s 0 1 == some (.empty, 2, 0, 0, .clear) && childrenAt s 0 0 == some (.none, .none) &&
        countE s == 1 && usageAt s 0 == some 1) = true := by
  decide +kernel

/-- `revoke` of `0@1` by A with its revocation pending: one step removes B[0],
its only descendant, clears the mark and reports completion; the count of E
1 and B's usage 0. -/
theorem revokeOk :
    okWith (S9.revoke A H0) (fun (s, v) =>
      v == .complete && fieldsAt s 0 0 == some (.usable, 1, 15, 0, .clear) &&
        fieldsAt s 1 0 == some (.empty, 2, 0, 0, .clear) && countE s == 1 &&
        usageAt s 1 == some 0) = true := by
  decide +kernel

/-- `install` of E with all rights into A[0]: `0@1`, the count of E 1 and A's
usage 1. -/
theorem installOk :
    okWith (S4.install A 0 .endpoint E 15 0) (fun (s, h) =>
      h == 65536 && fieldsAt s 0 0 == some (.usable, 1, 15, 0, .clear) && countE s == 1 &&
        usageAt s 0 == some 1) = true := by
  decide +kernel

/-- `reserve` of a move of `1@1` of A into B[0] with SEND: the reservation
B[0] at generation 1, reserved for a move with the badge 7, recorded in the
`moving` of A[1]; the count of E 3 and B's usage 1. -/
theorem reserveOk :
    okWith (S6.reserve A H1 1 .move B 0) (fun (s, r) =>
      r == B0 && fieldsAt s 1 0 == some (.reservedMove, 1, 1, 7, .clear) &&
        movingAt s 0 1 == some B0 && countE s == 3 && usageAt s 1 == some 1) = true := by
  decide +kernel

/-- `commit` of the move into B[0]: B's `0@1`, usable in the place of A[1],
which is empty at generation 2; the count of E 2 and A's usage 1. -/
theorem commitOk :
    okWith (S7.commit B0) (fun (s, h) =>
      h == 65536 && fieldsAt s 1 0 == some (.usable, 1, 1, 7, .clear) &&
        fieldsAt s 0 1 == some (.empty, 2, 0, 0, .clear) && childrenAt s 0 0 == some (B0, B0) &&
        countE s == 2 && usageAt s 0 == some 1) = true := by
  decide +kernel

/-- `abort` of the move into B[0]: `aborted`, B[0] empty at generation 2, the
`moving` of A[1] none, the count of E 2 and B's usage 0. -/
theorem abortOk :
    okWith (S7.abort B0) (fun (s, v) =>
      v == .aborted && fieldsAt s 1 0 == some (.empty, 2, 0, 0, .clear) &&
        movingAt s 0 1 == some ⟨0, 0, 0, 0⟩ && countE s == 2 && usageAt s 1 == some 0) = true := by
  decide +kernel

/-- `abort` of the reservation after its commit: `gone`, and no change. -/
theorem abortGone : S8.abort B0 = .ok (S8, .gone) := by
  decide +kernel

/-- A step of the teardown of A's table from 0: A[0] deleted, B[0] kept, the
next progress 4, the count of E 1 and A's usage 0. -/
theorem teardownStepOk :
    okWith (S8.teardownStep A 0) (fun (s, r) =>
      r == .next 4 && fieldsAt s 0 0 == some (.empty, 2, 0, 0, .clear) &&
        fieldsAt s 1 0 == some (.usable, 1, 1, 7, .clear) && countE s == 1 &&
        usageAt s 0 == some 0) = true := by
  decide +kernel

/-- `count` of E with A[0] and A[1]: 2. -/
theorem countOk : S6.count E = .ok 2 := by
  decide +kernel

/-! ## Rejections -/

/-- `Tables::new` of 23 entries for three tables of eight. -/
theorem newInvalidConfiguration : Tables.new CAPS 23 = .error .invalidConfiguration := by
  decide +kernel

/-- `lookup` of `8@1`. -/
theorem lookupInvalidHandle : S6.lookup A OUT .endpoint 1 = .error .invalidHandle := by
  decide +kernel

/-- `lookup` of `2@1`, an empty slot. -/
theorem lookupNoCapability : S6.lookup A EMPTY .endpoint 1 = .error .noCapability := by
  decide +kernel

/-- `lookup` of `0@2`. -/
theorem lookupStaleHandle : S6.lookup A OLD .endpoint 1 = .error .staleHandle := by
  decide +kernel

/-- `lookup` of `0@1` for a thread. -/
theorem lookupWrongType : S6.lookup A H0 .thread 1 = .error .wrongType := by
  decide +kernel

/-- `lookup` of `0@1` once E is released. -/
theorem lookupStaleReference : STALE.lookup A H0 .endpoint 1 = .error .staleReference := by
  decide +kernel

/-- `lookup` of `1@1` with RECEIVE, which it lacks. -/
theorem lookupPermissionDenied : S6.lookup A H1 .endpoint 2 = .error .permissionDenied := by
  decide +kernel

/-- `lookup` by B of `0@1`, whose ancestor A[0] is marked. -/
theorem lookupRevocationPending : S9.lookup B H0 .endpoint 1 = .error .revocationPending := by
  decide +kernel

/-- `lookup` of `1@1`, the source of a pending move. -/
theorem lookupTransferPending : S7.lookup A H1 .endpoint 1 = .error .transferPending := by
  decide +kernel

/-- `derive` with the mask 0. -/
theorem deriveInvalidRights : S6.derive A H0 0 2 0 = .error .invalidRights := by
  decide +kernel

/-- `derive` into slot 8. -/
theorem deriveInvalidSlot : S6.derive A H0 1 8 0 = .error .invalidSlot := by
  decide +kernel

/-- `derive` from `8@1`. -/
theorem deriveInvalidHandle : S6.derive A OUT 1 2 0 = .error .invalidHandle := by
  decide +kernel

/-- `derive` from `2@1`. -/
theorem deriveNoCapability : S6.derive A EMPTY 1 3 0 = .error .noCapability := by
  decide +kernel

/-- `derive` from `0@2`. -/
theorem deriveStaleHandle : S6.derive A OLD 1 2 0 = .error .staleHandle := by
  decide +kernel

/-- `derive` from `0@1` once E is released. -/
theorem deriveStaleReference : STALE.derive A H0 1 2 0 = .error .staleReference := by
  decide +kernel

/-- `derive` of RECEIVE from `1@1`, which holds SEND and GRANT. -/
theorem derivePermissionDenied : S6.derive A H1 2 2 0 = .error .permissionDenied := by
  decide +kernel

/-- `derive` from the marked A[0]. -/
theorem deriveRevocationPending : S9.derive A H0 1 2 0 = .error .revocationPending := by
  decide +kernel

/-- `derive` from the source of a pending move. -/
theorem deriveTransferPending : S7.derive A H1 1 2 0 = .error .transferPending := by
  decide +kernel

/-- `derive` with the badge 9 from `1@1`, which has the badge 7. -/
theorem deriveInvalidBadge : S6.derive A H1 1 2 9 = .error .invalidBadge := by
  decide +kernel

/-- `derive` into the filled A[1]. -/
theorem deriveSlotOccupied : S6.derive A H0 1 1 0 = .error .slotOccupied := by
  decide +kernel

/-- `derive` into the retired A[2]. -/
theorem deriveGenerationExhausted : RETIRED.derive A H0 1 2 0 = .error .generationExhausted := by
  decide +kernel

/-- `derive` from A[1] with sixteen live ancestors. -/
theorem deriveDepthExceeded : DEEP.derive A H1 1 2 0 = .error .depthExceeded := by
  decide +kernel

/-- `copy` into slot 8. -/
theorem copyInvalidSlot : S6.copy A H0 8 = .error .invalidSlot := by
  decide +kernel

/-- `copy` from `8@1`. -/
theorem copyInvalidHandle : S6.copy A OUT 2 = .error .invalidHandle := by
  decide +kernel

/-- `copy` from `2@1`. -/
theorem copyNoCapability : S6.copy A EMPTY 3 = .error .noCapability := by
  decide +kernel

/-- `copy` from `0@2`. -/
theorem copyStaleHandle : S6.copy A OLD 2 = .error .staleHandle := by
  decide +kernel

/-- `copy` from `0@1` once E is released. -/
theorem copyStaleReference : STALE.copy A H0 2 = .error .staleReference := by
  decide +kernel

/-- `copy` by B from its `0@1`, which holds SEND alone. -/
theorem copyPermissionDenied : S8.copy B H0 1 = .error .permissionDenied := by
  decide +kernel

/-- `copy` from the marked A[0]. -/
theorem copyRevocationPending : S9.copy A H0 2 = .error .revocationPending := by
  decide +kernel

/-- `copy` from the source of a pending move. -/
theorem copyTransferPending : S7.copy A H1 2 = .error .transferPending := by
  decide +kernel

/-- `copy` into the filled A[1]. -/
theorem copySlotOccupied : S6.copy A H0 1 = .error .slotOccupied := by
  decide +kernel

/-- `copy` into the retired A[2]. -/
theorem copyGenerationExhausted : RETIRED.copy A H0 2 = .error .generationExhausted := by
  decide +kernel

/-- `copy` from A[1] with sixteen live ancestors. -/
theorem copyDepthExceeded : DEEP.copy A H1 2 = .error .depthExceeded := by
  decide +kernel

/-- `close` of `8@1`. -/
theorem closeInvalidHandle : S6.close A OUT = .error .invalidHandle := by
  decide +kernel

/-- `close` of `2@1`. -/
theorem closeNoCapability : S6.close A EMPTY = .error .noCapability := by
  decide +kernel

/-- `close` of `0@2`. -/
theorem closeStaleHandle : S6.close A OLD = .error .staleHandle := by
  decide +kernel

/-- `close` of the marked A[0]. -/
theorem closeRevocationPending : S9.close A H0 = .error .revocationPending := by
  decide +kernel

/-- `close` of the source of a pending move. -/
theorem closeTransferPending : S7.close A H1 = .error .transferPending := by
  decide +kernel

/-- `revoke` of `8@1`. -/
theorem revokeInvalidHandle : S6.revoke A OUT = .error .invalidHandle := by
  decide +kernel

/-- `revoke` of `2@1`. -/
theorem revokeNoCapability : S6.revoke A EMPTY = .error .noCapability := by
  decide +kernel

/-- `revoke` of `0@2`. -/
theorem revokeStaleHandle : S6.revoke A OLD = .error .staleHandle := by
  decide +kernel

/-- `revoke` of `1@1`, which lacks REVOKE. -/
theorem revokePermissionDenied : S6.revoke A H1 = .error .permissionDenied := by
  decide +kernel

/-- `revoke` of A[1], whose ancestor A[0] is marked. -/
theorem revokeRevocationPending : MARKED.revoke A H1 = .error .revocationPending := by
  decide +kernel

/-- `revoke` of A[0], the source of a pending move. -/
theorem revokeTransferPending : MOVING.revoke A H0 = .error .transferPending := by
  decide +kernel

/-- `install` with the mask 16, a bit that an endpoint does not define. -/
theorem installInvalidRights : S4.install A 0 .endpoint E 16 0 = .error .invalidRights := by
  decide +kernel

/-- `install` into slot 8. -/
theorem installInvalidSlot : S4.install A 8 .endpoint E 15 0 = .error .invalidSlot := by
  decide +kernel

/-- `install` of a reference of no pool of the table. -/
theorem installWrongPool : S4.install A 0 .endpoint FOREIGN 15 0 = .error .wrongPool := by
  decide +kernel

/-- `install` of E at generation 2. -/
theorem installStaleReference : S4.install A 0 .endpoint STALE_E 15 0 = .error .staleReference := by
  decide +kernel

/-- `install` of an endpoint with the record 5. -/
theorem installInvalidBadge : S4.install A 0 .endpoint E 15 5 = .error .invalidBadge := by
  decide +kernel

/-- `install` into the filled A[0]. -/
theorem installSlotOccupied : S5.install A 0 .endpoint E 15 0 = .error .slotOccupied := by
  decide +kernel

/-- `install` into the retired A[2]. -/
theorem installGenerationExhausted :
    RETIRED.install A 2 .endpoint E 15 0 = .error .generationExhausted := by
  decide +kernel

/-- `reserve` with the mask 0. -/
theorem reserveInvalidRights : S6.reserve A H0 0 .copy B 0 = .error .invalidRights := by
  decide +kernel

/-- `reserve` into slot 8. -/
theorem reserveInvalidSlot : S6.reserve A H0 1 .copy B 8 = .error .invalidSlot := by
  decide +kernel

/-- `reserve` from `8@1`. -/
theorem reserveInvalidHandle : S6.reserve A OUT 1 .copy B 0 = .error .invalidHandle := by
  decide +kernel

/-- `reserve` from `2@1`. -/
theorem reserveNoCapability : S6.reserve A EMPTY 1 .copy B 0 = .error .noCapability := by
  decide +kernel

/-- `reserve` from `0@2`. -/
theorem reserveStaleHandle : S6.reserve A OLD 1 .copy B 0 = .error .staleHandle := by
  decide +kernel

/-- `reserve` from `0@1` once E is released. -/
theorem reserveStaleReference : STALE.reserve A H0 1 .copy B 0 = .error .staleReference := by
  decide +kernel

/-- `reserve` of RECEIVE from `1@1`. -/
theorem reservePermissionDenied : S6.reserve A H1 2 .copy B 0 = .error .permissionDenied := by
  decide +kernel

/-- `reserve` from the marked A[0]. -/
theorem reserveRevocationPending : S9.reserve A H0 1 .copy B 1 = .error .revocationPending := by
  decide +kernel

/-- `reserve` from the source of a pending move. -/
theorem reserveTransferPending : S7.reserve A H1 1 .copy B 1 = .error .transferPending := by
  decide +kernel

/-- `reserve` into the reserved B[0]. -/
theorem reserveSlotOccupied : S7.reserve A H0 1 .copy B 0 = .error .slotOccupied := by
  decide +kernel

/-- `reserve` into the retired B[0]. -/
theorem reserveGenerationExhausted :
    RETIRED.reserve A H0 1 .copy B 0 = .error .generationExhausted := by
  decide +kernel

/-- `reserve` from A[1] with sixteen live ancestors. -/
theorem reserveDepthExceeded : DEEP.reserve A H1 1 .copy B 0 = .error .depthExceeded := by
  decide +kernel

/-- `commit` of the reservation after its commit. -/
theorem commitTransferGone : S8.commit B0 = .error .transferGone := by
  decide +kernel

/-- `commit` of the reservation once the revocation of A[0] is pending. -/
theorem commitRevocationPending : MARKED_MOVE.commit B0 = .error .revocationPending := by
  decide +kernel

/-- A step of a teardown from the progress 8. -/
theorem teardownStepInvalidSlot : S6.teardownStep A 8 = .error .invalidSlot := by
  decide +kernel

/-- `count` of a reference of no pool of the table. -/
theorem countWrongPool : S6.count FOREIGN = .error .wrongPool := by
  decide +kernel

/-- `count` of E at generation 2. -/
theorem countStaleReference : S6.count STALE_E = .error .staleReference := by
  decide +kernel

/-! ## The order of errors -/

/-- `lookup`, checks 1 and 2: `8@1`, beyond the table, where no capability
is, is `InvalidHandle`. -/
theorem lookupInvalidHandleBeforeNoCapability :
    S6.lookup A OUT .thread 1 = .error .invalidHandle := by
  decide +kernel

/-- `lookup`, checks 2 and 3: `2@5`, an empty slot at generation 1, is
`NoCapability`. -/
theorem lookupNoCapabilityBeforeStaleHandle :
    S6.lookup A EMPTY_OLD .endpoint 1 = .error .noCapability := by
  decide +kernel

/-- `lookup`, checks 3 and 4: `0@2` for a thread is `StaleHandle`. -/
theorem lookupStaleHandleBeforeWrongType : S6.lookup A OLD .thread 1 = .error .staleHandle := by
  decide +kernel

/-- `lookup`, checks 4 and 5: `0@1` for a thread once E is released is
`WrongType`. -/
theorem lookupWrongTypeBeforeStaleReference :
    STALE.lookup A H0 .thread 1 = .error .wrongType := by
  decide +kernel

/-- `lookup`, checks 5 and 6: `1@1` with RECEIVE once E is released is
`StaleReference`. -/
theorem lookupStaleReferenceBeforePermissionDenied :
    STALE.lookup A H1 .endpoint 2 = .error .staleReference := by
  decide +kernel

/-- `lookup`, checks 6 and 7: B's `0@1` with RECEIVE, below the marked A[0],
is `PermissionDenied`. -/
theorem lookupPermissionDeniedBeforeRevocationPending :
    S9.lookup B H0 .endpoint 2 = .error .permissionDenied := by
  decide +kernel

/-- `lookup`, checks 7 and 8: `1@1`, the source of a pending move below the
marked A[0], is `RevocationPending`. -/
theorem lookupRevocationPendingBeforeTransferPending :
    MARKED_MOVE.lookup A H1 .endpoint 1 = .error .revocationPending := by
  decide +kernel

/-- `derive` with the mask 0 into slot 8 is `InvalidRights`. -/
theorem deriveInvalidRightsBeforeInvalidSlot : S6.derive A H0 0 8 0 = .error .invalidRights := by
  decide +kernel

/-- `derive` from `8@1` into slot 8 is `InvalidSlot`. -/
theorem deriveInvalidSlotBeforeInvalidHandle : S6.derive A OUT 1 8 0 = .error .invalidSlot := by
  decide +kernel

/-- `derive` from `1@1`, the source of a pending move below the marked A[0],
is `RevocationPending`. -/
theorem deriveRevocationPendingBeforeTransferPending :
    MARKED_MOVE.derive A H1 1 2 0 = .error .revocationPending := by
  decide +kernel

/-- `derive` with the badge 9 from `1@1`, the source of a pending move with
the badge 7, is `TransferPending`. -/
theorem deriveTransferPendingBeforeInvalidBadge :
    S7.derive A H1 1 2 9 = .error .transferPending := by
  decide +kernel

/-- `derive` with the badge 9 from `1@1` into the filled A[0] is
`InvalidBadge`. -/
theorem deriveInvalidBadgeBeforeSlotOccupied : S6.derive A H1 1 0 9 = .error .invalidBadge := by
  decide +kernel

/-- `derive` from A[1] with sixteen live ancestors into the retired A[2] is
`GenerationExhausted`. -/
theorem deriveGenerationExhaustedBeforeDepthExceeded :
    DEEP_RETIRED.derive A H1 1 2 0 = .error .generationExhausted := by
  decide +kernel

/-! ## The other forms of success of `revoke` -/

/-- `revoke` of `0@1` of A without children completes at once, without a
write. -/
theorem revokeNoChildrenOk : S5.revoke A H0 = .ok (S5, .complete) := by
  decide +kernel

/-- `revoke` of `0@1` of A with a child: the pending transition marks A[0]
and gives `Again`, and B[0] stays. -/
theorem revokePendingOk :
    okWith (S8.revoke A H0) (fun (s, v) =>
      v == .again && fieldsAt s 0 0 == some (.usable, 1, 15, 0, .removing) &&
        fieldsAt s 1 0 == some (.usable, 1, 1, 7, .clear) && countE s == 2) = true := by
  decide +kernel

/-! ## The two variants -/

/-- **The variant that rejects every input is refuted.** Each function
succeeds on an input, by the success witnesses above. -/
theorem notAlwaysRejecting :
    (∃ c n t, Tables.new c n = .ok t) ∧
    (∃ s : State, ∃ a h k r f, s.lookup a h k r = .ok f) ∧
    (∃ s : State, ∃ a h r sl b v, s.derive a h r sl b = .ok v) ∧
    (∃ s : State, ∃ a h sl v, s.copy a h sl = .ok v) ∧
    (∃ s : State, ∃ a h v, s.close a h = .ok v) ∧
    (∃ s : State, ∃ a h v, s.revoke a h = .ok v) ∧
    (∃ s : State, ∃ p sl k r rt rc v, s.install p sl k r rt rc = .ok v) ∧
    (∃ s : State, ∃ a h rt m b sl v, s.reserve a h rt m b sl = .ok v) ∧
    (∃ s : State, ∃ r v, s.commit r = .ok v) ∧
    (∃ s : State, ∃ r v, s.abort r = .ok v) ∧
    (∃ s : State, ∃ p n v, s.teardownStep p n = .ok v) ∧
    (∃ s : State, ∃ r n, s.count r = .ok n) :=
  ⟨⟨_, _, _, newOk⟩, ⟨_, _, _, _, _, _, lookupOk⟩, ⟨_, _, _, _, _, _, exists_of_okWith deriveOk⟩,
    ⟨_, _, _, _, exists_of_okWith copyOk⟩,
    ⟨_, _, _, exists_of_okWith closeOk⟩,
    ⟨_, _, _, exists_of_okWith revokeOk⟩, ⟨_, _, _, _, _, _, _, exists_of_okWith installOk⟩,
    ⟨_, _, _, _, _, _, _, exists_of_okWith reserveOk⟩, ⟨_, _, exists_of_okWith commitOk⟩,
    ⟨_, _, exists_of_okWith abortOk⟩, ⟨_, _, _, exists_of_okWith teardownStepOk⟩,
    ⟨_, _, _, countOk⟩⟩

/-- **The variant that accepts every input is refuted.** Each function fails
on an input, by the rejection witnesses above; `abort` has no error, and its
`gone` changes nothing. -/
theorem notAlwaysSucceeding :
    (∃ c n e, Tables.new c n = .error e) ∧
    (∃ s : State, ∃ a h k r e, s.lookup a h k r = .error e) ∧
    (∃ s : State, ∃ a h r sl b e, s.derive a h r sl b = .error e) ∧
    (∃ s : State, ∃ a h sl e, s.copy a h sl = .error e) ∧
    (∃ s : State, ∃ a h e, s.close a h = .error e) ∧
    (∃ s : State, ∃ a h e, s.revoke a h = .error e) ∧
    (∃ s : State, ∃ p sl k r rt rc e, s.install p sl k r rt rc = .error e) ∧
    (∃ s : State, ∃ a h rt m b sl e, s.reserve a h rt m b sl = .error e) ∧
    (∃ s : State, ∃ r e, s.commit r = .error e) ∧
    (∃ s : State, ∃ r, s.abort r = .ok (s, .gone)) ∧
    (∃ s : State, ∃ p n e, s.teardownStep p n = .error e) ∧
    (∃ s : State, ∃ r e, s.count r = .error e) :=
  ⟨⟨_, _, _, newInvalidConfiguration⟩, ⟨_, _, _, _, _, _, lookupInvalidHandle⟩,
    ⟨_, _, _, _, _, _, _, deriveInvalidRights⟩, ⟨_, _, _, _, _, copyInvalidSlot⟩,
    ⟨_, _, _, _, closeInvalidHandle⟩, ⟨_, _, _, _, revokeInvalidHandle⟩,
    ⟨_, _, _, _, _, _, _, _, installInvalidRights⟩, ⟨_, _, _, _, _, _, _, _, reserveInvalidRights⟩,
    ⟨_, _, _, commitTransferGone⟩, ⟨_, _, abortGone⟩, ⟨_, _, _, _, teardownStepInvalidSlot⟩,
    ⟨_, _, _, countWrongPool⟩⟩

end Krepi.Spec.Capabilities.Witnesses
