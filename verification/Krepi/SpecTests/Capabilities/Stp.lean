module

public import Krepi.SpecTests.Capabilities.Builder

/-!
# Capabilities: specification tests

The specification tests of the `capabilities` component: for each
requirement of `docs/domains/objects-capabilities/capabilities/requirements.md`,
CAPS-R01 to CAPS-R11, one input that the specification must accept, with the
result that it must give, and one that it must reject, with the error or the
outcome that it must give. Each test is a proposition on concrete tables and
cases, and a theorem below `Krepi.Proofs.Capabilities.Stp` proves it. Each
instantiates the criterion of its requirement, the sentence of the
requirement that begins "The criterion:", and its docstring quotes the words
of that sentence that it instantiates.

The expected results are literals written from the requirements and the
contract: handles, rights, badges, counts, states of slots and the errors of
`Errors`. None is computed by the specification. A case runs its steps on a
fixture of the builder: `F`, of `processes=3 threads=3 endpoints=1
notifications=1 capability_slots=8 reserved_processes=1 reserved_threads=1`,
or `F18`, the same with 18 capability slots for the deep chains; the root's
pair is in the reserved tails, and A and B, with their threads TA and TB, in
process and thread slots 0 and 1, at generation 1. The objects that a case
creates are owned by A: its endpoint E and its notification N, each in slot
0 of its pool. A refused call gives an error and no state, so the state
before it is the state after it, and a case whose step fails gives the error
of that step.

The criteria of CAPS-R07 and CAPS-R11 name interrupts and fault injection:
the specification reads no interrupt, every step of a revocation ending the
call with `Again`, so an interrupted revocation is the same sequence of calls
as one that is not; and the errors of the write phase that fault injection
gives are not modelled. Their tests instantiate the rest of the criterion.
-/

@[expose] public section

namespace Krepi.SpecTests.Capabilities

open Krepi.Spec.Objects Krepi.Spec.Capabilities

/-! ## Cases -/

/-- The record of the fixtures, with `n` capability slots. -/
def recordWith (n : UInt32) : Record := ⟨3, 3, 1, 1, 1, n, 1, 1, 1, 0, 0, 0⟩

/-- The fixture of the tests, with 8 capability slots. -/
def F : State := (fixture (recordWith 8)).getD default

/-- The fixture with 18 capability slots, for the chains of 16 and 8. -/
def F18 : State := (fixture (recordWith 18)).getD default

/-- The processes A and B and their threads TA and TB. -/
def A : ObjectRef := procRef 0
@[inherit_doc A] def B : ObjectRef := procRef 1
@[inherit_doc A] def TA : ObjectRef := ⟨2, 0, 1⟩
@[inherit_doc A] def TB : ObjectRef := ⟨2, 1, 1⟩

/-- The endpoint E and the notification N that A creates. -/
def E : ObjectRef := ⟨3, 0, 1⟩
@[inherit_doc E] def N : ObjectRef := ⟨4, 0, 1⟩

/-- The handle `<slot>@<generation>`. -/
def h (i g : Nat) : UInt64 := Handle.make i g

/-- The largest generation of a table slot. -/
def GMAX : Nat := TABLE_GENERATION_MAX

/-- A step of a case. -/
abbrev Step := State → Except CapabilityError State

/-- A write of the objects component as a step, `InvalidState` where it is
refused. -/
def write (f : State → Option State) : Step := fun s =>
  match f s with
  | some s' => .ok s'
  | none => .error (.object .invalidState)

/-- The creation of E or N by A. -/
def mk (k : SimpleKind) : Step := write fun s => (create s A k).map (·.1)

/-- `install(x, i, r, k, rt, rc)`. -/
def ins (x : ObjectRef) (i : Nat) (k : Kind) (r : ObjectRef) (rt : Nat) (rc : Nat := 0) : Step :=
  fun s => (s.install x (UInt64.ofNat i) k r (UInt64.ofNat rt) (UInt64.ofNat rc)).map (·.1)

/-- `derive(x, src, rt, i, b)`. -/
def der (x : ObjectRef) (src : UInt64) (rt i : Nat) (b : Nat := 0) : Step :=
  fun s => (s.derive x src (UInt64.ofNat rt) (UInt64.ofNat i) (UInt64.ofNat b)).map (·.1)

/-- `copy(x, src, i)`. -/
def cp (x : ObjectRef) (src : UInt64) (i : Nat) : Step :=
  fun s => (s.copy x src (UInt64.ofNat i)).map (·.1)

/-- `close(x, h)`. -/
def cl (x : ObjectRef) (hd : UInt64) : Step := fun s => s.close x hd

/-- One call of `revoke(x, h)`. -/
def rv (x : ObjectRef) (hd : UInt64) : Step := fun s => (s.revoke x hd).map (·.1)

/-- `reserve(x, src, rt, m, y, i)`. -/
def res (x : ObjectRef) (src : UInt64) (rt : Nat) (m : TransferMode) (y : ObjectRef) (i : Nat) :
    Step :=
  fun s => (s.reserve x src (UInt64.ofNat rt) m y (UInt64.ofNat i)).map (·.1)

/-- A send of a copy of `src` from `x` into slot `i` of `y` with `rt`. -/
def snd (x : ObjectRef) (src : UInt64) (rt : Nat) (y : ObjectRef) (i : Nat) : Step :=
  fun s => (send s x src (UInt64.ofNat rt) .copy y (UInt64.ofNat i)).map (·.1)

/-- A chain of `n` copies from slot `i` of the table of `x`. -/
def chn (x : ObjectRef) (i n : Nat) : Step := fun s => chain s x i n

/-- One step of the teardown of the table of `x` from the progress `n`. -/
def tds (x : ObjectRef) (n : Nat) : Step := fun s => (s.teardownStep x (UInt64.ofNat n)).map (·.1)

/-- The teardown of the table of `x`. -/
def tdn (x : ObjectRef) : Step := fun s => (teardownAll s x).map (·.1)

/-- The release of the object `r` by the objects component. -/
def rel (r : ObjectRef) : Step := write fun s => releaseObject s r

/-- The generation `g` of slot `i` of the table of `x`, as a test sets it. -/
def gen (x : ObjectRef) (i g : Nat) : Step := fun s => .ok (setGeneration s x i (UInt64.ofNat g))

/-- A new process and its thread of the kernel domain. -/
def newPair : Step := write fun s => (pair s .ordinary).map (·.1)

/-- A step whose error the case ignores, as a caller keeps its state when a
call is refused. -/
def tryStep (f : Step) : Step := fun s =>
  match f s with
  | .ok s' => .ok s'
  | .error _ => .ok s

/-- What `f` gives after the steps of a case on the fixture `s`, or the error
of the first step that fails. -/
def obs (s : State) (steps : List Step) (f : State → Except CapabilityError α) :
    Except CapabilityError α := do
  f (← steps.foldlM (fun s g => g s) s)

/-- The rights that `derive` from slot 0 of A with the mask `m` gives, from a
capability of the kind `k` to `r` with the rights `all`. -/
def derived (k : Kind) (r : ObjectRef) (all m : Nat) : Except CapabilityError Nat :=
  obs F [mk .endpoint, mk .notification, ins A 0 k r all] fun s => do
    let (s', _) ← s.derive A (h 0 1) (UInt64.ofNat m) 1 0
    pure (s'.view A 1).rights.toNat

/-! ## CAPS-R01: handles -/

/-- **CAPS-R01, accepted.** Criterion: "a slot reused at a new generation, a
slot retired at the largest generation and a process slot that a new
process occupies": handle 0@1 names A's capability; after its close the slot
takes the handle 0@2; a slot closed at $2^{48} - 1$ retires; and after the
teardown and release of A, the new process of its slot, at generation 2,
takes the handle 0@1 for its first capability.
Feature: `krepi.kernel.capabilities`. -/
def HandlesAccepted : Prop :=
  obs F [ins A 0 .thread TA 15] (fun s => (s.lookup A (h 0 1) .thread 1).map (·.object)) =
      .ok TA ∧
    obs F [ins A 0 .thread TA 15, cl A (h 0 1)]
        (fun s => (s.install A 0 .thread TA 15 0).map (·.2)) = .ok (h 0 2) ∧
    obs F [gen A 1 GMAX, ins A 1 .thread TA 15, cl A (h 1 GMAX)]
        (fun s => .ok (s.view A 1).state) = .ok .retired ∧
    obs F [ins A 0 .thread TA 15, cl A (h 0 1), tdn A, rel A, rel TA, newPair]
        (fun s => (s.install ⟨1, 0, 2⟩ 0 .thread ⟨2, 0, 2⟩ 15 0).map (·.2)) = .ok (h 0 1)

/-- **CAPS-R01, rejected.** Criterion: "a slot reused at a new generation, a
slot retired at the largest generation": after the reuse of slot 0 the stale
handle 0@1 gives `StaleHandle`, and so does the handle 0, which never names a
capability; the retired slot refuses a new capability with
`GenerationExhausted`; and A's handle names nothing in B's table.
Feature: `krepi.kernel.capabilities`. -/
def HandlesRejected : Prop :=
  obs F [ins A 0 .thread TA 15, cl A (h 0 1), ins A 0 .thread TA 15]
      (fun s => (s.lookup A (h 0 1) .thread 1).map (·.object)) = .error .staleHandle ∧
    obs F [ins A 0 .thread TA 15] (fun s => (s.lookup A 0 .thread 1).map (·.object)) =
      .error .staleHandle ∧
    obs F [gen A 1 GMAX, ins A 1 .thread TA 15, cl A (h 1 GMAX)]
        (fun s => (s.install A 1 .thread TA 15 0).map (·.2)) = .error .generationExhausted ∧
    obs F [ins A 0 .thread TA 15] (fun s => (s.lookup B (h 0 1) .thread 1).map (·.object)) =
      .error .noCapability

/-! ## CAPS-R02: rights -/

/-- **CAPS-R02, accepted.** Criterion: "for each kind and each rights mask, a
derivation from a capability with every right of its kind gives exactly the
requested rights": every mask of the bits of a process, a thread, an
endpoint and a notification, derived from a capability with all of them;
and a reply capability with REPLY looked up for a reply.
Feature: `krepi.kernel.capabilities`. -/
def RightsAccepted : Prop :=
  (∀ m < 31, derived .process B 31 (m + 1) = .ok (m + 1)) ∧
    (∀ m < 15, derived .thread TA 15 (m + 1) = .ok (m + 1)) ∧
    (∀ m < 15, derived .endpoint E 15 (m + 1) = .ok (m + 1)) ∧
    (∀ m < 15, derived .notification N 15 (m + 1) = .ok (m + 1)) ∧
    obs F [ins A 0 .reply TA 1 5] (fun s => (s.lookupFor A (h 0 1) .reply).map (·.badge)) =
      .ok 5

/-- **CAPS-R02, rejected.** Criterion: "or the stated error": the masks 0, 32
and $2^{64} - 1$ give `InvalidRights`, the creation right on a thread and
RECEIVE on a capability with SEND alone `PermissionDenied`; a reply
capability cannot be derived, since it lacks GRANT; an installation with a
right that the kind does not define gives `InvalidRights`; and a process
capability with OBSERVE alone does not authorize the forced kill.
Feature: `krepi.kernel.capabilities`. -/
def RightsRejected : Prop :=
  derived .thread TA 15 0 = .error .invalidRights ∧
    derived .thread TA 15 32 = .error .invalidRights ∧
    derived .thread TA 15 18446744073709551615 = .error .invalidRights ∧
    derived .thread TA 15 16 = .error .permissionDenied ∧
    derived .endpoint E 5 2 = .error .permissionDenied ∧
    obs F [ins A 0 .reply TA 1 5] (fun s => (s.derive A (h 0 1) 1 1 0).map (·.2)) =
      .error .permissionDenied ∧
    (F.install A 0 .thread TA 16 0).map (·.2) = .error .invalidRights ∧
    obs F [ins A 0 .process B 1] (fun s => (s.lookupFor A (h 0 1) .kill).map (·.badge)) =
      .error .permissionDenied

/-! ## CAPS-R03: lookup -/

/-- The case of the lookups: E in A[0] with all rights, and A[1] derived from
it with SEND and GRANT and the badge 7. -/
def LOOKUP : List Step := [mk .endpoint, ins A 0 .endpoint E 15, der A (h 0 1) 5 1 7]

/-- **CAPS-R03, accepted.** Criterion: "the frozen vectors hold": a lookup
whose checks all pass gives the entry of the capability, its object and its
badge, A[1] with E and the badge 7.
Feature: `krepi.kernel.capabilities`. -/
def LookupAccepted : Prop :=
  obs F LOOKUP (fun s => s.lookup A (h 1 1) .endpoint 1) = .ok ⟨⟨0, 1, 1, 1⟩, E, 7⟩

/-- **CAPS-R03, rejected.** Criterion: "for each pair of consecutive checks
with different errors, a handle that breaks both gives the error of the
earlier": an out-of-range handle with a wrong generation, `InvalidHandle`;
an empty slot with a wrong generation, `NoCapability`; a stale handle of the
wrong kind, `StaleHandle`; the wrong kind of a released object,
`WrongType`; a released object with a missing right, `StaleReference`; a
missing right under a pending revocation, `PermissionDenied`; and a pending
revocation of the source of a pending move, `RevocationPending`.
Feature: `krepi.kernel.capabilities`. -/
def LookupRejected : Prop :=
  obs F LOOKUP (fun s => s.lookup A (h 65535 GMAX) .endpoint 1) = .error .invalidHandle ∧
    obs F LOOKUP (fun s => s.lookup A (h 2 5) .endpoint 1) = .error .noCapability ∧
    obs F LOOKUP (fun s => s.lookup A (h 1 2) .thread 1) = .error .staleHandle ∧
    obs F (LOOKUP ++ [rel E]) (fun s => s.lookup A (h 1 1) .thread 1) = .error .wrongType ∧
    obs F (LOOKUP ++ [rel E]) (fun s => s.lookup A (h 1 1) .endpoint 2) =
      .error .staleReference ∧
    obs F (LOOKUP ++ [rv A (h 0 1)]) (fun s => s.lookup A (h 1 1) .endpoint 2) =
      .error .permissionDenied ∧
    obs F (LOOKUP ++ [res A (h 1 1) 1 .move B 0, rv A (h 0 1)])
        (fun s => s.lookup A (h 1 1) .endpoint 1) = .error .revocationPending

/-! ## CAPS-R04: attenuation and badges -/

/-- **CAPS-R04, accepted.** Criterion: "the frozen vectors hold": the badge 7
that a derivation sets on a send capability from E without a badge is kept
by a copy, with its rights SEND and GRANT, by a derivation with badge 0 and
by a transfer to B.
Feature: `krepi.kernel.capabilities`. -/
def AttenuationAccepted : Prop :=
  obs F (LOOKUP ++ [cp A (h 1 1) 2, der A (h 2 1) 1 3, snd A (h 1 1) 1 B 0])
      (fun s => do
        let f2 ← s.lookup A (h 2 1) .endpoint 1
        let f3 ← s.lookup A (h 3 1) .endpoint 1
        let fb ← s.lookup B (h 0 1) .endpoint 1
        pure ((s.view A 2).rights.toNat, f2.badge, f3.badge, fb.badge)) =
    .ok (5, 7, 7, 7)

/-- **CAPS-R04, rejected.** Criterion: "a property test finds no filled entry
with a right that an ancestor lacks": a derivation or a reservation with
RECEIVE from A[1], which lacks it, gives `PermissionDenied`; and a badge on
a capability that has one, or on a thread capability, gives
`InvalidBadge`.
Feature: `krepi.kernel.capabilities`. -/
def AttenuationRejected : Prop :=
  obs F LOOKUP (fun s => (s.derive A (h 1 1) 6 2 0).map (·.2)) = .error .permissionDenied ∧
    obs F LOOKUP (fun s => (s.reserve A (h 1 1) 2 .copy B 0).map (·.2)) =
      .error .permissionDenied ∧
    obs F LOOKUP (fun s => (s.derive A (h 1 1) 1 2 9).map (·.2)) = .error .invalidBadge ∧
    obs F [ins A 0 .thread TA 15] (fun s => (s.derive A (h 0 1) 1 1 9).map (·.2)) =
      .error .invalidBadge

/-! ## CAPS-R05: derivation depth -/

/-- The chain of 16 copies below A[0], in slots 1 to 16 of `F18`. -/
def CHAIN16 : List Step := [ins A 0 .thread TA 15, chn A 0 16]

/-- **CAPS-R05, accepted.** Criterion: "a chain of 16 derivations succeeds
... the chain extends again after the close of an ancestor in the middle":
A[16] has a path of 16 references, and after the close of A[8] a copy of
A[16] into A[17] succeeds.
Feature: `krepi.kernel.capabilities`. -/
def DepthAccepted : Prop :=
  obs F18 CHAIN16 (fun s => .ok (s.view A 16).path.length) = .ok 16 ∧
    obs F18 (CHAIN16 ++ [cl A (h 8 1)]) (fun s => (s.copy A (h 16 1) 17).map (·.2)) =
      .ok (h 17 1)

/-- **CAPS-R05, rejected.** Criterion: "one more fails": a copy, a derivation
or a reservation from A[16] gives `DepthExceeded`.
Feature: `krepi.kernel.capabilities`. -/
def DepthRejected : Prop :=
  obs F18 CHAIN16 (fun s => (s.copy A (h 16 1) 17).map (·.2)) = .error .depthExceeded ∧
    obs F18 CHAIN16 (fun s => (s.derive A (h 16 1) 1 17 0).map (·.2)) =
      .error .depthExceeded ∧
    obs F18 CHAIN16 (fun s => (s.reserve A (h 16 1) 1 .copy B 0).map (·.2)) =
      .error .depthExceeded

/-! ## CAPS-R06: close -/

/-- **CAPS-R06, accepted.** Criterion: "with the slot of a closed capability
free at once and its descendants still usable": after the close of A[0],
its slot takes the handle 0@2 and A[1] is looked up with SEND; and A[1]
closes after the release of E.
Feature: `krepi.kernel.capabilities`. -/
def CloseAccepted : Prop :=
  obs F (LOOKUP ++ [cl A (h 0 1)]) (fun s => do
      let (s', hd) ← s.install A 0 .endpoint E 1 0
      let f ← s'.lookup A (h 1 1) .endpoint 1
      pure (hd, f.object, f.badge)) = .ok (h 0 2, E, 7) ∧
    obs F (LOOKUP ++ [rel E, cl A (h 1 1)]) (fun s => .ok (s.view A 1).state) = .ok .empty

/-- **CAPS-R06, rejected.** Criterion: "the frozen vectors hold": the closed
handle gives `NoCapability`; and a capability whose object has been
released fails a lookup with `StaleReference` until it is closed.
Feature: `krepi.kernel.capabilities`. -/
def CloseRejected : Prop :=
  obs F (LOOKUP ++ [cl A (h 1 1)]) (fun s => s.close A (h 1 1)) = .error .noCapability ∧
    obs F (LOOKUP ++ [rel E]) (fun s => s.lookup A (h 1 1) .endpoint 1) =
      .error .staleReference

/-! ## CAPS-R07: revocation in two phases -/

/-- The chain of eight copies below A[0], in slots 1 to 8 of `F18`. -/
def CHAIN8 : List Step := [ins A 0 .thread TA 15, chn A 0 8]

/-- **CAPS-R07, accepted.** Criterion: "a chain of eight capabilities is
removed in at least two steps, in post-order": the first call marks A[0] and
ends with `Again`; the second removes A[8] to A[5], the deepest first, and
ends with `Again`; the third removes A[4] to A[1] and completes, with A[0]
usable and its mark clear.
Feature: `krepi.kernel.capabilities`. -/
def RevokeAccepted : Prop :=
  obs F18 CHAIN8 (fun s => (s.revoke A (h 0 1)).map (·.2)) = .ok .again ∧
    obs F18 (CHAIN8 ++ [rv A (h 0 1)]) (fun s => (s.revoke A (h 0 1)).map (·.2)) = .ok .again ∧
    obs F18 (CHAIN8 ++ [rv A (h 0 1), rv A (h 0 1)])
        (fun s => .ok ((List.range 8).map fun i => (s.view A (i + 1)).state)) =
      .ok [.usable, .usable, .usable, .usable, .empty, .empty, .empty, .empty] ∧
    obs F18 (CHAIN8 ++ [rv A (h 0 1), rv A (h 0 1)]) (fun s => (s.revoke A (h 0 1)).map (·.2)) =
      .ok .complete ∧
    obs F18 (CHAIN8 ++ [rv A (h 0 1), rv A (h 0 1), rv A (h 0 1)])
        (fun s => .ok ((List.range 9).map fun i => (s.view A i).state)) =
      .ok [.usable, .empty, .empty, .empty, .empty, .empty, .empty, .empty, .empty] ∧
    obs F18 (CHAIN8 ++ [rv A (h 0 1), rv A (h 0 1), rv A (h 0 1)])
        (fun s => .ok (s.view A 0).revocation) = .ok .clear

/-- **CAPS-R07, rejected.** Criterion: "every operation on the subtree is
refused between the first transition and completion": after the first call,
a lookup, a derivation, a close and a revocation of A[3] and a derivation
from A[0] give `RevocationPending`.
Feature: `krepi.kernel.capabilities`. -/
def RevokeRejected : Prop :=
  obs F18 (CHAIN8 ++ [rv A (h 0 1)]) (fun s => (s.lookup A (h 3 1) .thread 1).map (·.object)) =
      .error .revocationPending ∧
    obs F18 (CHAIN8 ++ [rv A (h 0 1)]) (fun s => (s.derive A (h 3 1) 1 9 0).map (·.2)) =
      .error .revocationPending ∧
    obs F18 (CHAIN8 ++ [rv A (h 0 1)]) (fun s => s.close A (h 3 1)) =
      .error .revocationPending ∧
    obs F18 (CHAIN8 ++ [rv A (h 0 1)]) (fun s => (s.revoke A (h 3 1)).map (·.2)) =
      .error .revocationPending ∧
    obs F18 (CHAIN8 ++ [rv A (h 0 1)]) (fun s => (s.derive A (h 0 1) 1 9 0).map (·.2)) =
      .error .revocationPending

/-! ## CAPS-R08: transfer -/

/-- The case of the transfers: E in A[0] with all rights. -/
def SOURCE : List Step := [mk .endpoint, ins A 0 .endpoint E 15]

/-- **CAPS-R08, accepted.** Criterion: "for copy and move, commit and abort":
a copy committed gives B the handle 0@1 and keeps A[0]; a move committed
gives B the handle 0@1 and deletes A[0]; and an aborted move leaves A[0]
usable with its rights.
Feature: `krepi.kernel.capabilities`. -/
def TransferAccepted : Prop :=
  obs F SOURCE (fun s => do
      let (s1, r) ← s.reserve A (h 0 1) 1 .copy B 0
      let (s2, hb) ← s1.commit r
      let fb ← s2.lookup B hb .endpoint 1
      let fa ← s2.lookup A (h 0 1) .endpoint 15
      pure (r, hb, fb.object, fa.object)) = .ok (⟨1, 1, 0, 1⟩, h 0 1, E, E) ∧
    obs F SOURCE (fun s => do
      let (s1, r) ← s.reserve A (h 0 1) 1 .move B 0
      let (s2, hb) ← s1.commit r
      pure (hb, (s2.view A 0).state, (s2.view B 0).state)) = .ok (h 0 1, .empty, .usable) ∧
    obs F SOURCE (fun s => do
      let (s1, r) ← s.reserve A (h 0 1) 1 .move B 0
      let (s2, v) ← s1.abort r
      let fa ← s2.lookup A (h 0 1) .endpoint 15
      pure (v, fa.object, (s2.view B 0).state)) = .ok (.aborted, E, .empty)

/-- **CAPS-R08, rejected.** Criterion: "revocation and the teardown of each
side": a reservation is invisible to B, `NoCapability`; the commit of a move
whose source is under a pending revocation gives `RevocationPending`, and
`TransferGone` once the revocation completes or B's table is torn down; and
an abort after the commit finds the reservation gone.
Feature: `krepi.kernel.capabilities`. -/
def TransferRejected : Prop :=
  obs F (SOURCE ++ [res A (h 0 1) 1 .move B 0])
      (fun s => (s.lookup B (h 0 1) .endpoint 1).map (·.object)) = .error .noCapability ∧
    obs F (LOOKUP ++ [res A (h 1 1) 1 .move B 0, rv A (h 0 1)])
      (fun s => (s.commit ⟨1, 1, 0, 1⟩).map (·.2)) = .error .revocationPending ∧
    obs F (LOOKUP ++ [res A (h 1 1) 1 .move B 0, rv A (h 0 1), rv A (h 0 1)])
      (fun s => (s.commit ⟨1, 1, 0, 1⟩).map (·.2)) = .error .transferGone ∧
    obs F (SOURCE ++ [res A (h 0 1) 1 .copy B 0, tdn B])
      (fun s => (s.commit ⟨1, 1, 0, 1⟩).map (·.2)) = .error .transferGone ∧
    obs F (SOURCE ++ [snd A (h 0 1) 1 B 0]) (fun s => (s.abort ⟨1, 1, 0, 1⟩).map (·.2)) =
      .ok .gone

/-! ## CAPS-R09: teardown of a table -/

/-- The chain of twelve capabilities across two tables: E in A[0] with all
rights, five copies in A[1] to A[5], a copy of A[5] sent to B[0] and five
copies in B[1] to B[5]. -/
def CHAIN12 : List Step :=
  SOURCE ++ [chn A 0 5, snd A (h 5 1) 15 B 0, chn B 0 5]

/-- **CAPS-R09, accepted.** Criterion: "a chain of twelve capabilities across
two tables whose last survives the teardown of the other table": the
teardown of A takes two steps, from 0 to 4 and from 4 to completion; then
every slot of A is empty, A counts no capability slot, B[5] is looked up
with E and the rights of the chain, and E counts the six capabilities of
B.
Feature: `krepi.kernel.capabilities`. -/
def TeardownAccepted : Prop :=
  obs F CHAIN12 (fun s => (s.teardownStep A 0).map (·.2)) = .ok (.next 4) ∧
    obs F (CHAIN12 ++ [tds A 0]) (fun s => (s.teardownStep A 4).map (·.2)) = .ok .complete ∧
    obs F (CHAIN12 ++ [tds A 0, tds A 4])
        (fun s => .ok ((List.range 8).map fun i => (s.view A i).state)) =
      .ok [.empty, .empty, .empty, .empty, .empty, .empty, .empty, .empty] ∧
    obs F (CHAIN12 ++ [tds A 0, tds A 4]) (fun s => do
        let fb ← s.lookup B (h 5 1) .endpoint 15
        pure (usage s A, fb.object, ← s.count E)) = .ok (some 0, E, 6)

/-- **CAPS-R09, rejected.** Criterion: "the frozen vectors hold": a step whose
batch holds the target of a pending revocation runs a step of that
revocation and does not advance, so the target is not closed in it; and a
progress at the end of the table gives `InvalidSlot`.
Feature: `krepi.kernel.capabilities`. -/
def TeardownRejected : Prop :=
  obs F (LOOKUP ++ [rv A (h 0 1)]) (fun s => do
      let (s', v) ← s.teardownStep A 0
      pure (v, (s'.view A 0).state, (s'.view A 1).state)) = .ok (.next 0, .usable, .empty) ∧
    obs F LOOKUP (fun s => (s.teardownStep A 8).map (·.2)) = .error .invalidSlot

/-! ## CAPS-R10: counts and the last capability -/

/-- The case of the counts: E in A[0] with all rights, A[1] derived with SEND
and GRANT, a copy of A[1] sent to B[0], and a reply capability for TA in
A[2]. -/
def COUNTS : List Step :=
  SOURCE ++ [der A (h 0 1) 5 1, snd A (h 1 1) 1 B 0, ins A 2 .reply TA 1 5]

/-- **CAPS-R10, accepted.** Criterion: "every count equal to the filled
entries other than replies that name its object ... with the release at the
last capability": E counts its three capabilities and TA none for its
reply; after the close of the three, E is released, its count refused with
`StaleReference`, and A's usage of endpoints is 0 again.
Feature: `krepi.kernel.capabilities`. -/
def CountsAccepted : Prop :=
  obs F COUNTS (fun s => do pure (← s.count E, ← s.count TA)) = .ok (3, 0) ∧
    obs F (COUNTS ++ [cl B (h 0 1), cl A (h 1 1), cl A (h 0 1)]) (fun s =>
      .ok (s.count E, (s.record? 0).map fun r => (r.get .endpoints).used)) =
      .ok (.error .staleReference, some 0)

/-- **CAPS-R10, rejected.** Criterion: "and not before": after the close of
two of the three capabilities, E counts one and is not released; and no
count holds back the reclamation of E, which its release ends with its
capabilities still in their slots.
Feature: `krepi.kernel.capabilities`. -/
def CountsRejected : Prop :=
  obs F (COUNTS ++ [cl B (h 0 1), cl A (h 1 1)]) (fun s => s.count E) = .ok 1 ∧
    obs F (COUNTS ++ [rel E]) (fun s => .ok (s.count E, (s.view A 0).state)) =
      .ok (.error .staleReference, .usable)

/-! ## CAPS-R11: no change on failure -/

/-- **CAPS-R11, accepted.** Criterion: "a call that gives it leaves every
field compared before and after unchanged": refused calls between the steps
of a case leave its results, A's usage of 2 capability slots, the handle
1@1 of its derivation and the count 2 of E, as they are without them.
Feature: `krepi.kernel.capabilities`. -/
def NoChangeAccepted : Prop :=
  obs F (SOURCE ++ [tryStep (der A (h 0 1) 0 1), tryStep (der A (h 0 1) 1 0),
      tryStep (cl A (h 1 1)), tryStep (ins A 0 .endpoint E 1)])
    (fun s => do
      let (s', hd) ← s.derive A (h 0 1) 1 1 0
      pure (usage s' A, hd, s'.countAt .endpoint 0)) =
    .ok (some 2, h 1 1, 2)

/-- **CAPS-R11, rejected.** Criterion: "for each error of the contract, a
call that gives it": each refused call gives its error and no state, on the
case of the transfers: `InvalidRights`, `InvalidSlot`, `SlotOccupied`,
`NoCapability`, `TransferGone`, `WrongPool` and `InvalidSlot` of a
teardown.
Feature: `krepi.kernel.capabilities`. -/
def NoChangeRejected : Prop :=
  obs F SOURCE (fun s => (s.derive A (h 0 1) 0 1 0).map (·.2)) = .error .invalidRights ∧
    obs F SOURCE (fun s => (s.copy A (h 0 1) 8).map (·.2)) = .error .invalidSlot ∧
    obs F SOURCE (fun s => (s.copy A (h 0 1) 0).map (·.2)) = .error .slotOccupied ∧
    obs F SOURCE (fun s => s.close A (h 1 1)) = .error .noCapability ∧
    obs F SOURCE (fun s => (s.commit ⟨1, 1, 0, 1⟩).map (·.2)) = .error .transferGone ∧
    obs F SOURCE (fun s => (s.install A 1 .endpoint ⟨9, 0, 1⟩ 1 0).map (·.2)) =
      .error .wrongPool ∧
    obs F SOURCE (fun s => (s.teardownStep A 9).map (·.2)) = .error .invalidSlot

end Krepi.SpecTests.Capabilities
