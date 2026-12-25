module

public import Krepi.Proofs.Ipc.Refinement.CapsLookupLemmas
public import Krepi.Proofs.Ipc.Refinement.SlotLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Capabilities.CapTableLemmas
import Krepi.Proofs.Capabilities.CloseLemmas
import Krepi.Proofs.Ipc.CallFrameLemmas

/-!
# IPC: the checks and the functions on values

The functions of the target that read no table and no copy, nearly all as one
equation `f a = ok v` for every argument (the exceptions are `transfer_form_eq`,
`is_live_eq` and `capacity_spec`), and what `v` is to the specification. The
functions that carry an error of another component map a result (`mapResult`), and
`Meets` relates a result of the code to one of the specification. The two lookups of
a call have the error of `State.lookupCall`, since a lookup gives only errors that
both orders of errors place alike (`call_lookups_spec`).
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Ipc
open Krepi.Spec Krepi.Spec.Ipc
open Krepi.Spec.Capabilities (CapabilityError Entry)
open Krepi.Spec.Objects (ObjectRef)
open Krepi.Statements Krepi.Statements.Ipc
open Krepi.Statements.Ipc.Caps (entryRefOf foundOf modeOf)
open Krepi.Statements.Ipc.Objects (keyOf refOf)
open Krepi.Proofs.Objects.Refinement
open Krepi.Proofs.Ipc.Refinement.ObjectsLemmas
open Krepi.Proofs.Ipc.Refinement.CapsLemmas (checked checksOf handleIn ite_ok_false namedChecks
  resolveHandle_eq settledChecks word64_beq word64_handleIn)
open Krepi.Proofs.Ipc.Refinement.RelationLemmas (endpointVal refOf_inj replyVal)

namespace Krepi.Proofs.Ipc.Refinement.EntryLemmas

/-! ## Results and errors -/

/-- A result with its value and its error mapped. -/
def mapResult {α β ε δ : Type} (f : α → β) (g : ε → δ) :
    core.result.Result α ε → core.result.Result β δ
  | .Ok a => .Ok (f a)
  | .Err e => .Err (g e)

/-- Both succeed with values that `rel` relates, or both fail with one error. -/
def Meets {α β : Type} (rel : α → β → Prop) :
    core.result.Result α ipc.IpcError → Except IpcError β → Prop
  | .Ok a, .ok b => rel a b
  | .Err e, .error y => ErrRel e y
  | _, _ => False

theorem meets_cases {α β : Type} {rel : α → β → Prop} {r : core.result.Result α ipc.IpcError}
    {x : Except IpcError β} (h : Meets rel r x) :
    (∃ a b, r = .Ok a ∧ x = .ok b ∧ rel a b) ∨ ∃ e y, r = .Err e ∧ x = .error y ∧ ErrRel e y := by
  cases r <;> cases x <;> first
    | exact False.elim h | exact .inl ⟨_, _, rfl, rfl, h⟩ | exact .inr ⟨_, _, rfl, rfl, h⟩

/-- An error of a resolution as the entries return it. -/
def objError : objects.ObjectError → ipc.IpcError
  | .WrongPool => .WrongPool
  | .StaleReference => .StaleReference
  | e => .Object e

/-- An error of a check of the capabilities as the entries return it. -/
def capError : capabilities.CapabilityError → ipc.IpcError
  | .InvalidRights => .InvalidRights | .InvalidSlot => .InvalidSlot
  | .InvalidHandle => .InvalidHandle | .NoCapability => .NoCapability
  | .StaleHandle => .StaleHandle | .WrongType => .WrongType | .WrongPool => .WrongPool
  | .StaleReference => .StaleReference | .PermissionDenied => .PermissionDenied
  | .RevocationPending => .RevocationPending | .TransferPending => .TransferPending
  | .SlotOccupied => .SlotOccupied | .GenerationExhausted => .SlotGenerationExhausted
  | .DepthExceeded => .DepthExceeded | e => .Capability e

/-- An error of a loan as the entries return it. The specification carries the
depth of a loan in the write phase, so there `ErrRel` does not relate the two. -/
def lentError : ledger.LedgerError → ipc.IpcError
  | .LoanDepth => .LoanDepth
  | e => .Ledger e

theorem errRel_ofObject (e : objects.ObjectError) :
    ErrRel (objError e) (.ofObject (Objects.errorOf e)) := by cases e <;> exact rfl

theorem errRel_ofCapability (e : capabilities.CapabilityError) :
    ErrRel (capError e) (.ofCapability (Caps.errorOf e)) := by cases e <;> exact rfl

section Errors

variable (o : core.result.Result objects.Slot objects.ObjectError)
  (x z : core.result.Result Unit capabilities.CapabilityError)
  (y : core.result.Result Unit scheduler.SchedulerError)

theorem resolution_eq : ipc.checks.resolution o = ok (mapResult (fun _ => ()) objError o) := by
  rcases o with _ | (_ | _ | _ | _ | _ | _ | _ | _ | _) <;> rfl

theorem refused_eq (e : capabilities.CapabilityError) :
    ipc.checks.refused e = ok (capError e) := by cases e <;> rfl

theorem found_eq (f : core.result.Result capabilities.Found capabilities.CapabilityError) :
    ipc.checks.found f = ok (mapResult id capError f) := by
  cases f <;> simp only [ipc.checks.found, refused_eq, bind_ok, mapResult, id_eq]

theorem slot_eq : ipc.checks.slot x = ok (mapResult id capError x) := by
  cases x <;> simp only [ipc.checks.slot, refused_eq, bind_ok, mapResult, id_eq]

theorem filled_eq (h : core.result.Result capabilities.Handle capabilities.CapabilityError) :
    ipc.checks.filled h = ok (mapResult id .Capability h) := by cases h <;> rfl

theorem lent_eq (l : core.result.Result Unit ledger.LedgerError) :
    ipc.checks.lent l = ok (mapResult id lentError l) := by
  rcases l with _ | (_ | _ | _ | _ | _ | _ | _) <;> rfl

theorem waited_eq (w : core.result.Result Unit waits.WaitsError) :
    ipc.checks.waited w = ok (mapResult id .Waits w) := by cases w <;> rfl

theorem scheduled_eq : ipc.checks.scheduled y = ok (mapResult id .Scheduler y) := by
  cases y <;> rfl

/-- A thread that is neither ready nor running stays as it is, which is no error. -/
theorem requeued_eq : ipc.checks.requeued y = ok (match y with
    | .Ok _ | .Err .InvalidState => .Ok ()
    | .Err e => .Err (.Scheduler e)) := by
  rcases y with _ | (_ | _ | _ | _ | _) <;> rfl

theorem withdrawn_eq (w : core.result.Result ledger.Withdrawal ledger.LedgerError) :
    ipc.checks.withdrawn w = ok (match w with
      | .Ok .Withdrawn => .Ok true
      | .Ok .None => .Ok false
      | .Err e => .Err (.Ledger e)) := by
  rcases w with (_ | _) | _ <;> rfl

/-- Whether the check of a slot refused its number. -/
def beyond : core.result.Result Unit capabilities.CapabilityError → Bool
  | .Err .InvalidSlot => true
  | _ => false

theorem is_beyond_eq : ipc.checks.is_beyond x = ok (beyond x) := by
  cases x with
  | Ok _ => rfl
  | Err e => cases e <;> rfl

theorem slot_numbers_eq (i j : U64) :
    ipc.checks.slot_numbers x z i j = ok (if beyond x || beyond z then .Err .InvalidSlot
      else if word64 i == word64 j then .Err .SameSlot else .Ok ()) := by
  simp only [ipc.checks.slot_numbers, is_beyond_eq, bind_ok, word64_beq]
  by_cases h : i = j <;> cases beyond x <;> cases beyond z <;> simp [h]

/-! ## The resolution of a reference -/

variable {o x}

/-- `Tables::check_slot` refuses exactly the numbers at or beyond the slots of a table. -/
theorem beyond_of_agrees {s : Capabilities.State} {p : ObjectRef} {i j : Nat}
    (h : Agrees (fun _ _ => True) Caps.errorOf x
      (if s.slots ≤ i then .error .invalidSlot else s.checkTarget p j)) :
    beyond x = decide (s.slots ≤ i) := by
  unfold Capabilities.State.checkTarget at h
  dsimp only at h
  by_cases hi : s.slots ≤ i <;> simp only [hi, ↓reduceIte, decide_true, decide_false] at h ⊢ <;>
    rcases x with _ | e <;> try cases e
  all_goals first | rfl | exact False.elim h | cases h | (repeat' split at h) <;> cases h

variable {R : objects.Slot → Objects.Slot → Prop} {s : State} {r : ObjectRef}

theorem resolveThread_meets (h : Agrees R Objects.errorOf o (s.table.resolve r .thread)) :
    Meets (fun _ i => i = r.slot.toNat) (mapResult (fun _ => ()) objError o)
      (s.resolveThread r) := by
  unfold State.resolveThread
  generalize s.table.resolve r .thread = X at h ⊢
  cases o <;> cases X <;> first
    | exact False.elim h | exact rfl | (cases h; exact errRel_ofObject _)

theorem resolveEndpoint_meets (h : Agrees R Objects.errorOf o (s.table.resolve r .endpoint)) :
    Meets (fun _ i => i = r.slot.toNat) (mapResult (fun _ => ()) objError o)
      (s.resolveEndpoint r) := by
  unfold State.resolveEndpoint
  generalize s.table.resolve r .endpoint = X at h ⊢
  cases o <;> cases X <;> first
    | exact False.elim h | exact rfl | (cases h; exact errRel_ofObject _)

/-- Each result of the code agrees with some `X`, so this covers both paths. -/
theorem is_live_eq {X : Except Objects.ObjectError Objects.Slot}
    (h : Agrees R Objects.errorOf o X) : ipc.walk.is_live o = ok (isOk X) := by
  cases o <;> cases X <;> first | rfl | exact False.elim h

theorem same_eq (a b : objects.ObjectRef) :
    ipc.copies.same a b = ok (decide (refOf a = refOf b)) := by
  unfold ipc.copies.same
  rw [ite_ok_false, ite_ok_false, ok.injEq, Bool.eq_iff_iff, decide_eq_true_iff, refOf_inj]
  obtain ⟨p, i, g⟩ := a; obtain ⟨p', i', g'⟩ := b
  simp only [Bool.and_eq_true, decide_eq_true_eq, objects.ObjectRef.mk.injEq]

variable (o) (e : ipc.Endpoint)

theorem binding_eq (r : objects.ObjectRef) : ipc.checks.binding e r =
    ok (if refOf e.bound = refOf r then .Ok () else .Err .NotReceiver) := by
  by_cases h : refOf e.bound = refOf r <;> simp [ipc.checks.binding, same_eq, h]

theorem receiver_eq (r : objects.ObjectRef) : ipc.checks.receiver o e r = ok (match o with
    | .Ok _ => if refOf e.bound = refOf r then .Ok () else .Err .NotReceiver
    | .Err y => .Err (objError y)) := by
  cases o <;> simp only [ipc.checks.receiver, resolution_eq, mapResult, bind_ok, branch_ok,
    branch_err, from_residual_err, binding_eq]

theorem holds_call_eq :
    ipc.checks.holds_call o e = ok (mapResult (fun _ => e.first.isSome) objError o) := by
  cases o <;> simp only [ipc.checks.holds_call, resolution_eq, mapResult, bind_ok, branch_ok,
    branch_err, from_residual_err]
  cases e.first <;> rfl

end Errors

/-! ## The form of a transfer, and the two lookups of a call -/

theorem is_move_eq (m : capabilities.TransferMode) :
    ipc.checks.is_move m = ok (modeOf m == .move) := by cases m <;> rfl

/-- The form of a transfer is check 1 of `State.call`. `ErrRel` relates each of its
two errors to one error of the code, so the result is fixed. -/
theorem transfer_form_eq (h : U64) (x : Option ipc.Transfer) :
    ∃ r, ipc.checks.transfer_form h x = ok r ∧
      Meets (fun _ _ => True) r (checkTransferForm (word64 h) (x.map transferArgOf)) := by
  rcases x with _ | t
  · exact ⟨_, rfl, True.intro⟩
  have h0 : t.rights = 0#u64 ↔ t.rights.val = 0 :=
    ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq h⟩
  have h31 : t.rights > ipc.checks.RIGHTS ↔ 31 < t.rights.val := by
    unfold ipc.checks.RIGHTS; exact Iff.rfl
  simp only [ipc.checks.transfer_form, is_move_eq, bind_ok, h0, h31, Option.map_some,
    checkTransferForm, transferArgOf, word64_toNat, word64_beq, Capabilities.Rights.wellFormed]
  by_cases h1 : t.rights.val = 0
  · simp [h1, Meets, ErrRel]
  by_cases h2 : 31 < t.rights.val
  · simp [h1, h2, show ¬ t.rights.val < 32 by omega, Meets, ErrRel]
  by_cases h3 : t.source = h <;> cases modeOf t.mode == .move <;>
    simp [h1, h2, h3, show t.rights.val < 32 by omega, Meets, ErrRel]

/-- The place of an error of a lookup in the order of errors, as the code counts it. -/
def placeIn : capabilities.CapabilityError → U8
  | .PermissionDenied => 1#u8
  | .RevocationPending | .TransferPending => 2#u8
  | _ => 0#u8

theorem place_eq (e : capabilities.CapabilityError) : ipc.checks.place e = ok (placeIn e) := by
  cases e <;> rfl

/-- The errors that the resolution of a handle gives. -/
def LookupError : CapabilityError → Prop
  | .invalidHandle | .noCapability | .staleHandle | .wrongType | .staleReference
  | .permissionDenied | .revocationPending | .transferPending => True
  | _ => False

theorem resolveHandle_error {s : Capabilities.State} {p : ObjectRef} {h : UInt64}
    {c : Capabilities.Checks} {e : CapabilityError} (hr : s.resolveHandle p h c = .error e) :
    LookupError e := by
  rw [resolveHandle_eq] at hr
  simp only [checksOf, namedChecks, settledChecks, List.cons_append, List.nil_append,
    checked] at hr
  repeat' split at hr
  all_goals cases hr
  all_goals exact True.intro

theorem lookupFor_error {s : Capabilities.State} {p : ObjectRef} {h : UInt64}
    {u : Capabilities.Use} {e : CapabilityError} (hr : s.lookupFor p h u = .error e) :
    LookupError e := by
  unfold Capabilities.State.lookupFor Capabilities.State.lookup at hr
  cases hh : s.resolveHandle p h (.lookup u.kind (UInt8.ofNat u.right).toNat) with
  | error x => rw [hh, exc_error_bind] at hr; cases hr; exact resolveHandle_error hh
  | ok v => rw [hh, exc_ok_bind] at hr; cases hr

/-- The object that a lookup finds resolves as the kind that the use asks for, and the handle
resolves. -/
theorem lookupFor_resolves {s : Capabilities.State} {p : ObjectRef} {h : UInt64}
    {u : Capabilities.Use} {f : Capabilities.Found} (hf : s.lookupFor p h u = .ok f) :
    (∃ z, s.objects.resolve f.object (Capabilities.objectKind u.kind) = .ok z) ∧
      ∃ i e, s.resolveHandle p h (.lookup u.kind (UInt8.ofNat u.right).toNat) = .ok (i, e) := by
  obtain ⟨⟨i, e⟩, h1, h2⟩ := Krepi.Proofs.Capabilities.CapTableLemmas.cap_bind_ok.1 hf
  obtain rfl := Krepi.Proofs.Capabilities.CapTableLemmas.cap_pure_ok.1 h2
  have hz := (Krepi.Proofs.Capabilities.CloseLemmas.resolveHandle_ok h1).2.2.2.2.2.2.2.2.1 rfl
  rw [Krepi.Proofs.Ipc.CallFrameLemmas.resolveHandle_kind h1 rfl] at hz
  exact ⟨hz, i, e, h1⟩

/-- On errors of lookups the places of the code order as those of the specification. -/
private theorem lookups_first {a b : capabilities.CapabilityError}
    (ha : LookupError (Caps.errorOf a)) (hb : LookupError (Caps.errorOf b)) :
    ErrRel (capError (if placeIn b < placeIn a then b else a))
      ((IpcError.ofCapability (Caps.errorOf a)).first (.ofCapability (Caps.errorOf b))) := by
  cases a <;> first
    | exact False.elim ha
    | (cases b <;> first | exact False.elim hb | exact rfl)

section Lookups

variable {x : core.result.Result capabilities.Found capabilities.CapabilityError}
  {y : core.result.Result (Option ipc.QueuedTransfer) capabilities.CapabilityError}

theorem call_lookups_eq : ipc.checks.call_lookups x y = ok (match x, y with
    | .Ok f, .Ok t => .Ok (f, t)
    | .Ok _, .Err b => .Err (capError b)
    | .Err a, .Ok _ => .Err (capError a)
    | .Err a, .Err b => .Err (capError (if placeIn b < placeIn a then b else a))) := by
  rcases x with f | a <;> rcases y with t | b <;>
    simp only [ipc.checks.call_lookups, refused_eq, place_eq, bind_ok]
  split <;> rfl

/-- The two lookups of a call are those of `State.lookupCall`. Without a transfer
the second one gives none and does not fail. -/
theorem call_lookups_spec {s : State} {p : Party} {h : UInt64} {t : Option TransferArg}
    {R : Option ipc.QueuedTransfer → Option (Nat × Entry) → Prop}
    (hx : Agrees (foundOf · = ·) Caps.errorOf x (s.caps.lookupFor p.process h .call))
    (hy : match t with
      | none => ∃ o, y = .Ok o ∧ R o none
      | some t => Agrees (fun o e => R o (some e)) Caps.errorOf y
          (s.caps.resolveHandle p.process t.source (.source t.rights.toNat))) :
    ipc.checks.call_lookups x y ⦃ r =>
      Meets (fun a b => foundOf a.1 = b.1 ∧ R a.2 b.2) r (s.lookupCall p h t) ⦄ := by
  refine spec_of_eq call_lookups_eq ?_
  unfold State.lookupCall
  have ha : ∀ e, s.caps.lookupFor p.process h .call = .error e → LookupError e :=
    fun _ => lookupFor_error
  generalize s.caps.lookupFor p.process h .call = X at hx ha ⊢
  rcases t with _ | t
  · obtain ⟨o, rfl, ho⟩ := hy
    cases x <;> cases X <;> first
      | exact False.elim hx | exact ⟨hx, ho⟩ | (cases hx; exact errRel_ofCapability _)
  have hb : ∀ e, s.caps.resolveHandle p.process t.source (.source t.rights.toNat) = .error e →
    LookupError e := fun _ => resolveHandle_error
  dsimp only at hy ⊢
  generalize s.caps.resolveHandle p.process t.source (.source t.rights.toNat) = Y at hy hb ⊢
  cases x <;> cases X <;> first
    | exact False.elim hx
    | cases y <;> cases Y <;> first
      | exact False.elim hy
      | exact ⟨hx, hy⟩
      | (cases hy; exact errRel_ofCapability _)
      | (cases hx; exact errRel_ofCapability _)
      | (cases hx; cases hy; exact lookups_first (ha _ rfl) (hb _ rfl))

end Lookups

/-! ## The records of the threads, and the end at once -/

private theorem at_limit (g : U64) :
    ((word64 g).toNat == GENERATION_LIMIT) = decide (g = core.num.U64.MAX) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, word64_toNat]
  exact ⟨fun h => UScalar.eq_of_val_eq h, fun h => h ▸ rfl⟩

theorem reply_generation_eq (x : ipc.Reply) : ipc.checks.reply_generation x =
    ok (if (word64 x.generation).toNat == GENERATION_LIMIT then .Err .ReplyExhausted
      else .Ok ()) := by
  rw [at_limit]
  by_cases h : x.generation = core.num.U64.MAX <;> simp [ipc.checks.reply_generation, h]

theorem answers_eq (x : ipc.Reply) (b : U64) : ipc.checks.answers x b =
    ok (if callOf x.call == .delivered && word64 x.generation == word64 b then .Ok ()
      else .Err .ReplyGone) := by
  rw [word64_beq, ipc.checks.answers]
  by_cases h : x.generation = b <;> cases x.call <;> simp [h, callOf]

theorem serves_none_eq (x : ipc.Reply) : ipc.checks.serves_none x =
    ok (if x.serving.isSome then .Err .ReplyPending else .Ok ()) := by
  unfold ipc.checks.serves_none; cases x.serving <;> rfl

theorem passed_eq (d n : U64) :
    ipc.checks.passed d n = ok (passed (word64 d) (word64 n)) := by
  have h0 : (word64 d != 0) = !decide (d = 0#u64) := congrArg (!·) (word64_beq d 0#u64)
  rw [ipc.checks.passed, passed, h0, word64_toNat, word64_toNat]
  by_cases h : d = 0#u64 <;> simp [h]

/-- The outcome of a call or of a receive that ends at once. -/
def endedAt (d n : U64) (served : Bool) : Option waits.Outcome :=
  if passed (word64 d) (word64 n) then some .Timeout
  else if served then none else some .PeerClosed

theorem ended_at_once_eq (d n : U64) (served : Bool) :
    ipc.checks.ended_at_once d n served = ok (endedAt d n served) := by
  simp only [ipc.checks.ended_at_once, passed_eq, bind_ok, endedAt]
  cases passed (word64 d) (word64 n) <;> cases served <;> rfl

/-- An operation goes on when its deadline has not passed and the endpoint is served. -/
theorem endedAt_isNone (d n : U64) (served : Bool) :
    (endedAt d n served).isNone = (!passed (word64 d) (word64 n) && served) := by
  unfold endedAt; cases passed (word64 d) (word64 n) <;> cases served <;> rfl

theorem wait_generation_eq (o : Option waits.Outcome) (x : waits.Waiting) :
    ipc.checks.wait_generation o x =
      ok (if o.isNone && (word64 x.generation).toNat == GENERATION_LIMIT then
        .Err .WaitGenerationExhausted else .Ok ()) := by
  rw [at_limit]
  by_cases h : x.generation = core.num.U64.MAX <;> cases o <;>
    simp [ipc.checks.wait_generation, h]

/-! ## The outcomes, the transfers and the end of a call -/

/-- The code of the status of an outcome. A cancelled thread gets no results, so
the code that stands there is not read. -/
def codeOf (k : ipc.Codes) : waits.Outcome → U64
  | .Success _ | .Cancelled => k.success
  | .Timeout => k.timeout
  | .PeerClosed => k.peer_closed
  | .Refused .StaleReference => k.stale_reference
  | .Refused .LoanDepth => k.loan_depth
  | .Revoked _ _ => k.revoked

theorem code_of_eq (k : ipc.Codes) (o : waits.Outcome) :
    ipc.transaction.code_of k o = ok (codeOf k o) := by
  rcases o with _ | _ | _ | (_ | _) | _ | _ <;> rfl

theorem handle_of_eq (r : capabilities.EntryRef) :
    ipc.transfers.handle_of r = ok (handleIn r) := CapsLemmas.handle_of_eq r

theorem word64_handle_of (r : capabilities.EntryRef) :
    word64 (handleIn r) = handleOf (entryRefOf r) := word64_handleIn r

/-- The process of an entry reference by its slot and generation. Its pool number
is that of `p`, which no capability function reads. -/
theorem process_of_eq (p : objects.ObjectRef) (r : capabilities.EntryRef) :
    ipc.transfers.process_of p r = ok ⟨p.pool, r.process, r.epoch⟩ := rfl

theorem source_of_eq (x : Option ipc.QueuedTransfer) :
    ipc.transfers.source_of x = ok (x.map (·.source)) := by cases x <;> rfl

theorem answered_eq (x : core.result.Result objects.Slot objects.ObjectError) (caller : ipc.Reply)
    (live : Option ipc.ending.Live) (g : U64) :
    ipc.ending.answered x caller live g = ok (match x, live with
      | .Ok _, some (.Delivered v) =>
        if word64 caller.generation == word64 g then some (.Delivered v) else none
      | _, _ => none) := by
  rw [word64_beq]; unfold ipc.ending.answered
  rcases x with _ | _ <;> rcases live with _ | (_ | v | _) <;> try rfl
  by_cases h : caller.generation = g <;> simp [h]

/-- The outcome of a settlement as the waits take it. -/
def outcomeIn : ipc.SettleOutcome → waits.Outcome
  | .Timeout => .Timeout
  | .Cancelled => .Cancelled
  | .Revoked e => .Revoked e waits.NO_POSITION

theorem outcome_of_eq (o : ipc.SettleOutcome) : ipc.ending.outcome_of o = ok (outcomeIn o) := by
  cases o <;> rfl

theorem outcomeIn_reads (o : ipc.SettleOutcome) :
    resultsOf (outcomeIn o) = (outcomeOf o).results ∧ wakes (outcomeIn o) = (outcomeOf o).wakes ∧
      (pauseOf (outcomeIn o)).map entryRefOf = (outcomeOf o).pause := by
  cases o <;> exact ⟨rfl, rfl, rfl⟩

/-- The record without the badge, the words and the transfer of its call. -/
def withoutCall (x : ipc.Reply) (k : ipc.CallState) : ipc.Reply :=
  { x with
    call := k, badge := 0#u64, message := Std.Array.make 2#usize [0#u64, 0#u64], transfer := none }

theorem without_call_eq (x : ipc.Reply) (k : ipc.CallState) :
    ipc.copies.without_call x k = ok (withoutCall x k) := by
  have h : Std.Array.repeat 2#usize 0#u64 = Std.Array.make 2#usize [0#u64, 0#u64] :=
    Std.Array.ext _ _ (by simp [List.replicate])
  rw [ipc.copies.without_call, h]; rfl

theorem replyVal_withoutCall (x : ipc.Reply) (k : ipc.CallState) : replyVal (withoutCall x k) =
    { replyVal x with call := callOf k, badge := 0, words := ⟨0, 0⟩, transfer := none } := rfl

/-! ## The queue of an endpoint, the keys and the number of threads -/

theorem joined_eq (e : ipc.Endpoint) (i : U32) : ipc.waiting.joined e i =
    ok { e with first := if e.first = none then some i else e.first, last := some i } := by
  obtain ⟨_, _, _ | _, _, _⟩ := e <;> rfl

theorem endpointVal_joined (e : ipc.Endpoint) (i : U32) :
    endpointVal { e with first := if e.first = none then some i else e.first, last := some i } =
      { endpointVal e with
        first := if (endpointVal e).first = none then some i.val else (endpointVal e).first
        last := some i.val } := by
  obtain ⟨_, _, _ | _, _, _⟩ := e <;> rfl

theorem without_eq (e : ipc.Endpoint) (p n : Option U32) : ipc.waiting.without e p n =
    ok { e with
      first := if p = none then n else e.first, last := if n = none then p else e.last } := by
  cases p <;> cases n <;> simp [ipc.waiting.without]

theorem endpointVal_without (e : ipc.Endpoint) (p n : Option U32) :
    endpointVal { e with
      first := if p = none then n else e.first, last := if n = none then p else e.last } =
      { endpointVal e with
        first := if p = none then n.map (·.val) else (endpointVal e).first
        last := if n = none then p.map (·.val) else (endpointVal e).last } := by
  cases p <;> cases n <;> rfl

theorem waiter_eq (x : core.result.Result (Option objects.ObjectRef) waits.WaitsError) :
    ipc.waiting.waiter x = ok (match x with | .Ok o => o | .Err _ => none) := by
  cases x <;> rfl

theorem thread_key_eq (i : U32) : ipc.copies.thread_key i = ok (.Slot .Thread i) := rfl
theorem endpoint_key_eq (i : U32) : ipc.copies.endpoint_key i = ok (.Slot .Endpoint i) := rfl

theorem neighbour_key_eq (n : Option U32) (own : objects.WriteKey) :
    ipc.waiting.neighbour_key n own = ok (n.elim own (.Slot .Thread)) := by cases n <;> rfl

theorem keyOf_neighbour (n : Option U32) (own : objects.WriteKey) :
    keyOf (n.elim own (.Slot .Thread)) = n.elim (keyOf own) fun i => T i.val := by
  cases n <;> rfl

/-- The sum of the counts of a pool. The premise excludes an overflow, at which the
code stops. -/
theorem capacity_spec (c : objects.Counts)
    (h : c.free.val + c.allocated.val + c.retired.val < 2 ^ 64) :
    ipc.walk.capacity c ⦃ n => n.val = c.free.val + c.allocated.val + c.retired.val ⦄ := by
  unfold ipc.walk.capacity
  step*

end Krepi.Proofs.Ipc.Refinement.EntryLemmas
