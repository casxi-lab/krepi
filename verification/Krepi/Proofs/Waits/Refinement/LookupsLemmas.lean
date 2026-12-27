module

public import Krepi.Proofs.Waits.Refinement.CapsLookupLemmas
public import Krepi.Proofs.Waits.Refinement.SubtreeLemmas
public import Krepi.Proofs.Waits.Refinement.ResolvedLemmas
import Krepi.Proofs.Waits.WaitStateLemmas
import Krepi.Proofs.Waits.Refinement.NoticesLemmas
import Mathlib.Util.CountHeartbeats

/-!
# Waits: the lookups of the entries

The functions of `kernel/src/waits.rs` that ask the capability tables for an entry: `is_gone`,
`is_within`, `scan` and `signalled`. `looked_up` relates `Tables::lookup` to `State.lookupFor`, and
`sourceKind_cases` the two lookups of `check_source` to the one of the specification. Each function
is one equation: its value, the table `t` itself and the backward function `putBack t`. The value is
that in the state for which the tables stand; of `signalled` it is that of the lookup, and
`signalled_spec` relates it to the state. `loop_lent` is the rule for the loops.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Waits
open Krepi.Spec.Capabilities (Use Checks.lookup Entry.filled Handle.slot Rights.holds)
open Krepi.Spec.Objects (Kind ObjectRef WriteSet)
open Krepi.Spec.Waits
open Krepi.Statements Krepi.Statements.Waits
open Krepi.Statements.Waits.Caps (entryRefOf)
open Krepi.Statements.Waits.Objects (refOf)
open Krepi.Proofs.Objects.Refinement (spec_iff)
open Krepi.Proofs.Waits.WaitStateLemmas (lookupFor_notification)
open Krepi.Proofs.Waits.Refinement.CapsLemmas Krepi.Proofs.Waits.Refinement.CopiesLemmas
open Krepi.Proofs.Waits.Refinement.EntryLemmas (putBack resolved)
open Krepi.Proofs.Waits.Refinement.NoticesLemmas (isOk_of_resolved)
open Krepi.Proofs.Waits.Refinement.ObjectsLemmas Krepi.Proofs.Waits.Refinement.ShowsLemmas

namespace Krepi.Proofs.Waits.Refinement.CodeLemmas

/-! ## Lookups for an operation -/

theorem errorOf_refusedIn (e : capabilities.CapabilityError) :
    errorOf (refusedIn e) = .ofCapability (Caps.errorOf e) := by cases e <;> rfl

theorem wrongType_err (e : capabilities.CapabilityError) :
    wrongType (.Err e) = true ↔ Caps.errorOf e = .wrongType := by
  cases e <;> simp only [wrongType, Caps.errorOf, reduceCtorEq]

/-- A source is looked up for the kind and with the right of its operation. -/
theorem useOf_use (k : waits.SourceKind) : kindOf (useOf k).1 = (sourceKindOf k).use.kind ∧
    byte (useOf k).2 = UInt8.ofNat (sourceKindOf k).use.right := by
  cases k with
  | Notification => exact ⟨rfl, by unfold useOf capabilities.Rights.WAIT; rfl⟩
  | Endpoint => exact ⟨rfl, by unfold useOf capabilities.Rights.RECEIVE; rfl⟩

section Lookup

variable {T : capabilities.Tables} {t : objects.ObjectTable} {c : Krepi.Spec.Capabilities.State}
  (hU : Usize64) (h : Caps.Stored T t c) (o : objects.ObjectRef) (hd : capabilities.Handle)
  {k : objects.ObjectKind} {n : capabilities.Rights} {u : Use}
include hU h

/-- The two outcomes of a lookup with the kind and the right of the operation `u`, each the same in
the code and in the specification. -/
theorem looked_up (hk : kindOf k = u.kind) (hn : byte n = UInt8.ofNat u.right) :
    (∃ e, capabilities.Tables.lookup T t o hd k n = ok (.Err e) ∧
      c.lookupFor (refOf o) (word64 hd) u = .error (Caps.errorOf e)) ∨
    ∃ f, capabilities.Tables.lookup T t o hd k n = ok (.Ok f) ∧
      c.lookupFor (refOf o) (word64 hd) u = .ok (foundOf f) := by
  obtain ⟨x, hx, ha⟩ := spec_iff.1 (tables_lookup_spec hU T t c o hd k n h)
  rw [hk, hn, ← Krepi.Spec.Capabilities.State.lookupFor] at ha
  cases hy : c.lookupFor (refOf o) (word64 hd) u <;> rw [hy] at ha <;> cases x
  case error.Err y e => exact .inl ⟨e, hx, congrArg _ (Eq.symm ha)⟩
  case ok.Ok y f => exact .inr ⟨f, hx, congrArg _ (Eq.symm ha)⟩
  all_goals exact ha.elim

end Lookup

/-- The lookup of a handle for a notification tells the kind of the source: that lookup alone
answers for it unless it fails for the type of the object, and then the source is an endpoint. -/
theorem sourceKind_cases (s : State) (p : Party) (hd : UInt64) :
    (s.caps.lookupFor p.process hd .wait = .error .wrongType ∧ s.sourceKind p hd = .endpoint) ∨
    (s.caps.lookupFor p.process hd .wait ≠ .error .wrongType ∧
      s.caps.lookupFor p.process hd (s.sourceKind p hd).use =
        s.caps.lookupFor p.process hd .wait ∧
      ((∃ f, s.caps.lookupFor p.process hd .wait = .ok f) →
        s.sourceKind p hd = .notification)) := by
  simp only [State.sourceKind, Krepi.Spec.Capabilities.State.lookupFor,
    Krepi.Spec.Capabilities.State.lookup, resolveHandle_eq, checksOf, namedChecks, settledChecks,
    List.cons_append, List.nil_append]
  generalize s.caps.view p.process (Handle.slot hd) = e
  generalize decide (s.caps.slots ≤ _) = b₁
  generalize (e.generation.toNat != _) = b₃
  generalize (!(s.caps.objects.resolve _ _).toBool) = b₅
  generalize (e.revocation == _) = b₆
  generalize s.caps.markedAncestor e.path = b₇
  generalize (!e.moving.isNone) = b₈
  cases b₁ with
  | true => exact .inr ⟨nofun, rfl, nofun⟩
  | false =>
  by_cases hs : e.state = .usable
  case neg =>
    rw [show (e.state != .usable) = true from bne_iff_ne.2 hs]
    exact .inr ⟨nofun, rfl, nofun⟩
  rw [show e.filled = true by rw [Entry.filled, hs], hs]
  cases b₃ with
  | true => exact .inr ⟨nofun, rfl, nofun⟩
  | false =>
  by_cases hk : e.kind = .notification
  · rw [hk, show (if (true && Kind.notification == .notification) = true
      then SourceKind.notification else .endpoint) = .notification from rfl]
    refine .inr ⟨?_, rfl, fun _ => rfl⟩
    cases b₅ with
    | true => exact nofun
    | false =>
    cases Rights.holds e.rights.toNat _ with
    | false => exact nofun
    | true => cases b₆ <;> cases b₇ <;> cases b₈ <;> exact nofun
  · rw [show (e.kind == .notification) = false from beq_eq_false_iff_ne.2 hk]
    refine .inl ⟨?_, rfl⟩
    have hk' : (some Kind.notification).any (· != e.kind) = true := bne_iff_ne.2 (Ne.symm hk)
    simp only [checked, Checks.lookup, Use.kind, hk', ↓reduceIte, Bool.false_eq_true,
      bne_self_eq_false]
    rfl

/-! ## The answers on the entries of a wait -/

variable {T : capabilities.Tables} {t : objects.ObjectTable} {s : State}

/-- The object that a lookup for a notification finds is present. -/
theorem present_of_lookup {p : ObjectRef} {hd : UInt64} {u : Use} {f : capabilities.Found}
    (h : s.caps.lookupFor p hd u = .ok (foundOf f)) (hu : u.kind = .notification) :
    Present s.table .notification f.object.slot.val f.object :=
  present_of_isOk (k := .notification) rfl
    (isOk_of_resolved (r := (foundOf f).object) (lookupFor_notification h hu).1)

/-- The live caller of an entry is present. -/
theorem present_of_live {c : waits.Party} (h : PartyLive s (partyOf c)) :
    Present s.table .thread c.thread.slot.val c.thread := by
  unfold PartyLive State.resolveThread at h
  refine present_of_isOk (k := .thread) rfl ?_
  cases hr : s.table.resolve (refOf c.thread) .thread with
  | ok _ => rfl
  | error _ => rw [show s.table.resolve (partyOf c).thread .thread = _ from hr] at h; cases h

/-- Whether the source of a registration is removed for the caller `p`; none is not. -/
def goneIn (s : State) (p : Party) (x : Option waits.Registered) : Bool :=
  x.any fun a => s.sourceRemoved p (sourceOf a.source)

/-- Whether an entry lies in the subtree of `g`, which none does if `g` is empty. -/
def withinIn (s : State) (g : capabilities.EntryRef) (x : Option capabilities.EntryRef) : Bool :=
  !(entryRefOf g).isNone && x.any fun e => s.inSubtree (entryRefOf g) (entryRefOf e)

section Answers

variable (hU : Usize64) (h : Caps.Stored T t s.caps)
include hU h

/-- `is_gone`, for the process `o` of a caller; of the caller nothing else counts. -/
theorem is_gone_eq (r : ObjectRef) (o : objects.ObjectRef) (x : Option waits.Registered) :
    waits.is_gone T t o x = ok (goneIn s ⟨r, refOf o⟩ x, t, putBack t) := by
  cases x with
  | none => rfl
  | some a =>
    obtain ⟨hk, hn⟩ := useOf_use a.source.kind
    have hh : word64 (handleIn a.source.entry) = handleOf (entryRefOf a.source.entry) :=
      word64_scalarOf _
    rw [waits.is_gone, handle_of_eq, bind_ok, use_of_eq, bind_ok]
    change _ = ok (!isOk (s.caps.lookupFor (refOf o) (handleOf (entryRefOf a.source.entry))
      (sourceKindOf a.source.kind).use), t, putBack t)
    rcases looked_up hU h o (handleIn a.source.entry) hk hn with ⟨_, hx, hy⟩ | ⟨_, hx, hy⟩ <;>
      rw [← hh, hy] <;> exact (congrArg (Aeneas.Std.bind · _) hx).trans (bind_ok _ _)

theorem is_within_eq (g : capabilities.EntryRef) (x : Option capabilities.EntryRef) :
    waits.is_within T t g x = ok (withinIn s g x, t, putBack t) := by
  cases x with
  | none => rw [withinIn, Option.any_none, Bool.and_false]; rfl
  | some e => rw [waits.is_within, tables_in_subtree_eq hU g e h, bind_ok]; rfl

end Answers

/-! ## The scan -/

/-- A loop from `i` to `n` that lends the table `t` to a call in each round: `x` is the state of
the code, with the backward function `b` and what `f` changes. At the end `b` counts as at first. -/
theorem loop_lent {σ τ β γ : Type} {body : τ → Result (ControlFlow τ β)} {n : Nat} (hn : n ≤ 256)
    (t : objects.ObjectTable) (x : (objects.ObjectTable → γ) → σ → Usize → τ) (f : σ → Nat → σ)
    (out : (objects.ObjectTable → γ) → σ → β)
    (step : ∀ b a i, i.val < n → body (x b a i) =
      ok (.cont (x (fun u => b (putBack t u)) (f a i.val) (scalarOf .Usize (i.val + 1)))))
    (stop : ∀ b a i, n ≤ i.val → body (x b a i) = ok (.done (out b a)))
    (same : ∀ b a, out (fun u => b (putBack t u)) a = out b a)
    (b : objects.ObjectTable → γ) (a : σ) (i : Usize) :
    loop body (x b a i) = ok (out b ((List.range' i.val (n - i.val)).foldl f a)) := by
  obtain ⟨h1, h2⟩ := loop_each hn (fun (s : (objects.ObjectTable → γ) × σ) i => x s.1 s.2 i)
    (fun s => ∀ a, out s.1 a = out b a) (fun s k => (fun u => s.1 (putBack t u), f s.2 k))
    (fun s => out s.1 s.2)
    (fun s i hs hi => ⟨step s.1 s.2 i hi, fun a => (same s.1 a).trans (hs a)⟩)
    (fun s i _ hi => stop s.1 s.2 i hi) (s := (b, a)) (fun _ => rfl) i
  refine h1.trans ?_
  rw [h2, foldl_pair (f := fun (b : objects.ObjectTable → γ) (_ : Nat) u => b (putBack t u))]

section Scan

variable (hU : Usize64) (h : Caps.Stored T t s.caps) (g : capabilities.EntryRef)
include hU h

/-- The loop of `scan` from the entry `i` on. -/
theorem scan_loop_eq (es : Std.Array (Option capabilities.EntryRef) 6#usize) (back)
    (a : Std.Array Bool 6#usize) (i : Usize) :
    waits.scan_loop back T t g es a i = ok (t.capacities, t.first, t.processes, t.threads,
      t.endpoints, t.notifications, t.device_grants, t.capability_tables, t.directory, t.counts,
      t.kernel, fill a i.val fun k => withinIn s g (es.val.getD k none),
      fun s s₁ s₂ s₃ s₄ s₅ => back { t with
        processes := s, threads := s₁, endpoints := s₂, notifications := s₃,
        device_grants := s₄, capability_tables := s₅ }) := by
  rw [waits.scan_loop]
  refine loop_lent (n := 6) (by decide) t (fun b (a : Std.Array Bool 6#usize) i => (b, t, a, i))
    (fun a k => a.set (scalarOf .Usize k) (withinIn s g (es.val.getD k none)))
    (fun b a => (t.capacities, t.first, t.processes, t.threads, t.endpoints, t.notifications,
      t.device_grants, t.capability_tables, t.directory, t.counts, t.kernel, a,
      fun s s₁ s₂ s₃ s₄ s₅ => b { t with
        processes := s, threads := s₁, endpoints := s₂, notifications := s₃,
        device_grants := s₄, capability_tables := s₅ }))
    (fun b a i hi => ?_) (fun b a i hi => ?_) (fun _ _ => rfl) back a i
  · have hl : i < 6#usize := hi
    simp only [waits.scan_loop.body, waits_scanned_eq, hl, read_getD es hl none,
      is_within_eq hU h, update_eq a hl, next_eq (show i.val < 256 by omega), bind_ok,
      uncurry_apply_pair, ↓reduceIte]
    rw [← eq_scalarOf (x := i) rfl]
    rfl
  · have hl : ¬i < 6#usize := Nat.not_lt.2 hi
    simp only [waits.scan_loop.body, waits_scanned_eq, hl, bind_ok, ↓reduceIte]

theorem scan_eq (es : Std.Array (Option capabilities.EntryRef) 6#usize) :
    let f := fun k => withinIn s g (es.val.getD k none)
    waits.scan T t g es =
      ok (Std.Array.make 6#usize [f 0, f 1, f 2, f 3, f 4, f 5], t, putBack t) := by
  intro f
  rw [waits.scan, scan_loop_eq hU h, bind_ok, ← fill_zero_six (Std.Array.repeat 6#usize false) f]
  rfl

end Scan

/-! ## The target of a signal -/

/-- `signalled` for all arguments: the object of the handle, or the reference if it resolves. -/
theorem signalled_eq (T : capabilities.Tables) (t : objects.ObjectTable) (x : waits.SignalTarget) :
    waits.signalled T t x = match x with
      | .Handle p hd => do
        let r ← capabilities.Tables.lookup T t p.process hd .Notification
          capabilities.Rights.SIGNAL
        ok (mapResult (·.object) refusedIn r, t, putBack t)
      | .Reference o => (do
        let r ← objects.table.ObjectTable.resolve t o .Notification
        ok (mapResult (fun _ => o) refusal r, t, putBack t)) := by
  cases x <;> refine congrArg (Aeneas.Std.bind _) (funext fun r => ?_) <;> cases r <;>
    simp only [found_eq, resolution_eq, mapResult, branch_ok, branch_err, from_residual_err,
      bind_ok] <;> rfl

/-- The target of a signal is refused alike by the code and the specification, or it is a present
notification. -/
theorem signalled_spec {w : waits.Waits} {wc : waits.WaitCopies} {ws : objects.WriteSet}
    {B : WriteSet} (hU : Usize64) (h : StateRepr w wc t ws B s) (x : waits.SignalTarget)
    (hx : match x with
      | .Handle _ _ => Caps.Stored T t s.caps
      | .Reference _ => SameLive t s .notification) :
    (∃ e, waits.signalled T t x = ok (.Err e, t, putBack t) ∧
      s.resolveSignal (signalTargetOf x) = .error (errorOf e)) ∨
    ∃ o, waits.signalled T t x = ok (.Ok o, t, putBack t) ∧
      s.resolveSignal (signalTargetOf x) = .ok o.slot.val ∧
      Present s.table .notification o.slot.val o := by
  rw [signalled_eq]
  cases x with
  | Handle p hd =>
    dsimp only [signalTargetOf, State.resolveSignal]
    rcases looked_up hU hx p.process hd (k := .Notification) (n := capabilities.Rights.SIGNAL)
      (u := .signal) rfl (by unfold capabilities.Rights.SIGNAL; rfl) with
      ⟨e, hl, hs⟩ | ⟨f, hl, hs⟩ <;>
      rw [hl, bind_ok, show s.caps.lookupFor (partyOf p).process _ _ = _ from hs]
    · exact .inl ⟨refusedIn e, rfl, congrArg _ (errorOf_refusedIn e).symm⟩
    · exact .inr ⟨f.object, rfl, congrArg _ (refOf_slot_toNat f.object), present_of_lookup hs rfl⟩
  | Reference o =>
    dsimp only [signalTargetOf, State.resolveSignal, State.resolveNotification]
    rcases resolved h (k := .Notification) rfl hx o with ⟨e, y, hr, hy, he⟩ | ⟨y, z, hr, hy, hp⟩ <;>
      rw [hr, bind_ok, show s.table.resolve (refOf o) .notification = _ from hy]
    · exact .inl ⟨refusal e, rfl, congrArg _ he.symm⟩
    · exact .inr ⟨o, rfl, congrArg _ (refOf_slot_toNat o), hp⟩

end Krepi.Proofs.Waits.Refinement.CodeLemmas
