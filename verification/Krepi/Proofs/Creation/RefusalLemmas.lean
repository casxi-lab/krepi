module

public import Krepi.SpecProperties.Creation.Properties
import Mathlib.Util.CountHeartbeats

/-!
# Creation: the injected fault

No check and no step of the write phase of an entry gives the injected fault, on any state,
and each of the eight entries with a fault-injection point reads it after all of them, so an
armed point takes the place of a success alone (`refusals_change_nothing`).

Mathlib is imported so that the gate counts the heartbeats of each theorem.
-/

@[expose] public section

namespace Krepi.Proofs.Creation.RefusalLemmas

open Krepi.Spec
open Krepi.Spec.Creation
open Krepi.Spec.Objects (ObjectRef)
open Krepi.SpecProperties.Creation

/-! ## Checks that never give the injected fault -/

/-- `x` is not the injected fault. -/
private def Clean {α : Type} (x : Except Error α) : Prop := x ≠ .error .injectedFault

variable {α β ε : Type} {x : Except Error α}

@[local simp] private theorem clean_ok (a : α) : Clean (.ok a : Except Error α) := nofun

@[local simp] private theorem clean_pure (a : α) : Clean (pure a : Except Error α) := nofun

@[local simp] private theorem clean_error {e : Error} :
    Clean (.error e : Except Error α) ↔ e ≠ .injectedFault :=
  ⟨fun h he => h (he ▸ rfl), fun h he => h (Except.error.inj he)⟩

@[local simp] private theorem clean_throw {e : Error} :
    Clean (throw e : Except Error α) ↔ e ≠ .injectedFault := clean_error

@[local simp] private theorem clean_bind {f : α → Except Error β} :
    Clean (x >>= f) ↔ Clean x ∧ ∀ a, x = .ok a → Clean (f a) := by
  rcases x with e | a
  · exact (clean_error.trans clean_error.symm).trans ⟨fun h => ⟨h, nofun⟩, And.left⟩
  · exact ⟨fun h => ⟨clean_ok a, fun _ e => Except.ok.inj e ▸ h⟩, fun h => h.2 a rfl⟩

@[local simp] private theorem clean_map {f : α → β} : Clean (x.map f) ↔ Clean x :=
  (clean_bind (f := fun a => .ok (f a))).trans ⟨And.left, fun h => ⟨h, fun _ _ => clean_ok _⟩⟩

@[local simp] private theorem clean_fmap {f : α → β} : Clean (f <$> x) ↔ Clean x := clean_map

@[local simp] private theorem clean_ite {c : Prop} [Decidable c] {y : Except Error α} :
    Clean (if c then x else y) ↔ (c → Clean x) ∧ (¬c → Clean y) := by
  split <;> simp_all

@[local simp] private theorem clean_mapError {x : Except ε α} {f : ε → Error}
    (hf : ∀ e, f e ≠ .injectedFault) : Clean (x.mapError f) := by
  rcases x with e | a
  · exact clean_error.2 (hf e)
  · exact clean_ok a

@[local simp] private theorem clean_both {y : Except Error β} (hx : Clean x) (hy : Clean y) :
    Clean (both x y) := by
  rcases x with e | a <;> rcases y with f | b <;> simp_all [both, Error.first]
  split <;> assumption

@[local simp] private theorem clean_forM {f : α → Except Error PUnit} (hf : ∀ a, Clean (f a)) :
    ∀ l : List α, Clean (forM l f)
  | [] => clean_pure _
  | a :: l => show Clean (f a >>= fun _ => forM l f) from
    clean_bind.2 ⟨hf a, fun _ _ => clean_forM hf l⟩

@[local simp] private theorem ofObject_ne (e : Objects.ObjectError) :
    Error.ofObject e ≠ .injectedFault := by
  cases e <;> simp [Error.ofObject]

@[local simp] private theorem ofCapability_ne (e : Capabilities.CapabilityError) :
    Error.ofCapability e ≠ .injectedFault := by
  cases e <;> simp [Error.ofCapability]

@[local simp] private theorem ofSegment_ne (e : Loader.Error) :
    Error.ofSegment e ≠ .injectedFault := by
  cases e <;> simp [Error.ofSegment]

@[local simp] private theorem ofCommit_ne (x : UInt64) (e : Loader.Error) :
    Error.ofCommit x e ≠ .injectedFault := by
  cases e <;> simp [Error.ofCommit]
  split <;> simp

@[local simp] private theorem ofLedger_ne (e : BudgetLedger.StepError) :
    Error.ofLedger e ≠ .injectedFault := by
  cases e <;> simp [Error.ofLedger]

attribute [local simp] Core.checkSlot Core.lookupCreate Core.lookupThread Core.lookupSource
  checkOwn Core.checkThreadAlive Core.checkTarget Core.checkTargets Core.recordOf Core.checkItem
  Core.checkShares Core.checkClasses Core.checkAmounts Core.choosePool Core.checkFrames
  Core.checkObject Core.makeObject

@[local simp] private theorem clean_checkDepth (c : Core) (p : ObjectRef)
    (x : Nat × Capabilities.Entry) : Clean (c.checkDepth p x) :=
  clean_mapError ofCapability_ne

@[local simp] private theorem clean_chooseAsid (c : Core) : Clean c.chooseAsid := by
  unfold Core.chooseAsid
  split <;> simp

@[local simp] private theorem clean_lookupSources (c : Core) (p : ObjectRef) :
    ∀ gs : List Grant, Clean (c.lookupSources p gs)
  | [] => clean_ok _
  | _ :: gs => clean_map.2 (clean_both (by simp) (clean_lookupSources c p gs))

@[local simp] private theorem clean_raise {e : Error} (he : e ≠ .injectedFault) :
    Clean (raise x e) := by
  unfold raise
  split <;> simp [he]

@[local simp] private theorem clean_requeue (c : Core) (t : ObjectRef) (now : UInt64) :
    Clean (c.requeue t now) := by
  unfold Core.requeue
  split <;> simp

@[local simp] private theorem clean_imagePlan (d : List DirectoryEntry) (i : UInt64) :
    Clean (imagePlan d i) := by
  unfold imagePlan
  split <;> simp

private theorem clean_commitChecks (s : State) (d : ClassDecoding) (p t : ObjectRef)
    (a : CommitArguments) : Clean (s.spawnCommitChecks d p t a) := by
  unfold State.spawnCommitChecks
  dsimp only
  split; rotate_left
  · simp
  simp
  intros
  split <;> simp

/-! ## The injected fault is last -/

private theorem faults_end (a : α) : FaultsLast fun armed =>
    if armed = true then throw Error.injectedFault else pure a :=
  ⟨rfl, nofun⟩

private theorem faults_bind {f : α → Bool → Except Error β} (hx : Clean x)
    (hf : ∀ a, FaultsLast (f a)) : FaultsLast fun armed => x >>= fun a => f a armed := by
  rcases x with e | a
  · exact ⟨rfl, clean_error.2 (clean_error.1 hx)⟩
  · exact hf a

private theorem faults_map {r : Bool → Except Error α} (f : α → β) (h : FaultsLast r) :
    FaultsLast fun armed => (r armed).map f := by
  refine ⟨?_, clean_map.2 h.2⟩
  dsimp only
  rw [h.1]
  cases r false <;> rfl

/-- `RefusalChangesNothing` holds. -/
theorem refusals_change_nothing : RefusalChangesNothing := by
  refine fun s => ⟨fun p c t i => ?_, fun p c i => ?_, fun p c r1 r2 r3 im => ?_, fun p g => ?_,
    fun p h r i => ?_, fun d p t a now => ?_, fun p => ?_, fun m plan now => ?_, fun p => ?_⟩
  · refine faults_map _ (faults_bind ?_ fun f => faults_bind (by simp) fun _ => faults_end _)
    simp [Core.createEndpointChecks]
  · refine faults_map _ (faults_bind ?_ fun f => faults_bind (by simp) fun _ => faults_end _)
    simp [Core.createNotificationChecks]
  · refine faults_bind ?_ fun _ => faults_end _
    simp [State.spawnBeginChecks, Core.checkRequest]
  · exact faults_bind (by simp) fun _ => faults_end _
  · refine faults_bind ?_ fun _ => faults_end _
    simp [State.spawnGrantChecks]
    intros
    split <;> simp
  · refine faults_bind (clean_commitChecks _ _ _ _ _) fun _ => faults_bind ?_ fun _ => faults_end _
    simp [Core.makeChild]
  · by_cases hs : (s.recordAt p).staging.isNone = true
    · rw [show s.spawnAbort p = fun _ => .error .notStaged from
        funext fun _ => by rw [State.spawnAbort, ite_eq_left hs]; rfl]
      exact ⟨rfl, nofun⟩
    · rw [show s.spawnAbort p = fun armed =>
          if armed = true then throw .injectedFault else pure (s.setRecord p .empty) from
        funext fun armed => by rw [State.spawnAbort, ite_eq_right hs]; cases armed <;> rfl]
      exact faults_end _
  · refine faults_bind ?_ fun _ => faults_bind ?_ fun _ => faults_end _
    · simp [State.bootRootChecks]
    · simp [Core.makeRoot]
  · show Clean _
    simp [State.acknowledge]
    intros
    repeat' split
    all_goals simp

end Krepi.Proofs.Creation.RefusalLemmas
