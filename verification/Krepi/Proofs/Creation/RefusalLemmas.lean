module

public import Krepi.SpecProperties.Creation.Properties
import Mathlib.Util.CountHeartbeats

/-!
# Creation: lemmas about the injected fault

No check and no step of the write phase of an entry gives the injected fault, on any state
(`Clean`), and each entry reads its fault-injection point after all of them, so an armed
point takes the place of a success alone (`refusals_change_nothing`).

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
def Clean {α : Type} (x : Except Error α) : Prop := x ≠ .error .injectedFault

section Steps

variable {α β ε : Type}

private theorem clean_ok (a : α) : Clean (.ok a : Except Error α) := nofun

private theorem clean_pure (a : α) : Clean (pure a : Except Error α) := nofun

private theorem clean_error {e : Error} : Clean (.error e : Except Error α) ↔ e ≠ .injectedFault :=
  ⟨fun h he => h (he ▸ rfl), fun h he => h (Except.error.inj he)⟩

private theorem clean_throw {e : Error} : Clean (throw e : Except Error α) ↔ e ≠ .injectedFault :=
  clean_error

private theorem clean_bind {x : Except Error α} {f : α → Except Error β} (hx : Clean x)
    (hf : ∀ a, Clean (f a)) : Clean (x >>= f) := by
  rcases x with e | a
  · exact clean_error.2 (clean_error.1 hx)
  · exact hf a

private theorem clean_ite {c : Prop} [Decidable c] {x y : Except Error α} (hx : Clean x)
    (hy : Clean y) : Clean (if c then x else y) := by
  split <;> assumption

private theorem clean_map {x : Except Error α} {f : α → β} (hx : Clean x) : Clean (x.map f) := by
  rcases x with e | a
  · exact clean_error.2 (clean_error.1 hx)
  · exact clean_ok _

private theorem clean_mapError {x : Except ε α} {f : ε → Error} (hf : ∀ e, f e ≠ .injectedFault) :
    Clean (x.mapError f) := by
  rcases x with e | a
  · exact clean_error.2 (hf e)
  · exact clean_ok a

private theorem clean_both {x : Except Error α} {y : Except Error β} (hx : Clean x)
    (hy : Clean y) : Clean (both x y) := by
  rcases x with e | a <;> rcases y with f | b
  · refine clean_error.2 ?_
    unfold Error.first
    split
    · exact clean_error.1 hy
    · exact clean_error.1 hx
  · exact clean_error.2 (clean_error.1 hx)
  · exact clean_error.2 (clean_error.1 hy)
  · exact clean_ok _

private theorem clean_forM {f : α → Except Error PUnit} (hf : ∀ a, Clean (f a)) :
    ∀ l : List α, Clean (l.forM f)
  | [] => clean_pure _
  | a :: l => show Clean (f a >>= fun _ => l.forM f) from
    clean_bind (hf a) fun _ => clean_forM hf l

end Steps

/-! ## The errors of the other components -/

private theorem ofObject_ne (e : Objects.ObjectError) : Error.ofObject e ≠ .injectedFault := by
  cases e <;> nofun

private theorem ofCapability_ne (e : Capabilities.CapabilityError) :
    Error.ofCapability e ≠ .injectedFault := by
  cases e with
  | object e => exact ofObject_ne e
  | _ => nofun

private theorem ofSegment_ne (e : Loader.Error) : Error.ofSegment e ≠ .injectedFault := by
  cases e <;> nofun

private theorem ofCommit_ne (x : UInt64) (e : Loader.Error) :
    Error.ofCommit x e ≠ .injectedFault := by
  unfold Error.ofCommit
  split
  · split <;> nofun
  · nofun
  · exact ofSegment_ne _

private theorem ofLedger_ne (e : BudgetLedger.StepError) : Error.ofLedger e ≠ .injectedFault := by
  cases e <;> nofun

/-! ## The checks of the component -/

section Checks

variable (c : Core) (p : ObjectRef)

private theorem clean_checkSlot (i : UInt64) : Clean (c.checkSlot i) :=
  clean_ite (clean_ok _) (clean_error.2 nofun)

private theorem clean_checkOwn (f : Capabilities.Found) : Clean (checkOwn p f) :=
  clean_ite (clean_ok _) (clean_error.2 nofun)

private theorem clean_lookup (h : UInt64) (u : Capabilities.Use) :
    Clean ((c.caps.state.lookupFor p h u).mapError .ofCapability) :=
  clean_mapError ofCapability_ne

private theorem clean_checkTargets (i j : UInt64) : Clean (c.checkTargets p i j) :=
  clean_bind (clean_mapError ofCapability_ne) fun _ => clean_mapError ofCapability_ne

private theorem clean_checkShares (l : Objects.Limits) : Clean (c.checkShares p l) :=
  clean_bind (clean_mapError ofObject_ne) fun _ =>
    clean_forM (fun _ => clean_mapError ofObject_ne) _

private theorem clean_choosePool (q : Objects.Pool) : Clean (c.choosePool q) :=
  clean_mapError ofObject_ne

private theorem clean_chooseAsid : Clean c.chooseAsid := by
  unfold Core.chooseAsid
  split
  · exact clean_ok _
  · exact clean_ite (clean_error.2 nofun) (clean_error.2 nofun)

private theorem clean_checkDepth (x : Nat × Capabilities.Entry) : Clean (c.checkDepth p x) :=
  clean_mapError ofCapability_ne

private theorem clean_checkObject (k : Objects.SimpleKind) (i : UInt64) :
    Clean (c.checkObject p k i) :=
  clean_bind (clean_mapError ofCapability_ne) fun _ =>
    clean_bind (clean_bind (clean_mapError ofObject_ne) fun _ => clean_mapError ofObject_ne)
      fun _ => clean_bind (clean_choosePool c _) fun _ => clean_pure _

private theorem clean_makeObject (k : Objects.SimpleKind) (i : UInt64) :
    Clean (c.makeObject p k i) :=
  clean_bind (clean_mapError nofun) fun _ => clean_pure _

private theorem clean_lookupSources : ∀ gs : List Grant, Clean (c.lookupSources p gs)
  | [] => clean_ok _
  | _ :: gs => clean_map (clean_both (clean_mapError ofCapability_ne) (clean_lookupSources gs))

private theorem clean_raise {α : Type} (x : Except Error α) {e : Error} (he : e ≠ .injectedFault) :
    Clean (raise x e) := by
  unfold raise
  split
  · exact clean_ite (clean_error.2 he) (clean_ok _)
  · exact clean_ok _

private theorem clean_requeue (t : ObjectRef) (now : UInt64) : Clean (c.requeue t now) := by
  unfold Core.requeue
  split
  · exact clean_ite (clean_bind (clean_mapError ofLedger_ne) fun _ => clean_pure _) (clean_pure _)
  · exact clean_pure _

private theorem clean_makeChild (t : ObjectRef) (k : Checked) (a : BudgetLedger.PerClass UInt64)
    (now : UInt64) : Clean (c.makeChild p t k a now) :=
  clean_bind (clean_mapError nofun) fun _ => clean_bind (clean_requeue c t now) fun _ =>
    clean_bind (clean_mapError ofLedger_ne) fun _ => clean_pure _

private theorem clean_checkRequest (r : Request) : Clean (c.checkRequest r) := by
  refine clean_bind (clean_checkSlot c _) fun _ => clean_bind (clean_checkSlot c _) fun _ => ?_
  dsimp only
  split
  · exact clean_error.2 nofun
  split
  · exact clean_error.2 nofun
  split
  · refine clean_bind (clean_checkSlot c _) fun _ => ?_
    exact clean_ite (clean_checkSlot c _) (clean_pure _)
  · exact clean_ite (clean_checkSlot c _) (clean_pure _)

private theorem clean_makeRoot (m l : UInt64) (n : Nat) (now : UInt64) :
    Clean (c.makeRoot m l n now) := by
  refine clean_bind (clean_chooseAsid c) fun _ => ?_
  dsimp only
  split
  · exact clean_error.2 nofun
  · exact clean_bind (clean_mapError nofun) fun _ =>
      clean_bind (clean_mapError ofLedger_ne) fun _ => clean_pure _

end Checks

section Entries

variable (s : State) (p : ObjectRef)

private theorem clean_beginChecks (c r1 r2 r3 im : UInt64) :
    Clean (s.spawnBeginChecks p c r1 r2 r3 im) := by
  unfold State.spawnBeginChecks
  dsimp only
  split
  · exact clean_error.2 nofun
  refine clean_bind (clean_checkRequest _ _) fun _ => clean_bind (clean_both (clean_lookup _ _ _ _)
    ?_) fun _ => clean_bind (clean_checkOwn _ _) fun _ => ?_
  · unfold imagePlan
    split
    · exact clean_ite (clean_ok _) (clean_error.2 nofun)
    · exact clean_error.2 nofun
  · split
    · exact clean_error.2 nofun
    · exact clean_bind (clean_checkTargets _ _ _ _) fun _ =>
        clean_bind (clean_checkShares _ _ _) fun _ => clean_pure _

private theorem clean_grantChecks (h r i : UInt64) : Clean (s.spawnGrantChecks p h r i) := by
  unfold State.spawnGrantChecks
  dsimp only
  split
  · exact clean_error.2 nofun
  refine clean_bind (clean_checkSlot _ _) fun _ =>
    clean_bind (clean_mapError ofCapability_ne) fun _ => ?_
  split
  · split
    · exact clean_error.2 nofun
    split
    · exact clean_error.2 nofun
    exact clean_bind (clean_checkDepth _ _ _) fun _ => clean_pure _
  · exact clean_error.2 nofun

private theorem clean_commitChecks (d : ClassDecoding) (t : ObjectRef) (a : CommitArguments) :
    Clean (s.spawnCommitChecks d p t a) := by
  unfold State.spawnCommitChecks
  dsimp only
  split; rotate_left
  · exact clean_error.2 nofun
  split
  · exact clean_error.2 nofun
  refine clean_bind (clean_raise _ nofun) fun _ => clean_bind (clean_both (clean_lookup _ _ _ _)
    (clean_lookupSources _ _ _)) fun _ => clean_bind (clean_checkOwn _ _) fun _ => ?_
  split; rotate_left
  · exact clean_error.2 nofun
  refine clean_bind (clean_raise _ nofun) fun _ => clean_bind (clean_raise _ nofun) fun _ =>
    clean_bind (clean_checkTargets _ _ _ _) fun _ => clean_bind (clean_checkShares _ _ _) fun _ =>
      clean_bind (clean_mapError (ofCommit_ne _)) fun _ => ?_
  split
  · exact clean_error.2 nofun
  exact clean_bind (clean_ite (clean_error.2 nofun) (clean_ok _)) fun _ =>
    clean_bind (clean_ite (clean_ok _) (clean_error.2 nofun)) fun _ =>
      clean_bind (clean_choosePool _ _) fun _ => clean_bind (clean_choosePool _ _) fun _ =>
        clean_bind (clean_chooseAsid _) fun _ =>
          clean_bind (clean_ite (clean_ok _) (clean_error.2 nofun)) fun _ =>
            clean_bind (clean_forM (fun _ => clean_checkDepth _ _ _) _) fun _ => clean_pure _

private theorem clean_acknowledge : Clean (s.acknowledge p) := by
  unfold State.acknowledge
  dsimp only
  split
  · exact clean_error.2 nofun
  split; rotate_left
  · exact clean_error.2 nofun
  split
  · exact clean_pure _
  split
  · exact clean_pure _
  · exact clean_pure _
  · exact clean_error.2 nofun

end Entries

/-! ## The injected fault is last -/

section Last

variable {α β : Type}

private theorem faults_end (a : α) : FaultsLast fun armed =>
    if armed = true then throw Error.injectedFault else pure a :=
  ⟨rfl, nofun⟩

private theorem faults_bind {x : Except Error α} {f : α → Bool → Except Error β} (hx : Clean x)
    (hf : ∀ a, FaultsLast (f a)) : FaultsLast fun armed => x >>= fun a => f a armed := by
  rcases x with e | a
  · exact ⟨rfl, clean_error.2 (clean_error.1 hx)⟩
  · exact hf a

private theorem faults_map {r : Bool → Except Error α} (f : α → β) (h : FaultsLast r) :
    FaultsLast fun armed => (r armed).map f := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, clean_map h2⟩
  dsimp only
  rw [h1]
  cases r false <;> rfl

end Last

/-- `RefusalChangesNothing` holds. -/
theorem refusals_change_nothing : RefusalChangesNothing := by
  refine fun s => ⟨fun p c t i => ?_, fun p c i => ?_, fun p c r1 r2 r3 im => ?_, fun p g => ?_,
    fun p h r i => ?_, fun d p t a now => ?_, fun p => ?_, fun m plan now => ?_,
    clean_acknowledge s⟩
  · refine faults_map _ (faults_bind ?_ fun f => faults_bind (clean_makeObject _ _ _ _) fun _ =>
      faults_end _)
    exact clean_bind (clean_checkSlot _ _) fun _ => clean_bind (clean_both (clean_lookup _ _ _ _)
      (clean_lookup _ _ _ _)) fun _ => clean_bind (clean_checkOwn _ _) fun _ =>
        clean_bind (clean_ite (clean_ok _) (clean_error.2 nofun)) fun _ =>
          clean_bind (clean_checkObject _ _ _ _) fun _ => clean_pure _
  · refine faults_map _ (faults_bind ?_ fun f => faults_bind (clean_makeObject _ _ _ _) fun _ =>
      faults_end _)
    exact clean_bind (clean_checkSlot _ _) fun _ => clean_bind (clean_lookup _ _ _ _) fun _ =>
      clean_bind (clean_checkOwn _ _) fun _ => clean_checkObject _ _ _ _
  · exact faults_bind (clean_beginChecks _ _ _ _ _ _ _) fun _ => faults_end _
  · exact faults_bind (clean_mapError ofSegment_ne) fun _ => faults_end _
  · exact faults_bind (clean_grantChecks _ _ _ _ _) fun _ => faults_end _
  · exact faults_bind (clean_commitChecks _ _ _ _ _) fun _ =>
      faults_bind (clean_makeChild _ _ _ _ _ _) fun _ => faults_end _
  · by_cases hs : (s.recordAt p).staging.isNone = true
    · rw [show s.spawnAbort p = fun _ => .error .notStaged from
        funext fun _ => by rw [State.spawnAbort, ite_eq_left hs]; rfl]
      exact ⟨rfl, nofun⟩
    · rw [show s.spawnAbort p = fun armed =>
          if armed = true then throw .injectedFault else pure (s.setRecord p .empty) from
        funext fun armed => by rw [State.spawnAbort, ite_eq_right hs]; cases armed <;> rfl]
      exact faults_end _
  · refine faults_bind ?_ fun _ => faults_bind (clean_makeRoot _ _ _ _ _) fun _ => faults_end _
    unfold State.bootRootChecks
    dsimp only
    split
    · exact clean_error.2 nofun
    · exact clean_ite (clean_error.2 nofun) (clean_pure _)

end Krepi.Proofs.Creation.RefusalLemmas
