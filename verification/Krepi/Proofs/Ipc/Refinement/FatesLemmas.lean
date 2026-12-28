module

public import Krepi.Proofs.Ipc.Refinement.EndFatesLemmas
public import Krepi.Proofs.Ipc.Refinement.TransactEntryLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Ipc.CallFrameLemmas
import Krepi.Proofs.Ipc.CapsKeptLemmas
import Krepi.Proofs.Ipc.PropStepLemmas
import Krepi.Proofs.Ipc.StepFrameLemmas
import Krepi.Proofs.Ipc.Refinement.LedgerPartLemmas
import Krepi.Proofs.Ipc.Refinement.PathSpecLemmas
import Krepi.Proofs.Ipc.Refinement.TransactPremiseLemmas
import Krepi.Proofs.Ipc.Refinement.ViewSpecLemmas

/-!
# IPC: the wait and the saved context of each thread

What the write-back of a completed wait does to the saved contexts (`written_stays`,
`written_handed`), joined with what an entry leaves in the thread slots of the state:

- `fates_of_end`: the end of one wait by an entry that begins none;
- `call_fates`: a call that blocks;
- `refused_fates`: the calls that a receive refuses, each written back by itself.
-/

@[expose] public section

open Aeneas Aeneas.Std
open KrepiGen.Ipc
open Krepi.Spec.Ipc
open Krepi.Statements Krepi.Statements.Ipc
open Krepi.Statements.Ipc.Objects (refOf)
open Krepi.Proofs.Ipc.IpcDeliverLemmas (reads_of_threadsKept)
open Krepi.Proofs.Ipc.IpcStateLemmas Krepi.Proofs.Ipc.QueueLemmas
open Krepi.Proofs.Ipc.Refinement.EndFatesLemmas
open Krepi.Proofs.Ipc.Refinement.ObjectsLemmas (exc_ok_bind refOf_slot_toNat)
open Krepi.Proofs.Ipc.Refinement.RelationLemmas
open Krepi.Proofs.Ipc.Refinement.SpecLemmas
open Krepi.Proofs.Ipc.Refinement.TransactEntryLemmas
open Krepi.Proofs.Ipc.Refinement.TransactPremiseLemmas

namespace Krepi.Proofs.Ipc.Refinement.FatesLemmas

variable {own : Homes} {o : Op} {env : Env} {x x' y : Values} {s s' z : State}

/-! ## The saved contexts -/

section Contexts

variable {bounds : context.Bounds} {codes : ipc.Codes} {d : Option waits.Completion}
  {l l' : Slice context.Context}

private theorem context_kept {i : Nat} (hl : l'.val.length = l.val.length)
    (h : ∀ y, l.val[i]? = some y → l'.val[i]? = some y) : l'.val[i]? = l.val[i]? := by
  cases hi : l.val[i]? with
  | some y => exact h y hi
  | none => rw [List.getElem?_eq_none_iff] at hi ⊢; rw [hl]; exact hi

/-- A context whose thread does not have the completed wait stays. -/
theorem written_stays (h : ContextsWritten bounds codes d l l') {i : Nat}
    (hi : ∀ e, d = some e → e.thread.slot.val ≠ i) : l'.val[i]? = l.val[i]? :=
  context_kept h.1 fun y hy => by
    have h := h.2 i y hy
    cases d with
    | none => exact h
    | some e => exact (ite_eq_right (hi e rfl)).mp h

theorem written_none (h : ContextsWritten bounds codes none l l') : l' = l :=
  Slice.ext _ _ (List.ext_getElem? fun _ => written_stays h nofun)

/-- The context of the thread of the completed wait holds its outcome. -/
theorem written_handed {e : waits.Completion} {i : Nat}
    (h : ContextsWritten env.bounds env.codes (some e) x.contexts x'.contexts)
    (hf : e.form = .Six) (ht : refOf e.thread = s.threadRef i) (hi : e.thread.slot.val = i) :
    Handed env x x' s i e.outcome := fun y hy => by
  obtain ⟨y', h1, h2⟩ := (ite_eq_left hi).mp (h.2 i y hy)
  obtain ⟨t, _, _⟩ := e
  cases hf
  exact ⟨t, y', ht, h1, h2⟩

end Contexts

/-! ## The end of one wait -/

/-- The wait of `c` ends, with the results that the write set hands over. -/
private theorem ends_of {c : Nat} {r : Results} {d : Option waits.Completion} {u : ThreadSlot}
    (hf : s.InFlight c) (hr : s'.threadRef = s.threadRef) (hu : s'.threadAt c = u)
    (hk : u.wait.kind = .none) (hg : u.wait.generation = (s.waitAt c).generation)
    (hv : u.results = some r) (ho : o.cancels = false) (hH : HandsOver s s' c true d)
    (hC : ContextsWritten env.bounds env.codes d x.contexts x'.contexts) :
    Ends o env x x' s s' c := by
  subst hu
  refine ⟨congrFun hr c, hf, hk, hg, ?_⟩
  simp only [ho, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨hs, hd, hR⟩ := hH
  cases d with
  | none => cases hs
  | some e =>
    obtain ⟨h1, h2, h3⟩ := hR
    have he := hd e rfl
    rw [he] at h2 h3
    exact ⟨e.outcome, r, ((h3 c).trans (ite_eq_left rfl)).symm.trans hv, hv,
      written_handed hC h1 h2 he⟩

theorem stays_of {i : Nat} {u : ThreadSlot} (hr : s'.threadRef = s.threadRef)
    (hu : s'.threadAt i = u) (hk : u.wait.kind = (s.waitAt i).kind)
    (hg : u.wait.generation = (s.waitAt i).generation)
    (hc : x'.contexts.val[i]? = x.contexts.val[i]?) : Stays x x' s s' i :=
  ⟨by rw [ticket, ticket, hr, ← hk, ← hg, ← hu]; rfl, hc⟩

/-- An entry that ends the wait of `c` and begins none. -/
theorem fates_of_end {c : Nat} {r : Option Results} {p wake} {d : Option waits.Completion}
    (hE : EndsAt s s' c r p wake) (hH : HandsOver s s' c r.isSome d) (ho : o.cancels = !r.isSome)
    (hC : ContextsWritten env.bounds env.codes d x.contexts x'.contexts) (i : Nat) :
    Stays x x' s s' i ∨ Ends o env x x' s s' i := by
  by_cases hi : i = c
  · subst hi
    refine .inr ?_
    cases r with
    | some r => exact ends_of hE.flight hE.refs rfl hE.kind hE.gen hE.results ho hH hC
    | none =>
      refine ⟨congrFun hE.refs i, hE.flight, hE.kind, hE.gen, ?_⟩
      simp only [ho, Option.isSome_none, Bool.not_false, ↓reduceIte]
      cases d with
      | none => exact written_stays hC nofun
      | some _ => cases hH.1
  · obtain ⟨h1, h2, -⟩ := hE.other i hi
    exact .inl (stays_of hE.refs rfl h1 h2
      (written_stays hC fun e he h => hi (h.symm.trans (hH.2.1 e he))))

/-! ## The party -/

theorem gen_succ {g : UInt64} (h : g.toNat ≠ GENERATION_LIMIT) :
    (g + 1).toNat = g.toNat + 1 := by
  have := g.toNat_lt
  unfold GENERATION_LIMIT at h
  rw [UInt64.toNat_add, UInt64.toNat_one]
  omega

/-- A running thread has no wait of any kind. -/
theorem idle_of_runs (hR : Rests own x s) {v : ipc.Party} (hr : Runs s (partyOf v)) :
    (s.waitAt (partyOf v).thread.slot.toNat).kind = .none := by
  have hv : (partyOf v).thread.slot.toNat = v.thread.slot.val := refOf_slot_toNat _
  rw [hv]
  exact (((stateRepr_parts.1 hR.1).1.threads.at_ref hr.1).running
    (by rw [← hv, hr.2.2]; nofun)).2.2.2

theorem callsHold (hR : Rests own x s) : CallsHold s :=
  have ⟨_, h1, _, h2, _, h3, h4, _⟩ := hR.2.2.2.2.2.1
  ⟨sized_of_parts (stateRepr_parts.1 hR.1).1, h1, h2, h3, h4⟩

/-! ## The call -/

/-- A call that blocks begins the wait of its thread; delivered at once, it ends that of
the receiver, and queued, it may wake the bound thread from its wait set. -/
theorem call_fates {p : ipc.Party} {k dl now : U64} {m : Std.Array U64 2#usize}
    {t : Option ipc.Transfer} {sv : Bool} (hR : Rests own x s)
    (hG : Given own (.call p k m dl t sv now) env x s)
    (hE : Entered own (.call p k m dl t sv now) env x s (.returned (.Ok .Blocked)) y)
    (hr : s.call (partyOf p) (word64 k) (wordsOf m) (word64 dl) (t.map transferArgOf) sv
      (word64 now) = .ok (s', .blocked))
    (hC : ContextsWritten env.bounds env.codes y.wc.completion x.contexts x'.contexts) (i : Nat) :
    Stays x x' s s' i ∨ Begins x x' s s' i ∨ Ends (.call p k m dl t sv now) env x x' s s' i ∨
      Woken (.call p k m dl t sv now) env x x' s s' i := by
  have hs := hR.2.2.2
  obtain ⟨-, -, -, hP, -, -, hSB, -⟩ := hG
  have hP := runs_of_party hP
  have hi₀ := idle_of_runs hR hP
  have hz := (callsHold hR).sized
  have hD := hE.detail.2
  dsimp only at hD
  rw [hr] at hD
  obtain ⟨f, src, hf, hD⟩ := hD
  have hrf := (reads_of_threadsKept (StepFrameLemmas.call_framed hr).1).2.1
  obtain ⟨f', src', q, -, hf', -, -, -, h⟩ := IpcEntryLemmas.call_ok hr
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Except.ok.inj (hf.symm.trans hf'))
  have he := CallFrameLemmas.lookupCall_lt hf
  have hc := hz.threads ▸ lt_of_liveThread hP.1
  have hd := hP.2.1
  generalize hp : (partyOf p).thread.slot.toNat = c at *
  -- the thread that calls
  have hb : ∀ {u : ThreadSlot}, s'.threadAt c = u → u.wait.kind = .call →
      u.wait.generation = (s.waitAt c).generation + 1 →
      (s.waitAt c).generation.toNat ≠ GENERATION_LIMIT →
      (∀ e, y.wc.completion = some e → e.thread.slot.val ≠ c) → Begins x x' s s' c :=
    fun hu h1 h2 h3 h4 => ⟨congrFun hrf _, hi₀, .inl ((congrArg (·.wait.kind) hu).trans h1),
      by rw [State.waitAt, hu, h2, gen_succ h3], written_stays hC h4⟩
  rcases h with ⟨h, -⟩ | ⟨-, -, hg, ⟨v, hv, -, h⟩ | ⟨hv, h⟩⟩
  · -- an end at once does not block
    rw [call_eq] at hr
    generalize callChecks .. = u at hr
    rcases u with _ | ⟨_, _⟩
    · cases hr
    · simp only [exc_ok_bind] at hr
      rcases h with h | rfl
      · rw [ite_eq_left h] at hr; cases hr
      · split at hr <;> cases hr
  · -- at once
    rw [hv] at hD
    replace hD : HandsOver s s' v true y.wc.completion := hD
    obtain ⟨hk, -⟩ := receiver_waits hs hv
    have hvc : v ≠ c := fun h => by rw [h, hi₀] at hk; cases hk
    obtain ⟨_, res, -, -, -, -, hT⟩ := deliverAtOnce_view h hp rfl hc
      (PropStepLemmas.lt_length (.inr (by rw [hk]; nofun))) hvc (hz.endpoints ▸ he) hd
    by_cases h1 : i = c
    · have hT := (hT i).trans (ite_eq_left h1)
      subst h1
      exact .inr (.inl (hb hT rfl rfl hg fun e he h => hvc ((hD.2.1 e he).symm.trans h)))
    have hT := (hT i).trans (ite_eq_right h1)
    by_cases h2 : i = v
    · have hT := hT.trans (ite_eq_left h2)
      subst h2
      exact .inr (.inr (.inl (ends_of (.inr hk) hrf hT rfl rfl rfl rfl hD hC)))
    · exact .inl (stays_of hrf (hT.trans (ite_eq_right h2)) rfl rfl
        (written_stays hC fun e he h => h2 (h.symm.trans (hD.2.1 e he))))
  · -- queued
    rw [hv] at hD
    replace hD := hD.2
    have hq := queueOk_of_linked (hs.2.2.1.2.1.1 _ he)
    have hT := (queueCall_view h hp rfl hc (hz.endpoints ▸ he)
      (fun l hl => (queue_mem hq ((queue_last hq).2 l hl)).2) hd).2.2.2 i
    obtain ⟨b, hb₀⟩ : ∃ b, b = (s.endpointAt f.object.slot.toNat).bound := ⟨_, rfl⟩
    rw [← hb₀] at hT hD
    -- the completed wait, if any, is that of the bound thread
    have hw : ∀ e, y.wc.completion = some e →
        wokenBySet s f.object b = true ∧ e.thread.slot.val = b.slot.toNat := fun e h => by
      split at hD
      · obtain ⟨t, _, _, _, ht, -, -, -, h'⟩ := hD
        obtain rfl := Option.some.inj (h'.symm.trans h)
        exact ⟨by assumption, by rw [← ht, refOf_slot_toNat]⟩
      · cases hD.symm.trans h
    have hk : wokenBySet s f.object b = true →
        ∃ eps, (s.waitAt b.slot.toNat).kind = .waitSet eps ∧ f.object ∈ eps := fun hw => by
      unfold wokenBySet at hw
      split at hw
      · rename_i eps hk; exact ⟨eps, hk, by simpa using hw⟩
      · cases hw
    by_cases h1 : i = c
    · rw [ite_eq_left h1] at hT
      subst h1
      exact .inr (.inl (hb hT rfl rfl hg fun e he h => by
        obtain ⟨eps, hk, -⟩ := hk (hw e he).1
        rw [← (hw e he).2, h, hi₀] at hk; cases hk))
    rw [ite_eq_right h1] at hT
    by_cases h2 : i = b.slot.toNat ∧ wokenBySet s f.object b = true
    · rw [ite_eq_left h2] at hT
      rw [ite_eq_left h2.2] at hD
      obtain ⟨t, r, n, v, ht, hro, hn, hv, hD⟩ := hD
      obtain ⟨eps, hk, hm⟩ := hk h2.2
      subst hb₀
      -- the bound thread is live
      obtain ⟨-, -, -, -, -, ⟨sl, hsl⟩, -⟩ :=
        CapsKeptLemmas.lookupFor_entry hs.1.2.1 hs.2.1.1.1 (CapsKeptLemmas.lookupCall_ok hf).1
      have hr₀ := (endpoint_reads (s := s) (r := r) (by rw [hro]; exact congrArg isOk hsl)).1
      rw [← refOf_slot_toNat, hro] at hr₀
      have hl := (resolveThread_ok (liveThread_iff.1 (hSB _ he eps hk (hr₀ ▸ hm)))).2.2.1
      rw [hD] at hC
      exact .inr (.inr (.inr ⟨f.object, congrArg (·.toOption.map (·.1.object)) hf, h2.1, h2.2,
        congrFun hrf i, congrArg (·.wait.kind) hT, congrArg (·.wait.generation) hT, t, r, n, v,
        ht, hro, hn, hv, written_handed hC rfl (ht.trans (h2.1 ▸ hl.symm))
          ((hw _ hD).2.trans h2.1.symm)⟩))
    · rw [ite_eq_right h2] at hT
      exact .inl (stays_of hrf hT (by split <;> rfl) (by split <;> rfl)
        (written_stays hC fun e he h => h2 ⟨h.symm.trans (hw e he).2, (hw e he).1⟩))

/-! ## The calls that a receive refuses -/

/-- The calls that a receive refuses end with their errors, and every other wait stays. -/
theorem refused_fates (hR : Rests own x s) (hT : TransfersKept s) {i : Nat}
    (hi : i < s.table.capacity .endpoint) (ho : o.cancels = false)
    (hA : ContextsAfter env.bounds env.codes s (refusals s i s.threadCapacity).1 x.contexts
      x'.contexts) (hz : (refusals s i s.threadCapacity).2 = z) (j : Nat) :
    Stays x x' s z j ∨ Ends o env x x' s z j ∧
      ∃ e, (z.threadAt j).results = some (.status (.refused e)) := by
  have hH := callsHold hR
  obtain ⟨h1, h2, -⟩ := refusals_rest _ (rest_refl hH hi) (queue_length s i)
  have h3 := refusals_slots s.threadCapacity hH hi j
  dsimp only at h3
  rw [hz] at h1 h3
  have hr : z.threadRef = s.threadRef := threadRef_of_table (congrArg (·.objects) h1.caps)
  obtain ⟨g, ⟨k0, k, -⟩ | ⟨e, k0, k, k', r⟩⟩ := h3
  · exact .inl (stays_of hr rfl k g (context_kept hA.1 fun y hy => by
      have h := hA.2 j y hy
      rw [k0] at h; exact h))
  · obtain ⟨_, _, hl, -⟩ := List.lookup_eq_some_iff.1 k0
    have hm : (j, e) ∈ (refusals s i s.threadCapacity).1 := by rw [hl]; simp
    have hq := ((queueOk_of_linked (hH.queues.1 i hi)).queued j (by
      rw [h1.queue]; exact List.mem_append_left _ (List.mem_map_of_mem (f := (·.1)) hm))).1
    obtain ⟨v, hv, hn⟩ : ∃ v, resultsOf (.Refused v) = some (.status (.refused e)) ∧
        ∀ v' n, RefusedWith env.codes e v' n → v' = v ∧ n = codeFor env.codes (.Refused v) := by
      rcases (hT j (lt_of_call hR.2.2.2.1.1 (by rw [hq]; nofun)) hq).2 e (h2 _ hm) with rfl | rfl
      · exact ⟨.StaleReference, rfl, fun
          | _, _, .inl ⟨_, h⟩ => h
          | _, _, .inr ⟨h, _⟩ => nomatch h⟩
      · exact ⟨.LoanDepth, rfl, fun
          | _, _, .inr ⟨_, h⟩ => h
          | _, _, .inl ⟨h, _⟩ => nomatch h⟩
    refine .inr ⟨⟨congrFun hr j, .inl k, k', g, ?_⟩, e, r⟩
    simp only [ho, Bool.false_eq_true, ↓reduceIte]
    refine ⟨_, _, hv, r, fun y hy => ?_⟩
    have h := hA.2 j y hy
    rw [k0] at h
    obtain ⟨t, _, _, y', h1, h2, h3, h4⟩ := h
    obtain ⟨rfl, rfl⟩ := hn _ _ h2
    exact ⟨t, y', h1, h3, h4⟩

end Krepi.Proofs.Ipc.Refinement.FatesLemmas
