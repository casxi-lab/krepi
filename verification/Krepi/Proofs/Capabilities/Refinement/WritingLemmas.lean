module

public import Krepi.Proofs.Capabilities.Refinement.StateLemmas
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Capabilities.CapTableLemmas

/-!
# Capabilities: the writes on the copies

The functions of `placing.rs` that each make one write on a copy of the
buffer. Each has an equation on every path, `link_eq`, `write_eq`,
`restate_eq`, `remark_eq`, `charge_eq` and `credit_eq`, whose value is that of
a definition over two:

- `onEntry`, the copy of an entry changed, and `onLive`, the same with
  nothing to do for a reference that is none;
- `onRecord`, a quota entry on the record that a copy holds: the record
  replaced, or its error with the buffer as it was.

Without the copy, both give `InvalidState` and leave the buffer.

`run_link`, `run_write`, `run_restate`, `run_remark` give the state after the
write of a run, and `run_charge`, `run_credit` and `run_credit_kernel` relate
the end of a quota entry to that of the specification (`Ends`).

`all_staged_eq` gives the first error of the stages of a call.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Capabilities
open Krepi.Spec.Capabilities
open Krepi.Spec.Objects (Copy ObjectTable)
open Krepi.Statements Krepi.Statements.Capabilities
open Krepi.Statements.Capabilities.Objects (keyOf copyOf poolOf slotOf recordOf)
open Krepi.Proofs.Objects.Refinement
open Krepi.Proofs.Capabilities.CapTableLemmas

namespace Krepi.Proofs.Capabilities.Refinement

/-- What a write gives: its result and the buffer. -/
abbrev Written := core.result.Result Unit capabilities.CapabilityError × objects.WriteSet

/-- What a quota entry on a record gives. -/
abbrev Charged := core.result.Result Unit objects.ObjectError × objects.QuotaRecord

/-! ## The copy of an entry -/

section Functions

variable (ws : objects.WriteSet) (r : capabilities.EntryRef)
  (f : objects.CapabilityEntry → objects.CapabilityEntry)

/-- The words of the copy of the entry of `r` changed by `f`; `InvalidState` without that copy. -/
def onEntry : Written :=
  match heldEntry ws r.process.val r.slot.val with
  | some x => (.Ok (), putCopy ws (entryKey r) (.Entry (f x)))
  | none => (.Err (.Object .InvalidState), ws)

/-- The same, with nothing changed for a reference that is none. -/
def onLive : Written :=
  if (entryRefOf r).isNone then (.Ok (), ws) else onEntry ws r f

/-- `link`: `other` the link `field` of the entry of `r`. -/
def writeLink (field : capabilities.entry.EntryLink) (other : capabilities.EntryRef) :
    Written :=
  onLive ws r (relinkOf · field other)

/-- `remark`: `mark` the revocation mark of the entry of `r`. -/
def writeMark (mark : capabilities.RevocationMark) : Written := onLive ws r (setMarkIn · mark)

/-- `restate`: `state` the state of the entry of `r`. -/
def writeState (state : capabilities.EntryState) : Written := onEntry ws r (setStateIn · state)

/-- `write`: `e` in the place of the entry of `r`. -/
def writeEntry (e : capabilities.Entry) : Written := onEntry ws r fun _ => encodeIn e

theorem writing_entry_eq :
    objects.write_set.WriteSet.entry ws r.process (UScalar.cast .U32 r.slot) =
      ok (heldEntry ws r.process.val r.slot.val) := by
  rw [entry_eq, U16.cast_U32_val_eq]

theorem writing_set_eq (x : objects.CapabilityEntry) :
    objects.write_set.WriteSet.set_entry ws r.process (UScalar.cast .U32 r.slot) x =
      ok (if (heldEntry ws r.process.val r.slot.val).isSome then
        (.Ok (), putCopy ws (entryKey r) (.Entry x)) else (.Err .InvalidState, ws)) := by
  rw [set_entry_eq, U16.cast_U32_val_eq]; rfl

theorem link_eq (field : capabilities.entry.EntryLink) (other : capabilities.EntryRef) :
    capabilities.placing.link ws r field other = ok (writeLink ws r field other) := by
  unfold capabilities.placing.link writeLink onLive onEntry
  simp only [is_none_eq, writing_entry_eq, writing_set_eq, relink_eq, carried_eq, lift, bind_ok,
    capabilities.placing.NO_COPY]
  cases (entryRefOf r).isNone <;> cases heldEntry ws r.process.val r.slot.val <;> rfl

theorem remark_eq (mark : capabilities.RevocationMark) :
    capabilities.placing.remark ws r mark = ok (writeMark ws r mark) := by
  unfold capabilities.placing.remark writeMark onLive onEntry
  simp only [is_none_eq, writing_entry_eq, writing_set_eq, set_mark_eq, carried_eq, lift, bind_ok,
    capabilities.placing.NO_COPY]
  cases (entryRefOf r).isNone <;> cases heldEntry ws r.process.val r.slot.val <;> rfl

theorem restate_eq (state : capabilities.EntryState) :
    capabilities.placing.restate ws r state = ok (writeState ws r state) := by
  unfold capabilities.placing.restate writeState onEntry
  simp only [writing_entry_eq, writing_set_eq, set_state_eq, carried_eq, lift, bind_ok,
    capabilities.placing.NO_COPY]
  cases heldEntry ws r.process.val r.slot.val <;> rfl

theorem write_eq (e : capabilities.Entry) :
    capabilities.placing.write ws r e = ok (writeEntry ws r e) := by
  unfold capabilities.placing.write writeEntry onEntry
  simp only [writing_set_eq, encode_eq, carried_eq, lift, bind_ok]
  cases heldEntry ws r.process.val r.slot.val <;> rfl

end Functions

/-! ## The state after the write of an entry -/

variable {t : objects.ObjectTable} {ws₀ ws : objects.WriteSet}
  {staged changed : List Krepi.Spec.Objects.Key} {T : capabilities.Tables} {s : State}
  {r other : capabilities.EntryRef} {f : objects.CapabilityEntry → objects.CapabilityEntry}

/-- The write of a staged entry, whose words and value `f` and `E'` change alike. -/
theorem run_onEntry (h : Run t ws₀ staged changed T ws s) {p i : Nat}
    (hr : (entryRefOf r).key = .entry p i)
    (hk : keyOf (entryKey r) ∈ staged ∧ keyOf (entryKey r) ∈ changed) {E E' : Entry}
    (he : s.entry? p i = some E) (hf : ∀ x, EntryRepr x E → EntryRepr (f x) E') :
    ∃ ws', onEntry ws r f = (.Ok (), ws') ∧
      Run t ws₀ staged changed T ws' (s.setEntry p i E') := by
  have hr' : r.process.val = p ∧ (UScalar.cast .U32 r.slot : U32).val = i := by
    simp only [EntryRef.key, entryRefOf_process, entryRefOf_slot, word32_toNat, word16_toNat,
      Key.entry.injEq] at hr
    rwa [U16.cast_U32_val_eq]
  obtain ⟨rfl, rfl⟩ := hr'
  obtain ⟨x, hx, hv⟩ := heldEntry_of_run h (h.held hk.1) he
  have hx' : heldEntry ws r.process.val r.slot.val = some x := by
    rw [← hx, U16.cast_U32_val_eq]
  refine ⟨putCopy ws (entryKey r) (.Entry (f x)), by simp only [onEntry, hx'], ?_⟩
  exact run_putEntry h hk (by rw [he]; rfl) (hf x hv)

/-- The write of a link or of a mark, at a reference that is none or live. -/
theorem run_onLive (h : Run t ws₀ staged changed T ws s)
    (hr : (entryRefOf r).isNone = true ∨ s.live (entryRefOf r) = true)
    (hk : (entryRefOf r).isNone = true ∨
      keyOf (entryKey r) ∈ staged ∧ keyOf (entryKey r) ∈ changed)
    {g : Entry → Entry} (hf : ∀ x E, EntryRepr x E → EntryRepr (f x) (g E)) :
    ∃ ws', onLive ws r f = (.Ok (), ws') ∧
      Run t ws₀ staged changed T ws' (s.update (entryRefOf r) g) := by
  unfold onLive
  cases hn : (entryRefOf r).isNone with
  | true =>
    have hl : s.live (entryRefOf r) = false := by
      simp only [State.live, hn, Bool.not_true, Bool.false_and]
    rw [update_of_not_live g hl]
    exact ⟨ws, rfl, h⟩
  | false =>
    have hn' : ¬ (entryRefOf r).isNone = true := by rw [hn]; exact Bool.false_ne_true
    obtain ⟨E, hd, hu⟩ := update_of_live g (hr.resolve_left hn')
    rw [hu, ite_eq_right Bool.false_ne_true]
    exact run_onEntry h rfl (hk.resolve_left hn') hd fun x hx => hf x E hx

theorem run_link (h : Run t ws₀ staged changed T ws s) (field : capabilities.entry.EntryLink)
    (hr : (entryRefOf r).isNone = true ∨ s.live (entryRefOf r) = true)
    (hk : (entryRefOf r).isNone = true ∨
      keyOf (entryKey r) ∈ staged ∧ keyOf (entryKey r) ∈ changed) :
    ∃ ws', writeLink ws r field other = (.Ok (), ws') ∧ Run t ws₀ staged changed T ws'
      (s.update (entryRefOf r) (relinked field (entryRefOf other))) :=
  run_onLive h hr hk fun _ _ hx => relinkOf_repr hx field other

theorem run_remark (h : Run t ws₀ staged changed T ws s) (mark : capabilities.RevocationMark)
    (hr : (entryRefOf r).isNone = true ∨ s.live (entryRefOf r) = true)
    (hk : (entryRefOf r).isNone = true ∨
      keyOf (entryKey r) ∈ staged ∧ keyOf (entryKey r) ∈ changed) :
    ∃ ws', writeMark ws r mark = (.Ok (), ws') ∧ Run t ws₀ staged changed T ws'
      (s.update (entryRefOf r) ({ · with revocation := markOf mark })) :=
  run_onLive h hr hk fun _ _ hx => setMarkIn_repr hx mark

theorem run_restate (h : Run t ws₀ staged changed T ws s) (state : capabilities.EntryState)
    {p i : Nat} (hr : (entryRefOf r).key = .entry p i)
    (hk : keyOf (entryKey r) ∈ staged ∧ keyOf (entryKey r) ∈ changed) {E : Entry}
    (he : s.entry? p i = some E) :
    ∃ ws', writeState ws r state = (.Ok (), ws') ∧ Run t ws₀ staged changed T ws'
      (s.setEntry p i { E with state := entryStateOf state }) :=
  run_onEntry h hr hk he fun _ hx => setStateIn_repr hx state

theorem run_write (h : Run t ws₀ staged changed T ws s) {p i : Nat}
    (hr : (entryRefOf r).key = .entry p i)
    (hk : keyOf (entryKey r) ∈ staged ∧ keyOf (entryKey r) ∈ changed) {E₀ E : Entry}
    (he : s.entry? p i = some E₀) {e : capabilities.Entry} (hv : EntryVal e E) :
    ∃ ws', writeEntry ws r e = (.Ok (), ws') ∧
      Run t ws₀ staged changed T ws' (s.setEntry p i E) :=
  run_onEntry h hr hk he fun _ _ => encodeIn_repr hv

/-! ## The copy of a record -/

/-- The end of a quota entry on the record of `k`: its record in the copy, which `c` gives, or its
error with nothing changed. -/
def recorded (ws : objects.WriteSet) (k : objects.WriteKey) (y : Charged)
    (c : objects.QuotaRecord → objects.WriteCopy) : Written :=
  match y with
  | (.Ok _, r) => (.Ok (), putCopy ws k (c r))
  | (.Err e, _) => (.Err (ofObject e), ws)

/-- The quota entry `f` on the record that the copy under `k` holds: that of a slot, which keeps its
state and generation, or that of the kernel domain; `InvalidState` without one. -/
def onRecord (ws : objects.WriteSet) (k : objects.WriteKey) (f : objects.QuotaRecord → Charged) :
    Written :=
  match heldCopy ws (keyOf k) with
  | some (.Slot sl) => recorded ws k (f sl.record) fun r => .Slot ⟨sl.state, sl.generation, r⟩
  | some (.Record r) => recorded ws k (f r) .Record
  | _ => (.Err (.Object .InvalidState), ws)

instance writing_inhabited : Inhabited Charged := ⟨(.Ok (), objects.NO_USAGE)⟩

/-- `charge`: one capability slot, ordinary, to the process of slot `p`. -/
def writeCharge (ws : objects.WriteSet) (p : U32) : Written :=
  onRecord ws (.Slot .Process p) fun r =>
    valueOf (objects.quota.QuotaRecord.charge r .CapabilitySlots 1#u64 .Ordinary)

/-- `credit`: one of `item`, ordinary, to the record of `k`. -/
def writeCredit (ws : objects.WriteSet) (k : objects.WriteKey) (item : objects.QuotaItem) :
    Written :=
  onRecord ws k fun r => valueOf (objects.quota.QuotaRecord.credit r item 1#u64 .Ordinary)

theorem charge_eq (ws : objects.WriteSet) (p : U32) :
    capabilities.placing.charge ws p = ok (writeCharge ws p) := by
  unfold capabilities.placing.charge writeCharge onRecord
  have hv r : ∃ y, objects.quota.QuotaRecord.charge r .CapabilitySlots 1#u64 .Ordinary = ok y :=
    ⟨_, (eq_ok_valueOf (charge_spec r .CapabilitySlots 1#u64 .Ordinary)).1⟩
  simp only [record_eq, set_record_eq, heldRecord, bind_ok, capabilities.placing.NO_COPY]
  rcases heldCopy ws (keyOf (.Slot .Process p)) with _ | c
  · rfl
  cases c <;> simp only [Option.bind_some, recordOfCopy, copyWithRecord]
  · rename_i x
    obtain ⟨⟨_ | e, r'⟩, hy⟩ := hv x.record <;> simp only [hy, valueOf_ok, recorded, bind_ok,
      uncurry_apply_pair, carried_eq, carriedIn, branch_ok, branch_err, from_residual_err]
  · rename_i x
    obtain ⟨⟨_ | e, r'⟩, hy⟩ := hv x <;> simp only [hy, valueOf_ok, recorded, bind_ok,
      uncurry_apply_pair, carried_eq, carriedIn, branch_ok, branch_err, from_residual_err]

theorem credit_eq (ws : objects.WriteSet) (k : objects.WriteKey) (item : objects.QuotaItem) :
    capabilities.placing.credit ws k item = ok (writeCredit ws k item) := by
  unfold capabilities.placing.credit writeCredit onRecord
  have hv r : ∃ y, objects.quota.QuotaRecord.credit r item 1#u64 .Ordinary = ok y :=
    ⟨_, (eq_ok_valueOf (credit_spec r item 1#u64 .Ordinary)).1⟩
  simp only [record_eq, set_record_eq, heldRecord, bind_ok, capabilities.placing.NO_COPY]
  rcases heldCopy ws (keyOf k) with _ | c
  · rfl
  cases c <;> simp only [Option.bind_some, recordOfCopy, copyWithRecord]
  · rename_i x
    obtain ⟨⟨_ | e, r'⟩, hy⟩ := hv x.record <;> simp only [hy, valueOf_ok, recorded, bind_ok,
      uncurry_apply_pair, carried_eq, carriedIn, branch_ok, branch_err, from_residual_err]
  · rename_i x
    obtain ⟨⟨_ | e, r'⟩, hy⟩ := hv x <;> simp only [hy, valueOf_ok, recorded, bind_ok,
      uncurry_apply_pair, carried_eq, carriedIn, branch_ok, branch_err, from_residual_err]

/-! ## The state after a quota entry -/

/-- The write `y` on the buffer `ws` of a run ends as the specification does: both succeed, and the
run goes on with the state after it, or both fail alike, and the buffer is as it was. -/
def Ends (t : objects.ObjectTable) (ws₀ : objects.WriteSet)
    (staged changed : List Krepi.Spec.Objects.Key) (T : capabilities.Tables)
    (ws : objects.WriteSet) (y : Written) : Except CapabilityError State → Prop
  | .ok u => ∃ ws', y = (.Ok (), ws') ∧ Run t ws₀ staged changed T ws' u
  | .error x => ∃ e, y = (.Err e, ws) ∧ errorOf e = x

section Quota

variable {q : objects.QuotaRecord → Charged}
  {g : Krepi.Spec.Objects.QuotaRecord →
    Except Krepi.Spec.Objects.ObjectError Krepi.Spec.Objects.QuotaRecord}

theorem ends_recorded {k : objects.WriteKey} {r : objects.QuotaRecord}
    {c : objects.QuotaRecord → objects.WriteCopy} {u : Krepi.Spec.Objects.QuotaRecord → State}
    (hy : Writes (recordOf · = ·) (fun _ _ => True) (Objects.errorOf · = ·) r (q r).1 (q r).2
      ((g (recordOf r)).map (·, ())))
    (hu : ∀ r', Run t ws₀ staged changed T (putCopy ws k (c r')) (u (recordOf r'))) :
    Ends t ws₀ staged changed T ws (recorded ws k (q r) c) (match g (recordOf r) with
      | .ok R => .ok (u R)
      | .error x => .error (.ofObject x)) := by
  rcases hq : q r with ⟨_ | e, r'⟩ <;> rcases hg : g (recordOf r) with x | R <;>
    rw [hq, hg] at hy
  · exact False.elim hy
  · have hy' : True ∧ recordOf r' = R := hy
    exact ⟨_, rfl, hy'.2 ▸ hu r'⟩
  · have hy' : Objects.errorOf e = x ∧ r' = r := hy
    exact ⟨_, rfl, by rw [errorOf_ofObject, hy'.1]⟩
  · exact False.elim hy

/-- A quota entry on the record of a staged process slot: as `State.withRecord`, also for a slot
beyond the pool, of which the buffer holds no record. -/
theorem run_slotRecord (h : Run t ws₀ staged changed T ws s) {p : U32}
    (hk : .slot .process p.val ∈ staged ∧ .slot .process p.val ∈ changed)
    (hq : ∀ r, Writes (recordOf · = ·) (fun _ _ => True) (Objects.errorOf · = ·) r (q r).1 (q r).2
      ((g (recordOf r)).map (·, ()))) :
    Ends t ws₀ staged changed T ws (onRecord ws (.Slot .Process p) q) (s.withRecord p.val g) := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (heldCopy_isSome.2 (h.held hk.1))
  have hc' : heldCopy ws (keyOf (.Slot .Process p)) = some c := hc
  have hi := run_item h hc
  rw [onRecord, hc', State.withRecord]
  cases hs : s.objects.slot? .process p.val with
  | none =>
    simp only [ObjectTable.item, hs] at hi
    cases c <;> simp only [copyOf, reduceCtorEq] at hi <;> exact ⟨_, rfl, rfl⟩
  | some x =>
    simp only [ObjectTable.item, hs] at hi
    cases c <;> simp only [copyOf, reduceCtorEq, Copy.slot.injEq] at hi
    subst hi
    exact ends_recorded (hq _) fun r' =>
      run_putSlot (q := .Process) h hk (congrArg Option.isSome hs) ⟨_, _, r'⟩

/-- A quota entry on the staged record of the kernel domain. -/
theorem run_kernelRecord (h : Run t ws₀ staged changed T ws s)
    (hk : .kernel ∈ staged ∧ .kernel ∈ changed)
    (hq : ∀ r, Writes (recordOf · = ·) (fun _ _ => True) (Objects.errorOf · = ·) r (q r).1 (q r).2
      ((g (recordOf r)).map (·, ()))) :
    Ends t ws₀ staged changed T ws (onRecord ws .Kernel q) (match g s.objects.kernel with
      | .ok R => .ok { s with objects := { s.objects with kernel := R } }
      | .error x => .error (.ofObject x)) := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (heldCopy_isSome.2 (h.held hk.1))
  have hc' : heldCopy ws (keyOf .Kernel) = some c := hc
  have hi : Copy.record s.objects.kernel = copyOf c := run_item h hc
  rw [onRecord, hc']
  cases c <;> simp only [copyOf, reduceCtorEq, Copy.record.injEq] at hi
  rw [hi]
  exact ends_recorded (hq _) fun r' => run_putKernel h hk r'

end Quota

theorem run_charge (h : Run t ws₀ staged changed T ws s) {p : U32}
    (hk : .slot .process p.val ∈ staged ∧ .slot .process p.val ∈ changed) :
    Ends t ws₀ staged changed T ws (writeCharge ws p) (s.charge p.val) :=
  run_slotRecord h hk fun r =>
    (eq_ok_valueOf (charge_spec r .CapabilitySlots 1#u64 .Ordinary)).2

theorem run_credit (h : Run t ws₀ staged changed T ws s) {p : U32} (item : objects.QuotaItem)
    (hk : .slot .process p.val ∈ staged ∧ .slot .process p.val ∈ changed) :
    Ends t ws₀ staged changed T ws (writeCredit ws (.Slot .Process p) item)
      (s.withRecord p.val (·.credit (quotaItemOf item) 1 .ordinary)) :=
  run_slotRecord h hk fun r => (eq_ok_valueOf (credit_spec r item 1#u64 .Ordinary)).2

theorem run_credit_kernel (h : Run t ws₀ staged changed T ws s) (item : objects.QuotaItem)
    (hk : .kernel ∈ staged ∧ .kernel ∈ changed) :
    Ends t ws₀ staged changed T ws (writeCredit ws .Kernel item)
      (match s.objects.kernel.credit (quotaItemOf item) 1 .ordinary with
      | .ok R => .ok { s with objects := { s.objects with kernel := R } }
      | .error x => .error (.ofObject x)) :=
  run_kernelRecord (g := (·.credit (quotaItemOf item) 1 .ordinary)) h hk fun r =>
    (eq_ok_valueOf (credit_spec r item 1#u64 .Ordinary)).2

/-! ## The stages of a call -/

/-- The first error of the stages, in their order, as the entries return it. -/
def allStaged : List (core.result.Result Unit objects.ObjectError) →
    core.result.Result Unit capabilities.CapabilityError
  | [] => .Ok ()
  | .Ok _ :: l => allStaged l
  | .Err e :: _ => .Err (ofObject e)

theorem all_staged_loop_spec (l : Slice (core.result.Result Unit objects.ObjectError)) (i : Usize) :
    capabilities.placing.all_staged_loop l i ⦃ r => r = allStaged (l.val.drop i.val) ⦄ := by
  unfold capabilities.placing.all_staged_loop
  apply loop.spec_decr_nat (measure := fun (j : Usize) => l.val.length - j.val)
    (inv := fun (j : Usize) => allStaged (l.val.drop j.val) = allStaged (l.val.drop i.val))
  · intro j (hinv : allStaged (l.val.drop j.val) = allStaged (l.val.drop i.val))
    unfold capabilities.placing.all_staged_loop.body
    by_cases hj : j < Slice.len l
    · have hl : j.val < l.val.length := by scalar_tac
      obtain ⟨n, hn, hnv⟩ := spec_iff.1 (Usize.add_spec (x := j) (y := 1#usize) (by scalar_tac))
      have hnv' : n.val = j.val + 1 := hnv
      rw [List.drop_eq_getElem_cons hl] at hinv
      simp only [hj, ↓reduceIte, eq_ok_of_spec (Slice.index_usize_spec l j hl), bind_ok,
        carried_eq]
      cases hx : l.val[j.val] with
      | Ok a =>
        rw [hx] at hinv
        simp only [carriedIn, branch_ok, hn, bind_ok, spec_ok]
        exact ⟨by simp only [hnv']; exact hinv, by simp only [hnv']; omega⟩
      | Err e =>
        rw [hx] at hinv
        simp only [carriedIn, branch_err, from_residual_err, bind_ok, spec_ok]
        exact hinv
    · have hl : l.val.length ≤ j.val := by scalar_tac
      rw [List.drop_eq_nil_of_le hl] at hinv
      simp only [hj, ↓reduceIte, spec_ok]
      exact hinv
  · rfl

theorem all_staged_eq (l : Slice (core.result.Result Unit objects.ObjectError)) :
    capabilities.placing.all_staged l = ok (allStaged l.val) :=
  eq_ok_of_spec (all_staged_loop_spec l 0#usize)

end Krepi.Proofs.Capabilities.Refinement
