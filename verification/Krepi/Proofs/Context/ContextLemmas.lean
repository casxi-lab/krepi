module

public import Krepi.SpecProperties.Context.Invariants
import Mathlib.Util.CountHeartbeats

/-!
# Context: shared lemmas

Lemmas that the proofs of the invariants and of the properties of the
`context` component both use, so that neither registered module imports
the other:

- FPEN: `fpen_withFpen_trap`, `fpen_withFpen_open` (the field that the save
  and the restore write) and `withFpen_trap_keep`, `withFpen_open_keep`
  (every other bit of `CPACR_EL1` is kept);
- the rules: `codeRangeOk_iff`, `stackRangeOk_iff`, `pcOk_iff`, `spOk_iff`
  and `pstateOk_iff`, each check of a rule against its proposition, and
  `validate_ok_iff` (`validate` passes exactly a well-formed frame);
- the save and the restore: `save_fpWindow`, `restore_eq` (the state that a
  restore gives), `restore_fpWindow`, `restore_tlsRo`, and
  `restore_of_toOption` (the restore inside a step of a run);
- the steps of a run: `step_fpWindow`, `step_tlsRo` and `step_keep` (no
  step changes a bit of `CPACR_EL1` outside FPEN).

The other lemmas of the module are private steps of these.
-/

@[expose] public section

namespace Krepi.Proofs.Context

open Krepi.Spec.Context

/-! ## FPEN -/

private theorem or_and (x y m : UInt64) : (x ||| y) &&& m = (x &&& m) ||| (y &&& m) := by
  apply UInt64.toBitVec_inj.1; simp [BitVec.and_or_distrib_right]

private theorem fpen_withFpen (c v : UInt64) : fpen (withFpen c v) = fpen ((v &&& 3) <<< 20) := by
  simp only [fpen, withFpen, UInt64.shiftRight_or, or_and, UInt64.shiftRight_and, UInt64.and_assoc]
  rw [show (~~~FPEN_MASK >>> 20) &&& 3 = 0 by decide, UInt64.and_zero, UInt64.zero_or]

private theorem withFpen_keep (c v : UInt64) :
    withFpen c v &&& ~~~FPEN_MASK = c &&& ~~~FPEN_MASK ||| ((v &&& 3) <<< 20 &&& ~~~FPEN_MASK) := by
  simp only [withFpen, or_and, UInt64.and_assoc, UInt64.and_self]

theorem fpen_withFpen_trap (c : UInt64) : fpen (withFpen c FPEN_TRAP) = FPEN_TRAP := by
  rw [fpen_withFpen]; decide

theorem fpen_withFpen_open (c : UInt64) : fpen (withFpen c FPEN_OPEN) = FPEN_OPEN := by
  rw [fpen_withFpen]; decide

theorem withFpen_trap_keep (c : UInt64) : withFpen c FPEN_TRAP &&& ~~~FPEN_MASK = c &&& ~~~FPEN_MASK := by
  rw [withFpen_keep, show (FPEN_TRAP &&& 3) <<< 20 &&& ~~~FPEN_MASK = 0 by decide, UInt64.or_zero]

theorem withFpen_open_keep (c : UInt64) : withFpen c FPEN_OPEN &&& ~~~FPEN_MASK = c &&& ~~~FPEN_MASK := by
  rw [withFpen_keep, show (FPEN_OPEN &&& 3) <<< 20 &&& ~~~FPEN_MASK = 0 by decide, UInt64.or_zero]

/-! ## The rules -/

theorem codeRangeOk_iff (s l : UInt64) : codeRangeOk s l = true ↔ CodeRule s l := by
  unfold codeRangeOk CodeRule rangeEnd; simp [and_assoc]

theorem stackRangeOk_iff (s l : UInt64) : stackRangeOk s l = true ↔ StackRule s l := by
  unfold stackRangeOk StackRule rangeEnd; simp [and_assoc]

theorem pcOk_iff (b : Bounds) (e : UInt64) : pcOk b e = true ↔ PcRule b e := by
  unfold pcOk PcRule rangeEnd; simp [and_assoc]

theorem spOk_iff (b : Bounds) (sp : UInt64) : spOk b sp = true ↔ SpRule b sp := by
  unfold spOk SpRule rangeEnd; simp [and_assoc]

private theorem nzcv_bits : ∀ i (h : i < 64), NZCV_MASK.toBitVec[i] = decide (28 ≤ i ∧ i ≤ 31) := by
  decide

private theorem testBit_eq (x : UInt64) (i : Nat) (hi : i < 64) : x.toNat.testBit i = x.toBitVec[i] := by
  rw [BitVec.getElem_eq_testBit_toNat]; rfl

theorem pstateOk_iff (spsr : UInt64) : pstateOk spsr = true ↔ PstateRule spsr := by
  simp only [pstateOk, beq_iff_eq, ← UInt64.toBitVec_inj, PstateRule, UInt64.toBitVec_and,
    UInt64.toBitVec_not]
  constructor
  · intro h i hi hn
    have h' := congrArg (·[i]'hi) h
    simp only [BitVec.getElem_and, BitVec.getElem_not, nzcv_bits i hi] at h'
    rw [testBit_eq _ _ hi, testBit_eq _ _ hi]
    have : ¬ (28 ≤ i ∧ i ≤ 31) := by omega
    simpa [this] using h'
  · intro h
    apply BitVec.eq_of_getElem_eq; intro i hi
    simp only [BitVec.getElem_and, BitVec.getElem_not, nzcv_bits i hi]
    by_cases hn : 28 ≤ i ∧ i ≤ 31
    · simp [hn]
    · have := h i hi (by omega)
      rw [testBit_eq _ _ hi, testBit_eq _ _ hi] at this
      simp [hn, this]

theorem validate_ok_iff (c : Context) (b : Bounds) : c.validate b = .ok () ↔ c.WellFormed b := by
  simp only [Context.validate, Context.WellFormed, ← pcOk_iff, ← spOk_iff, ← pstateOk_iff]
  cases pcOk b c.elr <;> cases spOk b c.sp <;> cases pstateOk c.spsr <;> simp

/-! ## The save and the restore -/

theorem save_fpWindow (s : Cpu T) : s.save.FpWindow := Or.inl ⟨rfl, fpen_withFpen_trap _⟩

theorem restore_eq {s s' : Cpu T} {t : Fin T} {b : Bounds} (h : s.restore t b = .ok s') :
    (s.saved[t]).WellFormed b ∧
      s' = { s with regs := (s.saved[t]).user, cpacr := withFpen s.cpacr FPEN_OPEN,
                    phase := .returnWindow, current := t } := by
  unfold Cpu.restore at h
  split at h
  · cases h
  · cases h; exact ⟨(validate_ok_iff _ _).1 ‹_›, rfl⟩

theorem restore_fpWindow {s s' : Cpu T} {t : Fin T} {b : Bounds} (h : s.restore t b = .ok s') :
    s'.FpWindow := by
  rw [(restore_eq h).2]; exact Or.inr ⟨nofun, fpen_withFpen_open _⟩

theorem restore_tlsRo {s s' : Cpu T} {t : Fin T} {b : Bounds} (h : s.restore t b = .ok s') :
    s'.TlsRo := by
  rw [(restore_eq h).2]; intro; rfl

/-! ## The steps of a run -/

theorem restore_of_toOption {s s' : Cpu T} {t : Fin T} {b : Bounds}
    (h : (s.restore t b).toOption = some s') : s.restore t b = .ok s' := by
  revert h; cases s.restore t b <;> simp [Except.toOption]

theorem step_fpWindow {s s' : Cpu T} {st : Step T} (h : s.FpWindow) (hs : s.step st = some s') :
    s'.FpWindow := by
  cases st <;> simp only [Cpu.step] at hs <;> split at hs <;> (try cases hs)
  all_goals first
    | exact save_fpWindow _
    | exact restore_fpWindow (restore_of_toOption hs)
    | (simp only [Cpu.FpWindow] at h ⊢; simp_all)

theorem step_tlsRo {s s' : Cpu T} {st : Step T} (h : s.TlsRo) (hs : s.step st = some s') :
    s'.TlsRo := by
  cases st <;> simp only [Cpu.step] at hs <;> split at hs <;> (try cases hs)
  all_goals first
    | exact restore_tlsRo (restore_of_toOption hs)
    | (intro h'; exact absurd rfl h')
    | (simp only [Cpu.TlsRo] at h ⊢; simp_all)

theorem step_keep {s s' : Cpu T} {st : Step T} (hs : s.step st = some s') :
    s'.cpacr &&& ~~~FPEN_MASK = s.cpacr &&& ~~~FPEN_MASK := by
  cases st <;> simp only [Cpu.step] at hs <;> split at hs <;> (try cases hs)
  all_goals first
    | rfl
    | exact withFpen_trap_keep _
    | (rw [(restore_eq (restore_of_toOption hs)).2]; exact withFpen_open_keep _)

end Krepi.Proofs.Context
