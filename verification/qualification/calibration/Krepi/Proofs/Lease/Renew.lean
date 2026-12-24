module

public import Krepi.Statements.Lease.Renew

/-!
# Proof about the target `lease`

The proof uses nothing of the functions that `renew` calls but the premises.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open KrepiGen.Lease Krepi.Statements.Lease

namespace Krepi.Proofs.Lease

public theorem renew_spec : Renew := by
  intro alloc encode next t held hused hcap
  unfold Alloc at alloc
  unfold Encode at encode
  unfold Next at next
  unfold lease.renew
  step with next as ⟨ o, ho ⟩
  cases o with
  | some later =>
    simp only [spec_ok, uncurry'] at ho ⊢
    exact Or.inl ⟨ho.1, ho.2, trivial⟩
  | none =>
    simp only at ho ⊢
    step with alloc as ⟨ slot, t', hcapacity, _, hslot ⟩
    cases slot with
    | none =>
      simp only [spec_ok, uncurry'] at hslot ⊢
      exact ⟨ho, hslot.1⟩
    | some index =>
      simp only at hslot ⊢
      obtain ⟨rfl, hfree, hnext⟩ := hslot
      step with encode as ⟨ r, hr ⟩
      cases r with
      | none =>
        simp only [generationMax] at hr
        scalar_tac
      | some h =>
        simp only at hr ⊢
        exact Or.inr ⟨ho, by scalar_tac, hfree, hnext⟩

end Krepi.Proofs.Lease
