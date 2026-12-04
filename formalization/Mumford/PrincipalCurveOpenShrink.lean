import Mathlib.Algebra.Polynomial.Roots

/-! Shrinking a principal open of the affine line by a finite set. -/

namespace Mumford

open Polynomial Set
open scoped Polynomial

noncomputable section

theorem exists_principalOpen_shrink_finite {K : Type*} [Field K]
    (g : K[X]) (hg : g ≠ 0) (bad : Set K) (hb : bad.Finite) :
    ∃ d : K[X], d ≠ 0 ∧ g ∣ d ∧ ∀ c : K, d.eval c ≠ 0 ↔ g.eval c ≠ 0 ∧ c ∉ bad := by
  classical
  let w : K[X] := ∏ a ∈ hb.toFinset, (X - C a)
  have hw : w ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun a _ => X_sub_C_ne_zero a)
  refine ⟨g*w,mul_ne_zero hg hw,⟨w,rfl⟩,fun c => ?_⟩
  have hEval : w.eval c = ∏ a ∈ hb.toFinset, (c - a) := by simp [w,eval_prod]
  rw [eval_mul,hEval,mul_ne_zero_iff,Finset.prod_ne_zero_iff]
  simp only [sub_ne_zero,Set.Finite.mem_toFinset]
  constructor
  · rintro ⟨hg',hw'⟩
    exact ⟨hg',fun hc => hw' c hc rfl⟩
  · rintro ⟨hg',hw'⟩
    exact ⟨hg',fun a ha h => hw' (h.symm ▸ ha)⟩

#print axioms exists_principalOpen_shrink_finite

end
end Mumford
