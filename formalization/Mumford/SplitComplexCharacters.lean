import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic

/-! # Characters of a finite algebra with a given complex coordinate splitting -/

namespace Mumford.SplitComplexCharacters

open scoped TensorProduct

noncomputable section

variable {E ω : Type*} [Ring E] [Algebra ℚ E] [Fintype ω] [DecidableEq ω]

private theorem sum_idempotents : (∑ w : ω, (Pi.single w 1 : ω → ℂ)) = 1 := by
  funext w
  simp [Finset.sum_apply]

private theorem character_coordinate (φ : (ω → ℂ) →ₐ[ℂ] ℂ) :
    ∃ w : ω, ∀ x : ω → ℂ, φ x = x w := by
  let e (w : ω) : ω → ℂ := Pi.single w 1
  have h : ∃ w, φ (e w) ≠ 0 := by
    by_contra! hz
    have hp : φ (∑ w, e w) = (0 : ℂ) := by simp [hz]
    rw [show (∑ w, e w) = 1 from sum_idempotents, map_one] at hp
    exact one_ne_zero hp
  obtain ⟨w, hw⟩ := h
  refine ⟨w, fun x => ?_⟩
  have he : e w * x = x w • e w := by
    funext v
    by_cases h : v = w
    · subst v
      simp [e]
    · simp [e, Pi.single_eq_of_ne h]
  have hφ := congrArg φ he
  rw [map_mul, map_smul, smul_eq_mul] at hφ
  exact mul_left_cancel₀ hw (hφ.trans (mul_comm _ _))

/-- Every character of the rational algebra is one of the actual
coordinates of the specified split complex regular representation. -/
theorem character_eq_coordinate (β : (ℂ ⊗[ℚ] E) ≃ₐ[ℂ] (ω → ℂ))
    (φ : E →ₐ[ℚ] ℂ) : ∃ w : ω, ∀ a : E, φ a = β ((1 : ℂ) ⊗ₜ[ℚ] a) w := by
  let F := φ.liftEquiv ℚ ℂ E ℂ
  obtain ⟨w, hw⟩ := character_coordinate (F.comp β.symm.toAlgHom)
  refine ⟨w, fun a => ?_⟩
  have h := hw (β ((1 : ℂ) ⊗ₜ[ℚ] a))
  simpa [F] using h

omit [Fintype ω] in
/-- Distinct split coordinates are already distinguished by a rational
element of the original algebra. -/
theorem exists_separating_coordinate (β : (ℂ ⊗[ℚ] E) ≃ₐ[ℂ] (ω → ℂ)) (w v : ω) (h : w ≠ v) :
    ∃ a : E, β ((1 : ℂ) ⊗ₜ[ℚ] a) w ≠ β ((1 : ℂ) ⊗ₜ[ℚ] a) v := by
  by_contra! hn
  have he (x : ℂ ⊗[ℚ] E) : β x w = β x v := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp [hx, hy]
    | tmul c u =>
      rw [show c ⊗ₜ[ℚ] u = c • ((1 : ℂ) ⊗ₜ[ℚ] u) by simp [TensorProduct.smul_tmul', smul_eq_mul],
        map_smul]
      exact congrArg (fun a : ℂ => c • a) (hn u)
  have hx := he (β.symm (Pi.single w 1))
  rw [β.apply_symm_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm h)] at hx
  exact one_ne_zero hx

#print axioms character_eq_coordinate
#print axioms exists_separating_coordinate

end

end Mumford.SplitComplexCharacters
