import Mumford.CubicHolomorphicTransition
import Mumford.CubicGlobalJets

/-! # Analytic global numerators on the concrete two-chart model -/

namespace Mumford.Cubic

open Set Polynomial

noncomputable section

abbrev PoleFibre := Fin 5 → ℂ

/-- Affine transition from the infinite to the finite homogeneous coordinates.
The coordinates are ordered as `e,b,f,X,z`. -/
def poleFibreTransition (k : ℂ) (w : PoleFibre) : PoleFibre :=
  ![k * w 0, w 1, w 2, k * w 3, k⁻¹ * w 4]

def poleBaseDegree (i : Fin 5) : ℕ := ![2, 1, 1, 2, 0] i

private def poleBasisVector (i : Fin 5) : PoleFibre := Pi.single i 1

private theorem poleBasisVector_ne_zero (i : Fin 5) : poleBasisVector i ≠ 0 := by
  intro h
  have e := congrFun h i
  simp [poleBasisVector] at e

private theorem poleBasisTransition (k : ℂ) (i : Fin 5) :
    poleFibreTransition k (poleBasisVector i) = (![k, 1, 1, k, k⁻¹] i) • poleBasisVector i := by
  funext j
  fin_cases i <;> fin_cases j <;> simp [poleFibreTransition, poleBasisVector, Pi.smul_apply, smul_eq_mul]

private theorem poleBaseFactor (k : ℂ) (hk : k ≠ 0) (i : Fin 5) :
    k * ![k, 1, 1, k, k⁻¹] i = k ^ poleBaseDegree i := by
  fin_cases i <;> simp [poleBaseDegree, pow_two, hk]

/-- The functions representing a double-pole numerator in the two
homogeneous volume frames. The factor `-k` is the volume transition. -/
structure HolomorphicPoleCharts where
  finite : ℂ × PoleFibre → ℂ
  infinity : ℂ × PoleFibre → ℂ
  finite_holomorphic : DifferentiableOn ℂ finite {p | p.2 ≠ 0}
  infinity_holomorphic : DifferentiableOn ℂ infinity {p | p.2 ≠ 0}
  finite_degreeOne : ∀ h c w, finite (h, c • w) = c * finite (h, w)
  infinity_degreeOne : ∀ k c w, infinity (k, c • w) = c * infinity (k, w)
  transition : ∀ k : ℂ, k ≠ 0 → ∀ w, infinity (k, w) = -k * finite (k⁻¹, poleFibreTransition k w)

namespace HolomorphicPoleCharts

variable (A : HolomorphicPoleCharts)

private theorem coefficient_differentiable (F : ℂ × PoleFibre → ℂ)
    (hF : DifferentiableOn ℂ F {p | p.2 ≠ 0}) (i : Fin 5) :
    Differentiable ℂ fun h => F (h, poleBasisVector i) := by
  apply differentiableOn_univ.mp
  apply hF.comp
  · apply Differentiable.differentiableOn
    fun_prop
  · intro _ _
    exact poleBasisVector_ne_zero i

private theorem finite_fibre_linear (h : ℂ) :
    ∃ L : PoleFibre →ₗ[ℂ] ℂ, ∀ w, L w = A.finite (h, w) := by
  have hd : DifferentiableOn ℂ (fun w => A.finite (h, w)) ({0}ᶜ : Set PoleFibre) := by
    apply A.finite_holomorphic.comp
    · apply Differentiable.differentiableOn
      fun_prop
    · intro _ hw
      exact hw
  exact ⟨homogeneousHolomorphicLinear (fun w => A.finite (h, w)) hd (A.finite_degreeOne h), fun _ => rfl⟩

/-- Holomorphic global numerators in the specified volume frames are
linear in the fibre coordinates with base degrees `2,1,1,2,0`. -/
theorem exists_polynomial_coefficients :
    ∃ p : Fin 5 → ℂ[X], (∀ i, (p i).natDegree ≤ poleBaseDegree i) ∧
      ∀ h w, A.finite (h, w) = ∑ i, w i * (p i).eval h := by
  have h_i (i : Fin 5) : ∀ k : ℂ, k ≠ 0 →
      -A.infinity (k, poleBasisVector i) = k ^ poleBaseDegree i * A.finite (k⁻¹, poleBasisVector i) := by
    intro k hk
    rw [A.transition k hk, poleBasisTransition, A.finite_degreeOne, neg_mul, neg_neg, ← mul_assoc,
      poleBaseFactor k hk]
  have hex (i : Fin 5) : ∃ p : ℂ[X], p.natDegree ≤ poleBaseDegree i ∧
      ∀ h, p.eval h = A.finite (h, poleBasisVector i) := by
    obtain ⟨p, hp, _, he⟩ := entire_section_of_reciprocal_transition (poleBaseDegree i)
      (coefficient_differentiable A.finite A.finite_holomorphic i)
      (coefficient_differentiable A.infinity A.infinity_holomorphic i).neg (h_i i)
    exact ⟨p, hp, he⟩
  choose p hp he using hex
  refine ⟨p, hp, fun h w => ?_⟩
  obtain ⟨L, hL⟩ := A.finite_fibre_linear h
  have hw : (∑ i : Fin 5, w i • poleBasisVector i) = w := by
    funext j
    simp [poleBasisVector, Finset.sum_apply, Pi.single_apply, Pi.smul_apply, smul_eq_mul, mul_ite]
  calc
    A.finite (h, w) = L (∑ i, w i • poleBasisVector i) := by rw [hw, hL]
    _ = ∑ i, w i * (p i).eval h := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul, hL, he, smul_eq_mul]

/-- The fibre sign changes the covering coordinate in the two volume frames. -/
def coverSign (w : PoleFibre) : PoleFibre := Function.update w (4 : Fin 5) (-w 4)

private theorem coverSign_basis : coverSign (poleBasisVector 4) = (-1 : ℂ) • poleBasisVector 4 := by
  funext j
  fin_cases j <;> simp [coverSign, poleBasisVector, Pi.smul_apply, smul_eq_mul]

/-- An odd double-pole form has a covering-coordinate-free numerator.
The volume frame already changes sign, which gives the displayed invariance
condition on the numerator. -/
theorem exists_oddNumerator (hsign : ∀ h w, A.finite (h, coverSign w) = A.finite (h, w)) :
    ∃ N : OddNumerator ℂ, ∀ h w,
      A.finite (h, w) = w 0 * N.A.eval h + w 3 * N.B.eval h + w 1 * N.C.eval h + w 2 * N.D.eval h := by
  obtain ⟨p, hp, he⟩ := A.exists_polynomial_coefficients
  have hcover (h : ℂ) : (p 4).eval h = 0 := by
    have hs := hsign h (poleBasisVector 4)
    rw [coverSign_basis, A.finite_degreeOne] at hs
    have h₀ : A.finite (h, poleBasisVector 4) = 0 := by linear_combination (-1 / 2 : ℂ) * hs
    have h₁ := he h (poleBasisVector 4)
    rw [h₀] at h₁
    simpa [poleBasisVector, Pi.single_apply, ite_mul] using h₁.symm
  have hdeg : globalDoublePoleTransition (p 0) (p 3) (p 1) (p 2) 0 := by
    apply (globalDoublePoleTransition_iff_degrees _ _ _ _ _).mpr
    exact ⟨hp 0, hp 3, hp 1, hp 2, by simp⟩
  obtain ⟨N, hA, hB, hC, hD⟩ := regularDoublePoleCoefficient_representation _ _ _ _ _ hdeg
  refine ⟨N, fun h w => ?_⟩
  rw [he, hA, hB, hC, hD]
  simp [Fin.sum_univ_succ, hcover]
  ring

#print axioms exists_polynomial_coefficients
#print axioms exists_oddNumerator

end HolomorphicPoleCharts

end

end Mumford.Cubic
