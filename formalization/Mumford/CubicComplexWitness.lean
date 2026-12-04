import Mumford.CubicBranchConfiguration
import Mathlib.Analysis.Complex.Basic

/-! Specialization of the certified rational branch configuration to the
complex coefficient field of the analytic family. -/

namespace Mumford.CubicPlaneConfiguration

open MvPolynomial Mumford.Cubic

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

private theorem section_witness_cast (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0)
    (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
    (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0) :
    sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA =
      (Rat.castHom ℂ).comp witnessSectionEvaluation := by
  apply IsLocalization.ringHom_ext (Submonoid.powers universalCubicCoefficients.a5Base)
  have h₀q : (witnessRows ℚ).entries 0 2 ≠ 0 := by norm_num [witnessRows]
  have h₁q : (witnessRows ℚ).entries 1 2 ≠ 0 := by norm_num [witnessRows]
  have hq : (coefficients (witnessRows ℚ) 8).a5Base ≠ 0 := by
    norm_num [coefficients,witnessRows,uCoefficients]
  have hs : witnessSectionEvaluation =
      sectionChartEvaluation (witnessRows ℚ) 8 h₀q h₁q hq := rfl
  rw [hs]
  have hE : configurationEvaluation (witnessRows ℂ) 8 h₀ h₁ =
      (Rat.castHom ℂ).comp (configurationEvaluation (witnessRows ℚ) 8 h₀q h₁q) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers pivotProduct)
    let w (K : Type) [Field K] [CharZero K] : PlaneParameter → K :=
      Sum.elim (fun x => (witnessRows K).entries x.1 x.2) (fun _ => 8)
    have he : eval₂Hom (Rat.castHom ℂ) (w ℂ) =
        (Rat.castHom ℂ).comp (eval₂Hom (Rat.castHom ℚ) (w ℚ)) := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp
      · rintro (⟨i,j⟩ | ⟨⟩)
        · simp only [RingHom.comp_apply]
          fin_cases i <;> fin_cases j <;> norm_num [w, witnessRows]
        · norm_num [w]
    apply RingHom.ext
    intro x
    simp only [RingHom.comp_apply, configurationEvaluation, IsLocalization.Away.lift_eq]
    exact RingHom.congr_fun he x
  apply RingHom.ext
  intro x
  simp only [RingHom.comp_apply, sectionChartEvaluation_algebraMap]
  exact RingHom.congr_fun hE x

/-- The complex point is the scalar extension of the ordered rational witness. -/
theorem witness_complex_frameEvaluation
    (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
    (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
    (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0) :
    framedConfigurationPoint (witnessRows ℂ) 8 h₀ h₁ hA hdet =
      (Rat.castHom ℂ).comp witnessFrameEvaluation := by
  apply IsLocalization.ringHom_ext (Submonoid.powers sectionFrameDeterminant)
  apply RingHom.ext
  intro x
  simp only [RingHom.comp_apply]
  change framedConfigurationPoint (witnessRows ℂ) 8 h₀ h₁ hA hdet (frameChartMap x) =
    (Rat.castHom ℂ) (witnessFrameEvaluation (frameChartMap x))
  simp only [framedConfigurationPoint, witnessFrameEvaluation, frameChartEvaluation_map, section_witness_cast]
  rfl

/-- The original rational witness is in the same certified Newton open
after complex specialization at the rows and parameter of the manuscript. -/
theorem witness_complex_mem_configurationNewtonOpen :
    ∃ (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0)
      (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
      (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
      (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0),
      NewtonFaceFamily.fieldPoint (framedConfigurationPoint (witnessRows ℂ) 8 h₀ h₁ hA hdet) ∈
        configurationNewtonFaces.principalOpen := by
  have h₀ : (witnessRows ℂ).entries 0 2 ≠ 0 := by norm_num [witnessRows]
  have h₁ : (witnessRows ℂ).entries 1 2 ≠ 0 := by norm_num [witnessRows]
  have hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0 := by
    norm_num [coefficients,witnessRows,uCoefficients]
  have hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0 := by
    rw [section_witness_cast h₀ h₁ hA, RingHom.comp_apply]
    exact fun h => witnessSectionEvaluation_det_ne_zero
      ((Rat.castHom ℂ).injective (h.trans (map_zero _).symm))
  refine ⟨h₀,h₁,hA,hdet,?_⟩
  rw [witness_complex_frameEvaluation, NewtonFaceFamily.fieldPoint_mem_principalOpen,
    ← NewtonFaceFamily.map_certificate, RingHom.comp_apply]
  have hw := (NewtonFaceFamily.fieldPoint_mem_principalOpen _ _).mp witness_mem_configurationNewtonOpen
  rw [← NewtonFaceFamily.map_certificate] at hw
  exact fun h => hw ((Rat.castHom ℂ).injective (h.trans (map_zero _).symm))

#print axioms witness_complex_mem_configurationNewtonOpen

end

end Mumford.CubicPlaneConfiguration
