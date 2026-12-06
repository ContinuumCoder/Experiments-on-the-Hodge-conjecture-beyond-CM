import MumfordUpstream.CubicWitnessToricCrossingResidue
import MumfordUpstream.CubicWitnessExceptionalPointEquation
import Mumford.CubicNewtonStrictLogWitness

/-! At each complex point, the full exceptional equation differs
by a unit from the product of the exceptional coordinates through it. -/

namespace MumfordUpstream.CubicAmbientTopology

open MvPolynomial Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration

noncomputable section
set_option maxHeartbeats 1400000

theorem witnessCorrectedEquation_nativeCrossingFrame (j : Fin 2) :
    ∃ (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0)
      (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
      (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
      (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0),
      ∃ D : Fin 4 → BranchPolynomial ℂ, D 3 = 0 ∧ (∀ i, (D i).IsHomogeneous 2) ∧
        let F := witnessCorrectedEquation h₀ h₁ hA hdet j D
        ∀ (a : Fin 29) (y : Fin 5 → ℂ),
          monomialMap a y = 0 → eval y (strictPolynomial a F) = 0 →
            Nonempty (LocalCrossingFrame y (strictPolynomial a F) (exceptionalBoundaryThrough a y)) := by
  obtain ⟨h₀,h₁,hA,hdet,D,hD₀,hD,h⟩ := witnessCorrectedEquation_toricEtaleBoundary j
  refine ⟨h₀,h₁,hA,hdet,D,hD₀,hD,?_⟩
  dsimp only
  intro a y hy hStrict
  exact etaleBoundaryCoordinates_crossingFrame y _ (exceptionalBoundaryThrough a y) ((h a y).2 hy hStrict)

theorem witnessCorrectedEquation_crossingAndCech (j : Fin 2) :
    ∃ (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0)
      (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
      (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
      (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0),
      ∃ D : Fin 4 → BranchPolynomial ℂ, D 3 = 0 ∧ (∀ i, (D i).IsHomogeneous 2) ∧
        let F := witnessCorrectedEquation h₀ h₁ hA hdet j D
        (∀ u ∈ (ambientToLaurent (rename variableIndex F)).coeff.support, ∀ p : Fin 11,
          (rayMinimum p : ℤ) ≤ characterPairing u p) ∧
        ∀ (a : Fin 29) (y : Fin 5 → ℂ),
          monomialMap a y = 0 → eval y (strictPolynomial a F) = 0 →
            Nonempty (LocalCrossingFrame y (strictPolynomial a F) (exceptionalBoundaryThrough a y)) := by
  obtain ⟨h₀,h₁,hA,hdet,hOpen⟩ := witness_complex_mem_configurationNewtonOpen
  obtain ⟨D,G,hD₀,hD,hG,hForm⟩ := actualFramedEquation_normalForm_on_open
    (witnessRows ℂ) 8 h₀ h₁ hA hdet hOpen j
  rw [witness_complex_checkedFace_eq h₀ h₁ hA hdet] at hForm
  let H := checkedFaceCoefficients ℂ
  obtain ⟨hκ,hTests⟩ := H.quarticFaceTests_of_certificate_ne_zero (checkedFaceCoefficients_certificate_ne_zero ℂ) j
  refine ⟨h₀,h₁,hA,hdet,D,hD₀,hD,?_⟩
  dsimp only
  rw [witnessCorrectedEquation,hForm]
  refine ⟨correctedStrictLogCech_equationSupport (H.cubic j) (H.constant j) (H.quartic j) hκ hTests G hG,?_⟩
  intro a y hy hStrict
  obtain ⟨i,hi,hP⟩ := strictPolynomial_transverse_over_origin (H.cubic j) (H.constant j) (H.quartic j)
    hκ hTests G hG a y hy hStrict
  exact etaleBoundaryCoordinates_crossingFrame y _ (exceptionalBoundaryThrough a y)
    (etaleBoundaryCoordinates_of_transverse y _ i hi hP)

theorem witnessBothCorrectedEquations_crossingAndCech :
    ∃ (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0)
      (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
      (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
      (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
      (D : Fin 2 → Fin 4 → BranchPolynomial ℂ),
      (∀ j i, (D j i).IsHomogeneous 2) ∧ ∀ j, D j 3 = 0 ∧
        let F := witnessCorrectedEquation h₀ h₁ hA hdet j (D j)
        (∀ u ∈ (ambientToLaurent (rename variableIndex F)).coeff.support, ∀ p : Fin 11,
          (rayMinimum p : ℤ) ≤ characterPairing u p) ∧
        ∀ (a : Fin 29) (y : Fin 5 → ℂ),
          monomialMap a y = 0 → eval y (strictPolynomial a F) = 0 →
            Nonempty (LocalCrossingFrame y (strictPolynomial a F) (exceptionalBoundaryThrough a y)) := by
  obtain ⟨h₀,h₁,hA,hdet,_⟩ := witness_complex_mem_configurationNewtonOpen
  have h (j : Fin 2) : ∃ D : Fin 4 → BranchPolynomial ℂ, (∀ i, (D i).IsHomogeneous 2) ∧ D 3 = 0 ∧
        let F := witnessCorrectedEquation h₀ h₁ hA hdet j D
        (∀ u ∈ (ambientToLaurent (rename variableIndex F)).coeff.support, ∀ p : Fin 11,
          (rayMinimum p : ℤ) ≤ characterPairing u p) ∧
        ∀ (a : Fin 29) (y : Fin 5 → ℂ),
          monomialMap a y = 0 → eval y (strictPolynomial a F) = 0 →
            Nonempty (LocalCrossingFrame y (strictPolynomial a F) (exceptionalBoundaryThrough a y)) := by
    obtain ⟨_,_,_,_,D,hD₀,hD,hh⟩ := witnessCorrectedEquation_crossingAndCech j
    exact ⟨D,hD,hD₀,hh⟩
  choose D hD hh using h
  exact ⟨h₀,h₁,hA,hdet,D,hD,hh⟩

#print axioms witnessCorrectedEquation_nativeCrossingFrame
#print axioms witnessCorrectedEquation_crossingAndCech
#print axioms witnessBothCorrectedEquations_crossingAndCech

end
end MumfordUpstream.CubicAmbientTopology
