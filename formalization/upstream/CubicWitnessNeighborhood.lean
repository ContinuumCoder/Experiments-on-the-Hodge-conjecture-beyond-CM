import MumfordUpstream.CubicProjectiveTwoSections
import MumfordUpstream.CubicUniformSectionIsolation

/-! The actual two-section family near the compact witness of §2.3. -/

namespace MumfordUpstream.CubicAmbientTopology

open Filter Topology Set
open Mumford.Cubic Mumford.CubicPlaneConfiguration
open Mumford.CubicDivisorTransition (CubicCoefficients LinearCoefficients)
open MumfordUpstream.CubicAnalyticJets MumfordUpstream.CubicAlgebraicAnalyticEquations

noncomputable section

theorem coefficients_at_witness : coefficients (witnessRows ℂ) 8 = witnessCoefficients := by
  norm_num [coefficients, witnessCoefficients, witnessRows, uCoefficients, vCoefficients, a6Coefficients,
    jCoefficients, CubicCoefficients.mk.injEq, LinearCoefficients.mk.injEq]

private theorem movingCenters_tendsto_witness
    (P : ℕ → PlaneRows ℂ) (lambdaValue : ℕ → ℂ)
    (hCoeff : Tendsto (fun n => cubicCoefficientCoordinates (coefficients (P n) (lambdaValue n))) atTop
      (𝓝 (cubicCoefficientCoordinates witnessCoefficients))) (j : Fin 2) :
    Tendsto (fun n => actualFramedCenter (P n) (lambdaValue n) j) atTop
      (𝓝 (witnessSectionCoordinates j)) := by
  have hA₀ : Tendsto (fun n => (coefficients (P n) (lambdaValue n)).a5) atTop (𝓝 (1 : ℂ)) :=
    tendsto_pi_nhds.mp hCoeff (.inl 1)
  have hA₁ : Tendsto (fun n => (coefficients (P n) (lambdaValue n)).a5Base) atTop (𝓝 (1 / 5 : ℂ)) :=
    tendsto_pi_nhds.mp hCoeff (.inl 2)
  have hroot : Tendsto (fun n => framedSecondSectionRoot (P n) (lambdaValue n)) atTop (𝓝 (-5 : ℂ)) := by
    have h := hA₀.neg.div hA₁ (by norm_num : (1 / 5 : ℂ) ≠ 0)
    have h' := h.congr' (Eventually.of_forall (fun n => show _ = framedSecondSectionRoot (P n) (lambdaValue n) from rfl))
    convert h' using 1 <;> norm_num
  fin_cases j
  · have hz : witnessPoint0Coordinates = 0 := by funext i; fin_cases i <;> rfl
    simpa [actualFramedCenter, witnessSectionCoordinates, hz] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : Coordinates 5)) atTop (𝓝 0))
  · apply tendsto_pi_nhds.mpr
    intro i
    fin_cases i
    · simpa [actualFramedCenter, witnessSectionCoordinates, secondSectionCoordinates, witnessPoint1Coordinates] using hroot
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds

/-- In the actual cubic family, along every convergent sequence on the
certified chart tending to the explicit witness, all projective Jacobian
points eventually belong to the two original moving sections. -/
theorem eventually_projective_cubicJacobian_subset_sections_at_witness
    (P : Option ℕ → PlaneRows ℂ) (lambdaValue : Option ℕ → ℂ)
    (h₀ : ∀ t, (P t).entries 0 2 ≠ 0) (h₁ : ∀ t, (P t).entries 1 2 ≠ 0)
    (hA : ∀ t, (coefficients (P t) (lambdaValue t)).a5Base ≠ 0)
    (hdet : ∀ t, sectionChartEvaluation (P t) (lambdaValue t) (h₀ t) (h₁ t) (hA t) sectionFrameDeterminant ≠ 0)
    (hP : ∀ i j, Tendsto (fun n => (P (some n)).entries i j) atTop (𝓝 ((P none).entries i j)))
    (hlambda : Tendsto (fun n => lambdaValue (some n)) atTop (𝓝 (lambdaValue none)))
    (hOpen : ∀ t, NewtonFaceFamily.fieldPoint (framedConfigurationPoint (P t) (lambdaValue t) (h₀ t) (h₁ t) (hA t) (hdet t)) ∈
      configurationNewtonFaces.principalOpen)
    (hP₀ : P none = witnessRows ℂ) (hLambdaZero : lambdaValue none = 8) :
    ∀ᶠ n in atTop, cubicProjectiveJacobianLocus (coefficients (P (some n)) (lambdaValue (some n))) ⊆
      Set.range (movingSectionAmbientPoint (P (some n)) (lambdaValue (some n))) := by
  have hCoeff := coefficientCoordinates_tendsto P lambdaValue h₀ h₁ hP hlambda
  rw [hP₀, hLambdaZero, coefficients_at_witness] at hCoeff
  refine eventually_cubicJacobian_subset_movingSections (fun n => P (some n)) (fun n => lambdaValue (some n)) hCoeff
    (movingCenters_tendsto_witness (fun n => P (some n)) (fun n => lambdaValue (some n)) hCoeff) ?_
  exact eventually_uniform_unframed_sections_isolated P lambdaValue h₀ h₁ hA hdet hP hlambda hOpen

#print axioms eventually_projective_cubicJacobian_subset_sections_at_witness

end

end MumfordUpstream.CubicAmbientTopology
