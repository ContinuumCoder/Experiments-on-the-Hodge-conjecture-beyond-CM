import MumfordUpstream.CubicWitnessGlobalStrictLift
import MumfordUpstream.CubicWitnessToricBoundary

/-! The compact relative lift can be taken on the modification whose
two centers use the certified quadratic Newton corrections. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory
open CubicAmbientTopology CubicProjectiveTopology CubicIntrinsicIHRelativeDeck
open Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

private abbrev Q := ModuleCat.of ℚ ℚ

/-- One compact modification of the specified witness uses the quadratic
corrections certified on all 29 Newton charts at both singularities.
On that single modification every intrinsic rational fourth intersection
class admits the stipulated degree-six lift with strict-transform support. -/
theorem witnessChosenAlgebraicStrict_relative_lift :
    ∃ (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0)
      (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
      (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
      (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
      (D : Fin 2 → Fin 4 → BranchPolynomial ℂ)
      (hD : ∀ j i, (D j i).IsHomogeneous 2),
      (∀ j, D j 3 = 0 ∧
        let F := witnessCorrectedEquation h₀ h₁ hA hdet j (D j)
        ∀ (a : Fin 29) (y : Fin 5 → ℂ),
          (MvPolynomial.eval (monomialMap a y) F = extractMonomial a y * MvPolynomial.eval y (strictPolynomial a F)) ∧
          (monomialMap a y = 0 → MvPolynomial.eval y (strictPolynomial a F) = 0 →
            EtaleBoundaryCoordinates y (strictPolynomial a F))) ∧
      let ρ := witnessCompactModificationAnalyticProjection h₀ h₁ hA hdet D hD
      let Y := TopCat.of (schemeComplexPoints (witnessCompactModificationOver h₀ h₁ hA hdet D hD))
      let B := witnessGlobalStrictComplement h₀ h₁ hA hdet D hD
      ∃ hB : ρ ⁻¹' (ambientComplement : Set ambientTop) ⊆ (B : Set Y),
        ∀ x : compactWitnessIH4, ∃ y : relativeSingularCohomology Q Y B 6,
          relativeSingularCohomologyMap Q (𝟙 Y)
            (A := ρ ⁻¹' (ambientComplement : Set ambientTop)) (B := B)
            (fun _ hy => hB hy) 6 y =
          relativeSingularCohomologyMap Q ρ
            (A := ρ ⁻¹' (ambientComplement : Set ambientTop)) (B := ambientComplement)
            (fun _ hy => hy) 6 (compactIntrinsicIH4RelativeGermKernelEquiv x).val := by
  obtain ⟨h₀,h₁,hA,hdet,_⟩ := witness_complex_mem_configurationNewtonOpen
  have hc (j : Fin 2) : ∃ D : Fin 4 → BranchPolynomial ℂ,
      (∀ i, (D i).IsHomogeneous 2) ∧ D 3 = 0 ∧
      let F := witnessCorrectedEquation h₀ h₁ hA hdet j D
      ∀ (a : Fin 29) (y : Fin 5 → ℂ),
        (MvPolynomial.eval (monomialMap a y) F = extractMonomial a y * MvPolynomial.eval y (strictPolynomial a F)) ∧
        (monomialMap a y = 0 → MvPolynomial.eval y (strictPolynomial a F) = 0 →
          EtaleBoundaryCoordinates y (strictPolynomial a F)) := by
    obtain ⟨_,_,_,_,D,h0,hD,hB⟩ := witnessCorrectedEquation_toricEtaleBoundary j
    exact ⟨D,hD,h0,hB⟩
  choose D hD hz hT using hc
  refine ⟨h₀,h₁,hA,hdet,D,hD,fun j => ⟨hz j,hT j⟩,?_,?_⟩
  · exact fun _ hy => compactProjection_complement h₀ h₁ hA hdet D hD hy
  · exact witnessGlobalAlgebraicStrict_relative_lift h₀ h₁ hA hdet D hD

#print axioms witnessChosenAlgebraicStrict_relative_lift

end

end MumfordUpstream.CubicWitnessFiniteAffineAmbient
