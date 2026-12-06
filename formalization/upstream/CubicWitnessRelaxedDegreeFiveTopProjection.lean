import MumfordUpstream.CubicWitnessRelaxedDegreeFiveRegularFactor

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open CategoryTheory AlgebraicGeometry Opposite
open CubicAlgebraicAmbient CubicAlgebraicFormsModel AlgebraicExteriorModuleSheaf
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration

noncomputable section
set_option maxHeartbeats 4800000
set_option maxRecDepth 10000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D)

set_option linter.defProp false in
def witnessRelaxedDegreeFiveTopProjection :=
  exteriorOpenModuleTopValue_read_of_eq (witnessModificationComplementOpen h₀ h₁ hA hdet D hD).ι
    (N := exteriorModuleSheaf (witnessModificationComplementOver h₀ h₁ hA hdet D hD) 5)
    (witnessRelaxedFiveNativeAlgebraic h₀ h₁ hA hdet D hD hForm)
    (witnessOpenAnalyticExteriorMap h₀ h₁ hA hdet D hD 5)
    (witnessOpenAnalyticTopToCompact h₀ h₁ hA hdet D hD)
    (witnessRelaxedLastTermCoefficient h₀ h₁ hA hdet D hD hForm
      (witnessRelaxedAnalyticCochain h₀ h₁ hA hdet D hD hForm))
    ((witnessAnalyticTopDegreeRead h₀ h₁ hA hdet D hD).hom.app (op ⊤))
    (witnessOpenAnalyticTopToCompact_top h₀ h₁ hA hdet D hD)
    (witnessRelaxedActualCoefficient_eq_open_of_regular h₀ h₁ hA hdet D hD hForm
      (witnessRelaxedDegreeFiveRegularReadout h₀ h₁ hA hdet D hD hForm))

#print axioms witnessRelaxedDegreeFiveTopProjection

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
