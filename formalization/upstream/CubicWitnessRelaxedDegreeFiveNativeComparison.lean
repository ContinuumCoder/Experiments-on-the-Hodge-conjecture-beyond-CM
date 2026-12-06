import MumfordUpstream.CubicWitnessRelaxedTopSectionComparison

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory
open CubicAlgebraicAmbient CubicAlgebraicFormsModel
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration

noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 10000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D)

theorem witnessRelaxedActualDegreeFiveReadout_of_nativeSections
    (hCoeff : WitnessRelaxedTopCoefficientSection h₀ h₁ hA hdet D hD hForm)
    (hPole : WitnessRelaxedTopNativePoleSection h₀ h₁ hA hdet D hD hForm) :
    witnessRelaxedDegreeFiveReadout h₀ h₁ hA hdet D hD hForm
      (witnessRelaxedAnalyticCochain h₀ h₁ hA hdet D hD hForm) :=
  witnessRelaxedDegreeFiveReadout_of_lastTermSection h₀ h₁ hA hdet D hD hForm
    (witnessRelaxedAnalyticCochain h₀ h₁ hA hdet D hD hForm)
    (witnessTopCoefficientRead_comparison h₀ h₁ hA hdet D hD hForm hCoeff hPole)

#print axioms witnessRelaxedActualDegreeFiveReadout_of_nativeSections

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
