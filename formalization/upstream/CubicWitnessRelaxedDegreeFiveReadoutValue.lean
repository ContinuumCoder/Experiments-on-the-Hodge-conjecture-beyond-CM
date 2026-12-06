import MumfordUpstream.CubicWitnessStructuralPoleTopDegree

/-! The actual ordinary degree-five class is represented by the
prescribed algebraic double pole on the original complement. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open CategoryTheory AlgebraicGeometry
open CubicAlgebraicAmbient CubicAlgebraicFormsModel
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4400000
set_option maxRecDepth 12000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D)

theorem witnessRelaxedActualDegreeFiveReadout :
    witnessRelaxedDegreeFiveReadout h₀ h₁ hA hdet D hD hForm
      (witnessRelaxedAnalyticCochain h₀ h₁ hA hdet D hD hForm) :=
  witnessRelaxedDegreeFiveReadout_of_lastTermValue h₀ h₁ hA hdet D hD hForm
    (witnessRelaxedAnalyticCochain h₀ h₁ hA hdet D hD hForm)
    (fun u => witnessRelaxedFiveStructuralTopDegree h₀ h₁ hA hdet D hD hForm u)

#print axioms witnessRelaxedActualDegreeFiveReadout

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
