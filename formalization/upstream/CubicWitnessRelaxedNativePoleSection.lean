import MumfordUpstream.CubicWitnessRelaxedDirectPoleReadout
import MumfordUpstream.CubicWitnessRelaxedTopSectionComparison

/-! The native degree-five coefficient realizes the prescribed
double-pole cocycle on the common open. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D)

theorem witnessRelaxedTopNativePoleSection :
    WitnessRelaxedTopNativePoleSection h₀ h₁ hA hdet D hD hForm :=
  fun u => witnessRelaxedFiveNativeAlgebraic_holomorphicDirect h₀ h₁ hA hdet D hD hForm u

#print axioms witnessRelaxedTopNativePoleSection

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
