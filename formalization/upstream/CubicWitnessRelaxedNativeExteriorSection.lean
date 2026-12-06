import MumfordUpstream.CubicWitnessRelaxedNativeAlgebraicCoefficient

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open CategoryTheory AlgebraicGeometry
open CubicAlgebraicAmbient CubicAlgebraicFormsModel AlgebraicExteriorModuleSheaf
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration

noncomputable section

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D)

/-- The exterior coefficient of the relaxed top form on the actual common complement. -/
def witnessRelaxedNativeExteriorSection
    (u : Γ(witnessRelaxedDoublePoleModule h₀ h₁ hA hdet D hD,⊤)) :
    Γ(exteriorModuleSheaf (witnessModificationComplementOver h₀ h₁ hA hdet D hD) 5,⊤) :=
  (witnessRelaxedFiveNativeAlgebraic h₀ h₁ hA hdet D hD hForm).app ⊤ u

#print axioms witnessRelaxedNativeExteriorSection

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
