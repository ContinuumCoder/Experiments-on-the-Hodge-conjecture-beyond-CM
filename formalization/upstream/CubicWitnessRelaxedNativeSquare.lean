import MumfordUpstream.CubicWitnessRelaxedNativeAlgebraicCoefficient

/-! The regular inclusion and the relaxed coefficient give the native
ordinary exterior restriction without changing the original section. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory
open CubicAlgebraicAmbient CubicAlgebraicFormsModel AlgebraicExteriorModuleSheaf
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D)

def witnessRegularToRelaxedFiveNativeSquare :=
  exteriorModuleSheafToPushforward_structureChange_of_factor
    (witnessModificationComplementOpen h₀ h₁ hA hdet D hD).ι
    (witnessModificationStructure_eq_native h₀ h₁ hA hdet D hD) 5
    (witnessRelaxedDoublePoleModule h₀ h₁ hA hdet D hD)
    (witnessRegularToRelaxedFive h₀ h₁ hA hdet D hD hForm)
    (witnessRelaxedFiveComplementMap h₀ h₁ hA hdet D hD hForm)
    (witnessRegularToRelaxedFive_comp_complement h₀ h₁ hA hdet D hD hForm)

#print axioms witnessRegularToRelaxedFiveNativeSquare

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
