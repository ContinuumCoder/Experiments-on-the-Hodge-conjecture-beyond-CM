import MumfordUpstream.CubicWitnessRelaxedNativeSquare

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open CategoryTheory AlgebraicGeometry
open CubicAlgebraicAmbient CubicAlgebraicFormsModel AlgebraicExteriorModuleSheaf
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration

noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 10000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

theorem witnessExteriorNativeComplementNormalization :
    exteriorModuleSheafToPushforward
      (exteriorRestrictionOverMap (witnessModificationComplementOpen h₀ h₁ hA hdet D hD).ι
        (witnessCompactModificationOver h₀ h₁ hA hdet D hD).hom) 5 =
    exteriorModuleSheafToPushforward (witnessModificationComplementInclusion h₀ h₁ hA hdet D hD) 5 := rfl

#print axioms witnessExteriorNativeComplementNormalization

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
