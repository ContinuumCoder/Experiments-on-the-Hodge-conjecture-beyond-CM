import MumfordUpstream.CubicWitnessNativeRegularBoundaryFromNativeSign
import MumfordUpstream.CubicWitnessNativeCartierResidueMappedSign

/-! The regular pole boundary of the certified cubic. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory
open CubicAlgebraicAmbient Mumford.CubicPlaneConfiguration

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

theorem witnessFilteredRegularPoleBoundary_proved
    (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0)
    (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
    (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
    (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
    (D : Fin 2 → Fin 4 → BranchPolynomial ℂ)
    (hD : ∀ j i, (D j i).IsHomogeneous 2)
    (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D) :
    WitnessFilteredRegularPoleBoundary h₀ h₁ hA hdet D hD hForm :=
  witnessFilteredRegularPoleBoundary_of_nativeSignedResidue
    witnessRegularNativeCartierResidueSigned_mapped h₀ h₁ hA hdet D hD hForm

#print axioms witnessFilteredRegularPoleBoundary_proved

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
