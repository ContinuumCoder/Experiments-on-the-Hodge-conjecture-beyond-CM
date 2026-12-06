import MumfordUpstream.CubicWitnessRegularResidueSquareNative
import MumfordUpstream.CartierLogOpenTargetIdeal
import MumfordUpstream.CubicWitnessRegularLogCoefficients

/-! The regular residue sequence and the ordinary-complement
comparison use the same normalized Cartier log module. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory AlgebraicExteriorModuleSheaf
open CubicAlgebraicFormsModel Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3600000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D)

private abbrev j := witnessRegularDivisorInclusion.left
private abbrev T := witnessStrictCartier_of_normalEquations h₀ h₁ hA hdet D hD hForm

theorem witnessCompactLogRestrictedToRegularResidue_comp (q : ℕ) :
    (witnessCompactLogRestrictedToRegularResidue h₀ h₁ hA hdet D hD hForm q).hom ≫
      (cartierLogTargetIdealIso witnessRegularResidueTotal_isInvertible
        witnessOriginalRegularLogBoundary_invertible (Scheme.IdealSheafData.mul_top j.ker) q).hom =
    (witnessCompactLogRestrictedToRegular h₀ h₁ hA hdet D hD (T h₀ h₁ hA hdet D hD hForm) q).hom := by
  unfold witnessCompactLogRestrictedToRegularResidue witnessCompactLogRestrictedToRegular
  apply cartierLogNormalizedOpenRestrictionIso_targetIdeal

#print axioms witnessCompactLogRestrictedToRegularResidue_comp

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
