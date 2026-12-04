import MumfordUpstream.CubicWitnessModificationSmooth
import MumfordUpstream.CubicAmbientScrollPresentation

/-! The actual smooth projective modified ambient over the complex numbers. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory
open CubicAlgebraicAmbient
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev M := witnessCompactModification h₀ h₁ hA hdet D hD
private abbrev μ := witnessModificationStructure h₀ h₁ hA hdet D hD

theorem witnessModification_isIntegral : IsIntegral (M h₀ h₁ hA hdet D hD).globalModel := by
  obtain ⟨e,_⟩ := exists_witnessCompactModification_iso_globalBlowup h₀ h₁ hA hdet D hD
  exact IsIntegral.of_isIso e.inv

/-- The actual smooth projective modified ambient with its literal structure map. -/
def witnessModifiedAmbientVariety : OAI.AlgebraicGeometry.Foundations.Scheme.IntegralProjective.IntegralProjectiveVariety :=
  ⟨⟨(M h₀ h₁ hA hdet D hD).globalModel, μ h₀ h₁ hA hdet D hD,
    Classical.choice (witnessCompactModification_projective h₀ h₁ hA hdet D hD
      (Classical.choice CubicAmbientScroll.cubicAmbient_projectivePresentation)),
    witnessModificationStructure_smooth h₀ h₁ hA hdet D hD⟩,
    witnessModification_isIntegral h₀ h₁ hA hdet D hD⟩

#print axioms witnessModification_isIntegral
#print axioms witnessModifiedAmbientVariety

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
