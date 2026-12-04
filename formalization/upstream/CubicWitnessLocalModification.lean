import MumfordUpstream.CubicWitnessFiniteAmbientPoints
import MumfordUpstream.CubicWitnessProperModification

/-! The finite affine restriction of the compact modification over the complex base. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory Limits
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev M := witnessCompactModification h₀ h₁ hA hdet D hD
private abbrev R := affineSchemeOver ℂ NewtonAmbientRing

abbrev witnessModificationLocalOver :
    Over (Spec (.of ℂ)) :=
  Over.mk ((M h₀ h₁ hA hdet D hD).localMap ≫ R.hom)

/-- Projection of the affine modification, as a morphism over ℂ. -/
def witnessModificationLocalProjection :
    witnessModificationLocalOver h₀ h₁ hA hdet D hD ⟶ R :=
  Over.homMk (M h₀ h₁ hA hdet D hD).localMap rfl

/-- The affine projection is the base change of the compact modification to the finite chart. -/
theorem witnessModificationLocalProjection_isPullback :
    IsPullback (M h₀ h₁ hA hdet D hD).localInclusion
      (witnessModificationLocalProjection h₀ h₁ hA hdet D hD).left
      (M h₀ h₁ hA hdet D hD).toBase witnessFiniteAffineEmbedding :=
  (M h₀ h₁ hA hdet D hD).local_isPullback

end

end MumfordUpstream.CubicWitnessFiniteAffineAmbient
