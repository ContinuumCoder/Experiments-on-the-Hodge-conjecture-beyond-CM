import MumfordUpstream.CubicWitnessGlobalBlowupIso
import MumfordUpstream.CubicWitnessStrictSmooth
import MumfordUpstream.CubicAmbientScrollPresentation

/-! A smooth projective presentation of the actual strict divisor
used in the odd Betti and filtered residue comparisons. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory
open CubicAlgebraicAmbient CubicAlgebraicFormsModel
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Foundations.Scheme.SmoothProjective

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

theorem witnessStrictStructure_projective
    (P : ProjectivePresentation cubicAmbientScheme cubicAmbientToComplex) :
    Nonempty (ProjectivePresentation (witnessGlobalAlgebraicStrictTransform h₀ h₁ hA hdet D hD)
      (witnessStrictStructure h₀ h₁ hA hdet D hD)) := by
  obtain ⟨Q⟩ := witnessCompactModification_projective h₀ h₁ hA hdet D hD P
  let j := witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD
  let : IsClosedImmersion j := inferInstanceAs
    (IsClosedImmersion (witnessGlobalStrictParameter h₀ h₁ hA hdet D hD).imageι)
  refine ⟨⟨Q.ambientDimension, j ≫ Q.embedding, inferInstance, ?_⟩⟩
  rw [Category.assoc, Q.over_base]

/-- The package for the projective Hodge filtration uses exactly the closed
strict transform supporting the odd relative cohomology lift. -/
noncomputable def witnessStrictSmoothProjective
    (P : ProjectivePresentation cubicAmbientScheme cubicAmbientToComplex)
    (hS : Smooth (witnessStrictStructure h₀ h₁ hA hdet D hD)) : SmoothProjectivePresentation where
  carrier := witnessGlobalAlgebraicStrictTransform h₀ h₁ hA hdet D hD
  structureMap := witnessStrictStructure h₀ h₁ hA hdet D hD
  projective := Classical.choice (witnessStrictStructure_projective h₀ h₁ hA hdet D hD P)
  smooth := hS

omit h₀ h₁ hA hdet D hD in
/-- The actual compact strict divisor supporting the odd relative
cohomology lift is smooth and projective for a single choice of
corrected Newton charts at the two centres. -/
theorem exists_witnessStrictSmoothAndProjective :
    ∃ (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
      (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
      (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
      (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2),
      Smooth (witnessStrictStructure h₀ h₁ hA hdet D hD) ∧
        Nonempty (ProjectivePresentation (witnessGlobalAlgebraicStrictTransform h₀ h₁ hA hdet D hD)
          (witnessStrictStructure h₀ h₁ hA hdet D hD)) := by
  obtain ⟨P⟩ := CubicAmbientScroll.cubicAmbient_projectivePresentation
  obtain ⟨h₀,h₁,hA,hdet,D,hD,hS⟩ := exists_witnessStrictSmooth
  exact ⟨h₀,h₁,hA,hdet,D,hD,hS,witnessStrictStructure_projective h₀ h₁ hA hdet D hD P⟩

#print axioms witnessStrictStructure_projective
#print axioms witnessStrictSmoothProjective
#print axioms exists_witnessStrictSmoothAndProjective

end MumfordUpstream.CubicWitnessFiniteAffineAmbient
