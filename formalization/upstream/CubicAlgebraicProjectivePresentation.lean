import MumfordUpstream.CubicAmbientScrollPresentation
import MumfordUpstream.CubicFamilyAlgebraicAnalytic

/-! Projectivity of the actual compact cubic as a closed divisor of
the ambient scroll. -/

namespace MumfordUpstream.CubicAlgebraicAmbient

open AlgebraicGeometry CategoryTheory Limits
open Mumford.CubicDivisorTransition
open CubicAmbientScroll CubicAlgebraicFormsModel CubicProjectiveBaseTransition
open OAI.AlgebraicGeometry.Foundations.Scheme.SmoothProjective

private theorem ambientStructureMap_eq :
    cubicAmbientToComplex = compactAmbientSchemeOver.hom := by
  have hChart (b : Bool) :
      chartImmersion b ≫ cubicAmbientToComplex = chartImmersion b ≫ compactAmbientSchemeOver.hom :=
    (affineModelEmbedding b).w.trans (ambientChartOver b).w.symm
  apply colimit.hom_ext
  intro i
  cases i with
  | none =>
      change overlapImmersion ≫ cubicAmbientToComplex = overlapImmersion ≫ compactAmbientSchemeOver.hom
      rw [← ambientChartOverlap_comm false, Category.assoc, Category.assoc, hChart false]
  | some b =>
      exact hChart b

theorem cubicFamilyAlgebraicOver_projectivePresentation (A : CubicCoefficients ℂ) :
    Nonempty (ProjectivePresentation (cubicFamilyAlgebraicOver A).left
      (cubicFamilyAlgebraicOver A).hom) := by
  let j := cubicFamilyAlgebraicInclusion A
  obtain ⟨P⟩ := cubicAmbient_projectivePresentation
  let : IsClosedImmersion P.embedding := P.closedImmersion
  let : IsClosedImmersion j.left :=
    inferInstanceAs (IsClosedImmersion (cubicFamilyAlgebraicInclusion A).left)
  exact ⟨⟨P.ambientDimension, j.left ≫ P.embedding, inferInstance, by
    rw [Category.assoc, P.over_base, ambientStructureMap_eq]
    exact j.w⟩⟩

#print axioms cubicFamilyAlgebraicOver_projectivePresentation

end MumfordUpstream.CubicAlgebraicAmbient
