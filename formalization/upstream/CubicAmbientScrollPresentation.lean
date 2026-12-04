import MumfordUpstream.CubicAmbientScrollMap
import MumfordUpstream.CubicWitnessCommonComplexBase
import MumfordUpstream.GaussianCompactGraphProjective
import OAI.AlgebraicGeometry.Resolution.Blowups.Relative.ProductCharts
import OAI.AlgebraicGeometry.Resolution.Blowups.SupportedBlowupSmoothGluing

/-! The scroll identifies the original ambient scheme with a closed
subscheme of the product of its base line and projective ten-space. -/

namespace MumfordUpstream.CubicAmbientScroll

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CubicAlgebraicAmbient CubicAlgebraicBaseProjection CubicAlgebraicFormsModel
open CubicProjectiveBaseTransition CubicWitnessFiniteAffineAmbient
open OAI.AlgebraicGeometry OAI.PiExponent.ProjectiveLine
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Resolution.Blowups.Relative.ProductCharts.Construction
open scoped MonoidalCategory

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

private abbrev p := projectiveSpaceToBase 10
private abbrev s := structureMap ℂ
private abbrev S := projectiveLine ℂ
private abbrev j (b : Bool) := chartMap ℂ (!b)

def ambientScrollEmbedding : cubicAmbientScheme ⟶ pullback p s :=
  pullback.lift ambientScrollMap cubicAmbientProjection (ambientScrollMap_over.trans cubicAmbient_structure_eq)

private theorem scrollBase_isPullback (b : Bool) :
    IsPullback scrollBaseChange scrollBaseStructure p (j b ≫ s) := by
  rw [chartMap_structureMap]
  exact Resolution.Blowups.PolynomialProjectiveBaseChange.Construction.polynomialProjective_isPullback
    (R := ℂ) (S := chartBase) (n := 10)

private abbrev chartProductMap (b : Bool) := relativeProductChartMap p s (j b)

private theorem chartProductMap_range (b : Bool) :
    (chartProductMap b).opensRange = pullback.snd p s ⁻¹ᵁ (j b).opensRange :=
  Resolution.Blowups.SupportedBlowupSmoothGluing.Construction.opensRange_of_open_pullback
    (chartProductMap b) (pullback.snd p (j b ≫ s)) (pullback.snd p s) (j b)
    (relativeProductChart_isPullback p s (j b))

private def scrollProductCover : (pullback p s).OpenCover :=
  Scheme.Cover.mkOfCovers Bool (fun b => pullback p (j b ≫ s)) chartProductMap (by
    intro z
    obtain ⟨b,t,ht⟩ := (affineChartCover ℂ).exists_eq (pullback.snd p s z)
    change chartMap ℂ b t = (pullback.snd p s) z at ht
    refine ⟨!b,?_⟩
    change z ∈ (chartProductMap (!b)).opensRange
    rw [chartProductMap_range]
    exact ⟨t,by simpa [j] using ht⟩) (fun b => inferInstanceAs (IsOpenImmersion (chartProductMap b)))

/-- Local closed immersions into the two product charts certify the
global closed immersion over the original parameter line. -/
instance ambientScrollEmbedding_closed : IsClosedImmersion ambientScrollEmbedding := by
  apply IsZariskiLocalAtTarget.of_openCover scrollProductCover
  intro b
  change Bool at b
  change IsClosedImmersion (pullback.snd ambientScrollEmbedding (chartProductMap b))
  let h := scrollBase_isPullback b
  let l := scrollChart b ≫ h.isoPullback.hom
  have h₁ : l ≫ pullback.fst p (j b ≫ s) = scrollChart b ≫ scrollBaseChange := by
    rw [Category.assoc, h.isoPullback_hom_fst]
  have h₂ : l ≫ pullback.snd p (j b ≫ s) = projectiveStructure chartBase := by
    rw [Category.assoc, h.isoPullback_hom_snd, scrollChart_over]
  have hcomp : l ≫ chartProductMap b = chartImmersion b ≫ ambientScrollEmbedding := by
    apply pullback.hom_ext
    · rw [Category.assoc, relativeProductChartMap_fst, h₁, Category.assoc, ambientScrollEmbedding,
        pullback.lift_fst, ambientScrollMap_chart]
    · rw [Category.assoc, relativeProductChartMap_snd, ← Category.assoc l, h₂,
        Category.assoc, ambientScrollEmbedding, pullback.lift_snd, cubicAmbientProjection_chart]
      rfl
  have houter : IsPullback (l ≫ pullback.snd p (j b ≫ s)) (chartImmersion b) (j b)
      (ambientScrollEmbedding ≫ pullback.snd p s) := by
    rw [h₂, ambientScrollEmbedding, pullback.lift_snd]
    exact cubicAmbientProjection_isPullback b
  have hleft := houter.of_right hcomp (relativeProductChart_isPullback p s (j b)).flip
  rw [← hleft.flip.isoPullback_inv_snd]
  let : IsClosedImmersion l := inferInstanceAs (IsClosedImmersion (scrollChart b ≫ h.isoPullback.hom))
  infer_instance

theorem cubicAmbient_projectivePresentation :
    Nonempty (Foundations.Scheme.SmoothProjective.ProjectivePresentation cubicAmbientScheme cubicAmbientToComplex) := by
  let X := Over.mk p
  let Y := Over.mk s
  obtain ⟨Q⟩ := (show Nonempty (Foundations.Scheme.SmoothProjective.ProjectivePresentation S s) from
    GaussianAuxiliaryCurves.parameterLine_projective)
  let P : Foundations.Scheme.SmoothProjective.ProjectivePresentation X.left X.hom :=
    ⟨10, 𝟙 _, inferInstance, Category.id_comp _⟩
  let R := Albanese.Construction.SegreClosed.tensorProjectivePresentation X Y P Q
  let : IsClosedImmersion R.embedding := R.closedImmersion
  refine ⟨⟨R.ambientDimension, ambientScrollEmbedding ≫ R.embedding, inferInstance, ?_⟩⟩
  rw [Category.assoc, R.over_base]
  change ambientScrollEmbedding ≫ pullback.fst p s ≫ p = cubicAmbientToComplex
  rw [← Category.assoc, ambientScrollEmbedding, pullback.lift_fst, ambientScrollMap_over]

#print axioms ambientScrollEmbedding_closed
#print axioms cubicAmbient_projectivePresentation

end
end MumfordUpstream.CubicAmbientScroll
