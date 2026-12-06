import MumfordUpstream.ProjectiveSchemeCycleComparison
import MumfordUpstream.BettiPushforward

/-! Closing an actual open surface family in a smooth projective model
preserves its coefficients and Betti class on the open. -/

namespace MumfordUpstream.CurveCompactSurfaceCycleExtension

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Mumford.Betti MumfordUpstream.CurvePrincipalFiberTrace MumfordUpstream.ProjectiveSchemeCycleComparison
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.Divisors.LineBundles
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Divisors.LineBundles.Graded.GlobalSpecialization.BundleCycles
open OAI.AlgebraicGeometry.Divisors.LineBundles.Open.GradedOverRestriction.BundleCycles

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

private abbrev dX (X : Variety) :=
  Foundations.Scheme.TranscendenceDimension.schemeTranscendenceDimension X.structureMap

private theorem projectiveGradedCycle_surjective (X : Variety) (d p : ℕ) (hd : d + p = dX X) :
    Function.Surjective (projectiveGradedCycle X d p hd) := by
  let f := fun Z : DimensionCycleSupport X p =>
    PresentationGradedCycle.BundleCycles.presentationDimensionPoint X.presentation p d hd
      (Integral.PresentationCycleComparison.BundleCycles.integralVarietyPresentationSupport X p Z)
  have hf : Function.Surjective f := by
    intro x
    let W := irreducibleSetEquivPoints.symm x.val
    have hcodim : dimensionCodimension X W = p := by
      change dX X - Foundations.Scheme.SupportDimension.supportTranscendenceDimension W X.structureMap = p
      rw [show Foundations.Scheme.SupportDimension.supportTranscendenceDimension W X.structureMap = d from x.property,← hd]
      omega
    exact ⟨⟨W,hcodim⟩,Subtype.ext (irreducibleSetEquivPoints.apply_symm_apply _)⟩
  intro z
  obtain ⟨w,hw⟩ := Finsupp.mapDomain_surjective hf z
  refine ⟨w,?_⟩
  change Finsupp.mapDomain _ (Finsupp.mapDomain _ w) = z
  rw [← Finsupp.mapDomain_comp]
  exact hw

/-- Every native rational surface cycle on a literal open of a smooth
projective model extends to the closure cycle, with its original
restriction in ordinary Betti cohomology. -/
theorem exists_compactSurfaceCycle_restrict (X : Variety) [IsNoetherian X.toOver.left]
    [MetrizableSpace X.analyticSpace]
    {U : Over Foundations.Scheme.ProjectiveSpace.complexBase} [IsIntegral U.left] [Smooth U.hom]
    [IsNoetherian U.left] [MetrizableSpace (ComplexPoints.Analytic.SchemePointHomeomorphs.schemeComplexPoints U)]
    (j : U ⟶ X.toOver) [IsOpenImmersion j.left] (d : ℕ) (hd : d + 2 = dX X)
    (z : SchemeDimensionCyclePoint U.hom d →₀ ℚ) :
    ∃ Z : RationalDimensionCycle X 2,
      openOverGradedRestriction j d (projectiveToSchemeSurfaceCycle X d hd Z) = z ∧
      GradedAbsoluteClass.BundleCycles.schemeGradedAbsoluteCycleClass U d 2
        (GradedOpenClass.BundleCycles.openOverGraded_codimension j d 2 hd) z =
        Betti.Scheme.schemeBettiMap (ModuleCat.of ℚ ℚ) 4 j (X.rationalCycleClass 2 Z) := by
  let e := openOverDimensionPointEmbedding j d
  obtain ⟨Z,hZ⟩ := projectiveGradedCycle_surjective X d 2 hd (Finsupp.mapDomain e z)
  have hZ' : projectiveToSchemeSurfaceCycle X d hd Z = Finsupp.mapDomain e z := hZ
  have h : openOverGradedRestriction j d (projectiveToSchemeSurfaceCycle X d hd Z) = z := by
    rw [hZ']
    exact Finsupp.comapDomain_mapDomain e e.injective z
  refine ⟨Z,h,?_⟩
  rw [← h]
  exact surfaceCycleClass_openRestriction X d j hd Z

#print axioms exists_compactSurfaceCycle_restrict

end
end MumfordUpstream.CurveCompactSurfaceCycleExtension
