import MumfordUpstream.ProjectiveNativeCycleNormalization
import OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme.GradedAbsoluteOpenClass

/-! # Projective and scheme cycle classes use the same complex orientation -/

namespace MumfordUpstream.ProjectiveSchemeCycleComparison

open CategoryTheory AlgebraicGeometry OAI.AlgebraicGeometry TopologicalSpace
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Divisors.LineBundles.Graded.GlobalSpecialization.BundleCycles
open MumfordUpstream.CurvePrincipalFiberTrace

noncomputable section

private abbrev Variety := Foundations.Scheme.IntegralProjective.IntegralProjectiveVariety

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000

variable (V : Variety) [IsNoetherian V.toOver.left] [MetrizableSpace V.analyticSpace] (d : ℕ)

/-- The compact surface cycle regarded as the same finite sum of actual
generic scheme points, graded by their dimension. -/
abbrev projectiveToSchemeSurfaceCycle (hd : d + 2 =
    Foundations.Scheme.TranscendenceDimension.schemeTranscendenceDimension V.toOver.hom) :
    RationalDimensionCycle V 2 →ₗ[ℚ] (SchemeDimensionCyclePoint V.toOver.hom d →₀ ℚ) :=
  projectiveGradedCycle V d 2 hd

/-- The projective construction and the scheme construction have identical
normalization along every irreducible component of the actual surface cycle. -/
theorem projectiveSurfaceCycleClass_eq_scheme (hd : d + 2 =
    Foundations.Scheme.TranscendenceDimension.schemeTranscendenceDimension V.toOver.hom) :
    (GradedAbsoluteClass.BundleCycles.schemeGradedAbsoluteCycleClass V.toOver d 2 hd).comp
      (projectiveToSchemeSurfaceCycle V d hd) = V.rationalCycleClass 2 := by
  classical
  apply LinearMap.ext
  intro z
  have h := projectiveGradedCycle_class V d 2 hd z
  have h' := DFunLike.congr_fun (GradedAbsoluteClass.BundleCycles.schemeGradedCycleClass_eq_degreeEquiv
    V.toOver d 2 hd) (projectiveGradedCycle V d 2 hd z)
  change GradedAbsoluteClass.BundleCycles.schemeGradedCycleClass V.toOver d 2 hd
      (projectiveGradedCycle V d 2 hd z) = _ at h'
  exact h'.symm.trans h

variable {U : Over Foundations.Scheme.ProjectiveSpace.complexBase} [IsIntegral U.left] [Smooth U.hom]
  [IsNoetherian U.left] [MetrizableSpace (ComplexPoints.Analytic.SchemePointHomeomorphs.schemeComplexPoints U)]

/-- An actual algebraic open restriction of the compact cycle has the
restriction of its original rational Betti class, with the same scale. -/
theorem surfaceCycleClass_openRestriction (i : U ⟶ V.toOver) [IsOpenImmersion i.left]
    (hd : d + 2 = Foundations.Scheme.TranscendenceDimension.schemeTranscendenceDimension V.toOver.hom)
    (z : RationalDimensionCycle V 2) :
    GradedAbsoluteClass.BundleCycles.schemeGradedAbsoluteCycleClass U d 2
        (GradedOpenClass.BundleCycles.openOverGraded_codimension i d 2 hd)
        (Divisors.LineBundles.Open.GradedOverRestriction.BundleCycles.openOverGradedRestriction i d
          (projectiveToSchemeSurfaceCycle V d hd z)) =
      Betti.Scheme.schemeBettiMap (ModuleCat.of ℚ ℚ) 4 i (V.rationalCycleClass 2 z) := by
  have h := DFunLike.congr_fun (GradedAbsoluteOpenClass.BundleCycles.schemeGradedAbsoluteCycleClass_openRestriction
    i d 2 hd) (projectiveToSchemeSurfaceCycle V d hd z)
  have h' := DFunLike.congr_fun (projectiveSurfaceCycleClass_eq_scheme V d hd) z
  simp only [LinearMap.comp_apply] at h h'
  rw [← h']
  exact h

#print axioms projectiveSurfaceCycleClass_eq_scheme
#print axioms surfaceCycleClass_openRestriction

end

end MumfordUpstream.ProjectiveSchemeCycleComparison
