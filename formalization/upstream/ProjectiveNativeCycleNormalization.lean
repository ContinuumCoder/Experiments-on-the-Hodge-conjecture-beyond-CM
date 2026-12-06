import OAI.AlgebraicGeometry.Divisors.LineBundles.Integral.PresentationCycleComparison
import OAI.AlgebraicGeometry.Divisors.LineBundles.PresentationGradedClass
import OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme.GradedAbsoluteClass
import OAI.AlgebraicGeometry.CycleClass.Thom.GeometricTrace

/-! The dimension grading of a projective cycle preserves its Betti class. -/

namespace MumfordUpstream.CurvePrincipalFiberTrace

open CategoryTheory TopologicalSpace _root_.AlgebraicGeometry
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.Divisors.LineBundles
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme.GradedAbsoluteClass.BundleCycles

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

private abbrev Variety := Foundations.Scheme.IntegralProjective.IntegralProjectiveVariety
private abbrev dimension {X : _root_.AlgebraicGeometry.Scheme} [IsIntegral X]
    (f : X ⟶ Foundations.Scheme.ProjectiveSpace.complexBase) :=
  Foundations.Scheme.TranscendenceDimension.schemeTranscendenceDimension f
private abbrev PointCycle {X : _root_.AlgebraicGeometry.Scheme}
    (f : X ⟶ Foundations.Scheme.ProjectiveSpace.complexBase) (d : ℕ) :=
  Graded.GlobalSpecialization.BundleCycles.SchemeDimensionCyclePoint f d →₀ ℚ

/-- View the rational geometric cycle in its actual complementary
dimension grading. Both maps preserve its original coefficients. -/
def projectiveGradedCycle (X : Variety) (d p : ℕ)
    (hd : d + p = dimension X.structureMap) :
    RationalDimensionCycle X p →ₗ[ℚ] PointCycle X.structureMap d :=
  (PresentationGradedCycle.BundleCycles.presentationGradedCycle X.presentation p d hd).comp
    (Integral.PresentationCycleComparison.BundleCycles.integralVarietyPresentationCycle X p)

/-- For the geometric cycle stored on an integral projective variety, the
canonical dimension-graded class gives exactly the native Betti class. -/
theorem projectiveGradedCycle_class (X : Variety) (d p : ℕ)
    (hd : d + p = dimension X.structureMap) (z : RationalDimensionCycle X p) :
    schemeGradedCycleClass X.toOver d p hd (projectiveGradedCycle X d p hd z) =
    X.rationalCycleClass p z := by
  change schemeGradedCycleClass X.presentation.toOver d p hd _ = _
  rw [projectiveGradedCycle, LinearMap.comp_apply, PresentationGradedClass.BundleCycles.presentationGradedCycle_class,
    Integral.PresentationCycleComparison.BundleCycles.integralVarietyPresentationCycle_class,
    CycleClass.Thom.GeometricTrace.Constructions.HigherThom.rationalCycleClassMap_eq_geometric]

#print axioms projectiveGradedCycle_class

end
end MumfordUpstream.CurvePrincipalFiberTrace
