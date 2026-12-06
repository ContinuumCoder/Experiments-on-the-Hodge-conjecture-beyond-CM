import MumfordUpstream.CyclicPeriodNativeIntervalIntersection
import MumfordUpstream.CyclicPeriodRationalCup
import OAI.AlgebraicTopology.Products.CapCompatibility

/-! The intersection form used for the lifted intervals is the dual of
the actual rational cup pairing on the same compact curve. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Duality.Poincare
open OAI.AlgebraicTopology.Products

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

private abbrev V := compactPeriodVariety b p hp
private abbrev X := schemePointSpace (V b p hp).toOver

/-- This fixes the factor order in the homology and cohomology
comparison. It uses the original fundamental class on both sides. -/
theorem compactPeriodCurveIntersection_dual_cup (x y : (V b p hp).rationalCohomology 1) :
    compactPeriodCurveIntersection b p hp ((compactPeriodCurveDuality b p hp).hom x)
      ((compactPeriodCurveDuality b p hp).hom y) = compactPeriodRationalCup b p hp y x := by
  let Q := ModuleCat.of ℚ ℚ
  let F := compactPeriodCurveDuality b p hp
  let d := (V b p hp).complexDimension
  let h : 1 + 1 = 2 * d := by dsimp [d]; rw [compactPeriod_complexDimension]
  let z := CompactMeaning.complexFundamentalClassInDegree d (M := (V b p hp).analyticSpace) 2 h
  let zQ := IntegralHomologyCoefficients.integralToScalarSingularHomology (R := ℚ) (X b p hp) 2 z
  have hx : F.inv (F.hom x) = x := ConcreteCategory.congr_hom F.hom_inv_id x
  have hy : F.hom y = CapBoundary.singularCapHomology (X b p hp) 1 1 y zQ := rfl
  change Evaluation.singularEvaluation Q (X b p hp) 1 (F.inv (F.hom x)) (F.hom y) =
    compactPeriodRationalCup b p hp y x
  rw [hx,hy,← CapCompatibility.singularCohomologyCup_evaluation_cap]
  rfl

theorem compactPeriodCurveIntersection_swap (u v : compactPeriodRationalH1 b p hp) :
    compactPeriodCurveIntersection b p hp u v = -compactPeriodCurveIntersection b p hp v u := by
  let F := compactPeriodCurveDuality b p hp
  obtain ⟨x,rfl⟩ := (ConcreteCategory.bijective_of_isIso F.hom).surjective u
  obtain ⟨y,rfl⟩ := (ConcreteCategory.bijective_of_isIso F.hom).surjective v
  rw [compactPeriodCurveIntersection_dual_cup, compactPeriodCurveIntersection_dual_cup]
  exact compactPeriodRationalCup_swap b p hp y x

#print axioms compactPeriodCurveIntersection_dual_cup
#print axioms compactPeriodCurveIntersection_swap

end

end MumfordUpstream.CyclicPeriodCompactCurve
