import MumfordUpstream.CyclicPeriodNativeIntervalIntersection
import MumfordUpstream.CyclicPeriodPrimitiveCup
import MumfordUpstream.BettiPushforward
import OAI.AlgebraicTopology.Products.CapCompatibility

/-! The intersection form used for the lifted intervals is the dual of
the actual rational cup pairing on the same compact curve. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.HodgeConjecture.TopTrace.CM.SurfaceConstruction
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

private theorem compactPeriodRationalTopTrace_eval (n : ℕ) (hn : n = 2 * (V b p hp).complexDimension)
    (v : (V b p hp).rationalCohomology n) :
    rationalTopEvaluation (V b p hp)
      (CupCohomologyAlgebra.cohomologyCast (TopCat.toSSet.obj (X b p hp)) (ModuleCat.of ℚ ℚ) hn v) =
    Evaluation.singularEvaluation (ModuleCat.of ℚ ℚ) (X b p hp) n v
      (IntegralHomologyCoefficients.integralToScalarSingularHomology (R := ℚ) (X b p hp) n
        (CompactMeaning.complexFundamentalClassInDegree (V b p hp).complexDimension
          (M := (V b p hp).analyticSpace) n hn)) := by
  subst n
  rfl

/-- The cyclic-cover cup is the same oriented pairing used by the
geometric correspondence and product APIs. -/
theorem compactPeriodRationalCup_eq_pairing :
    compactPeriodRationalCup b p hp =
      Mumford.Betti.pairingLinear (V b p hp) 1 1
        (by rw [compactPeriod_complexDimension]) := by
  ext x y
  rw [Mumford.Betti.pairingLinear_apply, Mumford.Betti.pairing_eq_evaluate_cup]
  let h : 1 + 1 = 2 * (V b p hp).complexDimension := by rw [compactPeriod_complexDimension]
  exact compactPeriodRationalTopTrace_eval b p hp 2 h
    (CupCohomology.singularCohomologyCup (R := ℚ) (X b p hp) 1 1 x y)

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
  change _ = rationalTopEvaluation (V b p hp)
    (CupCohomologyAlgebra.cohomologyCast (TopCat.toSSet.obj (X b p hp)) Q h
      (CupCohomology.singularCohomologyCup (R := ℚ) (X b p hp) 1 1 y x))
  exact (compactPeriodRationalTopTrace_eval b p hp 2 h _).symm

#print axioms compactPeriodCurveIntersection_dual_cup
#print axioms compactPeriodRationalCup_eq_pairing

end

end MumfordUpstream.CyclicPeriodCompactCurve
