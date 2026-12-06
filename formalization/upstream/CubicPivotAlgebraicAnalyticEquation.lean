import MumfordUpstream.CubicAmbientAffinePatchComparison
import MumfordUpstream.CubicProjectiveCoefficientFamily

/-! Evaluation on every pivot chart uses the actual ambient
complex point and the algebraic cubic equation with its fixed scale. -/

namespace MumfordUpstream.CubicCompactPivotChart

open AlgebraicGeometry CategoryTheory MvPolynomial
open CubicAlgebraicAmbient CubicAmbientTopology CubicRelativePurity
open CubicAlgebraicDivisorCharts CubicAlgebraicEquations
open CubicAlgebraicAnalyticEquations
open Mumford.Cubic Mumford.CubicDivisorTransition
open OAI.AlgebraicGeometry.SheafCohomology.Projective.SpaceChart.MvPolynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

private abbrev u (p : Fin 5) (x : AmbientModel) := modelToPatch p x
private abbrev a (p : Fin 5) (x : AmbientModel) := u p x (baseCoord p)
private abbrev v (p : Fin 5) (x : AmbientModel) := (fibreNormalized p (u p x)).val

/-- The coefficient functions in the actual algebraic pivot chart. -/
def ambientPivotEvaluation (p : Fin 5) (x : AmbientModel) : PivotRing p →+* ℂ :=
  eval₂Hom (Polynomial.evalRingHom (a p x)) (fun j => v p x j.val)

private theorem ambientPivotEvaluation_dehomogenize (p : Fin 5) (x : AmbientModel) :
    (ambientPivotEvaluation p x).comp (dehomogenizeAux chartBase p) =
      evaluateAmbientModel (a p x) (v p x) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    change ambientPivotEvaluation p x (dehomogenizeAux chartBase p (C c)) =
      (eval₂Hom (Polynomial.evalRingHom (a p x)) (v p x)) (C c)
    rw [dehomogenizeAux_C]
    simp [ambientPivotEvaluation]
  · intro j
    change ambientPivotEvaluation p x (dehomogenizeAux chartBase p (X j)) =
      (eval₂Hom (Polynomial.evalRingHom (a p x)) (v p x)) (X j)
    rw [eval₂Hom_X']
    by_cases hj : j = p
    · subst j
      rw [dehomogenizeAux_X_self,map_one]
      simp [v,fibreNormalized,dehomogenizedLift]
    · rw [dehomogenizeAux_X_ne chartBase p hj]
      simp [ambientPivotEvaluation]

theorem ambientDefiningFunction_eq_pivotEvaluation (b : Bool) (p : Fin 5) (x : AmbientModel) :
    ambientDefiningFunction (b,p) x = (150 : ℂ) * ambientPivotEvaluation p x (pivotEquation witnessCoefficients b p) := by
  have h := RingHom.congr_fun (ambientPivotEvaluation_dehomogenize p x)
    (cubicChartForm witnessCoefficients b : MvPolynomial (Fin 5) chartBase)
  change ambientPivotEvaluation p x (pivotEquation witnessCoefficients b p) =
    evaluateAmbientModel (a p x) (v p x) (cubicChartForm witnessCoefficients b : MvPolynomial (Fin 5) chartBase) at h
  rw [h, ambientDefiningFunction, eval_chartPolynomial]
  cases b
  · exact finiteWitnessEvaluation (a p x) (v p x)
  · exact infinityWitnessEvaluation (a p x) (v p x)

#print axioms ambientDefiningFunction_eq_pivotEvaluation

end
end MumfordUpstream.CubicCompactPivotChart
