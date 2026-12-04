import MumfordUpstream.CubicCompactPivotChart
import MumfordUpstream.CubicProjectiveRegularChart

/-! In any pivot chart, the equation in five ordinary polynomial
coordinates has the Jacobian detected by the analytic projective atlas. -/

namespace MumfordUpstream.CubicCompactPivotChart

open AlgebraicGeometry CategoryTheory MvPolynomial
open CubicAlgebraicAmbient CubicAlgebraicEquations CubicAlgebraicDivisorCharts
open CubicAmbientTopology CubicRelativePurity
open Mumford.CubicDivisorTransition
open Mumford.Cubic (ProjectivePatchIndex dehomogenizedLift
  dehomogenizedPolynomial_fderiv_zero_iff eval_hasFDerivAt_zero_of_partials)
open OAI.AlgebraicGeometry.SheafCohomology.Projective.SpaceChart.MvPolynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

abbrev PivotIndex (p : Fin 5) := Option {j : Fin 5 // j ≠ p}

def pivotCoordinates (p : Fin 5) (u : ProjectivePatchIndex p → ℂ) : PivotIndex p → ℂ
  | none => u (baseCoord p)
  | some j => u ⟨j.val.succ, fun h => j.property (Fin.succ_injective _ h)⟩

abbrev pivotFlatten (p : Fin 5) : MvPolynomial (PivotIndex p) ℂ ≃ₐ[ℂ] PivotRing p :=
  MvPolynomial.optionEquivRight ℂ _

def pivotPolynomial (A : CubicCoefficients ℂ) (b : Bool) (p : Fin 5) :
    MvPolynomial (PivotIndex p) ℂ :=
  (pivotFlatten p).symm (pivotEquation A b p)

def pivotEvaluation (p : Fin 5) (z : PivotIndex p → ℂ) : PivotRing p →+* ℂ :=
  (eval (fun j => z (some j))).comp (MvPolynomial.map (Polynomial.evalRingHom (z none)))

theorem eval_pivotFlatten (p : Fin 5) (z : PivotIndex p → ℂ) :
    (pivotEvaluation p z).comp (pivotFlatten p).toRingHom = MvPolynomial.eval z := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change pivotEvaluation p z (pivotFlatten p (C a)) = eval z (C a)
    simp [pivotEvaluation]
  · rintro (_ | j)
    · change pivotEvaluation p z (pivotFlatten p (X none)) = eval z (X none)
      rw [optionEquivRight_X_none]
      simp [pivotEvaluation]
    · change pivotEvaluation p z (pivotFlatten p (X (some j))) = eval z (X (some j))
      rw [optionEquivRight_X_some]
      simp [pivotEvaluation]

theorem eval_pivotPolynomial (A : CubicCoefficients ℂ) (b : Bool) (p : Fin 5)
    (u : ProjectivePatchIndex p → ℂ) :
    eval (pivotCoordinates p u) (pivotPolynomial A b p) =
      eval (dehomogenizedLift p u) (cubicAnalyticChartPolynomial A b) := by
  let z := pivotCoordinates p u
  let v := dehomogenizedLift p u
  let q := (pivotEvaluation p z).comp (dehomogenizeAux chartBase p)
  let i : ℂ →+* MvPolynomial (Fin 5) chartBase := C.comp Polynomial.C
  have hA : (A.map i).map q = A := by
    simp [CubicCoefficients.map, LinearCoefficients.map, i, q, pivotEvaluation]
  have hA' : (A.map C).map (eval v) = A := by
    simp [CubicCoefficients.map, LinearCoefficients.map]
  have ht : q (C Polynomial.X) = v 0 := by
    simp [q, pivotEvaluation, z, v, pivotCoordinates, dehomogenizedLift, (baseCoord p).property]
  have hv (j : Fin 5) : q (X j) = v j.succ := by
    by_cases h : j = p
    · subst j
      simp [q, dehomogenizeAux_X_self, v, dehomogenizedLift]
    · have h' : j.succ ≠ p.succ := fun e => h (Fin.succ_injective _ e)
      simp [q, dehomogenizeAux_X_ne _ _ h, pivotEvaluation, z, v, pivotCoordinates,
        dehomogenizedLift, h']
  rw [← eval_pivotFlatten p z]
  change pivotEvaluation p z (pivotFlatten p ((pivotFlatten p).symm (pivotEquation A b p))) = _
  rw [AlgEquiv.apply_symm_apply]
  change q (cubicChartForm A b) = _
  cases b
  · change q (finiteEquation (A.map i) (C Polynomial.X) (X 0) (X 1) (X 2) (X 3) (X 4)) =
      eval v (finiteEquation (A.map C) (X 0) (X 1) (X 2) (X 3) (X 4) (X 5))
    simp only [map_finiteEquation, hA, hA', ht, hv, eval_X]
    rfl
  · change q (infinityEquation (A.map i) (C Polynomial.X) (X 0) (X 1) (X 2) (X 3) (X 4)) =
      eval v (infinityEquation (A.map C) (X 0) (X 1) (X 2) (X 3) (X 4) (X 5))
    simp only [map_infinityEquation, hA, hA', ht, hv, eval_X]
    rfl

private def pivotCoordinatesCLM (p : Fin 5) : (ProjectivePatchIndex p → ℂ) →L[ℂ] (PivotIndex p → ℂ) :=
  ContinuousLinearMap.pi fun i => match i with
    | none => ContinuousLinearMap.proj (baseCoord p)
    | some j => ContinuousLinearMap.proj ⟨j.val.succ, fun h => j.property (Fin.succ_injective _ h)⟩

/-- The full projective Jacobian detects the ordinary partial derivatives
in the five polynomial variables of the affine quotient. -/
theorem exists_pivotPolynomial_partial_ne_zero (A : CubicCoefficients ℂ) (b : Bool) (p : Fin 5)
    (u : ProjectivePatchIndex p → ℂ)
    (hz : eval (dehomogenizedLift p u) (cubicAnalyticChartPolynomial A b) = 0)
    (hreg : ¬ ∀ i, eval (dehomogenizedLift p u) (pderiv i (cubicAnalyticChartPolynomial A b)) = 0) :
    ∃ j, eval (pivotCoordinates p u) (pderiv j (pivotPolynomial A b p)) ≠ 0 := by
  classical
  by_contra! hzero
  let L := pivotCoordinatesCLM p
  have hL (x : ProjectivePatchIndex p → ℂ) : L x = pivotCoordinates p x := by
    funext i
    cases i <;> rfl
  have hDer := (eval_hasFDerivAt_zero_of_partials (pivotPolynomial A b p) (L u)
    (by simpa only [hL] using hzero)).comp u L.hasFDerivAt
  have hd : fderiv ℂ (fun y => eval (dehomogenizedLift p y) (cubicAnalyticChartPolynomial A b)) u = 0 := by
    have hf : (fun y => eval (dehomogenizedLift p y) (cubicAnalyticChartPolynomial A b)) =
        (fun v => eval v (pivotPolynomial A b p)) ∘ L :=
      funext fun x => by rw [Function.comp_apply, hL, eval_pivotPolynomial]
    rw [hf, hDer.fderiv, ContinuousLinearMap.zero_comp]
  have heuler := cubicAnalyticChartPolynomial_fibreEuler A b (dehomogenizedLift p u)
  rw [hz, mul_zero] at heuler
  exact hreg ((dehomogenizedPolynomial_fderiv_zero_iff p _ u heuler).mp hd)

#print axioms eval_pivotPolynomial
#print axioms exists_pivotPolynomial_partial_ne_zero

end
end MumfordUpstream.CubicCompactPivotChart
