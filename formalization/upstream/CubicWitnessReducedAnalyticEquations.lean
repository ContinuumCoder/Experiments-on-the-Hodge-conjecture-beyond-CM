import MumfordUpstream.CubicProjectiveRegularChart

/-! Each actual compact affine witness equation cuts the divisor simply
away from the two marked isolated points. -/

namespace MumfordUpstream.CubicAmbientTopology

open Set MvPolynomial
open Mumford.Cubic
open MumfordUpstream.CubicProjectiveTopology MumfordUpstream.CubicRelativePurity
open MumfordUpstream.CubicAlgebraicAnalyticEquations
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveCoordinatesIn.Algebraic.ProjectiveCoordinates
open scoped ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private theorem marked_of_chartJacobian (a : AmbientChartIndex) (x : AmbientModel)
    (hF : ambientDefiningFunction a x = 0)
    (hD : ∀ i, eval (dehomogenizedLift a.2 (modelToPatch a.2 x)) (pderiv i (chartPolynomial a.1)) = 0) :
    ambientChartParametrization a x ∈ witnessInclusion '' compactWitnessPoints := by
  rcases a with ⟨b, p⟩
  let u := modelToPatch p x
  let h := u (baseCoord p)
  let v := fibreNormalized p u
  have hv : dehomogenizedLift p u = ![h, v.val 0, v.val 1, v.val 2, v.val 3, v.val 4] := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [dehomogenizedLift, h, baseCoord, show (0 : Fin 6) ≠ p.succ from (baseCoord p).property]
    · fin_cases j <;> rfl
  rw [← compactWitnessJacobianPoints_eq]
  cases b
  · have H : FiniteJacobianVanishing (dehomogenizedLift p u) := by
      refine ⟨?_, hD⟩
      simpa [chartPolynomial, scaledCubicEquation, map_ofNat] using
        (show eval (dehomogenizedLift p u) (chartPolynomial false) = 0 from hF)
    have hF : finiteEquation h v.val = 0 := by
      rw [hv] at H
      exact H.1
    let z : FiniteChart := ⟨(h, Projectivization.mk' ℂ v), (finiteProjectiveLocus_mk h v).mpr hF⟩
    have hz : finiteChartJacobianPoint z := ⟨v, rfl, by rwa [hv] at H⟩
    refine ⟨finiteChartInclusion z, Or.inl ⟨z,hz,rfl⟩, ?_⟩
    rw [witnessInclusion_finite]
    rfl
  · have H : InfinityJacobianVanishing (dehomogenizedLift p u) := by
      refine ⟨?_, hD⟩
      simpa [chartPolynomial, scaledCubicInfinity, map_ofNat] using
        (show eval (dehomogenizedLift p u) (chartPolynomial true) = 0 from hF)
    have hF : infinityEquation h v.val = 0 := by
      rw [hv] at H
      exact H.1
    let z : InfinityChart := ⟨(h, Projectivization.mk' ℂ v), (infinityProjectiveLocus_mk h v).mpr hF⟩
    have hz : infinityChartJacobianPoint z := ⟨v, rfl, by rwa [hv] at H⟩
    refine ⟨infinityChartInclusion z, Or.inr ⟨z,hz,rfl⟩, ?_⟩
    rw [witnessInclusion_infinity]
    rfl

theorem ambientDefiningFunction_derivative_ne_zero_away_from_marks
    (a : AmbientChartIndex) (x : AmbientModel) (hF : ambientDefiningFunction a x = 0)
    (hX : ambientChartParametrization a x ∉ witnessInclusion '' compactWitnessPoints) :
    fderiv ℂ (ambientDefiningFunction a) x ≠ 0 := by
  intro hD
  apply hX
  apply marked_of_chartJacobian a x hF
  let p := a.2
  let u := modelToPatch p x
  let v := dehomogenizedLift p u
  let P := cubicAnalyticChartPolynomial witnessCoefficients a.1
  have hz : eval v P = 0 := by
    change eval v (chartPolynomial a.1) = 0 at hF
    rw [witness_chartPolynomial_eq, map_mul, eval_C] at hF
    exact (mul_eq_zero.mp hF).resolve_left (by norm_num)
  have heuler₀ := cubicAnalyticChartPolynomial_fibreEuler witnessCoefficients a.1 v
  change ∑ j : Fin 5, v j.succ * eval v (pderiv j.succ P) = 3 * eval v P at heuler₀
  rw [hz, mul_zero] at heuler₀
  have heuler : ∑ j : Fin 5, v j.succ * eval v (pderiv j.succ (chartPolynomial a.1)) = 0 := by
    rw [witness_chartPolynomial_eq]
    simp only [pderiv_C_mul, map_mul, eval_C]
    calc
      (∑ j : Fin 5, v j.succ * (150 * eval v (pderiv j.succ P))) =
          150 * ∑ j : Fin 5, v j.succ * eval v (pderiv j.succ P) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        exact mul_left_comm _ _ _
      _ = 0 := by rw [heuler₀, mul_zero]
  apply (dehomogenizedPolynomial_fderiv_zero_iff p (chartPolynomial a.1) u heuler).mp
  have hd := (((ambientDefiningFunction_contDiff a 1).differentiable (by simp)) x).hasFDerivAt
  have hd' : HasFDerivAt (ambientDefiningFunction a) (0 : AmbientModel →L[ℂ] ℂ)
      ((modelToPatch p).symm u) := by
    simpa only [u, ContinuousLinearEquiv.symm_apply_apply, hD] using hd
  have h := (hd'.comp u ((modelToPatch p).symm.toContinuousLinearMap.hasFDerivAt)).fderiv
  have he : ambientDefiningFunction a ∘ (modelToPatch p).symm =
      fun y => eval (dehomogenizedLift p y) (chartPolynomial a.1) := by
    funext y
    change eval (dehomogenizedLift p (modelToPatch p ((modelToPatch p).symm y)))
      (chartPolynomial a.1) = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
  simpa only [he, ContinuousLinearMap.zero_comp] using h

#print axioms ambientDefiningFunction_derivative_ne_zero_away_from_marks

end
end MumfordUpstream.CubicAmbientTopology
