import Mumford.CubicToricPoleOrder

/-! The determinant calculation relating the original coordinate
volume to the logarithmic coordinates of the Newton charts. -/

namespace Mumford.Cubic.Toric

open MvPolynomial Matrix
open scoped Polynomial

noncomputable section
set_option maxHeartbeats 5500000

def monomialCoordinate (a : Fin 29) (k : Fin 5) : MvPolynomial (Fin 5) ℂ :=
  monomial (Finsupp.equivFunOnFinite.symm fun i => ray ((chart a).point i) k) 1

def chartJacobian (a : Fin 29) (y : Fin 5 → ℂ) : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.of fun i k => eval y (pderiv i (monomialCoordinate a k))

def complexChartMatrix (a : Fin 29) : Matrix (Fin 5) (Fin 5) ℂ :=
  (chartMatrix a).map (Int.castRingHom ℂ)

private theorem monomialCoordinate_eval (a : Fin 29) (y : Fin 5 → ℂ) (k : Fin 5) :
    eval y (monomialCoordinate a k) = monomialMap a y (variableIndex.symm k) := by
  simp [monomialCoordinate,eval_monomial_eq_finite_product,monomialMap,naturalWeight]

theorem chart_log_jacobian (a : Fin 29) (y : Fin 5 → ℂ) :
    diagonal y * chartJacobian a y =
      complexChartMatrix a * diagonal (fun k => monomialMap a y (variableIndex.symm k)) := by
  ext i k
  rw [diagonal_mul,mul_diagonal]
  change y i * eval y (pderiv i (monomialCoordinate a k)) =
    ((ray ((chart a).point i) k : ℤ) : ℂ) * monomialMap a y (variableIndex.symm k)
  rw [← monomialCoordinate_eval, ← eval_X (f := y), ← map_mul]
  change eval y (X i * pderiv i (monomial _ _)) =
    ((ray ((chart a).point i) k : ℤ) : ℂ) * eval y (monomial _ _)
  rw [X_mul_pderiv_monomial,map_nsmul,nsmul_eq_mul,Int.cast_natCast]
  rfl

theorem chartJacobian_log_det (a : Fin 29) (y : Fin 5 → ℂ) :
    (∏ i, y i) * (chartJacobian a y).det =
      (complexChartMatrix a).det * ∏ i, y i ^ logDiscrepancy a i := by
  have h := congrArg Matrix.det (chart_log_jacobian a y)
  rw [det_mul,det_mul,det_diagonal,det_diagonal] at h
  rw [h]
  apply congrArg (fun z : ℂ => (complexChartMatrix a).det * z)
  simp only [monomialMap,naturalWeight,variableIndex.apply_symm_apply,logDiscrepancy]
  rw [Finset.prod_comm]
  exact Finset.prod_congr rfl (fun i _ => Finset.prod_pow_eq_pow_sum _ _ _)

/-- The actual denominator and the volume determinant give the
logarithmic coefficient in every strict-transform chart. The only
remaining pole in this coefficient is the displayed double pole
along the strict transform. -/
theorem normalized_doublePole_logCoefficient
    (κ δ : ℂ) (f : NewtonAxis → ℂ[X]) (hκ : κ ≠ 0) (ht : QuarticFaceTests δ f)
    (G N : MvPolynomial NewtonVariable ℂ) (hG : ∀ d ∈ G.support, d .z = 0 ∧ 5 ≤ ∑ i, d i)
    (hN : N.coeff 0 = 0) (a : Fin 29) (y : Fin 5 → ℂ) (hy : ∀ i, y i ≠ 0) :
    let F := normalizedLocalPolynomial κ δ f + G
    (∏ i, y i) * (chartJacobian a y).det * eval (monomialMap a y) N / (eval (monomialMap a y) F)^2 =
      (complexChartMatrix a).det * eval y (logarithmicNumerator a N) / (eval y (strictPolynomial a F))^2 := by
  dsimp only
  rw [chartJacobian_log_det, mul_assoc,eval_logarithmicNumerator a N hN,
    eval_normalized_eq_extracted_strict κ δ f hκ ht G hG a y, mul_pow]
  have hM : extractMonomial a y ≠ 0 := Finset.prod_ne_zero_iff.mpr
    (fun i _ => pow_ne_zero _ (hy i))
  rw [← mul_left_comm ((extractMonomial a y)^2),mul_div_mul_left _ _ (pow_ne_zero _ hM)]

#print axioms chartJacobian_log_det
#print axioms normalized_doublePole_logCoefficient

end
end Mumford.Cubic.Toric
