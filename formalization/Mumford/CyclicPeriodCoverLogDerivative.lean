import Mumford.CyclicPeriodLogarithmicEquation

/-! Identify the weighted partial-fraction polynomial with the
logarithmic derivative of the actual Kummer branch polynomial. -/

namespace Mumford.CyclicPeriodField

open Polynomial Mumford.Cubic

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private theorem lastBranchPolynomial_degree (p : IncidenceIndex → ℂ) :
    (lastBranchPolynomial p).natDegree = 4 := by
  rw [lastBranchPolynomial,natDegree_prod_of_monic Finset.univ _ (fun _ _ => monic_X_sub_C _)]
  simp

private theorem degree_firstBranchPolynomial (p : IncidenceIndex → ℂ) :
    (firstBranchPolynomial p).natDegree = 4 := by
  rw [firstBranchPolynomial,natDegree_prod_of_monic Finset.univ _ (fun _ _ => monic_X_sub_C _)]
  simp

private theorem eval_branchProduct_self (q : Fin 4 → ℂ) (i : Fin 4) :
    (∏ j : Fin 4, (X - C (q j))).eval (q i) = 0 := by
  change evalRingHom (q i) _ = 0
  rw [map_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [coe_evalRingHom]

theorem periodWeight_degree_mul (b : CoverType) (i : IncidenceIndex) :
    (b.coverDegree : ℂ) * periodWeight b i = (branchExponent b i : ℂ) := by
  have hd : (b.coverDegree : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr b.coverDegree_ne_zero
  unfold periodWeight
  field_simp

theorem periodLogDerivativePolynomial_equation (b : CoverType) (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p) :
    C (b.coverDegree : ℂ) * periodLogDerivativePolynomial b p =
      C (b.firstExponent : ℂ) * (firstBranchPolynomial p).derivative * lastBranchPolynomial p +
      firstBranchPolynomial p * (lastBranchPolynomial p).derivative := by
  let P := firstBranchPolynomial p
  let Q := lastBranchPolynomial p
  let A := C (b.coverDegree : ℂ) * periodLogDerivativePolynomial b p
  let B := C (b.firstExponent : ℂ) * P.derivative * Q + P * Q.derivative
  have hP : P.natDegree = 4 := degree_firstBranchPolynomial p
  have hQ : Q.natDegree = 4 := lastBranchPolynomial_degree p
  have hAde : A.natDegree ≤ 7 := (natDegree_C_mul_le _ _).trans
    (periodVelocityPolynomial_degree_le b p (fun _ => 1))
  have hBde : B.natDegree ≤ 7 := by
    have hP' : P.derivative.natDegree ≤ 3 := by
      simpa only [hP] using natDegree_derivative_le P
    have hQ' : Q.derivative.natDegree ≤ 3 := by
      simpa only [hQ] using natDegree_derivative_le Q
    have hL : (C (b.firstExponent : ℂ) * P.derivative * Q).natDegree ≤ 7 :=
      natDegree_mul_le.trans (Nat.add_le_add ((natDegree_C_mul_le _ _).trans hP') hQ.le)
    have hR : (P*Q.derivative).natDegree ≤ 7 := natDegree_mul_le.trans (Nat.add_le_add hP.le hQ')
    exact (natDegree_add_le_of_le hL hR).trans (by decide)
  change A = B
  apply Polynomial.eq_of_degrees_lt_of_eval_index_eq Finset.univ hp.injOn
  · exact lt_of_le_of_lt A.degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le hAde : _)
  · exact lt_of_le_of_lt B.degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le hBde : _)
  · intro i _
    have hA : A.eval (p i) = (branchExponent b i : ℂ) * (markedDivisorPolynomial p).derivative.eval (p i) := by
      dsimp only [A]
      rw [eval_mul,eval_C,periodLogDerivativePolynomial_eval_marked,←mul_assoc,periodWeight_degree_mul,
        markedDivisorDerivative_eval]
    rw [hA]
    change (branchExponent b i : ℂ) * (P*Q).derivative.eval (p i) = B.eval (p i)
    cases i with
    | inl i =>
      have he : P.eval (p (.inl i)) = 0 := eval_branchProduct_self (p ∘ Sum.inl) i
      simp [B,branchExponent,derivative_mul,eval_add,eval_mul,he,mul_comm,mul_left_comm]
    | inr i =>
      have he : Q.eval (p (.inr i)) = 0 := eval_branchProduct_self (p ∘ Sum.inr) i
      simp [B,branchExponent,derivative_mul,eval_add,eval_mul,he]

/-- Clearing the logarithmic derivative of `y^d = P^e Q` gives the
same polynomial used in the infinitesimal primitive equation. -/
theorem coverBranchPolynomial_derivative_identity (b : CoverType) (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p) :
    (coverBranchPolynomial b p).derivative * markedDivisorPolynomial p =
      C (b.coverDegree : ℂ) * periodLogDerivativePolynomial b p * coverBranchPolynomial b p := by
  rw [periodLogDerivativePolynomial_equation b p hp]
  cases b <;>
    simp [coverBranchPolynomial,markedDivisorPolynomial,CoverType.firstExponent,
      derivative_mul,derivative_pow] <;> ring

#print axioms periodLogDerivativePolynomial_equation
#print axioms coverBranchPolynomial_derivative_identity

end

end Mumford.CyclicPeriodField
