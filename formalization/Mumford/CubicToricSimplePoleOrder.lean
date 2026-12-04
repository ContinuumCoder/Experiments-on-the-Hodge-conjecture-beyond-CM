import Mumford.CubicToricLogVolume

/-! The divisor inequalities for every simple-pole four-form. The
pullback of the four coordinate differentials supplies the sum of the
four corresponding ray weights. -/

namespace Mumford.Cubic.Toric

open MvPolynomial Matrix
open scoped Polynomial

noncomputable section
set_option maxHeartbeats 7500000

def wedgeWeight (a : Fin 29) (i k : Fin 5) : ℕ :=
  ∑ j ∈ Finset.univ.erase k, ray ((chart a).point i) j

theorem simplePole_wedge_weight (a : Fin 29) (i k : Fin 5) :
    minimumExponent a i ≤ wedgeWeight a i k := by
  revert a i k
  decide

theorem simplePole_preserves_boundary_divisor (a : Fin 29) (i k : Fin 5)
    (hi : ((chart a).point i).val < 5) (hki : ((chart a).point i).val ≠ k.val) :
    minimumExponent a i < wedgeWeight a i k := by
  revert a i k
  decide

def simpleLogarithmicNumerator (a : Fin 29) (k : Fin 5) (N : MvPolynomial NewtonVariable ℂ) :
    MvPolynomial (Fin 5) ℂ :=
  ∑ d ∈ N.support, monomial (Finsupp.equivFunOnFinite.symm fun i =>
    wedgeWeight a i k + chartPower a d i - minimumExponent a i) (N.coeff d)

/-- The wedge weight already suffices for simple poles, including
unrestricted numerators. -/
theorem eval_simpleLogarithmicNumerator (a : Fin 29) (k : Fin 5) (N : MvPolynomial NewtonVariable ℂ)
    (y : Fin 5 → ℂ) :
    (∏ i, y i ^ wedgeWeight a i k) * eval (monomialMap a y) N =
      extractMonomial a y * eval y (simpleLogarithmicNumerator a k N) := by
  conv_lhs => rw [N.as_sum]
  simp only [simpleLogarithmicNumerator,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  simp only [eval_monomial_eq_finite_product,monomialMap_power_product,
    extractMonomial,mul_left_comm _ (N.coeff d)]
  apply congrArg (fun z : ℂ => N.coeff d * z)
  rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  change y i ^ wedgeWeight a i k * y i ^ chartPower a d i =
    y i ^ minimumExponent a i * y i ^ (wedgeWeight a i k + chartPower a d i - minimumExponent a i)
  have h := (simplePole_wedge_weight a i k).trans (Nat.le_add_right (wedgeWeight a i k) (chartPower a d i))
  rw [← pow_add,← pow_add,Nat.add_sub_of_le h]

/-- The omitted row and column of a logarithmic volume determinant
give the same monomial factor for the pullback of a four-form. -/
theorem eval_wedgeWeight_eq_product (a : Fin 29) (k : Fin 5) (y : Fin 5 → ℂ) :
    (∏ j ∈ Finset.univ.erase k, monomialMap a y (variableIndex.symm j)) =
      ∏ i, y i ^ wedgeWeight a i k := by
  simp only [monomialMap,naturalWeight,variableIndex.apply_symm_apply,wedgeWeight]
  rw [Finset.prod_comm]
  exact Finset.prod_congr rfl (fun i _ => Finset.prod_pow_eq_pow_sum _ _ _)

theorem chartJacobian_log_minor (a : Fin 29) (y : Fin 5 → ℂ) (i k : Fin 5) :
    (∏ j : Fin 4, y (i.succAbove j)) * ((chartJacobian a y).submatrix i.succAbove k.succAbove).det =
      ((complexChartMatrix a).submatrix i.succAbove k.succAbove).det *
        ∏ j : Fin 4, monomialMap a y (variableIndex.symm (k.succAbove j)) := by
  have h := chart_log_jacobian a y
  have hSub :
      diagonal (y ∘ i.succAbove) * (chartJacobian a y).submatrix i.succAbove k.succAbove =
        (complexChartMatrix a).submatrix i.succAbove k.succAbove *
          diagonal (fun j => monomialMap a y (variableIndex.symm (k.succAbove j))) := by
    ext j l
    simpa only [diagonal_mul,mul_diagonal,Function.comp_apply,submatrix_apply] using
      congrFun (congrFun h (i.succAbove j)) (k.succAbove l)
  simpa only [det_mul,det_diagonal,Function.comp_apply] using congrArg Matrix.det hSub

theorem chartJacobian_log_minor_eq_weight (a : Fin 29) (y : Fin 5 → ℂ) (i k : Fin 5) :
    (∏ j : Fin 4, y (i.succAbove j)) * ((chartJacobian a y).submatrix i.succAbove k.succAbove).det =
      ((complexChartMatrix a).submatrix i.succAbove k.succAbove).det *
        ∏ j, y j ^ wedgeWeight a j k := by
  rw [chartJacobian_log_minor,← eval_wedgeWeight_eq_product]
  apply congrArg (fun z : ℂ => ((complexChartMatrix a).submatrix i.succAbove k.succAbove).det * z)
  let g (j : Fin 5) := monomialMap a y (variableIndex.symm j)
  change (∏ j : Fin 4, g (k.succAbove j)) = ∏ j ∈ Finset.univ.erase k, g j
  exact Finset.prod_bij (fun j _ => k.succAbove j)
    (by intro j _; simp)
    (by intro j _ l _ he; exact Fin.succAbove_right_injective he)
    (by
      intro j hj
      obtain ⟨m,hm⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hj).1
      exact ⟨m,Finset.mem_univ m,hm⟩)
    (by intros; rfl)

/-- Each four-form coefficient obeys the simple-pole bound after the
actual Jacobian-minor pullback in the toric chart. -/
theorem normalized_simplePole_logCoefficient
    (κ δ : ℂ) (f : NewtonAxis → ℂ[X]) (hκ : κ ≠ 0) (ht : QuarticFaceTests δ f)
    (G N : MvPolynomial NewtonVariable ℂ) (hG : ∀ d ∈ G.support, d .z = 0 ∧ 5 ≤ ∑ i, d i)
    (a : Fin 29) (y : Fin 5 → ℂ) (hy : ∀ i, y i ≠ 0) (i k : Fin 5) :
    let F := normalizedLocalPolynomial κ δ f + G
    (∏ j : Fin 4, y (i.succAbove j)) * ((chartJacobian a y).submatrix i.succAbove k.succAbove).det *
        eval (monomialMap a y) N / eval (monomialMap a y) F =
      ((complexChartMatrix a).submatrix i.succAbove k.succAbove).det *
        eval y (simpleLogarithmicNumerator a k N) / eval y (strictPolynomial a F) := by
  dsimp only
  rw [chartJacobian_log_minor_eq_weight,mul_assoc,eval_simpleLogarithmicNumerator,
    eval_normalized_eq_extracted_strict κ δ f hκ ht G hG a y]
  have hM : extractMonomial a y ≠ 0 := Finset.prod_ne_zero_iff.mpr
    (fun i _ => pow_ne_zero _ (hy i))
  rw [← mul_left_comm (extractMonomial a y),mul_div_mul_left _ _ hM]

#print axioms simplePole_wedge_weight
#print axioms simplePole_preserves_boundary_divisor
#print axioms eval_simpleLogarithmicNumerator
#print axioms normalized_simplePole_logCoefficient

end
end Mumford.Cubic.Toric
