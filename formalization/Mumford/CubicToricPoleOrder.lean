import Mumford.CubicToricStrictTransform

/-! The logarithmic discrepancy of the actual double pole in each
monomial chart. Exponents include the pullback of the volume form. -/

namespace Mumford.Cubic.Toric

open MvPolynomial

noncomputable section
set_option maxHeartbeats 8500000

def logDiscrepancy (a : Fin 29) (i : Fin 5) : ℕ :=
  ∑ j : Fin 5, ray ((chart a).point i) j

private theorem coordinate_min_le_discrepancy (a : Fin 29) (i : Fin 5)
    (h : ((chart a).point i).val < 5) : 2 * minimumExponent a i ≤ logDiscrepancy a i := by
  simp [chart_coordinate_minimum_zero a i h]

private theorem toric_double_pole_discrepancy (a : Fin 29) (i : Fin 5) :
    2 * minimumExponent a i ≤ logDiscrepancy a i + 1 := by
  revert a i
  decide

private theorem positiveRay_weight_pos (p : Fin 11) (hp : 5 ≤ p.val)
    (d : NewtonVariable →₀ ℕ) (hd : d ≠ 0) :
    0 < Finsupp.weight (naturalWeight p) d := by
  obtain ⟨j,hj⟩ : ∃ j, d j ≠ 0 := by
    by_contra! hall
    apply hd
    ext j
    exact hall j
  have hJ : 0 < d j * naturalWeight p j := Nat.mul_pos (Nat.pos_of_ne_zero hj)
    (noncoordinate_ray_positive p hp (variableIndex j))
  rw [Finsupp.weight_eq_sum]
  exact hJ.trans_le (Finset.single_le_sum (f := fun j => d j * naturalWeight p j)
    (fun k _ => Nat.zero_le _) (Finset.mem_univ j))

theorem logDiscrepancy_of_nonzero_monomial (a : Fin 29) (i : Fin 5) (d : NewtonVariable →₀ ℕ)
    (hd : d ≠ 0) : 2 * minimumExponent a i ≤ logDiscrepancy a i + chartPower a d i := by
  by_cases hi : ((chart a).point i).val < 5
  · exact (coordinate_min_le_discrepancy a i hi).trans (Nat.le_add_right _ _)
  have h := positiveRay_weight_pos ((chart a).point i) (by omega) d hd
  exact (toric_double_pole_discrepancy a i).trans (Nat.add_le_add_left h _)

def logarithmicNumerator (a : Fin 29) (N : MvPolynomial NewtonVariable ℂ) :
    MvPolynomial (Fin 5) ℂ :=
  ∑ d ∈ N.support, monomial (Finsupp.equivFunOnFinite.symm fun i =>
    logDiscrepancy a i + chartPower a d i - 2*minimumExponent a i) (N.coeff d)

/-- The pullback numerator, with its logarithmic volume factor, is
divisible by the square of the extracted monomial on every chart. -/
theorem eval_logarithmicNumerator (a : Fin 29) (N : MvPolynomial NewtonVariable ℂ)
    (hN : N.coeff 0 = 0) (y : Fin 5 → ℂ) :
    (∏ i, y i ^ logDiscrepancy a i) * eval (monomialMap a y) N =
      (extractMonomial a y)^2 * eval y (logarithmicNumerator a N) := by
  conv_lhs => rw [N.as_sum]
  simp only [logarithmicNumerator,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact (mem_support_iff.mp hd) hN
  simp only [eval_monomial_eq_finite_product,monomialMap_power_product, ← Finset.prod_pow,
    extractMonomial, mul_left_comm _ (N.coeff d)]
  apply congrArg (fun z : ℂ => N.coeff d * z)
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  change y i ^ logDiscrepancy a i * y i ^ chartPower a d i =
    (y i ^ minimumExponent a i)^2 * y i ^ (logDiscrepancy a i + chartPower a d i - 2*minimumExponent a i)
  rw [← pow_add,← pow_mul,Nat.mul_comm (minimumExponent a i) 2,← pow_add,
    Nat.add_sub_of_le (logDiscrepancy_of_nonzero_monomial a i d hd0)]

#print axioms logDiscrepancy_of_nonzero_monomial
#print axioms eval_logarithmicNumerator

end
end Mumford.Cubic.Toric
