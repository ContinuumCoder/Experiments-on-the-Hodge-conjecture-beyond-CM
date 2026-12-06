import Mumford.NewtonAnalyticIsolation

/-! Weighted Euler cancellation for the logarithmic gradients of a
Newton face when the surviving derivatives have the smallest weight. -/

namespace Mumford.Cubic

open MvPolynomial

noncomputable section

set_option maxHeartbeats 1600000

/-- If weighted Euler vanishes and only the coordinates of a single
positive weight contribute, then the radial derivative vanishes. -/
theorem sum_logGradient_eq_zero_of_single_weight {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (m : ℝ) (hm : m ≠ 0) (a : ι → ℂ)
    (ha : ∀ i, w i ≠ m → a i = 0)
    (hEuler : ∑ i, (w i : ℂ) * a i = 0) :
    ∑ i, a i = 0 := by
  have h : (m : ℂ) * (∑ i, a i) = 0 := by
    rw [Finset.mul_sum, ← hEuler]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : w i = m
    · rw [hi]
    · rw [ha i hi, mul_zero, mul_zero]
  exact (mul_eq_zero.mp h).resolve_left (Complex.ofReal_ne_zero.mpr hm)

/-- A weighted homogeneous face satisfies Euler's identity for the actual
partial derivatives, calculated term by term on its full support. -/
theorem sum_weighted_logPartial_eq {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (k : ℝ) (f : MvPolynomial ι ℂ) (hf : f.IsWeightedHomogeneous w k)
    (x : ι → ℂ) :
    (∑ i, (w i : ℂ) * (x i * eval x (pderiv i f))) = (k : ℂ) * eval x f := by
  classical
  have h (i : ι) : x i * eval x (pderiv i f) =
      ∑ a ∈ f.support, (a i : ℂ) * f.coeff a * monomialValue x a := by
    have ht := congrArg (fun g : MvPolynomial ι ℂ => eval x (X i * pderiv i g)) f.as_sum
    simpa only [map_mul, eval_X, map_sum, Finset.mul_sum, X_mul_pderiv_monomial,
      eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), monomialValue,
      map_nsmul, nsmul_eq_mul, map_natCast, mul_assoc] using ht
  have hF : eval x f = ∑ a ∈ f.support, f.coeff a * monomialValue x a := by
    have ht := congrArg (eval x) f.as_sum
    simpa only [map_sum, eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      monomialValue] using ht
  rw [hF]
  simp only [h, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  have he : (∑ i, (w i : ℂ) * (a i : ℂ)) = (k : ℂ) := by
    have hw : Finsupp.weight w a = k := hf (mem_support_iff.mp ha)
    have hsum : (a.sum fun i n => n • w i) = ∑ i, a i • w i := by
      apply Finset.sum_subset (Finset.subset_univ a.support)
      intro i _ hi
      have hz : a i = 0 := by
        by_contra h
        exact hi (Finsupp.mem_support_iff.mpr h)
      simp [hz]
    rw [Finsupp.weight_apply,hsum] at hw
    norm_cast
    simpa only [nsmul_eq_mul, mul_comm] using hw
  rw [← he, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

#print axioms sum_logGradient_eq_zero_of_single_weight
#print axioms sum_weighted_logPartial_eq

end
end Mumford.Cubic
