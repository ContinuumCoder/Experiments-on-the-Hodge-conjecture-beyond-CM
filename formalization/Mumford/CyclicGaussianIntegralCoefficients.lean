import Mumford.CyclicPeriodField
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! The denominator test for the normalized Gaussian cyclic curve. -/

namespace Mumford.CyclicGaussianIntegralCoefficients

open Polynomial Mumford.Cubic Mumford.CyclicPeriodField

noncomputable section

set_option maxHeartbeats 1200000

open scoped RatFunc

private theorem prime_pow_succ_not_dvd_squarefree_pow {q r : ℂ[X]} (hq : Prime q)
    (hr : Squarefree r) (n : ℕ) : ¬ q ^ (n + 1) ∣ r ^ n := by
  induction n with
  | zero =>
    simpa only [zero_add, pow_one, pow_zero, ← isUnit_iff_dvd_one] using hq.not_isUnit
  | succ n ih =>
    intro h
    apply ih
    exact Squarefree.pow_dvd_of_squarefree_of_pow_succ_dvd_mul_right hr hq
      (by simpa only [pow_succ' r] using h)

private theorem denominator_isUnit_of_pow_mul {r d : ℂ[X]} (hr : Squarefree r) (hd : d ≠ 0)
    {n k : ℕ} (hk : k < n) (h : d ^ n ∣ r ^ k) : IsUnit d := by
  by_contra hu
  obtain ⟨q, hq, hqd⟩ := WfDvdMonoid.exists_irreducible_factor hu hd
  apply prime_pow_succ_not_dvd_squarefree_pow hq.prime hr k
  exact (pow_dvd_pow q (Nat.succ_le_iff.mpr hk)).trans ((pow_dvd_pow_of_dvd hqd n).trans h)

private theorem fraction_polynomial_of_pow_mul {r : ℂ[X]} (hr : Squarefree r)
    {n k : ℕ} (hk : k < n) (c : RatFunc ℂ)
    (h : IsIntegral ℂ[X] (c ^ n * (algebraMap ℂ[X] (RatFunc ℂ) r) ^ k)) :
    ∃ q : ℂ[X], algebraMap ℂ[X] (RatFunc ℂ) q = c := by
  obtain ⟨s, hs⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral h
  let A := algebraMap ℂ[X] (RatFunc ℂ)
  have hd : A c.denom ≠ 0 := RatFunc.algebraMap_ne_zero c.denom_ne_zero
  have he : c.num ^ n * r ^ k = s * c.denom ^ n := by
    apply (FaithfulSMul.algebraMap_injective ℂ[X] (RatFunc ℂ))
    change A (c.num ^ n * r ^ k) = A (s * c.denom ^ n)
    rw [map_mul, map_mul, map_pow, map_pow, map_pow, hs]
    have hc : A c.num = c * A c.denom := (div_eq_iff hd).mp c.num_div_denom
    rw [hc, mul_pow]
    ring
  have hdvd : c.denom ^ n ∣ c.num ^ n * r ^ k := ⟨s, by simpa [mul_comm] using he⟩
  have hcop : IsCoprime (c.denom ^ n) (c.num ^ n) :=
    c.isCoprime_num_denom.symm.pow
  have hu := denominator_isUnit_of_pow_mul hr c.denom_ne_zero hk (hcop.dvd_of_dvd_mul_left hdvd)
  refine ⟨c.num * ↑hu.unit⁻¹, ?_⟩
  rw [map_mul]
  change A c.num * A (↑hu.unit⁻¹ : ℂ[X]) = c
  have he : A (↑hu.unit⁻¹ : ℂ[X]) = (A c.denom)⁻¹ := by
    have hi : (↑hu.unit⁻¹ : ℂ[X]) * c.denom = 1 := Units.inv_mul hu.unit
    have hh := congrArg A hi
    rw [map_mul, map_one] at hh
    exact (eq_inv_of_mul_eq_one_left hh)
  rw [he, ← div_eq_mul_inv]
  exact c.num_div_denom

theorem gaussianBranchPolynomial_squarefree (p : IncidenceIndex → ℂ) (hp : Function.Injective p) :
    Squarefree (coverBranchPolynomial .gaussian p) := by
  have he : coverBranchPolynomial .gaussian p = ∏ i : IncidenceIndex, (X - C (p i)) := by
    simp [coverBranchPolynomial, CoverType.firstExponent, firstBranchPolynomial, lastBranchPolynomial,
      Fintype.prod_sum_type, IncidenceIndex]
  rw [he]
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun i _ j _ h => ?_) (fun i _ => ?_)
  · exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr (hp.ne h)).isUnit).isRelPrime
  · exact (irreducible_X_sub_C (p i)).squarefree

/-- In a quartic Gaussian character, integrality of the fourth power of
the component forces its rational-function coefficient to be a polynomial. -/
theorem gaussian_polynomial_of_integral_power (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (i : Fin 4) (c : RatFunc ℂ)
    (h : IsIntegral ℂ[X] (c ^ 4 * (algebraMap ℂ[X] (RatFunc ℂ)
      (coverBranchPolynomial .gaussian p)) ^ (i : ℕ))) :
    ∃ q : ℂ[X], algebraMap ℂ[X] (RatFunc ℂ) q = c :=
  fraction_polynomial_of_pow_mul (gaussianBranchPolynomial_squarefree p hp) i.isLt c h

#print axioms gaussianBranchPolynomial_squarefree
#print axioms gaussian_polynomial_of_integral_power

end

end Mumford.CyclicGaussianIntegralCoefficients
