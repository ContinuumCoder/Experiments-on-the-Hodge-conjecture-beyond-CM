import Mumford.CyclicGaussianIntegralCoefficients
import Mumford.CyclicPeriodUnbranchedAlgebra
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Perfect

/-! The denominators of the six characters in the Eisenstein normalization. -/

namespace Mumford.CyclicEisensteinIntegralCoefficients

open Polynomial Mumford.Cubic Mumford.CyclicPeriodField

noncomputable section

private abbrev P := firstBranchPolynomial (K := ℂ)
private abbrev Q := lastBranchPolynomial (K := ℂ)

def characterDenominator (p : IncidenceIndex → ℂ) (i : Fin 6) : ℂ[X] :=
  if i.val < 3 then 1 else P p

private theorem product_ne_zero (p : IncidenceIndex → ℂ) : P p * Q p ≠ 0 := by
  simpa only [coverBranchPolynomial, CoverType.firstExponent, pow_one]
    using coverBranchPolynomial_ne_zero .gaussian p

theorem firstBranchPolynomial_ne_zero (p : IncidenceIndex → ℂ) : P p ≠ 0 :=
  left_ne_zero_of_mul (product_ne_zero p)

theorem lastBranchPolynomial_ne_zero (p : IncidenceIndex → ℂ) : Q p ≠ 0 :=
  right_ne_zero_of_mul (product_ne_zero p)

private theorem denominator_dvd_characterDenominator (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p) (i : Fin 6) (d : ℂ[X]) (hd : d ≠ 0)
    (h : d ^ 6 ∣ (coverBranchPolynomial .eisenstein p) ^ (i : ℕ)) :
    d ∣ characterDenominator p i := by
  classical
  have hP := firstBranchPolynomial_ne_zero p
  have hQ := lastBranchPolynomial_ne_zero p
  have hs : characterDenominator p i ≠ 0 := by
    unfold characterDenominator
    split <;> simp [hP]
  apply (IsAlgClosed.dvd_iff_roots_le_roots hd hs).mpr
  apply Multiset.le_iff_count.mpr
  intro z
  have hsp : (P p * Q p).Separable := PerfectField.separable_iff_squarefree.mpr (by
    simpa only [coverBranchPolynomial, CoverType.firstExponent, pow_one]
      using Mumford.CyclicGaussianIntegralCoefficients.gaussianBranchPolynomial_squarefree p hp)
  have hcount := Polynomial.count_roots_le_one hsp z
  rw [roots_mul (product_ne_zero p), Multiset.count_add] at hcount
  have hmul := mul_ne_zero (pow_ne_zero 2 hP) hQ
  change d ^ 6 ∣ ((P p)^2 * Q p)^ (i : ℕ) at h
  have hr := Multiset.le_iff_count.mp (roots.le_of_dvd (pow_ne_zero (i : ℕ) hmul) h) z
  rw [roots_pow, roots_pow, Multiset.count_nsmul, Multiset.count_nsmul, roots_mul hmul,
    Multiset.count_add, roots_pow, Multiset.count_nsmul] at hr
  have hi := i.isLt
  by_cases ha : (P p).roots.count z = 0
  · have hz : d.roots.count z = 0 := by
      have hQz : (Q p).roots.count z = 0 ∨ (Q p).roots.count z = 1 := by omega
      rcases hQz with hQz | hQz <;>
        simp only [ha, hQz, mul_zero, zero_add, mul_one] at hr <;> omega
    rw [hz]
    exact Nat.zero_le _
  · have hPz : (P p).roots.count z = 1 := by omega
    have hQz : (Q p).roots.count z = 0 := by omega
    simp only [hPz, hQz, mul_one, add_zero] at hr
    unfold characterDenominator
    by_cases hi' : i.val < 3
    · simp only [ite_eq_left hi', roots_one]
      omega
    · simp only [ite_eq_right hi', hPz]
      omega

/-- The first three character coefficients are polynomial. For the last
three, multiplication by the product of the double-branch factors suffices. -/
theorem eisenstein_coefficient_of_integral_power (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p) (i : Fin 6) (c : RatFunc ℂ)
    (h : IsIntegral ℂ[X] (c ^ 6 * (algebraMap ℂ[X] (RatFunc ℂ)
      (coverBranchPolynomial .eisenstein p)) ^ (i : ℕ))) :
    ∃ a : ℂ[X], algebraMap ℂ[X] (RatFunc ℂ) a =
      c * algebraMap ℂ[X] (RatFunc ℂ) (characterDenominator p i) := by
  obtain ⟨s, hs⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral h
  let A := algebraMap ℂ[X] (RatFunc ℂ)
  have hd : A c.denom ≠ 0 := RatFunc.algebraMap_ne_zero c.denom_ne_zero
  have hc : A c.num = c * A c.denom := (div_eq_iff hd).mp c.num_div_denom
  let r := coverBranchPolynomial .eisenstein p
  have he : c.num ^ 6 * r ^ (i : ℕ) = s * c.denom ^ 6 := by
    apply (FaithfulSMul.algebraMap_injective ℂ[X] (RatFunc ℂ))
    change A (c.num ^ 6 * r ^ (i : ℕ)) = A (s * c.denom ^ 6)
    rw [map_mul, map_mul, map_pow, map_pow, map_pow, hs, hc, mul_pow]
    ring
  have hdvd : c.denom ^ 6 ∣ c.num ^ 6 * r ^ (i : ℕ) := ⟨s, by simpa [mul_comm] using he⟩
  have hcop : IsCoprime (c.denom ^ 6) (c.num ^ 6) := c.isCoprime_num_denom.symm.pow
  obtain ⟨q, hq⟩ := denominator_dvd_characterDenominator p hp i c.denom c.denom_ne_zero
    (hcop.dvd_of_dvd_mul_left hdvd)
  refine ⟨c.num * q, ?_⟩
  change A (c.num * q) = c * A (characterDenominator p i)
  rw [map_mul, hq, map_mul, hc, mul_assoc]

#print axioms eisenstein_coefficient_of_integral_power

end

end Mumford.CyclicEisensteinIntegralCoefficients
