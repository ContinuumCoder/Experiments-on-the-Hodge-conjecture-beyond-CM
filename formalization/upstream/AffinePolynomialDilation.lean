import Mathlib

/-! A coefficient of a polynomial differential form of positive degree
cannot be invariant under simultaneous coordinate doubling. -/

namespace MumfordUpstream.AffinePolynomialDilation

open MvPolynomial
open scoped BigOperators

noncomputable section

variable {ι : Type*}

def dilation (r : ℂ) : MvPolynomial ι ℂ →ₐ[ℂ] MvPolynomial ι ℂ :=
  aeval (fun i => C r * X i)

@[simp] theorem dilation_X (r : ℂ) (i : ι) :
    dilation r (X i) = C r * X i := by simp [dilation]

private theorem dilation_monomial (r : ℂ) (d : ι →₀ ℕ) (a : ℂ) :
    dilation r (monomial d a) = C (r ^ d.sum (fun _ n => n)) * monomial d a := by
  classical
  rw [dilation, aeval_monomial, monomial_eq]
  simp only [algebraMap_eq, Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, map_pow]
  ac_rfl

theorem coeff_dilation (r : ℂ) (p : MvPolynomial ι ℂ) (d : ι →₀ ℕ) :
    (dilation r p).coeff d = r ^ d.sum (fun _ n => n) * p.coeff d := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial e a =>
      rw [dilation_monomial, coeff_C_mul, coeff_monomial]
      by_cases h : e = d
      · subst e
        simp
      · simp [h]
  | add p q hp hq =>
      simp [hp, hq, mul_add]

/-- The coefficient identity imposed by scale invariance on a positive
degree differential forces the coefficient to vanish. -/
theorem eq_zero_of_dilationWeight (k : ℕ) (hk : 0 < k) (p : MvPolynomial ι ℂ)
    (hp : C ((2 : ℂ) ^ k) * dilation 2 p = p) : p = 0 := by
  ext d
  have h := congrArg (fun p : MvPolynomial ι ℂ => p.coeff d) hp
  rw [coeff_C_mul, coeff_dilation, ← mul_assoc, ← pow_add] at h
  by_contra hc
  have h' : p.coeff d ≠ 0 := by simpa using hc
  have he : (2 : ℂ) ^ (k + d.sum (fun _ n => n)) = 1 :=
    mul_right_cancel₀ h' (h.trans (one_mul _).symm)
  have hnorm := congrArg (fun z : ℂ => ‖z‖) he
  have htwo : ‖(2 : ℂ)‖ = (2 : ℝ) := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) from by norm_cast, Complex.norm_real]
    norm_num
  simp only [norm_pow, norm_one, htwo] at hnorm
  have hpos : 1 < (2 : ℝ) ^ (k + d.sum (fun _ n => n)) :=
    one_lt_pow₀ (by norm_num) (by omega)
  exact hpos.ne' hnorm

#print axioms eq_zero_of_dilationWeight

end
end MumfordUpstream.AffinePolynomialDilation
