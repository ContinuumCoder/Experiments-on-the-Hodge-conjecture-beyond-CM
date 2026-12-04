import Mumford.CyclicPeriodReciprocalNormalization
import Mathlib.Algebra.Polynomial.Reverse

/-! The reciprocal chart bounds a polynomial numerator without a choice
of a branch parameter or a local primitive. -/

namespace Mumford.CyclicPeriodField

open Polynomial Mumford.Cubic
open scoped RatFunc

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

private abbrev K := RatFunc ℂ

private theorem reciprocalPolynomial_reverse (f : ℂ[X]) :
    (RatFunc.X : K)^f.natDegree * reciprocalRatFunc (algebraMap ℂ[X] K f) =
      algebraMap ℂ[X] K f.reverse := by
  let s : K := RatFunc.X
  have hs : s ≠ 0 := RatFunc.X_ne_zero
  let : Invertible s⁻¹ := invertibleOfNonzero (inv_ne_zero hs)
  have hRev := Polynomial.eval₂_reverse_mul_pow (algebraMap ℂ K) s⁻¹ f
  have hinv : ⅟(s⁻¹) = s := by rw [invOf_eq_inv, inv_inv]
  rw [hinv] at hRev
  have hsRev : f.reverse.eval₂ (algebraMap ℂ K) s = algebraMap ℂ[X] K f.reverse :=
    RatFunc.aeval_X_left_eq_algebraMap f.reverse
  rw [hsRev] at hRev
  change algebraMap ℂ[X] K f.reverse * (s⁻¹)^f.natDegree = aeval (s⁻¹) f at hRev
  rw [← reciprocalRatFunc_polynomial] at hRev
  change s^f.natDegree * _ = _
  rw [← hRev, inv_pow, mul_left_comm,
    mul_inv_cancel₀ (pow_ne_zero _ hs), mul_one]

/-- If the reciprocal of a polynomial, multiplied by the indicated power of
the reciprocal coordinate, is regular on the chosen reciprocal affine open,
then the original polynomial has at most the indicated degree. -/
theorem natDegree_le_of_reciprocalBase (b : CoverType) (p : IncidenceIndex → ℂ)
    (f : ℂ[X]) (n : ℕ) (a : ReciprocalBaseRing b p)
    (h : (RatFunc.X : K)^n * reciprocalRatFunc (algebraMap ℂ[X] K f) =
      algebraMap (ReciprocalBaseRing b p) K a) : f.natDegree ≤ n := by
  by_contra! hDegree
  have hf : f ≠ 0 := by
    intro hZero
    simp only [hZero, natDegree_zero] at hDegree
    omega
  let Q := coverReciprocalPolynomial b p
  let A := ReciprocalBaseRing b p
  let m := f.natDegree - n
  have hm : m ≠ 0 := Nat.sub_ne_zero_of_lt hDegree
  have hmEq : m + n = f.natDegree := Nat.sub_add_cancel hDegree.le
  have hre : algebraMap ℂ[X] K f.reverse = (RatFunc.X : K)^m * algebraMap A K a := by
    rw [← reciprocalPolynomial_reverse f, ← h, ← mul_assoc, ← pow_add, hmEq]
  obtain ⟨j, aNum, hNum⟩ := IsLocalization.Away.surj Q a
  change a * (algebraMap ℂ[X] A Q)^j = algebraMap ℂ[X] A aNum at hNum
  have hNumK : algebraMap A K a * (algebraMap ℂ[X] K Q)^j = algebraMap ℂ[X] K aNum := by
    simpa only [map_mul, map_pow, ← IsScalarTower.algebraMap_apply ℂ[X] A K] using
      congrArg (algebraMap A K) hNum
  have hPolynomial : f.reverse * Q^j = X^m * aNum := by
    apply IsFractionRing.injective ℂ[X] K
    rw [map_mul, map_mul, map_pow, map_pow, RatFunc.algebraMap_X, hre, mul_assoc, hNumK]
  have hAtZero := congrArg (Polynomial.eval 0) hPolynomial
  rw [eval_mul, eval_mul, eval_pow, eval_pow, eval_X, zero_pow hm, zero_mul,
    ← coeff_zero_eq_eval_zero, coeff_zero_reverse, show Q.eval 0 = 1 from coverReciprocalPolynomial_eval_zero b p,
    one_pow, mul_one] at hAtZero
  exact leadingCoeff_ne_zero.mpr hf hAtZero

/-- A polynomial coefficient for the first character that extends over the
actual reciprocal chart is constant. -/
theorem constant_of_reciprocalBase (b : CoverType) (p : IncidenceIndex → ℂ)
    (f : ℂ[X]) (a : ReciprocalBaseRing b p)
    (h : reciprocalRatFunc (algebraMap ℂ[X] K f) = algebraMap (ReciprocalBaseRing b p) K a) :
    ∃ c : ℂ, f = C c := by
  refine ⟨f.coeff 0, eq_C_of_natDegree_eq_zero ?_⟩
  have hdegree := natDegree_le_of_reciprocalBase b p f 0 a (by simpa only [pow_zero, one_mul] using h)
  exact Nat.eq_zero_of_le_zero hdegree

#print axioms natDegree_le_of_reciprocalBase
#print axioms constant_of_reciprocalBase

end

end Mumford.CyclicPeriodField
