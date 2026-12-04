import Mumford.CubicFrameInitial
import Mathlib.Algebra.MvPolynomial.Funext

/-! Scalar-line Taylor identities determine the corresponding polynomial
identities in the moving frame. -/

namespace Mumford.CubicPlaneConfiguration

open MvPolynomial Mumford.CubicDivisorTransition

noncomputable section

variable {R : Type*} [CommRing R]

theorem frameLineCoefficient_eval (A : CubicCoefficients R) (p : Fin 5 → R)
    (v : Fin 4 → Fin 5 → R) (w : Fin 4 → R) (n : ℕ) :
    eval w (frameLineCoefficient A p v n) = (linePolynomial A p (fun j => ∑ i, v i j * w i)).coeff n := by
  have hA : (A.map C).map (eval w) = A := by
    cases A
    simp [CubicCoefficients.map, LinearCoefficients.map]
  have hp : (eval w) ∘ (C ∘ p) = p := by funext j; simp
  have hv : (eval w) ∘ (fun j => ∑ i, C (v i j) * X i) = fun j => ∑ i, v i j * w i := by
    funext j
    simp
  change eval w ((linePolynomial (A.map C) (C ∘ p) (fun j => ∑ i, C (v i j) * X i)).coeff n) = _
  rw [lineCoefficient_map, hA, hp, hv]

/-- A leading coefficient computation along every direction of an
inverse frame is the exact cubic truncation of the actual polynomial. -/
theorem frameLineCoefficient_from_leading {K : Type*} [Field K] [Infinite K]
    (A : CubicCoefficients K) (p : Fin 5 → K) (v : Fin 4 → Fin 5 → K) (κ : K)
    (h : ∀ w : Fin 4 → K, Polynomial.X ^ 4 ∣ (linePolynomial A p (fun j => ∑ i, v i j * w i)) -
      Polynomial.X ^ 3 * Polynomial.C (κ * w 0 * w 1 * w 2)) :
    (∀ n < 3, frameLineCoefficient A p v n = 0) ∧
      frameLineCoefficient A p v 3 = C κ * X 0 * X 1 * X 2 := by
  have hc (w : Fin 4 → K) (n : ℕ) (hn : n < 4) :
      eval w (frameLineCoefficient A p v n) = if 3 = n then κ * w 0 * w 1 * w 2 else 0 := by
    rw [frameLineCoefficient_eval]
    have hz := (Polynomial.X_pow_dvd_iff.mp (h w)) n hn
    rw [Polynomial.coeff_sub, mul_comm (Polynomial.X ^ 3), Polynomial.C_mul_X_pow_eq_monomial,
      Polynomial.coeff_monomial] at hz
    simpa only [Finsupp.single_apply] using sub_eq_zero.mp hz
  constructor
  · intro n hn
    apply MvPolynomial.funext
    intro w
    rw [hc w n (by omega), ite_eq_right (by omega), map_zero]
  · apply MvPolynomial.funext
    intro w
    rw [hc w 3 (by decide)]
    simp

#print axioms frameLineCoefficient_eval
#print axioms frameLineCoefficient_from_leading

end

end Mumford.CubicPlaneConfiguration
