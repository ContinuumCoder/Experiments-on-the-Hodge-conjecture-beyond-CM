import Mumford.CubicPoleTransition
import Mumford.CubicPointFiltration

/-!
# The global odd numerator from the two point conditions

The Laurent transition is used to obtain the degree bounds on arbitrary
coefficient polynomials. With those bounds, the actual translated
polynomial at each of the two points gives the finite jet system.
-/

namespace Mumford.Cubic

open Polynomial

noncomputable section

variable {K : Type*} [Field K]

private theorem quadratic_coefficients (p : K[X]) (hp : p.natDegree ≤ 2) :
    p = C (p.coeff 0) + C (p.coeff 1) * X + C (p.coeff 2) * X ^ 2 := by
  simpa [Finset.sum_range_succ] using
    p.as_sum_range_C_mul_X_pow' (n := 3) (Nat.lt_succ_of_le hp)

private theorem linear_coefficients (p : K[X]) (hp : p.natDegree ≤ 1) :
    p = C (p.coeff 0) + C (p.coeff 1) * X := by
  simpa [Finset.sum_range_succ] using
    p.as_sum_range_C_mul_X_pow' (n := 2) (Nat.lt_succ_of_le hp)

theorem regularDoublePoleCoefficient_representation (A B C D E : K[X])
    (h : globalDoublePoleTransition A B C D E) :
    ∃ N : OddNumerator K, N.A = A ∧ N.B = B ∧ N.C = C ∧ N.D = D := by
  obtain ⟨hA, hB, hC, hD, _⟩ := (globalDoublePoleTransition_iff_degrees A B C D E).mp h
  let N : OddNumerator K :=
    ⟨A.coeff 0, A.coeff 1, A.coeff 2, B.coeff 0, B.coeff 1, B.coeff 2,
      C.coeff 0, C.coeff 1, D.coeff 0, D.coeff 1⟩
  exact ⟨N, (quadratic_coefficients A hA).symm, (quadratic_coefficients B hB).symm,
    (linear_coefficients C hC).symm, (linear_coefficients D hD).symm⟩

/-- The numerator on the translated chart, before any degree bound is imposed. -/
def translatedGlobalNumerator (A B C D : K[X]) (h x b f : K) : JetPolynomial K :=
  let H := MvPolynomial.C h + MvPolynomial.X (0 : Fin 5)
  A.eval₂ MvPolynomial.C H +
    (MvPolynomial.C x + MvPolynomial.X 1) * B.eval₂ MvPolynomial.C H +
    (MvPolynomial.C b + MvPolynomial.X 2) * C.eval₂ MvPolynomial.C H +
    (MvPolynomial.C f + MvPolynomial.X 3) * D.eval₂ MvPolynomial.C H

theorem translatedGlobalNumerator_eq_translatedPolynomial (N : OddNumerator K) (h x b f : K) :
    translatedGlobalNumerator N.A N.B N.C N.D h x b f = N.translatedPolynomial h x b f := by
  simp [translatedGlobalNumerator, OddNumerator.translatedPolynomial, OddNumerator.A,
    OddNumerator.B, OddNumerator.C, OddNumerator.D, eval₂_mul, eval₂_add, eval₂_pow]

theorem regularZFreePoleNumerator_eq_zero (A B C D : K[X])
    (hregular : globalDoublePoleTransition A B C D 0)
    {h₁ : K} (h₁_ne : h₁ ≠ 0)
    (h₀ : translatedGlobalNumerator A B C D 0 0 0 0 ∈ jetVanishingIdeal K)
    (h₁jet : translatedGlobalNumerator A B C D h₁ 1 0 (-1) ∈ jetVanishingIdeal K)
    (x b f : K) :
    A + Polynomial.C x * B + Polynomial.C b * C + Polynomial.C f * D = 0 := by
  obtain ⟨N, hA, hB, hC, hD⟩ := regularDoublePoleCoefficient_representation _ _ _ _ _ hregular
  rw [← hA, ← hB, ← hC, ← hD, translatedGlobalNumerator_eq_translatedPolynomial] at h₀ h₁jet
  rw [← hA, ← hB, ← hC, ← hD]
  exact N.numerator_eq_zero_of_local_quotients h₁_ne h₀ h₁jet x b f

theorem negative_involution_forces_cover_coefficient_zero [CharZero K] (A E : K[X])
    (hodd : ∀ z : K, -(A + C (-z) * E) = -(A + C z * E)) :
    E = 0 := by
  have hz := hodd 1
  simp only [map_neg, map_one, neg_mul, one_mul] at hz
  have htwo : (2 : K[X]) * E = 0 := by linear_combination hz
  exact (mul_eq_zero.mp htwo).resolve_left (by norm_num)

theorem regularOddPoleNumerator_eq_zero [CharZero K] (A B C D E : K[X])
    (hregular : globalDoublePoleTransition A B C D E)
    (hodd : ∀ z : K, -(A + Polynomial.C (-z) * E) = -(A + Polynomial.C z * E))
    {h₁ : K} (h₁_ne : h₁ ≠ 0)
    (h₀ : translatedGlobalNumerator A B C D 0 0 0 0 ∈ jetVanishingIdeal K)
    (h₁jet : translatedGlobalNumerator A B C D h₁ 1 0 (-1) ∈ jetVanishingIdeal K)
    (x b f z : K) :
    A + Polynomial.C x * B + Polynomial.C b * C + Polynomial.C f * D + Polynomial.C z * E = 0 := by
  have hE := negative_involution_forces_cover_coefficient_zero A E hodd
  subst E
  simpa using regularZFreePoleNumerator_eq_zero A B C D hregular h₁_ne h₀ h₁jet x b f

end

end Mumford.Cubic
