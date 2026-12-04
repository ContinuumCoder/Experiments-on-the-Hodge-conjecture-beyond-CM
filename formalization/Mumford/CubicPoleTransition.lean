import Mathlib

/-!
# Polynomial bounds from the transition of double-pole sections

Inverting the base parameter sends a polynomial coefficient (p)
to the Laurent polynomial (k^d p(k^{-1})). Polynomiality is equivalent
to the degree bound (d). The transition weights in the five fibre
directions give the bounds (2,2,1,1,0) in the manuscript.
-/

namespace Mumford.Cubic

open Polynomial
open scoped LaurentPolynomial

noncomputable section

variable {K : Type*} [Field K]

def reciprocalShift (d : ℕ) (p : K[X]) : K[T;T⁻¹] :=
  LaurentPolynomial.T (d : ℤ) * LaurentPolynomial.invert p.toLaurent

private theorem toLaurent_coeff_nat (p : K[X]) (n : ℕ) :
    p.toLaurent.coeff (n : ℤ) = p.coeff n := by
  rw [LaurentPolynomial.coeff_toLaurent]
  exact Finsupp.mapDomain_apply_of_injective Nat.castEmbedding.injective p.toFinsupp.coeff n

private theorem toLaurent_coeff_negative (p : K[X]) (j : ℤ) (hj : j < 0) :
    p.toLaurent.coeff j = 0 := by
  rw [LaurentPolynomial.coeff_toLaurent]
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨n, hn⟩
  change (n : ℤ) = j at hn
  omega

theorem reciprocalShift_coeff (d : ℕ) (p : K[X]) (n : ℕ) :
    (reciprocalShift d p).coeff ((d : ℤ) - (n : ℤ)) = p.coeff n := by
  simp only [reciprocalShift, LaurentPolynomial.T, AddMonoidAlgebra.coeff_single_mul_apply,
    one_mul, LaurentPolynomial.invert_apply]
  have hi : -(-(d : ℤ) + ((d : ℤ) - (n : ℤ))) = (n : ℤ) := by omega
  rw [hi, toLaurent_coeff_nat]

theorem reciprocalShift_is_polynomial_iff (d : ℕ) (p : K[X]) :
    (∃ q : K[X], q.toLaurent = reciprocalShift d p) ↔ p.natDegree ≤ d := by
  constructor
  · rintro ⟨q, hq⟩
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    have hj : (d : ℤ) - (n : ℤ) < 0 := sub_neg.mpr (by exact_mod_cast hn)
    have he := congrArg (fun f : K[T;T⁻¹] => f.coeff ((d : ℤ) - (n : ℤ))) hq
    rw [toLaurent_coeff_negative q _ hj, reciprocalShift_coeff] at he
    exact he.symm
  · intro hp
    let q := ∑ i ∈ Finset.range (d + 1), monomial (d - i) (p.coeff i)
    refine ⟨q, ?_⟩
    have he := congrArg (toLaurent (R := K))
      (p.as_sum_range' (d + 1) (Nat.lt_succ_of_le hp))
    simp only [map_sum, Polynomial.toLaurent_C_mul_T] at he
    unfold reciprocalShift
    rw [he]
    simp only [q, map_sum, Polynomial.toLaurent_C_mul_T, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hid : i ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [Int.ofNat_sub hid, sub_eq_add_neg, LaurentPolynomial.T_add, map_mul,
      LaurentPolynomial.invert_C, LaurentPolynomial.invert_T]
    ring

/-- The determinant of the fibre-coordinate transition. -/
theorem doublePole_fibre_transition_det (h : K) (hh : h ≠ 0) :
    (Matrix.diagonal (![h, 1, 1, h, h⁻¹] : Fin 5 → K)).det = h := by
  rw [Matrix.det_diagonal]
  simp [Fin.prod_univ_succ, mul_inv_cancel₀ hh]

/-- Scalar coefficient of the volume-form transition, with
`dh = -h² dk` and `Θ = h Θ∞`. -/
theorem doublePole_volume_transition (h : K) (hh : h ≠ 0) :
    (Matrix.diagonal (![h, 1, 1, h, h⁻¹] : Fin 5 → K)).det⁻¹ * (-h ^ 2) / h ^ 2 =
      -h⁻¹ := by
  rw [doublePole_fibre_transition_det h hh]
  field_simp

theorem doublePole_numerator_transition
    (h e x b f z A B C D E : K) (hh : h ≠ 0) :
    (-h⁻¹) * (e * h⁻¹ * A + x * h⁻¹ * B + b * C + f * D + z * h * E) =
      -(e * h⁻¹ ^ 2 * A + x * h⁻¹ ^ 2 * B + b * h⁻¹ * C + f * h⁻¹ * D + z * E) := by
  field_simp

/-- The five conditions for the coefficients (A,B,C,D,E). The omitted
minus sign in each Laurent expression does not affect polynomiality. -/
def globalDoublePoleTransition (A B C D E : K[X]) : Prop :=
  (∃ q : K[X], q.toLaurent = reciprocalShift 2 A) ∧
  (∃ q : K[X], q.toLaurent = reciprocalShift 2 B) ∧
  (∃ q : K[X], q.toLaurent = reciprocalShift 1 C) ∧
  (∃ q : K[X], q.toLaurent = reciprocalShift 1 D) ∧
  (∃ q : K[X], q.toLaurent = reciprocalShift 0 E)

theorem globalDoublePoleTransition_iff_degrees (A B C D E : K[X]) :
    globalDoublePoleTransition A B C D E ↔
      A.natDegree ≤ 2 ∧ B.natDegree ≤ 2 ∧ C.natDegree ≤ 1 ∧ D.natDegree ≤ 1 ∧
        E.natDegree ≤ 0 := by
  simp only [globalDoublePoleTransition, reciprocalShift_is_polynomial_iff]

end

end Mumford.Cubic
