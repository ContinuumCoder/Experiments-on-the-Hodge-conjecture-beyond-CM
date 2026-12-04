import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic

/-! # Incidence coordinates for ordered points on the line

Evaluation on the first four points is a coordinate system on the cubic
polynomials. The coefficients of the other incidence forms are their
Lagrange evaluations. The minor used in the compact-model charts is
nonzero whenever the corresponding six points are distinct.
-/

namespace Mumford.Cubic

open Polynomial

noncomputable section

variable {K : Type*} [Field K]

def incidenceCoefficient (t : Fin 4 → K) (q : K) (j : Fin 4) : K :=
  (Lagrange.basis Finset.univ t j).eval q

theorem eval_eq_sum_incidenceCoefficients (t : Fin 4 → K) (ht : Function.Injective t)
    (p : K[X]) (hp : p.degree < 4) (q : K) :
    p.eval q = ∑ j, incidenceCoefficient t q j * p.eval (t j) := by
  have hdegree : p.degree < (Finset.univ : Finset (Fin 4)).card := by simpa using hp
  have hi := Lagrange.eq_interpolate (s := Finset.univ) (v := t) ht.injOn hdegree
  nth_rw 1 [hi]
  rw [Lagrange.interpolate_apply, eval_finsetSum]
  simp [incidenceCoefficient, mul_comm]

private theorem incidenceCoefficient_two (t : Fin 4 → K) (q : K) :
    incidenceCoefficient t q 2 =
      ((q - t 0) * (q - t 1) * (q - t 3)) / ((t 2 - t 0) * (t 2 - t 1) * (t 2 - t 3)) := by
  have h : (Finset.univ : Finset (Fin 4)).erase 2 = {0, 1, 3} := by decide
  rw [incidenceCoefficient, Lagrange.basis, h]
  simp [Lagrange.basisDivisor, div_eq_mul_inv, mul_inv_rev]
  ring

private theorem incidenceCoefficient_three (t : Fin 4 → K) (q : K) :
    incidenceCoefficient t q 3 =
      ((q - t 0) * (q - t 1) * (q - t 2)) / ((t 3 - t 0) * (t 3 - t 1) * (t 3 - t 2)) := by
  have h : (Finset.univ : Finset (Fin 4)).erase 3 = {0, 1, 2} := by decide
  rw [incidenceCoefficient, Lagrange.basis, h]
  simp [Lagrange.basisDivisor, div_eq_mul_inv, mul_inv_rev]
  ring

/-- The three factors in the determinant condition of §2.2 are units
for any distinct ordered branch points. -/
theorem chartIncidenceMinor_ne_zero (t : Fin 4 → K) (ht : Function.Injective t)
    (q r : K) (hq : ∀ j, q ≠ t j) (hr : ∀ j, r ≠ t j) (hqr : q ≠ r) :
    incidenceCoefficient t q 2 * incidenceCoefficient t r 2 *
      (incidenceCoefficient t q 2 * incidenceCoefficient t r 3 -
        incidenceCoefficient t q 3 * incidenceCoefficient t r 2) ≠ 0 := by
  let d₂ := (t 2 - t 0) * (t 2 - t 1) * (t 2 - t 3)
  let d₃ := (t 3 - t 0) * (t 3 - t 1) * (t 3 - t 2)
  have h₂ : d₂ ≠ 0 := mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (ht.ne (by decide)))
    (sub_ne_zero.mpr (ht.ne (by decide)))) (sub_ne_zero.mpr (ht.ne (by decide)))
  have h₃ : d₃ ≠ 0 := mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (ht.ne (by decide)))
    (sub_ne_zero.mpr (ht.ne (by decide)))) (sub_ne_zero.mpr (ht.ne (by decide)))
  have eq : incidenceCoefficient t q 2 * incidenceCoefficient t r 3 -
      incidenceCoefficient t q 3 * incidenceCoefficient t r 2 =
        ((q - t 0) * (q - t 1) * (r - t 0) * (r - t 1) * (t 3 - t 2) * (q - r)) / (d₂ * d₃) := by
    rw [incidenceCoefficient_two, incidenceCoefficient_two, incidenceCoefficient_three, incidenceCoefficient_three]
    change _ / d₂ * (_ / d₃) - _ / d₃ * (_ / d₂) = _
    field_simp [h₂, h₃]
    ring
  rw [eq, incidenceCoefficient_two, incidenceCoefficient_two]
  refine mul_ne_zero (mul_ne_zero ?_ ?_) (div_ne_zero ?_ (mul_ne_zero h₂ h₃))
  · exact div_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (hq 0)) (sub_ne_zero.mpr (hq 1)))
      (sub_ne_zero.mpr (hq 3))) h₂
  · exact div_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (hr 0)) (sub_ne_zero.mpr (hr 1)))
      (sub_ne_zero.mpr (hr 3))) h₂
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (hq 0))
      (sub_ne_zero.mpr (hq 1))) (sub_ne_zero.mpr (hr 0))) (sub_ne_zero.mpr (hr 1)))
      (sub_ne_zero.mpr (ht.ne (by decide)))) (sub_ne_zero.mpr hqr)

#print axioms eval_eq_sum_incidenceCoefficients
#print axioms chartIncidenceMinor_ne_zero

end

end Mumford.Cubic
