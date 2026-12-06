import Mumford.DoublePlaneProjection

/-! The conic discriminants at the three reference branch nodes are
simultaneously nonzero for a choice of slope. -/

namespace Mumford.DoubleSolid

open scoped Polynomial

noncomputable section

set_option maxHeartbeats 1000000

def quadraticCoefficientDiscriminant {R : Type*} [CommRing R] (Q : R[X]) : R :=
  Q.coeff 1 ^ 2 - 4 * Q.coeff 2 * Q.coeff 0

private theorem quadraticCoefficientDiscriminant_of_linear_product
    {R : Type*} [CommRing R] (e a b c d : R) :
    quadraticCoefficientDiscriminant
      (Polynomial.C e * ((Polynomial.C c + Polynomial.C a * Polynomial.X) *
        (Polynomial.C d + Polynomial.C b * Polynomial.X))) =
      e^2 * (a*d-b*c)^2 := by
  have h : (Polynomial.C e * ((Polynomial.C c + Polynomial.C a * Polynomial.X) *
      (Polynomial.C d + Polynomial.C b * Polynomial.X)) : R[X]) =
    Polynomial.C (e*a*b) * Polynomial.X ^ 2 + Polynomial.C (e*(a*d+b*c)) * Polynomial.X +
      Polynomial.C (e*c*d) := by
    simp only [map_mul, map_add]
    ring
  rw [h]
  simp only [quadraticCoefficientDiscriminant, Polynomial.coeff_add, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C, Nat.reduceEqDiff, ite_true,
    ite_false, mul_one, mul_zero, zero_add, add_zero]
  exact conicDiscriminant_of_product e a b c d

private theorem quadraticCoefficientDiscriminant_after_radial_factor
    {R : Type*} [CommRing R] (e a b c d : R) :
    quadraticCoefficientDiscriminant
      ((Polynomial.X * (Polynomial.C e * ((Polynomial.C c + Polynomial.C a * Polynomial.X) *
        (Polynomial.C d + Polynomial.C b * Polynomial.X)))).divX) =
      e^2 * (a*d-b*c)^2 := by
  have h (Q : R[X]) : (Polynomial.X * Q).divX = Q := by
    apply Polynomial.ext
    intro n
    rw [Polynomial.coeff_divX, Polynomial.coeff_X_mul]
  rw [h]
  exact quadraticCoefficientDiscriminant_of_linear_product e a b c d

variable {K : Type*} [Field K] [Infinite K]

def referenceResidualCubic (e : K) (z β k : Fin 3 → K) (u y : K) : K[X] :=
  Polynomial.C e * ∏ i, (Polynomial.C (β i * (z i-y)) + Polynomial.C (k i-β i*u)*Polynomial.X)

/-- The generic conic obtained by projecting from any of the three line
intersections in the product reference fibre has nonzero discriminant
at one common slope. -/
theorem exists_referenceSlope_nonzeroDiscriminants (e : K) (he : e ≠ 0)
    (z β k : Fin 3 → K) (hz : Function.Injective z) (hβ : ∀ i, β i ≠ 0) :
    ∃ u : K, ∀ q : Fin 3,
      quadraticCoefficientDiscriminant (referenceResidualCubic e z β k u (z q)).divX ≠ 0 := by
  obtain ⟨u, hLin, hSlope⟩ := exists_referenceConicSlope z β k hz hβ
  let b (i : Fin 3) := k i-β i*u
  let c (q i : Fin 3) := β i*(z i-z q)
  let qForm (q i : Fin 3) := Polynomial.C (c q i) + Polynomial.C (b i)*Polynomial.X
  have hForm (q : Fin 3) : qForm q q = Polynomial.C (b q)*Polynomial.X := by
    simp [qForm, c]
  have h (q i j : Fin 3) (hij : i ≠ j)
      (hEq : referenceResidualCubic e z β k u (z q) =
        Polynomial.X * (Polynomial.C (e*b q) * (qForm q i * qForm q j))) :
      quadraticCoefficientDiscriminant (referenceResidualCubic e z β k u (z q)).divX ≠ 0 := by
    rw [hEq]
    change quadraticCoefficientDiscriminant
      ((Polynomial.X * (Polynomial.C (e*b q) *
        ((Polynomial.C (c q i) + Polynomial.C (b i)*Polynomial.X) *
          (Polynomial.C (c q j) + Polynomial.C (b j)*Polynomial.X)))).divX) ≠ 0
    rw [quadraticCoefficientDiscriminant_after_radial_factor]
    exact mul_ne_zero (pow_ne_zero 2 (mul_ne_zero he (hLin q))) (pow_ne_zero 2 (hSlope i j q hij))
  refine ⟨u, fun q => ?_⟩
  fin_cases q
  · apply h 0 1 2 (by decide)
    change Polynomial.C e * ∏ i, qForm 0 i =
      Polynomial.X * (Polynomial.C (e*b 0) * (qForm 0 1 * qForm 0 2))
    rw [Fin.prod_univ_three, hForm, Polynomial.C_mul]
    ring
  · apply h 1 0 2 (by decide)
    change Polynomial.C e * ∏ i, qForm 1 i =
      Polynomial.X * (Polynomial.C (e*b 1) * (qForm 1 0 * qForm 1 2))
    rw [Fin.prod_univ_three, hForm, Polynomial.C_mul]
    ring
  · apply h 2 0 1 (by decide)
    change Polynomial.C e * ∏ i, qForm 2 i =
      Polynomial.X * (Polynomial.C (e*b 2) * (qForm 2 0 * qForm 2 1))
    rw [Fin.prod_univ_three, hForm, Polynomial.C_mul]
    ring

#print axioms exists_referenceSlope_nonzeroDiscriminants

end
end Mumford.DoubleSolid
