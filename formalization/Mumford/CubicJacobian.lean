import Mumford.CubicCharts

/-!
# Jacobian criteria in the finite and infinity charts

The predicates below use the printed coordinates and differentiate before
specializing a chart, including a separate equation for the restriction to
the divisor `e=0`.
-/

namespace Mumford.Cubic

open MvPolynomial

/-- The polynomial `150Θ∞` after clearing the powers of the transition coordinate. -/
def scaledCubicInfinity {R : Type*} [CommRing R] (k e b f x z : R) : R :=
  150 * e * z ^ 2 -
    40 * b * ((15 * k - 6) * x + 20 * (b + f) + 5 * e) * (k * x + f) -
    (1 + 5 * k) * (5 * b + 2 * e - 10 * f) *
      (-(2 + 5 * k) * x + 12 * b + 5 * e - 20 * f) *
      (-(16 + 35 * k) * x + 70 * b + 30 * e - 105 * f)

section Jacobian

variable {K : Type*} [Field K]

theorem scaledCubicInfinity_transition (k e b f x z : K) (hk : k ≠ 0) :
    scaledCubicInfinity k e b f x z =
      k * scaledCubicEquation (1 / k) (k * e) b f (k * x) (z / k) := by
  unfold scaledCubicInfinity scaledCubicEquation
  field_simp

noncomputable section

def finitePartialDerivative (j : Fin 6) (a : Fin 6 → K) : K :=
  eval a (pderiv j (scaledCubicEquation (X 0) (X 1) (X 2) (X 3) (X 4) (X 5)))

def infinityPartialDerivative (j : Fin 6) (a : Fin 6 → K) : K :=
  eval a (pderiv j (scaledCubicInfinity (X 0) (X 1) (X 2) (X 3) (X 4) (X 5)))

def boundaryPartialDerivative (j : Fin 4) (a : Fin 4 → K) : K :=
  eval a (pderiv j (scaledCubicEquation (X 0) 0 (X 1) (X 2) (X 3) 0))

/-- `Jac₀`, in variable order `h,e,b,f,x,z`. -/
def FiniteJacobianVanishing (a : Fin 6 → K) : Prop :=
  scaledCubicEquation (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) = 0 ∧
    ∀ j, finitePartialDerivative j a = 0

/-- `Jac∞`, in variable order `k,e,b,f,x,z`. -/
def InfinityJacobianVanishing (a : Fin 6 → K) : Prop :=
  scaledCubicInfinity (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) = 0 ∧
    ∀ j, infinityPartialDerivative j a = 0

/-- `Jacₑ`, in variable order `h,b,f,x`. -/
def BoundaryJacobianVanishing (a : Fin 4 → K) : Prop :=
  scaledCubicEquation (a 0) 0 (a 1) (a 2) (a 3) 0 = 0 ∧
    ∀ j, boundaryPartialDerivative j a = 0

theorem pderiv_ofNat {R σ : Type*} [Field R] (j : σ) (n : ℕ) [n.AtLeastTwo] :
    pderiv j (ofNat(n) : MvPolynomial σ R) = 0 := by
  change pderiv j (C (ofNat(n) : R)) = 0
  rw [pderiv_C]

theorem finitePartialDerivative_z (h e b f x z : K) :
    finitePartialDerivative 5 ![h, e, b, f, x, z] = 300 * e * z := by
  simp [finitePartialDerivative, scaledCubicEquation, pderiv_ofNat, smul_eq_mul]
  ring

theorem infinityPartialDerivative_z (k e b f x z : K) :
    infinityPartialDerivative 5 ![k, e, b, f, x, z] = 300 * e * z := by
  simp [infinityPartialDerivative, scaledCubicInfinity, pderiv_ofNat, smul_eq_mul]
  ring

theorem finitePartialDerivative_e_on_remaining_boundary (h z : K) :
    finitePartialDerivative 1 ![h, 0, 0, 0, 0, z] = 150 * z ^ 2 := by
  simp [finitePartialDerivative, scaledCubicEquation, pderiv_ofNat, smul_eq_mul]
  ring

theorem finiteJacobian_boundary (h b f x z : K)
    (hs : FiniteJacobianVanishing ![h, 0, b, f, x, z]) :
    BoundaryJacobianVanishing ![h, b, f, x] := by
  obtain ⟨he, hD⟩ := hs
  refine ⟨by simpa [scaledCubicEquation] using he, fun j => ?_⟩
  fin_cases j
  · simpa [boundaryPartialDerivative, finitePartialDerivative, scaledCubicEquation,
      pderiv_ofNat, smul_eq_mul] using hD 0
  · simpa [boundaryPartialDerivative, finitePartialDerivative, scaledCubicEquation,
      pderiv_ofNat, smul_eq_mul] using hD 2
  · simpa [boundaryPartialDerivative, finitePartialDerivative, scaledCubicEquation,
      pderiv_ofNat, smul_eq_mul] using hD 3
  · simpa [boundaryPartialDerivative, finitePartialDerivative, scaledCubicEquation,
      pderiv_ofNat, smul_eq_mul] using hD 4

theorem finiteChart_z_eq_zero [CharZero K] (h e b f x z : K) (he : e ≠ 0)
    (hs : FiniteJacobianVanishing ![h, e, b, f, x, z]) : z = 0 := by
  have hz := hs.2 5
  rw [finitePartialDerivative_z] at hz
  exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (by norm_num) he)

theorem infinityChart_z_eq_zero [CharZero K] (k e b f x z : K) (he : e ≠ 0)
    (hs : InfinityJacobianVanishing ![k, e, b, f, x, z]) : z = 0 := by
  have hz := hs.2 5
  rw [infinityPartialDerivative_z] at hz
  exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (by norm_num) he)

theorem finiteBoundary_remaining_smooth [CharZero K] (h z : K) (hz : z ≠ 0) :
    ¬ FiniteJacobianVanishing ![h, 0, 0, 0, 0, z] := by
  intro hs
  have he := hs.2 1
  rw [finitePartialDerivative_e_on_remaining_boundary] at he
  exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hz) he

theorem jacobian_o0 : FiniteJacobianVanishing (K := K) ![0, 1, 0, 0, 0, 0] := by
  refine ⟨by simp [scaledCubicEquation], fun j => ?_⟩
  fin_cases j <;> simp [finitePartialDerivative, scaledCubicEquation, pderiv_ofNat, smul_eq_mul]

theorem jacobian_o1 [CharZero K] : FiniteJacobianVanishing (K := K) ![-5, 1, 0, -1, 1, 0] := by
  refine ⟨by norm_num [scaledCubicEquation], fun j => ?_⟩
  fin_cases j <;>
    norm_num [finitePartialDerivative, scaledCubicEquation, pderiv_ofNat, smul_eq_mul]

end

end Jacobian

end Mumford.Cubic
