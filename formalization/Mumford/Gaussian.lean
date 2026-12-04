import Mathlib

/-! # The Gaussian fixed-parameter equations

These identities follow the coordinate changes in §2.2. The theorem on the
homogeneous equation works on the open chart where both rescalings are invertible.
-/

namespace Mumford.Gaussian

variable {k : Type*} [Field k]

/-- The choices of the coefficients of `U` make the fifth and sixth incidence
forms divisible by `u` and `v`, respectively. -/
theorem incidence_factors (u v a b e f c₅₁ c₅₂ c₅₃ c₅₄ c₆₁ c₆₂ c₆₃ c₆₄ : k)
    (h₅₃ : c₅₃ ≠ 0) (h₆₃ : c₆₃ ≠ 0) :
    let ℓ := -(c₆₁ * a + c₆₄ * e) / c₆₃
    let d₀ := (c₅₁ * a - c₅₂ * b - c₅₄ * f) / c₅₃
    let U := ℓ * u + d₀ * v
    let V₁ := e * u + f * v
    c₅₁ * (a * (u - v)) + c₅₂ * (b * v) + c₅₃ * U + c₅₄ * V₁ =
      (c₅₁ * a + c₅₃ * ℓ + c₅₄ * e) * u ∧
    c₆₁ * (a * (u - v)) + c₆₂ * (b * v) + c₆₃ * U + c₆₄ * V₁ =
      (-c₆₁ * a + c₆₂ * b + c₆₃ * d₀ + c₆₄ * f) * v := by
  dsimp only
  constructor <;> field_simp <;> ring

/-- The determinant of evaluation on `(a, b, e, f)`. The first two entries in
the third row do not affect the determinant. -/
theorem incidence_evaluation_det (u v c₅₃ c₅₄ c₆₃ c₆₄ A B : k)
    (h₅₃ : c₅₃ ≠ 0) (h₆₃ : c₆₃ ≠ 0) :
    (Matrix.det !![u - v, 0, 0, 0;
                   0, v, 0, 0;
                   A, B, -c₆₄ * u / c₆₃, -c₅₄ * v / c₅₃;
                   0, 0, u, v]) =
      -(u * v ^ 2 * (u - v) * (c₅₃ * c₆₄ - c₅₄ * c₆₃)) / (c₅₃ * c₆₃) := by
  simp [Matrix.det_succ_row_zero, Matrix.submatrix_apply, Fin.sum_univ_succ]
  field_simp
  ring

/-- From `s = u / v`, the substitution `(X, Y) ↦ (v⁴ X, v⁶ Y)` gives the
homogeneous branch coefficient `u³ (u - v)³ v²`. -/
theorem homogenize_weierstrass (u v X Y P Q : k) (hv : v ≠ 0) :
    (Y ^ 2 = X ^ 3 + P * Q * (u / v) ^ 3 * (u / v - 1) ^ 3 * X) ↔
      (v ^ 6 * Y) ^ 2 = (v ^ 4 * X) ^ 3 + P * Q * u ^ 3 * (u - v) ^ 3 * v ^ 2 *
        (v ^ 4 * X) := by
  have hleft : (v ^ 6 * Y) ^ 2 = v ^ 12 * Y ^ 2 := by ring
  have hright : (v ^ 4 * X) ^ 3 + P * Q * u ^ 3 * (u - v) ^ 3 * v ^ 2 *
      (v ^ 4 * X) = v ^ 12 * (X ^ 3 + P * Q * (u / v) ^ 3 * (u / v - 1) ^ 3 * X) := by
    field_simp
  rw [hleft, hright]
  exact ⟨congrArg (fun z => v ^ 12 * z), mul_left_cancel₀ (pow_ne_zero _ hv)⟩

/-- The linear substitution for the eight incidence planes gives a fourth
power of `u v (u - v)` in the homogeneous branch coefficient. -/
theorem substituted_branch_coefficient (u v a b U V A₅ A₆ J₇ J₈ : k) :
    (a * (u - v) * (b * v) * U * V) * (A₅ * u * (A₆ * v) * J₇ * J₈) *
      u ^ 3 * (u - v) ^ 3 * v ^ 2 =
        (u * v * (u - v)) ^ 4 * (a * b * U * V) * (A₅ * A₆ * J₇ * J₈) := by
  ring

/-- For `δ = u v (u - v)` and `P = abUV₁`, put `X = δ² c P` and
`Y = δ³ n P` in the homogeneous equation with branch coefficient `δ⁴ P Q`.
The resulting equation is the fixed-parameter model. -/
theorem fixed_parameter_equation (δ P Q c n : k) (hδ : δ ≠ 0) (hP : P ≠ 0) :
    ((δ ^ 3 * (n * P)) ^ 2 = (δ ^ 2 * (c * P)) ^ 3 +
      (δ ^ 4 * P * Q) * (δ ^ 2 * (c * P))) ↔ n ^ 2 = c * (c ^ 2 * P + Q) := by
  have hleft : (δ ^ 3 * (n * P)) ^ 2 = (δ ^ 6 * P ^ 2) * n ^ 2 := by ring
  have hright : (δ ^ 2 * (c * P)) ^ 3 + (δ ^ 4 * P * Q) * (δ ^ 2 * (c * P)) =
      (δ ^ 6 * P ^ 2) * (c * (c ^ 2 * P + Q)) := by ring
  rw [hleft, hright]
  have hscale : δ ^ 6 * P ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero _ hδ) (pow_ne_zero _ hP)
  exact ⟨mul_left_cancel₀ hscale, congrArg (fun z => δ ^ 6 * P ^ 2 * z)⟩

/-- The inverse coordinate changes on the same chart. -/
theorem fixed_parameter_inverse (δ P c n : k) (hδ : δ ≠ 0) (hP : P ≠ 0) :
    (δ ^ 2 * (c * P)) / δ ^ 2 / P = c ∧ (δ ^ 3 * (n * P)) / δ ^ 3 / P = n := by
  constructor <;> field_simp

/-- Adjoining a nonzero square root of `c` gives the fixed cubic equation
with coefficient `λ = c²`. -/
theorem fixed_parameter_cubic (P Q c n r : k) (hr : r ≠ 0) (hc : r ^ 2 = c) :
    (n ^ 2 = c * (c ^ 2 * P + Q)) ↔ (n / r) ^ 2 = c ^ 2 * P + Q := by
  rw [div_pow, div_eq_iff (pow_ne_zero _ hr), hc, mul_comm (c ^ 2 * P + Q) c]

end Mumford.Gaussian
