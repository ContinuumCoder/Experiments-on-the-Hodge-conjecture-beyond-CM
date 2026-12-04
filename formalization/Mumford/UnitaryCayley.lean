import Mathlib.Algebra.Star.Basic
import Mathlib.Tactic

/-! # The Cayley parametrization used in §§2.5–2.6

These identities use the adjoint and the matrix of the Hermitian form.
They give the forward Cayley transform on the skew-Hermitian space and its
inverse on the unitary matrices for which `1 + U` is invertible.
-/

namespace Mumford.UnitaryCayley

variable {R : Type*} [Ring R] [StarRing R]

/-- The two shifted forms agree on a skew adjoint. -/
theorem shifted_forms_eq (H X : R) (hX : star X * H + H * X = 0) :
    star (1 + X) * H * (1 + X) = star (1 - X) * H * (1 - X) := by
  have h : star (1 + X) * H * (1 + X) - star (1 - X) * H * (1 - X) =
      (star X * H + H * X) + (star X * H + H * X) := by
    simp only [star_add, star_sub, star_one]
    noncomm_ring
  simpa [hX, sub_eq_zero] using h

/-- The Cayley transform `(1 + X) (1 - X)⁻¹` preserves `H`. -/
theorem cayley_unitary (H X v : R) (hX : star X * H + H * X = 0)
    (hv : (1 - X) * v = 1) :
    star ((1 + X) * v) * H * ((1 + X) * v) = H := by
  have hstar : star v * star (1 - X) = 1 := by rw [← star_mul, hv, star_one]
  calc
    _ = star v * (star (1 + X) * H * (1 + X)) * v := by simp only [star_mul, mul_assoc]
    _ = star v * (star (1 - X) * H * (1 - X)) * v := by rw [shifted_forms_eq H X hX]
    _ = (star v * star (1 - X)) * H * ((1 - X) * v) := by noncomm_ring
    _ = H := by rw [hstar, hv, one_mul, mul_one]

/-- The inverse formula gives a skew adjoint whenever `U` preserves `H` and
`v` is the inverse of `U + 1`. -/
theorem inverseCayley_skew (H U v : R) (hU : star U * H * U = H)
    (hv : (U + 1) * v = 1) :
    star ((U - 1) * v) * H + H * ((U - 1) * v) = 0 := by
  have hstar : star v * star (U + 1) = 1 := by rw [← star_mul, hv, star_one]
  have hz : star (U - 1) * H * (U + 1) + star (U + 1) * H * (U - 1) = 0 := by
    have h : star (U - 1) * H * (U + 1) + star (U + 1) * H * (U - 1) =
        (star U * H * U - H) + (star U * H * U - H) := by
      simp only [star_add, star_sub, star_one]
      noncomm_ring
    rw [h, hU, sub_self, add_zero]
  calc
    _ = star ((U - 1) * v) * H * ((U + 1) * v) +
        (star v * star (U + 1)) * H * ((U - 1) * v) := by rw [hv, hstar, one_mul, mul_one]
    _ = star v * (star (U - 1) * H * (U + 1) + star (U + 1) * H * (U - 1)) * v := by
      simp only [star_mul]
      noncomm_ring
    _ = 0 := by rw [hz, mul_zero, zero_mul]

omit [StarRing R] in
/-- The inverse expression recovers `U` under the Cayley transform. -/
theorem cayley_inverseCayley (U v w : R) (hv : (U + 1) * v = 1)
    (hw : (1 - (U - 1) * v) * w = 1) : (1 + (U - 1) * v) * w = U := by
  have h : (U + 1) * ((U - 1) * v) = U - 1 := by
    calc
      _ = (U - 1) * ((U + 1) * v) := by noncomm_ring
      _ = _ := by rw [hv, mul_one]
  have h' : 1 + (U - 1) * v = U * (1 - (U - 1) * v) := by
    have he : (1 + (U - 1) * v) - (U * (1 - (U - 1) * v)) =
        (U + 1) * ((U - 1) * v) - (U - 1) := by noncomm_ring
    simpa [h, sub_eq_zero] using he
  rw [h', mul_assoc, hw, mul_one]

end Mumford.UnitaryCayley
