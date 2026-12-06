import Mathlib.LinearAlgebra.Basis.Basic

/-! Replacement of one basis vector by a vector with invertible pivot. -/

namespace Mumford.Cubic

open Module

noncomputable section

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- When the `i`-coordinate of `v` is a unit, `v` can replace the
`i`-th basis vector. The forward map fixes the other basis vectors. -/
def basisWithNormalPivot (b : Basis ι R M) (i : ι) (v : M)
    (a : Rˣ) (ha : b.coord i v = (a : R)) : Basis ι R M := by
  let l := b.coord i
  let d := v - b i
  let e := (LinearMap.id : M →ₗ[R] M) + l.smulRight d
  let f := (LinearMap.id : M →ₗ[R] M) - ((↑(a⁻¹ : Rˣ) : R) • l).smulRight d
  have hl : l (b i) = 1 := by simp [l, Basis.coord_apply]
  have hd : l d = (a : R) - 1 := by simp only [d, map_sub, hl]; exact congrArg (· - 1) ha
  have hE (x : M) : l (e x) = (a : R) * l x := by
    change l (x + l x • d) = _
    rw [map_add, map_smul, hd, smul_eq_mul]
    ring
  have hF (x : M) : l (f x) = (↑(a⁻¹ : Rˣ) : R) * l x := by
    change l (x - (((↑(a⁻¹ : Rˣ) : R) * l x) • d)) = _
    rw [map_sub, map_smul, hd, smul_eq_mul]
    have h := Units.inv_mul a
    calc
      _ = l x - (((↑(a⁻¹ : Rˣ) : R) * (a : R)) * l x - (↑(a⁻¹ : Rˣ) : R) * l x) := by ring
      _ = _ := by rw [Units.inv_mul]; ring
  let j : M ≃ₗ[R] M := {
    toLinearMap := e
    invFun := f
    left_inv := fun x => by
      change e x - (((↑(a⁻¹ : Rˣ) : R) * l (e x)) • d) = x
      rw [hE, ← mul_assoc, Units.inv_mul, one_mul]
      exact add_sub_cancel_right x (l x • d)
    right_inv := fun x => by
      change f x + l (f x) • d = x
      rw [hF]
      exact sub_add_cancel x (((↑(a⁻¹ : Rˣ) : R) * l x) • d) }
  exact b.map j

theorem basisWithNormalPivot_apply (b : Basis ι R M) (i : ι) (v : M)
    (a : Rˣ) (ha : b.coord i v = (a : R)) : basisWithNormalPivot b i v a ha i = v := by
  change b i + b.coord i (b i) • (v - b i) = v
  simp [Basis.coord_apply]

theorem basisWithNormalPivot_apply_ne (b : Basis ι R M) {i j : ι} (v : M)
    (a : Rˣ) (ha : b.coord i v = (a : R)) (hj : j ≠ i) : basisWithNormalPivot b i v a ha j = b j := by
  classical
  change b j + b.coord i (b j) • (v - b i) = b j
  simp [Basis.coord_apply, hj]

#print axioms basisWithNormalPivot_apply
#print axioms basisWithNormalPivot_apply_ne

end
end Mumford.Cubic
