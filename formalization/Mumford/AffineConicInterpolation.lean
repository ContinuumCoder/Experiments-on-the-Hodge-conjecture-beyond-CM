import Mumford.PolynomialConicInterpolation

/-! The projective interpolation formula gives an affine quadratic
section with a denominator nonzero at both prescribed points. -/

namespace Mumford

open LinearMap
open scoped Polynomial BigOperators

noncomputable section

/-- The matrix for `w² - a*x² - b*x*z - c*z²`. The argument `h`
is one half in the coefficient ring. -/
def affineConicMatrix {R : Type*} [CommRing R] (h a b c : R) : Fin 3 → Fin 3 → R :=
  ![![-a,0,-(h*b)],![0,1,0],![-(h*b),0,-c]]

theorem affineConicMatrix_symmetric {R : Type*} [CommRing R] (h a b c : R) (i j : Fin 3) :
    affineConicMatrix h a b c i j = affineConicMatrix h a b c j i := by
  fin_cases i <;> fin_cases j <;> rfl

theorem affineConicMatrix_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (h a b c : R) :
    (fun i j => f (affineConicMatrix h a b c i j)) = affineConicMatrix (f h) (f a) (f b) (f c) := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [affineConicMatrix]

theorem affineConicBilinear_apply {R : Type*} [CommRing R] (h a b c : R)
    (v w : Fin 3 → R) :
    ternaryBilinear (affineConicMatrix h a b c) v w =
      v 1 * w 1 - (a * v 0 * w 0 + h * b * (v 0 * w 2 + v 2 * w 0) + c * v 2 * w 2) := by
  simp [ternaryBilinear_apply,affineConicMatrix,Fin.sum_univ_succ]
  ring

theorem affineConicBilinear_diag {R : Type*} [CommRing R] (h a b c : R) (h₂ : h + h = 1)
    (v : Fin 3 → R) :
    ternaryBilinear (affineConicMatrix h a b c) v v =
      v 1 ^ 2 - (a * v 0 ^ 2 + b * v 0 * v 2 + c * v 2 ^ 2) := by
  rw [affineConicBilinear_apply]
  calc
    _ = v 1 ^ 2 - (a * v 0 ^ 2 + (h + h) * b * v 0 * v 2 + c * v 2 ^ 2) := by ring
    _ = _ := by rw [h₂,one_mul]

variable {k : Type*} [Field k] [CharZero k]

private theorem affineConic_nondegenerate_left (a b c : k) (hΔ : b ^ 2 - 4*a*c ≠ 0)
    (v : Fin 3 → k)
    (h : ∀ w, ternaryBilinear (affineConicMatrix (2 : k)⁻¹ a b c) v w = 0) :
    v = 0 := by
  have h₀ := h ![1,0,0]
  have h₁ := h ![0,1,0]
  have h₂ := h ![0,0,1]
  simp [affineConicBilinear_apply] at h₀ h₁ h₂
  have h₀' : 2 * a * v 0 + b * v 2 = 0 := by
    field_simp at h₀
    linear_combination -h₀
  have h₂' : b * v 0 + 2 * c * v 2 = 0 := by
    field_simp at h₂
    linear_combination -h₂
  have h0 : (b ^ 2 - 4*a*c) * v 0 = 0 := by
    linear_combination b*h₂' - (2*c)*h₀'
  have h2 : (b ^ 2 - 4*a*c) * v 2 = 0 := by
    linear_combination b*h₀' - (2*a)*h₂'
  funext i
  fin_cases i
  · exact (mul_eq_zero.mp h0).resolve_left hΔ
  · exact h₁
  · exact (mul_eq_zero.mp h2).resolve_left hΔ

/-- Smoothness of the projective conic in this chart is equivalent to
invertibility of the discriminant of its quadratic radicand. -/
theorem affineConicBilinear_nondegenerate (a b c : k) (hΔ : b ^ 2 - 4*a*c ≠ 0) :
    (ternaryBilinear (affineConicMatrix (2 : k)⁻¹ a b c)).Nondegenerate := by
  constructor
  · exact affineConic_nondegenerate_left a b c hΔ
  · intro v h
    apply affineConic_nondegenerate_left a b c hΔ v
    intro w
    rw [ternaryBilinear_symm _ (affineConicMatrix_symmetric _ _ _ _)]
    exact h w

variable [IsAlgClosed k]

/-- For a polynomial quadratic family with smooth endpoint fibres,
there are rational functions of the base coordinate through the two
given affine points. The result keeps a common polynomial denominator. -/
theorem exists_affineConic_rational_interpolation (a b c : k[X])
    (h₀ : (b.eval 0)^2 - 4 * a.eval 0 * c.eval 0 ≠ 0)
    (h₁ : (b.eval 1)^2 - 4 * a.eval 1 * c.eval 1 ≠ 0)
    (x₀ w₀ x₁ w₁ : k)
    (hy₀ : w₀^2 = a.eval 0*x₀^2 + b.eval 0*x₀ + c.eval 0)
    (hy₁ : w₁^2 = a.eval 1*x₁^2 + b.eval 1*x₁ + c.eval 1) :
    ∃ x w d : k[X], d.eval 0 ≠ 0 ∧ d.eval 1 ≠ 0 ∧
      w ^ 2 = a*x^2 + b*x*d + c*d^2 ∧
      x.eval 0 = x₀ * d.eval 0 ∧ w.eval 0 = w₀ * d.eval 0 ∧
      x.eval 1 = x₁ * d.eval 1 ∧ w.eval 1 = w₁ * d.eval 1 := by
  let h := Polynomial.C ((2 : k)⁻¹)
  let A := affineConicMatrix h a b c
  let B (t : k) := ternaryBilinear (affineConicMatrix ((2 : k)⁻¹) (a.eval t) (b.eval t) (c.eval t))
  let y₀ : Fin 3 → k := ![x₀,w₀,1]
  let y₁ : Fin 3 → k := ![x₁,w₁,1]
  have h₂ : (2 : k)⁻¹ + 2⁻¹ = 1 := by
    rw [← two_mul,mul_inv_cancel₀ two_ne_zero]
  have hH : h + h = 1 := by
    change Polynomial.C ((2 : k)⁻¹) + Polynomial.C ((2 : k)⁻¹) = 1
    rw [← map_add,h₂,map_one]
  have hMat (t : k) : B t = ternaryBilinear (fun i j => (A i j).eval t) := by
    change B t = ternaryBilinear (fun i j => Polynomial.evalRingHom t (affineConicMatrix h a b c i j))
    rw [affineConicMatrix_map (Polynomial.evalRingHom t)]
    change ternaryBilinear (affineConicMatrix ((2 : k)⁻¹) (a.eval t) (b.eval t) (c.eval t)) =
      ternaryBilinear (affineConicMatrix ((Polynomial.C ((2 : k)⁻¹)).eval t) (a.eval t) (b.eval t) (c.eval t))
    rw [Polynomial.eval_C]
  have hY₀ : B 0 y₀ y₀ = 0 := by
    rw [affineConicBilinear_diag _ _ _ _ h₂]
    simpa [y₀,sub_eq_zero] using hy₀
  have hY₁ : B 1 y₁ y₁ = 0 := by
    rw [affineConicBilinear_diag _ _ _ _ h₂]
    simpa [y₁,sub_eq_zero] using hy₁
  have hy₀' : y₀ ≠ 0 := by
    intro e
    exact one_ne_zero (show (1 : k) = 0 from congrFun e (2 : Fin 3))
  have hy₁' : y₁ ≠ 0 := by
    intro e
    exact one_ne_zero (show (1 : k) = 0 from congrFun e (2 : Fin 3))
  obtain ⟨u,s₀,s₁,hs₀,hs₁,hu,hu₀,hu₁⟩ :=
    exists_polynomial_conic_solution_interpolating A (affineConicMatrix_symmetric _ _ _ _)
      y₀ y₁ hy₀' hy₁' (B 0) (B 1) (hMat 0) (hMat 1)
      (affineConicBilinear_nondegenerate _ _ _ h₀) (affineConicBilinear_nondegenerate _ _ _ h₁) hY₀ hY₁
  have hd₀ : (u 2).eval 0 = s₀ := by simpa [y₀,Pi.smul_apply] using congrFun hu₀ (2 : Fin 3)
  have hd₁ : (u 2).eval 1 = s₁ := by simpa [y₁,Pi.smul_apply] using congrFun hu₁ (2 : Fin 3)
  refine ⟨u 0,u 1,u 2,hd₀.symm ▸ hs₀,hd₁.symm ▸ hs₁,?_,?_,?_,?_,?_⟩
  · rw [affineConicBilinear_diag _ _ _ _ hH] at hu
    exact sub_eq_zero.mp hu
  · rw [hd₀]
    simpa [y₀,Pi.smul_apply,mul_comm] using congrFun hu₀ (0 : Fin 3)
  · rw [hd₀]
    simpa [y₀,Pi.smul_apply,mul_comm] using congrFun hu₀ (1 : Fin 3)
  · rw [hd₁]
    simpa [y₁,Pi.smul_apply,mul_comm] using congrFun hu₁ (0 : Fin 3)
  · rw [hd₁]
    simpa [y₁,Pi.smul_apply,mul_comm] using congrFun hu₁ (1 : Fin 3)

#print axioms exists_affineConic_rational_interpolation

end
end Mumford
